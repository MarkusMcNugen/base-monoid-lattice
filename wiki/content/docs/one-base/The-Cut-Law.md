+++
title = "The cut law"
weight = 1
aliases = ["/docs/the-cut-law/"]
+++

A system that reads data spends most of its effort computing summaries of it: how many lines a file
has, which bytes occur in it, where a token may begin, what state a processor ends in. This chapter
asks one question about such a summary: when can the summary of a whole be computed from the
summaries of its parts? The answer is a single law, and everything else in the theory is built on
it.

## Words of a base monoid

Ordered data is a sequence of letters. The letters can be bytes, characters, instructions, the
events of a device or the gates of a circuit. A finite sequence is a **word**, and two words are
joined by writing one after the other. Joining is associative, and the empty word \(\varepsilon\)
changes nothing it is joined to:

$$
(u \cdot v) \cdot x = u \cdot (v \cdot x), \qquad \varepsilon \cdot u = u = u \cdot \varepsilon .
$$

A set with an associative operation and an element that changes nothing is a **monoid**. The words
over an alphabet \(A\) form the free monoid \(A^*\), and the monoid a system reads is its **base**.
The bytes of a text file are a word of the base \(\{0, \dots, 255\}^*\).

## Readings

A **reading** gives every word a value in some monoid \(M\), with operation \(\mathrm{join}\) and
identity \(e\), and obeys the **cut law**:

$$
\mathrm{of}(u \cdot v) = \mathrm{join}\bigl(\mathrm{of}(u), \mathrm{of}(v)\bigr) \text{ for every
pair of words}, \qquad \mathrm{of}(\varepsilon) = e .
$$

In algebra this says that \(\mathrm{of}\) is a monoid homomorphism. In practice it says that cutting
a word anywhere and joining the readings of the two pieces gives the reading of the whole. The law
is also the test: a summary that passes it at every cut is a reading, and a summary that fails it
at one cut is not.

A reading is fixed by its values on single letters, since every word is a product of letters:

$$
\mathrm{of}(a_1 a_2 \cdots a_n) = \mathrm{of}(a_1) \,\mathrm{join}\, \mathrm{of}(a_2) \,\mathrm{join}\,
\cdots \,\mathrm{join}\, \mathrm{of}(a_n).
$$

So in code a reading is two small traits, a monoid and a value per letter:

```rust
pub trait Monoid {
    type Value: Clone + PartialEq + Debug;
    fn empty(&self) -> Self::Value;
    fn join(&self, left: &Self::Value, right: &Self::Value) -> Self::Value;
}

pub trait Reading<Letter>: Monoid {
    fn of(&self, letter: &Letter) -> Self::Value;
}
```

## A worked example: counting lines

Take the file `ab⏎c⏎d`, seven bytes with two newlines (written `⏎`). The reading `lines` counts
newlines: a newline's value is 1, any other byte's is 0, and the join is addition.

Cut the file after the first newline. The left piece `ab⏎` reads 1, the right piece `c⏎d` reads 1,
and their join is 2. Cut it instead after `a`: the pieces read 0 and 2, and their join is again 2.
Every cut gives the same answer, because addition does not care where the sum was split. That is the
cut law at work, and it is why the count can be computed by any number of cores, each counting its
own stretch of the file, with the totals added at the end.

Here are four readings of a text file. Each passes the cut law, and their tuple is one reading,
computed in one pass:

| Reading | Value of a span | Join | What it determines |
|---|---|---|---|
| Lines | The number of newline bytes. | Addition. | How many lines a span contains. |
| Present | The set of byte values seen. | Union. | Whether a span can contain a given byte. |
| Quote | Whether the span flips the state "inside a quoted string". | Composition of flips. | Where a token may begin. |
| Edges | The incomplete character at each end of the span. | Gluing the ends. | Whether a cut splits a character. |

## A summary that fails, and how to repair it

The length of the longest line is not a reading. Take the pieces `abc` and `de⏎f`. The longest line
of the first is 3 and of the second is 2, yet the whole word `abcde⏎f` has a line of length 5. The
line `abcde` crosses the cut, and neither half sees all of it.

The repair is to keep more in the value, not to give up the law. A span either has no newline, and
its value is its length \(a\), or it has one, and its value is the triple
\((\mathit{first}, \mathit{best}, \mathit{last})\): the length before its first newline, the
longest complete line inside it, and the length after its last newline. Two values join by gluing
the right end of the left one to the left end of the right one:

| Left | Right | Join |
|---|---|---|
| No newline, length \(a\). | No newline, length \(b\). | No newline, length \(a + b\). |
| No newline, length \(a\). | \((f, m, l)\). | \((a + f, m, l)\). |
| \((f, m, l)\). | No newline, length \(b\). | \((f, m, l + b)\). |
| \((f_1, m_1, l_1)\). | \((f_2, m_2, l_2)\). | \((f_1, \max(m_1, m_2, l_1 + f_2), l_2)\). |

The last row is where the crossing line is found: the tail of the left span and the head of the
right span become one complete line, \(l_1 + f_2\) long. On the example, `abc` reads "no newline,
length 3" and `de⏎f` reads \((2, 0, 1)\), so the whole reads \((5, 0, 1)\). The longest line is
then read off as \(\max(5, 0, 1) = 5\).

That last step, from the value to the answer, need not obey any law. It is a **read-out**: a final
map applied once, at the end. A question that is not a reading is computed as a read-out of a
reading that is.

## Two kinds of reading

Readings differ in whether their join cares about order, and the difference matters to a system.

- Semilattice readings have a join that is idempotent and commutative: set union, maximum, logical
  or. Presence sets are the main case. They make skipping sound, since a chunk whose presence set
  lacks a needed byte cannot contain a match. They merge in any order, so they combine across a
  collection of inputs as well as within one.
- General monoid readings are counts, transitions and edge states. Those whose join does not commute
  must be joined in sequence, so they stop at the boundary of an ordered input.

## Transitions turn state machines into readings

Some summaries seem to need the whole input before them: the state of a lexer, a carry, a running
average. They become readings once the value of a span is taken to be what the span does to the
state, a function from the state before it to the state after it. Functions compose, and
composition is associative, so the cut law holds.

- Quote state. Each byte maps the state "inside a string" or "outside" to a new state. A span's
  value is the resulting function on the two states, and the join is composition.
- Carries. When two numbers are added digit by digit, each digit position kills the carry, passes it
  on, or generates one: the functions "always 0", "unchanged" and "always 1" on one bit. Those three
  functions are closed under composition, so a span's effect on the carry is one of them, computed
  in pieces. This is the monoid behind carry-lookahead adders.
- Exponential decay. Each letter maps a running value \(s\) to \(a s + c\). Affine maps compose to
  affine maps, \((a_2, c_2) \circ (a_1, c_1) = (a_2 a_1, a_2 c_1 + c_2)\), so a span's effect is
  one pair of numbers.

What is not finite-state is not a reading: a pattern with back-references, or a query with unbounded
memory. Those are queries that run over readings. They use readings to skip and to start, and run in
sequence over what is left.

## What the law gives a system

- One pass serves every question. A tuple of readings is a reading, so one pass computes all of
  them, each once.
- Any span comes from stored pieces. With a reading stored for each chunk and each power-of-two run
  of chunks, the reading of any span is a few joins ([Storing and routing](../storing-and-routing/)).
- Work splits anywhere. Vector lanes, cores, devices and machines can each compute a piece, and the
  pieces join to the reading of the whole.
- What cannot matter is skipped. A union reading can show that a chunk holds nothing a question
  needs, and the chunk is never read.
- The route is free. Every bracketing of the joins gives the same value, so the order of work is
  chosen for speed alone.
- Change is local. An append adds chunks, and an edit changes the stored values on one path of a
  tree.

## Precisely

Let \(A^*\) be the free monoid on an alphabet \(A\) and \(M\) a monoid. A reading is a monoid
homomorphism \(\mathrm{of} : A^* \to M\). By the universal property of the free monoid, every map
\(A \to M\) extends to exactly one reading. A reading's **kernel** relates two words exactly when
their readings are equal. It is a congruence: when \(u\) and \(v\) are related, so are \(x u y\)
and \(x v y\) for all words \(x\) and \(y\). Words in one class are interchangeable for everything
the reading determines. The next chapter orders readings by their kernels.

## Relation to known work

Readings are the list homomorphisms of Bird and Meertens. The third homomorphism theorem,
conjectured by Bird, proved by Meertens and published by Gibbons, says when a function on lists is
one: exactly when it can be computed both left to right and right to left. The transition
construction is the standard way to make a finite automaton's run a monoid homomorphism into its
transition monoid, and the carry monoid is the one behind parallel prefix computation (Ladner and
Fischer). Stored summaries of this kind are the cached monoid annotations of
ropes, finger trees and segment trees. What this theory adds is taking the law as the one acceptance
test for every computed summary, and building a whole system from what follows.
