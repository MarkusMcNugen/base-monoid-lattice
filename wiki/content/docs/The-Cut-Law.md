+++
title = "The cut law"
weight = 1
+++

A reading turns words of a base monoid into values of another monoid. It must satisfy one law at
every cut of every word:

```text
of(u ++ v) == join(of(u), of(v))
of(empty)  == identity
```

`++` is concatenation in the base, and `join` is the operation of the monoid the reading takes its
values in. The law says that `of` is a monoid homomorphism. It is also the test for a reading: a
summary that passes it at every cut is a reading, and a summary that fails it at one cut is not.

In code a reading is two small traits:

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

A reading gives a value to one letter. The value of a word is the join of its letters' values in
order.

## An example on the bytes of a file

| Reading | Value | Join | What it determines |
|---|---|---|---|
| lines | the number of newline bytes | addition | how many lines a span contains |
| present | the set of byte values seen | union | whether a span can contain a given byte |
| quote | whether the span flips the state "inside a quoted string" | composition | where a token may begin |
| edges | the incomplete character at each end of the span | gluing the ends | whether a cut splits a character |

All four pass the cut law, and their tuple is one reading, computed in one pass.

The length of the longest line fails the law, because a line can cross the cut. The fix is to
extend the value: store, for a span, whether it contains a newline, the length before its first
newline, the longest complete line inside it, and the length after its last newline. Two such values
join by gluing the end of the left one to the start of the right one, and the longest line of the
whole file is read from the result. A question that is not a reading is computed by a read-out, a
last map, of a reading that is.

## Two kinds of reading

- Semilattice readings have a join that is idempotent and commutative: set union, maximum, logical
  or. They make skipping sound, and they merge in any order, so they combine across a collection of
  inputs.
- General monoid readings are counts, transitions and edge states. The ones that do not commute
  join in order and stop at the boundary of an ordered input.

Summaries that seem to need the whole input, such as a lexer's state, a running decay or a carry,
become readings as transitions: the value of a span is the function from the state before it to
the state after it, and functions compose. What is not finite-state, such as a pattern with
back-references, is not a reading; it is a query that uses readings to skip and to start.

The full text is [`docs/MONOID_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/MONOID_LATTICE.md).
