/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA

/-!
# The checker's greedy chain cover

`chain_partition` (`tools/multi_base/multi_base_square_proof.py`) is the chain cover the checker
reads each relation under. It takes the tuples in lexicographic order (`LexLe`, `LexLt`; a
relation's tuples in that order are `sortedList`, Python's `sorted`) and keeps the chains' tails in
ascending order, each with its chain. A tuple `(x, y)` joins the chain of the last tail at most `y`
(`bisect_right(tails, y) - 1`), or opens a new chain when there is none; that chain's tail becomes
`y`, inserted before the first tail at least `y` (`bisect_left`). `gstep` is one step on the tails
paired with their chains and the number of chains, with `bisect_right` and `bisect_left` read on
the sorted tails as the counts of tails at most `y` and below `y`; `grun` is the pass over a list
of tuples, returning each tuple's chain in order (`grun_append`, `grun_snoc`).

On the tails `A1`, then `A2`, then `t`, then `B`, with `A1` below `y`, `A2` equal to `y`, `t` at
most `y` and `B` above `y`, a step puts the tuple in `t`'s chain, whose tail `y` goes before `A2`
(`gstep_tie`, `gstep_mid`); on tails all above `y` it opens a new chain (`gstep_none`). So on any
sorted tails a step joins the chain of the last tail at most `y`, keeps the tails sorted, and
replaces that tail by `y` (`split3`, `gstep_sorted`, `mem_gstep`). When the tails fall strictly as
the chain number rises, the tails in ascending order are the chains in descending order
(`stateOf`), and a step puts the tuple in the first chain whose tail is at most `y` (`gstep_join`),
or in a new chain when every tail is above `y` (`gstep_new`).

Over a list in strictly increasing lexicographic order the pass keeps `GInv` (`ginv`): the tails
stay sorted with distinct chains, each chain's tuples have second values at most its tail, each
tail is the second value of one of its chain's tuples, and the tuples of one chain are pairwise
comparable. So `chain_partition` makes a chain cover with fewer chains than tuples (`chainIn`, the
chain of a tuple; `chainIn_comparable`, `chainIn_lt`; `chainIn_of_map` reads it off a pass known
in closed form), and two neighbours in the list, the second's second value at
least the first's and no earlier tuple's second value equal to the first's or between the two, go
in one chain (`chainIn_next`). Lists in strictly increasing lexicographic order with the same
members are equal (`eq_of_lexLt`), and two members with nothing of the list between them are
neighbours (`exists_split_adj`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace Greedy

/-- Lexicographic order on tuples, the order of Python's `sorted`. -/
def LexLt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

instance : Std.Irrefl LexLt := ⟨fun _ h => by unfold LexLt at h; omega⟩

/-- Lexicographic order on tuples, at most. -/
def LexLe (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

instance : DecidableRel LexLe := fun p q =>
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))

instance : IsTrans (ℕ × ℕ) LexLe := ⟨fun _ _ _ h1 h2 => by unfold LexLe at *; omega⟩

instance : Std.Antisymm LexLe :=
  ⟨fun _ _ h1 h2 => by unfold LexLe at h1 h2; exact Prod.ext (by omega) (by omega)⟩

instance : Std.Total LexLe := ⟨fun _ _ => by unfold LexLe; omega⟩

/-- A relation's tuples in lexicographic order, Python's `sorted`. -/
def sortedList (R : Finset (ℕ × ℕ)) : List (ℕ × ℕ) := R.sort LexLe

lemma mem_sortedList {R : Finset (ℕ × ℕ)} {p : ℕ × ℕ} : p ∈ sortedList R ↔ p ∈ R :=
  Finset.mem_sort LexLe

lemma sortedList_lexLt (R : Finset (ℕ × ℕ)) : (sortedList R).Pairwise LexLt :=
  ((Finset.pairwise_sort R LexLe).and (Finset.sort_nodup R LexLe)).imp (fun {a b} h => by
    obtain ⟨h1, h2⟩ := h
    unfold LexLe at h1
    unfold LexLt
    rcases h1 with h1 | ⟨h1, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, lt_of_le_of_ne h3 (fun h4 => h2 (Prod.ext h1 h4))⟩)

/-- Lists in strictly increasing lexicographic order with the same members are equal. -/
lemma eq_of_lexLt {l l' : List (ℕ × ℕ)} (hs : l.Pairwise LexLt) (hs' : l'.Pairwise LexLt)
    (hm : ∀ p, p ∈ l ↔ p ∈ l') : l = l' := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hs.nodup hs'.nodup).mpr hm
  exact hp.eq_of_pairwise (fun a b _ _ h1 h2 => by unfold LexLt at h1 h2; omega) hs hs'

/-- In a list in strictly increasing lexicographic order, two members with nothing of the list
strictly between them are neighbours. -/
lemma exists_split_adj {L : List (ℕ × ℕ)} (hL : L.Pairwise LexLt) {a b : ℕ × ℕ} (ha : a ∈ L)
    (hb : b ∈ L) (hab : LexLt a b) (hbetween : ∀ x ∈ L, ¬ (LexLt a x ∧ LexLt x b)) :
    ∃ pre post, L = pre ++ a :: b :: post := by
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem ha
  have hs := List.pairwise_append.mp hL
  rcases List.mem_append.mp hb with hb | hb
  · have := hs.2.2 b hb a (List.mem_cons_self)
    unfold LexLt at hab this
    omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · unfold LexLt at hab
      omega
    · obtain ⟨r0, rest', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hb)
      have hcons := List.pairwise_cons.mp hs.2.1
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨pre, rest', rfl⟩
      · exfalso
        have h1 : LexLt a r0 := hcons.1 r0 List.mem_cons_self
        have h2 : LexLt r0 b := (List.pairwise_cons.mp hcons.2).1 b hb'
        exact hbetween r0 (by simp) ⟨h1, h2⟩

/-- One step of `chain_partition` on a tuple with second value `y`, from the tails in ascending
order paired with their chains and the number of chains: the chain the tuple joins, and the state
after. -/
def gstep (s : List (ℕ × ℕ) × ℕ) (y : ℕ) : ℕ × (List (ℕ × ℕ) × ℕ) :=
  if s.1.countP (fun p => decide (p.1 ≤ y)) = 0 then
    (s.2, (s.1.insertIdx (s.1.countP (fun p => decide (p.1 < y))) (y, s.2), s.2 + 1))
  else
    ((s.1.getD (s.1.countP (fun p => decide (p.1 ≤ y)) - 1) (0, 0)).2,
      ((s.1.eraseIdx (s.1.countP (fun p => decide (p.1 ≤ y)) - 1)).insertIdx
        ((s.1.eraseIdx (s.1.countP (fun p => decide (p.1 ≤ y)) - 1)).countP
          (fun p => decide (p.1 < y)))
        (y, (s.1.getD (s.1.countP (fun p => decide (p.1 ≤ y)) - 1) (0, 0)).2), s.2))

/-- The pass of `chain_partition` over a list of tuples from a state: each tuple's chain in order,
and the state after. -/
def grun : List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ → List ℕ × (List (ℕ × ℕ) × ℕ)
  | [], s => ([], s)
  | p :: ps, s => ((gstep s p.2).1 :: (grun ps (gstep s p.2).2).1, (grun ps (gstep s p.2).2).2)

lemma grun_append (l1 l2 : List (ℕ × ℕ)) (s : List (ℕ × ℕ) × ℕ) :
    grun (l1 ++ l2) s =
      ((grun l1 s).1 ++ (grun l2 (grun l1 s).2).1, (grun l2 (grun l1 s).2).2) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, grun, ih]

lemma grun_snoc (l : List (ℕ × ℕ)) (q : ℕ × ℕ) (s : List (ℕ × ℕ) × ℕ) :
    grun (l ++ [q]) s =
      ((grun l s).1 ++ [(gstep (grun l s).2 q.2).1], (gstep (grun l s).2 q.2).2) := by
  rw [grun_append]
  rfl

/-- The pass gives each tuple one chain. -/
lemma grun_length (l : List (ℕ × ℕ)) (s : List (ℕ × ℕ) × ℕ) : (grun l s).1.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons p ps ih => simp only [grun, List.length_cons, ih]

lemma getD_mid {α : Type*} (A B : List α) (x d : α) : (A ++ x :: B).getD A.length d = x := by
  simp

lemma eraseIdx_mid {α : Type*} (A B : List α) (x : α) :
    (A ++ x :: B).eraseIdx A.length = A ++ B := by
  induction A with
  | nil => simp
  | cons a A ih => simpa using ih

lemma insertIdx_mid {α : Type*} (A B : List α) (x : α) :
    (A ++ B).insertIdx A.length x = A ++ x :: B := by
  induction A with
  | nil => simp
  | cons a A ih => simpa using ih

/-- A step on the tails `A1`, then `A2`, then `t`, then `B`, with `A1` below `y`, `A2` equal to
`y`, `t` at most `y` and `B` above `y`: the tuple joins `t`'s chain, whose tail `y` goes before
`A2`. -/
lemma gstep_tie {A1 A2 B : List (ℕ × ℕ)} {t c n y : ℕ} (hA1 : ∀ p ∈ A1, p.1 < y)
    (hA2 : ∀ p ∈ A2, p.1 = y) (ht : t ≤ y) (hB : ∀ p ∈ B, y < p.1) :
    gstep (A1 ++ A2 ++ (t, c) :: B, n) y = (c, (A1 ++ (y, c) :: (A2 ++ B), n)) := by
  have cA : (A1 ++ A2).countP (fun p => decide (p.1 ≤ y)) = (A1 ++ A2).length :=
    List.countP_eq_length.mpr (fun p hp => by
      rcases List.mem_append.mp hp with h | h
      · exact decide_eq_true (le_of_lt (hA1 p h))
      · exact decide_eq_true (le_of_eq (hA2 p h)))
  have cB : B.countP (fun p => decide (p.1 ≤ y)) = 0 :=
    List.countP_eq_zero.mpr (fun p hp h => absurd (of_decide_eq_true h) (not_le.mpr (hB p hp)))
  have hk : (A1 ++ A2 ++ (t, c) :: B).countP (fun p => decide (p.1 ≤ y)) =
      (A1 ++ A2).length + 1 := by
    rw [List.countP_append, List.countP_cons_of_pos (p := fun p : ℕ × ℕ => decide (p.1 ≤ y))
      (a := (t, c)) (decide_eq_true ht), cA, cB]
  have hk2 : (A1 ++ A2 ++ B).countP (fun p => decide (p.1 < y)) = A1.length := by
    rw [List.countP_append, List.countP_append,
      List.countP_eq_length.mpr (fun p hp => decide_eq_true (hA1 p hp)),
      List.countP_eq_zero.mpr (fun p hp h => absurd (of_decide_eq_true h)
        (by rw [hA2 p hp]; exact lt_irrefl y)),
      List.countP_eq_zero.mpr (fun p hp h => absurd (of_decide_eq_true h)
        (not_lt.mpr (le_of_lt (hB p hp)))), Nat.add_zero]
  unfold gstep
  simp only [hk, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, getD_mid, eraseIdx_mid, hk2]
  rw [List.append_assoc, insertIdx_mid]

/-- A step on the tails `A`, then `t`, then `B`, with `A` below `y`, `t` at most `y` and `B` above
`y`: the tuple joins `t`'s chain, whose tail becomes `y`. -/
lemma gstep_mid {A B : List (ℕ × ℕ)} {t c n y : ℕ} (hA : ∀ p ∈ A, p.1 < y) (ht : t ≤ y)
    (hB : ∀ p ∈ B, y < p.1) : gstep (A ++ (t, c) :: B, n) y = (c, (A ++ (y, c) :: B, n)) := by
  have h := gstep_tie (A2 := []) (c := c) (n := n) hA (by simp) ht hB
  simpa using h

/-- A step on tails all above `y`: the tuple opens chain `n`, whose tail `y` goes first. -/
lemma gstep_none {s : List (ℕ × ℕ) × ℕ} {y : ℕ} (hB : ∀ p ∈ s.1, y < p.1) :
    gstep s y = (s.2, ((y, s.2) :: s.1, s.2 + 1)) := by
  have cB : s.1.countP (fun p => decide (p.1 ≤ y)) = 0 :=
    List.countP_eq_zero.mpr (fun p hp h => absurd (of_decide_eq_true h) (not_le.mpr (hB p hp)))
  have cB2 : s.1.countP (fun p => decide (p.1 < y)) = 0 :=
    List.countP_eq_zero.mpr (fun p hp h => absurd (of_decide_eq_true h)
      (not_lt.mpr (le_of_lt (hB p hp))))
  unfold gstep
  simp only [cB, ↓reduceIte, cB2, List.insertIdx_zero]

/-- Tails sorted ascending split at `y` into those below `y`, those equal to `y`, and those
above. -/
lemma split3 {l : List (ℕ × ℕ)} (hl : l.Pairwise (fun e f => e.1 ≤ f.1)) (y : ℕ) :
    ∃ A1 A2 B, l = A1 ++ A2 ++ B ∧ (∀ e ∈ A1, e.1 < y) ∧ (∀ e ∈ A2, e.1 = y) ∧
      ∀ e ∈ B, y < e.1 := by
  induction l with
  | nil => exact ⟨[], [], [], rfl, by simp, by simp, by simp⟩
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨A1, A2, B, rfl, h1, h2, h3⟩ := ih hl.2
    rcases lt_trichotomy e.1 y with h | h | h
    · refine ⟨e :: A1, A2, B, rfl, fun f hf => ?_, h2, h3⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h
      · exact h1 f hf
    · have hA1 : A1 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun f hf => by
        have := hl.1 f (by simp [hf])
        have := h1 f hf
        omega)
      subst hA1
      refine ⟨[], e :: A2, B, by simp, by simp, fun f hf => ?_, h3⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h
      · exact h2 f hf
    · have hA1 : A1 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun f hf => by
        have := hl.1 f (by simp [hf])
        have := h1 f hf
        omega)
      have hA2 : A2 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun f hf => by
        have := hl.1 f (by simp [hf])
        have := h2 f hf
        omega)
      subst hA1 hA2
      refine ⟨[], [], e :: B, by simp, by simp, by simp, fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h
      · exact h3 f hf

/-- On sorted tails with one at most `y`, a step joins the chain of the last such tail `e`: the
tails before `e` are at most `e`'s and those after it above `y`, and the new tails, still sorted,
are the old ones with `e`'s replaced by `y`. -/
lemma gstep_sorted {s : List (ℕ × ℕ) × ℕ} {y : ℕ} (hl : s.1.Pairwise (fun e f => e.1 ≤ f.1))
    (hex : ∃ e ∈ s.1, e.1 ≤ y) :
    ∃ A e B, s.1 = A ++ e :: B ∧ e.1 ≤ y ∧ (∀ f ∈ A, f.1 ≤ e.1) ∧ (∀ f ∈ B, y < f.1) ∧
      (gstep s y).1 = e.2 ∧ (gstep s y).2.2 = s.2 ∧
      ((gstep s y).2.1).Pairwise (fun e f => e.1 ≤ f.1) ∧
      ((gstep s y).2.1).Perm ((y, e.2) :: (A ++ B)) := by
  obtain ⟨l, n⟩ := s
  dsimp only at hl hex ⊢
  obtain ⟨A1, A2, B, rfl, h1, h2, h3⟩ := split3 hl y
  have hsA1 : A1.Pairwise (fun e f => e.1 ≤ f.1) :=
    hl.sublist ((List.sublist_append_left A1 A2).trans (List.sublist_append_left _ B))
  have hsB : B.Pairwise (fun e f => e.1 ≤ f.1) := hl.sublist (List.sublist_append_right _ B)
  rcases List.eq_nil_or_concat A2 with hA2 | ⟨A2', e, hA2⟩
  · subst hA2
    rcases List.eq_nil_or_concat A1 with hA1 | ⟨A1', e, hA1⟩
    · subst hA1
      exfalso
      obtain ⟨f, hf, hfy⟩ := hex
      have := h3 f (by simpa using hf)
      omega
    · subst hA1
      rw [List.concat_eq_append] at h1 hsA1 ⊢
      have he : e.1 < y := h1 e (by simp)
      have hA1' : ∀ f ∈ A1', f.1 < y := fun f hf => h1 f (by simp [hf])
      have hsA1' : A1'.Pairwise (fun e f => e.1 ≤ f.1) :=
        hsA1.sublist (List.sublist_append_left _ _)
      have hAe : ∀ f ∈ A1', f.1 ≤ e.1 :=
        fun f hf => (List.pairwise_append.mp hsA1).2.2 f hf e (by simp)
      have hstep : gstep (A1' ++ [e] ++ [] ++ B, n) y = (e.2, (A1' ++ (y, e.2) :: B, n)) := by
        have h := gstep_mid (A := A1') (B := B) (c := e.2) (n := n) hA1' he.le h3
        simpa using h
      refine ⟨A1', e, B, by simp, he.le, hAe, h3, by rw [hstep], by rw [hstep], ?_, ?_⟩
      · rw [hstep]
        refine List.pairwise_append.mpr ⟨hsA1', List.pairwise_cons.mpr
          ⟨fun f hf => (h3 f hf).le, hsB⟩, fun f hf g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (hA1' f hf).le
        · exact ((hA1' f hf).trans (h3 g hg)).le
      · rw [hstep]
        exact List.perm_middle
  · subst hA2
    rw [List.concat_eq_append] at h2 ⊢
    have he : e.1 = y := h2 e (by simp)
    have hA2' : ∀ f ∈ A2', f.1 = y := fun f hf => h2 f (by simp [hf])
    have hstep : gstep (A1 ++ (A2' ++ [e]) ++ B, n) y =
        (e.2, (A1 ++ (y, e.2) :: (A2' ++ B), n)) := by
      have h := gstep_tie (A1 := A1) (A2 := A2') (B := B) (c := e.2) (n := n) h1 hA2' he.le h3
      simpa using h
    refine ⟨A1 ++ A2', e, B, by simp, he.le, fun f hf => ?_, h3, by rw [hstep], by rw [hstep],
      ?_, ?_⟩
    · rcases List.mem_append.mp hf with hf | hf
      · rw [he]
        exact (h1 f hf).le
      · rw [he, hA2' f hf]
    · rw [hstep]
      have hsA2B : (A2' ++ B).Pairwise (fun e f => e.1 ≤ f.1) :=
        List.pairwise_append.mpr ⟨List.pairwise_of_forall_mem_list (fun a ha b hb => by
          rw [hA2' a ha, hA2' b hb]), hsB, fun a ha b hb => by
          rw [hA2' a ha]
          exact (h3 b hb).le⟩
      refine List.pairwise_append.mpr ⟨hsA1, List.pairwise_cons.mpr ⟨fun f hf => ?_, hsA2B⟩,
        fun f hf g hg => ?_⟩
      · rcases List.mem_append.mp hf with hf | hf
        · exact (hA2' f hf).ge
        · exact (h3 f hf).le
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact (h1 f hf).le
        · rcases List.mem_append.mp hg with hg | hg
          · rw [hA2' g hg]
            exact (h1 f hf).le
          · exact ((h1 f hf).trans (h3 g hg)).le
    · rw [hstep]
      have h := List.perm_middle (a := (y, e.2)) (l₁ := A1) (l₂ := A2' ++ B)
      rw [← List.append_assoc] at h
      exact h

/-- A step on sorted tails leaves the tuple's chain with tail `y`. -/
lemma mem_gstep {s : List (ℕ × ℕ) × ℕ} {y : ℕ} (hl : s.1.Pairwise (fun e f => e.1 ≤ f.1)) :
    (y, (gstep s y).1) ∈ (gstep s y).2.1 := by
  by_cases hex : ∃ e ∈ s.1, e.1 ≤ y
  · obtain ⟨A, e, B, -, -, -, -, hc, -, -, hperm⟩ := gstep_sorted hl hex
    rw [hperm.mem_iff, hc]
    exact List.mem_cons_self
  · simp only [not_exists, not_and, not_le] at hex
    rw [gstep_none hex]
    exact List.mem_cons_self

/-- Chains `n - 1` down to `0` with their tails `T`. -/
def stateOf (T : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => (T n, n) :: stateOf T n

/-- Chains `n - 1` down to `c + 1` with their tails `T`. -/
def stateAbove (T : ℕ → ℕ) (c : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => if c < n then (T n, n) :: stateAbove T c n else []

lemma stateOf_succ (T : ℕ → ℕ) (n : ℕ) : stateOf T (n + 1) = (T n, n) :: stateOf T n := rfl

lemma mem_stateOf {T : ℕ → ℕ} {n : ℕ} {p : ℕ × ℕ} (h : p ∈ stateOf T n) :
    p.2 < n ∧ p.1 = T p.2 := by
  induction n with
  | zero => simp [stateOf] at h
  | succ n ih =>
    rw [stateOf_succ, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Nat.lt_succ_self n, rfl⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨by omega, h2⟩

lemma mem_stateAbove {T : ℕ → ℕ} {c n : ℕ} {p : ℕ × ℕ} (h : p ∈ stateAbove T c n) :
    c < p.2 ∧ p.2 < n ∧ p.1 = T p.2 := by
  induction n with
  | zero => simp [stateAbove] at h
  | succ n ih =>
    unfold stateAbove at h
    split_ifs at h with hc
    · rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨hc, Nat.lt_succ_self n, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := ih h
        exact ⟨h1, by omega, h3⟩
    · simp at h

lemma stateOf_split (T : ℕ → ℕ) {c n : ℕ} (h : c < n) :
    stateOf T n = stateAbove T c n ++ (T c, c) :: stateOf T c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge c n with hc | hc
    · rw [stateOf_succ, ih hc]
      simp only [stateAbove, hc, ↓reduceIte, List.cons_append]
    · have hcn : c = n := by omega
      subst hcn
      simp only [stateOf_succ, stateAbove, lt_irrefl, ↓reduceIte, List.nil_append]

lemma stateOf_congr {T T' : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, T k = T' k) :
    stateOf T n = stateOf T' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateOf_succ, stateOf_succ, h n (Nat.lt_succ_self n),
      ih (fun k hk => h k (by omega))]

lemma stateAbove_congr {T T' : ℕ → ℕ} {c n : ℕ} (h : ∀ k, c < k → k < n → T k = T' k) :
    stateAbove T c n = stateAbove T' c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold stateAbove
    split_ifs with hc
    · rw [h n hc (Nat.lt_succ_self n), ih (fun k hk1 hk2 => h k hk1 (by omega))]
    · rfl

/-- When the tails fall strictly as the chain number rises, a tuple joins the first chain whose
tail is at most `y`, and that tail becomes `y`. -/
theorem gstep_join {T : ℕ → ℕ} {n c y : ℕ} (hc : c < n)
    (hanti : ∀ k, k + 1 < n → T (k + 1) < T k) (hle : T c ≤ y) (hlt : ∀ k < c, y < T k) :
    gstep (stateOf T n, n) y = (c, (stateOf (Function.update T c y) n, n)) := by
  have habove : ∀ k, c < k → k < n → T k < T c := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_ge c k with h | h
      · exact lt_trans (hanti k hk2) (ih h (by omega))
      · have hck : c = k := by omega
        subst hck
        exact hanti c hk2
  rw [stateOf_split T hc, stateOf_split _ hc, Function.update_self,
    stateAbove_congr (T := Function.update T c y) (T' := T)
      (fun k hk _ => Function.update_of_ne (by omega) _ _),
    stateOf_congr (T := Function.update T c y) (T' := T)
      (fun k hk => Function.update_of_ne (by omega) _ _)]
  exact gstep_mid (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := mem_stateAbove hp
      have := habove p.2 h1 h2
      omega) hle (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_stateOf hp
      have := hlt p.2 h1
      omega)

/-- When every tail is above `y`, the tuple opens chain `n`. -/
theorem gstep_new {T : ℕ → ℕ} {n y : ℕ} (hlt : ∀ k < n, y < T k) :
    gstep (stateOf T n, n) y = (n, (stateOf (Function.update T n y) (n + 1), n + 1)) := by
  rw [stateOf_succ, Function.update_self,
    stateOf_congr (T := Function.update T n y) (T' := T)
      (fun k hk => Function.update_of_ne (by omega) _ _)]
  exact gstep_none (s := (stateOf T n, n)) (fun p hp => by
    obtain ⟨h1, h2⟩ := mem_stateOf hp
    have := hlt p.2 h1
    omega)

/-- What the pass keeps true over a list `L` of tuples, its chains `A` and its state `S`: the
tails sorted with distinct chains below the chain count, each chain's tuples at most its tail in
the second value and pairwise comparable, and each tail the second value of one of its chain's
tuples. -/
structure GInv (L : List (ℕ × ℕ)) (A : List ℕ) (S : List (ℕ × ℕ) × ℕ) : Prop where
  length : A.length = L.length
  sorted : S.1.Pairwise (fun e f => e.1 ≤ f.1)
  nodup : (S.1.map Prod.snd).Nodup
  tail_lt : ∀ e ∈ S.1, e.2 < S.2
  chain_lt : ∀ pc ∈ L.zip A, pc.2 < S.2
  le_tail : ∀ pc ∈ L.zip A, ∀ e ∈ S.1, pc.2 = e.2 → pc.1.2 ≤ e.1
  comparable : ∀ pc ∈ L.zip A, ∀ pc' ∈ L.zip A, pc.2 = pc'.2 → Comparable pc.1 pc'.1
  tail_of : ∀ e ∈ S.1, ∃ pc ∈ L.zip A, pc.1.2 = e.1 ∧ pc.2 = e.2
  count_le : S.2 ≤ L.length

/-- `chain_partition` keeps `GInv` over a list in strictly increasing lexicographic order. -/
theorem ginv {L : List (ℕ × ℕ)} (hL : L.Pairwise LexLt) :
    GInv L (grun L ([], 0)).1 (grun L ([], 0)).2 := by
  induction L using List.reverseRecOn with
  | nil =>
    exact ⟨rfl, List.Pairwise.nil, List.nodup_nil, by simp [grun], by simp [grun],
      by simp [grun], by simp [grun], by simp [grun], le_rfl⟩
  | append_singleton pre q ih =>
    obtain ⟨hpre, -, hq⟩ := List.pairwise_append.mp hL
    have I := ih hpre
    rw [grun_snoc]
    dsimp only
    set S := (grun pre ([], 0)).2 with hS
    set A := (grun pre ([], 0)).1 with hA
    have hzip : (pre ++ [q]).zip (A ++ [(gstep S q.2).1]) =
        pre.zip A ++ [(q, (gstep S q.2).1)] := by
      rw [List.zip_append I.length.symm]
      rfl
    have hpq : ∀ p ∈ pre, p.1 ≤ q.1 := fun p hp => by
      have := hq p hp q (List.mem_singleton_self q)
      unfold LexLt at this
      omega
    by_cases hex : ∃ e ∈ S.1, e.1 ≤ q.2
    · obtain ⟨Al, e, B, hSe, hey, hAl, hB, hc, hn, hsort, hperm⟩ := gstep_sorted I.sorted hex
      have he : e ∈ S.1 := by rw [hSe]; simp
      have hnd : (S.1.map Prod.snd).Nodup := I.nodup
      rw [hSe, List.map_append, List.map_cons] at hnd
      have hneA : ∀ f ∈ Al, f.2 ≠ e.2 := fun f hf h => by
        have := (List.nodup_append.mp hnd).2.2 f.2 (List.mem_map_of_mem hf) e.2
          List.mem_cons_self
        exact this h
      have hneB : ∀ f ∈ B, f.2 ≠ e.2 := fun f hf h => by
        have := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
        exact this (h ▸ List.mem_map_of_mem hf)
      have hmemS : ∀ f, f ∈ Al ∨ f ∈ B → f ∈ S.1 := fun f hf => by
        rw [hSe]
        rcases hf with hf | hf <;> simp [hf]
      have hmem : ∀ f, f ∈ (gstep S q.2).2.1 → f = (q.2, e.2) ∨ f ∈ Al ∨ f ∈ B := fun f hf => by
        have := hperm.mem_iff.mp hf
        simpa [List.mem_cons, List.mem_append] using this
      refine ⟨by simp [I.length], hsort, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [(hperm.map Prod.snd).nodup_iff, List.map_cons, List.map_append]
        refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
        · rcases List.mem_append.mp h with h | h
          · exact (List.nodup_append.mp hnd).2.2 _ h e.2 List.mem_cons_self rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h
        · refine List.nodup_append.mpr ⟨(List.nodup_append.mp hnd).1,
            (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2, fun a ha b hb => ?_⟩
          exact (List.nodup_append.mp hnd).2.2 a ha b (List.mem_cons_of_mem _ hb)
      · intro f hf
        rw [hn]
        rcases hmem f hf with rfl | hf | hf
        · exact I.tail_lt e he
        · exact I.tail_lt f (hmemS f (Or.inl hf))
        · exact I.tail_lt f (hmemS f (Or.inr hf))
      · intro pc hpc
        rw [hn]
        rcases List.mem_append.mp (hzip ▸ hpc) with hpc | hpc
        · exact I.chain_lt pc hpc
        · rw [List.mem_singleton] at hpc
          subst hpc
          rw [hc]
          exact I.tail_lt e he
      · intro pc hpc f hf hpf
        rcases List.mem_append.mp (hzip ▸ hpc) with hpc | hpc
        · rcases hmem f hf with rfl | hf' | hf'
          · exact (I.le_tail pc hpc e he hpf).trans hey
          · exact I.le_tail pc hpc f (hmemS f (Or.inl hf')) hpf
          · exact I.le_tail pc hpc f (hmemS f (Or.inr hf')) hpf
        · rw [List.mem_singleton] at hpc
          subst hpc
          rcases hmem f hf with rfl | hf' | hf'
          · exact le_rfl
          · exact absurd (hpf.symm.trans hc) (hneA f hf')
          · exact absurd (hpf.symm.trans hc) (hneB f hf')
      · intro pc hpc pc' hpc' hpp
        have side : ∀ p ∈ pre.zip A, p.2 = (gstep S q.2).1 → Comparable p.1 q := fun p hp hpe => by
          have h1 := hpq p.1 (List.of_mem_zip hp).1
          have h2 := I.le_tail p hp e he (hpe.trans hc)
          exact Or.inl ⟨h1, h2.trans hey⟩
        rcases List.mem_append.mp (hzip ▸ hpc) with hpc | hpc <;>
          rcases List.mem_append.mp (hzip ▸ hpc') with hpc' | hpc'
        · exact I.comparable pc hpc pc' hpc' hpp
        · rw [List.mem_singleton] at hpc'
          subst hpc'
          exact side pc hpc hpp
        · rw [List.mem_singleton] at hpc
          subst hpc
          have := side pc' hpc' hpp.symm
          unfold Comparable at this ⊢
          exact this.symm
        · rw [List.mem_singleton] at hpc hpc'
          subst hpc hpc'
          exact Or.inl ⟨le_rfl, le_rfl⟩
      · intro f hf
        rcases hmem f hf with rfl | hf' | hf'
        · exact ⟨(q, (gstep S q.2).1), by rw [hzip]; simp, rfl, hc⟩
        · obtain ⟨pc, hpc, h1, h2⟩ := I.tail_of f (hmemS f (Or.inl hf'))
          exact ⟨pc, by rw [hzip]; exact List.mem_append_left _ hpc, h1, h2⟩
        · obtain ⟨pc, hpc, h1, h2⟩ := I.tail_of f (hmemS f (Or.inr hf'))
          exact ⟨pc, by rw [hzip]; exact List.mem_append_left _ hpc, h1, h2⟩
      · rw [hn, List.length_append]
        exact I.count_le.trans (Nat.le_add_right _ _)
    · simp only [not_exists, not_and, not_le] at hex
      have hnew := gstep_none (s := S) hex
      rw [hnew] at hzip ⊢
      dsimp only at hzip ⊢
      refine ⟨by simp [I.length], List.pairwise_cons.mpr ⟨fun f hf => (hex f hf).le, I.sorted⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons]
        exact List.nodup_cons.mpr ⟨fun h => by
          obtain ⟨f, hf, hfe⟩ := List.mem_map.mp h
          have := I.tail_lt f hf
          omega, I.nodup⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (I.tail_lt f hf)
      · intro pc hpc
        rcases List.mem_append.mp (hzip ▸ hpc) with hpc | hpc
        · exact Nat.lt_succ_of_lt (I.chain_lt pc hpc)
        · rw [List.mem_singleton] at hpc
          subst hpc
          exact Nat.lt_succ_self _
      · intro pc hpc f hf hpf
        rcases List.mem_append.mp (hzip ▸ hpc) with hpc | hpc <;>
          rcases List.mem_cons.mp hf with rfl | hf
        · have := I.chain_lt pc hpc
          dsimp only at hpf
          omega
        · exact I.le_tail pc hpc f hf hpf
        · rw [List.mem_singleton] at hpc
          subst hpc
          exact le_rfl
        · rw [List.mem_singleton] at hpc
          subst hpc
          have := I.tail_lt f hf
          dsimp only at hpf
          omega
      · intro pc hpc pc' hpc' hpp
        rcases List.mem_append.mp (hzip ▸ hpc) with hpc | hpc <;>
          rcases List.mem_append.mp (hzip ▸ hpc') with hpc' | hpc'
        · exact I.comparable pc hpc pc' hpc' hpp
        · rw [List.mem_singleton] at hpc'
          subst hpc'
          have := I.chain_lt pc hpc
          dsimp only at hpp
          omega
        · rw [List.mem_singleton] at hpc
          subst hpc
          have := I.chain_lt pc' hpc'
          dsimp only at hpp
          omega
        · rw [List.mem_singleton] at hpc hpc'
          subst hpc hpc'
          exact Or.inl ⟨le_rfl, le_rfl⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨(q, S.2), by rw [hzip]; simp, rfl, rfl⟩
        · obtain ⟨pc, hpc, h1, h2⟩ := I.tail_of f hf
          exact ⟨pc, by rw [hzip]; exact List.mem_append_left _ hpc, h1, h2⟩
      · rw [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ I.count_le

/-- The chain `chain_partition` puts `t` in, on the list `L`. -/
def chainIn (L : List (ℕ × ℕ)) (t : ℕ × ℕ) : ℕ := (grun L ([], 0)).1.getD (L.idxOf t) 0

lemma mem_zip_chainIn {L : List (ℕ × ℕ)} (hL : L.Pairwise LexLt) {t : ℕ × ℕ} (ht : t ∈ L) :
    (t, chainIn L t) ∈ L.zip (grun L ([], 0)).1 := by
  have hlen := (ginv hL).length
  have hi : L.idxOf t < L.length := List.idxOf_lt_length_iff.mpr ht
  have hi' : L.idxOf t < (L.zip (grun L ([], 0)).1).length := by
    rw [List.length_zip, hlen, min_self]
    exact hi
  rw [List.mem_iff_getElem]
  refine ⟨L.idxOf t, hi', ?_⟩
  rw [List.getElem_zip, List.getElem_idxOf hi]
  unfold chainIn
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]

/-- On a list without repeats each tuple has one chain. -/
lemma chainIn_eq_of_mem {L : List (ℕ × ℕ)} (hL : L.Pairwise LexLt) {t : ℕ × ℕ} {c : ℕ}
    (h : (t, c) ∈ L.zip (grun L ([], 0)).1) : chainIn L t = c := by
  have hlen := (ginv hL).length
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip] at he
  have hiL : i < L.length := by rw [List.length_zip] at hi; omega
  have hiA : i < (grun L ([], 0)).1.length := by rw [List.length_zip] at hi; omega
  have h1 : L[i] = t := congrArg Prod.fst he
  have h2 : (grun L ([], 0)).1[i] = c := congrArg Prod.snd he
  have hidx : L.idxOf t = i := by
    rw [← h1]
    exact hL.nodup.idxOf_getElem i hiL
  unfold chainIn
  rw [hidx, List.getD_eq_getElem _ _ hiA, h2]

/-- When the pass's chains are a function `g` of the tuples, `g` gives each tuple's chain. -/
lemma chainIn_of_map {L : List (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} (hg : (grun L ([], 0)).1 = L.map g)
    {t : ℕ × ℕ} (ht : t ∈ L) : chainIn L t = g t := by
  have hi : L.idxOf t < L.length := List.idxOf_lt_length_iff.mpr ht
  unfold chainIn
  rw [hg, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
    List.getElem_idxOf hi]

/-- `chain_partition` on a list in strictly increasing lexicographic order makes chains: tuples in
one chain are comparable. -/
theorem chainIn_comparable {L : List (ℕ × ℕ)} (hL : L.Pairwise LexLt) {t t' : ℕ × ℕ}
    (ht : t ∈ L) (ht' : t' ∈ L) (h : chainIn L t = chainIn L t') : Comparable t t' :=
  (ginv hL).comparable _ (mem_zip_chainIn hL ht) _ (mem_zip_chainIn hL ht') h

/-- Chain numbers stay below the number of tuples. -/
theorem chainIn_lt {L : List (ℕ × ℕ)} (hL : L.Pairwise LexLt) {t : ℕ × ℕ} (ht : t ∈ L) :
    chainIn L t < L.length :=
  lt_of_lt_of_le ((ginv hL).chain_lt _ (mem_zip_chainIn hL ht)) (ginv hL).count_le

/-- Two neighbours in the list, the second's second value at least the first's, and no earlier
tuple's second value equal to the first's or between the two, go in one chain: the first leaves
its chain with the only tail in that range. -/
theorem chainIn_next {L pre post : List (ℕ × ℕ)} {a b : ℕ × ℕ} (hL : L.Pairwise LexLt)
    (hsplit : L = pre ++ a :: b :: post) (hab : a.2 ≤ b.2)
    (hfresh : ∀ p ∈ pre, p.2 ≠ a.2 ∧ ¬ (a.2 < p.2 ∧ p.2 ≤ b.2)) :
    chainIn L b = chainIn L a := by
  have hpa : (pre ++ [a]).Pairwise LexLt := by
    rw [hsplit] at hL
    exact hL.sublist (by simp)
  have I := ginv hpa
  set S1 := (grun (pre ++ [a]) ([], 0)).2 with hS1
  set A1 := (grun (pre ++ [a]) ([], 0)).1 with hA1
  have hA1' : A1 = (grun pre ([], 0)).1 ++ [(gstep (grun pre ([], 0)).2 a.2).1] := by
    rw [hA1, grun_snoc]
  have hS1' : S1 = (gstep (grun pre ([], 0)).2 a.2).2 := by
    rw [hS1, grun_snoc]
  have hsortpre := (ginv (hpa.sublist (List.sublist_append_left pre [a]))).sorted
  have hmemA : (a.2, (gstep (grun pre ([], 0)).2 a.2).1) ∈ S1.1 := by
    rw [hS1']
    exact mem_gstep hsortpre
  have hex : ∃ e ∈ S1.1, e.1 ≤ b.2 := ⟨_, hmemA, hab⟩
  obtain ⟨Al, e, B, hSe, hey, hAl, hB, hc, -, -, -⟩ := gstep_sorted I.sorted hex
  have he : e = (a.2, (gstep (grun pre ([], 0)).2 a.2).1) := by
    have he1 : e ∈ S1.1 := by rw [hSe]; simp
    obtain ⟨pc, hpc, h1, h2⟩ := I.tail_of e he1
    have hlen := (ginv (hpa.sublist (List.sublist_append_left pre [a]))).length
    rw [hA1', List.zip_append hlen.symm] at hpc
    rcases List.mem_append.mp hpc with hpc | hpc
    · exfalso
      have hp := (List.of_mem_zip hpc).1
      obtain ⟨hne, hnot⟩ := hfresh pc.1 hp
      have hlt : e.1 < a.2 := by omega
      have hmA' := hmemA
      rw [hSe] at hmA'
      rcases List.mem_append.mp hmA' with h | h
      · have := hAl _ h
        dsimp only at this
        omega
      · rcases List.mem_cons.mp h with h | h
        · rw [← h] at hlt
          dsimp only at hlt
          omega
        · have := hB _ h
          dsimp only at this
          omega
    · rw [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hpc
      subst hpc
      exact Prod.ext h1.symm h2.symm
  have hgrun : (grun L ([], 0)).1 = A1 ++ (gstep S1 b.2).1 ::
      (grun post (gstep S1 b.2).2).1 := by
    rw [hsplit, show pre ++ a :: b :: post = (pre ++ [a]) ++ b :: post by simp, grun_append]
    rfl
  have hlen1 : A1.length = (pre ++ [a]).length := I.length
  have hzip : L.zip (grun L ([], 0)).1 = (pre ++ [a]).zip A1 ++
      (b, (gstep S1 b.2).1) :: post.zip (grun post (gstep S1 b.2).2).1 := by
    rw [hgrun, hsplit, show pre ++ a :: b :: post = (pre ++ [a]) ++ b :: post by simp,
      List.zip_append hlen1.symm]
    rfl
  have hb : chainIn L b = (gstep S1 b.2).1 :=
    chainIn_eq_of_mem hL (by rw [hzip]; simp)
  have ha : chainIn L a = (gstep (grun pre ([], 0)).2 a.2).1 := by
    refine chainIn_eq_of_mem hL ?_
    rw [hzip, hA1']
    have hlen0 := (ginv (hpa.sublist (List.sublist_append_left pre [a]))).length
    rw [List.zip_append hlen0.symm]
    simp
  rw [hb, ha, hc, he]

/-- From one chain whose tail is at most every second value, a list whose second values never fall
stays in that chain. -/
lemma grun_one : ∀ (t : ℕ) (L : List (ℕ × ℕ)), (∀ p ∈ L, t ≤ p.2) →
    L.Pairwise (fun a b => a.2 ≤ b.2) → (grun L ([(t, 0)], 1)).1 = L.map (fun _ => 0)
  | _, [], _, _ => rfl
  | t, p :: L, ht, hL => by
    have hstep : gstep ([(t, 0)], 1) p.2 = (0, ([(p.2, 0)], 1)) := by
      have h := gstep_mid (A := []) (B := []) (t := t) (c := 0) (n := 1) (y := p.2)
        (by simp) (ht p List.mem_cons_self) (by simp)
      simpa using h
    simp only [grun, hstep, List.map_cons]
    rw [grun_one p.2 L (fun q hq => (List.pairwise_cons.mp hL).1 q hq)
      (List.pairwise_cons.mp hL).2]

/-- A list whose second values never fall goes into one chain. -/
lemma grun_mono : ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.2 ≤ b.2) →
    (grun L ([], 0)).1 = L.map (fun _ => 0)
  | [], _ => rfl
  | p :: L, hL => by
    have hstep : gstep ([], 0) p.2 = (0, ([(p.2, 0)], 1)) := gstep_none (by simp)
    simp only [grun, hstep, List.map_cons]
    rw [grun_one p.2 L (fun q hq => (List.pairwise_cons.mp hL).1 q hq)
      (List.pairwise_cons.mp hL).2]

/-- A relation whose second value never falls along the lexicographic order is one chain under
`chain_partition`, chain `0`. -/
theorem chainIn_eq_zero_of_mono {R : Finset (ℕ × ℕ)}
    (h : ∀ a ∈ R, ∀ b ∈ R, LexLt a b → a.2 ≤ b.2) {t : ℕ × ℕ} (ht : t ∈ R) :
    chainIn (sortedList R) t = 0 := by
  have hp : (sortedList R).Pairwise (fun a b => a.2 ≤ b.2) :=
    (sortedList_lexLt R).imp_of_mem (fun {a b} ha hb hab =>
      h a (mem_sortedList.mp ha) b (mem_sortedList.mp hb) hab)
  exact chainIn_of_map (grun_mono _ hp) (mem_sortedList.mpr ht)

/-- After `a`, a run of tuples with second values below `a`'s joins chains other than `a`'s and
leaves `a`'s tail in place. -/
lemma grun_below {pre mid : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hL : (pre ++ [a] ++ mid).Pairwise LexLt) (hmid : ∀ p ∈ mid, p.2 < a.2) :
    (a.2, (gstep (grun pre ([], 0)).2 a.2).1) ∈ (grun mid (grun (pre ++ [a]) ([], 0)).2).2.1 ∧
      ∀ c ∈ (grun mid (grun (pre ++ [a]) ([], 0)).2).1,
        c ≠ (gstep (grun pre ([], 0)).2 a.2).1 := by
  induction mid using List.reverseRecOn with
  | nil =>
    have hpre : pre.Pairwise LexLt :=
      hL.sublist ((List.sublist_append_left pre [a]).trans (List.sublist_append_left _ []))
    refine ⟨?_, by simp [grun]⟩
    change _ ∈ (grun (pre ++ [a]) ([], 0)).2.1
    rw [grun_snoc pre a]
    exact mem_gstep (ginv hpre).sorted
  | append_singleton m q ih =>
    have hm : (pre ++ [a] ++ m).Pairwise LexLt :=
      hL.sublist ((List.sublist_append_left m [q]).append_left _)
    obtain ⟨hin, hne⟩ := ih hm (fun p hp => hmid p (by simp [hp]))
    have hq : q.2 < a.2 := hmid q (by simp)
    have I := ginv hm
    have hS : (grun (pre ++ [a] ++ m) ([], 0)).2 = (grun m (grun (pre ++ [a]) ([], 0)).2).2 := by
      rw [grun_append (pre ++ [a]) m]
    have hsorted := I.sorted
    have hnodup := I.nodup
    have htail := I.tail_lt
    rw [hS] at hsorted hnodup htail
    rw [grun_snoc m q]
    dsimp only
    by_cases hex : ∃ e ∈ (grun m (grun (pre ++ [a]) ([], 0)).2).2.1, e.1 ≤ q.2
    · obtain ⟨A, e, B, hSe, hey, -, -, hce, -, -, hperm⟩ := gstep_sorted hsorted hex
      have he : e ∈ (grun m (grun (pre ++ [a]) ([], 0)).2).2.1 := by rw [hSe]; simp
      have hne_e : (a.2, (gstep (grun pre ([], 0)).2 a.2).1) ≠ e := fun h => by
        rw [← h] at hey
        dsimp only at hey
        omega
      have hinAB : (a.2, (gstep (grun pre ([], 0)).2 a.2).1) ∈ A ++ B := by
        have h := hin
        rw [hSe] at h
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h hne_e
          · exact List.mem_append_right _ h
      refine ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ hinAB), fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hne c hc
      · rw [List.mem_singleton] at hc
        rw [hc, hce]
        exact fun h => hne_e (List.inj_on_of_nodup_map hnodup hin he h.symm)
    · simp only [not_exists, not_and, not_le] at hex
      rw [gstep_none hex]
      refine ⟨List.mem_cons_of_mem _ hin, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hne c hc
      · rw [List.mem_singleton] at hc
        have := htail _ hin
        dsimp only at this hc
        omega

/-- A tuple `b` later in the list than `a`, every tuple between them below `a` in the second value,
`b`'s second value at least `a`'s, and no tuple before `a` with second value equal to `a`'s or
between the two: `b` joins `a`'s chain, and no tuple between them does. -/
theorem chainIn_jump {L pre mid post : List (ℕ × ℕ)} {a b : ℕ × ℕ} (hL : L.Pairwise LexLt)
    (hsplit : L = pre ++ [a] ++ mid ++ b :: post) (hab : a.2 ≤ b.2)
    (hmid : ∀ p ∈ mid, p.2 < a.2)
    (hfresh : ∀ p ∈ pre, p.2 ≠ a.2 ∧ ¬ (a.2 < p.2 ∧ p.2 ≤ b.2)) :
    chainIn L b = chainIn L a ∧ ∀ p ∈ mid, chainIn L p ≠ chainIn L a := by
  have hPm : (pre ++ [a] ++ mid).Pairwise LexLt := by
    rw [hsplit] at hL
    exact hL.sublist (List.sublist_append_left _ _)
  obtain ⟨hin, hne⟩ := grun_below hPm hmid
  have I := ginv hPm
  have hS : (grun (pre ++ [a] ++ mid) ([], 0)).2 = (grun mid (grun (pre ++ [a]) ([], 0)).2).2 := by
    rw [grun_append (pre ++ [a]) mid]
  have hsorted := I.sorted
  have hnodup := I.nodup
  rw [hS] at hsorted hnodup
  have ha_mem : (a, (gstep (grun pre ([], 0)).2 a.2).1) ∈
      (pre ++ [a]).zip (grun (pre ++ [a]) ([], 0)).1 := by
    rw [grun_snoc pre a]
    dsimp only
    rw [List.zip_append (grun_length pre ([], 0)).symm]
    simp
  have hzipLm : (pre ++ [a] ++ mid).zip (grun (pre ++ [a] ++ mid) ([], 0)).1 =
      (pre ++ [a]).zip (grun (pre ++ [a]) ([], 0)).1 ++
        mid.zip (grun mid (grun (pre ++ [a]) ([], 0)).2).1 := by
    rw [grun_append (pre ++ [a]) mid]
    exact List.zip_append (grun_length _ _).symm
  have hex : ∃ e ∈ (grun mid (grun (pre ++ [a]) ([], 0)).2).2.1, e.1 ≤ b.2 := ⟨_, hin, hab⟩
  obtain ⟨A, e, B, hSe, hey, hA, hB, hce, -, -, -⟩ := gstep_sorted hsorted hex
  have he1 : e ∈ (grun mid (grun (pre ++ [a]) ([], 0)).2).2.1 := by rw [hSe]; simp
  have he : e = (a.2, (gstep (grun pre ([], 0)).2 a.2).1) := by
    by_contra hne_e
    have hinA : (a.2, (gstep (grun pre ([], 0)).2 a.2).1) ∈ A := by
      have h := hin
      rw [hSe] at h
      rcases List.mem_append.mp h with h | h
      · exact h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hne_e
        · have := hB _ h
          dsimp only at this
          omega
    have hae : a.2 ≤ e.1 := hA _ hinA
    obtain ⟨⟨t, d⟩, hpc, h1, h2⟩ := I.tail_of e (by rw [hS]; exact he1)
    dsimp only at h1 h2
    rcases List.mem_append.mp (List.of_mem_zip hpc).1 with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨hne1, hnot⟩ := hfresh t hp
        omega
      · rw [List.mem_singleton] at hp
        subst hp
        have hc1 := chainIn_eq_of_mem hPm hpc
        have hc2 := chainIn_eq_of_mem hPm (by rw [hzipLm]; exact List.mem_append_left _ ha_mem)
        exact hne_e (List.inj_on_of_nodup_map hnodup he1 hin (by
          change e.2 = (gstep (grun pre ([], 0)).2 t.2).1
          rw [← h2, ← hc1, hc2]))
    · have := hmid t hp
      omega
  have hgrunL : (grun L ([], 0)).1 = (grun (pre ++ [a]) ([], 0)).1 ++
      (grun mid (grun (pre ++ [a]) ([], 0)).2).1 ++
        (gstep (grun mid (grun (pre ++ [a]) ([], 0)).2).2 b.2).1 ::
          (grun post (gstep (grun mid (grun (pre ++ [a]) ([], 0)).2).2 b.2).2).1 := by
    rw [hsplit, grun_append (pre ++ [a] ++ mid) (b :: post), grun_append (pre ++ [a]) mid]
    rfl
  have hzipL : L.zip (grun L ([], 0)).1 = (pre ++ [a]).zip (grun (pre ++ [a]) ([], 0)).1 ++
      mid.zip (grun mid (grun (pre ++ [a]) ([], 0)).2).1 ++
        (b, (gstep (grun mid (grun (pre ++ [a]) ([], 0)).2).2 b.2).1) ::
          post.zip (grun post (gstep (grun mid (grun (pre ++ [a]) ([], 0)).2).2 b.2).2).1 := by
    have hl1 : (pre ++ [a] ++ mid).length = ((grun (pre ++ [a]) ([], 0)).1 ++
        (grun mid (grun (pre ++ [a]) ([], 0)).2).1).length := by
      simp only [List.length_append, grun_length]
    rw [hgrunL, hsplit, List.zip_append hl1, List.zip_append (grun_length _ _).symm]
    rfl
  have hca : chainIn L a = (gstep (grun pre ([], 0)).2 a.2).1 :=
    chainIn_eq_of_mem hL (by
      rw [hzipL]
      exact List.mem_append_left _ (List.mem_append_left _ ha_mem))
  have hcb : chainIn L b = (gstep (grun mid (grun (pre ++ [a]) ([], 0)).2).2 b.2).1 :=
    chainIn_eq_of_mem hL (by rw [hzipL]; simp)
  refine ⟨by rw [hcb, hca, hce, he], fun p hp => ?_⟩
  rw [hca]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hY : (grun mid (grun (pre ++ [a]) ([], 0)).2).1.length = mid.length := grun_length _ _
  have hmemj : (mid[j], (grun mid (grun (pre ++ [a]) ([], 0)).2).1[j]'(by omega)) ∈
      L.zip (grun L ([], 0)).1 := by
    rw [hzipL]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
  rw [chainIn_eq_of_mem hL hmemj]
  exact hne _ (List.getElem_mem _)

end Greedy

end BaseMonoidLattice
