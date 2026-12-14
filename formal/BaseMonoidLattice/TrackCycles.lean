/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Pairwise agreement and global synchronization: track cycles

`docs/MULTI_BASE_LATTICE.md`, "Geometry of tracks": with general sharing, pairwise agreement of the
tracks' words implies one global synchronization for every input exactly when the hypergraph of
shared letters has no cycle of the right kind.

Track `i` holds the letters `A i` and a word over them (`Over`). The words agree pairwise when
every two tracks project alike onto their shared letters (`Agree`), and they synchronize globally
when one combined input projects onto every track's word (`Global`). A track cycle is a list of
three or more distinct letters, each consecutive two (cyclically) in a common track, with no track
holding more than two of them or two that are not consecutive (`TrackCycle`). Given one, the
letters once each, in the cycle's order on every track but reversed on the closing pair, agree
pairwise and synchronize in no combined input (`no_global_of_cycle`): the combined input would
order the letters around the cycle.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace TrackCycles

variable {α ι : Type*} [DecidableEq α] (A : ι → Finset α)

/-- Each track's word uses its track's letters. -/
def Over (w : ι → List α) : Prop := ∀ i, ∀ x ∈ w i, x ∈ A i

/-- Pairwise agreement: every two tracks project alike onto their shared letters. -/
def Agree (w : ι → List α) : Prop := ∀ i j, (w i).filter (· ∈ A j) = (w j).filter (· ∈ A i)

/-- One global synchronization: a combined input projecting onto every track's word. -/
def Global (w : ι → List α) : Prop := ∃ u : List α, ∀ i, u.filter (· ∈ A i) = w i

/-- A track cycle: three or more distinct letters in a cyclic order, each consecutive two in a
common track, and no track holding more than two of them or two that are not consecutive. -/
def TrackCycle (xs : List α) : Prop :=
  xs.Nodup ∧ 3 ≤ xs.length ∧
    (∀ k (hk : k + 1 < xs.length), ∃ i, xs[k] ∈ A i ∧ xs[k + 1] ∈ A i) ∧
    (∃ i, ∃ h : 0 < xs.length, xs[0] ∈ A i ∧ xs[xs.length - 1] ∈ A i) ∧
    ∀ i p q (hp : p < xs.length) (hq : q < xs.length), p < q → xs[p] ∈ A i → xs[q] ∈ A i →
      (q = p + 1 ∨ (p = 0 ∧ q = xs.length - 1)) ∧ ∀ r (hr : r < xs.length), xs[r] ∈ A i →
        r = p ∨ r = q

/-- A filter keeps the order of the first occurrences of what it keeps. -/
lemma idxOf_filter_lt_iff (p : α → Bool) {a b : α} (hab : a ≠ b) (ha : p a) (hb : p b) :
    ∀ l : List α, a ∈ l → b ∈ l →
      (l.idxOf a < l.idxOf b ↔ (l.filter p).idxOf a < (l.filter p).idxOf b) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons c t ih =>
    intro hal hbl
    by_cases hca : c = a
    · subst hca
      simp [ha, hab]
    · by_cases hcb : c = b
      · subst hcb
        simp [hb, hca]
      · have hat : a ∈ t := (List.mem_cons.mp hal).resolve_left (Ne.symm hca)
        have hbt : b ∈ t := (List.mem_cons.mp hbl).resolve_left (Ne.symm hcb)
        by_cases hpc : p c <;> simp [hpc, hca, hcb, ih hat hbt]

omit [DecidableEq α] in
/-- A combined input whose projection is `[a, b]` holds `a` first. -/
lemma idxOf_lt_of_filter [DecidableEq α] {u : List α} {p : α → Bool} {a b : α} (hab : a ≠ b)
    (h : u.filter p = [a, b]) : u.idxOf a < u.idxOf b := by
  have ha : a ∈ u.filter p := by rw [h]; simp
  have hb : b ∈ u.filter p := by rw [h]; simp
  rw [idxOf_filter_lt_iff p hab (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2 u
    (List.mem_of_mem_filter ha) (List.mem_of_mem_filter hb), h]
  simp [hab]

omit [DecidableEq α] in
/-- A distinct list whose kept elements are all `a`, and which keeps `a`, keeps just `[a]`. -/
lemma filter_eq_single {xs : List α} (hnd : xs.Nodup) {q : α → Bool} {a : α} (ha : a ∈ xs)
    (hqa : q a) (honly : ∀ y ∈ xs, q y → y = a) : xs.filter q = [a] := by
  have hnd' := hnd.filter q
  have hmem : a ∈ xs.filter q := List.mem_filter.mpr ⟨ha, hqa⟩
  have hall : ∀ y ∈ xs.filter q, y = a := fun y hy =>
    honly y (List.mem_of_mem_filter hy) (List.mem_filter.mp hy).2
  generalize xs.filter q = l at hnd' hmem hall
  rcases l with _ | ⟨b, t⟩
  · simp at hmem
  · have hb : b = a := hall b List.mem_cons_self
    subst hb
    have ht : t = [] := by
      rcases t with _ | ⟨c, t'⟩
      · rfl
      · exfalso
        have hc : c = b := hall c (by simp)
        subst hc
        simp at hnd'
    rw [ht]

omit [DecidableEq α] in
/-- A distinct list keeps exactly two consecutive elements when only they qualify. -/
lemma filter_eq_pair {xs : List α} (hnd : xs.Nodup) {q : α → Bool} {k : ℕ}
    (hk : k + 1 < xs.length) (hq₁ : q xs[k]) (hq₂ : q xs[k + 1])
    (honly : ∀ r (hr : r < xs.length), q xs[r] → r = k ∨ r = k + 1) :
    xs.filter q = [xs[k], xs[k + 1]] := by
  have hsub : List.Sublist [xs[k], xs[k + 1]] (xs.filter q) := by
    have h1 : List.Sublist [xs[k], xs[k + 1]] xs := by
      refine List.Sublist.trans ?_ (List.drop_sublist k xs)
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      exact ((List.nil_sublist _).cons_cons _).cons_cons _
    simpa [hq₁, hq₂] using h1.filter q
  have hlen : (xs.filter q).length ≤ 2 := by
    classical
    have hsubset : (xs.filter q).toFinset ⊆ {xs[k], xs[k + 1]} := by
      intro y hy
      obtain ⟨hyx, hqy⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hyx
      rcases honly r hr hqy with rfl | rfl <;> simp
    rw [← List.toFinset_card_of_nodup (hnd.filter q)]
    exact le_trans (Finset.card_le_card hsubset) (Finset.card_le_two)
  exact (hsub.eq_of_length_le hlen).symm

/-- A track cycle gives words that agree pairwise and synchronize in no combined input: the
letters once each, in the cycle's order on every track but reversed on the closing pair. -/
theorem no_global_of_cycle {xs : List α} (hc : TrackCycle A xs) :
    ∃ w : ι → List α, Over A w ∧ Agree A w ∧ ¬ Global A w := by
  classical
  obtain ⟨hnd, hlen, hcons, ⟨i₀, h0, hi₀0, hi₀l⟩, honly⟩ := hc
  have hl : xs.length - 1 < xs.length := by omega
  have hne : xs[0] ≠ xs[xs.length - 1] := by
    intro h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega
  -- On a track holding both ends, the cycle's letters are just the ends.
  have hends : ∀ i, xs[0] ∈ A i → xs[xs.length - 1] ∈ A i →
      ∀ r (hr : r < xs.length), xs[r] ∈ A i → r = 0 ∨ r = xs.length - 1 :=
    fun i ha hb r hr hri => (honly i 0 (xs.length - 1) h0 hl (by omega) ha hb).2 r hr hri
  let w : ι → List α := fun i =>
    if xs[0] ∈ A i ∧ xs[xs.length - 1] ∈ A i then [xs[xs.length - 1], xs[0]]
    else xs.filter (· ∈ A i)
  -- The one-sided case of agreement.
  have hone : ∀ i j, (xs[0] ∈ A i ∧ xs[xs.length - 1] ∈ A i) →
      ¬ (xs[0] ∈ A j ∧ xs[xs.length - 1] ∈ A j) →
      [xs[xs.length - 1], xs[0]].filter (· ∈ A j) = (xs.filter (· ∈ A j)).filter (· ∈ A i) := by
    intro i j hi hj
    rw [List.filter_filter]
    have hin : ∀ y ∈ xs, (decide (y ∈ A i) && decide (y ∈ A j)) = true →
        y = xs[0] ∨ y = xs[xs.length - 1] := by
      intro y hy hq
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      rcases hends i hi.1 hi.2 r hr hq.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases h0j : xs[0] ∈ A j
    · have hlj : xs[xs.length - 1] ∉ A j := fun h => hj ⟨h0j, h⟩
      rw [filter_eq_single hnd (List.getElem_mem h0) (by simp [hi.1, h0j]) (fun y hy hq => ?_)]
      · simp [h0j, hlj]
      · rcases hin y hy hq with rfl | rfl
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
          exact absurd hq.2 hlj
    · by_cases hlj : xs[xs.length - 1] ∈ A j
      · rw [filter_eq_single hnd (List.getElem_mem hl) (by simp [hi.2, hlj]) (fun y hy hq => ?_)]
        · simp [h0j, hlj]
        · rcases hin y hy hq with rfl | rfl
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
            exact absurd hq.2 h0j
          · rfl
      · have hL : [xs[xs.length - 1], xs[0]].filter (· ∈ A j) = [] := by simp [h0j, hlj]
        have hR : xs.filter (fun a => decide (a ∈ A i) && decide (a ∈ A j)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun y hy hq => ?_
          rcases hin y hy hq with rfl | rfl
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
            exact h0j hq.2
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
            exact hlj hq.2
        rw [hL, hR]
  refine ⟨w, fun i x hx => ?_, fun i j => ?_, ?_⟩
  · simp only [w] at hx
    split_ifs at hx with hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hi.2
      · exact hi.1
    · exact (List.mem_filter.mp hx).2 |> of_decide_eq_true
  · simp only [w]
    by_cases hi : xs[0] ∈ A i ∧ xs[xs.length - 1] ∈ A i <;>
      by_cases hj : xs[0] ∈ A j ∧ xs[xs.length - 1] ∈ A j
    · simp [hi, hj]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_right_of_eq_false _ _ (eq_false hj)]
      exact hone i j hi hj
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_left_of_eq_true _ _ (eq_true hj)]
      exact (hone j i hj hi).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_right_of_eq_false _ _ (eq_false hj),
        List.filter_filter, List.filter_filter]
      congr 1
      funext y
      exact Bool.and_comm _ _
  · rintro ⟨u, hu⟩
    have hstep : ∀ k (hk : k + 1 < xs.length), u.idxOf xs[k] < u.idxOf xs[k + 1] := by
      intro k hk
      obtain ⟨i, hki, hk1i⟩ := hcons k hk
      have hnot : ¬ (xs[0] ∈ A i ∧ xs[xs.length - 1] ∈ A i) := by
        intro hb
        rcases hends i hb.1 hb.2 k (by omega) hki with h | h <;>
          rcases hends i hb.1 hb.2 (k + 1) hk hk1i with h' | h' <;> omega
      have hpair := filter_eq_pair hnd (q := (· ∈ A i)) hk (by simpa using hki)
        (by simpa using hk1i) (fun r hr hq => by
          rcases (honly i k (k + 1) (by omega) hk (by omega) hki hk1i).2 r hr
            (by simpa using hq) with h | h
          · exact Or.inl h
          · exact Or.inr h)
      have hui := hu i
      simp only [w, hnot, ↓reduceIte, hpair] at hui
      have hkne : xs[k] ≠ xs[k + 1] := by
        intro h
        have := (List.Nodup.getElem_inj_iff hnd).mp h
        omega
      exact idxOf_lt_of_filter hkne hui
    have hwrap : u.idxOf xs[xs.length - 1] < u.idxOf xs[0] := by
      have hui := hu i₀
      simp only [w, hi₀0, hi₀l, and_self, ↓reduceIte] at hui
      exact idxOf_lt_of_filter (Ne.symm hne) hui
    have hchain : ∀ k (hk : k < xs.length), 1 ≤ k → u.idxOf xs[0] < u.idxOf xs[k] := by
      intro k
      induction k with
      | zero => intro _ h; omega
      | succ k ih =>
        intro hk _
        by_cases hk0 : k = 0
        · subst hk0
          exact hstep 0 hk
        · exact lt_trans (ih (by omega) (by omega)) (hstep k hk)
    have := hchain (xs.length - 1) hl (by omega)
    omega

/-- `y` first occurs before `x` on a track holding both. -/
def Prec (w : ι → List α) (y x : α) : Prop :=
  ∃ i, x ∈ A i ∧ y ∈ A i ∧ x ∈ w i ∧ y ∈ w i ∧ (w i).idxOf y < (w i).idxOf x

variable {A}

/-- Agreement carries a letter to every track holding it. -/
lemma mem_of_agree {w : ι → List α} (hag : Agree A w) {x : α} {i j : ι} (hj : x ∈ w j)
    (hxi : x ∈ A i) : x ∈ w i := by
  have h1 : x ∈ (w j).filter (· ∈ A i) := List.mem_filter.mpr ⟨hj, by simpa using hxi⟩
  rw [← hag i j] at h1
  exact List.mem_of_mem_filter h1

/-- Every track holding two letters orders their first occurrences alike. -/
lemma idx_agree {w : ι → List α} (hag : Agree A w) {x y : α} (hxy : x ≠ y) {i j : ι}
    (hxi : x ∈ A i) (hyi : y ∈ A i) (hxj : x ∈ A j) (hyj : y ∈ A j) (hx : x ∈ w i)
    (hy : y ∈ w i) :
    ((w i).idxOf y < (w i).idxOf x ↔ (w j).idxOf y < (w j).idxOf x) := by
  have hx' := mem_of_agree hag hx hxj
  have hy' := mem_of_agree hag hy hyj
  rw [idxOf_filter_lt_iff (· ∈ A j) (Ne.symm hxy) (by simpa using hyj) (by simpa using hxj) (w i)
    hy hx, hag i j,
    ← idxOf_filter_lt_iff (· ∈ A i) (Ne.symm hxy) (by simpa using hyi) (by simpa using hxi) (w j)
    hy' hx']

lemma prec_irrefl {w : ι → List α} {x : α} : ¬ Prec A w x x := by
  rintro ⟨i, -, -, -, -, h⟩
  exact lt_irrefl _ h

lemma prec_ne {w : ι → List α} {x y : α} (h : Prec A w y x) : y ≠ x := by
  rintro rfl
  exact prec_irrefl h

/-- On a track holding both, `Prec` is read off that track. -/
lemma prec_on {w : ι → List α} (hag : Agree A w) {x y : α} (h : Prec A w y x) {i : ι}
    (hxi : x ∈ A i) (hyi : y ∈ A i) : x ∈ w i ∧ y ∈ w i ∧ (w i).idxOf y < (w i).idxOf x := by
  obtain ⟨j, hxj, hyj, hx, hy, hlt⟩ := h
  refine ⟨mem_of_agree hag hx hxi, mem_of_agree hag hy hyi, ?_⟩
  exact (idx_agree hag (Ne.symm (prec_ne ⟨j, hxj, hyj, hx, hy, hlt⟩)) hxj hyj hxi hyi hx hy).mp
    hlt

lemma prec_asymm {w : ι → List α} (hag : Agree A w) {x y : α} (h₁ : Prec A w y x)
    (h₂ : Prec A w x y) : False := by
  obtain ⟨i, hxi, hyi, -, -, -⟩ := id h₁
  have a := (prec_on hag h₁ hxi hyi).2.2
  have b := (prec_on hag h₂ hyi hxi).2.2
  omega

/-- Two distinct letters both on a track, both in its word, are ordered one way or the other. -/
lemma prec_total {w : ι → List α} {x y : α} (hxy : x ≠ y) {i : ι} (hxi : x ∈ A i)
    (hyi : y ∈ A i) (hx : x ∈ w i) (hy : y ∈ w i) : Prec A w x y ∨ Prec A w y x := by
  rcases lt_trichotomy ((w i).idxOf x) ((w i).idxOf y) with h | h | h
  · exact Or.inl ⟨i, hyi, hxi, hy, hx, h⟩
  · exfalso
    apply hxy
    have e1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
    have e2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
    simp only [h] at e1
    exact e1.symm.trans e2
  · exact Or.inr ⟨i, hxi, hyi, hx, hy, h⟩

/-- Three letters on one track: `Prec` is transitive among them. -/
lemma prec_trans_on {w : ι → List α} (hag : Agree A w) {x y z : α} {i : ι} (hxi : x ∈ A i)
    (hyi : y ∈ A i) (hzi : z ∈ A i) (h₁ : Prec A w x y) (h₂ : Prec A w y z) : Prec A w x z := by
  obtain ⟨hy, hx, a⟩ := prec_on hag h₁ hyi hxi
  obtain ⟨hz, -, b⟩ := prec_on hag h₂ hzi hyi
  exact ⟨i, hzi, hxi, hz, hx, lt_trans a b⟩

omit [DecidableEq α] in
/-- A cycle of `R` of length `m`: each of `c 0, …, c (m - 1)` relates to the next, the last to
the first. -/
def CycF (R : α → α → Prop) (c : ℕ → α) (m : ℕ) : Prop :=
  0 < m ∧ (∀ k, k + 1 < m → R (c k) (c (k + 1))) ∧ R (c (m - 1)) (c 0)

omit [DecidableEq α] in
/-- A stretch of a cycle closes into a cycle when its last letter relates to its first. -/
lemma cycF_segment {R : α → α → Prop} {c : ℕ → α} {m : ℕ} (hc : CycF R c m) {i j : ℕ}
    (hij : i ≤ j) (hj : j < m) (hR : R (c j) (c i)) :
    CycF R (fun k => c (i + k)) (j - i + 1) := by
  refine ⟨by omega, fun k hk => ?_, ?_⟩
  · have := hc.2.1 (i + k) (by omega)
    simpa [Nat.add_assoc] using this
  · change R (c (i + (j - i + 1 - 1))) (c (i + 0))
    rw [show i + (j - i + 1 - 1) = j by omega, Nat.add_zero]
    exact hR

omit [DecidableEq α] in
/-- A forward chord skips the stretch it spans. -/
lemma cycF_skip {R : α → α → Prop} {c : ℕ → α} {m : ℕ} (hc : CycF R c m) {i j : ℕ}
    (hij : i < j) (hj : j < m) (hR : R (c i) (c j)) :
    CycF R (fun k => if k ≤ i then c k else c (k + (j - i - 1))) (m - (j - i - 1)) := by
  obtain ⟨-, hcons, hclose⟩ := hc
  refine ⟨by omega, fun k hk => ?_, ?_⟩
  · by_cases hki : k + 1 ≤ i
    · simp only [show k ≤ i by omega, hki, ↓reduceIte]
      exact hcons k (by omega)
    · by_cases hk' : k = i
      · subst hk'
        simp only [le_refl, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega]
        rw [show k + 1 + (j - k - 1) = j by omega]
        exact hR
      · simp only [show ¬ (k ≤ i) by omega, hki, ↓reduceIte]
        rw [show k + 1 + (j - i - 1) = k + (j - i - 1) + 1 by omega]
        exact hcons _ (by omega)
  · simp only [show ¬ (m - (j - i - 1) - 1 ≤ i) by omega, Nat.zero_le, ↓reduceIte]
    rw [show m - (j - i - 1) - 1 + (j - i - 1) = m - 1 by omega]
    exact hclose

omit [DecidableEq α] in
/-- A path of `R` from `a` to `b`. -/
lemma cycF_of_transGen {R : α → α → Prop} {a b : α} (h : Relation.TransGen R a b) :
    ∃ (c : ℕ → α) (m : ℕ), 0 < m ∧ c 0 = a ∧ (∀ k, k + 1 < m → R (c k) (c (k + 1))) ∧
      R (c (m - 1)) b := by
  induction h with
  | single hab => exact ⟨fun _ => a, 1, by omega, rfl, fun k hk => by omega, hab⟩
  | @tail b' d _ hbd ih =>
    obtain ⟨c, m, hm, h0, hcons, hlast⟩ := ih
    refine ⟨fun k => if k < m then c k else b', m + 1, by omega, by simp [hm, h0],
      fun k hk => ?_, ?_⟩
    · by_cases hk1 : k + 1 < m
      · simp only [show k < m by omega, hk1, ↓reduceIte]
        exact hcons k hk1
      · simp only [show k < m by omega, hk1, ↓reduceIte]
        rw [show k = m - 1 by omega]
        exact hlast
    · simp only [show ¬ (m + 1 - 1 < m) by omega, ↓reduceIte]
      exact hbd

/-- A cycle of first occurrences shortens to a track cycle. -/
theorem trackCycle_of_transGen {w : ι → List α} (hag : Agree A w) {z : α}
    (h : Relation.TransGen (Prec A w) z z) : ∃ xs, TrackCycle A xs := by
  classical
  obtain ⟨c₀, m₀, hm₀, h0, hcons₀, hlast₀⟩ := cycF_of_transGen h
  have hex : ∃ m, ∃ c, CycF (Prec A w) c m :=
    ⟨m₀, c₀, hm₀, hcons₀, by rw [h0]; exact hlast₀⟩
  obtain ⟨m, ⟨c, hc⟩, hmin⟩ : ∃ m, (∃ c, CycF (Prec A w) c m) ∧
      ∀ m', (∃ c', CycF (Prec A w) c' m') → m ≤ m' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min' hex h⟩
  obtain ⟨hm, hcons, hclose⟩ := id hc
  have hin : ∀ k, k < m → ∃ j, c k ∈ w j := by
    intro k hk
    by_cases hk1 : k + 1 < m
    · obtain ⟨j, -, -, -, hy, -⟩ := hcons k hk1
      exact ⟨j, hy⟩
    · obtain ⟨j, -, -, -, hy, -⟩ := hclose
      exact ⟨j, by rwa [show k = m - 1 by omega]⟩
  have hocc : ∀ k, k < m → ∀ i, c k ∈ A i → c k ∈ w i := by
    intro k hk i hki
    obtain ⟨j, hj⟩ := hin k hk
    exact mem_of_agree hag hj hki
  have hm3 : 3 ≤ m := by
    by_contra hlt
    rcases (show m = 1 ∨ m = 2 by omega) with h1 | h2
    · subst h1
      exact prec_irrefl hclose
    · subst h2
      exact prec_asymm hag (hcons 0 (by omega)) hclose
  have hinj : ∀ p q, p < q → q < m → c p ≠ c q := by
    intro p q hpq hq heq
    have hR : Prec A w (c (q - 1)) (c p) := by
      have := hcons (q - 1) (by omega)
      rwa [show q - 1 + 1 = q by omega, ← heq] at this
    have := hmin _ ⟨_, cycF_segment hc (show p ≤ q - 1 by omega) (by omega) hR⟩
    omega
  have hadj : ∀ i p q, p < q → q < m → c p ∈ A i → c q ∈ A i →
      (q = p + 1 ∨ (p = 0 ∧ q = m - 1)) := by
    intro i p q hpq hq hpi hqi
    by_contra hn
    rcases prec_total (hinj p q hpq hq) hpi hqi (hocc p (by omega) i hpi) (hocc q hq i hqi)
      with h1 | h1
    · have := hmin _ ⟨_, cycF_skip hc hpq hq h1⟩
      omega
    · have := hmin _ ⟨_, cycF_segment hc hpq.le hq h1⟩
      omega
  have honly : ∀ i p q r, p < q → q < m → r < m → c p ∈ A i → c q ∈ A i → c r ∈ A i →
      r = p ∨ r = q := by
    intro i p q r hpq hq hr hpi hqi hri
    by_contra hn
    push Not at hn
    obtain ⟨hrp, hrq⟩ := hn
    have a1 := hadj i p q hpq hq hpi hqi
    have hthree : m = 3 ∧ c 0 ∈ A i ∧ c 1 ∈ A i ∧ c 2 ∈ A i := by
      rcases lt_or_gt_of_ne hrp with h1 | h1 <;> rcases lt_or_gt_of_ne hrq with h2 | h2
      · have a2 := hadj i r p h1 (by omega) hri hpi
        have a3 := hadj i r q h2 hq hri hqi
        have hm' : m = 3 := by omega
        have e : r = 0 ∧ p = 1 ∧ q = 2 := by omega
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨hm', hri, hpi, hqi⟩
      · omega
      · have a2 := hadj i p r h1 hr hpi hri
        have a3 := hadj i r q h2 hq hri hqi
        have hm' : m = 3 := by omega
        have e : p = 0 ∧ r = 1 ∧ q = 2 := by omega
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨hm', hpi, hri, hqi⟩
      · have a2 := hadj i p r h1 hr hpi hri
        have a3 := hadj i q r h2 hr hqi hri
        have hm' : m = 3 := by omega
        have e : p = 0 ∧ q = 1 ∧ r = 2 := by omega
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨hm', hpi, hqi, hri⟩
    obtain ⟨hm', h0i, h1i, h2i⟩ := hthree
    subst hm'
    exact prec_asymm hag (prec_trans_on hag h0i h1i h2i (hcons 0 (by omega))
      (hcons 1 (by omega))) hclose
  refine ⟨(List.range m).map c, ?_, by simpa using hm3, fun k hk => ?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun p hp q hq heq => ?_) List.nodup_range
    rw [List.mem_range] at hp hq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hinj p q h1 hq heq
    · exact hinj q p h1 hp heq.symm
  · simp only [List.length_map, List.length_range] at hk
    obtain ⟨i, h1, h2, -⟩ := hcons k hk
    exact ⟨i, by simpa using h2, by simpa using h1⟩
  · obtain ⟨i, h1, h2, -⟩ := hclose
    exact ⟨i, by simpa using hm, by simpa using h1, by simpa using h2⟩
  · intro i p q hp hq hpq hpi hqi
    simp only [List.length_map, List.length_range] at hp hq
    simp only [List.getElem_map, List.getElem_range] at hpi hqi
    refine ⟨by simpa using hadj i p q hpq hq hpi hqi, fun r hr hri => ?_⟩
    simp only [List.length_map, List.length_range] at hr
    simp only [List.getElem_map, List.getElem_range] at hri
    exact honly i p q r hpq hq hr hpi hqi hri

/-- With no track cycle, some letter heads every track that holds it. -/
theorem ready_exists [Finite ι] (hno : ∀ xs, ¬ TrackCycle A xs) {w : ι → List α}
    (hov : Over A w) (hag : Agree A w) (hne : ∃ i, w i ≠ []) :
    ∃ x, (∃ i, (w i).head? = some x) ∧ ∀ i, x ∈ A i → (w i).head? = some x := by
  classical
  have := Fintype.ofFinite ι
  by_contra hnot
  push Not at hnot
  let H : Finset α := Finset.univ.biUnion (fun i => (w i).head?.toFinset)
  have memH : ∀ x, x ∈ H ↔ ∃ i, (w i).head? = some x := by
    intro x
    simp [H, Option.mem_toFinset]
  have hblock : ∀ x ∈ H, ∃ y ∈ H, Prec A w y x := by
    intro x hx
    obtain ⟨i₀, hi₀⟩ := (memH x).mp hx
    have hxw₀ : x ∈ w i₀ := List.mem_of_mem_head? hi₀
    obtain ⟨i, hxi, hhd⟩ := hnot x ⟨i₀, hi₀⟩
    have hxw : x ∈ w i := mem_of_agree hag hxw₀ hxi
    obtain ⟨y, t, hyt⟩ : ∃ y t, w i = y :: t := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hxw)
    have hyx : y ≠ x := by
      rintro rfl
      exact hhd (by rw [hyt]; rfl)
    have hyw : y ∈ w i := by rw [hyt]; exact List.mem_cons_self
    refine ⟨y, (memH y).mpr ⟨i, by rw [hyt]; rfl⟩, i, hxi, hov i y hyw, hxw, hyw, ?_⟩
    rw [hyt, List.idxOf_cons_self, List.idxOf_cons_ne _ hyx]
    omega
  obtain ⟨i₁, hi₁⟩ := hne
  obtain ⟨y₁, t₁, hyt₁⟩ := List.exists_cons_of_ne_nil hi₁
  have hx₀ : y₁ ∈ H := (memH y₁).mpr ⟨i₁, by rw [hyt₁]; rfl⟩
  choose f hfH hfP using hblock
  let g : ℕ → H := fun n => Nat.rec ⟨y₁, hx₀⟩ (fun _ p => ⟨f p.1 p.2, hfH p.1 p.2⟩) n
  have hg : ∀ n, Prec A w (g (n + 1)).1 (g n).1 := fun n => hfP (g n).1 (g n).2
  have hchain : ∀ a d, 0 < d → Relation.TransGen (Prec A w) (g (a + d)).1 (g a).1 := by
    intro a d hd
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        exact Relation.TransGen.single (hg a)
      · exact Relation.TransGen.head (hg (a + d)) (ih (by omega))
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  rcases lt_or_gt_of_ne hab with h | h
  · have hc := hchain a (b - a) (by omega)
    rw [show a + (b - a) = b by omega, ← heq] at hc
    obtain ⟨xs, hxs⟩ := trackCycle_of_transGen hag hc
    exact hno xs hxs
  · have hc := hchain b (a - b) (by omega)
    rw [show b + (a - b) = a by omega, heq] at hc
    obtain ⟨xs, hxs⟩ := trackCycle_of_transGen hag hc
    exact hno xs hxs

/-- With no track cycle, pairwise agreement synchronizes globally: a letter heading every track
that holds it goes first, and the rest synchronize by induction. -/
theorem global_of_no_cycle [Finite ι] (hno : ∀ xs, ¬ TrackCycle A xs) {w : ι → List α}
    (hov : Over A w) (hag : Agree A w) : Global A w := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ n (w : ι → List α), ∑ i, (w i).length = n → Over A w → Agree A w →
      Global A w from h _ w rfl hov hag
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hov hag
  by_cases hall : ∀ i, w i = []
  · exact ⟨[], fun i => by simp [hall i]⟩
  · push Not at hall
    obtain ⟨x, ⟨i₀, hi₀⟩, hready⟩ := ready_exists hno hov hag hall
    have hcons : ∀ i, x ∈ A i → w i = x :: (w i).tail := by
      intro i hxi
      have h := hready i hxi
      rcases hwi : w i with _ | ⟨y, t⟩
      · rw [hwi] at h
        simp at h
      · rw [hwi] at h
        simp only [List.head?_cons, Option.some.injEq] at h
        rw [h]
        rfl
    let w' : ι → List α := fun i => if x ∈ A i then (w i).tail else w i
    have hov' : Over A w' := by
      intro i y hy
      simp only [w'] at hy
      split_ifs at hy
      · exact hov i y (List.mem_of_mem_tail hy)
      · exact hov i y hy
    have hag' : Agree A w' := by
      intro i j
      simp only [w']
      by_cases hxi : x ∈ A i <;> by_cases hxj : x ∈ A j
      · simp only [hxi, hxj, ↓reduceIte]
        have h := hag i j
        rw [hcons i hxi, hcons j hxj] at h
        simpa [hxi, hxj] using h
      · simp only [hxi, hxj, ↓reduceIte]
        have h := hag i j
        rw [hcons i hxi, List.filter_cons_of_neg (by simpa using hxj)] at h
        exact h
      · simp only [hxi, hxj, ↓reduceIte]
        have h := hag i j
        rw [hcons j hxj, List.filter_cons_of_neg (by simpa using hxi)] at h
        exact h
      · simp only [hxi, hxj, ↓reduceIte]
        exact hag i j
    have hxi₀ : x ∈ A i₀ := hov i₀ x (List.mem_of_mem_head? hi₀)
    have hle : ∀ i, (w' i).length ≤ (w i).length := by
      intro i
      simp only [w']
      split_ifs <;> simp
    have hlt : (w' i₀).length < (w i₀).length := by
      simp only [w', hxi₀, ↓reduceIte]
      rw [hcons i₀ hxi₀]
      simp
    have hsum : ∑ i, (w' i).length < n := by
      rw [← hn]
      exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ _, hlt⟩
    obtain ⟨u', hu'⟩ := ih _ hsum w' rfl hov' hag'
    refine ⟨x :: u', fun i => ?_⟩
    by_cases hxi : x ∈ A i
    · rw [List.filter_cons_of_pos (by simpa using hxi), hu' i]
      simp only [w', hxi, ↓reduceIte]
      exact (hcons i hxi).symm
    · rw [List.filter_cons_of_neg (by simpa using hxi), hu' i]
      simp only [w', hxi, ↓reduceIte]

/-- Pairwise agreement implies one global synchronization for every input exactly when there is
no track cycle. -/
theorem agree_global_iff [Finite ι] :
    (∀ w, Over A w → Agree A w → Global A w) ↔ ∀ xs, ¬ TrackCycle A xs := by
  constructor
  · intro h xs hc
    obtain ⟨w, hov, hag, hng⟩ := no_global_of_cycle A hc
    exact hng (h w hov hag)
  · intro hno w hov hag
    exact global_of_no_cycle hno hov hag

end TrackCycles

end BaseMonoidLattice
