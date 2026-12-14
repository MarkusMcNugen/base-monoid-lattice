/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.DigitShifts
public import BaseMonoidLattice.CutValue
public import BaseMonoidLattice.FatThin

/-!
# The digit family: its chain graph, and cycles fixed by most of their tuples

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values, the family
attaining `N w^ceil((k-2)/2)`. A value of `Fin (k Q)` is a position `v / Q` and a number `v % Q`
(`domD`); a tuple joins position `i` to `i + 1 mod k` and adds one of position `i`'s digit shifts
to the number (`IsEdge`, `edges`). The shifts by one coefficient form one chain, so the family is
a chain graph of width `2 w` (`graph`).

A cycle's numbers step by its coefficients times their units (`step`), so the number at the end
of a run of positions is the number at its start plus the run's shifts (`num_add`); by
`window_inj`, two cycles agreeing at both ends of a run of at most `k / 2` positions agree inside
it (`eq_on_window`). Two cycles agreeing on their tuples at all positions but at most `k / 2` are
equal (`eq_of_agree`, `eq_of_shared`): a value where they differ lies inside a run of differing
positions, at most `k / 2` long, between two positions where they agree.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Digit

variable (k w Q : ℕ)

/-- A value's position, in `ZMod k`: its code divided by `Q`. -/
def domD (v : Fin (k * Q)) : ZMod k := ((v.val / Q : ℕ) : ZMod k)

/-- A tuple of the digit family: from position `i` to `i + 1 mod k`, its second number the
first's plus a coefficient of position `i` times its unit. -/
def IsEdge (e : Fin (k * Q) × Fin (k * Q)) : Prop :=
  e.2.val / Q = (e.1.val / Q + 1) % k ∧
    ∃ c ∈ coefs k w (e.1.val / Q),
      ((e.2.val % Q : ℕ) : ℤ) = ((e.1.val % Q : ℕ) : ℤ) + c * unit k w (e.1.val / Q)

/-- The digit family's tuples. -/
noncomputable def edges : Finset (Fin (k * Q) × Fin (k * Q)) := by
  classical
  exact univ.filter (IsEdge k w Q)

/-- A tuple's coefficient: its number's step over its position's unit. -/
def coefOf (e : Fin (k * Q) × Fin (k * Q)) : ℤ :=
  (((e.2.val % Q : ℕ) : ℤ) - ((e.1.val % Q : ℕ) : ℤ)) / unit k w (e.1.val / Q)

variable {k w Q}

lemma mem_edges {e : Fin (k * Q) × Fin (k * Q)} : e ∈ edges k w Q ↔ IsEdge k w Q e := by
  classical
  unfold edges
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma unit_pos (hk : 2 ≤ k) (hw : 1 ≤ w) (i : ℕ) : 0 < unit k w i := by
  have hb : (0 : ℤ) < 4 * w := by
    have : (1 : ℤ) ≤ w := by exact_mod_cast hw
    linarith
  unfold unit
  split_ifs
  · exact pow_pos hb _
  · exact Finset.sum_pos (fun l _ => pow_pos hb l) ⟨0, mem_range.mpr (by omega)⟩

lemma div_lt (v : Fin (k * Q)) : v.val / Q < k := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    have := v.isLt
    simp at this
  · exact (Nat.div_lt_iff_lt_mul hQ).mpr v.isLt

/-- A value is its position and its number. -/
lemma eq_of_div_mod {v v' : Fin (k * Q)} (h1 : v.val / Q = v'.val / Q)
    (h2 : v.val % Q = v'.val % Q) : v = v' := by
  apply Fin.ext
  rw [← Nat.div_add_mod v.val Q, ← Nat.div_add_mod v'.val Q, h1, h2]

lemma div_eq_of_domD_eq {v v' : Fin (k * Q)} (h : domD k Q v = domD k Q v') :
    v.val / Q = v'.val / Q := by
  unfold domD at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (div_lt v), Nat.mod_eq_of_lt (div_lt v')]
    at h
  exact h

lemma coefOf_eq (hk : 2 ≤ k) (hw : 1 ≤ w) {e : Fin (k * Q) × Fin (k * Q)} {c : ℤ}
    (h : ((e.2.val % Q : ℕ) : ℤ) = ((e.1.val % Q : ℕ) : ℤ) + c * unit k w (e.1.val / Q)) :
    coefOf k w Q e = c := by
  unfold coefOf
  rw [h, add_sub_cancel_left]
  exact Int.mul_ediv_cancel c (ne_of_gt (unit_pos hk hw _))

lemma coefOf_mem (hk : 2 ≤ k) (hw : 1 ≤ w) {e : Fin (k * Q) × Fin (k * Q)}
    (he : e ∈ edges k w Q) :
    coefOf k w Q e ∈ coefs k w (e.1.val / Q) ∧
      ((e.2.val % Q : ℕ) : ℤ) =
        ((e.1.val % Q : ℕ) : ℤ) + coefOf k w Q e * unit k w (e.1.val / Q) := by
  obtain ⟨_, c, hc, hstep⟩ := mem_edges.mp he
  rw [coefOf_eq hk hw hstep]
  exact ⟨hc, hstep⟩

/-- Two coefficients of one position with one absolute value are equal. -/
lemma eq_of_natAbs_eq {i : ℕ} {c c' : ℤ} (hc : c ∈ coefs k w i) (hc' : c' ∈ coefs k w i)
    (h : c.natAbs = c'.natAbs) : c = c' := by
  unfold coefs at hc hc'
  split_ifs at hc hc'
  · rw [mem_Ioc] at hc hc'
    omega
  · rw [mem_Ico] at hc hc'
    omega

lemma natAbs_lt {i : ℕ} {c : ℤ} (hc : c ∈ coefs k w i) : c.natAbs < 2 * w := by
  unfold coefs at hc
  split_ifs at hc
  · rw [mem_Ioc] at hc
    omega
  · rw [mem_Ico] at hc
    omega

lemma domD_succ {e : Fin (k * Q) × Fin (k * Q)} (he : e ∈ edges k w Q) :
    domD k Q e.2 = domD k Q e.1 + 1 := by
  unfold domD
  rw [(mem_edges.mp he).1, ZMod.natCast_mod, Nat.cast_succ]

variable (k w Q) in
/-- The digit family as a chain graph of width `2 w`: a tuple's chain is its coefficient's
absolute value. -/
noncomputable def graph (hk : 2 ≤ k) (hw : 1 ≤ w) : ChainGraph (Fin (k * Q)) (ZMod k) (2 * w) where
  E := edges k w Q
  rel e := domD k Q e.1
  chainOf e := ⟨(coefOf k w Q e).natAbs % (2 * w), Nat.mod_lt _ (by omega)⟩
  isChain := by
    intro r c a ha b hb
    rw [mem_filter] at ha hb
    have hpos := div_eq_of_domD_eq (ha.2.1.trans hb.2.1.symm)
    obtain ⟨hca, hsa⟩ := coefOf_mem hk hw ha.1
    obtain ⟨hcb, hsb⟩ := coefOf_mem hk hw hb.1
    rw [hpos] at hca hsa
    have hch : (coefOf k w Q a).natAbs = (coefOf k w Q b).natAbs := by
      have h := congrArg Fin.val (ha.2.2.trans hb.2.2.symm)
      simp only at h
      rwa [Nat.mod_eq_of_lt (natAbs_lt hca), Nat.mod_eq_of_lt (natAbs_lt hcb)] at h
    have hc := eq_of_natAbs_eq hca hcb hch
    have h2 : a.2.val / Q = b.2.val / Q := by
      rw [(mem_edges.mp ha.1).1, (mem_edges.mp hb.1).1, hpos]
    rw [hc] at hsa
    have ha1 := Nat.div_add_mod a.1.val Q
    have hb1 := Nat.div_add_mod b.1.val Q
    have ha2 := Nat.div_add_mod a.2.val Q
    have hb2 := Nat.div_add_mod b.2.val Q
    unfold Comparable
    rcases le_total (a.1.val % Q) (b.1.val % Q) with hle | hle
    · left
      constructor
      · rw [Fin.le_def]
        rw [hpos] at ha1
        omega
      · rw [Fin.le_def]
        have : a.2.val % Q ≤ b.2.val % Q := by
          have : ((a.2.val % Q : ℕ) : ℤ) ≤ ((b.2.val % Q : ℕ) : ℤ) := by
            rw [hsa, hsb]
            have : ((a.1.val % Q : ℕ) : ℤ) ≤ ((b.1.val % Q : ℕ) : ℤ) := by exact_mod_cast hle
            linarith
          exact_mod_cast this
        rw [h2] at ha2
        omega
    · right
      constructor
      · rw [Fin.le_def]
        rw [hpos] at ha1
        omega
      · rw [Fin.le_def]
        have : b.2.val % Q ≤ a.2.val % Q := by
          have : ((b.2.val % Q : ℕ) : ℤ) ≤ ((a.2.val % Q : ℕ) : ℤ) := by
            rw [hsa, hsb]
            have : ((b.1.val % Q : ℕ) : ℤ) ≤ ((a.1.val % Q : ℕ) : ℤ) := by exact_mod_cast hle
            linarith
          exact_mod_cast this
        rw [h2] at ha2
        omega
  rel_out := by
    intro e _ e' _ h
    rw [h]
  rel_in := by
    intro e he e' he' h
    have h1 := domD_succ he
    have h2 := domD_succ he'
    rw [h] at h1
    change domD k Q e.1 = domD k Q e'.1
    exact add_right_cancel (h1.symm.trans h2)
  pass := edges k w Q
  pass_subset := Finset.Subset.refl _

section Cycles

variable [NeZero k]

/-- The digit family's cycles. -/
noncomputable abbrev cyc : Finset (ZMod k → Fin (k * Q)) :=
  CutValue.cycles (domD k Q) (edges k w Q)

lemma domD_cyc {x : ZMod k → Fin (k * Q)} (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (i : ZMod k) :
    domD k Q (x i) = i :=
  CutValue.dom_of_mem_cycles (fun _ he => domD_succ he) hx i

lemma div_cyc {x : ZMod k → Fin (k * Q)} (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (i : ZMod k) :
    (x i).val / Q = i.val := by
  have h := congrArg ZMod.val (domD_cyc hx i)
  unfold domD at h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (div_lt _)] at h
  exact h

lemma edge_cyc {x : ZMod k → Fin (k * Q)} (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (i : ZMod k) :
    (x i, x (i + 1)) ∈ edges k w Q :=
  (mem_filter.mp hx).2.2 i

/-- A cycle's coefficient at position `i`. -/
noncomputable def cc (x : ZMod k → Fin (k * Q)) (i : ZMod k) : ℤ := coefOf k w Q (x i, x (i + 1))

lemma step (hk : 2 ≤ k) (hw : 1 ≤ w) {x : ZMod k → Fin (k * Q)}
    (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (i : ZMod k) :
    cc (w := w) x i ∈ coefs k w i.val ∧
      (((x (i + 1)).val % Q : ℕ) : ℤ) =
        (((x i).val % Q : ℕ) : ℤ) + cc (w := w) x i * unit k w i.val := by
  have h := coefOf_mem hk hw (edge_cyc hx i)
  rw [div_cyc hx i] at h
  exact h

lemma val_add_natCast (p : ZMod k) (j : ℕ) : (p + (j : ZMod k)).val = (p.val + j) % k := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

/-- The number at the end of a run is the number at its start plus the run's shifts. -/
lemma num_add (hk : 2 ≤ k) (hw : 1 ≤ w) {x : ZMod k → Fin (k * Q)}
    (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (p : ZMod k) :
    ∀ n : ℕ, (((x (p + n)).val % Q : ℕ) : ℤ) = (((x p).val % Q : ℕ) : ℤ) +
      ∑ j ∈ range n, cc (w := w) x (p + j) * unit k w ((p.val + j) % k)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, ← add_assoc, ← num_add hk hw hx p n, ← val_add_natCast]
      have h := (step hk hw hx (p + n)).2
      rw [Nat.cast_succ, ← add_assoc]
      exact h

/-- Two cycles agreeing at both ends of a run of at most `k / 2` positions agree inside it. -/
lemma eq_on_window (hk : 2 ≤ k) (hw : 1 ≤ w) {x y : ZMod k → Fin (k * Q)}
    (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (hy : y ∈ cyc (k := k) (w := w) (Q := Q))
    (p : ZMod k) {L : ℕ} (hL : L ≤ k / 2) (h0 : x p = y p) (hL' : x (p + L) = y (p + L)) :
    ∀ j ≤ L, x (p + j) = y (p + j) := by
  have hsum := num_add hk hw hx p L
  rw [hL', h0, num_add hk hw hy p L, add_right_inj] at hsum
  have hcoef := window_inj hk hw (ZMod.val_lt p) hL
    (c := fun j => cc (w := w) x (p + j)) (c' := fun j => cc (w := w) y (p + j))
    (fun j _ => by rw [← val_add_natCast]; exact (step hk hw hx _).1)
    (fun j _ => by rw [← val_add_natCast]; exact (step hk hw hy _).1) hsum.symm
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
      have hxy := ih (by omega)
      apply eq_of_div_mod
      · rw [div_cyc hx, div_cyc hy]
      · have hx' := (step hk hw hx (p + j)).2
        have hy' := (step hk hw hy (p + j)).2
        rw [Nat.cast_succ, ← add_assoc]
        have hc : cc (w := w) x (p + j) = cc (w := w) y (p + j) := hcoef j (by omega)
        have : (((x (p + j + 1)).val % Q : ℕ) : ℤ) = (((y (p + j + 1)).val % Q : ℕ) : ℤ) := by
          rw [hx', hy', hxy, hc]
        exact_mod_cast this

/-- Two cycles agreeing on their tuples at all positions but at most `k / 2` are equal. -/
theorem eq_of_agree (hk : 2 ≤ k) (hw : 1 ≤ w) {x y : ZMod k → Fin (k * Q)}
    (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (hy : y ∈ cyc (k := k) (w := w) (Q := Q))
    (P : Finset (ZMod k)) (hP : ∀ i ∈ P, x i = y i ∧ x (i + 1) = y (i + 1))
    (hcard : k ≤ P.card + k / 2) : x = y := by
  classical
  funext v
  by_contra hne
  obtain ⟨r, hr⟩ : P.Nonempty := by
    rw [← Finset.card_pos]
    omega
  set t0 := (v - r).val with ht0def
  have hv : v = r + (t0 : ZMod k) := by
    rw [ht0def, ZMod.natCast_zmod_val, add_sub_cancel]
  have ht0 : t0 < k := ZMod.val_lt _
  have ht0pos : 0 < t0 := by
    by_contra h
    have h0 : t0 = 0 := by omega
    rw [h0, Nat.cast_zero, add_zero] at hv
    exact hne (hv ▸ (hP r hr).1)
  -- the last position before `t0`, from `r`, where they agree
  set S := (range t0).filter (fun s : ℕ => r + (s : ZMod k) ∈ P) with hSdef
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr ht0pos, by simpa using hr⟩⟩
  set s := S.max' hS with hsdef
  have hsS : s ∈ S := S.max'_mem hS
  have hst : s < t0 := mem_range.mp (mem_filter.mp hsS).1
  have hsP : r + (s : ZMod k) ∈ P := (mem_filter.mp hsS).2
  -- the first position from `t0` where they agree
  have hex : ∃ e, t0 ≤ e ∧ r + (e : ZMod k) ∈ P :=
    ⟨k, ht0.le, by rw [ZMod.natCast_self, add_zero]; exact hr⟩
  set e := Nat.find hex with hedef
  have he : t0 ≤ e ∧ r + (e : ZMod k) ∈ P := Nat.find_spec hex
  have hek : e ≤ k := Nat.find_min' hex ⟨ht0.le, by rw [ZMod.natCast_self, add_zero]; exact hr⟩
  -- the run between them lies outside `P`
  have hL : e - s - 1 ≤ k / 2 := by
    have hsub : (Ioo s e).image (fun s' : ℕ => r + (s' : ZMod k)) ⊆ univ \ P := by
      intro i hi
      obtain ⟨s', hs', rfl⟩ := mem_image.mp hi
      rw [mem_Ioo] at hs'
      refine mem_sdiff.mpr ⟨mem_univ _, fun hP' => ?_⟩
      by_cases hlt : s' < t0
      · have := S.le_max' s' (mem_filter.mpr ⟨mem_range.mpr hlt, hP'⟩)
        omega
      · exact Nat.find_min hex hs'.2 ⟨by omega, hP'⟩
    have hinj : Set.InjOn (fun s' : ℕ => r + (s' : ZMod k)) (Ioo s e : Set ℕ) := by
      intro a ha b hb hab
      simp only [add_right_inj] at hab
      rw [mem_coe, mem_Ioo] at ha hb
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hab
      exact hab
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj, Nat.card_Ioo, card_univ_sdiff, ZMod.card] at hc
    omega
  have h1 : x (r + ((s + 1 : ℕ) : ZMod k)) = y (r + ((s + 1 : ℕ) : ZMod k)) := by
    rw [Nat.cast_succ, ← add_assoc]
    exact (hP _ hsP).2
  have h2 : x (r + ((s + 1 : ℕ) : ZMod k) + ((e - s - 1 : ℕ) : ZMod k)) =
      y (r + ((s + 1 : ℕ) : ZMod k) + ((e - s - 1 : ℕ) : ZMod k)) := by
    have : ((s + 1 : ℕ) : ZMod k) + ((e - s - 1 : ℕ) : ZMod k) = (e : ZMod k) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [add_assoc, this]
    exact (hP _ he.2).1
  have := eq_on_window hk hw hx hy _ hL h1 h2 (t0 - s - 1) (by omega)
  have hpos : r + ((s + 1 : ℕ) : ZMod k) + ((t0 - s - 1 : ℕ) : ZMod k) = v := by
    rw [add_assoc, ← Nat.cast_add, hv]
    congr 2
    omega
  rw [hpos] at this
  exact hne this

/-- A cycle's tuple at position `i` is the only one there. -/
lemma eq_of_mem_tupleSet {x : ZMod k → Fin (k * Q)} (hx : x ∈ cyc (k := k) (w := w) (Q := Q))
    {e : Fin (k * Q) × Fin (k * Q)} (he : e ∈ CutValue.tupleSet x) :
    e = (x (domD k Q e.1), x (domD k Q e.1 + 1)) := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp he
  simp only [domD_cyc hx a]

/-- Two cycles sharing tuples at all positions but at most `k / 2` are equal. -/
theorem eq_of_shared (hk : 2 ≤ k) (hw : 1 ≤ w) {x y : ZMod k → Fin (k * Q)}
    (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) (hy : y ∈ cyc (k := k) (w := w) (Q := Q))
    {D : Finset (Fin (k * Q) × Fin (k * Q))} (hDx : D ⊆ CutValue.tupleSet x)
    (hDy : D ⊆ CutValue.tupleSet y) (hcard : k ≤ D.card + k / 2) : x = y := by
  classical
  apply eq_of_agree hk hw hx hy (D.image (fun e => domD k Q e.1))
  · intro i hi
    obtain ⟨e, heD, rfl⟩ := mem_image.mp hi
    have h3 := (eq_of_mem_tupleSet hx (hDx heD)).symm.trans (eq_of_mem_tupleSet hy (hDy heD))
    exact ⟨(Prod.mk.inj h3).1, (Prod.mk.inj h3).2⟩
  · rw [card_image_of_injOn]
    · exact hcard
    · intro e he e' he' h
      simp only at h
      rw [eq_of_mem_tupleSet hx (hDx he), eq_of_mem_tupleSet hx (hDx he'), h]

/-- A cycle has one tuple per position. -/
lemma card_tupleSet {x : ZMod k → Fin (k * Q)} (hx : x ∈ cyc (k := k) (w := w) (Q := Q)) :
    (CutValue.tupleSet x).card = k := by
  classical
  unfold CutValue.tupleSet
  rw [card_image_of_injective, card_univ, ZMod.card]
  intro a b h
  have := congrArg (fun e => domD k Q e.1) h
  simp only [domD_cyc hx] at this
  exact this

end Cycles

end Digit

end BaseMonoidLattice
