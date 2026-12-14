/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SkeletonCharge
public import BaseMonoidLattice.Corners8

/-!
# The `Shape224` classes valued through the skeleton

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Over eight positions, cut an alone class at the four even offsets from `q`,
every window two long. A window splits at its first tuple when the tuple after its cut is not fat
at its first value alone, and at its second when the tuple at its cut is not fat at its second
value alone; either way its arc sets number at most `4 w |A|` (`sum_card_arcsOver_even_le`).

Rank the values by their pairs out and in of a relation `S` holding the two ends of every two
tuples chained from an even offset. The center pairs of the cut lie in `S`, so the two-step paths
of the diagonal halves are charged at their lighter ends over the chain covers of the window at the
top's cut and the window before it, at most `w (16 w)` chains each, every path paying a weight that
summed over distinct values is at most twice `|S|`: the cycles whose top among the four cuts is the
cut at `q` have a value of size `O(w^3 |A|)` (`exists_skelTop8_value`).

A consistent `Shape224` class meets these conditions at each of its four cuts, its window at offset
`4` splitting at its second tuple. Its tuple at offset `5` may be fat at its first value alone, two
fans in a row, which the weights in `S`, the center pairs of the cut at `p`, absorb where the tuple
degrees cannot. The four tops' values sum to a value of the class's cycles of size `O(w^3 |A|)` with
no residue (`exists_shape224_skel_value`), so the 8-cycles of every width-`w` chain graph have a
value of size `O(w^3 N)` given values of the `Shape233` residues alone
(`exists_eight_cycles_value_of_res233`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The size bound of one top over eight positions charged through the skeleton. -/
def skelTopBound8 (k w A : ℕ) : ℕ :=
  2 * (4 * (4 * w * A) + 1 + 8 * (w * (w * 16) * (4 * (4 * (4 * w * A))))) +
    (2 * k + 2) * (4 * (4 * w * A))

omit [Fintype V] in
/-- Cut at even offsets from `q` into four windows two long, each splitting at its first tuple or
its second as the marks allow, an alone class's arc sets over the windows number at most
`4 (4 w |A|)`. -/
lemma sum_card_arcsOver_even_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {P : CutPlan k 4} (hlen : ∀ s, P.len s = 2)
    (hcn : ∀ s, ∃ n : ℕ, P.c s = q + ((2 * n : ℕ) : ZMod k))
    (hw : ∀ n : ℕ, ¬ outAt ε q (2 * n + 1) ∨ ¬ inAt ε q (2 * n)) :
    ∑ s, (arcsOver dom P (aloneSet G dom ε) s).card ≤
      4 * (4 * w * (aloneSet G dom ε).card) := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  set A := aloneSet G dom ε with hAdef
  have harc : ∀ s, (arcsOver dom P A s).card ≤ 4 * w * A.card := by
    intro s
    obtain ⟨n, hcs⟩ := hcn s
    rcases hw n with hno | hno
    · have h := card_arcsOver_le_peak (dom := dom) P hAE s (j := 0) (by rw [hlen]; omega)
        (fun e _ r hr => absurd hr (Nat.not_lt_zero _))
        (fun e he r hr1 hr2 hpos hX => by
          rw [hlen] at hr2
          obtain rfl : r = 1 := by omega
          apply hno
          rw [hcs] at hpos
          exact (mark_out_iff hpos).mp ((mem_aloneSet he).2.mp (fatOutAlone_of_exit hX)))
      rw [hlen] at h
      simpa using h
    · have h := card_arcsOver_le_peak (dom := dom) P hAE s (j := 1) (by rw [hlen]; omega)
        (fun e he r hr hpos hE => by
          obtain rfl : r = 0 := by omega
          apply hno
          rw [hcs] at hpos
          simpa using (mark_in_iff hpos).mp ((mem_aloneSet he).1.mp (fatInAlone_of_entry hE)))
        (fun e _ r hr1 hr2 => absurd hr2 (by rw [hlen]; omega))
      rw [hlen] at h
      simpa using h
  calc ∑ s, (arcsOver dom P A s).card ≤ ∑ _s : ZMod 4, 4 * w * A.card :=
        Finset.sum_le_sum fun s _ => harc s
    _ = 4 * (4 * w * A.card) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Over eight positions, an alone class read from `q` and cut at the four even offsets: every
window splits at its first tuple or its second as the marks allow, the window at `q` holds at its
cut tuples fat at their first value alone or after it none, and so does the window before `q`; `S`
is a relation of at most `4 (4 w |A|)` pairs holding the two ends of every two tuples chained from
an even offset. Ranked by their pairs out and in of `S`, the cycles whose top among the four cuts
is the cut at `q` have a value of size at most `skelTopBound8`. -/
theorem exists_skelTop8_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k)
    (hw : ∀ n : ℕ, ¬ outAt ε q (2 * n + 1) ∨ ¬ inAt ε q (2 * n))
    (hb0 : outAt ε q 0 ∨ ¬ outAt ε q 1) (hb3 : outAt ε q 6 ∨ ¬ outAt ε q 7)
    (S : Finset (V × V))
    (hS : ∀ u y v : V, (u, y) ∈ aloneSet G dom ε → (y, v) ∈ aloneSet G dom ε → ∀ n : ℕ,
      dom u = q + ((2 * n : ℕ) : ZMod k) → (u, v) ∈ S)
    (hSc : S.card ≤ 4 * (4 * w * (aloneSet G dom ε).card)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below (fun v => (outOf S v).card + (inTo S v).card) (x (q + ((2 : ℕ) : ZMod k))) (x q) ∧
        Below (fun v => (outOf S v).card + (inTo S v).card) (x (q + ((4 : ℕ) : ZMod k))) (x q) ∧
        Below (fun v => (outOf S v).card + (inTo S v).card) (x (q + ((6 : ℕ) : ZMod k)))
          (x q))).image tupleSet ∧
      t.size ≤ skelTopBound8 k w (aloneSet G dom ε).card := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set A := aloneSet G dom ε with hAdef
  set τ : V → ℕ := fun v => (outOf S v).card + (inTo S v).card with hτ
  have hm : 2 + 2 + 2 < k := by omega
  set P := mirPlan q (a := 2) (b := 2) (c := 2) two_pos two_pos two_pos hm with hP
  have hc0 : P.c 0 = q := mirPlan_c0
  have hc1 : P.c 1 = q + ((2 : ℕ) : ZMod k) := mirPlan_c1
  have hc2 : P.c 2 = q + ((2 + 2 : ℕ) : ZMod k) := mirPlan_c2
  have hc3 : P.c 3 = q + ((2 + 2 + 2 : ℕ) : ZMod k) := mirPlan_c3
  have hlen : ∀ s, P.len s = 2 := by
    intro s
    have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
      generalize s = s'
      revert s'
      decide
    rcases hs with rfl | rfl | rfl | rfl
    · exact mirPlan_len0
    · exact mirPlan_len1
    · exact mirPlan_len2
    · rw [mirPlan_len3]
      omega
  have hcn : ∀ s : ZMod 4, P.c s = q + ((2 * s.val : ℕ) : ZMod k) := by
    intro s
    have h := P.c_natCast hlen s.val
    rwa [ZMod.natCast_zmod_val, hc0] at h
  have hU := sum_card_arcsOver_even_le G dom ε q hlen (fun s => ⟨s.val, hcn s⟩) hw
  -- the center pairs lie in `S`
  have hCS : centerE dom P A ⊆ S := by
    intro b hb
    obtain ⟨y, h1, h2, hd⟩ := mem_of_centerE_len_two hA (hlen _) hb rfl
    exact hS b.1 y b.2 h1 h2 _ (hd.trans (hcn _))
  have hC : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  have hnotOut : ∀ e ∈ A, ∀ o r : ℕ, dom e.1 = q + (o : ZMod k) + (r : ZMod k) →
      ¬ outAt ε q (o + r) → ¬ (G.FatOut e ∧ ¬ G.FatIn e) := fun e he _ _ hpos hno hfo =>
    hno ((mark_out_iff hpos).mp ((mem_aloneSet he).2.mp hfo))
  have h16 : w * w ≤ w * (w * Fintype.card (Bool × Bool × Bool × Bool)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  -- the halves' paths, charged over the covers of the windows at the top's cut and before it
  have hp0 : (pathsFrom (topE (centerE dom P A) (cdom dom P) τ) (cdom dom P) 0).card ≤
      w * (w * Fintype.card (Bool × Bool × Bool × Bool)) * (4 * S.card) := by
    rcases hb0 with ho | hno
    · obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_thin (G := G) hA hAE hrel (t := 0)
        (hlen 0) (fun e he hd hfi =>
          ((mem_aloneSet he).2.mpr (by rw [hd, hc0]; simpa [outAt] using ho)).2 hfi)
      exact (card_pathsFrom_topE_zero_le _ S hCS _ ch hcov hch).trans
        (Nat.mul_le_mul_right _ h16)
    · obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_notOut (G := G) hA hAE hrel (t := 0)
        (hlen 0) (fun e he hd => hnotOut e he 0 1 (by rw [hd, hc0]; simp) hno)
      exact card_pathsFrom_topE_zero_le _ S hCS _ ch hcov hch
  have hp2 : (pathsFrom (topE (centerE dom P A) (cdom dom P) τ) (cdom dom P) 2).card ≤
      w * (w * Fintype.card (Bool × Bool × Bool × Bool)) * (4 * S.card) := by
    rcases hb3 with ho | hno
    · obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_thin (G := G) hA hAE hrel (t := 3)
        (hlen 3) (fun e he hd hfi =>
          ((mem_aloneSet he).2.mpr (by rw [hd, hc3]; exact ho)).2 hfi)
      exact (card_pathsFrom_topE_two_le _ S hCS _ hC ch hcov hch).trans
        (Nat.mul_le_mul_right _ h16)
    · obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_notOut (G := G) hA hAE hrel (t := 3)
        (hlen 3) (fun e he hd => hnotOut e he 6 1 (by rw [hd, hc3]; push_cast; ring) hno)
      exact card_pathsFrom_topE_two_le _ S hCS _ hC ch hcov hch
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_bound_value P hA
    (topE (centerE dom P A) (cdom dom P) τ) topE_subset (topQ τ) (cycles_topE hC)
    (fun vu => Below τ vu.2 vu.1) hU hp0 hp2
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp only [topQ, hc0, hc1, hc2, hc3]
    constructor
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, h2⟩
  · refine hsz.trans ?_
    have hcard : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by
      simp [Fintype.card_prod, Fintype.card_bool]
    rw [hcard, ← hAdef]
    have hX : w * (w * 16) * (4 * S.card) ≤ w * (w * 16) * (4 * (4 * (4 * w * A.card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSc)
    unfold skelTopBound8
    omega

/-- Over eight positions, a consistent `Shape224` class read from `p` has a value of its cycles of
size at most four `skelTopBound8` plus three: each of its four cuts meets the conditions of
`exists_skelTop8_value` with `S` the center pairs of the cut at `p`, and the four tops' values sum.
-/
theorem exists_shape224_skel_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape224 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * skelTopBound8 k w (aloneSet G dom ε).card + 3 := by
  classical
  obtain ⟨-, -, -, o0, o2, o4, n1, n3, n7⟩ := hs
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  -- the marks repeat every eight offsets
  have hper : ∀ n : ℕ, (outAt ε p n ↔ outAt ε p (n % 8)) ∧ (inAt ε p n ↔ inAt ε p (n % 8)) := by
    intro n
    have h : (n : ZMod k) = ((n % 8 : ℕ) : ZMod k) := by
      rw [ZMod.natCast_eq_natCast_iff', hk8, Nat.mod_mod]
    unfold outAt inAt
    rw [h]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hnin : ∀ a : ℕ, outAt ε p a → ¬ inAt ε p a := fun a ho hi =>
    not_in_out_of_consistent hc p a ⟨hi, ho⟩
  have hwp : ∀ n : ℕ, ¬ outAt ε p (2 * n + 1) ∨ ¬ inAt ε p (2 * n) := by
    intro n
    rw [(hper (2 * n + 1)).1, (hper (2 * n)).2]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · left
      rw [show (2 * n + 1) % 8 = 1 by omega]
      exact n1
    · left
      rw [show (2 * n + 1) % 8 = 3 by omega]
      exact n3
    · right
      rw [show 2 * n % 8 = 4 by omega]
      exact hnin 4 o4
    · left
      rw [show (2 * n + 1) % 8 = 7 by omega]
      exact n7
  have hbp : ∀ n : ℕ, outAt ε p (2 * n) ∨ ¬ outAt ε p (2 * n + 1) := by
    intro n
    rw [(hper (2 * n)).1, (hper (2 * n + 1)).1]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · left
      rw [show 2 * n % 8 = 0 by omega]
      exact o0
    · left
      rw [show 2 * n % 8 = 2 by omega]
      exact o2
    · left
      rw [show 2 * n % 8 = 4 by omega]
      exact o4
    · right
      rw [show (2 * n + 1) % 8 = 7 by omega]
      exact n7
  -- the weights: pairs out and in among the center pairs of the cut at `p`
  have hm : 2 + 2 + 2 < k := by omega
  set P := mirPlan p (a := 2) (b := 2) (c := 2) two_pos two_pos two_pos hm with hP
  have hc0 : P.c 0 = p := mirPlan_c0
  have hlen : ∀ s, P.len s = 2 := by
    intro s
    have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
      generalize s = s'
      revert s'
      decide
    rcases hs with rfl | rfl | rfl | rfl
    · exact mirPlan_len0
    · exact mirPlan_len1
    · exact mirPlan_len2
    · rw [mirPlan_len3]
      omega
  have hcn : ∀ s : ZMod 4, P.c s = p + ((2 * s.val : ℕ) : ZMod k) := by
    intro s
    have h := P.c_natCast hlen s.val
    rwa [ZMod.natCast_zmod_val, hc0] at h
  set S := centerE dom P (aloneSet G dom ε) with hSdef
  have hSc : S.card ≤ 4 * (4 * w * (aloneSet G dom ε).card) :=
    (card_centerE_le P hA).trans
      (sum_card_arcsOver_even_le G dom ε p hlen (fun s => ⟨s.val, hcn s⟩) hwp)
  set τ : V → ℕ := fun v => (outOf S v).card + (inTo S v).card with hτ
  -- the top at each even offset
  have htop : ∀ o a : ℕ, o = 2 * a → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below τ (x (p + (o : ZMod k) + ((2 : ℕ) : ZMod k))) (x (p + (o : ZMod k))) ∧
        Below τ (x (p + (o : ZMod k) + ((4 : ℕ) : ZMod k))) (x (p + (o : ZMod k))) ∧
        Below τ (x (p + (o : ZMod k) + ((6 : ℕ) : ZMod k))) (x (p + (o : ZMod k))))).image
          tupleSet ∧
      t.size ≤ skelTopBound8 k w (aloneSet G dom ε).card := by
    intro o a hoa
    subst hoa
    refine exists_skelTop8_value G dom hdom hrel hk8 ε _ ?_ ?_ ?_ S ?_ hSc
    · intro n
      rw [outAt_shift, inAt_shift]
      have h := hwp (a + n)
      rwa [show 2 * (a + n) + 1 = 2 * a + (2 * n + 1) by ring,
        show 2 * (a + n) = 2 * a + 2 * n by ring] at h
    · rw [outAt_shift, outAt_shift]
      simpa using hbp a
    · rw [outAt_shift, outAt_shift]
      have h := hbp (a + 3)
      rwa [show 2 * (a + 3) + 1 = 2 * a + 7 by ring, show 2 * (a + 3) = 2 * a + 6 by ring] at h
    · intro u y v h1 h2 n hu
      have hu' : dom u = P.c ((a + n : ℕ) : ZMod 4) := by
        rw [P.c_natCast hlen, hc0, hu]
        push_cast
        ring
      exact mem_centerE_of_len_two hA (by omega) (hlen _) h1 h2 hu'
  obtain ⟨t0, hv0, he0, hs0⟩ := htop 0 0 rfl
  obtain ⟨t1, hv1, he1, hs1⟩ := htop 2 1 rfl
  obtain ⟨t2, hv2, he2, hs2⟩ := htop 4 2 rfl
  obtain ⟨t3, hv3, he3, hs3⟩ := htop 6 3 rfl
  rw [natCast_add_pos (s := 0) (t := 2) (u := 2) (by omega),
    natCast_add_pos (s := 0) (t := 4) (u := 4) (by omega),
    natCast_add_pos (s := 0) (t := 6) (u := 6) (by omega)] at he0
  rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
    natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
    natCast_add_pos (s := 2) (t := 6) (u := 0) (by omega)] at he1
  rw [natCast_add_pos (s := 4) (t := 2) (u := 6) (by omega),
    natCast_add_pos (s := 4) (t := 4) (u := 0) (by omega),
    natCast_add_pos (s := 4) (t := 6) (u := 2) (by omega)] at he2
  rw [natCast_add_pos (s := 6) (t := 2) (u := 0) (by omega),
    natCast_add_pos (s := 6) (t := 4) (u := 2) (by omega),
    natCast_add_pos (s := 6) (t := 6) (u := 4) (by omega)] at he3
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → p + (a : ZMod k) ≠ p + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab p
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops4 hA τ
    (hne 0 2 (by omega) (by omega) (by omega)) (hne 0 4 (by omega) (by omega) (by omega))
    (hne 0 6 (by omega) (by omega) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    (hne 2 6 (by omega) (by omega) (by omega)) (hne 4 6 (by omega) (by omega) (by omega))
    hv0 hv1 hv2 hv3 he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

/-- The 8-cycles of every width-`w` chain graph have a value of size at most `4^8 + 1` plus `4^8`
per-class bounds, each `O(w^3 N)`, plus `4^8` times `4 B` and `O(w^3 N)`, given values of size at
most `B` for the residues of the `Shape233` classes at their corners: the `Shape224` classes need
none. -/
theorem exists_eight_cycles_value_of_res233 (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) {B : ℕ}
    (hra : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape233 ε p →
      outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233a G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hrb : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape233 ε p →
      inAt ε p 6 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233b G.deg p)).image tupleSet ∧
        t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * (classBound8 k w G.E.card +
        (4 * (topBound8 k w G.E.card G.E.card + B + 1) + 3 +
          (4 * skelTopBound8 k w G.E.card + 3))) := by
  refine exists_eight_cycles_value_of_corners G dom hdom hrel hk8
    (fun ε hc q b1 b2 hw hb1 hb12 hb2 hv1 hv2 hno _ => ?_)
  have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
  refine exists_threeValley8_value_of_shapes G dom hk8 ε hc hw hb1 hb12 hb2 hv1 hv2 hno
    (fun p hs => ?_) (fun p hs => ?_)
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape233_res_value G dom hdom hrel hk8 ε hc p hs
      (hra ε hc p hs) (hrb ε hc p hs)
    refine ⟨t, hv, he, hsz.trans ?_⟩
    have htop : topBound8 k w (aloneSet G dom ε).card G.E.card ≤
        topBound8 k w G.E.card G.E.card := by
      unfold topBound8
      gcongr
    omega
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape224_skel_value G dom hdom hrel hk8 ε hc p hs
    refine ⟨t, hv, he, hsz.trans ?_⟩
    have hsk : skelTopBound8 k w (aloneSet G dom ε).card ≤ skelTopBound8 k w G.E.card := by
      unfold skelTopBound8
      gcongr
    omega

end CutValue

end BaseMonoidLattice
