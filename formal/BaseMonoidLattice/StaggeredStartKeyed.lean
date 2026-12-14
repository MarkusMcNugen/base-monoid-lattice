/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.StaggeredShift
public import BaseMonoidLattice.StartKeyed

/-!
# Flat start-keying on R16's staggered variant grows as `w^3 N`

`docs/MULTI_BASE_LATTICE.md`, where the values stand: flat start-keying grows as `w^3 N` on R16's
staggered variant, with no subsets, as the joint value does (`StaggeredShift.joint_not_quadratic`).
The staggered variant shares each rest start among holders, so its rest starts are fat and the
start-keyed value keeps their R entries; at an interior meeting value a holder keeps at least
`w - 1` of them, one per run of the base whose start in its window it does not miss. Over the
interior triples the start-keyed value's R entries beyond the first exceed `C (w + 1)^2 N` once
`w ≥ 80 C + 8`, so no `w^2 N` bound holds.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace StaggeredShift

open SixDomains
open ShiftLattice (nb nh nz nq top pad)

variable {w n s : ℕ}

/-- The chain of a rest start's tuple into its holder is the start's chain `a`. -/
lemma k5 {i a : ℕ} (ha : a < w) :
    (graph w n s).chainOf (6 * start w i a + 5, 6 * i) = ClosedWalker.fin (w + 1) a := by
  rw [chainOf_eq]
  have h1 : (6 * start w i a + 5) % 6 = 5 := by omega
  have h2 : (6 * start w i a + 5) / 6 = start w i a := by omega
  have h3 : 6 * i / 6 = i := by omega
  simp only [h1, h2, h3]
  exact ch5 ha

/-- A rest start of a run at or above `w` is shared: another holder at a different place of the run
keeps the same start in the same chain. -/
lemma exists_shared_holder {i a : ℕ} (hw : 2 ≤ w) (ha : a < w)
    (hq : w ≤ start w i a - w * w) (hb : (start w i a - w * w + 1) * w ≤ n) :
    ∃ i', i' < n ∧ 6 * i' ≠ 6 * i ∧ start w i' a = start w i a := by
  have hw0 : 0 < w := by omega
  have hsge : w * w ≤ start w i a := le_trans (Nat.le_add_left _ _) start_ge
  set q := start w i a - w * w with hqdef
  set p' := if i % w = 0 then 1 else 0 with hp'
  have hp'w : p' < w := by rw [hp']; split_ifs <;> omega
  have hp'p : p' ≠ i % w := by rw [hp']; split_ifs <;> omega
  set c' := if w ≤ p' + a then 1 else 0 with hc'
  have hc'1 : c' ≤ 1 := by rw [hc']; split_ifs <;> omega
  refine ⟨(q - a - c') * w + p', ?_, ?_, ?_⟩
  · have h1 : q - a - c' ≤ q := by omega
    have h2 : (q - a - c') * w ≤ q * w := Nat.mul_le_mul_right w h1
    have h3 : (q + 1) * w = q * w + w := by ring
    omega
  · have hmod : ((q - a - c') * w + p') % w = p' := radix_mod hp'w
    intro h6
    have hii : (q - a - c') * w + p' = i := by omega
    rw [hii] at hmod
    exact hp'p hmod.symm
  · have hval : start w ((q - a - c') * w + p') a = q - a - c' + w * w + a + c' := by
      unfold start
      rw [radix_div hp'w, radix_mod hp'w, hc']
    rw [hval]
    omega

/-- The staggered variant's rest starts are fat: a run's start at or above `w` is kept by another
holder in the same chain. -/
lemma fatOut_rest {i a : ℕ} (hw : 2 ≤ w) (ha : a < w)
    (hq : w ≤ start w i a - w * w) (hb : (start w i a - w * w + 1) * w ≤ n) :
    (graph w n s).FatOut (6 * start w i a + 5, 6 * i) := by
  obtain ⟨i', hi', hne, heq⟩ := exists_shared_holder hw ha hq hb
  refine ⟨(6 * start w i a + 5, 6 * i'), ?_, rfl, hne, ?_⟩
  · have he : 6 * start w i a + 5 = 6 * start w i' a + 5 := by rw [heq]
    rw [he]
    exact t5 hi' ha
  · have he : 6 * start w i a + 5 = 6 * start w i' a + 5 := by rw [heq]
    rw [show (6 * start w i a + 5, 6 * i') = (6 * start w i' a + 5, 6 * i') from by rw [he],
      k5 ha, k5 ha]

/-- A holder has at most one rest start per chain, so its rest starts are thin at the holder. -/
lemma notFatIn_rest {i a : ℕ} (ha : a < w) :
    ¬ (graph w n s).FatIn (6 * start w i a + 5, 6 * i) := by
  rintro ⟨⟨x, y⟩, he', h2, h1, hch⟩
  dsimp only at h2 h1 hch
  subst h2
  have hd := decode (R := rel w n s) he'
  have hx5 : x % 6 = 5 := by have := hd.2; omega
  rw [hx5] at hd
  obtain ⟨i'', a', ⟨_hi'', ha'⟩, hia⟩ := mem_rel5.mp hd.1
  have f2 : i'' = i := by have h := congrArg Prod.snd hia; omega
  subst i''
  have f1 : start w i a' = x / 6 := congrArg Prod.fst hia
  have hxv : x = 6 * start w i a' + 5 := by rw [f1]; omega
  rw [hxv] at h1 hch
  rw [k5 ha', k5 ha] at hch
  have : a' = a := ClosedWalker.fin_inj (by omega) (by omega) hch
  subst this
  exact h1 rfl

/-- The chain of a value of the fourth domain into its run's start is the run's offset `e`. -/
lemma k4 {q e : ℕ} :
    (graph w n s).chainOf (6 * q + 4, 6 * (q / w + e * (w + 1)) + 5) =
      ClosedWalker.fin (w + 1) e := by
  rw [chainOf_eq]
  have h1 : (6 * q + 4) % 6 = 4 := by omega
  have h2 : (6 * q + 4) / 6 = q := by omega
  have h3 : (6 * (q / w + e * (w + 1)) + 5) / 6 = q / w + e * (w + 1) := by omega
  simp only [h1, h2, h3]
  exact ch4

/-- A value of the fourth domain reaches its runs' starts one per chain, so each such edge is
thin at the fourth-domain value. -/
lemma rel4_thin_of_edge {q x5 : ℕ} (hE : (6 * q + 4, x5) ∈ (graph w n s).E) :
    ¬ (graph w n s).FatOut (6 * q + 4, x5) := by
  rintro ⟨e', he', h1, h2, hch⟩
  dsimp only at h1 h2 hch
  have hd0 := decode (R := rel w n s) hE
  have h4 : (6 * q + 4) % 6 = 4 := by omega
  have hq6 : (6 * q + 4) / 6 = q := by omega
  rw [h4, hq6] at hd0
  obtain ⟨q0, e0, ⟨-, he0⟩, hqe0⟩ := mem_rel4.mp hd0.1
  have g1 : q0 = q := congrArg Prod.fst hqe0
  have g2 : q0 / w + e0 * (w + 1) = x5 / 6 := congrArg Prod.snd hqe0
  subst q0
  have hx5 : x5 = 6 * (q / w + e0 * (w + 1)) + 5 := by
    have h := hd0.2
    rw [g2]; omega
  have hd := decode (R := rel w n s) he'
  rw [h1, h4, hq6] at hd
  obtain ⟨q1, e1, ⟨-, he1'⟩, hqe1⟩ := mem_rel4.mp hd.1
  have f1 : q1 = q := congrArg Prod.fst hqe1
  have f2 : q1 / w + e1 * (w + 1) = e'.2 / 6 := congrArg Prod.snd hqe1
  subst q1
  have h5 : e'.2 % 6 = 5 := by have := hd.2; omega
  have he1 : e' = (6 * q + 4, 6 * (q / w + e1 * (w + 1)) + 5) := Prod.ext h1 (by rw [f2]; omega)
  rw [he1, hx5, k4, k4] at hch
  have hee := ClosedWalker.fin_inj (by omega) (by omega) hch
  apply h2
  rw [he1, hx5]
  dsimp only
  rw [hee]

/-- The staggered start-keyed interior index: a holder of row `p + w` (so `w ≤ i / w`) and column
`c`, with the rows reaching `n / w - 2 w` so the holder and its shared witness stay below `n`; the
base's run offset `t`, its place `d`, and a meeting value `u`. -/
def sidx (w n s : ℕ) : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ) :=
  ((range (n / w - 2 * w) ×ˢ range w) ×ˢ (range (w * w - w - 1) ×ˢ range w)) ×ˢ range s

/-- A start-keyed index's holder: row `p + w`, column `c`. -/
def sholder (w : ℕ) (x : ((ℕ × ℕ) × ℕ × ℕ) × ℕ) : ℕ := (x.1.1.1 + w) * w + x.1.1.2

/-- A start-keyed index's base: run `sholder / w + 3 + t`, place `d`. -/
def sbase (w : ℕ) (x : ((ℕ × ℕ) × ℕ × ℕ) × ℕ) : ℕ :=
  (sholder w x / w + 3 + x.1.2.1) * w + x.1.2.2

lemma card_sidx :
    (sidx w n s).card = (n / w - 2 * w) * w * ((w * w - w - 1) * w) * s := by
  unfold sidx
  rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range, Finset.card_range]

/-- A start-keyed index's holder lies below `n`, its base is interior to the holder's window and
reached from it, and the holder satisfies the sharing bounds `w ≤ i / w` and
`(i / w + w + 1) w ≤ n`. -/
lemma sidx_facts (hw : 2 ≤ w) {x : ((ℕ × ℕ) × ℕ × ℕ) × ℕ} (hx : x ∈ sidx w n s) :
    sholder w x < n ∧ x.2 < s ∧ sbase w x / w = sholder w x / w + 3 + x.1.2.1 ∧
      sbase w x < nz w n ∧ sholder w x / w + 3 ≤ sbase w x / w ∧
      sbase w x / w + w ≤ sholder w x / w + w * w + 1 ∧ sholder w x ≤ sbase w x ∧
      sbase w x - sholder w x < w * w * w ∧ w ≤ sholder w x / w ∧
      (sholder w x / w + w + 1) * w ≤ n := by
  obtain ⟨hp, hcc, ht, hd, hu⟩ :
      x.1.1.1 < n / w - 2 * w ∧ x.1.1.2 < w ∧ x.1.2.1 < w * w - w - 1 ∧ x.1.2.2 < w ∧ x.2 < s := by
    simp only [sidx, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2, hx.2⟩
  have hw0 : 0 < w := by omega
  have hdw : sholder w x / w = x.1.1.1 + w := by unfold sholder; exact radix_div hcc
  have hww : w + 2 ≤ w * w := by nlinarith
  have hdiv : sbase w x / w = sholder w x / w + 3 + x.1.2.1 := by
    unfold sbase; exact radix_div hd
  have hb1 : sbase w x < (sholder w x / w + 3 + x.1.2.1 + 1) * w := by
    unfold sbase; rw [Nat.add_one_mul]; omega
  have hb2 : (sholder w x / w + 3 + x.1.2.1 + 1) * w ≤ (sholder w x / w + w * w) * w :=
    Nat.mul_le_mul_right _ (by omega)
  have hb3 : (sholder w x / w + w * w) * w = sholder w x / w * w + w * w * w := by ring
  have hb4 : sholder w x / w * w ≤ sholder w x := Nat.div_mul_le_self _ _
  have hb5 := Nat.div_add_mod' (sholder w x) w
  have hb6 := Nat.mod_lt (sholder w x) (by omega : 0 < w)
  have hb7 : (sholder w x / w + 3) * w ≤ sbase w x := by
    unfold sbase
    have := Nat.mul_le_mul_right w (Nat.le_add_right (sholder w x / w + 3) x.1.2.1)
    omega
  have hb8 : (sholder w x / w + 3) * w = sholder w x / w * w + 3 * w := by ring
  have hDle : n / w * w ≤ n := Nat.div_mul_le_self n w
  have hhn : sholder w x < n := by
    have hpw : x.1.1.1 + w + 1 ≤ n / w := by omega
    have e : (x.1.1.1 + w + 1) * w = (x.1.1.1 + w) * w + w := by ring
    have h2 : (x.1.1.1 + w + 1) * w ≤ n / w * w := Nat.mul_le_mul_right w hpw
    unfold sholder
    omega
  have hN : (sholder w x / w + w + 1) * w ≤ n := by
    rw [hdw]
    have hpw : x.1.1.1 + w + w + 1 ≤ n / w := by omega
    have h2 : (x.1.1.1 + w + w + 1) * w ≤ n / w * w := Nat.mul_le_mul_right w hpw
    omega
  refine ⟨hhn, hu, hdiv, ?_, by omega, by omega, by omega, by omega, by rw [hdw]; omega, hN⟩
  unfold nz nh nb
  omega

/-- A start-keyed index's meeting value with the holder's set of rest starts reaching it. -/
noncomputable def skey (w n s : ℕ) (pos : ℕ → ℕ) (x : ((ℕ × ℕ) × ℕ × ℕ) × ℕ) :
    ℕ × Finset ℕ :=
  (6 * (sbase w x * s + x.2) + 3, (graph w n s).rset
    ((graph w n s).liveAt pos (pos (6 * sholder w x))) (6 * sholder w x)
    (6 * (sbase w x * s + x.2) + 3))

section StartKeyed

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph w n s).deg v ≤ (graph w n s).deg u)

include hpos in
/-- An interior run's start in holder `i`'s window is one of the holder's rest starts reaching the
meeting value `6 (β s + u) + 3`: it is fat at the holder, thin into it, and reached through the
fourth-domain value `6 (β + c w) + 4` joined thin there. -/
lemma mem_rset_tw (hw : 2 ≤ w) {i β u c : ℕ} (hi : i < n) (hβ : β < nz w n) (hu : u < s)
    (hq : β + c * w < nq w n) (hc : c < w) (h1 : i / w + 3 ≤ β / w + c)
    (h2 : β / w + c ≤ i / w + w * w)
    (hne : tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w)
    (hR : w ≤ i / w) (hN : (i / w + w + 1) * w ≤ n) :
    6 * tw w (i / w) (β / w + c) + 5 ∈ (graph w n s).rset
      ((graph w n s).liveAt pos (pos (6 * i))) (6 * i) (6 * (β * s + u) + 3) := by
  have hw0 : 0 < w := by omega
  obtain ⟨heq, hlo, hhi⟩ := tw_spec h1 h2
  obtain ⟨a, ha, hst⟩ := exists_start hw0 hlo hhi hne
  have hsf := mem_startsFrom_tw hpos hw0 hi hq h1 h2 hne
  rw [ChainGraph.mem_startsFrom] at hsf
  obtain ⟨hx4x5, hx56i⟩ := hsf
  rw [(graph w n s).mem_rset]
  refine ⟨?_, ?_⟩
  · rw [(graph w n s).mem_restStarts]
    refine ⟨hx56i, ?_, ?_⟩
    · rw [← hst]; exact notFatIn_rest ha
    · rw [← hst]
      have hge : i / w + w * w ≤ start w i a := start_ge
      have hle : start w i a ≤ i / w + w * w + w := start_le ha
      refine fatOut_rest hw ha (by omega) ?_
      calc (start w i a - w * w + 1) * w ≤ (i / w + w + 1) * w :=
            Nat.mul_le_mul_right w (by omega)
        _ ≤ n := hN
  · refine ⟨6 * (β + c * w) + 4, (graph w n s).mem_rIn.mpr ⟨?_, hx4x5, ?_⟩⟩
    · exact mem_live_holder hpos hw0 hi (t3 hβ hu hc) (Or.inr (by omega)) (Or.inr (by omega))
    · exact rel4_thin_of_edge (((graph w n s).mem_liveAt.mp hx4x5).1)

include hpos in
/-- At an interior meeting value, holder `i` keeps at least `w - 1` rest starts reaching it: one
per run of the base whose start in the window is not the holder's miss. -/
lemma card_rset_ge (hw : 2 ≤ w) {i β u : ℕ} (hi : i < n) (hβ : β < nz w n) (hu : u < s)
    (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1)
    (hR : w ≤ i / w) (hN : (i / w + w + 1) * w ≤ n) :
    w - 1 ≤ ((graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
      (6 * (β * s + u) + 3)).card := by
  classical
  have hw0 : 0 < w := by omega
  set C := (range w).filter (fun c => tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w)
    with hC
  have hcw : ∀ c < w, c * w < w * w := fun c hc => Nat.mul_lt_mul_of_pos_right hc hw0
  have hmap : ∀ c ∈ C, 6 * tw w (i / w) (β / w + c) + 5 ∈ (graph w n s).rset
      ((graph w n s).liveAt pos (pos (6 * i))) (6 * i) (6 * (β * s + u) + 3) := by
    intro c hc
    obtain ⟨hc, hne⟩ := Finset.mem_filter.mp hc
    have hc' := Finset.mem_range.mp hc
    have hq : β + c * w < nq w n := by
      have := hcw c hc'
      unfold nq
      omega
    exact mem_rset_tw hpos hw hi hβ hu hq hc' (by omega) (by omega) hne hR hN
  have hinj : Set.InjOn (fun c => 6 * tw w (i / w) (β / w + c) + 5) C := by
    intro c hc c' hc' h
    have htweq : tw w (i / w) (β / w + c) = tw w (i / w) (β / w + c') := by
      simp only at h
      omega
    exact tw_inj (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hc').1) htweq
  have hle : C.card ≤ ((graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
      (6 * (β * s + u) + 3)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact hmap c hc)
  have hmiss : ((range w).filter (fun c => ¬ tw w (i / w) (β / w + c) ≠
      i / w + w * w + w - i % w)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc c' hc'
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1', hc2'⟩ := Finset.mem_filter.mp hc'
    exact tw_inj (Finset.mem_range.mp hc1) (Finset.mem_range.mp hc1')
      ((not_not.mp hc2).trans (not_not.mp hc2').symm)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := range w) (fun c => tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w)
  rw [Finset.card_range, ← hC] at hsplit
  omega

/-- A rest start of holder `i'` reaching a value is one of the holder's own window starts. -/
lemma rset_start {i' v z x5 : ℕ}
    (h : x5 ∈ (graph w n s).rset ((graph w n s).liveAt pos (pos v)) (6 * i') z) :
    ∃ a, a < w ∧ x5 = 6 * start w i' a + 5 := by
  have hrs := ((graph w n s).mem_rset.mp h).1
  have hE := ((graph w n s).mem_restStarts.mp hrs).1
  have hEe := ((graph w n s).mem_liveAt.mp hE).1
  have hd := decode (R := rel w n s) hEe
  have hi6 : (6 * i') / 6 = i' := by omega
  have h5 : x5 % 6 = 5 := by have := hd.2; omega
  rw [h5, hi6] at hd
  obtain ⟨j, a, ⟨-, ha⟩, hja⟩ := mem_rel5.mp hd.1
  have fa : start w j a = x5 / 6 := congrArg Prod.fst hja
  have fj : j = i' := congrArg Prod.snd hja
  subst j
  exact ⟨a, ha, by rw [fa]; omega⟩

include hpos in
/-- If two holders keep the same rest starts at an interior meeting value, the second's run is at
most two after the first's. -/
lemma run_le_rset (hw : 2 ≤ w) {i i' β u : ℕ} (hi : i < n) (_hi' : i' < n) (hβ : β < nz w n)
    (hu : u < s) (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1)
    (hR : w ≤ i / w) (hN : (i / w + w + 1) * w ≤ n)
    (heq : (graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
        (6 * (β * s + u) + 3) =
      (graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i'))) (6 * i')
        (6 * (β * s + u) + 3)) :
    i' / w ≤ i / w + 2 := by
  classical
  have hw0 : 0 < w := by omega
  obtain ⟨hcard, hsub⟩ := card_twSet (r := i / w) (J := β / w) h1 h2
  set T := (range w).image (fun c => tw w (i / w) (β / w + c)) with hT
  set W := Finset.Icc (i / w + w * w) (i / w + w * w + w) with hW
  set m := i / w + w * w + w - i % w with hm
  have hWc : W.card = w + 1 := by
    rw [hW, Nat.card_Icc]
    omega
  have hWT : (W \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hWc, hcard]
    omega
  have hV : 2 ≤
      (({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} : Finset ℕ).erase m).card := by
    have h3 : ({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    have h4 := Finset.pred_card_le_card_erase (s := ({i / w + w * w, i / w + w * w + 1,
      i / w + w * w + 2} : Finset ℕ)) (a := m)
    omega
  obtain ⟨v, hvV, hvT⟩ : ∃ v ∈ ({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} :
      Finset ℕ).erase m, v ∈ T := by
    by_contra hno
    rw [not_exists] at hno
    have hsub2 : ({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} : Finset ℕ).erase m ⊆
        W \ T := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨?_, fun hvT => hno v ⟨hv, hvT⟩⟩
      have hv' := (Finset.mem_erase.mp hv).2
      rw [hW, Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      omega
    have := Finset.card_le_card hsub2
    omega
  obtain ⟨hvm, hv3⟩ := Finset.mem_erase.mp hvV
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hvT
  have hc' := Finset.mem_range.mp hc
  have hq : β + c * w < nq w n := by
    have := Nat.mul_lt_mul_of_pos_right hc' hw0
    unfold nq
    omega
  have hmem := mem_rset_tw hpos hw hi hβ hu hq hc' (by omega) (by omega) hvm hR hN
  rw [heq] at hmem
  obtain ⟨a, -, hx⟩ := rset_start hmem
  have hst := start_ge (w := w) (i := i') (a := a)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
  omega

include hpos in
/-- Two holders of one run keeping the same rest starts at an interior meeting value: the miss of
the first is not a start of the base's runs. -/
lemma miss_notMem_rset (hw : 2 ≤ w) {i i' β u c : ℕ} (_hi : i < n) (hi' : i' < n)
    (hβ : β < nz w n) (hu : u < s) (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1)
    (hrun : i / w = i' / w) (hs : i % w ≠ i' % w) (hc : c < w)
    (hR : w ≤ i / w) (hN : (i / w + w + 1) * w ≤ n)
    (heq : (graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
        (6 * (β * s + u) + 3) =
      (graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i'))) (6 * i')
        (6 * (β * s + u) + 3)) :
    tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w := by
  intro hmiss
  have hw0 : 0 < w := by omega
  have hsw : i % w < w := Nat.mod_lt _ hw0
  have hsw' : i' % w < w := Nat.mod_lt _ hw0
  have hq : β + c * w < nq w n := by
    have := Nat.mul_lt_mul_of_pos_right hc hw0
    unfold nq
    omega
  have hne' : tw w (i' / w) (β / w + c) ≠ i' / w + w * w + w - i' % w := by
    rw [← hrun, hmiss]
    exact fun h => hs (miss_inj hsw hsw' h)
  have hmem := mem_rset_tw hpos hw hi' hβ hu hq hc (by omega) (by omega) hne'
    (by rw [← hrun]; exact hR) (by rw [← hrun]; exact hN)
  rw [← heq] at hmem
  obtain ⟨a, -, hx⟩ := rset_start hmem
  have hst := start_ne (w := w) (i := i) (a := a) hw0
  rw [← hrun] at hx
  apply hst
  rw [← hmiss]
  omega

include hpos in
/-- Two holders of one run keeping the same rest starts at an interior meeting value are the same
holder. -/
lemma same_run_rset (hw : 2 ≤ w) {i i' β u : ℕ} (hi : i < n) (hi' : i' < n) (hβ : β < nz w n)
    (hu : u < s) (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1)
    (hrun : i / w = i' / w) (hR : w ≤ i / w) (hN : (i / w + w + 1) * w ≤ n)
    (heq : (graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
        (6 * (β * s + u) + 3) =
      (graph w n s).rset ((graph w n s).liveAt pos (pos (6 * i'))) (6 * i')
        (6 * (β * s + u) + 3)) :
    i = i' := by
  classical
  have hw0 : 0 < w := by omega
  by_contra hii
  have hs : i % w ≠ i' % w := by
    intro h
    apply hii
    rw [← Nat.div_add_mod i w, ← Nat.div_add_mod i' w, hrun, h]
  obtain ⟨hcard, hsub⟩ := card_twSet (r := i / w) (J := β / w) h1 h2
  set T := (range w).image (fun c => tw w (i / w) (β / w + c)) with hT
  set W := Finset.Icc (i / w + w * w) (i / w + w * w + w) with hW
  have hWc : W.card = w + 1 := by
    rw [hW, Nat.card_Icc]
    omega
  have hWT : (W \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hWc, hcard]
    omega
  have hsw : i % w < w := Nat.mod_lt _ hw0
  have hsw' : i' % w < w := Nat.mod_lt _ hw0
  have hm1 : i / w + w * w + w - i % w ∈ W \ T := by
    refine Finset.mem_sdiff.mpr ⟨miss_mem hsw, fun hT' => ?_⟩
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hT'
    exact miss_notMem_rset hpos hw hi hi' hβ hu h1 h2 hrun hs (Finset.mem_range.mp hc)
      hR hN heq hce
  have hm2 : i / w + w * w + w - i' % w ∈ W \ T := by
    refine Finset.mem_sdiff.mpr ⟨miss_mem hsw', fun hT' => ?_⟩
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hT'
    have h1' : i' / w + 3 ≤ β / w := by omega
    have h2' : β / w + w ≤ i' / w + w * w + 1 := by omega
    have := miss_notMem_rset hpos hw hi' hi hβ hu h1' h2' hrun.symm (Ne.symm hs)
      (Finset.mem_range.mp hc) (by omega) (by rw [← hrun]; exact hN) heq.symm
    rw [← hrun] at this
    exact this hce
  exact hs (miss_inj hsw hsw' (Finset.card_le_one.mp (le_of_eq hWT) _ hm1 _ hm2))

include hpos in
/-- Each start-keyed index's key is one of the start-keyed value's distinct U contents. -/
lemma skey_mem (hw : 2 ≤ w) {x : ((ℕ × ℕ) × ℕ × ℕ) × ℕ} (hx : x ∈ sidx w n s) :
    skey w n s pos x ∈ (graph w n s).support.biUnion ((graph w n s).ukeys pos) := by
  classical
  obtain ⟨hhn, hu, -, hβ, h1, h2, hle, hlt, hR, hN⟩ := sidx_facts hw hx
  have hw0 : 0 < w := by omega
  rw [Finset.mem_biUnion]
  refine ⟨6 * sholder w x, ?_, ?_⟩
  · unfold ChainGraph.support
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, t0 (s := s) hhn (by omega : 0 < w) (by norm_num : 0 < 2), rfl⟩)
  · unfold skey
    apply (graph w n s).mem_ukeys
    · have := mem_fwdMeet_holder hpos hw0 hhn (d := sbase w x - sholder w x) hlt hu
      rwa [Nat.add_sub_cancel' hle] at this
    · have hcard := card_rset_ge hpos hw hhn hβ hu h1 h2 hR hN
      exact Finset.card_pos.mp (by omega)

include hpos in
/-- Each start-keyed index's content holds at least `w - 1` rest starts. -/
lemma skey_card (hw : 2 ≤ w) {x : ((ℕ × ℕ) × ℕ × ℕ) × ℕ} (hx : x ∈ sidx w n s) :
    w - 1 ≤ (skey w n s pos x).2.card := by
  obtain ⟨hhn, hu, -, hβ, h1, h2, -, -, hR, hN⟩ := sidx_facts hw hx
  simpa only [skey] using card_rset_ge hpos hw hhn hβ hu h1 h2 hR hN

include hpos in
/-- Two start-keyed indices with one key have holders in runs at most two apart, and are equal in
one run. -/
lemma skey_fiber (hw : 2 ≤ w) {x x' : ((ℕ × ℕ) × ℕ × ℕ) × ℕ} (hx : x ∈ sidx w n s)
    (hx' : x' ∈ sidx w n s) (h : skey w n s pos x = skey w n s pos x') :
    sholder w x' / w ≤ sholder w x / w + 2 ∧
      (sholder w x / w = sholder w x' / w → x = x') := by
  obtain ⟨hhn, hu, -, hβ, h1, h2, -, -, hR, hN⟩ := sidx_facts hw hx
  obtain ⟨hhn', hu', -, -, -, -, -, -, -, -⟩ := sidx_facts hw hx'
  have hz : sbase w x * s + x.2 = sbase w x' * s + x'.2 := by
    have := congrArg Prod.fst h
    simp only [skey] at this
    omega
  obtain ⟨hbb, huu⟩ := radix_inj hu hu' hz
  have hU := congrArg Prod.snd h
  simp only [skey] at hU
  rw [← hbb, ← huu] at hU
  refine ⟨run_le_rset hpos hw hhn hhn' hβ hu h1 h2 hR hN hU, fun hrun => ?_⟩
  have hii := same_run_rset hpos hw hhn hhn' hβ hu h1 h2 hrun hR hN hU
  have hcc : x.1.1.2 < w := by
    simp only [sidx, Finset.mem_product, Finset.mem_range] at hx
    exact hx.1.1.2
  have hcc' : x'.1.1.2 < w := by
    simp only [sidx, Finset.mem_product, Finset.mem_range] at hx'
    exact hx'.1.1.2
  have hdd : x.1.2.2 < w := by
    simp only [sidx, Finset.mem_product, Finset.mem_range] at hx
    exact hx.1.2.2
  have hdd' : x'.1.2.2 < w := by
    simp only [sidx, Finset.mem_product, Finset.mem_range] at hx'
    exact hx'.1.2.2
  unfold sholder at hii
  obtain ⟨he1, he2⟩ := radix_inj hcc hcc' hii
  have hbbu : (sholder w x / w + 3 + x.1.2.1) * w + x.1.2.2 =
      (sholder w x' / w + 3 + x'.1.2.1) * w + x'.1.2.2 := hbb
  obtain ⟨he3, he4⟩ := radix_inj hdd hdd' hbbu
  exact Prod.ext (Prod.ext (Prod.ext (by omega) he2) (Prod.ext (by omega) he4)) huu

include hpos in
/-- At most five start-keyed indices share a key. -/
lemma card_sfiber_le (hw : 2 ≤ w) (y : ℕ × Finset ℕ) :
    ((sidx w n s).filter (fun x => skey w n s pos x = y)).card ≤ 5 := by
  classical
  rcases ((sidx w n s).filter (fun x => skey w n s pos x = y)).eq_empty_or_nonempty with hF | hF
  · rw [hF]
    simp
  · obtain ⟨x₀, hx₀⟩ := hF
    obtain ⟨hx₀i, hx₀k⟩ := Finset.mem_filter.mp hx₀
    have hinj : Set.InjOn (fun x : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => sholder w x / w)
        ((sidx w n s).filter (fun x => skey w n s pos x = y)) := by
      intro x hx x' hx' h
      obtain ⟨hxi, hxk⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxi', hxk'⟩ := Finset.mem_filter.mp hx'
      exact (skey_fiber hpos hw hxi hxi' (hxk.trans hxk'.symm)).2 h
    rw [← Finset.card_image_of_injOn hinj]
    calc _ ≤ (Finset.Icc (sholder w x₀ / w - 2) (sholder w x₀ / w + 2)).card := by
          apply Finset.card_le_card
          intro r hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨hxi, hxk⟩ := Finset.mem_filter.mp hx
          have a1 := (skey_fiber hpos hw hx₀i hxi (hx₀k.trans hxk.symm)).1
          have a2 := (skey_fiber hpos hw hxi hx₀i (hxk.trans hx₀k.symm)).1
          generalize sholder w x / w = A at a1 a2 ⊢
          generalize sholder w x₀ / w = B at a1 a2 ⊢
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ 5 := by
          rw [Nat.card_Icc]
          omega

include hpos in
/-- The start-keyed value's distinct U contents: five times their entries beyond the first are at
least `w - 2` per interior index. -/
theorem startKeyed_ge (hw : 2 ≤ w) :
    (w - 2) * (sidx w n s).card ≤ 5 * (graph w n s).extraDistinct pos := by
  classical
  have h1 : (sidx w n s).card ≤ 5 * ((sidx w n s).image (skey w n s pos)).card :=
    Finset.card_le_mul_card_image _ 5 (fun y _ => card_sfiber_le hpos hw y)
  have hsub : (sidx w n s).image (skey w n s pos) ⊆
      (graph w n s).support.biUnion ((graph w n s).ukeys pos) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact skey_mem hpos hw hx
  have h2 : (w - 2) * ((sidx w n s).image (skey w n s pos)).card ≤
      (graph w n s).extraDistinct pos := by
    calc (w - 2) * ((sidx w n s).image (skey w n s pos)).card
        = ∑ _c ∈ (sidx w n s).image (skey w n s pos), (w - 2) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ c ∈ (sidx w n s).image (skey w n s pos), (c.2.card - 1) :=
          Finset.sum_le_sum (fun c hc => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
            have := skey_card hpos hw hx
            omega)
      _ ≤ (graph w n s).extraDistinct pos :=
          (graph w n s).sum_le_extraDistinct pos _ hsub
  calc (w - 2) * (sidx w n s).card
      ≤ (w - 2) * (5 * ((sidx w n s).image (skey w n s pos)).card) := Nat.mul_le_mul_left _ h1
    _ = 5 * ((w - 2) * ((sidx w n s).image (skey w n s pos)).card) := by ring
    _ ≤ 5 * (graph w n s).extraDistinct pos := Nat.mul_le_mul_left _ h2

end StartKeyed

/-- `(k - 6) (k + 2)^2 < k (k^2 + 3 k + 1)` once `k ≥ 6`. -/
lemma cubic_lt2 {k : ℕ} (hk : 6 ≤ k) :
    (k - 6) * ((k + 2) * (k + 2)) < k * (k * k + 3 * k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  rw [show j + 6 - 6 = j by omega]
  nlinarith [sq_nonneg j]

/-- No key per (value, meeting value) bounds the rest class by itself, with no subsets: on the
staggered shift lattice with `w` meeting values per base and chain, `n ≥ w^3` holders and
`w ≥ 80 C + 8`, in any order non-increasing in degree, the start-keyed value's distinct U
contents hold more than `C (w + 1)^2 N` entries. -/
theorem startKeyed_not_quadratic (C : ℕ) (hw : 80 * C + 8 ≤ w) (hn : w ^ 3 ≤ n) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w n w).deg v ≤ (graph w n w).deg u) :
    C * (w + 1) ^ 2 * (graph w n w).E.card < (graph w n w).extraDistinct pos := by
  have hw0 : 0 < w := by omega
  have hdge : w * w ≤ n / w := by
    apply (Nat.le_div_iff_mul_le hw0).mpr
    have h : w ^ 3 = w * w * w := by ring
    omega
  have h2w : 2 * w ≤ n / w := le_trans (Nat.mul_le_mul_right w (by omega : 2 ≤ w)) hdge
  have hMlb : n ≤ (n / w - 2 * w) * w + 2 * w * w + w := by
    rw [Nat.sub_mul]
    have hP : 2 * w * w ≤ n / w * w := Nat.mul_le_mul_right w h2w
    have hcomm : w * (n / w) = n / w * w := Nat.mul_comm w (n / w)
    have hdm := Nat.div_add_mod n w
    rw [hcomm] at hdm
    have hmod : n % w < w := Nat.mod_lt n hw0
    omega
  have hSK := startKeyed_ge (s := w) hpos (by omega)
  rw [card_sidx] at hSK
  have hN8 := card_N_le8 (w := w) (n := n) (by omega) hn
  generalize hNe : (graph w n w).E.card = N at hN8 ⊢
  generalize hEDe : (graph w n w).extraDistinct pos = ED at hSK ⊢
  generalize hMe : (n / w - 2 * w) * w = M at hSK hMlb
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  have hk : 80 * C + 6 ≤ k := by omega
  have hsub : (k + 2) * (k + 2) - (k + 2) - 1 = k * k + 3 * k + 1 := by
    have : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by ring
    omega
  rw [hsub] at hSK
  have hsub2 : k + 2 - 2 = k := by omega
  rw [hsub2] at hSK
  have hn3 : (k + 2) * (k + 2) * (k + 2) ≤ n := by
    have h : (k + 2) ^ 3 = (k + 2) * (k + 2) * (k + 2) := by ring
    omega
  have hcore : 80 * C * ((k + 2) * (k + 2)) * n < k * (k * k + 3 * k + 1) * M := by
    have hMlbZ : (n : ℤ) ≤ (M : ℤ) + 2 * (k + 2) * (k + 2) + (k + 2) := by exact_mod_cast hMlb
    have hn3Z : ((k : ℤ) + 2) * (k + 2) * (k + 2) ≤ (n : ℤ) := by exact_mod_cast hn3
    have hkZ : 80 * (C : ℤ) + 6 ≤ (k : ℤ) := by exact_mod_cast hk
    have hP1 : (0 : ℤ) ≤ (k : ℤ) * (k * k + 3 * k + 1) *
        (M + 2 * (k + 2) * (k + 2) + (k + 2) - n) := mul_nonneg (by positivity) (by linarith)
    have hP2 : (0 : ℤ) ≤ ((k : ℤ) - 6 - 80 * C) * (((k + 2) * (k + 2)) * n) :=
      mul_nonneg (by linarith) (by positivity)
    have hP3 : (0 : ℤ) ≤ (5 * (k : ℤ) * k + 21 * k + 24) * (n - (k + 2) * (k + 2) * (k + 2)) :=
      mul_nonneg (by positivity) (by linarith)
    have hpoly : (0 : ℤ) < 3 * (k : ℤ) ^ 5 + 36 * k ^ 4 + 171 * k ^ 3 + 397 * k ^ 2 +
        446 * k + 192 := by positivity
    have key : 80 * (C : ℤ) * ((k + 2) * (k + 2)) * n < k * (k * k + 3 * k + 1) * M := by
      nlinarith [hP1, hP2, hP3, hpoly]
    exact_mod_cast key
  have hsq : (k + 2 + 1) ^ 2 ≤ 2 * ((k + 2) * (k + 2)) := by nlinarith [hk]
  have hlhs : 5 * (C * (k + 2 + 1) ^ 2 * N) ≤
      80 * C * ((k + 2) * (k + 2)) * ((k + 2) * (k + 2) * n) := by
    calc 5 * (C * (k + 2 + 1) ^ 2 * N)
        ≤ 5 * (C * (2 * ((k + 2) * (k + 2))) * (8 * ((k + 2) * (k + 2)) * n)) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.mul_le_mul_left C hsq) hN8)
      _ = 80 * C * ((k + 2) * (k + 2)) * ((k + 2) * (k + 2) * n) := by ring
  have hmid : 80 * C * ((k + 2) * (k + 2)) * ((k + 2) * (k + 2) * n) <
      k * (k * k + 3 * k + 1) * ((k + 2) * (k + 2) * M) := by
    calc 80 * C * ((k + 2) * (k + 2)) * ((k + 2) * (k + 2) * n)
        = (80 * C * ((k + 2) * (k + 2)) * n) * ((k + 2) * (k + 2)) := by ring
      _ < (k * (k * k + 3 * k + 1) * M) * ((k + 2) * (k + 2)) :=
          Nat.mul_lt_mul_of_pos_right hcore (by positivity)
      _ = k * (k * k + 3 * k + 1) * ((k + 2) * (k + 2) * M) := by ring
  have hrhs : k * (k * k + 3 * k + 1) * ((k + 2) * (k + 2) * M) =
      k * (M * ((k * k + 3 * k + 1) * (k + 2)) * (k + 2)) := by ring
  omega

end StaggeredShift

end BaseMonoidLattice
