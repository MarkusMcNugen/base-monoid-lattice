/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TakenOnce
public import BaseMonoidLattice.CountW2Exact

/-!
# Theorem W's counter returns the number of hexagons

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem W. A hexagon is a value per domain joined by
tuples of the pass (`hexagons`), as in `TakenOnce.lean`. Read from the value `v = x i`, a
hexagon is `v` and the five values after it (`tail5`), and five values closing a path through
`v` rebuild one (`ofTail`), each value one domain on. So the hexagons taken at `v` in the
fat-forward product are the counter's five-value paths at `v` (`card_takenFat_eq`), those taken
in the thin-forward product are its paths on the relations read backward with the backward
starts thin at `v` (`card_takenThin_eq`), and with each hexagon taken at exactly one value
(`taken_once`) the counter's sums over all values, with the all-thin remainder's hexagons, give
the number of hexagons (`card_hexagons_eq_counted`). The all-thin remainder is counted in its
own injective order by meeting forward and backward 3-paths of tuples thin at both ends, every
value after `v` (`remCount`, `remCount_eq_card`); each all-thin hexagon is first at exactly one
of its values (`card_thinHexagons_eq`) and is then one of those paths (`card_thinFirst_eq`). So
the counter returns the number of hexagons (`card_hexagons_eq_w2count`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*}

/-- Six values as a function on `ZMod 6`. -/
def vec6 (a b c d e f : V) : ZMod 6 → V := ![a, b, c, d, e, f]

/-- The hexagon with `v` at `i` and the five values of `p` after it, `p` listing them last
first. -/
def ofTail (v : V) (i : ZMod 6) (p : V × V × V × V × V) : ZMod 6 → V :=
  fun j => vec6 v p.2.2.2.2 p.2.2.2.1 p.2.2.1 p.2.1 p.1 (j - i)

/-- The five values of `x` after `x i`, last first. -/
def tail5 (x : ZMod 6 → V) (i : ZMod 6) : V × V × V × V × V :=
  (x (i + 5), x (i + 4), x (i + 3), x (i + 2), x (i + 1))

omit V in
lemma zmod6_cases (k : ZMod 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  revert k
  decide

omit V in
lemma sub_one_eq_add_five (i : ZMod 6) : i - 1 = i + 5 := by
  have h6 : (6 : ZMod 6) = 0 := rfl
  linear_combination -h6

lemma ofTail_self (v : V) (i : ZMod 6) (p : V × V × V × V × V) : ofTail v i p i = v := by
  simp [ofTail, vec6]

lemma tail5_ofTail (v : V) (i : ZMod 6) (p : V × V × V × V × V) :
    tail5 (ofTail v i p) i = p := by
  simp [tail5, ofTail, vec6]

lemma ofTail_tail5 (x : ZMod 6 → V) (i : ZMod 6) : ofTail (x i) i (tail5 x i) = x := by
  funext j
  have hk : ∀ k : ZMod 6, ofTail (x i) i (tail5 x i) (i + k) = x (i + k) := by
    intro k
    rcases zmod6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ofTail, tail5, vec6]
  have := hk (j - i)
  rwa [add_sub_cancel] at this

/-- A property of consecutive values holding along the five steps of a path from `v` back to
`v` holds at every step of the rebuilt hexagon. -/
lemma ofTail_steps (P : V → V → Prop) (v : V) (i : ZMod 6) (p : V × V × V × V × V)
    (h0 : P v p.2.2.2.2) (h1 : P p.2.2.2.2 p.2.2.2.1) (h2 : P p.2.2.2.1 p.2.2.1)
    (h3 : P p.2.2.1 p.2.1) (h4 : P p.2.1 p.1) (h5 : P p.1 v) :
    ∀ j, P (ofTail v i p j) (ofTail v i p (j + 1)) := by
  intro j
  have hk : ∀ k : ZMod 6, P (vec6 v p.2.2.2.2 p.2.2.2.1 p.2.2.1 p.2.1 p.1 k)
      (vec6 v p.2.2.2.2 p.2.2.2.1 p.2.2.1 p.2.1 p.1 (k + 1)) := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  have := hk (j - i)
  simp only [ofTail]
  rwa [sub_add_eq_add_sub] at this

/-- Along the rebuilt hexagon the domains step one at a time from `v`'s. -/
lemma dom_ofTail (dom : V → ZMod 6) (v : V) (i : ZMod 6) (p : V × V × V × V × V)
    (h1 : dom p.2.2.2.2 = dom v + 1) (h2 : dom p.2.2.2.1 = dom p.2.2.2.2 + 1)
    (h3 : dom p.2.2.1 = dom p.2.2.2.1 + 1) (h4 : dom p.2.1 = dom p.2.2.1 + 1)
    (h5 : dom p.1 = dom p.2.1 + 1) (j : ZMod 6) :
    dom (ofTail v i p j) = dom v + (j - i) := by
  have hk : ∀ k : ZMod 6, dom (vec6 v p.2.2.2.2 p.2.2.2.1 p.2.2.1 p.2.1 p.1 k) = dom v + k := by
    intro k
    rcases zmod6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [vec6]
    · simp [vec6, h1]
    · simp [vec6, h2, h1]
      ring
    · simp [vec6, h3, h2, h1]
      ring
    · simp [vec6, h4, h3, h2, h1]
      ring
    · simp [vec6, h5, h4, h3, h2, h1]
      ring
  exact hk (j - i)

section Hex

variable [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The hexagons of the pass: a value per domain, each joined to the next by a tuple of the
pass, numbered from domain 0. -/
noncomputable def hexagons (dom : V → ZMod 6) : Finset (ZMod 6 → V) := by
  classical
  exact Finset.univ.filter (fun x => (∀ j, (x j, x (j + 1)) ∈ G.pass) ∧ dom (x 0) = 0)

lemma mem_hexagons {dom : V → ZMod 6} {x : ZMod 6 → V} :
    x ∈ G.hexagons dom ↔ (∀ j, (x j, x (j + 1)) ∈ G.pass) ∧ dom (x 0) = 0 := by
  classical
  unfold hexagons
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- The five-value paths `prodCount` counts at `v` over `A`, last value first. -/
noncomputable def pathsFat (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    Finset (V × V × V × V × V) :=
  Finset.univ.filter (fun p => (((v, p.2.2.2.2) ∈ A ∧ G.FatOut (v, p.2.2.2.2)) ∧
    (p.2.2.2.2, p.2.2.2.1) ∈ A) ∧ ((p.2.2.2.1, p.2.2.1) ∈ A ∧ ((p.2.2.1, p.2.1) ∈ A ∧
      ((p.2.1, p.1) ∈ A ∧ ((p.1, v) ∈ A ∧ keep p.1)))))

lemma mem_pathsFat {A : Finset (V × V)} {v : V} {keep : V → Prop} {p : V × V × V × V × V} :
    p ∈ G.pathsFat A v keep ↔ (((v, p.2.2.2.2) ∈ A ∧ G.FatOut (v, p.2.2.2.2)) ∧
      (p.2.2.2.2, p.2.2.2.1) ∈ A) ∧ ((p.2.2.2.1, p.2.2.1) ∈ A ∧ ((p.2.2.1, p.2.1) ∈ A ∧
        ((p.2.1, p.1) ∈ A ∧ ((p.1, v) ∈ A ∧ keep p.1)))) := by
  classical
  unfold pathsFat
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- `prodCount` is the number of those paths. -/
lemma prodCount_eq_card (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    G.prodCount A v keep = (G.pathsFat A v keep).card := by
  classical
  unfold prodCount pathsFat
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]

/-- The hexagons taken at `v` in the fat-forward product: `v` at its domain, the tuple out of `v`
fat at `v`, every tuple live at `v`'s turn. -/
noncomputable def takenFat (pos : V → ℕ) (dom : V → ZMod 6) (v : V) : Finset (ZMod 6 → V) := by
  classical
  exact (G.hexagons dom).filter (fun x => x (dom v) = v ∧
    G.FatOut (x (dom v), x (dom v + 1)) ∧ ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos v))

lemma mem_takenFat {pos : V → ℕ} {dom : V → ZMod 6} {v : V} {x : ZMod 6 → V} :
    x ∈ G.takenFat pos dom v ↔ x ∈ G.hexagons dom ∧ x (dom v) = v ∧
      G.FatOut (x (dom v), x (dom v + 1)) ∧ ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos v) := by
  classical
  unfold takenFat
  rw [Finset.mem_filter]

omit [LinearOrder V] [Fintype V] in
/-- Live tuples step one domain at a time, so a hexagon's live steps from `x i` are its five
tuples after `x i`, the last one closing at `x i`. -/
lemma steps_from (A : Finset (V × V)) (x : ZMod 6 → V) (i : ZMod 6)
    (h : ∀ j, (x j, x (j + 1)) ∈ A) :
    (x i, x (i + 1)) ∈ A ∧ (x (i + 1), x (i + 2)) ∈ A ∧ (x (i + 2), x (i + 3)) ∈ A ∧
      (x (i + 3), x (i + 4)) ∈ A ∧ (x (i + 4), x (i + 5)) ∈ A ∧ (x (i + 5), x i) ∈ A := by
  have e1 : i + 1 + 1 = i + 2 := by ring
  have e2 : i + 2 + 1 = i + 3 := by ring
  have e3 : i + 3 + 1 = i + 4 := by ring
  have e4 : i + 4 + 1 = i + 5 := by ring
  have e5 : i + 5 + 1 = i := by
    have h6 : (6 : ZMod 6) = 0 := rfl
    linear_combination h6
  have h1 := h (i + 1)
  have h2 := h (i + 2)
  have h3 := h (i + 3)
  have h4 := h (i + 4)
  have h5 := h (i + 5)
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  exact ⟨h i, h1, h2, h3, h4, h5⟩

/-- Read from `v`, a hexagon taken at `v` in the fat-forward product is one of the counter's
five-value paths at `v`. -/
lemma tail5_mem_pathsFat {pos : V → ℕ} {dom : V → ZMod 6} {v : V} {x : ZMod 6 → V}
    (hx : x ∈ G.takenFat pos dom v) :
    tail5 x (dom v) ∈ G.pathsFat (G.liveAt pos (pos v)) v (fun _ => True) := by
  obtain ⟨-, hv, hf, hl⟩ := G.mem_takenFat.mp hx
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := steps_from (G.liveAt pos (pos v)) x (dom v) hl
  rw [hv] at s0 s5 hf
  exact G.mem_pathsFat.mpr ⟨⟨⟨s0, hf⟩, s1⟩, s2, s3, s4, s5, trivial⟩

/-- Five values closing a path through `v` over the tuples live at its turn, its first tuple fat
at `v`, rebuild a hexagon taken at `v` in the fat-forward product. -/
lemma ofTail_mem_takenFat (pos : V → ℕ) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) {v : V} {keep : V → Prop}
    {p : V × V × V × V × V} (hp : p ∈ G.pathsFat (G.liveAt pos (pos v)) v keep) :
    ofTail v (dom v) p ∈ G.takenFat pos dom v := by
  set i := dom v with hi
  set A := G.liveAt pos (pos v) with hA
  have hAE : ∀ e ∈ A, e ∈ G.E := fun e he => G.pass_subset (G.mem_liveAt.mp he).1
  obtain ⟨⟨⟨s0, hf⟩, s1⟩, s2, s3, s4, s5, -⟩ := G.mem_pathsFat.mp hp
  have hsteps := ofTail_steps (fun a b => (a, b) ∈ A) v i p s0 s1 s2 s3 s4 s5
  refine G.mem_takenFat.mpr ⟨G.mem_hexagons.mpr ⟨fun j => (G.mem_liveAt.mp (hsteps j)).1, ?_⟩,
    ofTail_self v i p, ?_, hsteps⟩
  · have hd := dom_ofTail dom v i p (hdom _ (hAE _ s0)) (hdom _ (hAE _ s1))
      (hdom _ (hAE _ s2)) (hdom _ (hAE _ s3)) (hdom _ (hAE _ s4)) 0
    rw [hd, ← hi]
    ring
  · have h1 : ofTail v i p (i + 1) = p.2.2.2.2 := by simp [ofTail, vec6]
    rw [ofTail_self, h1]
    exact hf

/-- Read from `v`, the hexagons taken at `v` in the fat-forward product are the counter's
five-value paths at `v` over the tuples live at its turn. -/
theorem card_takenFat_eq (pos : V → ℕ) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (v : V) :
    (G.takenFat pos dom v).card = (G.pathsFat (G.liveAt pos (pos v)) v (fun _ => True)).card := by
  refine Finset.card_bij (fun x _ => tail5 x (dom v)) (fun x hx => G.tail5_mem_pathsFat hx) ?_ ?_
  · intro x hx x' hx' h
    have hv := (G.mem_takenFat.mp hx).2.1
    have hv' := (G.mem_takenFat.mp hx').2.1
    rw [← ofTail_tail5 x (dom v), ← ofTail_tail5 x' (dom v), h, hv, hv']
  · intro p hp
    exact ⟨ofTail v (dom v) p, G.ofTail_mem_takenFat pos dom hdom hp, tail5_ofTail v (dom v) p⟩

omit [Fintype V] in
/-- A tuple is live in the relations read backward exactly when its swap is live. -/
lemma mem_reverse_liveAt {pos : V → ℕ} {t : ℕ} {e : V × V} :
    e ∈ G.reverse.liveAt pos t ↔ e.swap ∈ G.liveAt pos t := by
  rw [G.reverse.mem_liveAt, G.mem_liveAt, G.mem_reverse_pass, G.reverse_fatOut, G.reverse_fatIn]
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

/-- The five values listed the other way round. -/
def rev5 (p : V × V × V × V × V) : V × V × V × V × V :=
  (p.2.2.2.2, p.2.2.2.1, p.2.2.1, p.2.1, p.1)

omit [LinearOrder V] [Fintype V] in
lemma rev5_rev5 (p : V × V × V × V × V) : rev5 (rev5 p) = p := rfl

/-- The hexagons taken at `v` in the thin-forward product: `v` at its domain, the tuple out of `v`
thin at `v`, the tuple into `v` fat at `v`, every tuple live at `v`'s turn. -/
noncomputable def takenThin (pos : V → ℕ) (dom : V → ZMod 6) (v : V) :
    Finset (ZMod 6 → V) := by
  classical
  exact (G.hexagons dom).filter (fun x => x (dom v) = v ∧
    ¬ G.FatOut (x (dom v), x (dom v + 1)) ∧ G.FatIn (x (dom v - 1), x (dom v)) ∧
      ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos v))

lemma mem_takenThin {pos : V → ℕ} {dom : V → ZMod 6} {v : V} {x : ZMod 6 → V} :
    x ∈ G.takenThin pos dom v ↔ x ∈ G.hexagons dom ∧ x (dom v) = v ∧
      ¬ G.FatOut (x (dom v), x (dom v + 1)) ∧ G.FatIn (x (dom v - 1), x (dom v)) ∧
        ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos v) := by
  classical
  unfold takenThin
  rw [Finset.mem_filter]

/-- Read backward from `v`, a hexagon taken at `v` in the thin-forward product is one of the
counter's five-value paths at `v` on the relations read backward, its backward start thin at
`v`. -/
lemma rev5_tail5_mem_pathsFat {pos : V → ℕ} {dom : V → ZMod 6} {v : V} {x : ZMod 6 → V}
    (hx : x ∈ G.takenThin pos dom v) :
    rev5 (tail5 x (dom v)) ∈ G.reverse.pathsFat (G.reverse.liveAt pos (pos v)) v
      (fun x5 => ¬ G.reverse.FatIn (x5, v)) := by
  obtain ⟨-, hv, hf, hfi, hl⟩ := G.mem_takenThin.mp hx
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := steps_from (G.liveAt pos (pos v)) x (dom v) hl
  rw [hv] at s0 s5 hf
  rw [sub_one_eq_add_five, hv] at hfi
  refine G.reverse.mem_pathsFat.mpr ⟨⟨⟨G.mem_reverse_liveAt.mpr s5, ?_⟩,
    G.mem_reverse_liveAt.mpr s4⟩, G.mem_reverse_liveAt.mpr s3, G.mem_reverse_liveAt.mpr s2,
    G.mem_reverse_liveAt.mpr s1, G.mem_reverse_liveAt.mpr s0, ?_⟩
  · exact G.reverse_fatOut.mpr hfi
  · exact fun h => hf (G.reverse_fatIn.mp h)

/-- Five values closing a path through `v` on the relations read backward, its first tuple fat
at `v` there and its backward start thin there, rebuild, the other way round, a hexagon taken at
`v` in the thin-forward product. -/
lemma ofTail_rev5_mem_takenThin (pos : V → ℕ) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) {v : V} {p : V × V × V × V × V}
    (hp : p ∈ G.reverse.pathsFat (G.reverse.liveAt pos (pos v)) v
      (fun x5 => ¬ G.reverse.FatIn (x5, v))) :
    ofTail v (dom v) (rev5 p) ∈ G.takenThin pos dom v := by
  set i := dom v with hi
  set A := G.liveAt pos (pos v) with hA
  have hAE : ∀ e ∈ A, e ∈ G.E := fun e he => G.pass_subset (G.mem_liveAt.mp he).1
  obtain ⟨⟨⟨r0, hf⟩, r1⟩, r2, r3, r4, r5, hk⟩ := G.reverse.mem_pathsFat.mp hp
  have s5 : (p.2.2.2.2, v) ∈ A := G.mem_reverse_liveAt.mp r0
  have s4 : (p.2.2.2.1, p.2.2.2.2) ∈ A := G.mem_reverse_liveAt.mp r1
  have s3 : (p.2.2.1, p.2.2.2.1) ∈ A := G.mem_reverse_liveAt.mp r2
  have s2 : (p.2.1, p.2.2.1) ∈ A := G.mem_reverse_liveAt.mp r3
  have s1 : (p.1, p.2.1) ∈ A := G.mem_reverse_liveAt.mp r4
  have s0 : (v, p.1) ∈ A := G.mem_reverse_liveAt.mp r5
  set q := rev5 p with hq
  have hsteps := ofTail_steps (fun a b => (a, b) ∈ A) v i q s0 s1 s2 s3 s4 s5
  refine G.mem_takenThin.mpr ⟨G.mem_hexagons.mpr ⟨fun j => (G.mem_liveAt.mp (hsteps j)).1,
    ?_⟩, ofTail_self v i q, ?_, ?_, hsteps⟩
  · have hd := dom_ofTail dom v i q (hdom _ (hAE _ s0)) (hdom _ (hAE _ s1))
      (hdom _ (hAE _ s2)) (hdom _ (hAE _ s3)) (hdom _ (hAE _ s4)) 0
    rw [hd, ← hi]
    ring
  · have h1 : ofTail v i q (i + 1) = p.1 := by simp [ofTail, vec6, hq, rev5]
    rw [ofTail_self, h1]
    exact fun h => hk (G.reverse_fatIn.mpr h)
  · have h5 : ofTail v i q (i - 1) = p.2.2.2.2 := by
      rw [sub_one_eq_add_five]
      simp [ofTail, vec6, hq, rev5]
    rw [ofTail_self, h5]
    exact G.reverse_fatOut.mp hf

/-- Read backward from `v`, the hexagons taken at `v` in the thin-forward product are the
counter's five-value paths at `v` on the relations read backward, the backward starts thin at
`v`. -/
theorem card_takenThin_eq (pos : V → ℕ) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (v : V) :
    (G.takenThin pos dom v).card = (G.reverse.pathsFat (G.reverse.liveAt pos (pos v)) v
      (fun x5 => ¬ G.reverse.FatIn (x5, v))).card := by
  refine Finset.card_bij (fun x _ => rev5 (tail5 x (dom v)))
    (fun x hx => G.rev5_tail5_mem_pathsFat hx) ?_ ?_
  · intro x hx x' hx' h
    have hv := (G.mem_takenThin.mp hx).2.1
    have hv' := (G.mem_takenThin.mp hx').2.1
    have ht : tail5 x (dom v) = tail5 x' (dom v) := by
      rw [← rev5_rev5 (tail5 x (dom v)), h, rev5_rev5]
    rw [← ofTail_tail5 x (dom v), ← ofTail_tail5 x' (dom v), ht, hv, hv']
  · intro p hp
    refine ⟨ofTail v (dom v) (rev5 p), G.ofTail_rev5_mem_takenThin pos dom hdom hp, ?_⟩
    rw [tail5_ofTail, rev5_rev5]

/-- Summed over the values, the hexagons taken at a value in either product are the hexagons
with the indices taking them: a hexagon's values are distinct, one per domain. -/
theorem sum_taken_eq (pos : V → ℕ) (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) :
    ∑ x ∈ G.hexagons dom, (G.takenAt pos x).card
      = ∑ v, ((G.takenFat pos dom v).card + (G.takenThin pos dom v).card) := by
  classical
  have hsplit : ∀ v, (G.takenFat pos dom v).card + (G.takenThin pos dom v).card
      = ∑ x ∈ G.hexagons dom, (if x (dom v) = v ∧ G.Taken pos x (dom v) then 1 else 0) := by
    intro v
    rw [← Finset.card_union_of_disjoint]
    · rw [← Finset.card_filter]
      congr 1
      ext x
      rw [Finset.mem_union, G.mem_takenFat, G.mem_takenThin, Finset.mem_filter,
        G.taken_iff_products]
      by_cases hv : x (dom v) = v
      · simp only [hv, true_and]
        tauto
      · tauto
    · rw [Finset.disjoint_left]
      intro x h1 h2
      exact (G.mem_takenThin.mp h2).2.2.1 ((G.mem_takenFat.mp h1).2.2.1)
  have hper : ∀ x ∈ G.hexagons dom, (G.takenAt pos x).card
      = ∑ v, (if x (dom v) = v ∧ G.Taken pos x (dom v) then 1 else 0) := by
    intro x hx
    obtain ⟨hp, h0⟩ := G.mem_hexagons.mp hx
    have hinj := G.hexagon_injective dom hdom x hp h0
    have hd : ∀ j, dom (x j) = j := G.dom_hexagon dom hdom x hp h0
    calc (G.takenAt pos x).card = ∑ j, (if G.Taken pos x j then 1 else 0) := by
          rw [← Finset.card_filter]
          congr 1
      _ = ∑ v ∈ Finset.univ.image x, (if G.Taken pos x (dom v) then 1 else 0) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact Finset.sum_congr rfl (fun j _ => by rw [hd j])
      _ = ∑ v, (if x (dom v) = v ∧ G.Taken pos x (dom v) then 1 else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => x (dom v) = v)]
          have hrest : ∑ v ∈ Finset.univ.filter (fun v => ¬ x (dom v) = v),
              (if x (dom v) = v ∧ G.Taken pos x (dom v) then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun v hv => by
              have := (Finset.mem_filter.mp hv).2
              simp [this])
          rw [hrest, add_zero]
          have himg : Finset.univ.image x = Finset.univ.filter (fun v => x (dom v) = v) := by
            ext v
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨j, rfl⟩
              rw [hd j]
            · intro h
              exact ⟨dom v, h⟩
          rw [himg]
          apply Finset.sum_congr rfl
          intro v hv
          have := (Finset.mem_filter.mp hv).2
          simp [this]
  rw [Finset.sum_congr rfl hper, Finset.sum_comm, Finset.sum_congr rfl (fun v _ => hsplit v)]

/-- Theorem W's counter is exact: the hexagons number the counter's sums over every value, the
fat-forward product's and the thin-forward product's read backward with the backward starts thin
at `v`, plus the all-thin remainder's hexagons. -/
theorem card_hexagons_eq_counted (pos : V → ℕ) (hpos : Function.Injective pos)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) :
    (G.hexagons dom).card = ∑ v, (G.counted (G.liveAt pos (pos v)) v (fun _ => True)
      + G.reverse.counted (G.reverse.liveAt pos (pos v)) v
        (fun x5 => ¬ G.reverse.FatIn (x5, v)))
      + (G.thinHexagons (G.hexagons dom)).card := by
  have h := G.card_hexagons_eq pos hpos dom hdom (G.hexagons dom)
    (fun x hx => G.mem_hexagons.mp hx)
  rw [h, G.sum_taken_eq pos dom hdom]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [G.card_takenFat_eq pos dom hdom v, G.card_takenThin_eq pos dom hdom v,
    ← G.prodCount_eq_card, ← G.reverse.prodCount_eq_card, G.prodCount_eq_counted,
    G.reverse.prodCount_eq_counted]

open Classical in
/-- The all-thin remainder's count at `v` in its own order `ord`: forward 3-paths `v, a, b, z`
times backward 3-paths `z, d, c, v` through tuples of `R`, meeting at `z`, every value after `v`.
-/
noncomputable def remCount (R : Finset (V × V)) (ord : V → ℕ) (v : V) : ℕ :=
  ∑ z, (∑ b, ∑ a, (if ((v, a) ∈ R ∧ (a, b) ∈ R ∧ (b, z) ∈ R) ∧
      (ord v < ord a ∧ ord v < ord b ∧ ord v < ord z) then 1 else 0))
    * (∑ d, ∑ c, (if ((z, d) ∈ R ∧ (d, c) ∈ R ∧ (c, v) ∈ R) ∧
      (ord v < ord d ∧ ord v < ord c) then 1 else 0))

open Classical in
/-- The paths the remainder counts at `v`, as five values, last first. -/
noncomputable def remPaths (R : Finset (V × V)) (ord : V → ℕ) (v : V) :
    Finset (V × V × V × V × V) :=
  Finset.univ.filter (fun p => ((v, p.2.2.2.2) ∈ R ∧ (p.2.2.2.2, p.2.2.2.1) ∈ R ∧
    (p.2.2.2.1, p.2.2.1) ∈ R ∧ (p.2.2.1, p.2.1) ∈ R ∧ (p.2.1, p.1) ∈ R ∧ (p.1, v) ∈ R) ∧
      (ord v < ord p.2.2.2.2 ∧ ord v < ord p.2.2.2.1 ∧ ord v < ord p.2.2.1 ∧
        ord v < ord p.2.1 ∧ ord v < ord p.1))

lemma mem_remPaths {R : Finset (V × V)} {ord : V → ℕ} {v : V} {p : V × V × V × V × V} :
    p ∈ remPaths R ord v ↔ ((v, p.2.2.2.2) ∈ R ∧ (p.2.2.2.2, p.2.2.2.1) ∈ R ∧
      (p.2.2.2.1, p.2.2.1) ∈ R ∧ (p.2.2.1, p.2.1) ∈ R ∧ (p.2.1, p.1) ∈ R ∧ (p.1, v) ∈ R) ∧
        (ord v < ord p.2.2.2.2 ∧ ord v < ord p.2.2.2.1 ∧ ord v < ord p.2.2.1 ∧
          ord v < ord p.2.1 ∧ ord v < ord p.1) := by
  classical
  unfold remPaths
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Meeting forward and backward 3-paths at `z` counts the remainder's paths at `v`. -/
lemma remCount_eq_card (R : Finset (V × V)) (ord : V → ℕ) (v : V) :
    remCount R ord v = (remPaths R ord v).card := by
  classical
  unfold remPaths remCount
  rw [Finset.card_filter]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mk
    (fun p : V × V × V × V × V => (p.2.2.1, p.2.1, p.1, p.2.2.2.1, p.2.2.2.2))
    (fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2.1, q.2.2.2.2)) (fun _ => rfl) (fun _ => rfl)).symm]
  simp only [Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h1 : ((v, a) ∈ R ∧ (a, b) ∈ R ∧ (b, z) ∈ R) ∧
      (ord v < ord a ∧ ord v < ord b ∧ ord v < ord z)
  · by_cases h2 : ((z, d) ∈ R ∧ (d, c) ∈ R ∧ (c, v) ∈ R) ∧ (ord v < ord d ∧ ord v < ord c)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true (by tauto))]
      norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero,
        ite_eq_right_of_eq_false _ _ (eq_false (by tauto))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul,
      ite_eq_right_of_eq_false _ _ (eq_false (by tauto))]

/-- The tuples of the pass thin at both ends: what is left after every value is processed. -/
noncomputable def thinTuples : Finset (V × V) := by
  classical
  exact G.pass.filter (fun e => ¬ G.FatOut e ∧ ¬ G.FatIn e)

omit [Fintype V] in
lemma mem_thinTuples {e : V × V} :
    e ∈ G.thinTuples ↔ e ∈ G.pass ∧ ¬ G.FatOut e ∧ ¬ G.FatIn e := by
  classical
  unfold thinTuples
  rw [Finset.mem_filter]

/-- The all-thin hexagons whose first value in the order `ord` is `v`. -/
noncomputable def thinFirst (dom : V → ZMod 6) (ord : V → ℕ) (v : V) : Finset (ZMod 6 → V) := by
  classical
  exact (G.thinHexagons (G.hexagons dom)).filter (fun x => x (dom v) = v ∧
    ∀ j, j ≠ dom v → ord v < ord (x j))

lemma mem_thinFirst {dom : V → ZMod 6} {ord : V → ℕ} {v : V} {x : ZMod 6 → V} :
    x ∈ G.thinFirst dom ord v ↔ x ∈ G.thinHexagons (G.hexagons dom) ∧ x (dom v) = v ∧
      ∀ j, j ≠ dom v → ord v < ord (x j) := by
  classical
  unfold thinFirst
  rw [Finset.mem_filter]

lemma mem_thinHexagons {dom : V → ZMod 6} {x : ZMod 6 → V} :
    x ∈ G.thinHexagons (G.hexagons dom) ↔ x ∈ G.hexagons dom ∧ ∀ i, ¬ G.FatVert x i := by
  classical
  unfold thinHexagons
  rw [Finset.mem_filter]

/-- Read from `v`, an all-thin hexagon first at `v` is one of the remainder's paths at `v`. -/
lemma tail5_mem_remPaths {dom : V → ZMod 6} {ord : V → ℕ} {v : V} {x : ZMod 6 → V}
    (hx : x ∈ G.thinFirst dom ord v) : tail5 x (dom v) ∈ remPaths G.thinTuples ord v := by
  set i := dom v with hi
  have hk : ∀ k : ZMod 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 → i + k ≠ i := by
    intro k hk h
    have : k = 0 := by
      have h' : i + k = i + 0 := by rw [h, add_zero]
      exact add_left_cancel h'
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
  obtain ⟨hxt, hv, hmin⟩ := G.mem_thinFirst.mp hx
  obtain ⟨hxh, hthin⟩ := G.mem_thinHexagons.mp hxt
  obtain ⟨hp, -⟩ := G.mem_hexagons.mp hxh
  have hR : ∀ j, (x j, x (j + 1)) ∈ G.thinTuples := by
    intro j
    obtain ⟨ho, hi'⟩ := (G.thin_iff x).mp hthin j
    exact G.mem_thinTuples.mpr ⟨hp j, ho, hi'⟩
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := steps_from G.thinTuples x i hR
  rw [hv] at s0 s5
  refine mem_remPaths.mpr ⟨⟨s0, s1, s2, s3, s4, s5⟩, ?_⟩
  simp only [tail5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hmin _ (hk 1 (by simp))
  · exact hmin _ (hk 2 (by simp))
  · exact hmin _ (hk 3 (by simp))
  · exact hmin _ (hk 4 (by simp))
  · exact hmin _ (hk 5 (by simp))

/-- The remainder's paths at `v` rebuild all-thin hexagons first at `v`. -/
lemma ofTail_mem_thinFirst (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (ord : V → ℕ) {v : V} {p : V × V × V × V × V} (hp : p ∈ remPaths G.thinTuples ord v) :
    ofTail v (dom v) p ∈ G.thinFirst dom ord v := by
  set i := dom v with hi
  have hRE : ∀ e ∈ G.thinTuples, e ∈ G.E :=
    fun e he => G.pass_subset (G.mem_thinTuples.mp he).1
  obtain ⟨⟨s0, s1, s2, s3, s4, s5⟩, o1, o2, o3, o4, o5⟩ := mem_remPaths.mp hp
  have hsteps := ofTail_steps (fun a b => (a, b) ∈ G.thinTuples) v i p s0 s1 s2 s3 s4 s5
  refine G.mem_thinFirst.mpr ⟨G.mem_thinHexagons.mpr ⟨G.mem_hexagons.mpr
    ⟨fun j => (G.mem_thinTuples.mp (hsteps j)).1, ?_⟩, ?_⟩, ofTail_self v i p, ?_⟩
  · have hd := dom_ofTail dom v i p (hdom _ (hRE _ s0)) (hdom _ (hRE _ s1))
      (hdom _ (hRE _ s2)) (hdom _ (hRE _ s3)) (hdom _ (hRE _ s4)) 0
    rw [hd, ← hi]
    ring
  · exact (G.thin_iff _).mpr (fun j => ⟨(G.mem_thinTuples.mp (hsteps j)).2.1,
      (G.mem_thinTuples.mp (hsteps j)).2.2⟩)
  · intro j hj
    have hj' : j = i + (j - i) := by ring
    rw [hj']
    rcases zmod6_cases (j - i) with h | h | h | h | h | h
    · exact absurd (by rw [hj', h, add_zero]) hj
    all_goals rw [h]; simpa [ofTail, vec6]

/-- Read from `v`, the all-thin hexagons first at `v` are the remainder's paths at `v`. -/
theorem card_thinFirst_eq (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (ord : V → ℕ) (v : V) :
    (G.thinFirst dom ord v).card = (remPaths G.thinTuples ord v).card := by
  refine Finset.card_bij (fun x _ => tail5 x (dom v)) (fun x hx => G.tail5_mem_remPaths hx) ?_ ?_
  · intro x hx x' hx' h
    have hv := (G.mem_thinFirst.mp hx).2.1
    have hv' := (G.mem_thinFirst.mp hx').2.1
    rw [← ofTail_tail5 x (dom v), ← ofTail_tail5 x' (dom v), h, hv, hv']
  · intro p hp
    exact ⟨ofTail v (dom v) p, G.ofTail_mem_thinFirst dom hdom ord hp, tail5_ofTail v (dom v) p⟩

/-- Each all-thin hexagon is first at exactly one of its values in an injective order. -/
theorem card_thinHexagons_eq (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (ord : V → ℕ) (hord : Function.Injective ord) :
    (G.thinHexagons (G.hexagons dom)).card = ∑ v, (G.thinFirst dom ord v).card := by
  classical
  have hcount : ∀ v, (G.thinFirst dom ord v).card = ∑ x ∈ G.thinHexagons (G.hexagons dom),
      (if x (dom v) = v ∧ ∀ j, j ≠ dom v → ord v < ord (x j) then 1 else 0) := by
    intro v
    rw [← Finset.card_filter]
    rfl
  rw [Finset.sum_congr rfl (fun v _ => hcount v), Finset.sum_comm, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hxh, -⟩ := G.mem_thinHexagons.mp hx
  obtain ⟨hp, h0⟩ := G.mem_hexagons.mp hxh
  have hinj := G.hexagon_injective dom hdom x hp h0
  have hd : ∀ j, dom (x j) = j := G.dom_hexagon dom hdom x hp h0
  obtain ⟨j0, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod 6))
    (fun j => ord (x j)) Finset.univ_nonempty
  have hstrict : ∀ j, j ≠ j0 → ord (x j0) < ord (x j) := by
    intro j hj
    exact lt_of_le_of_ne (hmin j (Finset.mem_univ _)) (fun h => hj (hinj (hord h)).symm)
  rw [Finset.sum_eq_single (x j0)]
  · rw [hd j0, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, fun j hj => hstrict j hj⟩)]
  · intro v _ hv
    apply ite_eq_right_of_eq_false
    apply eq_false
    rintro ⟨hxv, hlow⟩
    apply hv
    have hj0 : dom v = j0 := by
      by_contra hne
      have h1 := hlow j0 (Ne.symm hne)
      have h2 := hstrict (dom v) hne
      rw [hxv] at h2
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    rw [← hxv, hj0]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Theorem W's counter returns the number of hexagons: the counter's sums at every value, the
fat-forward product's and the thin-forward product's read backward with the backward starts thin
at `v`, plus the all-thin remainder's meeting counts in its own order, number the hexagons. -/
theorem card_hexagons_eq_w2count (pos : V → ℕ) (hpos : Function.Injective pos)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (ord : V → ℕ) (hord : Function.Injective ord) :
    (G.hexagons dom).card = ∑ v, (G.counted (G.liveAt pos (pos v)) v (fun _ => True)
      + G.reverse.counted (G.reverse.liveAt pos (pos v)) v
        (fun x5 => ¬ G.reverse.FatIn (x5, v)))
      + ∑ v, remCount G.thinTuples ord v := by
  rw [G.card_hexagons_eq_counted pos hpos dom hdom, G.card_thinHexagons_eq dom hdom ord hord]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [G.card_thinFirst_eq dom hdom ord v, remCount_eq_card]

end Hex

end ChainGraph

end BaseMonoidLattice
