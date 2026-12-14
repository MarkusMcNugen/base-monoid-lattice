/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LockIn
public import BaseMonoidLattice.Reverse

/-!
# O2's subset construction for the content key

`docs/MULTI_BASE_LATTICE.md`, O2: the unions of Q references keyed by content (`q_tally` in
`tools/multi_base/multi_base_hexagon_startkey.py`). At a value's turn, for each meeting value `z`
of its walk, each value `u` after `z` whose tuple from `z` is fat at `u` and thin at `z` carries a
trace, the rest starts it reaches thin; the union is the set of the nonempty traces with their
values, and the content key sums, over the distinct unions of every value and side, the entries
beyond the first. `qTrace`, `qRefs`, `qContents`, `qContentsF`, `qAll` and `contentKey` transcribe
it, the forward side as the backward side of the relations read backward.

The subset construction (`multi_base_hexagon_probe.py contentkey`, `content_key_instance`) has
`2 h` chains: in each block, one meeting value per set of the second `h` chains and one value per
set of the first, every value padded past the block's two-step hub. Every set of the `2 h` chains
is then one pair's union, and nothing else makes a union of two references, so the content key is
exactly `4^h (h - 1) + 1` per block, while the padding puts more than `3 4^h` tuples in each block:
the content key stays at most `(h - 1) N / 3` plus one per block (`contentKey_eq`,
`contentKey_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The rest starts of `v` that `u` reaches at meeting value `z`: `u`'s trace in `q_tally`. -/
noncomputable def qTrace (A : Finset (V × V)) (v z u : V) : Finset V := by
  classical
  exact (G.restStarts A v).filter (fun s => u ∈ G.rIn A z s)

/-- The union of Q references at `v` and meeting value `z`: each value `u` after `z` whose tuple
from `z` is fat at `u` and thin at `z`, with its trace, when that is not empty. -/
noncomputable def qRefs (A : Finset (V × V)) (v z : V) : Finset (V × Finset V) := by
  classical
  exact ((succs A z).filter (fun u => G.FatIn (z, u) ∧ ¬ G.FatOut (z, u) ∧
    (G.qTrace A v z u).Nonempty)).image (fun u => (u, G.qTrace A v z u))

/-- The unions `v` makes at its turn on its backward side, one per meeting value of its walk:
none unless `v` has an out-tuple fat at `v` and a start. -/
noncomputable def qContents (pos : V → ℕ) (v : V) : Finset (Finset (V × Finset V)) := by
  classical
  exact if ((G.liveAt pos (pos v)).filter (fun e => e.1 = v ∧ G.FatOut e)).Nonempty ∧
      (starts (G.liveAt pos (pos v)) v).Nonempty then
    (G.fwdMeet (G.liveAt pos (pos v)) v).image (G.qRefs (G.liveAt pos (pos v)) v) else ∅

/-- The unions `v` makes at its turn on its forward side, the backward side of the relations read
backward: none unless `v` has an in-tuple fat at `v` and an out-tuple thin at `v`. -/
noncomputable def qContentsF (pos : V → ℕ) (v : V) : Finset (Finset (V × Finset V)) := by
  classical
  exact if ((G.liveAt pos (pos v)).filter (fun e => e.2 = v ∧ G.FatIn e)).Nonempty ∧
      ((G.liveAt pos (pos v)).filter (fun e => e.1 = v ∧ ¬ G.FatOut e)).Nonempty then
    (G.reverse.fwdMeet (G.reverse.liveAt pos (pos v)) v).image
      (G.reverse.qRefs (G.reverse.liveAt pos (pos v)) v) else ∅

/-- The distinct unions over every value and both sides, each tagged with its side. -/
noncomputable def qAll (pos : V → ℕ) : Finset (Bool × Finset (V × Finset V)) := by
  classical
  exact G.support.biUnion (fun v => (G.qContents pos v).image (fun c => (true, c))) ∪
    G.support.biUnion (fun v => (G.qContentsF pos v).image (fun c => (false, c)))

/-- The content key: the entries beyond the first in the distinct unions. -/
noncomputable def contentKey (pos : V → ℕ) : ℕ := ∑ x ∈ G.qAll pos, (x.2.card - 1)

/-- A tuple read backward is live exactly when it is live read forward. -/
lemma mem_reverse_liveAt {pos : V → ℕ} {t : ℕ} {e : V × V} :
    e ∈ G.reverse.liveAt pos t ↔ e.swap ∈ G.liveAt pos t := by
  rw [G.reverse.mem_liveAt, G.mem_liveAt, G.mem_reverse_pass, G.reverse_fatOut, G.reverse_fatIn]
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

/-- A tuple is fat at a value with no other out-tuple only if it is not. -/
lemma not_fatOut_of_outdeg {e : V × V} (he : e ∈ G.E) (hc : G.outdeg e.1 ≤ 1) :
    ¬ G.FatOut e := by
  classical
  rintro ⟨e', he', h1, h2, -⟩
  have hne : e ≠ e' := fun h => h2 (by rw [h])
  have hsub : ({e, e'} : Finset (V × V)) ⊆ G.E.filter (fun t => t.1 = e.1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨he, rfl⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨he', h1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  unfold outdeg at hc
  omega

/-- The same at the second value. -/
lemma not_fatIn_of_indeg {e : V × V} (he : e ∈ G.E) (hc : G.indeg e.2 ≤ 1) :
    ¬ G.FatIn e := by
  classical
  rintro ⟨e', he', h2, h1, -⟩
  have hne : e ≠ e' := fun h => h1 (by rw [h])
  have hsub : ({e, e'} : Finset (V × V)) ⊆ G.E.filter (fun t => t.2 = e.2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨he, rfl⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨he', h2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  unfold indeg at hc
  omega

/-- A side whose rest starts are empty makes only empty unions. -/
lemma qRefs_eq_empty {A : Finset (V × V)} {v z : V} (h : G.restStarts A v = ∅) :
    G.qRefs A v z = ∅ := by
  classical
  unfold qRefs
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro u _ hu
  obtain ⟨s, hs⟩ := hu.2.2
  unfold qTrace at hs
  rw [h] at hs
  simp at hs

end ChainGraph

namespace SubsetKey

open SixDomains

/-- A value's padding: past the block's two-step hub, of degree `3 2^h`. -/
def pad (h : ℕ) : ℕ := 3 * 2 ^ h + 1

/-- The first dead end. -/
def base1 (h B : ℕ) : ℕ := 2 * (B * 2 ^ h)

/-- Relation `i` of the subset construction with `B` blocks: value `v = b 2^h + t` runs fat into
`2 v` and `2 v + 1`, both joining the block's hub `b`, and into its padding; hub `b` joins the
meeting values `b 2^h + s`; meeting value `b 2^h + s` joins `x4 = b (2 h) + c` for the first `h`
chains `c` and those of the second `h` that `s` names; `x4` joins the rest start of the same
index; rest start `b (2 h) + c` feeds value `b 2^h + t` for the second `h` chains and those of the
first that `t` names. -/
def rel (h B : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range (B * 2 ^ h) ×ˢ range 2).image (fun x => (x.1, 2 * x.1 + x.2)) ∪
      (range (B * 2 ^ h) ×ˢ range (pad h)).image (fun x => (x.1, base1 h B + x.1 * pad h + x.2))
  | 1 => (range (B * 2 ^ h) ×ˢ range 2).image (fun x => (2 * x.1 + x.2, x.1 / 2 ^ h))
  | 2 => (range B ×ˢ range (2 ^ h)).image (fun x => (x.1, x.1 * 2 ^ h + x.2))
  | 3 => (((range B ×ˢ range (2 ^ h)) ×ˢ range (2 * h)).filter
        (fun x => x.2 < h ∨ x.1.2.testBit (x.2 - h) = true)).image
      (fun x => (x.1.1 * 2 ^ h + x.1.2, x.1.1 * (2 * h) + x.2))
  | 4 => (range (B * (2 * h))).image (fun x => (x, x))
  | 5 => (((range B ×ˢ range (2 ^ h)) ×ˢ range (2 * h)).filter
        (fun x => h ≤ x.2 ∨ x.1.2.testBit x.2 = true)).image
      (fun x => (x.1.1 * (2 * h) + x.2, x.1.1 * 2 ^ h + x.1.2))
  | _ => ∅

lemma mem_rel0 {h B : ℕ} {t : ℕ × ℕ} : t ∈ rel h B 0 ↔
    (∃ v e, (v < B * 2 ^ h ∧ e < 2) ∧ (v, 2 * v + e) = t) ∨
    (∃ v p, (v < B * 2 ^ h ∧ p < pad h) ∧ (v, base1 h B + v * pad h + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {h B : ℕ} {t : ℕ × ℕ} : t ∈ rel h B 1 ↔
    ∃ v e, (v < B * 2 ^ h ∧ e < 2) ∧ (2 * v + e, v / 2 ^ h) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {h B : ℕ} {t : ℕ × ℕ} : t ∈ rel h B 2 ↔
    ∃ b s, (b < B ∧ s < 2 ^ h) ∧ (b, b * 2 ^ h + s) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {h B : ℕ} {t : ℕ × ℕ} : t ∈ rel h B 3 ↔
    ∃ b s c, (((b < B ∧ s < 2 ^ h) ∧ c < 2 * h) ∧ (c < h ∨ s.testBit (c - h) = true)) ∧
      (b * 2 ^ h + s, b * (2 * h) + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {h B : ℕ} {t : ℕ × ℕ} : t ∈ rel h B 4 ↔ ∃ x, x < B * (2 * h) ∧ (x, x) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_range]

lemma mem_rel5 {h B : ℕ} {t : ℕ × ℕ} : t ∈ rel h B 5 ↔
    ∃ b u c, (((b < B ∧ u < 2 ^ h) ∧ c < 2 * h) ∧ (h ≤ c ∨ u.testBit c = true)) ∧
      (b * (2 * h) + c, b * 2 ^ h + u) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: a value's two first steps in chain `0` and its padding in chain `2 h + 1`, a
meeting tuple and a rest-start tuple by their chain index, and one chain for each other
relation. -/
def ch (h B : ℕ) : ℕ → ℕ × ℕ → Fin (2 * h + 2)
  | 0, t => if t.2 < base1 h B then ClosedWalker.fin (2 * h + 2) 0
      else ClosedWalker.fin (2 * h + 2) (2 * h + 1)
  | 3, t => ClosedWalker.fin (2 * h + 2) (t.2 % (2 * h))
  | 5, t => ClosedWalker.fin (2 * h + 2) (t.1 % (2 * h))
  | _, _ => ClosedWalker.fin (2 * h + 2) 0

lemma ch_chain (h B : ℕ) :
    ∀ i < 6, ∀ t ∈ rel h B i, ∀ t' ∈ rel h B i, ch h B i t = ch h B i t' → Comparable t t' := by
  intro i hi t ht t' ht' hch
  unfold Comparable
  have hpow : 0 < 2 ^ h := Nat.two_pow_pos h
  have hpad : 0 < pad h := by unfold pad; omega
  interval_cases i
  · have hlo : ∀ {v e : ℕ}, v < B * 2 ^ h → e < 2 → 2 * v + e < base1 h B := by
      intro v e hv he
      unfold base1
      omega
    rcases mem_rel0.mp ht with ⟨v, e, ⟨hv, he⟩, rfl⟩ | ⟨v, p, ⟨hv, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨v', e', ⟨hv', he'⟩, rfl⟩ | ⟨v', p', ⟨hv', hp'⟩, rfl⟩
    · dsimp only
      rcases lt_trichotomy v v' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, by omega⟩
      · omega
      · exact Or.inr ⟨h1.le, by omega⟩
    · have h1 : (2 * v + e) < base1 h B := hlo hv he
      have h2 : ¬ (base1 h B + v' * pad h + p' < base1 h B) := by omega
      simp only [ch, h1, h2, ↓reduceIte] at hch
      have := ClosedWalker.fin_inj (by omega) (by omega) hch
      omega
    · have h1 : (2 * v' + e') < base1 h B := hlo hv' he'
      have h2 : ¬ (base1 h B + v * pad h + p < base1 h B) := by omega
      simp only [ch, h1, h2, ↓reduceIte] at hch
      have := ClosedWalker.fin_inj (by omega) (by omega) hch
      omega
    · dsimp only
      rcases lt_trichotomy v v' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, by have := radix_lt (b' := p') hp h1; omega⟩
      · omega
      · exact Or.inr ⟨h1.le, by have := radix_lt (b' := p) hp' h1; omega⟩
  · obtain ⟨v, e, ⟨hv, he⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨v', e', ⟨hv', he'⟩, rfl⟩ := mem_rel1.mp ht'
    dsimp only
    rcases le_total (2 * v + e) (2 * v' + e') with h1 | h1
    · exact Or.inl ⟨h1, Nat.div_le_div_right (by omega)⟩
    · exact Or.inr ⟨h1, Nat.div_le_div_right (by omega)⟩
  · obtain ⟨b, s, ⟨hb, hs⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨b', s', ⟨hb', hs'⟩, rfl⟩ := mem_rel2.mp ht'
    dsimp only
    rcases lt_trichotomy b b' with h1 | rfl | h1
    · exact Or.inl ⟨h1.le, (radix_lt (b' := s') hs h1).le⟩
    · rcases le_total s s' with h2 | h2
      · exact Or.inl ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨le_refl _, by omega⟩
    · exact Or.inr ⟨h1.le, (radix_lt (b' := s) hs' h1).le⟩
  · obtain ⟨b, s, c, ⟨⟨⟨hb, hs⟩, hc⟩, -⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨b', s', c', ⟨⟨⟨hb', hs'⟩, hc'⟩, -⟩, rfl⟩ := mem_rel3.mp ht'
    have h' : ClosedWalker.fin (2 * h + 2) ((b * (2 * h) + c) % (2 * h)) =
        ClosedWalker.fin (2 * h + 2) ((b' * (2 * h) + c') % (2 * h)) := hch
    rw [radix_mod hc, radix_mod hc'] at h'
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h'
    subst hcc
    dsimp only
    rcases lt_trichotomy b b' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := s') hs h1).le, (radix_lt (b' := c) hc h1).le⟩
    · rcases le_total s s' with h2 | h2
      · exact Or.inl ⟨by omega, le_refl _⟩
      · exact Or.inr ⟨by omega, le_refl _⟩
    · exact Or.inr ⟨(radix_lt (b' := s) hs' h1).le, (radix_lt (b' := c) hc' h1).le⟩
  · obtain ⟨x, -, rfl⟩ := mem_rel4.mp ht
    obtain ⟨x', -, rfl⟩ := mem_rel4.mp ht'
    dsimp only
    rcases le_total x x' with h1 | h1
    · exact Or.inl ⟨h1, h1⟩
    · exact Or.inr ⟨h1, h1⟩
  · obtain ⟨b, u, c, ⟨⟨⟨hb, hu⟩, hc⟩, -⟩, rfl⟩ := mem_rel5.mp ht
    obtain ⟨b', u', c', ⟨⟨⟨hb', hu'⟩, hc'⟩, -⟩, rfl⟩ := mem_rel5.mp ht'
    have h' : ClosedWalker.fin (2 * h + 2) ((b * (2 * h) + c) % (2 * h)) =
        ClosedWalker.fin (2 * h + 2) ((b' * (2 * h) + c') % (2 * h)) := hch
    rw [radix_mod hc, radix_mod hc'] at h'
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h'
    subst hcc
    dsimp only
    rcases lt_trichotomy b b' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := c) hc h1).le, (radix_lt (b' := u') hu h1).le⟩
    · rcases le_total u u' with h2 | h2
      · exact Or.inl ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨le_refl _, by omega⟩
    · exact Or.inr ⟨(radix_lt (b' := c) hc' h1).le, (radix_lt (b' := u) hu' h1).le⟩

/-- The subset construction as a chain graph with `2 h + 2` chains. -/
abbrev graph (h B : ℕ) : ChainGraph ℕ ℕ (2 * h + 2) := SixDomains.graph (ch h B) (ch_chain h B)

variable {h B : ℕ}

lemma t0 {v e : ℕ} (hv : v < B * 2 ^ h) (he : e < 2) :
    (6 * v, 6 * (2 * v + e) + 1) ∈ (graph h B).E := by
  change _ ∈ E (rel h B)
  simpa using mem_E_of (R := rel h B) (i := 0) (a := v) (b := 2 * v + e) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨v, e, ⟨hv, he⟩, rfl⟩))

lemma t0p {v p : ℕ} (hv : v < B * 2 ^ h) (hp : p < pad h) :
    (6 * v, 6 * (base1 h B + v * pad h + p) + 1) ∈ (graph h B).E := by
  change _ ∈ E (rel h B)
  simpa using mem_E_of (R := rel h B) (i := 0) (a := v) (b := base1 h B + v * pad h + p)
    (by norm_num) (mem_rel0.mpr (Or.inr ⟨v, p, ⟨hv, hp⟩, rfl⟩))

lemma t1 {v e : ℕ} (hv : v < B * 2 ^ h) (he : e < 2) :
    (6 * (2 * v + e) + 1, 6 * (v / 2 ^ h) + 2) ∈ (graph h B).E := by
  change _ ∈ E (rel h B)
  simpa using mem_E_of (R := rel h B) (i := 1) (a := 2 * v + e) (b := v / 2 ^ h) (by norm_num)
    (mem_rel1.mpr ⟨v, e, ⟨hv, he⟩, rfl⟩)

lemma t2 {b s : ℕ} (hb : b < B) (hs : s < 2 ^ h) :
    (6 * b + 2, 6 * (b * 2 ^ h + s) + 3) ∈ (graph h B).E := by
  change _ ∈ E (rel h B)
  simpa using mem_E_of (R := rel h B) (i := 2) (a := b) (b := b * 2 ^ h + s) (by norm_num)
    (mem_rel2.mpr ⟨b, s, ⟨hb, hs⟩, rfl⟩)

lemma t3 {b s c : ℕ} (hb : b < B) (hs : s < 2 ^ h) (hc : c < 2 * h)
    (hcs : c < h ∨ s.testBit (c - h) = true) :
    (6 * (b * 2 ^ h + s) + 3, 6 * (b * (2 * h) + c) + 4) ∈ (graph h B).E := by
  change _ ∈ E (rel h B)
  simpa using mem_E_of (R := rel h B) (i := 3) (a := b * 2 ^ h + s) (b := b * (2 * h) + c)
    (by norm_num) (mem_rel3.mpr ⟨b, s, c, ⟨⟨⟨hb, hs⟩, hc⟩, hcs⟩, rfl⟩)

lemma t4 {x : ℕ} (hx : x < B * (2 * h)) : (6 * x + 4, 6 * x + 5) ∈ (graph h B).E := by
  change _ ∈ E (rel h B)
  simpa using mem_E_of (R := rel h B) (i := 4) (a := x) (b := x) (by norm_num)
    (mem_rel4.mpr ⟨x, hx, rfl⟩)

lemma t5 {b u c : ℕ} (hb : b < B) (hu : u < 2 ^ h) (hc : c < 2 * h)
    (hcu : h ≤ c ∨ u.testBit c = true) :
    (6 * (b * (2 * h) + c) + 5, 6 * (b * 2 ^ h + u)) ∈ (graph h B).E := by
  change _ ∈ E (rel h B)
  simpa using mem_E_of (R := rel h B) (i := 5) (a := b * (2 * h) + c) (b := b * 2 ^ h + u)
    (by norm_num) (mem_rel5.mpr ⟨b, u, c, ⟨⟨⟨hb, hu⟩, hc⟩, hcu⟩, rfl⟩)

lemma k0 {v e : ℕ} (hv : v < B * 2 ^ h) (he : e < 2) :
    (graph h B).chainOf (6 * v, 6 * (2 * v + e) + 1) = ClosedWalker.fin (2 * h + 2) 0 := by
  rw [chainOf_eq]
  have h1 : 6 * v % 6 = 0 := by omega
  have h2 : 6 * v / 6 = v := by omega
  have h3 : (6 * (2 * v + e) + 1) / 6 = 2 * v + e := by omega
  have h4 : 2 * v + e < base1 h B := by unfold base1; omega
  simp only [h1, h2, h3, ch, h4, ↓reduceIte]

lemma k3 {z b c : ℕ} (hc : c < 2 * h) :
    (graph h B).chainOf (6 * z + 3, 6 * (b * (2 * h) + c) + 4) =
      ClosedWalker.fin (2 * h + 2) c := by
  rw [chainOf_eq]
  have h1 : (6 * z + 3) % 6 = 3 := by omega
  have h2 : (6 * z + 3) / 6 = z := by omega
  have h3 : (6 * (b * (2 * h) + c) + 4) / 6 = b * (2 * h) + c := by omega
  simp only [h1, h2, h3, ch]
  rw [radix_mod hc]

lemma k5 {b c y : ℕ} (hc : c < 2 * h) :
    (graph h B).chainOf (6 * (b * (2 * h) + c) + 5, 6 * y) = ClosedWalker.fin (2 * h + 2) c := by
  rw [chainOf_eq]
  have h1 : (6 * (b * (2 * h) + c) + 5) % 6 = 5 := by omega
  have h2 : (6 * (b * (2 * h) + c) + 5) / 6 = b * (2 * h) + c := by omega
  have h3 : 6 * y / 6 = y := by omega
  simp only [h1, h2, h3, ch]
  rw [radix_mod hc]

lemma k1 {x y : ℕ} :
    (graph h B).chainOf (6 * x + 1, y) = ClosedWalker.fin (2 * h + 2) 0 := by
  rw [chainOf_eq]
  have h1 : (6 * x + 1) % 6 = 1 := by omega
  simp only [h1, ch]

lemma k2 {x y : ℕ} :
    (graph h B).chainOf (6 * x + 2, y) = ClosedWalker.fin (2 * h + 2) 0 := by
  rw [chainOf_eq]
  have h1 : (6 * x + 2) % 6 = 2 := by omega
  simp only [h1, ch]

/-- A set below `2^h` with one bit flipped, below `2^h` again. -/
lemma xor_two_pow_lt {s j : ℕ} (hs : s < 2 ^ h) (hj : j < h) : s ^^^ 2 ^ j < 2 ^ h :=
  Nat.xor_lt_two_pow hs (Nat.pow_lt_pow_right (by norm_num) hj)

lemma testBit_xor_two_pow {s j c : ℕ} :
    (s ^^^ 2 ^ j).testBit c = (s.testBit c ^^ decide (c = j)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hc : c = j
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

/-- Flipping bit `j` of `s` keeps every other bit and changes `s`. -/
lemma xor_ne {s j : ℕ} : s ^^^ 2 ^ j ≠ s := by
  intro he
  have h1 := congrArg (fun x => x.testBit j) he
  simp only [testBit_xor_two_pow, decide_true, Bool.xor_true] at h1
  cases hsj : s.testBit j <;> simp_all

lemma xor_testBit_of_ne {s j c : ℕ} (hc : c ≠ j) : (s ^^^ 2 ^ j).testBit c = s.testBit c := by
  rw [testBit_xor_two_pow]
  simp [hc]

section Fat

/-- A value's two first steps are fat at the value. -/
lemma fatOut0 {v e : ℕ} (hv : v < B * 2 ^ h) (he : e < 2) :
    (graph h B).FatOut (6 * v, 6 * (2 * v + e) + 1) :=
  ⟨(6 * v, 6 * (2 * v + (1 - e)) + 1), t0 hv (by omega), rfl, by dsimp only; omega,
    by rw [k0 hv (by omega), k0 hv he]⟩

/-- Every tuple into a block's hub is fat at the hub. -/
lemma fatIn1 {v e : ℕ} (hv : v < B * 2 ^ h) (he : e < 2) :
    (graph h B).FatIn (6 * (2 * v + e) + 1, 6 * (v / 2 ^ h) + 2) :=
  ⟨(6 * (2 * v + (1 - e)) + 1, 6 * (v / 2 ^ h) + 2), t1 hv (by omega), rfl, by dsimp only; omega,
    by rw [k1, k1]⟩

/-- Every tuple out of a block's hub is fat at the hub. -/
lemma fatOut2 (hh : 1 ≤ h) {b s : ℕ} (hb : b < B) (hs : s < 2 ^ h) :
    (graph h B).FatOut (6 * b + 2, 6 * (b * 2 ^ h + s) + 3) := by
  have hs' := xor_two_pow_lt (j := 0) hs (by omega)
  have hne := xor_ne (s := s) (j := 0)
  refine ⟨(6 * b + 2, 6 * (b * 2 ^ h + (s ^^^ 2 ^ 0)) + 3), t2 hb hs', rfl, ?_, by rw [k2, k2]⟩
  dsimp only
  omega

/-- A meeting value's tuple to a hub is thin at the meeting value. -/
lemma thinOut3 {b s c : ℕ} (hs : s < 2 ^ h) (hc : c < 2 * h) :
    ¬ (graph h B).FatOut (6 * (b * 2 ^ h + s) + 3, 6 * (b * (2 * h) + c) + 4) := by
  rintro ⟨e', he', h1, h2, hch⟩
  have h1' : e'.1 = 6 * (b * 2 ^ h + s) + 3 := h1
  have h2' : e'.2 ≠ 6 * (b * (2 * h) + c) + 4 := h2
  have hd := decode (R := rel h B) (a := e'.1) (b := e'.2) he'
  rw [h1'] at hd
  have h3 : (6 * (b * 2 ^ h + s) + 3) % 6 = 3 := by omega
  have h4 : (6 * (b * 2 ^ h + s) + 3) / 6 = b * 2 ^ h + s := by omega
  rw [h3, h4] at hd
  obtain ⟨b', s', c', ⟨⟨⟨-, hs'⟩, hc'⟩, -⟩, hh⟩ := mem_rel3.mp hd.1
  have e1 : b' * 2 ^ h + s' = b * 2 ^ h + s := congrArg Prod.fst hh
  have e2 : b' * (2 * h) + c' = e'.2 / 6 := congrArg Prod.snd hh
  obtain ⟨rfl, -⟩ := radix_inj hs' hs e1
  have he1 : e' = (6 * (b' * 2 ^ h + s) + 3, 6 * (b' * (2 * h) + c') + 4) :=
    Prod.ext h1' (by have := hd.2; omega)
  rw [he1, k3 hc', k3 hc] at hch
  have hcc := ClosedWalker.fin_inj (by omega) (by omega) hch
  apply h2'
  rw [he1, hcc]

/-- A hub's tuple from a meeting value is fat at the hub: another meeting value of the block,
differing in one bit, enters it in the same chain. -/
lemma fatIn3 (hh : 2 ≤ h) {b s c : ℕ} (hb : b < B) (hs : s < 2 ^ h) (hc : c < 2 * h)
    (hcs : c < h ∨ s.testBit (c - h) = true) :
    (graph h B).FatIn (6 * (b * 2 ^ h + s) + 3, 6 * (b * (2 * h) + c) + 4) := by
  obtain ⟨j, hj, hjc⟩ : ∃ j < h, h ≤ c → c - h ≠ j := by
    by_cases h0 : c - h = 0
    · exact ⟨1, by omega, fun _ => by omega⟩
    · exact ⟨0, by omega, fun _ => h0⟩
  have hs' := xor_two_pow_lt (j := j) hs hj
  have hne := xor_ne (s := s) (j := j)
  have hcs' : c < h ∨ (s ^^^ 2 ^ j).testBit (c - h) = true := by
    by_cases hlt : c < h
    · exact Or.inl hlt
    · right
      rw [xor_testBit_of_ne (hjc (by omega))]
      rcases hcs with h1 | h1
      · omega
      · exact h1
  refine ⟨(6 * (b * 2 ^ h + (s ^^^ 2 ^ j)) + 3, 6 * (b * (2 * h) + c) + 4), t3 hb hs' hc hcs', rfl,
    ?_, by rw [k3 hc, k3 hc]⟩
  dsimp only
  omega

/-- A hub's one tuple, to its rest start, is thin at the hub. -/
lemma thinOut4 {x : ℕ} : ¬ (graph h B).FatOut (6 * x + 4, 6 * x + 5) := by
  rintro ⟨e', he', h1, h2, -⟩
  have h1' : e'.1 = 6 * x + 4 := h1
  have h2' : e'.2 ≠ 6 * x + 5 := h2
  have hd := decode (R := rel h B) (a := e'.1) (b := e'.2) he'
  rw [h1'] at hd
  have h3 : (6 * x + 4) % 6 = 4 := by omega
  have h4 : (6 * x + 4) / 6 = x := by omega
  rw [h3, h4] at hd
  obtain ⟨x', -, hh⟩ := mem_rel4.mp hd.1
  have e1 : x' = x := congrArg Prod.fst hh
  have e2 : x' = e'.2 / 6 := congrArg Prod.snd hh
  have := hd.2
  omega

/-- A rest start's one tuple in, from its hub, is thin at the rest start. -/
lemma thinIn4 {x : ℕ} : ¬ (graph h B).FatIn (6 * x + 4, 6 * x + 5) := by
  rintro ⟨e', he', h2, h1, -⟩
  have h2' : e'.2 = 6 * x + 5 := h2
  have h1' : e'.1 ≠ 6 * x + 4 := h1
  have hd := decode (R := rel h B) (a := e'.1) (b := e'.2) he'
  rw [h2'] at hd
  have h4 : e'.1 % 6 = 4 := by omega
  have h5 : (6 * x + 5) / 6 = x := by omega
  rw [h4, h5] at hd
  obtain ⟨x', -, hh⟩ := mem_rel4.mp hd.1
  have e1 : x' = e'.1 / 6 := congrArg Prod.fst hh
  have e2 : x' = x := congrArg Prod.snd hh
  omega

/-- A value's tuple from a rest start is thin at the value. -/
lemma thinIn5 {b c u : ℕ} (hu : u < 2 ^ h) (hc : c < 2 * h) :
    ¬ (graph h B).FatIn (6 * (b * (2 * h) + c) + 5, 6 * (b * 2 ^ h + u)) := by
  rintro ⟨e', he', h2, h1, hch⟩
  have h2' : e'.2 = 6 * (b * 2 ^ h + u) := h2
  have h1' : e'.1 ≠ 6 * (b * (2 * h) + c) + 5 := h1
  have hd := decode (R := rel h B) (a := e'.1) (b := e'.2) he'
  rw [h2'] at hd
  have h5 : e'.1 % 6 = 5 := by omega
  have h6 : 6 * (b * 2 ^ h + u) / 6 = b * 2 ^ h + u := by omega
  rw [h5, h6] at hd
  obtain ⟨b', u', c', ⟨⟨⟨-, hu'⟩, hc'⟩, -⟩, hh⟩ := mem_rel5.mp hd.1
  have e1 : b' * (2 * h) + c' = e'.1 / 6 := congrArg Prod.fst hh
  have e2 : b' * 2 ^ h + u' = b * 2 ^ h + u := congrArg Prod.snd hh
  obtain ⟨rfl, -⟩ := radix_inj hu' hu e2
  have he1 : e' = (6 * (b' * (2 * h) + c') + 5, 6 * (b' * 2 ^ h + u)) := Prod.ext (by omega) h2'
  rw [he1, k5 hc', k5 hc] at hch
  have hcc := ClosedWalker.fin_inj (by omega) (by omega) hch
  apply h1'
  rw [he1, hcc]

/-- A value's tuple from a rest start is fat at the rest start: another value of the block,
differing in one bit, takes it in the same chain. -/
lemma fatOut5 (hh : 2 ≤ h) {b c u : ℕ} (hb : b < B) (hu : u < 2 ^ h) (hc : c < 2 * h)
    (hcu : h ≤ c ∨ u.testBit c = true) :
    (graph h B).FatOut (6 * (b * (2 * h) + c) + 5, 6 * (b * 2 ^ h + u)) := by
  obtain ⟨j, hj, hjc⟩ : ∃ j < h, c ≠ j := by
    by_cases h0 : c = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, h0⟩
  have hu' := xor_two_pow_lt (j := j) hu hj
  have hne := xor_ne (s := u) (j := j)
  have hcu' : h ≤ c ∨ (u ^^^ 2 ^ j).testBit c = true := by
    rcases hcu with h1 | h1
    · exact Or.inl h1
    · right
      rw [xor_testBit_of_ne hjc]
      exact h1
  refine ⟨(6 * (b * (2 * h) + c) + 5, 6 * (b * 2 ^ h + (u ^^^ 2 ^ j))), t5 hb hu' hc hcu', rfl,
    ?_, by rw [k5 hc, k5 hc]⟩
  dsimp only
  omega

end Fat

section Degrees

lemma card_le_of_sub {S T : Finset (ℕ × ℕ)} {n : ℕ} (hST : S ⊆ T) (hT : T.card ≤ n) :
    S.card ≤ n := (Finset.card_le_card hST).trans hT

lemma out0 {x : ℕ} (hx : B * 2 ^ h ≤ x) : ((rel h B 0).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel0.mp ht with ⟨v, e, ⟨hv, -⟩, rfl⟩ | ⟨v, p, ⟨hv, -⟩, rfl⟩ <;>
    · dsimp only at h1
      omega

lemma in0 {x : ℕ} (hx : B * 2 ^ h ≤ x) : ((rel h B 5).filter (fun t => t.2 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨b, u, c, ⟨⟨⟨hb, hu⟩, -⟩, -⟩, rfl⟩ := mem_rel5.mp ht
  dsimp only at h1
  have := radix_lt (b' := 0) hu (show b < B from hb)
  omega

lemma out1 (y : ℕ) : ((rel h B 1).filter (fun t => t.1 = y)).card ≤ 1 := by
  refine card_le_of_sub (T := {(y, y / 2 / 2 ^ h)}) ?_ (Finset.card_singleton _).le
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨v, e, ⟨-, he⟩, rfl⟩ := mem_rel1.mp ht
  dsimp only at h1
  subst h1
  refine Finset.mem_singleton.mpr (Prod.ext rfl ?_)
  dsimp only
  rw [show (2 * v + e) / 2 = v by omega]

lemma in1 (y : ℕ) : ((rel h B 0).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha a' ha'
  obtain ⟨ha, h1⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha', h1'⟩ := Finset.mem_filter.mp ha'
  have hpad : 0 < pad h := by unfold pad; omega
  have hb1 : ∀ {v e : ℕ}, v < B * 2 ^ h → e < 2 → 2 * v + e < base1 h B := by
    intro v e hv he
    unfold base1
    omega
  rcases mem_rel0.mp ha with ⟨v, e, ⟨hv, he⟩, rfl⟩ | ⟨v, p, ⟨hv, hp⟩, rfl⟩ <;>
    rcases mem_rel0.mp ha' with ⟨v', e', ⟨hv', he'⟩, rfl⟩ | ⟨v', p', ⟨hv', hp'⟩, rfl⟩ <;>
    dsimp only at h1 h1'
  · exact Prod.ext (by omega) (h1.trans h1'.symm)
  · have := hb1 hv he
    omega
  · have := hb1 hv' he'
    omega
  · obtain ⟨rfl, -⟩ := radix_inj hp hp' (show v * pad h + p = v' * pad h + p' by omega)
    exact Prod.ext rfl (h1.trans h1'.symm)

lemma out2 (x : ℕ) : ((rel h B 2).filter (fun t => t.1 = x)).card ≤ 2 ^ h := by
  refine card_le_of_sub (T := (range (2 ^ h)).image (fun s => (x, x * 2 ^ h + s))) ?_
    (Finset.card_image_le.trans (Finset.card_range _).le)
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨b, s, ⟨-, hs⟩, rfl⟩ := mem_rel2.mp ht
  dsimp only at h1
  subst h1
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩

lemma in2 (x : ℕ) : ((rel h B 1).filter (fun t => t.2 = x)).card ≤ 2 * 2 ^ h := by
  refine card_le_of_sub (T := (range (2 ^ h) ×ˢ range 2).image
    (fun y => (2 * (x * 2 ^ h + y.1) + y.2, x))) ?_
    (Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
      Finset.card_range, Nat.mul_comm]))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨v, e, ⟨-, he⟩, rfl⟩ := mem_rel1.mp ht
  dsimp only at h1
  subst h1
  have hpow : 0 < 2 ^ h := Nat.two_pow_pos h
  refine Finset.mem_image.mpr ⟨(v % 2 ^ h, e), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ hpow), Finset.mem_range.mpr he⟩, ?_⟩
  dsimp only
  rw [Nat.div_add_mod']

lemma out3 (z : ℕ) : ((rel h B 3).filter (fun t => t.1 = z)).card ≤ 2 * h := by
  refine card_le_of_sub (T := (range (2 * h)).image
    (fun c => (z, z / 2 ^ h * (2 * h) + c))) ?_
    (Finset.card_image_le.trans (Finset.card_range _).le)
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨b, s, c, ⟨⟨⟨-, hs⟩, hc⟩, -⟩, rfl⟩ := mem_rel3.mp ht
  dsimp only at h1
  subst h1
  refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩
  rw [radix_div hs]

lemma in3 (z : ℕ) : ((rel h B 2).filter (fun t => t.2 = z)).card ≤ 1 := by
  refine card_le_of_sub (T := {(z / 2 ^ h, z)}) ?_ (Finset.card_singleton _).le
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨b, s, ⟨-, hs⟩, rfl⟩ := mem_rel2.mp ht
  dsimp only at h1
  subst h1
  refine Finset.mem_singleton.mpr (Prod.ext ?_ rfl)
  dsimp only
  rw [radix_div hs]

lemma out4 (x : ℕ) : ((rel h B 4).filter (fun t => t.1 = x)).card ≤ 1 := by
  refine card_le_of_sub (T := {(x, x)}) ?_ (Finset.card_singleton _).le
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨y, -, rfl⟩ := mem_rel4.mp ht
  dsimp only at h1
  subst h1
  exact Finset.mem_singleton.mpr rfl

lemma in4 (x : ℕ) : ((rel h B 3).filter (fun t => t.2 = x)).card ≤ 2 ^ h := by
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    have : rel 0 B 3 = ∅ := by
      simp only [rel, Nat.mul_zero, Finset.range_zero, Finset.product_empty, Finset.filter_empty,
        Finset.image_empty]
    rw [this, Finset.filter_empty, Finset.card_empty]
    exact Nat.zero_le _
  refine card_le_of_sub (T := (range (2 ^ h)).image
    (fun s => (x / (2 * h) * 2 ^ h + s, x))) ?_
    (Finset.card_image_le.trans (Finset.card_range _).le)
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨b, s, c, ⟨⟨⟨-, hs⟩, hc⟩, -⟩, rfl⟩ := mem_rel3.mp ht
  dsimp only at h1
  subst h1
  refine Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, ?_⟩
  rw [radix_div hc]

lemma out5 (x : ℕ) : ((rel h B 5).filter (fun t => t.1 = x)).card ≤ 2 ^ h := by
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    have : rel 0 B 5 = ∅ := by
      simp only [rel, Nat.mul_zero, Finset.range_zero, Finset.product_empty, Finset.filter_empty,
        Finset.image_empty]
    rw [this, Finset.filter_empty, Finset.card_empty]
    exact Nat.zero_le _
  refine card_le_of_sub (T := (range (2 ^ h)).image
    (fun u => (x, x / (2 * h) * 2 ^ h + u))) ?_
    (Finset.card_image_le.trans (Finset.card_range _).le)
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨b, u, c, ⟨⟨⟨-, hu⟩, hc⟩, -⟩, rfl⟩ := mem_rel5.mp ht
  dsimp only at h1
  subst h1
  refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
  rw [radix_div hc]

lemma in5 (x : ℕ) : ((rel h B 4).filter (fun t => t.2 = x)).card ≤ 1 := by
  refine card_le_of_sub (T := {(x, x)}) ?_ (Finset.card_singleton _).le
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨y, -, rfl⟩ := mem_rel4.mp ht
  dsimp only at h1
  subst h1
  exact Finset.mem_singleton.mpr rfl

/-- Every value other than those of the values' domain below `B 2^h` has degree at most
`3 2^h`, the block hub's. -/
lemma deg_le {u : ℕ} (hu : u % 6 ≠ 0 ∨ B * 2 ^ h ≤ u / 6) :
    (graph h B).deg u ≤ 3 * 2 ^ h := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have hpow : h + 1 ≤ 2 ^ h := Nat.lt_two_pow_self
  rcases Nat.eq_zero_or_pos (u % 6) with h0 | h0
  · have hx : B * 2 ^ h ≤ u / 6 := by
      rcases hu with h1 | h1
      · exact absurd h0 h1
      · exact h1
    rw [h0]
    simp only [Nat.reduceMod, Nat.zero_add]
    have h1 := out0 (h := h) (B := B) hx
    have h2 := in0 (h := h) (B := B) hx
    omega
  · have h6 : u % 6 = 1 ∨ u % 6 = 2 ∨ u % 6 = 3 ∨ u % 6 = 4 ∨ u % 6 = 5 := by omega
    rcases h6 with hm | hm | hm | hm | hm <;> rw [hm] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
    · have h1 := out1 (h := h) (B := B) (u / 6)
      have h2 := in1 (h := h) (B := B) (u / 6)
      omega
    · have h1 := out2 (h := h) (B := B) (u / 6)
      have h2 := in2 (h := h) (B := B) (u / 6)
      omega
    · have h1 := out3 (h := h) (B := B) (u / 6)
      have h2 := in3 (h := h) (B := B) (u / 6)
      omega
    · have h1 := out4 (h := h) (B := B) (u / 6)
      have h2 := in4 (h := h) (B := B) (u / 6)
      omega
    · have h1 := out5 (h := h) (B := B) (u / 6)
      have h2 := in5 (h := h) (B := B) (u / 6)
      omega

/-- A value's padding alone lifts its degree past `3 2^h`. -/
lemma deg_value {v : ℕ} (hv : v < B * 2 ^ h) : 3 * 2 ^ h < (graph h B).deg (6 * v) := by
  have hsub : (range (pad h)).image (fun p => (v, base1 h B + v * pad h + p)) ⊆
      (rel h B 0).filter (fun t => t.1 = v) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨mem_rel0.mpr (Or.inr ⟨v, p, ⟨hv, Finset.mem_range.mp hp⟩, rfl⟩),
      rfl⟩
  have hinj : Function.Injective (fun p => (v, base1 h B + v * pad h + p)) := by
    intro p p' he
    simp only [Prod.mk.injEq] at he
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * v % 6 = 0 := by omega
  have h7 : 6 * v / 6 = v := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

end Degrees

section Value

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph h B).deg v ≤ (graph h B).deg u)

include hpos in
/-- In an order non-increasing in degree, only values of the values' domain come before one. -/
lemma before_value {v u : ℕ} (hv : v < B * 2 ^ h) (hu : pos u < pos (6 * v)) :
    u % 6 = 0 ∧ u / 6 < B * 2 ^ h := by
  by_contra hne
  have h1 : u % 6 ≠ 0 ∨ B * 2 ^ h ≤ u / 6 := by omega
  have h3 := hpos u _ hu
  have h4 := deg_le (h := h) (B := B) h1
  have h5 := deg_value (h := h) (B := B) hv
  omega

include hpos in
/-- At value `v`'s turn every tuple with no other value of its domain is live. -/
lemma mem_live_value {v : ℕ} (hv : v < B * 2 ^ h) {e : ℕ × ℕ} (he : e ∈ (graph h B).E)
    (h1 : e.1 = 6 * v ∨ e.1 % 6 ≠ 0) (h2 : e.2 = 6 * v ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph h B).liveAt pos (pos (6 * v)) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * v) → u % 6 = 0 := fun u hu => (before_value hpos hv hu).1
  refine ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)
  · rcases h2 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)

end Value

section Others

lemma outdeg_le_one {u : ℕ} (hu : u % 6 = 1 ∨ u % 6 = 4) : (graph h B).outdeg u ≤ 1 := by
  rw [outdeg_eq]
  rcases hu with h1 | h1 <;> rw [h1]
  · exact out1 _
  · exact out4 _

lemma indeg_le_one {u : ℕ} (hu : u % 6 = 1 ∨ u % 6 = 3 ∨ u % 6 = 5) :
    (graph h B).indeg u ≤ 1 := by
  rw [indeg_eq]
  rcases hu with h1 | h1 | h1 <;> rw [h1] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · exact in1 _
  · exact in3 _
  · exact in5 _

/-- A value outside the values' domain, or past its `B 2^h` values, makes no union with a
reference on its backward side: its side does not run, or it has no rest start. -/
lemma qContents_other {pos : ℕ → ℕ} {u : ℕ} (hu : u % 6 ≠ 0 ∨ B * 2 ^ h ≤ u / 6) :
    ∀ c ∈ (graph h B).qContents pos u, c = ∅ := by
  classical
  intro c hc
  unfold ChainGraph.qContents at hc
  split_ifs at hc with hcond
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨⟨e, he⟩, -⟩ := hcond
    obtain ⟨heA, he1, hfat⟩ := Finset.mem_filter.mp he
    have heE := ((graph h B).mem_liveAt.mp heA).1
    have hd := decode (R := rel h B) (a := e.1) (b := e.2) heE
    have hrest : (graph h B).restStarts ((graph h B).liveAt pos (pos u)) u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨hl, hthin, hfs⟩ := (graph h B).mem_restStarts.mp hs
      have hsE := ((graph h B).mem_liveAt.mp hl).1
      have hds := decode (R := rel h B) (a := s) (b := u) hsE
      rw [he1] at hd
      rcases (show u % 6 = 0 ∨ u % 6 = 1 ∨ u % 6 = 2 ∨ u % 6 = 3 ∨ u % 6 = 4 ∨ u % 6 = 5 by
          omega) with h0 | h0 | h0 | h0 | h0 | h0
      · have hx : B * 2 ^ h ≤ u / 6 := by
          rcases hu with h1 | h1
          · exact absurd h0 h1
          · exact h1
        have hin := in0 (h := h) (B := B) hx
        have h5 : s % 6 = 5 := by have := hds.2; omega
        have hmem : (s / 6, u / 6) ∈ (rel h B 5).filter (fun t => t.2 = u / 6) := by
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          have := hds.1
          rwa [h5] at this
        rw [Finset.card_eq_zero] at hin
        rw [hin] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · exact (graph h B).not_fatOut_of_outdeg heE
          (by rw [he1]; exact outdeg_le_one (Or.inl h0)) hfat
      · have hs1 : s % 6 = 1 := by have := hds.2; omega
        rw [hs1] at hds
        obtain ⟨v, e', ⟨hv, he'⟩, hh'⟩ := mem_rel1.mp hds.1
        have e1 : 2 * v + e' = s / 6 := congrArg Prod.fst hh'
        have e2 : v / 2 ^ h = u / 6 := congrArg Prod.snd hh'
        have hsx : (s, u) = (6 * (2 * v + e') + 1, 6 * (v / 2 ^ h) + 2) :=
          Prod.ext (by omega) (by omega)
        rw [hsx] at hthin
        exact hthin (fatIn1 hv he')
      · rw [h0] at hd
        obtain ⟨b, s', c, ⟨⟨⟨-, hs'⟩, hc⟩, -⟩, hh'⟩ := mem_rel3.mp hd.1
        have e1 : b * 2 ^ h + s' = u / 6 := congrArg Prod.fst hh'
        have e2 : b * (2 * h) + c = e.2 / 6 := congrArg Prod.snd hh'
        have he' : e = (6 * (b * 2 ^ h + s') + 3, 6 * (b * (2 * h) + c) + 4) :=
          Prod.ext (by omega) (by have := hd.2; omega)
        rw [he'] at hfat
        exact thinOut3 hs' hc hfat
      · exact (graph h B).not_fatOut_of_outdeg heE
          (by rw [he1]; exact outdeg_le_one (Or.inr h0)) hfat
      · have hs4 : s % 6 = 4 := by have := hds.2; omega
        rw [hs4] at hds
        obtain ⟨x, -, hh'⟩ := mem_rel4.mp hds.1
        have e1 : x = s / 6 := congrArg Prod.fst hh'
        have e2 : x = u / 6 := congrArg Prod.snd hh'
        have hsx : (s, u) = (6 * x + 4, 6 * x + 5) := Prod.ext (by omega) (by omega)
        rw [hsx] at hfs
        exact thinOut4 hfs
    exact (graph h B).qRefs_eq_empty hrest
  · exact absurd hc (Finset.notMem_empty c)

/-- No value makes a union with a reference on its forward side: it has no in-tuple fat at it, no
out-tuple thin at it, or no out-tuple thin at it and fat at the far end. -/
lemma qContentsF_empty (hh : 1 ≤ h) {pos : ℕ → ℕ} {u : ℕ} :
    ∀ c ∈ (graph h B).qContentsF pos u, c = ∅ := by
  classical
  intro c hc
  unfold ChainGraph.qContentsF at hc
  split_ifs at hc with hcond
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨⟨e, he⟩, ⟨e2, he2⟩⟩ := hcond
    obtain ⟨heA, he1, hfatIn⟩ := Finset.mem_filter.mp he
    obtain ⟨he2A, he21, hthinOut⟩ := Finset.mem_filter.mp he2
    have heE := ((graph h B).mem_liveAt.mp heA).1
    have he2E := ((graph h B).mem_liveAt.mp he2A).1
    have hd := decode (R := rel h B) (a := e.1) (b := e.2) heE
    have hd2 := decode (R := rel h B) (a := e2.1) (b := e2.2) he2E
    have hrest : (graph h B).reverse.restStarts ((graph h B).reverse.liveAt pos (pos u)) u =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨hl, -, hfs⟩ := (graph h B).reverse.mem_restStarts.mp hs
      have hl' : (u, s) ∈ (graph h B).liveAt pos (pos u) := (graph h B).mem_reverse_liveAt.mp hl
      have hfs' : (graph h B).FatIn (u, s) := (graph h B).reverse_fatOut.mp hfs
      have hsE := ((graph h B).mem_liveAt.mp hl').1
      have hds := decode (R := rel h B) (a := u) (b := s) hsE
      rw [he1] at hd
      rw [he21] at hd2
      rcases (show u % 6 = 0 ∨ u % 6 = 1 ∨ u % 6 = 2 ∨ u % 6 = 3 ∨ u % 6 = 4 ∨ u % 6 = 5 by
          omega) with h0 | h0 | h0 | h0 | h0 | h0
      · have h5 : e.1 % 6 = 5 := by have := hd.2; omega
        rw [h5] at hd
        obtain ⟨b, t, c, ⟨⟨⟨-, ht⟩, hc⟩, -⟩, hh'⟩ := mem_rel5.mp hd.1
        have f1 : b * (2 * h) + c = e.1 / 6 := congrArg Prod.fst hh'
        have f2 : b * 2 ^ h + t = u / 6 := congrArg Prod.snd hh'
        have he' : e = (6 * (b * (2 * h) + c) + 5, 6 * (b * 2 ^ h + t)) :=
          Prod.ext (by omega) (by omega)
        rw [he'] at hfatIn
        exact thinIn5 ht hc hfatIn
      · exact (graph h B).not_fatIn_of_indeg heE
          (by rw [he1]; exact indeg_le_one (Or.inl h0)) hfatIn
      · rw [h0] at hd2
        obtain ⟨b, s', ⟨hb, hs'⟩, hh'⟩ := mem_rel2.mp hd2.1
        have f1 : b = u / 6 := congrArg Prod.fst hh'
        have f2 : b * 2 ^ h + s' = e2.2 / 6 := congrArg Prod.snd hh'
        have he' : e2 = (6 * b + 2, 6 * (b * 2 ^ h + s') + 3) :=
          Prod.ext (by omega) (by have := hd2.2; omega)
        rw [he'] at hthinOut
        exact hthinOut (fatOut2 hh hb hs')
      · exact (graph h B).not_fatIn_of_indeg heE
          (by rw [he1]; exact indeg_le_one (Or.inr (Or.inl h0))) hfatIn
      · rw [h0] at hds
        obtain ⟨x, -, hh'⟩ := mem_rel4.mp hds.1
        have f1 : x = u / 6 := congrArg Prod.fst hh'
        have f2 : x = s / 6 := congrArg Prod.snd hh'
        have hsx : (u, s) = (6 * x + 4, 6 * x + 5) :=
          Prod.ext (by omega) (by have := hds.2; omega)
        rw [hsx] at hfs'
        exact thinIn4 hfs'
      · exact (graph h B).not_fatIn_of_indeg heE
          (by rw [he1]; exact indeg_le_one (Or.inr (Or.inr h0))) hfatIn
    exact (graph h B).reverse.qRefs_eq_empty hrest
  · exact absurd hc (Finset.notMem_empty c)

end Others

/-- Chain `c` meets both sets: a first-half chain that `t` names, or a second-half chain that `s`
names. -/
def inU (h t s c : ℕ) : Prop :=
  (c < h ∧ t.testBit c = true) ∨ (h ≤ c ∧ s.testBit (c - h) = true)

instance (h t s c : ℕ) : Decidable (inU h t s c) := by
  unfold inU
  infer_instance

/-- The union that value `b 2^h + t` makes at meeting value `b 2^h + s`: each chain of both sets
with its hub and its rest start. -/
def content (h b t s : ℕ) : Finset (ℕ × Finset ℕ) :=
  ((range (2 * h)).filter (fun c => inU h t s c)).image
    (fun c => (6 * (b * (2 * h) + c) + 4, ({6 * (b * (2 * h) + c) + 5} : Finset ℕ)))

section ValueContents

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph h B).deg v ≤ (graph h B).deg u)

include hpos in
/-- At its turn, value `b 2^h + t`'s rest starts are its block's of the chains `D(t)`. -/
lemma mem_restStarts_value (hh : 2 ≤ h) {b t x5 : ℕ} (hb : b < B) (ht : t < 2 ^ h) :
    x5 ∈ (graph h B).restStarts ((graph h B).liveAt pos (pos (6 * (b * 2 ^ h + t))))
      (6 * (b * 2 ^ h + t)) ↔
    ∃ c < 2 * h, (h ≤ c ∨ t.testBit c = true) ∧ x5 = 6 * (b * (2 * h) + c) + 5 := by
  have hv : b * 2 ^ h + t < B * 2 ^ h := by
    have := radix_lt (b' := 0) ht (show b < B from hb)
    omega
  rw [(graph h B).mem_restStarts]
  constructor
  · rintro ⟨hl, -, -⟩
    have hE := ((graph h B).mem_liveAt.mp hl).1
    have hd := decode (R := rel h B) hE
    have h5 : x5 % 6 = 5 := by have := hd.2; omega
    have h6 : 6 * (b * 2 ^ h + t) / 6 = b * 2 ^ h + t := by omega
    rw [h5, h6] at hd
    obtain ⟨b', u, c, ⟨⟨⟨-, hu⟩, hc⟩, hcu⟩, hh'⟩ := mem_rel5.mp hd.1
    have f1 : b' * (2 * h) + c = x5 / 6 := congrArg Prod.fst hh'
    have f2 : b' * 2 ^ h + u = b * 2 ^ h + t := congrArg Prod.snd hh'
    obtain ⟨rfl, rfl⟩ := radix_inj hu ht f2
    exact ⟨c, hc, hcu, by omega⟩
  · rintro ⟨c, hc, hcu, rfl⟩
    exact ⟨mem_live_value hpos hv (t5 hb ht hc hcu) (Or.inr (by omega)) (Or.inl rfl),
      thinIn5 ht hc, fatOut5 hh hb ht hc hcu⟩

include hpos in
/-- At its turn, value `b 2^h + t`'s walk meets exactly its block's meeting values. -/
lemma mem_fwdMeet_value {b t z : ℕ} (hb : b < B) (ht : t < 2 ^ h) :
    z ∈ (graph h B).fwdMeet ((graph h B).liveAt pos (pos (6 * (b * 2 ^ h + t))))
      (6 * (b * 2 ^ h + t)) ↔ ∃ s < 2 ^ h, z = 6 * (b * 2 ^ h + s) + 3 := by
  have hv : b * 2 ^ h + t < B * 2 ^ h := by
    have := radix_lt (b' := 0) ht (show b < B from hb)
    omega
  have hvb : (b * 2 ^ h + t) / 2 ^ h = b := radix_div ht
  constructor
  · intro hz
    obtain ⟨y, hy, hyz⟩ := ((graph h B).mem_fwdMeet_iff).mp hz
    obtain ⟨y1, h01, h12⟩ := (graph h B).of_mem_fwdTwo hy
    have hE0 := ((graph h B).mem_liveAt.mp h01).1
    have hE1 := ((graph h B).mem_liveAt.mp h12).1
    have hE2 := ((graph h B).mem_liveAt.mp hyz).1
    have hd0 := decode (R := rel h B) hE0
    have hd1 := decode (R := rel h B) hE1
    have hd2 := decode (R := rel h B) hE2
    have h0 : 6 * (b * 2 ^ h + t) % 6 = 0 := by omega
    have h0' : 6 * (b * 2 ^ h + t) / 6 = b * 2 ^ h + t := by omega
    rw [h0, h0'] at hd0
    have hy1 : y1 % 6 = 1 := by have := hd0.2; omega
    rw [hy1] at hd1
    obtain ⟨v', e', ⟨hv', he'⟩, hh1⟩ := mem_rel1.mp hd1.1
    have g1 : 2 * v' + e' = y1 / 6 := congrArg Prod.fst hh1
    have g2 : v' / 2 ^ h = y / 6 := congrArg Prod.snd hh1
    rcases mem_rel0.mp hd0.1 with ⟨v, e, ⟨-, he⟩, hh0⟩ | ⟨v, p, ⟨-, -⟩, hh0⟩
    · have k1 : v = b * 2 ^ h + t := congrArg Prod.fst hh0
      have k2 : 2 * v + e = y1 / 6 := congrArg Prod.snd hh0
      have hvv : v' = v := by omega
      have hy2 : y % 6 = 2 := by have := hd1.2; omega
      have hyb : y / 6 = b := by rw [← g2, hvv, k1, hvb]
      rw [hy2, hyb] at hd2
      obtain ⟨b'', s, ⟨-, hs⟩, hh2⟩ := mem_rel2.mp hd2.1
      have g3 : b'' = b := congrArg Prod.fst hh2
      have g4 : b'' * 2 ^ h + s = z / 6 := congrArg Prod.snd hh2
      subst g3
      exact ⟨s, hs, by have := hd2.2; omega⟩
    · have k2 : base1 h B + v * pad h + p = y1 / 6 := congrArg Prod.snd hh0
      have : 2 * v' + e' < base1 h B := by unfold base1; omega
      omega
  · rintro ⟨s, hs, rfl⟩
    have h2k : 0 < 2 := by norm_num
    have e1 := t1 (h := h) (B := B) hv (by norm_num : 0 < 2)
    rw [hvb] at e1
    exact (graph h B).mem_fwdMeet
      (mem_live_value hpos hv (t0 hv (by norm_num : 0 < 2)) (Or.inl rfl) (Or.inr (by omega)))
      (fatOut0 hv (by norm_num))
      (mem_live_value hpos hv e1 (Or.inr (by omega)) (Or.inr (by omega)))
      (mem_live_value hpos hv (t2 hb hs) (Or.inr (by omega)) (Or.inr (by omega)))

include hpos in
/-- A hub of the meeting value `b 2^h + s` traces the one rest start of its own index, when that
is one of the value's. -/
lemma mem_qTrace_value (hh : 2 ≤ h) {b t s c x5 : ℕ} (hb : b < B) (ht : t < 2 ^ h)
    (hs : s < 2 ^ h) (hc : c < 2 * h) (hcs : c < h ∨ s.testBit (c - h) = true) :
    x5 ∈ (graph h B).qTrace ((graph h B).liveAt pos (pos (6 * (b * 2 ^ h + t))))
      (6 * (b * 2 ^ h + t)) (6 * (b * 2 ^ h + s) + 3) (6 * (b * (2 * h) + c) + 4) ↔
    (h ≤ c ∨ t.testBit c = true) ∧ x5 = 6 * (b * (2 * h) + c) + 5 := by
  classical
  have hv : b * 2 ^ h + t < B * 2 ^ h := by
    have := radix_lt (b' := 0) ht (show b < B from hb)
    omega
  have hx : b * (2 * h) + c < B * (2 * h) := by
    have := radix_lt (b' := 0) hc (show b < B from hb)
    omega
  unfold ChainGraph.qTrace
  rw [Finset.mem_filter, mem_restStarts_value hpos hh hb ht, (graph h B).mem_rIn]
  constructor
  · rintro ⟨⟨c', hc', hcu, rfl⟩, -, hl, -⟩
    have hE := ((graph h B).mem_liveAt.mp hl).1
    have hd := decode (R := rel h B) hE
    have h4 : (6 * (b * (2 * h) + c) + 4) % 6 = 4 := by omega
    rw [h4] at hd
    obtain ⟨y, -, hh'⟩ := mem_rel4.mp hd.1
    have f1 : y = (6 * (b * (2 * h) + c) + 4) / 6 := congrArg Prod.fst hh'
    have f2 : y = (6 * (b * (2 * h) + c') + 5) / 6 := congrArg Prod.snd hh'
    have hcc : c' = c := by
      have := radix_inj hc' hc (show b * (2 * h) + c' = b * (2 * h) + c by omega)
      exact this.2
    subst hcc
    exact ⟨hcu, rfl⟩
  · rintro ⟨hcu, rfl⟩
    refine ⟨⟨c, hc, hcu, rfl⟩, mem_live_value hpos hv (t3 hb hs hc hcs) (Or.inr (by omega))
      (Or.inr (by omega)), ?_, thinOut4⟩
    have := t4 (h := h) (B := B) hx
    exact mem_live_value hpos hv this (Or.inr (by omega)) (Or.inr (by omega))

include hpos in
/-- At meeting value `b 2^h + s`, value `b 2^h + t`'s union is its content. -/
lemma qRefs_value (hh : 2 ≤ h) {b t s : ℕ} (hb : b < B) (ht : t < 2 ^ h) (hs : s < 2 ^ h) :
    (graph h B).qRefs ((graph h B).liveAt pos (pos (6 * (b * 2 ^ h + t))))
      (6 * (b * 2 ^ h + t)) (6 * (b * 2 ^ h + s) + 3) = content h b t s := by
  classical
  have hv : b * 2 ^ h + t < B * 2 ^ h := by
    have := radix_lt (b' := 0) ht (show b < B from hb)
    omega
  have htrace : ∀ {c : ℕ}, c < 2 * h → (c < h ∨ s.testBit (c - h) = true) →
      (graph h B).qTrace ((graph h B).liveAt pos (pos (6 * (b * 2 ^ h + t))))
        (6 * (b * 2 ^ h + t)) (6 * (b * 2 ^ h + s) + 3) (6 * (b * (2 * h) + c) + 4) =
      if h ≤ c ∨ t.testBit c = true then {6 * (b * (2 * h) + c) + 5} else ∅ := by
    intro c hc hcs
    ext x5
    rw [mem_qTrace_value hpos hh hb ht hs hc hcs]
    split_ifs with hd
    · rw [Finset.mem_singleton]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨hd, h1⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      exact fun h1 => absurd h1 hd
  have hinU : ∀ {c : ℕ}, c < 2 * h → ((c < h ∨ s.testBit (c - h) = true) ∧
      (h ≤ c ∨ t.testBit c = true) ↔ inU h t s c) := by
    intro c hc
    unfold inU
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · omega
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · by_cases hch : c < h
        · exact Or.inl ⟨hch, h2⟩
        · exact Or.inr ⟨by omega, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨Or.inr h2, Or.inl h1⟩
  ext p
  unfold ChainGraph.qRefs content
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hu, hfi, -, hne⟩ := Finset.mem_filter.mp hu
    have hl := ChainGraph.mem_succs.mp hu
    have hE := ((graph h B).mem_liveAt.mp hl).1
    have hd := decode (R := rel h B) hE
    have h3 : (6 * (b * 2 ^ h + s) + 3) % 6 = 3 := by omega
    have h3' : (6 * (b * 2 ^ h + s) + 3) / 6 = b * 2 ^ h + s := by omega
    rw [h3, h3'] at hd
    obtain ⟨b', s', c, ⟨⟨⟨-, hs'⟩, hc⟩, hcs⟩, hh'⟩ := mem_rel3.mp hd.1
    have f1 : b' * 2 ^ h + s' = b * 2 ^ h + s := congrArg Prod.fst hh'
    have f2 : b' * (2 * h) + c = u / 6 := congrArg Prod.snd hh'
    obtain ⟨rfl, rfl⟩ := radix_inj hs' hs f1
    have hu' : u = 6 * (b' * (2 * h) + c) + 4 := by have := hd.2; omega
    subst hu'
    rw [htrace hc hcs] at hne ⊢
    split_ifs at hne ⊢ with hdc
    · exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, (hinU hc).mp ⟨hcs, hdc⟩⟩, rfl⟩
    · exact absurd hne Finset.not_nonempty_empty
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc, hU⟩ := Finset.mem_filter.mp hc
    have hc' := Finset.mem_range.mp hc
    obtain ⟨hcs, hdc⟩ := (hinU hc').mpr hU
    have hl : (6 * (b * 2 ^ h + s) + 3, 6 * (b * (2 * h) + c) + 4) ∈
        (graph h B).liveAt pos (pos (6 * (b * 2 ^ h + t))) :=
      mem_live_value hpos hv (t3 hb hs hc' hcs) (Or.inr (by omega)) (Or.inr (by omega))
    have htr := htrace hc' hcs
    simp only [hdc, ↓reduceIte] at htr
    refine ⟨6 * (b * (2 * h) + c) + 4, Finset.mem_filter.mpr ⟨ChainGraph.mem_succs.mpr hl,
      fatIn3 hh hb hs hc' hcs, thinOut3 hs hc', ?_⟩, ?_⟩
    · rw [htr]
      exact Finset.singleton_nonempty _
    · rw [htr]

include hpos in
/-- At its turn value `b 2^h + t` makes, on its backward side, exactly the contents at its block's
meeting values. -/
lemma qContents_value (hh : 2 ≤ h) {b t : ℕ} (hb : b < B) (ht : t < 2 ^ h) :
    (graph h B).qContents pos (6 * (b * 2 ^ h + t)) =
      (range (2 ^ h)).image (fun s => content h b t s) := by
  classical
  have hv : b * 2 ^ h + t < B * 2 ^ h := by
    have := radix_lt (b' := 0) ht (show b < B from hb)
    omega
  unfold ChainGraph.qContents
  split_ifs with hc
  · ext c
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (mem_fwdMeet_value hpos hb ht).mp hz
      exact ⟨s, Finset.mem_range.mpr hs, (qRefs_value hpos hh hb ht hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      have hs' := Finset.mem_range.mp hs
      exact ⟨6 * (b * 2 ^ h + s) + 3, (mem_fwdMeet_value hpos hb ht).mpr ⟨s, hs', rfl⟩,
        qRefs_value hpos hh hb ht hs'⟩
  · exact (hc ⟨⟨(6 * (b * 2 ^ h + t), 6 * (2 * (b * 2 ^ h + t) + 0) + 1), Finset.mem_filter.mpr
      ⟨mem_live_value hpos hv (t0 hv (by norm_num)) (Or.inl rfl) (Or.inr (by omega)), rfl,
        fatOut0 hv (by norm_num)⟩⟩, ⟨6 * (b * (2 * h) + h) + 5, ChainGraph.mem_starts.mpr
      (mem_live_value hpos hv (t5 hb ht (by omega) (Or.inl (le_refl h))) (Or.inr (by omega))
        (Or.inl rfl))⟩⟩).elim

end ValueContents

section Count

/-- The number of the first `h` bits of `t` that are set. -/
def popc (h t : ℕ) : ℕ := ∑ c ∈ range h, if t.testBit c = true then 1 else 0

lemma popc_zero : popc h 0 = 0 := by
  simp [popc]

/-- A set below `2^h` has no bit `h`. -/
lemma popc_low {t : ℕ} (ht : t < 2 ^ h) : popc (h + 1) t = popc h t := by
  unfold popc
  rw [Finset.sum_range_succ, Nat.testBit_lt_two_pow ht]
  simp

/-- Adding `2^h` to a set below `2^h` sets bit `h` and keeps every bit below it. -/
lemma popc_high {t : ℕ} (ht : t < 2 ^ h) : popc (h + 1) (2 ^ h + t) = popc h t + 1 := by
  have h1 : (if (2 ^ h + t).testBit h = true then 1 else 0) = 1 := by
    simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ht]
  unfold popc
  rw [Finset.sum_range_succ, h1]
  congr 1
  refine Finset.sum_congr rfl (fun c hc => ?_)
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hc)]

/-- Each of the `n` bits is set in half the sets below `2^n`. -/
lemma two_mul_sum_popc (n : ℕ) : 2 * ∑ t ∈ range (2 ^ n), popc n t = n * 2 ^ n := by
  induction n with
  | zero => simp [popc]
  | succ k ih =>
    have e1 : ∑ t ∈ range (2 ^ k), popc (k + 1) t = ∑ t ∈ range (2 ^ k), popc k t :=
      Finset.sum_congr rfl (fun t ht => popc_low (Finset.mem_range.mp ht))
    have e3 : ∑ t ∈ range (2 ^ k), popc (k + 1) (2 ^ k + t) =
        ∑ t ∈ range (2 ^ k), (popc k t + 1) :=
      Finset.sum_congr rfl (fun t ht => popc_high (Finset.mem_range.mp ht))
    rw [pow_succ, mul_two, Finset.sum_range_add, e1, e3, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    linarith

/-- A nonzero set below `2^h` has a set bit below `h`. -/
lemma popc_pos {t : ℕ} (ht : t < 2 ^ h) (h0 : t ≠ 0) : 1 ≤ popc h t := by
  obtain ⟨c, hc⟩ := Nat.exists_testBit_of_ne_zero h0
  have hch : c < h := by
    by_contra hn
    have h2 := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hn)))
    rw [h2] at hc
    exact Bool.false_ne_true hc
  unfold popc
  calc 1 = (fun c => if t.testBit c = true then 1 else 0) c := (ite_eq_left hc).symm
    _ ≤ ∑ x ∈ range h, (fun c => if t.testBit c = true then 1 else 0) x :=
      Finset.single_le_sum (f := fun c => if t.testBit c = true then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hch)

/-- A union's entries are the set bits of its two sets. -/
lemma card_content (b t s : ℕ) : (content h b t s).card = popc h t + popc h s := by
  have hinj : Function.Injective (fun c : ℕ => (6 * (b * (2 * h) + c) + 4,
      ({6 * (b * (2 * h) + c) + 5} : Finset ℕ))) := by
    intro c c' he
    have h1 := (Prod.mk.inj he).1
    omega
  unfold content popc
  rw [Finset.card_image_of_injective _ hinj, Finset.card_filter, two_mul, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl (fun c hc => ?_)
    have hc' := Finset.mem_range.mp hc
    have hiff : inU h t s c ↔ t.testBit c = true := by
      unfold inU
      constructor
      · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
        · exact h1
        · omega
      · exact fun h1 => Or.inl ⟨hc', h1⟩
    exact ite_cond_congr (propext hiff)
  · refine Finset.sum_congr rfl (fun c hc => ?_)
    have hc' := Finset.mem_range.mp hc
    have hiff : inU h t s (h + c) ↔ s.testBit c = true := by
      unfold inU
      rw [Nat.add_sub_cancel_left]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
        · omega
        · exact h1
      · exact fun h1 => Or.inr ⟨by omega, h1⟩
    exact ite_cond_congr (propext hiff)

/-- The union of two empty sets is empty. -/
lemma content_zero (b : ℕ) : content h b 0 0 = ∅ := by
  rw [← Finset.card_eq_zero, card_content, popc_zero]

/-- A set bit in either set makes the union nonempty. -/
lemma content_nonempty {b t s : ℕ} (ht : t < 2 ^ h) (hs : s < 2 ^ h) (hts : t ≠ 0 ∨ s ≠ 0) :
    (content h b t s).Nonempty := by
  rw [← Finset.card_pos, card_content]
  rcases hts with h0 | h0
  · have := popc_pos ht h0
    omega
  · have := popc_pos hs h0
    omega

/-- A nonempty union names its block and its two sets. -/
lemma content_inj {b t s b' t' s' : ℕ} (ht : t < 2 ^ h) (hs : s < 2 ^ h) (ht' : t' < 2 ^ h)
    (hs' : s' < 2 ^ h) (hne : (content h b t s).Nonempty)
    (he : content h b t s = content h b' t' s') : b = b' ∧ t = t' ∧ s = s' := by
  have key : ∀ (b₀ t₀ s₀ : ℕ) {c : ℕ}, c < 2 * h →
      ((6 * (b₀ * (2 * h) + c) + 4, ({6 * (b₀ * (2 * h) + c) + 5} : Finset ℕ)) ∈
        content h b₀ t₀ s₀ ↔ inU h t₀ s₀ c) := by
    intro b₀ t₀ s₀ c hc
    unfold content
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c'', hc'', he''⟩
      have h1 := (Prod.mk.inj he'').1
      have hcc : c'' = c := by omega
      subst hcc
      exact (Finset.mem_filter.mp hc'').2
    · intro hU
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hU⟩, rfl⟩
  have hb : b = b' := by
    obtain ⟨p, hp⟩ := hne
    have hp' : p ∈ content h b' t' s' := he ▸ hp
    unfold content at hp hp'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨c', hc', he'⟩ := Finset.mem_image.mp hp'
    have hc1 := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hc1' := Finset.mem_range.mp (Finset.mem_filter.mp hc').1
    have f1 : b' * (2 * h) + c' = b * (2 * h) + c := by
      have h1 := (Prod.mk.inj he').1
      omega
    exact (radix_inj hc1' hc1 f1).1.symm
  subst hb
  have hU : ∀ c < 2 * h, inU h t s c ↔ inU h t' s' c := by
    intro c hc
    rw [← key b t s hc, ← key b t' s' hc, he]
  have htt : t = t' := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < h
    · have h1 := hU i (by omega)
      unfold inU at h1
      refine Bool.eq_iff_iff.mpr ⟨fun h2 => ?_, fun h2 => ?_⟩
      · rcases h1.mp (Or.inl ⟨hi, h2⟩) with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact h3
        · omega
      · rcases h1.mpr (Or.inl ⟨hi, h2⟩) with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact h3
        · omega
    · have hle : 2 ^ h ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ht hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ht' hle)]
  have hss : s = s' := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < h
    · have h1 := hU (h + i) (by omega)
      unfold inU at h1
      rw [Nat.add_sub_cancel_left] at h1
      refine Bool.eq_iff_iff.mpr ⟨fun h2 => ?_, fun h2 => ?_⟩
      · rcases h1.mp (Or.inr ⟨by omega, h2⟩) with ⟨h3, -⟩ | ⟨-, h3⟩
        · omega
        · exact h3
      · rcases h1.mpr (Or.inr ⟨by omega, h2⟩) with ⟨h3, -⟩ | ⟨-, h3⟩
        · omega
        · exact h3
    · have hle : 2 ^ h ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hs' hle)]
  exact ⟨rfl, htt, hss⟩

/-- Summed over the pairs of sets below `2^h`, the entries beyond the first come to
`4^h (h - 1) + 1`. -/
lemma sum_pairs (hh : 1 ≤ h) :
    ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s - 1) =
      4 ^ h * (h - 1) + 1 := by
  have hS := two_mul_sum_popc h
  have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := mul_pow 2 2 h
  have hterm : ∀ t ∈ range (2 ^ h), ∀ s ∈ range (2 ^ h),
      popc h t + popc h s - 1 + 1 =
        popc h t + popc h s + (if t = 0 then 1 else 0) * (if s = 0 then 1 else 0) := by
    intro t ht s hs
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp [popc_zero]
      · have := popc_pos (Finset.mem_range.mp hs) (by omega)
        rw [ite_eq_right (by omega : ¬ s = 0), mul_zero, add_zero]
        omega
    · have := popc_pos (Finset.mem_range.mp ht) (by omega)
      rw [ite_eq_right (by omega : ¬ t = 0), zero_mul, add_zero]
      omega
  have hd : ∑ t ∈ range (2 ^ h), (if t = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq' (range (2 ^ h)) 0 (fun _ => 1)]
    exact ite_eq_left (Finset.mem_range.mpr (Nat.two_pow_pos h))
  have hsum1 : ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s) =
      h * 4 ^ h := by
    have e : ∀ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s) =
        2 ^ h * popc h t + ∑ s ∈ range (2 ^ h), popc h s := by
      intro t _
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.mul_sum, h4]
    have hm : 2 ^ h * (2 * ∑ t ∈ range (2 ^ h), popc h t) = 2 ^ h * (h * 2 ^ h) := by
      rw [hS]
    linarith
  have hsum2 : ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h),
      (if t = 0 then 1 else 0) * (if s = 0 then 1 else 0) = 1 := by
    rw [← Finset.sum_mul_sum, hd, one_mul]
  have hplus : ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s - 1) + 4 ^ h =
      h * 4 ^ h + 1 := by
    calc ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s - 1) + 4 ^ h
        = ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s - 1 + 1) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            mul_one, h4]
      _ = ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s +
            (if t = 0 then 1 else 0) * (if s = 0 then 1 else 0)) :=
          Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun s hs => hterm t ht s hs))
      _ = ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s) +
            ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h),
              (if t = 0 then 1 else 0) * (if s = 0 then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun t _ => Finset.sum_add_distrib)
      _ = h * 4 ^ h + 1 := by rw [hsum1, hsum2]
  have e : 4 ^ h * (h - 1) + 4 ^ h = h * 4 ^ h := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  omega

/-- The triples of a block, a set of the first `h` chains and a set of the second. -/
def triples (h B : ℕ) : Finset ((ℕ × ℕ) × ℕ) := (range B ×ˢ range (2 ^ h)) ×ˢ range (2 ^ h)

lemma mem_triples {b t s : ℕ} :
    ((b, t), s) ∈ triples h B ↔ (b < B ∧ t < 2 ^ h) ∧ s < 2 ^ h := by
  simp only [triples, Finset.mem_product, Finset.mem_range]

/-- The triples with a set bit in either set: those whose unions are not empty. -/
def triplesNZ (h B : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (triples h B).filter (fun x => x.1.2 ≠ 0 ∨ x.2 ≠ 0)

/-- The unions of all the triples, tagged with the backward side. -/
def kset (h B : ℕ) : Finset (Bool × Finset (ℕ × Finset ℕ)) :=
  (triples h B).image (fun x => (true, content h x.1.1 x.1.2 x.2))

/-- The entries beyond the first, summed over the triples' unions: `4^h (h - 1) + 1` for each
block. -/
lemma sum_kset (hh : 1 ≤ h) : ∑ x ∈ kset h B, (x.2.card - 1) = B * (4 ^ h * (h - 1) + 1) := by
  classical
  have hsub : (triplesNZ h B).image (fun x => (true, content h x.1.1 x.1.2 x.2)) ⊆ kset h B :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hzero : ∀ x ∈ kset h B,
      x ∉ (triplesNZ h B).image (fun x => (true, content h x.1.1 x.1.2 x.2)) →
      x.2.card - 1 = 0 := by
    intro x hx hn
    unfold kset at hx
    obtain ⟨⟨⟨b, t⟩, s⟩, hy, rfl⟩ := Finset.mem_image.mp hx
    have h0 : t = 0 ∧ s = 0 := by
      by_contra hc
      refine hn (Finset.mem_image.mpr ⟨((b, t), s), ?_, rfl⟩)
      unfold triplesNZ
      exact Finset.mem_filter.mpr ⟨hy, by change t ≠ 0 ∨ s ≠ 0; omega⟩
    obtain ⟨rfl, rfl⟩ := h0
    simp [content_zero]
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => (true, content h x.1.1 x.1.2 x.2))
      (triplesNZ h B) := by
    rintro ⟨⟨b, t⟩, s⟩ hx ⟨⟨b', t'⟩, s'⟩ hy he
    rw [Finset.mem_coe, triplesNZ, Finset.mem_filter, mem_triples] at hx hy
    obtain ⟨⟨⟨-, ht⟩, hs⟩, hx0⟩ := hx
    obtain ⟨⟨⟨-, ht'⟩, hs'⟩, -⟩ := hy
    have hc : content h b t s = content h b' t' s' := congrArg Prod.snd he
    obtain ⟨rfl, rfl, rfl⟩ := content_inj ht hs ht' hs' (content_nonempty ht hs hx0) hc
    rfl
  have e1 : ∀ x ∈ triplesNZ h B,
      ((true, content h x.1.1 x.1.2 x.2) : Bool × Finset (ℕ × Finset ℕ)).2.card - 1 =
        popc h x.1.2 + popc h x.2 - 1 := fun x _ => by simp only [card_content]
  have hfil : ∑ x ∈ triplesNZ h B, (popc h x.1.2 + popc h x.2 - 1) =
      ∑ x ∈ triples h B, (popc h x.1.2 + popc h x.2 - 1) := by
    unfold triplesNZ
    apply Finset.sum_filter_of_ne
    intro x _ hx
    by_cases h1 : x.1.2 = 0
    · by_cases h2 : x.2 = 0
      · rw [h1, h2, popc_zero] at hx
        exact absurd rfl hx
      · exact Or.inr h2
    · exact Or.inl h1
  have hprod : ∑ x ∈ triples h B, (popc h x.1.2 + popc h x.2 - 1) =
      B * ∑ t ∈ range (2 ^ h), ∑ s ∈ range (2 ^ h), (popc h t + popc h s - 1) := by
    unfold triples
    simp only [Finset.sum_product, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj, Finset.sum_congr rfl e1, hfil,
    hprod, sum_pairs hh]

/-- The padding alone puts `B 2^h (3 2^h + 1)` tuples in the graph. -/
lemma card_N_ge : B * 2 ^ h * pad h ≤ (graph h B).E.card := by
  classical
  have hinj : Function.Injective
      (fun x : ℕ × ℕ => (6 * x.1, 6 * (base1 h B + x.1 * pad h + x.2) + 1)) := by
    rintro ⟨v, p⟩ ⟨v', p'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have hv : v = v' := by omega
    subst hv
    have hp : p = p' := by omega
    rw [hp]
  have hsub : (range (B * 2 ^ h) ×ˢ range (pad h)).image
      (fun x : ℕ × ℕ => (6 * x.1, 6 * (base1 h B + x.1 * pad h + x.2) + 1)) ⊆
        (graph h B).E := by
    intro e he
    obtain ⟨⟨v, p⟩, hvp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hv, hp⟩ := Finset.mem_product.mp hvp
    exact t0p (Finset.mem_range.mp hv) (Finset.mem_range.mp hp)
  have h1 := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range,
    Finset.card_range] at h1

end Count

section Key

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph h B).deg v ≤ (graph h B).deg u)

include hpos in
/-- The content key is the entries beyond the first summed over the triples' unions: every other
union the construction makes is empty. -/
lemma contentKey_eq_kset (hh : 2 ≤ h) :
    (graph h B).contentKey pos = ∑ x ∈ kset h B, (x.2.card - 1) := by
  classical
  unfold ChainGraph.contentKey
  symm
  apply Finset.sum_subset
  · intro x hx
    unfold kset at hx
    obtain ⟨⟨⟨b, t⟩, s⟩, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨hb, ht⟩, hs⟩ := mem_triples.mp hy
    have hv : b * 2 ^ h + t < B * 2 ^ h := by
      have := radix_lt (b' := 0) ht (show b < B from hb)
      omega
    have h1 : 6 * (b * 2 ^ h + t) ∈ (graph h B).support := by
      unfold ChainGraph.support
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, t0 hv (by norm_num : 0 < 2), rfl⟩)
    have h2 : content h b t s ∈ (graph h B).qContents pos (6 * (b * 2 ^ h + t)) := by
      rw [qContents_value hpos hh hb ht]
      exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    unfold ChainGraph.qAll
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, h1, Finset.mem_image.mpr ⟨_, h2, rfl⟩⟩)
  · intro x hx hn
    unfold ChainGraph.qAll at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
      by_cases hvo : v % 6 ≠ 0 ∨ B * 2 ^ h ≤ v / 6
      · simp [qContents_other hvo c hc]
      · exfalso
        have h0 : v % 6 = 0 := by omega
        have hlt : v / 6 < B * 2 ^ h := by omega
        have hb : v / 6 / 2 ^ h < B := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr hlt
        have ht : v / 6 % 2 ^ h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
        have hveq : v = 6 * (v / 6 / 2 ^ h * 2 ^ h + v / 6 % 2 ^ h) := by
          have e1 := Nat.div_add_mod (v / 6) (2 ^ h)
          have e2 := Nat.div_add_mod v 6
          rw [mul_comm] at e1
          omega
        rw [hveq, qContents_value hpos hh hb ht] at hc
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
        unfold kset at hn
        exact hn (Finset.mem_image.mpr ⟨((v / 6 / 2 ^ h, v / 6 % 2 ^ h), s),
          mem_triples.mpr ⟨⟨hb, ht⟩, Finset.mem_range.mp hs⟩, rfl⟩)
    · obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
      simp [qContentsF_empty (by omega : 1 ≤ h) c hc]

include hpos in
/-- The subset construction's content key: `4^h (h - 1) + 1` for each block, at every order of
turns that takes values of higher degree first. -/
theorem contentKey_eq (hh : 2 ≤ h) :
    (graph h B).contentKey pos = B * (4 ^ h * (h - 1) + 1) := by
  rw [contentKey_eq_kset hpos hh, sum_kset (by omega)]

include hpos in
/-- The padding puts more than `3 4^h` tuples in each block, so the content key stays at most
`(h - 1) N / 3` plus one for each block. -/
theorem contentKey_le (hh : 2 ≤ h) :
    3 * (graph h B).contentKey pos ≤ (h - 1) * (graph h B).E.card + 3 * B := by
  rw [contentKey_eq hpos hh]
  have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := mul_pow 2 2 h
  have hN : 3 * (B * 4 ^ h) ≤ (graph h B).E.card :=
    calc 3 * (B * 4 ^ h) ≤ 3 * (B * 4 ^ h) + B * 2 ^ h := Nat.le_add_right _ _
      _ = B * 2 ^ h * pad h := by unfold pad; rw [h4]; ring
      _ ≤ (graph h B).E.card := card_N_ge
  calc 3 * (B * (4 ^ h * (h - 1) + 1)) = (h - 1) * (3 * (B * 4 ^ h)) + 3 * B := by ring
    _ ≤ (h - 1) * (graph h B).E.card + 3 * B :=
      Nat.add_le_add_right (Nat.mul_le_mul (le_refl _) hN) _

end Key

end SubsetKey

end BaseMonoidLattice
