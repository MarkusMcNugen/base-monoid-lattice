/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LowPass
public import BaseMonoidLattice.ClosedWalker

/-!
# R16: the two-phase value's fat-thin phase is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R16, on the shift lattice of
`tools/multi_base/multi_base_hexagon_probe.py` (`shift_lattice(w, n)`, its holders padded by one
run of private first steps), with its chain cover stated directly in `w + 1` chains, the padding
runs in a chain of their own, and `s` meeting values per base and chain. Holder `i < n` steps, in
chain `b < w`, to the two first steps of block `i + b`; block `k` joins the hubs `k + c w`, chain
`c`; hub `m` holds, in chain `c`, the `s` meeting values of base `m + c w^2`; base `β` joins the
value `β + c w` of the fourth domain in chain `c`; that value `q` joins the rest starts
`q / w + e w`, chain `e`; and rest start `i / w + w^2 + a` feeds holder `i` in chain `a`. The
padding lifts every holder's degree past every other value's, so the fat pass takes the holders
first, and its high wedge makes each holder mixed.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ShiftLattice

open SixDomains

/-- The blocks, each of two first steps. -/
def nb (w n : ℕ) : ℕ := n + w

/-- The hubs. -/
def nh (w n : ℕ) : ℕ := nb w n + w * w

/-- The bases, each of `s` meeting values. -/
def nz (w n : ℕ) : ℕ := nh w n + w * w * w

/-- The values of the fourth domain. -/
def nq (w n : ℕ) : ℕ := nz w n + w * w

/-- A degree no value outside the holders' domain exceeds. -/
def top (w s : ℕ) : ℕ := w * s + 2 * (w * w) + 2 * w

/-- A holder's padding run. -/
def pad (w s : ℕ) : ℕ := top w s + 1

/-- Relation `i` of the shift lattice. -/
def rel (w n s : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range n ×ˢ range w) ×ˢ range 2).image
        (fun x => (x.1.1, 2 * (x.1.1 + x.1.2) + x.2)) ∪
      (range n ×ˢ range (pad w s)).image (fun x => (x.1, 2 * nb w n + x.1 * pad w s + x.2))
  | 1 => ((range (nb w n) ×ˢ range 2) ×ˢ range w).image
      (fun x => (2 * x.1.1 + x.1.2, x.1.1 + x.2 * w))
  | 2 => ((range (nh w n) ×ˢ range w) ×ˢ range s).image
      (fun x => (x.1.1, (x.1.1 + x.1.2 * (w * w)) * s + x.2))
  | 3 => ((range (nz w n) ×ˢ range s) ×ˢ range w).image
      (fun x => (x.1.1 * s + x.1.2, x.1.1 + x.2 * w))
  | 4 => (range (nq w n) ×ˢ range w).image (fun x => (x.1, x.1 / w + x.2 * w))
  | 5 => (range n ×ˢ range w).image (fun x => (x.1 / w + w * w + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 0 ↔
    (∃ i b e, ((i < n ∧ b < w) ∧ e < 2) ∧ (i, 2 * (i + b) + e) = t) ∨
    (∃ i p, (i < n ∧ p < pad w s) ∧ (i, 2 * nb w n + i * pad w s + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 1 ↔
    ∃ k e c, ((k < nb w n ∧ e < 2) ∧ c < w) ∧ (2 * k + e, k + c * w) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 2 ↔
    ∃ m c u, ((m < nh w n ∧ c < w) ∧ u < s) ∧ (m, (m + c * (w * w)) * s + u) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 3 ↔
    ∃ β u c, ((β < nz w n ∧ u < s) ∧ c < w) ∧ (β * s + u, β + c * w) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 4 ↔
    ∃ q e, (q < nq w n ∧ e < w) ∧ (q, q / w + e * w) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 5 ↔
    ∃ i a, (i < n ∧ a < w) ∧ (i / w + w * w + a, i) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

/-- The chains: a first step by its block's offset `b`, the padding in chain `w`, then the hub
chain `c`, the base chain `c`, the fourth domain's chain `c`, the rest-start chain `e` and the
holder's in-chain `a`. -/
def ch (w n s : ℕ) : ℕ → ℕ × ℕ → Fin (w + 1)
  | 0, t => if t.2 < 2 * nb w n then ClosedWalker.fin (w + 1) (t.2 / 2 - t.1)
      else ClosedWalker.fin (w + 1) w
  | 1, t => ClosedWalker.fin (w + 1) ((t.2 - t.1 / 2) / w)
  | 2, t => ClosedWalker.fin (w + 1) ((t.2 / s - t.1) / (w * w))
  | 3, t => ClosedWalker.fin (w + 1) ((t.2 - t.1 / s) / w)
  | 4, t => ClosedWalker.fin (w + 1) ((t.2 - t.1 / w) / w)
  | 5, t => ClosedWalker.fin (w + 1) (t.1 - t.2 / w - w * w)
  | _, _ => ClosedWalker.fin (w + 1) 0

lemma ch0 {w n s i b e : ℕ} (hi : i < n) (hb : b < w) (he : e < 2) :
    ch w n s 0 (i, 2 * (i + b) + e) = ClosedWalker.fin (w + 1) b := by
  have h1 : 2 * (i + b) + e < 2 * nb w n := by unfold nb; omega
  simp only [ch, h1, ↓reduceIte]
  congr 1
  omega

lemma ch0_pad {w n s i p : ℕ} :
    ch w n s 0 (i, 2 * nb w n + i * pad w s + p) = ClosedWalker.fin (w + 1) w := by
  have h1 : ¬ (2 * nb w n + i * pad w s + p < 2 * nb w n) := by omega
  simp only [ch, h1, ↓reduceIte]

lemma ch1 {w n s k e c : ℕ} (he : e < 2) (hc : c < w) :
    ch w n s 1 (2 * k + e, k + c * w) = ClosedWalker.fin (w + 1) c := by
  simp only [ch]
  congr 1
  have h1 : (2 * k + e) / 2 = k := by omega
  rw [h1, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega : 0 < w)]

lemma ch2 {w n s m c u : ℕ} (hc : c < w) (hu : u < s) :
    ch w n s 2 (m, (m + c * (w * w)) * s + u) = ClosedWalker.fin (w + 1) c := by
  simp only [ch]
  congr 1
  rw [radix_div hu, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel _ (Nat.mul_pos (by omega : 0 < w) (by omega : 0 < w))]

lemma ch3 {w n s β u c : ℕ} (hu : u < s) (hc : c < w) :
    ch w n s 3 (β * s + u, β + c * w) = ClosedWalker.fin (w + 1) c := by
  simp only [ch]
  congr 1
  rw [radix_div hu, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega : 0 < w)]

lemma ch4 {w n s q e : ℕ} (he : e < w) :
    ch w n s 4 (q, q / w + e * w) = ClosedWalker.fin (w + 1) e := by
  simp only [ch]
  congr 1
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega : 0 < w)]

lemma ch5 {w n s i a : ℕ} :
    ch w n s 5 (i / w + w * w + a, i) = ClosedWalker.fin (w + 1) a := by
  simp only [ch]
  congr 1
  omega

lemma ch_chain (w n s : ℕ) :
    ∀ i < 6, ∀ t ∈ rel w n s i, ∀ t' ∈ rel w n s i, ch w n s i t = ch w n s i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨a, b, e, ⟨⟨ha, hb⟩, he⟩, rfl⟩ | ⟨a, p, ⟨ha, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨a', b', e', ⟨⟨ha', hb'⟩, he'⟩, rfl⟩ | ⟨a', p', ⟨ha', hp'⟩, rfl⟩
    · rw [ch0 ha hb he, ch0 ha' hb' he'] at h
      have hbb := ClosedWalker.fin_inj (by omega) (by omega) h
      subst hbb
      dsimp only
      omega
    · rw [ch0 ha hb he, ch0_pad] at h
      have hbb := ClosedWalker.fin_inj (by omega) (by omega) h
      omega
    · rw [ch0_pad, ch0 ha' hb' he'] at h
      have hbb := ClosedWalker.fin_inj (by omega) (by omega) h
      omega
    · dsimp only
      rcases lt_trichotomy a a' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, by have := radix_lt (b' := p') hp h1; omega⟩
      · omega
      · exact Or.inr ⟨h1.le, by have := radix_lt (b' := p) hp' h1; omega⟩
  · obtain ⟨k, e, c, ⟨⟨-, he⟩, hc⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨k', e', c', ⟨⟨-, he'⟩, hc'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch1 he hc, ch1 he' hc'] at h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hcc
    dsimp only
    omega
  · obtain ⟨m, c, u, ⟨⟨-, hc⟩, hu⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨m', c', u', ⟨⟨-, hc'⟩, hu'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch2 hc hu, ch2 hc' hu'] at h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hcc
    dsimp only
    rcases lt_trichotomy m m' with h1 | rfl | h1
    · have h2 : m + c * (w * w) < m' + c * (w * w) := by omega
      exact Or.inl ⟨h1.le, (radix_lt (b' := u') hu h2).le⟩
    · omega
    · have h2 : m' + c * (w * w) < m + c * (w * w) := by omega
      exact Or.inr ⟨h1.le, (radix_lt (b' := u) hu' h2).le⟩
  · obtain ⟨β, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨β', u', c', ⟨⟨-, hu'⟩, hc'⟩, rfl⟩ := mem_rel3.mp ht'
    rw [ch3 hu hc, ch3 hu' hc'] at h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hcc
    dsimp only
    rcases lt_trichotomy β β' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, by omega⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, by omega⟩
  · obtain ⟨q, e, ⟨-, he⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨q', e', ⟨-, he'⟩, rfl⟩ := mem_rel4.mp ht'
    rw [ch4 he, ch4 he'] at h
    have hee := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hee
    dsimp only
    rcases le_total q q' with h1 | h1
    · have h2 : q / w ≤ q' / w := Nat.div_le_div_right h1
      exact Or.inl ⟨h1, by omega⟩
    · have h2 : q' / w ≤ q / w := Nat.div_le_div_right h1
      exact Or.inr ⟨h1, by omega⟩
  · obtain ⟨j, a, ⟨-, ha⟩, rfl⟩ := mem_rel5.mp ht
    obtain ⟨j', a', ⟨-, ha'⟩, rfl⟩ := mem_rel5.mp ht'
    rw [ch5, ch5] at h
    have haa := ClosedWalker.fin_inj (by omega) (by omega) h
    subst haa
    dsimp only
    rcases le_total j j' with h1 | h1
    · have h2 : j / w ≤ j' / w := Nat.div_le_div_right h1
      exact Or.inl ⟨by omega, h1⟩
    · have h2 : j' / w ≤ j / w := Nat.div_le_div_right h1
      exact Or.inr ⟨by omega, h1⟩

/-- The shift lattice as a chain graph with `w + 1` chains. -/
abbrev graph (w n s : ℕ) : ChainGraph ℕ ℕ (w + 1) :=
  SixDomains.graph (ch w n s) (ch_chain w n s)

variable {w n s : ℕ}

lemma t0 {i b e : ℕ} (hi : i < n) (hb : b < w) (he : e < 2) :
    (6 * i, 6 * (2 * (i + b) + e) + 1) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 0) (a := i) (b := 2 * (i + b) + e) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨i, b, e, ⟨⟨hi, hb⟩, he⟩, rfl⟩))

lemma t0p {i p : ℕ} (hi : i < n) (hp : p < pad w s) :
    (6 * i, 6 * (2 * nb w n + i * pad w s + p) + 1) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 0) (a := i) (b := 2 * nb w n + i * pad w s + p)
    (by norm_num) (mem_rel0.mpr (Or.inr ⟨i, p, ⟨hi, hp⟩, rfl⟩))

lemma t1 {k e c : ℕ} (hk : k < nb w n) (he : e < 2) (hc : c < w) :
    (6 * (2 * k + e) + 1, 6 * (k + c * w) + 2) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 1) (a := 2 * k + e) (b := k + c * w) (by norm_num)
    (mem_rel1.mpr ⟨k, e, c, ⟨⟨hk, he⟩, hc⟩, rfl⟩)

lemma t2 {m c u : ℕ} (hm : m < nh w n) (hc : c < w) (hu : u < s) :
    (6 * m + 2, 6 * ((m + c * (w * w)) * s + u) + 3) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 2) (a := m) (b := (m + c * (w * w)) * s + u)
    (by norm_num) (mem_rel2.mpr ⟨m, c, u, ⟨⟨hm, hc⟩, hu⟩, rfl⟩)

lemma t3 {β u c : ℕ} (hβ : β < nz w n) (hu : u < s) (hc : c < w) :
    (6 * (β * s + u) + 3, 6 * (β + c * w) + 4) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 3) (a := β * s + u) (b := β + c * w)
    (by norm_num) (mem_rel3.mpr ⟨β, u, c, ⟨⟨hβ, hu⟩, hc⟩, rfl⟩)

lemma t4 {q e : ℕ} (hq : q < nq w n) (he : e < w) :
    (6 * q + 4, 6 * (q / w + e * w) + 5) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 4) (a := q) (b := q / w + e * w) (by norm_num)
    (mem_rel4.mpr ⟨q, e, ⟨hq, he⟩, rfl⟩)

lemma t5 {i a : ℕ} (hi : i < n) (ha : a < w) :
    (6 * (i / w + w * w + a) + 5, 6 * i) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 5) (a := i / w + w * w + a) (b := i)
    (by norm_num) (mem_rel5.mpr ⟨i, a, ⟨hi, ha⟩, rfl⟩)

lemma k0 {i b e : ℕ} (hi : i < n) (hb : b < w) (he : e < 2) :
    (graph w n s).chainOf (6 * i, 6 * (2 * (i + b) + e) + 1) = ClosedWalker.fin (w + 1) b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h2 : 6 * i / 6 = i := by omega
  have h3 : (6 * (2 * (i + b) + e) + 1) / 6 = 2 * (i + b) + e := by omega
  simp only [h1, h2, h3]
  exact ch0 hi hb he

lemma k5 {i a : ℕ} :
    (graph w n s).chainOf (6 * (i / w + w * w + a) + 5, 6 * i) = ClosedWalker.fin (w + 1) a := by
  rw [chainOf_eq]
  have h1 : (6 * (i / w + w * w + a) + 5) % 6 = 5 := by omega
  have h2 : (6 * (i / w + w * w + a) + 5) / 6 = i / w + w * w + a := by omega
  have h3 : 6 * i / 6 = i := by omega
  simp only [h1, h2, h3]
  exact ch5

section Degrees

lemma out1 (y : ℕ) : ((rel w n s 1).filter (fun t => t.1 = y)).card ≤ w := by
  have hsub : (rel w n s 1).filter (fun t => t.1 = y) ⊆
      (range w).image (fun c => (y, y / 2 + c * w)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨k, e, c, ⟨⟨-, he⟩, hc⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, Prod.ext rfl (by dsimp only; omega)⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

lemma in1 (y : ℕ) : ((rel w n s 0).filter (fun t => t.2 = y)).card ≤ w + 1 := by
  have hsub : (rel w n s 0).filter (fun t => t.2 = y) ⊆
      (range w).image (fun b => (y / 2 - b, y)) ∪ {((y - 2 * nb w n) / pad w s, y)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨i, b, e, ⟨⟨-, hb⟩, he⟩, rfl⟩ | ⟨i, p, ⟨-, hp⟩, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨b, Finset.mem_range.mpr hb, Prod.ext (by dsimp only; omega) rfl⟩)
    · dsimp only at h1
      subst h1
      refine Finset.mem_union_right _ (Finset.mem_singleton.mpr (Prod.ext ?_ rfl))
      dsimp only
      have h2 : 2 * nb w n + i * pad w s + p - 2 * nb w n = i * pad w s + p := by omega
      rw [h2, radix_div hp]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((range w).image (fun b => (y / 2 - b, y)))
    {((y - 2 * nb w n) / pad w s, y)}
  have h3 : ((range w).image (fun b => (y / 2 - b, y))).card ≤ w :=
    Finset.card_image_le.trans (Finset.card_range w).le
  rw [Finset.card_singleton] at h2
  omega

lemma out2 (m : ℕ) : ((rel w n s 2).filter (fun t => t.1 = m)).card ≤ w * s := by
  have hsub : (rel w n s 2).filter (fun t => t.1 = m) ⊆
      (range w ×ˢ range s).image (fun x => (m, (m + x.1 * (w * w)) * s + x.2)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨m', c, u, ⟨⟨-, hc⟩, hu⟩, rfl⟩ := mem_rel2.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨(c, u), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr hu⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range s).card := Finset.card_image_le
    _ = w * s := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma in2 (m : ℕ) : ((rel w n s 1).filter (fun t => t.2 = m)).card ≤ 2 * w := by
  have hsub : (rel w n s 1).filter (fun t => t.2 = m) ⊆
      (range w ×ˢ range 2).image (fun x => (2 * (m - x.1 * w) + x.2, m)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨k, e, c, ⟨⟨-, he⟩, hc⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨(c, e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr he⟩, Prod.ext (by dsimp only; omega) rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range 2).card := Finset.card_image_le
    _ = 2 * w := by rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]

lemma out3 (z : ℕ) : ((rel w n s 3).filter (fun t => t.1 = z)).card ≤ w := by
  have hsub : (rel w n s 3).filter (fun t => t.1 = z) ⊆
      (range w).image (fun c => (z, z / s + c * w)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨β, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩
    rw [radix_div hu]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

lemma in3 (z : ℕ) : ((rel w n s 2).filter (fun t => t.2 = z)).card ≤ w := by
  have hsub : (rel w n s 2).filter (fun t => t.2 = z) ⊆
      (range w).image (fun c => (z / s - c * (w * w), z)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨m, c, u, ⟨⟨-, hc⟩, hu⟩, rfl⟩ := mem_rel2.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩
    rw [radix_div hu, Nat.add_sub_cancel]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

lemma out4 (q : ℕ) : ((rel w n s 4).filter (fun t => t.1 = q)).card ≤ w := by
  have hsub : (rel w n s 4).filter (fun t => t.1 = q) ⊆
      (range w).image (fun e => (q, q / w + e * w)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨q', e, ⟨-, he⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

lemma in4 (q : ℕ) : ((rel w n s 3).filter (fun t => t.2 = q)).card ≤ w * s := by
  have hsub : (rel w n s 3).filter (fun t => t.2 = q) ⊆
      (range w ×ˢ range s).image (fun x => ((q - x.1 * w) * s + x.2, q)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨β, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨(c, u), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr hu⟩, ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range s).card := Finset.card_image_le
    _ = w * s := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma out5 (k : ℕ) : ((rel w n s 5).filter (fun t => t.1 = k)).card ≤ w * w := by
  have hsub : (rel w n s 5).filter (fun t => t.1 = k) ⊆
      (range w ×ˢ range w).image (fun x => (k, (k - w * w - x.1) * w + x.2)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, a, ⟨-, ha⟩, rfl⟩ := mem_rel5.mp ht
    dsimp only at h1
    subst h1
    have hw : 0 < w := by omega
    refine Finset.mem_image.mpr ⟨(a, j % w), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr (Nat.mod_lt _ hw)⟩, ?_⟩
    dsimp only
    have h2 : j / w + w * w + a - w * w - a = j / w := by
      generalize j / w = x
      omega
    rw [h2, Nat.div_add_mod']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range w).card := Finset.card_image_le
    _ = w * w := by rw [Finset.card_product, Finset.card_range]

lemma in5 (k : ℕ) : ((rel w n s 4).filter (fun t => t.2 = k)).card ≤ w * w := by
  have hsub : (rel w n s 4).filter (fun t => t.2 = k) ⊆
      (range w ×ˢ range w).image (fun x => ((k - x.1 * w) * w + x.2, k)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨q, e, ⟨-, he⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    have hw : 0 < w := by omega
    refine Finset.mem_image.mpr ⟨(e, q % w), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr he, Finset.mem_range.mpr (Nat.mod_lt _ hw)⟩, ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel, Nat.div_add_mod']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range w).card := Finset.card_image_le
    _ = w * w := by rw [Finset.card_product, Finset.card_range]

/-- Every value outside the holders' domain has degree at most `top`. -/
lemma deg_le (hw : 0 < w) {v : ℕ} (hv : v % 6 ≠ 0) : (graph w n s).deg v ≤ top w s := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  have hww : w ≤ w * w := Nat.le_mul_self w
  unfold top
  rcases h6 with h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have h1 := out1 (w := w) (n := n) (s := s) (v / 6)
    have h2 := in1 (w := w) (n := n) (s := s) (v / 6)
    omega
  · have h1 := out2 (w := w) (n := n) (s := s) (v / 6)
    have h2 := in2 (w := w) (n := n) (s := s) (v / 6)
    omega
  · have h1 := out3 (w := w) (n := n) (s := s) (v / 6)
    have h2 := in3 (w := w) (n := n) (s := s) (v / 6)
    omega
  · have h1 := out4 (w := w) (n := n) (s := s) (v / 6)
    have h2 := in4 (w := w) (n := n) (s := s) (v / 6)
    omega
  · have h1 := out5 (w := w) (n := n) (s := s) (v / 6)
    have h2 := in5 (w := w) (n := n) (s := s) (v / 6)
    omega

/-- A holder's padding alone lifts its degree past `top`. -/
lemma deg_holder {i : ℕ} (hi : i < n) : top w s < (graph w n s).deg (6 * i) := by
  have hsub : (range (pad w s)).image (fun p => (i, 2 * nb w n + i * pad w s + p)) ⊆
      (rel w n s 0).filter (fun t => t.1 = i) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inr ⟨i, p, ⟨hi, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hinj : Function.Injective (fun p => (i, 2 * nb w n + i * pad w s + p)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * i % 6 = 0 := by omega
  have h7 : 6 * i / 6 = i := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

end Degrees

/-- The tuples a holder's pieces see: every tuple with no other value of degree above `top`. -/
abbrev keepH (w n s i : ℕ) : Finset (ℕ × ℕ) :=
  ChainGraph.keepFor (fun u => decide (top w s < (graph w n s).deg u)) (graph w n s).E (6 * i)

lemma mem_keep (hw : 0 < w) {i : ℕ} {e : ℕ × ℕ} (he : e ∈ (graph w n s).E)
    (h1 : e.1 = 6 * i ∨ e.1 % 6 ≠ 0) (h2 : e.2 = 6 * i ∨ e.2 % 6 ≠ 0) : e ∈ keepH w n s i := by
  refine Finset.mem_filter.mpr ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · exact h
    · have := deg_le (n := n) (s := s) hw h
      simp only [decide_eq_true_eq] at hp
      omega
  · rcases h2 with h | h
    · exact h
    · have := deg_le (n := n) (s := s) hw h
      simp only [decide_eq_true_eq] at hp
      omega

/-- A holder's out-run in each first-step chain is fat. -/
lemma fat_out {i b : ℕ} (hi : i < n) (hb : b < w) :
    2 ≤ ((graph w n s).outRun (6 * i) (ClosedWalker.fin (w + 1) b)).card := by
  have h0 : 6 * (2 * (i + b) + 0) + 1 ∈
      (graph w n s).outRun (6 * i) (ClosedWalker.fin (w + 1) b) :=
    (graph w n s).mem_outRun.mpr ⟨t0 hi hb (by norm_num), k0 hi hb (by norm_num)⟩
  have h1 : 6 * (2 * (i + b) + 1) + 1 ∈
      (graph w n s).outRun (6 * i) (ClosedWalker.fin (w + 1) b) :=
    (graph w n s).mem_outRun.mpr ⟨t0 hi hb (by norm_num), k0 hi hb (by norm_num)⟩
  have hne : 6 * (2 * (i + b) + 0) + 1 ≠ 6 * (2 * (i + b) + 1) + 1 := by omega
  calc 2 = ({6 * (2 * (i + b) + 0) + 1, 6 * (2 * (i + b) + 1) + 1} : Finset ℕ).card :=
        (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1))

lemma beta_bound {b c c' : ℕ} (hb : b < w) (hc : c < w) (hc' : c' + 1 < w) :
    b + c * w + (c' + 1) * (w * w) < w * w * w := by
  have h1 : (c + 1) * w ≤ w * w := Nat.mul_le_mul_right w (by omega)
  have h2 : (c' + 2) * (w * w) ≤ w * (w * w) := Nat.mul_le_mul_right (w * w) (by omega)
  nlinarith

section Holder

variable {high : Finset (ℕ × Fin (w + 1) × Fin (w + 1))}

lemma not_mixed (h2 : ∀ q ∈ high, q.1 % 6 = 0) {v : ℕ} (hv : v % 6 ≠ 0) :
    v ∉ high.image Prod.fst := by
  intro hm
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
  exact hv (h2 q hq)

/-- The meeting value `u` of base `i + b + c w + (c' + 1) w^2` is reached by holder `i`'s piece
of in-chain `a` and out-chain `b`. -/
lemma mem_piece (h2 : ∀ q ∈ high, q.1 % 6 = 0) {i a b c c' u : ℕ} (hi : i < n) (ha : a < w)
    (hb : b < w) (hc : c < w) (hc' : c' + 1 < w) (hu : u < s) :
    6 * ((i + b + c * w + (c' + 1) * (w * w)) * s + u) + 3 ∈
      ChainGraph.pieceMeet (keepH w n s i) (high.image Prod.fst)
        ((graph w n s).fatStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) b))
        ((graph w n s).inStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) a)) := by
  have hw : 0 < w := by omega
  have hβb := beta_bound hb hc hc'
  have hcw : c * w < w * w := Nat.mul_lt_mul_of_pos_right hc hw
  have f0 : 6 * (2 * (i + b) + 0) + 1 ∈
      (graph w n s).fatStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) b) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw (t0 hi hb (by norm_num))
      (Or.inl rfl) (Or.inr (by omega)), rfl, k0 hi hb (by norm_num), fat_out hi hb⟩, rfl⟩
  have f1 : 6 * (i + b + c * w) + 2 ∈ ChainGraph.lstepF (keepH w n s i) (high.image Prod.fst)
      ((graph w n s).fatStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) b)) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw
      (t1 (k := i + b) (by unfold nb; omega) (by norm_num) hc) (Or.inr (by omega))
      (Or.inr (by omega)), f0, not_mixed h2 (by omega)⟩, rfl⟩
  have f2 : 6 * ((i + b + c * w + (c' + 1) * (w * w)) * s + u) + 3 ∈
      ChainGraph.lstepF (keepH w n s i) (high.image Prod.fst)
        (ChainGraph.lstepF (keepH w n s i) (high.image Prod.fst)
          ((graph w n s).fatStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) b))) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw
      (t2 (m := i + b + c * w) (by unfold nh nb; omega) hc' hu) (Or.inr (by omega))
      (Or.inr (by omega)), f1, not_mixed h2 (by omega)⟩, rfl⟩
  have g0 : 6 * (i / w + w * w + a) + 5 ∈
      (graph w n s).inStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) a) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw (t5 hi ha) (Or.inr (by omega))
      (Or.inl rfl), rfl, k5⟩, rfl⟩
  generalize hβ : i + b + c * w + (c' + 1) * (w * w) = β at f2 ⊢
  have hww : w * w ≤ (c' + 1) * (w * w) := Nat.le_mul_of_pos_left (w * w) (by omega)
  have hβ1 : i + w * w ≤ β := by omega
  have hβ2 : β ≤ i + w * w * w := by omega
  have hβz : β < nz w n := by unfold nz nh nb; omega
  have hd1 : i / w + w ≤ β / w := by
    rw [← Nat.add_mul_div_right i w hw]
    exact Nat.div_le_div_right hβ1
  have hd2 : β / w ≤ i / w + w * w := by
    rw [← Nat.add_mul_div_right i (w * w) hw]
    exact Nat.div_le_div_right hβ2
  have hΔ : i / w + w * w + a - β / w < w * w := by omega
  have hc'' : (i / w + w * w + a - β / w) % w < w := Nat.mod_lt _ hw
  have he : (i / w + w * w + a - β / w) / w < w := (Nat.div_lt_iff_lt_mul hw).mpr hΔ
  have hq : (β + (i / w + w * w + a - β / w) % w * w) / w =
      β / w + (i / w + w * w + a - β / w) % w := Nat.add_mul_div_right _ _ hw
  have hk : (β + (i / w + w * w + a - β / w) % w * w) / w +
      (i / w + w * w + a - β / w) / w * w = i / w + w * w + a := by
    rw [hq]
    have := Nat.mod_add_div' (i / w + w * w + a - β / w) w
    omega
  have hcw' : (i / w + w * w + a - β / w) % w * w < w * w :=
    Nat.mul_lt_mul_of_pos_right hc'' hw
  have hq4 : β + (i / w + w * w + a - β / w) % w * w < nq w n := by unfold nq; omega
  have e4 := t4 (s := s) hq4 he
  rw [hk] at e4
  have g1 : 6 * (β + (i / w + w * w + a - β / w) % w * w) + 4 ∈
      ChainGraph.lstepB (keepH w n s i) (high.image Prod.fst)
        ((graph w n s).inStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) a)) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw e4 (Or.inr (by omega))
      (Or.inr (by omega)), g0, not_mixed h2 (by omega)⟩, rfl⟩
  have g2 : 6 * (β * s + u) + 3 ∈
      ChainGraph.lstepB (keepH w n s i) (high.image Prod.fst)
        (ChainGraph.lstepB (keepH w n s i) (high.image Prod.fst)
          ((graph w n s).inStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) a))) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw (t3 hβz hu hc'')
      (Or.inr (by omega)) (Or.inr (by omega)), g1, not_mixed h2 (by omega)⟩, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨f2, g2⟩, not_mixed h2 (by omega)⟩

/-- Each of holder `i`'s `w^2` pieces pays for at least `w (w - 1) s` meeting values. -/
lemma piece_ge (h2 : ∀ q ∈ high, q.1 % 6 = 0) {i a b : ℕ} (hi : i < n) (ha : a < w)
    (hb : b < w) :
    w * (w - 1) * s ≤ (ChainGraph.pieceMeet (keepH w n s i) (high.image Prod.fst)
      ((graph w n s).fatStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) b))
      ((graph w n s).inStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) a))).card := by
  have hw : 0 < w := by omega
  have hsub : ((range w ×ˢ range (w - 1)) ×ˢ range s).image
      (fun x => 6 * ((i + b + x.1.1 * w + (x.1.2 + 1) * (w * w)) * s + x.2) + 3) ⊆
      ChainGraph.pieceMeet (keepH w n s i) (high.image Prod.fst)
        ((graph w n s).fatStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) b))
        ((graph w n s).inStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) a)) := by
    intro z hz
    obtain ⟨⟨⟨c, c'⟩, u⟩, hx, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hc, hc'⟩, hu⟩ := hx
    have hc'' : c' < w - 1 := hc'
    have hc3 : c' + 1 < w := by omega
    exact mem_piece h2 hi ha hb hc hc3 hu
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ =>
      6 * ((i + b + x.1.1 * w + (x.1.2 + 1) * (w * w)) * s + x.2) + 3)
      ↑((range w ×ˢ range (w - 1)) ×ˢ range s) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    have h1 : (i + b + x.1.1 * w + (x.1.2 + 1) * (w * w)) * s + x.2 =
        (i + b + y.1.1 * w + (y.1.2 + 1) * (w * w)) * s + y.2 := by omega
    obtain ⟨h3, h4⟩ := radix_inj hx.2 hy.2 h1
    have e1 : ((x.1.2 + 1) * w + x.1.1) * w = x.1.1 * w + (x.1.2 + 1) * (w * w) := by ring
    have e2 : ((y.1.2 + 1) * w + y.1.1) * w = y.1.1 * w + (y.1.2 + 1) * (w * w) := by ring
    have h5 : ((x.1.2 + 1) * w + x.1.1) * w = ((y.1.2 + 1) * w + y.1.1) * w := by
      rw [e1, e2]
      omega
    have h6 := Nat.eq_of_mul_eq_mul_right hw h5
    obtain ⟨h7, h8⟩ := radix_inj hx.1.1 hy.1.1 h6
    exact Prod.ext (Prod.ext h8 (by omega)) h4
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range] at h

/-- A holder pays for at least `w^2 · w (w - 1) s` meeting values in the fat pass. -/
lemma holder_ge (h2 : ∀ q ∈ high, q.1 % 6 = 0) {i : ℕ} (hi : i < n)
    (h1 : 6 * i ∈ high.image Prod.fst)
    (h3 : ∀ a b : Fin (w + 1), b.val < w → (6 * i, a, b) ∉ high) :
    w * w * (w * (w - 1) * s) ≤ (graph w n s).lowProducts (keepH w n s i) high (6 * i) := by
  unfold ChainGraph.lowProducts
  simp only [h1, ↓reduceIte]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (ClosedWalker.fin (w + 1) x.1,
      ClosedWalker.fin (w + 1) x.2)) ↑(range w ×ˢ range w) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (ClosedWalker.fin_inj (by omega) (by omega) hxy.1)
      (ClosedWalker.fin_inj (by omega) (by omega) hxy.2)
  have hsub : (range w ×ˢ range w).image (fun x : ℕ × ℕ => (ClosedWalker.fin (w + 1) x.1,
      ClosedWalker.fin (w + 1) x.2)) ⊆ (graph w n s).lowPairs (keepH w n s i) high (6 * i) := by
    intro p hp
    obtain ⟨⟨a, b⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have hw : 0 < w := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h3 _ _ ?_⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw (t5 hi hx.1)
        (Or.inr (by omega)) (Or.inl rfl), rfl⟩, k5⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw
        (t0 (e := 0) hi hx.2 (by norm_num)) (Or.inl rfl) (Or.inr (by omega)), rfl⟩,
        k0 hi hx.2 (by norm_num)⟩
    · change b % (w + 1) < w
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hx.2
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p => (ChainGraph.pieceMeet (keepH w n s i) (high.image Prod.fst)
      ((graph w n s).fatStarts (keepH w n s i) (6 * i) p.2)
      ((graph w n s).inStarts (keepH w n s i) (6 * i) p.1)).card)
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image hinj] at hle
  have hsum := Finset.card_nsmul_le_sum (range w ×ˢ range w)
    (fun x => (ChainGraph.pieceMeet (keepH w n s i) (high.image Prod.fst)
      ((graph w n s).fatStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) x.2))
      ((graph w n s).inStarts (keepH w n s i) (6 * i) (ClosedWalker.fin (w + 1) x.1))).card)
    (w * (w - 1) * s) (fun x hx => by
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact piece_ge h2 hi hx.1 hx.2)
  rw [smul_eq_mul, Finset.card_product, Finset.card_range] at hsum
  exact le_trans hsum hle

end Holder

/-- R16: whatever wedges are high, so long as each holder has one and no wedge outside the
holders' domain or of a first-step chain is high, the fat pass in any order without repeats,
non-increasing in degree and holding every holder, pays for at least `n w^3 (w - 1) s` meeting
values. -/
theorem lowFat_ge (high : Finset (ℕ × Fin (w + 1) × Fin (w + 1)))
    (h1 : ∀ i < n, 6 * i ∈ high.image Prod.fst) (h2 : ∀ q ∈ high, q.1 % 6 = 0)
    (h3 : ∀ i, ∀ a b : Fin (w + 1), b.val < w → (6 * i, a, b) ∉ high)
    (order : List ℕ) (hnd : order.Nodup)
    (hsort : order.Pairwise (fun u v => (graph w n s).deg v ≤ (graph w n s).deg u))
    (hall : ∀ i < n, 6 * i ∈ order) :
    n * (w * w * (w * (w - 1) * s)) ≤ (graph w n s).lowFat high order := by
  have hS : ∀ v ∈ (range n).image (fun i => 6 * i),
      v ∈ order ∧ top w s < (graph w n s).deg v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hall i (Finset.mem_range.mp hi), deg_holder (Finset.mem_range.mp hi)⟩
  have hsum := (graph w n s).sum_le_lowFat high (top w s) order hnd hsort _ hS
  have hinj : Set.InjOn (fun i => 6 * i) ↑(range n) := by
    intro x _ y _ h
    simp only at h
    omega
  rw [Finset.sum_image hinj] at hsum
  calc n * (w * w * (w * (w - 1) * s)) = ∑ i ∈ range n, w * w * (w * (w - 1) * s) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ i ∈ range n, (graph w n s).lowProducts (keepH w n s i) high (6 * i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact holder_ge h2 (Finset.mem_range.mp hi) (h1 i (Finset.mem_range.mp hi)) (h3 i)
    _ ≤ _ := hsum

/-- `N`: the six relations' sizes summed, at most. -/
theorem card_N_le : (graph w n s).E.card ≤ n * (2 * w) + n * pad w s + nb w n * 2 * w +
    nh w n * w * s + nz w n * s * w + nq w n * w + n * w := by
  change (E (rel w n s)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have c0 : (rel w n s 0).card ≤ n * (2 * w) + n * pad w s := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · calc _ ≤ ((range n ×ˢ range w) ×ˢ range 2).card := Finset.card_image_le
        _ = n * (2 * w) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
            Finset.card_range]
          ring
    · calc _ ≤ (range n ×ˢ range (pad w s)).card := Finset.card_image_le
        _ = n * pad w s := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w n s 1).card ≤ nb w n * 2 * w := by
    simp only [rel]
    calc _ ≤ ((range (nb w n) ×ˢ range 2) ×ˢ range w).card := Finset.card_image_le
      _ = nb w n * 2 * w := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
  have c2 : (rel w n s 2).card ≤ nh w n * w * s := by
    simp only [rel]
    calc _ ≤ ((range (nh w n) ×ˢ range w) ×ˢ range s).card := Finset.card_image_le
      _ = nh w n * w * s := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
  have c3 : (rel w n s 3).card ≤ nz w n * s * w := by
    simp only [rel]
    calc _ ≤ ((range (nz w n) ×ˢ range s) ×ˢ range w).card := Finset.card_image_le
      _ = nz w n * s * w := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
  have c4 : (rel w n s 4).card ≤ nq w n * w := by
    simp only [rel]
    calc _ ≤ (range (nq w n) ×ˢ range w).card := Finset.card_image_le
      _ = nq w n * w := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c5 : (rel w n s 5).card ≤ n * w := by
    simp only [rel]
    calc _ ≤ (range n ×ˢ range w).card := Finset.card_image_le
      _ = n * w := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  omega

/-- With `w` meeting values per base and chain, `n ≥ w^3` holders and `w ≥ 16 C + 8`,
`n w^4 (w - 1)` exceeds `C (w + 1)^2 N`. -/
lemma quadratic_lt (C : ℕ) (hw : 16 * C + 8 ≤ w) (hn : w ^ 3 ≤ n) :
    C * (w + 1) ^ 2 * (graph w n w).E.card < n * (w * w * (w * (w - 1) * w)) := by
  have hN := card_N_le (w := w) (n := n) (s := w)
  have h3' : w * w * w ≤ n := by
    have : w ^ 3 = w * w * w := by ring
    omega
  have hw0 : 0 < w := by omega
  have m1 : w * w * (w * w * w) ≤ w * w * n := Nat.mul_le_mul_left (w * w) h3'
  have m2 : w * (w * w * w) ≤ w * n := Nat.mul_le_mul_left w h3'
  have m3 : w * w ≤ w * w * w := Nat.le_mul_of_pos_right (w * w) hw0
  have m4 : 8 * w ≤ w * w := Nat.mul_le_mul_right w (by omega)
  have e1 : n * (2 * w) + n * pad w w + nb w n * 2 * w + nh w n * w * w + nz w n * w * w +
      nq w n * w + n * w = n * (5 * (w * w) + 8 * w + 1) +
        (w * w * (w * w * w) + 3 * (w * (w * w * w)) + 4 * (w * w * w) + 3 * (w * w)) := by
    unfold pad top nq nz nh nb
    ring
  have e2 : w * w * (w * w * w) + 3 * (w * (w * w * w)) + 4 * (w * w * w) + 3 * (w * w) ≤
      n * (w * w + 3 * w + 7) := by nlinarith
  have hN8 : (graph w n w).E.card ≤ 8 * (w * w) * n := by
    have e3 : n * (5 * (w * w) + 8 * w + 1) + n * (w * w + 3 * w + 7) ≤ 8 * (w * w) * n := by
      nlinarith
    omega
  have hsq : (w + 1) ^ 2 ≤ 2 * (w * w) := by nlinarith
  have hpos : 0 < w * w * w * w * n := by
    have : 0 < n := by nlinarith
    positivity
  have hC : 16 * C < w - 1 := by omega
  calc C * (w + 1) ^ 2 * (graph w n w).E.card ≤ C * (2 * (w * w)) * (8 * (w * w) * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C hsq) hN8
    _ = 16 * C * (w * w * w * w * n) := by ring
    _ < (w - 1) * (w * w * w * w * n) := (Nat.mul_lt_mul_right hpos).mpr hC
    _ = n * (w * w * (w * (w - 1) * w)) := by ring

/-- The fat pass is not `O(W^2 N)` for the cover's `W = w + 1` chains: with `w` meeting values
per base and chain, `n ≥ w^3` holders and `w ≥ 16 C + 8`, it pays for more than
`C (w + 1)^2 N` meeting values. -/
theorem lowFat_not_quadratic (C : ℕ) (hw : 16 * C + 8 ≤ w) (hn : w ^ 3 ≤ n)
    (high : Finset (ℕ × Fin (w + 1) × Fin (w + 1)))
    (h1 : ∀ i < n, 6 * i ∈ high.image Prod.fst) (h2 : ∀ q ∈ high, q.1 % 6 = 0)
    (h3 : ∀ i, ∀ a b : Fin (w + 1), b.val < w → (6 * i, a, b) ∉ high)
    (order : List ℕ) (hnd : order.Nodup)
    (hsort : order.Pairwise (fun u v => (graph w n w).deg v ≤ (graph w n w).deg u))
    (hall : ∀ i < n, 6 * i ∈ order) :
    C * (w + 1) ^ 2 * (graph w n w).E.card < (graph w n w).lowFat high order :=
  lt_of_lt_of_le (quadratic_lt C hw hn) (lowFat_ge (s := w) high h1 h2 h3 order hnd hsort hall)

section Runs

lemma k0p {i p : ℕ} :
    (graph w n s).chainOf (6 * i, 6 * (2 * nb w n + i * pad w s + p) + 1) =
      ClosedWalker.fin (w + 1) w := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h2 : 6 * i / 6 = i := by omega
  have h3 : (6 * (2 * nb w n + i * pad w s + p) + 1) / 6 = 2 * nb w n + i * pad w s + p := by
    omega
  simp only [h1, h2, h3]
  exact ch0_pad

lemma fin_val {c : ℕ} (hc : c < w + 1) : (ClosedWalker.fin (w + 1) c).val = c :=
  Nat.mod_eq_of_lt hc

lemma outRun_raw {v y : ℕ} {b : Fin (w + 1)} (h : y ∈ (graph w n s).outRun v b) :
    (v / 6, y / 6) ∈ rel w n s (v % 6) ∧ ch w n s (v % 6) (v / 6, y / 6) = b ∧
      y % 6 = (v % 6 + 1) % 6 := by
  obtain ⟨hE, hc⟩ := (graph w n s).mem_outRun.mp h
  have hd := decode (R := rel w n s) hE
  exact ⟨hd.1, hc, hd.2⟩

lemma inRun_raw {v y : ℕ} {a : Fin (w + 1)} (h : y ∈ (graph w n s).inRun v a) :
    (y / 6, v / 6) ∈ rel w n s (y % 6) ∧ ch w n s (y % 6) (y / 6, v / 6) = a ∧
      v % 6 = (y % 6 + 1) % 6 := by
  obtain ⟨hE, hc⟩ := (graph w n s).mem_inRun.mp h
  have hd := decode (R := rel w n s) hE
  exact ⟨hd.1, hc, hd.2⟩

lemma run0_in {v : ℕ} (hv : v % 6 = 0) (a : Fin (w + 1)) :
    ((graph w n s).inRun v a).card ≤ 1 := by
  have hsub : (graph w n s).inRun v a ⊆ {6 * (v / 6 / w + w * w + a.val) + 5} := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := inRun_raw hy
    have hy5 : y % 6 = 5 := by omega
    rw [hy5] at h1 h2
    obtain ⟨i, a', ⟨-, ha'⟩, h⟩ := mem_rel5.mp h1
    rw [← h, ch5] at h2
    have hi : i = v / 6 := congrArg Prod.snd h
    have hk : i / w + w * w + a' = y / 6 := congrArg Prod.fst h
    have ha : a.val = a' := by rw [← h2]; exact fin_val (by omega)
    rw [Finset.mem_singleton, ha, ← hi]
    generalize i / w = x at hk ⊢
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma run0_out {v : ℕ} (hv : v % 6 = 0) {b : Fin (w + 1)} (hb : b.val < w) :
    ((graph w n s).outRun v b).card ≤ 2 := by
  have hsub : (graph w n s).outRun v b ⊆
      (range 2).image (fun e => 6 * (2 * (v / 6 + b.val) + e) + 1) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := outRun_raw hy
    rw [hv] at h1 h2 h3
    rcases mem_rel0.mp h1 with ⟨i, b', e, ⟨⟨hi, hb'⟩, he⟩, h⟩ | ⟨i, p, ⟨hi, hp⟩, h⟩
    · rw [← h, ch0 hi hb' he] at h2
      have hbb : b.val = b' := by rw [← h2]; exact fin_val (by omega)
      have hi' : i = v / 6 := congrArg Prod.fst h
      have hy' : 2 * (i + b') + e = y / 6 := congrArg Prod.snd h
      refine Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, ?_⟩
      rw [hbb, ← hi']
      omega
    · rw [← h, ch0_pad] at h2
      have hbw : b.val = w := by rw [← h2]; exact fin_val (by omega)
      omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range 2).card := Finset.card_image_le
    _ = 2 := Finset.card_range 2

lemma run1_in {v : ℕ} (hv : v % 6 = 1) (a : Fin (w + 1)) :
    ((graph w n s).inRun v a).card ≤ 2 := by
  have hsub : (graph w n s).inRun v a ⊆
      {6 * (v / 6 / 2 - a.val), 6 * ((v / 6 - 2 * nb w n) / pad w s)} := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := inRun_raw hy
    have hy0 : y % 6 = 0 := by omega
    rw [hy0] at h1 h2
    rcases mem_rel0.mp h1 with ⟨i, b', e, ⟨⟨hi, hb'⟩, he⟩, h⟩ | ⟨i, p, ⟨hi, hp⟩, h⟩
    · rw [← h, ch0 hi hb' he] at h2
      have haa : a.val = b' := by rw [← h2]; exact fin_val (by omega)
      have hi' : i = y / 6 := congrArg Prod.fst h
      have hy' : 2 * (i + b') + e = v / 6 := congrArg Prod.snd h
      refine Finset.mem_insert.mpr (Or.inl ?_)
      rw [haa]
      omega
    · have hi' : i = y / 6 := congrArg Prod.fst h
      have hy' : 2 * nb w n + i * pad w s + p = v / 6 := congrArg Prod.snd h
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
      have h4 : v / 6 - 2 * nb w n = i * pad w s + p := by omega
      rw [h4, radix_div hp]
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma run1_out {v : ℕ} (hv : v % 6 = 1) (b : Fin (w + 1)) :
    ((graph w n s).outRun v b).card ≤ 1 := by
  have hsub : (graph w n s).outRun v b ⊆ {6 * (v / 6 / 2 + b.val * w) + 2} := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := outRun_raw hy
    rw [hv] at h1 h2 h3
    obtain ⟨k, e, c, ⟨⟨-, he⟩, hc⟩, h⟩ := mem_rel1.mp h1
    rw [← h, ch1 he hc] at h2
    have hbc : b.val = c := by rw [← h2]; exact fin_val (by omega)
    have hk : 2 * k + e = v / 6 := congrArg Prod.fst h
    have hy' : k + c * w = y / 6 := congrArg Prod.snd h
    rw [Finset.mem_singleton, hbc]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma run2_in {v : ℕ} (hv : v % 6 = 2) (a : Fin (w + 1)) :
    ((graph w n s).inRun v a).card ≤ 2 := by
  have hsub : (graph w n s).inRun v a ⊆
      (range 2).image (fun e => 6 * (2 * (v / 6 - a.val * w) + e) + 1) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := inRun_raw hy
    have hy1 : y % 6 = 1 := by omega
    rw [hy1] at h1 h2
    obtain ⟨k, e, c, ⟨⟨-, he⟩, hc⟩, h⟩ := mem_rel1.mp h1
    rw [← h, ch1 he hc] at h2
    have hac : a.val = c := by rw [← h2]; exact fin_val (by omega)
    have hk : 2 * k + e = y / 6 := congrArg Prod.fst h
    have hm : k + c * w = v / 6 := congrArg Prod.snd h
    refine Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, ?_⟩
    rw [hac]
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range 2).card := Finset.card_image_le
    _ = 2 := Finset.card_range 2

lemma run2_out {v : ℕ} (hv : v % 6 = 2) (b : Fin (w + 1)) :
    ((graph w n s).outRun v b).card ≤ s := by
  have hsub : (graph w n s).outRun v b ⊆
      (range s).image (fun u => 6 * ((v / 6 + b.val * (w * w)) * s + u) + 3) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := outRun_raw hy
    rw [hv] at h1 h2 h3
    obtain ⟨m, c, u, ⟨⟨-, hc⟩, hu⟩, h⟩ := mem_rel2.mp h1
    rw [← h, ch2 hc hu] at h2
    have hbc : b.val = c := by rw [← h2]; exact fin_val (by omega)
    have hm : m = v / 6 := congrArg Prod.fst h
    have hy' : (m + c * (w * w)) * s + u = y / 6 := congrArg Prod.snd h
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [hbc, ← hm]
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range s).card := Finset.card_image_le
    _ = s := Finset.card_range s

lemma run3_in {v : ℕ} (hv : v % 6 = 3) (a : Fin (w + 1)) :
    ((graph w n s).inRun v a).card ≤ 1 := by
  have hsub : (graph w n s).inRun v a ⊆ {6 * (v / 6 / s - a.val * (w * w)) + 2} := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := inRun_raw hy
    have hy2 : y % 6 = 2 := by omega
    rw [hy2] at h1 h2
    obtain ⟨m, c, u, ⟨⟨-, hc⟩, hu⟩, h⟩ := mem_rel2.mp h1
    rw [← h, ch2 hc hu] at h2
    have hac : a.val = c := by rw [← h2]; exact fin_val (by omega)
    have hm : m = y / 6 := congrArg Prod.fst h
    have hz : (m + c * (w * w)) * s + u = v / 6 := congrArg Prod.snd h
    rw [Finset.mem_singleton, hac, ← hz, radix_div hu, Nat.add_sub_cancel]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma run3_out {v : ℕ} (hv : v % 6 = 3) (b : Fin (w + 1)) :
    ((graph w n s).outRun v b).card ≤ 1 := by
  have hsub : (graph w n s).outRun v b ⊆ {6 * (v / 6 / s + b.val * w) + 4} := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := outRun_raw hy
    rw [hv] at h1 h2 h3
    obtain ⟨β, u, c, ⟨⟨-, hu⟩, hc⟩, h⟩ := mem_rel3.mp h1
    rw [← h, ch3 hu hc] at h2
    have hbc : b.val = c := by rw [← h2]; exact fin_val (by omega)
    have hz : β * s + u = v / 6 := congrArg Prod.fst h
    have hq : β + c * w = y / 6 := congrArg Prod.snd h
    rw [Finset.mem_singleton, hbc, ← hz, radix_div hu]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma run4_in {v : ℕ} (hv : v % 6 = 4) (a : Fin (w + 1)) :
    ((graph w n s).inRun v a).card ≤ s := by
  have hsub : (graph w n s).inRun v a ⊆
      (range s).image (fun u => 6 * ((v / 6 - a.val * w) * s + u) + 3) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := inRun_raw hy
    have hy3 : y % 6 = 3 := by omega
    rw [hy3] at h1 h2
    obtain ⟨β, u, c, ⟨⟨-, hu⟩, hc⟩, h⟩ := mem_rel3.mp h1
    rw [← h, ch3 hu hc] at h2
    have hac : a.val = c := by rw [← h2]; exact fin_val (by omega)
    have hz : β * s + u = y / 6 := congrArg Prod.fst h
    have hq : β + c * w = v / 6 := congrArg Prod.snd h
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [hac, ← hq, Nat.add_sub_cancel]
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range s).card := Finset.card_image_le
    _ = s := Finset.card_range s

lemma run4_out {v : ℕ} (hv : v % 6 = 4) (b : Fin (w + 1)) :
    ((graph w n s).outRun v b).card ≤ 1 := by
  have hsub : (graph w n s).outRun v b ⊆ {6 * (v / 6 / w + b.val * w) + 5} := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := outRun_raw hy
    rw [hv] at h1 h2 h3
    obtain ⟨q, e, ⟨-, he⟩, h⟩ := mem_rel4.mp h1
    rw [← h, ch4 he] at h2
    have hbe : b.val = e := by rw [← h2]; exact fin_val (by omega)
    have hq : q = v / 6 := congrArg Prod.fst h
    have hk : q / w + e * w = y / 6 := congrArg Prod.snd h
    rw [Finset.mem_singleton, hbe, ← hq]
    generalize q / w = x at hk ⊢
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma run5_in {v : ℕ} (hv : v % 6 = 5) (a : Fin (w + 1)) :
    ((graph w n s).inRun v a).card ≤ w := by
  have hsub : (graph w n s).inRun v a ⊆
      (range w).image (fun r => 6 * ((v / 6 - a.val * w) * w + r) + 4) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := inRun_raw hy
    have hy4 : y % 6 = 4 := by omega
    rw [hy4] at h1 h2
    obtain ⟨q, e, ⟨-, he⟩, h⟩ := mem_rel4.mp h1
    rw [← h, ch4 he] at h2
    have hae : a.val = e := by rw [← h2]; exact fin_val (by omega)
    have hq : q = y / 6 := congrArg Prod.fst h
    have hk : q / w + e * w = v / 6 := congrArg Prod.snd h
    have hw : 0 < w := by omega
    refine Finset.mem_image.mpr ⟨q % w, Finset.mem_range.mpr (Nat.mod_lt _ hw), ?_⟩
    rw [hae, ← hk, Nat.add_sub_cancel, Nat.div_add_mod']
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

lemma run5_out {v : ℕ} (hv : v % 6 = 5) (b : Fin (w + 1)) :
    ((graph w n s).outRun v b).card ≤ w := by
  have hsub : (graph w n s).outRun v b ⊆
      (range w).image (fun r => 6 * ((v / 6 - w * w - b.val) * w + r)) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := outRun_raw hy
    rw [hv] at h1 h2 h3
    obtain ⟨i, a', ⟨-, ha'⟩, h⟩ := mem_rel5.mp h1
    rw [← h, ch5] at h2
    have hba : b.val = a' := by rw [← h2]; exact fin_val (by omega)
    have hk : i / w + w * w + a' = v / 6 := congrArg Prod.fst h
    have hi : i = y / 6 := congrArg Prod.snd h
    have hw : 0 < w := by omega
    refine Finset.mem_image.mpr ⟨i % w, Finset.mem_range.mpr (Nat.mod_lt _ hw), ?_⟩
    have h4 : v / 6 - w * w - a' = i / w := by
      rw [← hk]
      generalize i / w = x
      omega
    rw [hba, h4, Nat.div_add_mod']
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

/-- Every wedge outside the holders' domain has local degree below `T`. -/
lemma localDeg_low {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin (w + 1)) {T : ℕ}
    (hT1 : s + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT3 : 4 ≤ T) :
    (graph w n s).localDeg v a b < T := by
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h
  · have h1 := run1_in (n := n) (s := s) h a
    have h2 := run1_out (n := n) (s := s) h b
    omega
  · have h1 := run2_in (n := n) (s := s) h a
    have h2 := run2_out (n := n) (s := s) h b
    omega
  · have h1 := run3_in (n := n) (s := s) h a
    have h2 := run3_out (n := n) (s := s) h b
    omega
  · have h1 := run4_in (n := n) (s := s) h a
    have h2 := run4_out (n := n) (s := s) h b
    omega
  · have h1 := run5_in (n := n) (s := s) h a
    have h2 := run5_out (n := n) (s := s) h b
    omega

/-- A holder's wedges into first-step chains have local degree at most three. -/
lemma localDeg_holder_low {v : ℕ} (hv : v % 6 = 0) (a : Fin (w + 1)) {b : Fin (w + 1)}
    (hb : b.val < w) : (graph w n s).localDeg v a b ≤ 3 := by
  unfold ChainGraph.localDeg
  have h1 := run0_in (n := n) (s := s) hv a
  have h2 := run0_out (n := n) (s := s) hv hb
  omega

/-- A holder's padding wedge has local degree at least the padding plus one. -/
lemma localDeg_pad {i a : ℕ} (hi : i < n) (ha : a < w) :
    pad w s + 1 ≤ (graph w n s).localDeg (6 * i) (ClosedWalker.fin (w + 1) a)
      (ClosedWalker.fin (w + 1) w) := by
  unfold ChainGraph.localDeg
  have hin : 1 ≤ ((graph w n s).inRun (6 * i) (ClosedWalker.fin (w + 1) a)).card :=
    Finset.card_pos.mpr ⟨_, (graph w n s).mem_inRun.mpr ⟨t5 hi ha, k5⟩⟩
  have hsub : (range (pad w s)).image (fun p => 6 * (2 * nb w n + i * pad w s + p) + 1) ⊆
      (graph w n s).outRun (6 * i) (ClosedWalker.fin (w + 1) w) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (graph w n s).mem_outRun.mpr ⟨t0p hi (Finset.mem_range.mp hp), k0p⟩
  have hinj : Function.Injective (fun p => 6 * (2 * nb w n + i * pad w s + p) + 1) := by
    intro p p' h
    simp only at h
    omega
  have hout := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hout
  omega

end Runs

/-- The checker's high wedges, those of local degree at least `T`, meet the conditions of
`lowFat_ge` for every `T` from `max (s + 3) (2 w + 1) 4` to a holder's padding plus one. -/
theorem highAt_holds {T : ℕ} (hT1 : s + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT3 : 4 ≤ T)
    (hT4 : T ≤ pad w s + 1) :
    (∀ i < n, 6 * i ∈ ((graph w n s).highAt T).image Prod.fst) ∧
    (∀ q ∈ (graph w n s).highAt T, q.1 % 6 = 0) ∧
    (∀ i, ∀ a b : Fin (w + 1), b.val < w → (6 * i, a, b) ∉ (graph w n s).highAt T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hw : 0 < w := by
      by_contra h0
      have hw0 : w = 0 := by omega
      subst hw0
      unfold pad top at hT4
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hT4
      omega
    have hmem := ChainGraph.mem_highAt (G := graph w n s) (T := T) (t5 (a := 0) hi hw)
      (t0p (p := 0) hi (by unfold pad; omega)) (by
        rw [k5, k0p]
        exact le_trans hT4 (localDeg_pad hi hw))
    exact Finset.mem_image.mpr ⟨_, hmem, rfl⟩
  · intro q hq
    by_contra hne
    have h1 := ChainGraph.le_of_mem_highAt hq
    have h2 := localDeg_low (n := n) (s := s) hne q.2.1 q.2.2 hT1 hT2 hT3
    omega
  · intro i a b hb hq
    have h1 := ChainGraph.le_of_mem_highAt hq
    have h2 := localDeg_holder_low (n := n) (s := s) (v := 6 * i) (by omega) a hb
    simp only at h1
    omega

/-- R16 at the checker's threshold: with the wedges of local degree at least `T` high, for any
`T` from `2 w + 1` (and `w + 3`) to a holder's padding plus one, the fat pass in any order without
repeats, non-increasing in degree and holding every holder, pays for more than `C (w + 1)^2 N`
meeting values once `w ≥ 16 C + 8` and `n ≥ w^3`. -/
theorem fatPass_not_quadratic (C : ℕ) (hw : 16 * C + 8 ≤ w) (hn : w ^ 3 ≤ n) {T : ℕ}
    (hT1 : w + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT4 : T ≤ pad w w + 1)
    (order : List ℕ) (hnd : order.Nodup)
    (hsort : order.Pairwise (fun u v => (graph w n w).deg v ≤ (graph w n w).deg u))
    (hall : ∀ i < n, 6 * i ∈ order) :
    C * (w + 1) ^ 2 * (graph w n w).E.card <
      (graph w n w).lowFat ((graph w n w).highAt T) order := by
  obtain ⟨h1, h2, h3⟩ := highAt_holds (n := n) (s := w) hT1 hT2 (by omega) hT4
  exact lowFat_not_quadratic C hw hn _ h1 h2 h3 order hnd hsort hall

/-- The checker's own threshold `T = 4 W` for the cover's `W = w + 1` chains lies in that range. -/
theorem fatPass_not_quadratic_4W (C : ℕ) (hw : 16 * C + 8 ≤ w) (hn : w ^ 3 ≤ n)
    (order : List ℕ) (hnd : order.Nodup)
    (hsort : order.Pairwise (fun u v => (graph w n w).deg v ≤ (graph w n w).deg u))
    (hall : ∀ i < n, 6 * i ∈ order) :
    C * (w + 1) ^ 2 * (graph w n w).E.card <
      (graph w n w).lowFat ((graph w n w).highAt (4 * (w + 1))) order := by
  have hT4 : 4 * (w + 1) ≤ pad w w + 1 := by
    unfold pad top
    nlinarith
  exact fatPass_not_quadratic C hw hn (by omega) (by omega) hT4 order hnd hsort hall

/-- `W^2` is attained at every width: with `n ≥ w^3` holders and `w ≥ 2`, the fat pass alone, at
the checker's threshold `4 W` for the cover's `W = w + 1` chains, in any order without repeats,
non-increasing in degree and holding every holder, pays for at least `W^2 N / 32` meeting
values. -/
theorem fatPass_attains_sq (hw : 2 ≤ w) (hn : w ^ 3 ≤ n) (order : List ℕ) (hnd : order.Nodup)
    (hsort : order.Pairwise (fun u v => (graph w n w).deg v ≤ (graph w n w).deg u))
    (hall : ∀ i < n, 6 * i ∈ order) :
    (w + 1) ^ 2 * (graph w n w).E.card ≤
      32 * (graph w n w).lowFat ((graph w n w).highAt (4 * (w + 1))) order := by
  have hT4 : 4 * (w + 1) ≤ pad w w + 1 := by
    unfold pad top
    nlinarith
  obtain ⟨h1, h2, h3⟩ := highAt_holds (n := n) (s := w) (T := 4 * (w + 1)) (by omega)
    (by omega) (by omega) hT4
  have hlow := lowFat_ge (s := w) _ h1 h2 h3 order hnd hsort hall
  have hlow' : n * (w * w * (w * w)) ≤
      (graph w n w).lowFat ((graph w n w).highAt (4 * (w + 1))) order := by
    refine le_trans ?_ hlow
    calc n * (w * w * (w * w)) = n * (w * w * (w * 1 * w)) := by ring
      _ ≤ n * (w * w * (w * (w - 1) * w)) := by
          gcongr
          omega
  have hN := card_N_le (w := w) (n := n) (s := w)
  have h3' : w * w * w ≤ n := by
    have : w ^ 3 = w * w * w := by ring
    omega
  have m1 : w * w * (w * w * w) ≤ w * w * n := Nat.mul_le_mul_left (w * w) h3'
  have m2 : w * (w * w * w) ≤ w * n := Nat.mul_le_mul_left w h3'
  have m3 : w * w ≤ w * w * w := Nat.le_mul_of_pos_right (w * w) (by omega)
  have e1 : n * (2 * w) + n * pad w w + nb w n * 2 * w + nh w n * w * w + nz w n * w * w +
      nq w n * w + n * w = n * (5 * (w * w) + 8 * w + 1) +
        (w * w * (w * w * w) + 3 * (w * (w * w * w)) + 4 * (w * w * w) + 3 * (w * w)) := by
    unfold pad top nq nz nh nb
    ring
  have e2 : w * w * (w * w * w) + 3 * (w * (w * w * w)) + 4 * (w * w * w) + 3 * (w * w) ≤
      n * (w * w + 3 * w + 7) := by nlinarith
  have k : 11 * w + 8 ≤ 8 * (w * w) := by nlinarith
  have e3 : n * (5 * (w * w) + 8 * w + 1) + n * (w * w + 3 * w + 7) ≤ 14 * (w * w) * n := by
    nlinarith [Nat.mul_le_mul_left n k]
  have hN14 : (graph w n w).E.card ≤ 14 * (w * w) * n := by omega
  have k2 : 14 * (w + 1) ^ 2 ≤ 32 * (w * w) := by nlinarith
  calc (w + 1) ^ 2 * (graph w n w).E.card ≤ (w + 1) ^ 2 * (14 * (w * w) * n) :=
        Nat.mul_le_mul_left _ hN14
    _ = (14 * (w + 1) ^ 2) * (w * w * n) := by ring
    _ ≤ (32 * (w * w)) * (w * w * n) := Nat.mul_le_mul_right _ k2
    _ = 32 * (n * (w * w * (w * w))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlow'

end ShiftLattice

end BaseMonoidLattice
