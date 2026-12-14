/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.WedgePhase

/-!
# R5: a hub wedge's product is not `O(W L)`

`docs/MULTI_BASE_LATTICE.md`, refutation R5, on `hexagon_hub_instance(d)` of
`tools/multi_base/multi_base_k_cycle.py`. The alphas `s < d` share one middle: value `0` of
domain 1 reaches the `d` values `j` of domain 2, each with a run of the `d` values `j d + u` of
domain 3 that close at value `j` of domain 4, and value `0` of domain 5 returns to every alpha.
Each alpha also has `d` private hexagons, numbered `s d + u`. Relations 0 and 5 have two chains,
the hub tuples (chain 0) and the private ones (chain 1); the others are one chain each. The hub
wedges at value `0` of domains 1 and 5 have local degree `2 d`, and every wedge their walks pass
has local degree at most `d + 1`. So while neither hub wedge is done and every done wedge has
local degree at least `2 d`, each hub wedge walks all `d^2` middle values at its second level and
closes a product, costing at least `2 d^2` against `W L = 4 d`: in any order of the high wedges
non-increasing in local degree, the first hub wedge processed does.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace HubWedge

open SixDomains

/-- Relation `i` of the hexagon hub: the hub tuples, then the private hexagon `s d + u` of
alpha `s`. -/
def rel (d : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range d).image (fun s => (s, 0)) ∪
      (range d ×ˢ range d).image (fun x => (x.1, 1 + (x.1 * d + x.2)))
  | 1 => (range d).image (fun j => (0, j)) ∪
      (range d ×ˢ range d).image (fun x => (1 + (x.1 * d + x.2), d + (x.1 * d + x.2)))
  | 2 => (range d ×ˢ range d).image (fun x => (x.1, x.1 * d + x.2)) ∪
      (range d ×ˢ range d).image (fun x => (d + (x.1 * d + x.2), d * d + (x.1 * d + x.2)))
  | 3 => (range d ×ˢ range d).image (fun x => (x.1 * d + x.2, x.1)) ∪
      (range d ×ˢ range d).image (fun x => (d * d + (x.1 * d + x.2), d + (x.1 * d + x.2)))
  | 4 => (range d).image (fun j => (j, 0)) ∪
      (range d ×ˢ range d).image (fun x => (d + (x.1 * d + x.2), 1 + (x.1 * d + x.2)))
  | 5 => (range d).image (fun s => (0, s)) ∪
      (range d ×ˢ range d).image (fun x => (1 + (x.1 * d + x.2), x.1))
  | _ => ∅

lemma mem_rel0 {d : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d 0 ↔
      (∃ s < d, (s, 0) = t) ∨ ∃ s u, (s < d ∧ u < d) ∧ (s, 1 + (s * d + u)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {d : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d 1 ↔ (∃ j < d, (0, j) = t) ∨
      ∃ s u, (s < d ∧ u < d) ∧ (1 + (s * d + u), d + (s * d + u)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {d : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d 2 ↔ (∃ j u, (j < d ∧ u < d) ∧ (j, j * d + u) = t) ∨
      ∃ s u, (s < d ∧ u < d) ∧ (d + (s * d + u), d * d + (s * d + u)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {d : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d 3 ↔ (∃ j u, (j < d ∧ u < d) ∧ (j * d + u, j) = t) ∨
      ∃ s u, (s < d ∧ u < d) ∧ (d * d + (s * d + u), d + (s * d + u)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {d : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d 4 ↔ (∃ j < d, (j, 0) = t) ∨
      ∃ s u, (s < d ∧ u < d) ∧ (d + (s * d + u), 1 + (s * d + u)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {d : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d 5 ↔
      (∃ s < d, (0, s) = t) ∨ ∃ s u, (s < d ∧ u < d) ∧ (1 + (s * d + u), s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: in relations 0 and 5 the private tuples form chain 1; every other class is
chain 0. -/
def ch (i : ℕ) (t : ℕ × ℕ) : Fin 2 := if (i = 0 ∧ 1 ≤ t.2) ∨ (i = 5 ∧ 1 ≤ t.1) then 1 else 0

lemma radix_lt_sq {d j u : ℕ} (hj : j < d) (hu : u < d) : j * d + u < d * d := by
  calc j * d + u < j * d + d := by omega
    _ = (j + 1) * d := by ring
    _ ≤ d * d := Nat.mul_le_mul_right d hj

lemma ch_chain (d : ℕ) :
    ∀ i < 6, ∀ t ∈ rel d i, ∀ t' ∈ rel d i, ch i t = ch i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨s, -, rfl⟩ | ⟨s, u, ⟨-, hu⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨s', -, rfl⟩ | ⟨s', u', ⟨-, hu'⟩, rfl⟩
    · dsimp only
      omega
    · simp [ch] at h
    · simp [ch] at h
    · dsimp only
      rcases lt_trichotomy s s' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨h1.le, by omega⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨h1.le, by omega⟩
  · rcases mem_rel1.mp ht with ⟨j, hj, rfl⟩ | ⟨s, u, -, rfl⟩ <;>
      rcases mem_rel1.mp ht' with ⟨j', hj', rfl⟩ | ⟨s', u', -, rfl⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      rcases le_total (s * d + u) (s' * d + u') with h1 | h1 <;> omega
  · rcases mem_rel2.mp ht with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, -, rfl⟩ <;>
      rcases mem_rel2.mp ht' with ⟨j', u', ⟨hj', hu'⟩, rfl⟩ | ⟨s', u', -, rfl⟩
    · dsimp only
      rcases lt_trichotomy j j' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨h1.le, by omega⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨h1.le, by omega⟩
    · dsimp only
      have := radix_lt_sq hj hu
      omega
    · dsimp only
      have := radix_lt_sq hj' hu'
      omega
    · dsimp only
      rcases le_total (s * d + u) (s' * d + u') with h1 | h1 <;> omega
  · rcases mem_rel3.mp ht with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, -, rfl⟩ <;>
      rcases mem_rel3.mp ht' with ⟨j', u', ⟨hj', hu'⟩, rfl⟩ | ⟨s', u', -, rfl⟩
    · dsimp only
      rcases lt_trichotomy j j' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨by omega, h1.le⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨by omega, h1.le⟩
    · dsimp only
      have := radix_lt_sq hj hu
      omega
    · dsimp only
      have := radix_lt_sq hj' hu'
      omega
    · dsimp only
      rcases le_total (s * d + u) (s' * d + u') with h1 | h1 <;> omega
  · rcases mem_rel4.mp ht with ⟨j, hj, rfl⟩ | ⟨s, u, -, rfl⟩ <;>
      rcases mem_rel4.mp ht' with ⟨j', hj', rfl⟩ | ⟨s', u', -, rfl⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      rcases le_total (s * d + u) (s' * d + u') with h1 | h1 <;> omega
  · rcases mem_rel5.mp ht with ⟨s, -, rfl⟩ | ⟨s, u, ⟨-, hu⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨s', -, rfl⟩ | ⟨s', u', ⟨-, hu'⟩, rfl⟩
    · dsimp only
      omega
    · simp [ch] at h
    · simp [ch] at h
    · dsimp only
      rcases lt_trichotomy s s' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨by omega, h1.le⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨by omega, h1.le⟩

/-- The hexagon hub as a chain graph, `W = 2`. -/
abbrev graph (d : ℕ) : ChainGraph ℕ ℕ 2 := SixDomains.graph ch (ch_chain d)

/-- The hub wedge at value `0` of domain 1. -/
abbrev q1 : ℕ × Fin 2 × Fin 2 := (1, 0, 0)

/-- The hub wedge at value `0` of domain 5. -/
abbrev q5 : ℕ × Fin 2 × Fin 2 := (5, 0, 0)

variable {d : ℕ}

lemma e0 {s : ℕ} (hs : s < d) : (6 * s, 1) ∈ (graph d).E := by
  change (6 * s, 1) ∈ E (rel d)
  simpa using mem_E_of (R := rel d) (i := 0) (a := s) (b := 0) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨s, hs, rfl⟩))

lemma e1 {j : ℕ} (hj : j < d) : (1, 6 * j + 2) ∈ (graph d).E := by
  change (1, 6 * j + 2) ∈ E (rel d)
  simpa using mem_E_of (R := rel d) (i := 1) (a := 0) (b := j) (by norm_num)
    (mem_rel1.mpr (Or.inl ⟨j, hj, rfl⟩))

lemma e2 {j u : ℕ} (hj : j < d) (hu : u < d) :
    (6 * j + 2, 6 * (j * d + u) + 3) ∈ (graph d).E := by
  change (6 * j + 2, 6 * (j * d + u) + 3) ∈ E (rel d)
  simpa using mem_E_of (R := rel d) (i := 2) (a := j) (b := j * d + u) (by norm_num)
    (mem_rel2.mpr (Or.inl ⟨j, u, ⟨hj, hu⟩, rfl⟩))

lemma e3 {j u : ℕ} (hj : j < d) (hu : u < d) :
    (6 * (j * d + u) + 3, 6 * j + 4) ∈ (graph d).E := by
  change (6 * (j * d + u) + 3, 6 * j + 4) ∈ E (rel d)
  simpa using mem_E_of (R := rel d) (i := 3) (a := j * d + u) (b := j) (by norm_num)
    (mem_rel3.mpr (Or.inl ⟨j, u, ⟨hj, hu⟩, rfl⟩))

lemma e4 {j : ℕ} (hj : j < d) : (6 * j + 4, 5) ∈ (graph d).E := by
  change (6 * j + 4, 5) ∈ E (rel d)
  simpa using mem_E_of (R := rel d) (i := 4) (a := j) (b := 0) (by norm_num)
    (mem_rel4.mpr (Or.inl ⟨j, hj, rfl⟩))

lemma e5 {s : ℕ} (hs : s < d) : (5, 6 * s) ∈ (graph d).E := by
  change (5, 6 * s) ∈ E (rel d)
  simpa using mem_E_of (R := rel d) (i := 5) (a := 0) (b := s) (by norm_num)
    (mem_rel5.mpr (Or.inl ⟨s, hs, rfl⟩))

lemma c0 (s : ℕ) : (graph d).chainOf (6 * s, 1) = 0 := by
  change ch ((6 * s) % 6) ((6 * s) / 6, 1 / 6) = 0
  have h : (6 * s) % 6 = 0 := by omega
  rw [h]
  simp [ch]

lemma c1 (j : ℕ) : (graph d).chainOf (1, 6 * j + 2) = 0 := by
  change ch (1 % 6) (1 / 6, (6 * j + 2) / 6) = 0
  simp [ch]

lemma c2 (j u : ℕ) : (graph d).chainOf (6 * j + 2, 6 * (j * d + u) + 3) = 0 := by
  change ch ((6 * j + 2) % 6) ((6 * j + 2) / 6, (6 * (j * d + u) + 3) / 6) = 0
  have h : (6 * j + 2) % 6 = 2 := by omega
  rw [h]
  simp [ch]

lemma c3 (j u : ℕ) : (graph d).chainOf (6 * (j * d + u) + 3, 6 * j + 4) = 0 := by
  change ch ((6 * (j * d + u) + 3) % 6) ((6 * (j * d + u) + 3) / 6, (6 * j + 4) / 6) = 0
  have h : (6 * (j * d + u) + 3) % 6 = 3 := by omega
  rw [h]
  simp [ch]

lemma c4 (j : ℕ) : (graph d).chainOf (6 * j + 4, 5) = 0 := by
  change ch ((6 * j + 4) % 6) ((6 * j + 4) / 6, 5 / 6) = 0
  have h : (6 * j + 4) % 6 = 4 := by omega
  rw [h]
  simp [ch]

lemma c5 (s : ℕ) : (graph d).chainOf (5, 6 * s) = 0 := by
  rw [chainOf_eq]
  simp [ch]

lemma inRun_q1 : (graph d).inRun 1 0 = (range d).image (fun s => 6 * s) := by
  ext y
  rw [(graph d).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel d) hE
    have ha : y % 6 = 0 := by omega
    rw [ha] at hd
    rcases mem_rel0.mp hd.1 with ⟨s, hs, h⟩ | ⟨s, u, -, h⟩
    · have h1 : s = y / 6 := congrArg Prod.fst h
      refine ⟨s, Finset.mem_range.mpr hs, ?_⟩
      omega
    · have h2 : 1 + (s * d + u) = 1 / 6 := congrArg Prod.snd h
      omega
  · rintro ⟨s, hs, rfl⟩
    exact ⟨e0 (Finset.mem_range.mp hs), c0 s⟩

lemma outRun_q1 : (graph d).outRun 1 0 = (range d).image (fun j => 6 * j + 2) := by
  ext y
  rw [(graph d).mem_outRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel d) hE
    have h1 : (1 : ℕ) % 6 = 1 := by norm_num
    have h2 : (1 : ℕ) / 6 = 0 := by norm_num
    rw [h1, h2] at hd
    rcases mem_rel1.mp hd.1 with ⟨j, hj, h⟩ | ⟨s, u, -, h⟩
    · have h3 : j = y / 6 := congrArg Prod.snd h
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      omega
    · have h3 : 1 + (s * d + u) = 0 := congrArg Prod.fst h
      omega
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e1 (Finset.mem_range.mp hj), c1 j⟩

lemma inRun_q5 : (graph d).inRun 5 0 = (range d).image (fun j => 6 * j + 4) := by
  ext y
  rw [(graph d).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel d) hE
    have ha : y % 6 = 4 := by omega
    have h2 : (5 : ℕ) / 6 = 0 := by norm_num
    rw [ha, h2] at hd
    rcases mem_rel4.mp hd.1 with ⟨j, hj, h⟩ | ⟨s, u, -, h⟩
    · have h3 : j = y / 6 := congrArg Prod.fst h
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      omega
    · have h3 : 1 + (s * d + u) = 0 := congrArg Prod.snd h
      omega
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e4 (Finset.mem_range.mp hj), c4 j⟩

lemma outRun_q5 : (graph d).outRun 5 0 = (range d).image (fun s => 6 * s) := by
  ext y
  rw [(graph d).mem_outRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel d) hE
    have h1 : (5 : ℕ) % 6 = 5 := by norm_num
    have h2 : (5 : ℕ) / 6 = 0 := by norm_num
    rw [h1, h2] at hd
    rcases mem_rel5.mp hd.1 with ⟨s, hs, h⟩ | ⟨s, u, -, h⟩
    · have h3 : s = y / 6 := congrArg Prod.snd h
      refine ⟨s, Finset.mem_range.mpr hs, ?_⟩
      omega
    · have h3 : 1 + (s * d + u) = 0 := congrArg Prod.fst h
      omega
  · rintro ⟨s, hs, rfl⟩
    exact ⟨e5 (Finset.mem_range.mp hs), c5 s⟩

lemma inRun_x2 {j : ℕ} (hj : j < d) : (graph d).inRun (6 * j + 2) 0 ⊆ {1} := by
  intro y hy
  obtain ⟨hE, -⟩ := (graph d).mem_inRun.mp hy
  have hd := decode (R := rel d) hE
  have ha : y % 6 = 1 := by omega
  have h2 : (6 * j + 2) / 6 = j := by omega
  rw [ha, h2] at hd
  rw [Finset.mem_singleton]
  rcases mem_rel1.mp hd.1 with ⟨j', -, h⟩ | ⟨s, u, -, h⟩
  · have h3 : 0 = y / 6 := congrArg Prod.fst h
    omega
  · have h3 : d + (s * d + u) = j := congrArg Prod.snd h
    omega

lemma outRun_x2 {j : ℕ} (hj : j < d) :
    (graph d).outRun (6 * j + 2) 0 ⊆ (range d).image (fun u => 6 * (j * d + u) + 3) := by
  intro y hy
  obtain ⟨hE, -⟩ := (graph d).mem_outRun.mp hy
  have hd := decode (R := rel d) hE
  have h1 : (6 * j + 2) % 6 = 2 := by omega
  have h2 : (6 * j + 2) / 6 = j := by omega
  rw [h1, h2] at hd
  rw [Finset.mem_image]
  rcases mem_rel2.mp hd.1 with ⟨j', u, ⟨-, hu⟩, h⟩ | ⟨s, u, -, h⟩
  · have h3 : j' = j := congrArg Prod.fst h
    have h4 : j' * d + u = y / 6 := congrArg Prod.snd h
    rw [h3] at h4
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    omega
  · have h3 : d + (s * d + u) = j := congrArg Prod.fst h
    omega

lemma inRun_x4 {j : ℕ} (hj : j < d) :
    (graph d).inRun (6 * j + 4) 0 ⊆ (range d).image (fun u => 6 * (j * d + u) + 3) := by
  intro y hy
  obtain ⟨hE, -⟩ := (graph d).mem_inRun.mp hy
  have hd := decode (R := rel d) hE
  have ha : y % 6 = 3 := by omega
  have h2 : (6 * j + 4) / 6 = j := by omega
  rw [ha, h2] at hd
  rw [Finset.mem_image]
  rcases mem_rel3.mp hd.1 with ⟨j', u, ⟨-, hu⟩, h⟩ | ⟨s, u, -, h⟩
  · have h3 : j' * d + u = y / 6 := congrArg Prod.fst h
    have h4 : j' = j := congrArg Prod.snd h
    rw [h4] at h3
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    omega
  · have h3 : d + (s * d + u) = j := congrArg Prod.snd h
    omega

lemma outRun_x4 {j : ℕ} (hj : j < d) : (graph d).outRun (6 * j + 4) 0 ⊆ {5} := by
  intro y hy
  obtain ⟨hE, -⟩ := (graph d).mem_outRun.mp hy
  have hd := decode (R := rel d) hE
  have h1 : (6 * j + 4) % 6 = 4 := by omega
  have h2 : (6 * j + 4) / 6 = j := by omega
  rw [h1, h2] at hd
  rw [Finset.mem_singleton]
  rcases mem_rel4.mp hd.1 with ⟨j', -, h⟩ | ⟨s, u, -, h⟩
  · have h3 : 0 = y / 6 := congrArg Prod.snd h
    omega
  · have h3 : d + (s * d + u) = j := congrArg Prod.fst h
    omega

lemma inRun_z0 (hd1 : 1 ≤ d) : (graph d).inRun 3 0 ⊆ {2} := by
  intro y hy
  obtain ⟨hE, -⟩ := (graph d).mem_inRun.mp hy
  have hd := decode (R := rel d) hE
  have ha : y % 6 = 2 := by omega
  have h2 : (3 : ℕ) / 6 = 0 := by norm_num
  rw [ha, h2] at hd
  have hdd : 1 ≤ d * d := Nat.mul_pos hd1 hd1
  rw [Finset.mem_singleton]
  rcases mem_rel2.mp hd.1 with ⟨j, u, -, h⟩ | ⟨s, u, -, h⟩
  · have h3 : j = y / 6 := congrArg Prod.fst h
    have h4 : j * d + u = 0 := congrArg Prod.snd h
    have hj : j * d = 0 := by omega
    rcases Nat.mul_eq_zero.mp hj with hj0 | hd0
    · omega
    · omega
  · have h3 : d * d + (s * d + u) = 0 := congrArg Prod.snd h
    omega

lemma outRun_z0 (hd1 : 1 ≤ d) : (graph d).outRun 3 0 ⊆ {4} := by
  intro y hy
  obtain ⟨hE, -⟩ := (graph d).mem_outRun.mp hy
  have hd := decode (R := rel d) hE
  have h1 : (3 : ℕ) % 6 = 3 := by norm_num
  have h2 : (3 : ℕ) / 6 = 0 := by norm_num
  rw [h1, h2] at hd
  have hdd : 1 ≤ d * d := Nat.mul_pos hd1 hd1
  rw [Finset.mem_singleton]
  rcases mem_rel3.mp hd.1 with ⟨j, u, -, h⟩ | ⟨s, u, -, h⟩
  · have h3 : j * d + u = 0 := congrArg Prod.fst h
    have h4 : j = y / 6 := congrArg Prod.snd h
    have hj : j * d = 0 := by omega
    rcases Nat.mul_eq_zero.mp hj with hj0 | hd0
    · omega
    · omega
  · have h3 : d * d + (s * d + u) = 0 := congrArg Prod.fst h
    omega

lemma inRun_v0 : (graph d).inRun 0 0 ⊆ {5} := by
  intro y hy
  obtain ⟨hE, hc⟩ := (graph d).mem_inRun.mp hy
  have hd := decode (R := rel d) hE
  have ha : y % 6 = 5 := by omega
  have h2 : (0 : ℕ) / 6 = 0 := by norm_num
  rw [ha, h2] at hd
  rw [Finset.mem_singleton]
  rcases mem_rel5.mp hd.1 with ⟨s, -, h⟩ | ⟨s, u, -, h⟩
  · have h3 : 0 = y / 6 := congrArg Prod.fst h
    omega
  · have h3 : 1 + (s * d + u) = y / 6 := congrArg Prod.fst h
    rw [chainOf_eq] at hc
    dsimp only at hc
    rw [ha, ← h3] at hc
    simp [ch] at hc

lemma outRun_v0 : (graph d).outRun 0 0 ⊆ {1} := by
  intro y hy
  obtain ⟨hE, hc⟩ := (graph d).mem_outRun.mp hy
  have hd := decode (R := rel d) hE
  have h1 : (0 : ℕ) % 6 = 0 := by norm_num
  have h2 : (0 : ℕ) / 6 = 0 := by norm_num
  rw [h1, h2] at hd
  rw [Finset.mem_singleton]
  rcases mem_rel0.mp hd.1 with ⟨s, -, h⟩ | ⟨s, u, -, h⟩
  · have h3 : 0 = y / 6 := congrArg Prod.snd h
    omega
  · have h3 : 1 + (s * d + u) = y / 6 := congrArg Prod.snd h
    rw [chainOf_eq] at hc
    dsimp only at hc
    rw [← h3] at hc
    simp [ch] at hc

/-- The hub wedge at domain 1 has local degree `2 d`. -/
lemma localDeg_q1 : (graph d).localDeg q1.1 q1.2.1 q1.2.2 = 2 * d := by
  change ((graph d).inRun 1 0).card + ((graph d).outRun 1 0).card = 2 * d
  have i1 : Function.Injective (fun s : ℕ => 6 * s) := by
    intro a b h
    have h' : 6 * a = 6 * b := h
    omega
  have i2 : Function.Injective (fun j : ℕ => 6 * j + 2) := by
    intro a b h
    have h' : 6 * a + 2 = 6 * b + 2 := h
    omega
  rw [inRun_q1, outRun_q1, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2, Finset.card_range]
  omega

/-- The hub wedge at domain 5 has local degree `2 d`. -/
lemma localDeg_q5 : (graph d).localDeg q5.1 q5.2.1 q5.2.2 = 2 * d := by
  change ((graph d).inRun 5 0).card + ((graph d).outRun 5 0).card = 2 * d
  have i1 : Function.Injective (fun j : ℕ => 6 * j + 4) := by
    intro a b h
    have h' : 6 * a + 4 = 6 * b + 4 := h
    omega
  have i2 : Function.Injective (fun s : ℕ => 6 * s) := by
    intro a b h
    have h' : 6 * a = 6 * b := h
    omega
  rw [inRun_q5, outRun_q5, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2, Finset.card_range]
  omega

lemma localDeg_x2 {j : ℕ} (hj : j < d) : (graph d).localDeg (6 * j + 2) 0 0 ≤ d + 1 := by
  change ((graph d).inRun (6 * j + 2) 0).card + ((graph d).outRun (6 * j + 2) 0).card ≤ d + 1
  have h1 := Finset.card_le_card (inRun_x2 hj)
  have h2 := le_trans (Finset.card_le_card (outRun_x2 hj)) Finset.card_image_le
  rw [Finset.card_singleton] at h1
  rw [Finset.card_range] at h2
  omega

lemma localDeg_x4 {j : ℕ} (hj : j < d) : (graph d).localDeg (6 * j + 4) 0 0 ≤ d + 1 := by
  change ((graph d).inRun (6 * j + 4) 0).card + ((graph d).outRun (6 * j + 4) 0).card ≤ d + 1
  have h1 := le_trans (Finset.card_le_card (inRun_x4 hj)) Finset.card_image_le
  have h2 := Finset.card_le_card (outRun_x4 hj)
  rw [Finset.card_range] at h1
  rw [Finset.card_singleton] at h2
  omega

lemma localDeg_z0 (hd1 : 1 ≤ d) : (graph d).localDeg 3 0 0 ≤ 2 := by
  change ((graph d).inRun 3 0).card + ((graph d).outRun 3 0).card ≤ 2
  have h1 := Finset.card_le_card (inRun_z0 hd1)
  have h2 := Finset.card_le_card (outRun_z0 hd1)
  rw [Finset.card_singleton] at h1 h2
  omega

lemma localDeg_v0 : (graph d).localDeg 0 0 0 ≤ 2 := by
  change ((graph d).inRun 0 0).card + ((graph d).outRun 0 0).card ≤ 2
  have h1 := Finset.card_le_card (inRun_v0 (d := d))
  have h2 := Finset.card_le_card (outRun_v0 (d := d))
  rw [Finset.card_singleton] at h1 h2
  omega

/-- Every middle value is a second-level state of the domain-1 hub wedge's forward half. -/
lemma wf2_q1 {D : Finset (ℕ × Fin 2 × Fin 2)} {j u : ℕ} (hj : j < d) (hu : u < d)
    (hD : ((6 * j + 2, 0, 0) : ℕ × Fin 2 × Fin 2) ∉ D) :
    ((6 * (j * d + u) + 3, 0) : ℕ × Fin 2) ∈ (graph d).wf2 D q1 := by
  unfold ChainGraph.wf2
  rw [ChainGraph.mem_fstep]
  refine ⟨(6 * j + 2, 0), ?_, e2 hj hu, c2 j u, hD⟩
  unfold ChainGraph.wf1
  exact Finset.mem_image.mpr ⟨6 * j + 2, (graph d).mem_outRun.mpr ⟨e1 hj, c1 j⟩, rfl⟩

/-- Every middle value is a second-level state of the domain-5 hub wedge's backward half. -/
lemma wb2_q5 {D : Finset (ℕ × Fin 2 × Fin 2)} {j u : ℕ} (hj : j < d) (hu : u < d)
    (hD : ((6 * j + 4, 0, 0) : ℕ × Fin 2 × Fin 2) ∉ D) :
    ((6 * (j * d + u) + 3, 0) : ℕ × Fin 2) ∈ (graph d).wb2 D q5 := by
  unfold ChainGraph.wb2
  rw [ChainGraph.mem_bstep]
  refine ⟨(6 * j + 4, 0), ?_, e3 hj hu, c3 j u, hD⟩
  unfold ChainGraph.wb1
  exact Finset.mem_image.mpr ⟨6 * j + 4, (graph d).mem_inRun.mpr ⟨e4 hj, c4 j⟩, rfl⟩

/-- The middle values as states: `d^2` of them. -/
lemma card_middle :
    ((range d ×ˢ range d).image
      (fun x => ((6 * (x.1 * d + x.2) + 3, 0) : ℕ × Fin 2))).card = d * d := by
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := radix_inj (a := x.1) (a' := y.1) hx.2 hy.2 (by omega)
  exact Prod.ext h1 h2

/-- The done sets the first hub wedge sees: every wedge in them has local degree at least
`2 d`, and neither hub wedge is among them. -/
def EarlyDone (d : ℕ) (D : Finset (ℕ × Fin 2 × Fin 2)) : Prop :=
  ∀ q ∈ D, 2 * d ≤ (graph d).localDeg q.1 q.2.1 q.2.2 ∧ q ≠ q1 ∧ q ≠ q5

lemma notMem_x2 {D : Finset (ℕ × Fin 2 × Fin 2)} (hD : EarlyDone d D) (hd : 2 ≤ d) {j : ℕ}
    (hj : j < d) :
    ((6 * j + 2, 0, 0) : ℕ × Fin 2 × Fin 2) ∉ D := fun h => by
  have h1 : 2 * d ≤ (graph d).localDeg (6 * j + 2) 0 0 := (hD _ h).1
  have h2 := localDeg_x2 hj
  omega

lemma notMem_x4 {D : Finset (ℕ × Fin 2 × Fin 2)} (hD : EarlyDone d D) (hd : 2 ≤ d) {j : ℕ}
    (hj : j < d) :
    ((6 * j + 4, 0, 0) : ℕ × Fin 2 × Fin 2) ∉ D := fun h => by
  have h1 : 2 * d ≤ (graph d).localDeg (6 * j + 4) 0 0 := (hD _ h).1
  have h2 := localDeg_x4 hj
  omega

lemma notMem_z0 {D : Finset (ℕ × Fin 2 × Fin 2)} (hD : EarlyDone d D) (hd : 2 ≤ d) :
    ((3, 0, 0) : ℕ × Fin 2 × Fin 2) ∉ D := fun h => by
  have h1 : 2 * d ≤ (graph d).localDeg 3 0 0 := (hD _ h).1
  have h2 := localDeg_z0 (d := d) (by omega)
  omega

lemma notMem_v0 {D : Finset (ℕ × Fin 2 × Fin 2)} (hD : EarlyDone d D) (hd : 2 ≤ d) :
    ((0, 0, 0) : ℕ × Fin 2 × Fin 2) ∉ D := fun h => by
  have h1 : 2 * d ≤ (graph d).localDeg 0 0 0 := (hD _ h).1
  have h2 := localDeg_v0 (d := d)
  omega

/-- The hub wedge at domain 1 costs at least `2 d^2` after an early done set. -/
theorem cost_q1 (hd : 2 ≤ d) {D : Finset (ℕ × Fin 2 × Fin 2)} (hD : EarlyDone d D) :
    2 * (d * d) ≤ (graph d).wedgeCost D q1 := by
  have hd0 : 0 < d := by omega
  have h5 : q5 ∉ D := fun h => (hD _ h).2.2 rfl
  have f3 : ((4, 0) : ℕ × Fin 2) ∈ (graph d).wf3 D q1 := by
    unfold ChainGraph.wf3
    rw [ChainGraph.mem_fstep]
    have hm := wf2_q1 (D := D) hd0 hd0 (notMem_x2 hD hd hd0)
    have he := e3 (d := d) hd0 hd0
    have hc := c3 (d := d) 0 0
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hm he hc
    exact ⟨(3, 0), hm, he, hc, notMem_z0 hD hd⟩
  have b3 : ((4, 0) : ℕ × Fin 2) ∈ (graph d).wb3 D q1 := by
    unfold ChainGraph.wb3 ChainGraph.wb2
    rw [ChainGraph.mem_bstep]
    refine ⟨(5, 0), ?_, by simpa using e4 (d := d) hd0, by simpa using c4 (d := d) 0, h5⟩
    rw [ChainGraph.mem_bstep]
    refine ⟨(0, 0), ?_, by simpa using e5 (d := d) hd0, by simpa using c5 (d := d) 0,
      notMem_v0 hD hd⟩
    unfold ChainGraph.wb1
    exact Finset.mem_image.mpr ⟨0, (graph d).mem_inRun.mpr
      ⟨by simpa using e0 (d := d) hd0, by simpa using c0 (d := d) 0⟩, rfl⟩
  have hp : ((4, 0, 0) : ℕ × Fin 2 × Fin 2) ∈ (graph d).products D q1 :=
    ChainGraph.mem_products f3 b3 (by simpa using notMem_x4 hD hd hd0)
  have hsub : (range d ×ˢ range d).image
      (fun x => ((6 * (x.1 * d + x.2) + 3, 0) : ℕ × Fin 2)) ⊆ (graph d).wf2 D q1 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    exact wf2_q1 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2)
      (notMem_x2 hD hd (Finset.mem_range.mp h1))
  have hc1 := Finset.card_le_card hsub
  rw [card_middle] at hc1
  have hc2 := ChainGraph.two_wf2_le_cost (G := graph d) ⟨_, hp⟩
  omega

/-- The hub wedge at domain 5 costs at least `2 d^2` after an early done set. -/
theorem cost_q5 (hd : 2 ≤ d) {D : Finset (ℕ × Fin 2 × Fin 2)} (hD : EarlyDone d D) :
    2 * (d * d) ≤ (graph d).wedgeCost D q5 := by
  have hd0 : 0 < d := by omega
  have h1' : q1 ∉ D := fun h => (hD _ h).2.1 rfl
  have b3 : ((2, 0) : ℕ × Fin 2) ∈ (graph d).wb3 D q5 := by
    unfold ChainGraph.wb3
    rw [ChainGraph.mem_bstep]
    have hm := wb2_q5 (D := D) hd0 hd0 (notMem_x4 hD hd hd0)
    have he := e2 (d := d) hd0 hd0
    have hc := c2 (d := d) 0 0
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hm he hc
    exact ⟨(3, 0), hm, he, hc, notMem_z0 hD hd⟩
  have f3 : ((2, 0) : ℕ × Fin 2) ∈ (graph d).wf3 D q5 := by
    unfold ChainGraph.wf3 ChainGraph.wf2
    rw [ChainGraph.mem_fstep]
    refine ⟨(1, 0), ?_, by simpa using e1 (d := d) hd0, by simpa using c1 (d := d) 0, h1'⟩
    rw [ChainGraph.mem_fstep]
    refine ⟨(0, 0), ?_, by simpa using e0 (d := d) hd0, by simpa using c0 (d := d) 0,
      notMem_v0 hD hd⟩
    unfold ChainGraph.wf1
    exact Finset.mem_image.mpr ⟨0, (graph d).mem_outRun.mpr
      ⟨by simpa using e5 (d := d) hd0, by simpa using c5 (d := d) 0⟩, rfl⟩
  have hp : ((2, 0, 0) : ℕ × Fin 2 × Fin 2) ∈ (graph d).products D q5 :=
    ChainGraph.mem_products f3 b3 (by simpa using notMem_x2 hD hd hd0)
  have hsub : (range d ×ˢ range d).image
      (fun x => ((6 * (x.1 * d + x.2) + 3, 0) : ℕ × Fin 2)) ⊆ (graph d).wb2 D q5 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    exact wb2_q5 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2)
      (notMem_x4 hD hd (Finset.mem_range.mp h1))
  have hc1 := Finset.card_le_card hsub
  rw [card_middle] at hc1
  have hc2 := ChainGraph.two_wb2_le_cost (G := graph d) ⟨_, hp⟩
  omega

/-- R5: in any order `pos` of a set `H` of wedges holding both hub wedges, non-increasing in
local degree, the hub wedge processed first, with every wedge before it done, has local degree
`2 d` and costs at least `2 d^2`, `d / 2` times `W L` with `W = 2`. -/
theorem first_hub_wedge (hd : 2 ≤ d) (H : Finset (ℕ × Fin 2 × Fin 2))
    (pos : ℕ × Fin 2 × Fin 2 → ℕ) (h1 : q1 ∈ H) (h5 : q5 ∈ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph d).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph d).localDeg q.1 q.2.1 q.2.2) :
    ∃ h, (h = q1 ∨ h = q5) ∧ pos h ≤ pos q1 ∧ pos h ≤ pos q5 ∧
      (graph d).localDeg h.1 h.2.1 h.2.2 = 2 * d ∧
      2 * (d * d) ≤ (graph d).wedgeCost (H.filter (fun q => pos q < pos h)) h := by
  rcases le_or_gt (pos q1) (pos q5) with hle | hlt
  · refine ⟨q1, Or.inl rfl, le_refl _, hle, localDeg_q1, cost_q1 hd ?_⟩
    intro q hq
    obtain ⟨hqH, hqp⟩ := Finset.mem_filter.mp hq
    have h2 := hmono q hqH q1 h1 hqp
    rw [localDeg_q1] at h2
    refine ⟨h2, fun h => ?_, fun h => ?_⟩
    · rw [h] at hqp
      exact lt_irrefl _ hqp
    · rw [h] at hqp
      omega
  · refine ⟨q5, Or.inr rfl, hlt.le, le_refl _, localDeg_q5, cost_q5 hd ?_⟩
    intro q hq
    obtain ⟨hqH, hqp⟩ := Finset.mem_filter.mp hq
    have h2 := hmono q hqH q5 h5 hqp
    rw [localDeg_q5] at h2
    refine ⟨h2, fun h => ?_, fun h => ?_⟩
    · rw [h] at hqp
      omega
    · rw [h] at hqp
      exact lt_irrefl _ hqp

/-- No constant `C` bounds every high wedge's product by `C W L`: on the hub with
`d = 4 C + 2`, the first hub wedge costs more than `C W L = 4 C d`. -/
theorem hub_not_linear (C : ℕ) :
    ∃ d, 2 ≤ d ∧ ∀ (H : Finset (ℕ × Fin 2 × Fin 2)) (pos : ℕ × Fin 2 × Fin 2 → ℕ),
      q1 ∈ H → q5 ∈ H →
      (∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
        (graph d).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph d).localDeg q.1 q.2.1 q.2.2) →
      ∃ h, (h = q1 ∨ h = q5) ∧ C * (2 * (graph d).localDeg h.1 h.2.1 h.2.2) <
        (graph d).wedgeCost (H.filter (fun q => pos q < pos h)) h := by
  refine ⟨4 * C + 2, by omega, fun H pos h1 h5 hmono => ?_⟩
  obtain ⟨h, hh, -, -, hloc, hcost⟩ :=
    first_hub_wedge (d := 4 * C + 2) (by omega) H pos h1 h5 hmono
  refine ⟨h, hh, ?_⟩
  rw [hloc]
  nlinarith

end HubWedge

end BaseMonoidLattice
