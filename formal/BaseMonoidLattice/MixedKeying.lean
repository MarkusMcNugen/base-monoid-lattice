/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.JointClosers
public import BaseMonoidLattice.ClusterRows

/-!
# R18: the value keyed per value is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R18. The value keyed per value (`startkey_value` of
`tools/multi_base/multi_base_hexagon_startkey.py`, mode 'mixed') prices, at each value's turn,
three joins against the nodes already shared, start-keyed, opposite-rest and joint, and keeps the
cheapest. A content a value makes is new at its turn when no value before it can have made it:
start-keyed U contents with rest entries come only from start-keying, under their key (`ukeys`);
B contents only from opposite-rest (`bkeys`); and a U content without rest entries names in its
P nodes only starts of the value that made it (`preds`). `startNew`, `jointNew` and `oppNew`
count such contents at a value, one plus two per entry each, and `mixedLB` sums over the values
the cheapest of the three: a lower bound on the value's shared nodes.

The family (`multi_base_hexagon_probe.py mixedfamily`): `M = Q (2 l)^2` holders, holder `a` at
`a (2 l + 1)`, are at once R8's alphas, sharing its `(2 k)^2` hubs of `r` meeting values, and the
holders of `Q` disjoint copies of R9's cluster family. Start-keying and joint keying pay R8's
contents, keyed by the holder's closer set, and opposite-rest pays R9's private B contents. With
`k = l`, `Q = k^2` and `r = 2^k` the holders' cheapest keyings exceed `C (4 k + 1)^2 N` once
`k ≥ 24 C + 30` (`mixed_not_quadratic`), in any order non-increasing in degree, for the stated
cover of `2 k + 2 l + 1` chains.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The values with a tuple into `u`. -/
noncomputable def preds (u : V) : Finset V := by
  classical
  exact (G.E.filter (fun e => e.2 = u)).image Prod.fst

lemma mem_preds {u x : V} : x ∈ G.preds u ↔ (x, u) ∈ G.E := by
  classical
  unfold preds
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, h⟩, rfl⟩
    have h' : (e.1, u) = e := Prod.ext rfl h.symm
    rwa [h']
  · intro h
    exact ⟨(x, u), ⟨h, rfl⟩, rfl⟩

/-- The joint value's U contents at `v`'s turn that hold an entry. -/
noncomputable def jointKeys (pos : V → ℕ) (v : V) : Finset (V × Finset (V × Finset V)) := by
  classical
  exact ((G.fwdMeet (G.liveAt pos (pos v)) v).image
    (fun z => (z, jointU (G.liveAt pos (pos v)) v z))).filter (fun k => k.2.Nonempty)

lemma mem_jointKeys {pos : V → ℕ} {v z : V} (hz : z ∈ G.fwdMeet (G.liveAt pos (pos v)) v)
    (hne : (jointU (G.liveAt pos (pos v)) v z).Nonempty) :
    (z, jointU (G.liveAt pos (pos v)) v z) ∈ G.jointKeys pos v := by
  classical
  unfold jointKeys
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, hne⟩

/-- The start-keyed U contents `v` makes at its turn that no value before it makes, one plus two
per entry each. -/
noncomputable def startNew (pos : V → ℕ) (v : V) : ℕ := by
  classical
  exact ∑ k ∈ (G.ukeys pos v).filter (fun k => ∀ u, pos u < pos v → k ∉ G.ukeys pos u),
    (2 * k.2.card + 1)

/-- The joint U contents `v` makes at its turn whose starts all feed no value before it, one plus
two per entry each. -/
noncomputable def jointNew (pos : V → ℕ) (v : V) : ℕ := by
  classical
  exact ∑ k ∈ (G.jointKeys pos v).filter
    (fun k => ∀ u, pos u < pos v → ¬ k.2.biUnion Prod.snd ⊆ G.preds u), (2 * k.2.card + 1)

/-- The B contents `v` makes at its turn that no value before it makes, one plus two per entry
each. -/
noncomputable def oppNew (pos : V → ℕ) (v : V) : ℕ := by
  classical
  exact ∑ B ∈ (G.bkeys pos v).filter (fun B => ∀ u, pos u < pos v → B ∉ G.bkeys pos u),
    (2 * B.card + 1)

/-- The cheapest of the three keyings' new contents, summed over the values. -/
noncomputable def mixedLB (pos : V → ℕ) : ℕ :=
  ∑ v ∈ G.support, min (G.startNew pos v) (min (G.jointNew pos v) (G.oppNew pos v))

lemma sum_le_startNew (pos : V → ℕ) (v : V) (K : Finset (V × Finset V))
    (hK : ∀ k ∈ K, k ∈ G.ukeys pos v ∧ ∀ u, pos u < pos v → k ∉ G.ukeys pos u) :
    ∑ k ∈ K, (2 * k.2.card + 1) ≤ G.startNew pos v := by
  classical
  unfold startNew
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro k hk
  rw [Finset.mem_filter]
  exact hK k hk

lemma sum_le_jointNew (pos : V → ℕ) (v : V) (K : Finset (V × Finset (V × Finset V)))
    (hK : ∀ k ∈ K, k ∈ G.jointKeys pos v ∧
      ∀ u, pos u < pos v → ¬ k.2.biUnion Prod.snd ⊆ G.preds u) :
    ∑ k ∈ K, (2 * k.2.card + 1) ≤ G.jointNew pos v := by
  classical
  unfold jointNew
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro k hk
  rw [Finset.mem_filter]
  exact hK k hk

lemma sum_le_oppNew (pos : V → ℕ) (v : V) (K : Finset (Finset (V × Finset V)))
    (hK : ∀ B ∈ K, B ∈ G.bkeys pos v ∧ ∀ u, pos u < pos v → B ∉ G.bkeys pos u) :
    ∑ B ∈ K, (2 * B.card + 1) ≤ G.oppNew pos v := by
  classical
  unfold oppNew
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro B hB
  rw [Finset.mem_filter]
  exact hK B hB

lemma sum_le_mixedLB (pos : V → ℕ) (S : Finset V) (hS : S ⊆ G.support) :
    ∑ v ∈ S, min (G.startNew pos v) (min (G.jointNew pos v) (G.oppNew pos v)) ≤
      G.mixedLB pos :=
  Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

lemma mem_E_of_liveAt {pos : V → ℕ} {t : ℕ} {e : V × V} (h : e ∈ G.liveAt pos t) : e ∈ G.E :=
  G.pass_subset (G.mem_liveAt.mp h).1

/-- The rest starts of a U key feed the value that made it. -/
lemma preds_of_mem_ukeys {pos : V → ℕ} {v : V} {key : V × Finset V} (h : key ∈ G.ukeys pos v) :
    ∀ x ∈ key.2, (x, v) ∈ G.E := by
  classical
  unfold ukeys at h
  obtain ⟨hk, -⟩ := Finset.mem_filter.mp h
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hk
  intro x hx
  obtain ⟨hr, -⟩ := G.mem_rset.mp hx
  obtain ⟨hl, -, -⟩ := G.mem_restStarts.mp hr
  exact G.mem_E_of_liveAt hl

lemma of_mem_bkeys {pos : V → ℕ} {v : V} {B : Finset (V × Finset V)} (h : B ∈ G.bkeys pos v) :
    ∃ y2 x5, y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v ∧
      x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧ G.bnode (G.liveAt pos (pos v)) y2 x5 = B := by
  classical
  unfold bkeys at h
  obtain ⟨hB, -⟩ := Finset.mem_filter.mp h
  obtain ⟨⟨y2, x5⟩, hp, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  exact ⟨y2, x5, h1, h2, rfl⟩

/-- A value with a forward two-step value has an out-tuple. -/
lemma out_of_mem_fwdTwo {A : Finset (V × V)} {v y2 : V} (h : y2 ∈ G.fwdTwo A v) :
    ∃ y1, (v, y1) ∈ A := by
  classical
  unfold fwdTwo at h
  obtain ⟨y1, hy1, -⟩ := mem_fwd1.mp h
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨heA, he1, -⟩ := Finset.mem_filter.mp he
  refine ⟨e.2, ?_⟩
  rw [← he1]
  exact heA

/-- The starts a joint content names, when every entry names the same set. -/
lemma names_eq {J : Finset (V × Finset V)} {S : Finset V} (hne : J.Nonempty)
    (h : ∀ p ∈ J, p.2 = S) : J.biUnion Prod.snd = S := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hx⟩
    rw [h p hp] at hx
    exact hx
  · intro hx
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, hp, by rw [h p hp]; exact hx⟩

end ChainGraph

namespace MixedKeying

open ChainGraph SixDomains SubsetClosers

/-- Holders per copy of the cluster family. -/
def H (l : ℕ) : ℕ := 2 * l * (2 * l)

/-- The holders. -/
def M (l Q : ℕ) : ℕ := Q * H l

/-- The sets per segment of a copy. -/
def X (l : ℕ) : ℕ := 2 ^ l

/-- A copy's rest starts. -/
def X5 (l : ℕ) : ℕ := H l * (2 * l)

/-- A copy's values `y1`. -/
def P0 (l : ℕ) : ℕ := H l + 2 * l

/-- A copy's two-step values. -/
def T (l : ℕ) : ℕ := 2 * l * X l

/-- A copy's values of the fourth domain. -/
def F (l : ℕ) : ℕ := 2 * l * X5 l

/-- R8's first steps, below the copies' values `y1`. -/
def Y1 (k l Q : ℕ) : ℕ := 4 * k * M l Q

/-- R8's hubs. -/
def T0 (k : ℕ) : ℕ := 2 * k * (2 * k)

/-- R8's meeting values. -/
def Z0 (k r : ℕ) : ℕ := T0 k * r

/-- R8's values of the fourth domain. -/
def F0 (k : ℕ) : ℕ := 2 * k * (2 * k) * (2 * k)

/-- The base of the padding. -/
def PB (k l Q : ℕ) : ℕ := Y1 k l Q + Q * P0 l

/-- A degree no value outside the holders' domain exceeds. -/
def top (k l Q r : ℕ) : ℕ := 2 * M l Q + r + X l + X5 l + F0 k + 2 * k + 3 * l + 3

/-- A holder's padding run. -/
def pad (k l Q r : ℕ) : ℕ := top k l Q r + 1

/-- Relation `i` of the family. -/
def rel (k l Q r : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range (M l Q) ×ˢ range (2 * k)) ×ˢ range 2).image
        (fun x => (x.1.1 * (2 * l + 1), 2 * (x.1.2 * M l Q + x.1.1) + x.2)) ∪
      ((range Q ×ˢ range (H l)) ×ˢ range (2 * l)).image
        (fun x => ((x.1.1 * H l + x.1.2) * (2 * l + 1), Y1 k l Q + x.1.1 * P0 l + x.1.2 + x.2)) ∪
      (range (M l Q) ×ˢ range (pad k l Q r)).image
        (fun x => (x.1 * (2 * l + 1), PB k l Q + x.1 * pad k l Q r + x.2))
  | 1 => (((range (2 * k) ×ˢ range (M l Q)) ×ˢ range 2) ×ˢ range (2 * k)).image
        (fun x => (2 * (x.1.1.1 * M l Q + x.1.1.2) + x.1.2, x.1.1.1 * (2 * k) + x.2)) ∪
      ((range Q ×ˢ range (P0 l)) ×ˢ range (X l)).image
        (fun x => (Y1 k l Q + x.1.1 * P0 l + x.1.2,
          T0 k + x.1.1 * T l + x.1.2 % (2 * l) * X l + x.2))
  | 2 => (range (T0 k) ×ˢ range r).image (fun x => (x.1, x.1 * r + x.2)) ∪
      (((range Q ×ˢ range (2 * l)) ×ˢ range (X l)) ×ˢ range l).image
        (fun x => (T0 k + x.1.1.1 * T l + x.1.1.2 * X l + x.1.2,
          Z0 k r + x.1.1.1 * H l + closer x.1.2 x.2 * (2 * l) + x.1.1.2))
  | 3 => ((range (T0 k) ×ˢ range r) ×ˢ range (2 * k)).image
        (fun x => (x.1.1 * r + x.1.2, x.1.1 * (2 * k) + x.2)) ∪
      (((range Q ×ˢ range (2 * l)) ×ˢ range (2 * l)) ×ˢ range (X5 l)).image
        (fun x => (Z0 k r + x.1.1.1 * H l + x.1.1.2 * (2 * l) + x.1.2,
          F0 k + x.1.1.1 * F l + x.1.1.2 * X5 l + x.2))
  | 4 => range (F0 k) ×ˢ range (2 * k) ∪
      ((range Q ×ˢ range (2 * l)) ×ˢ range (X5 l)).image
        (fun x => (F0 k + x.1.1 * F l + x.1.2 * X5 l + x.2, 2 * k + x.1.1 * X5 l + x.2))
  | 5 => (range (M l Q) ×ˢ range k).image (fun x => (closer x.1 x.2, x.1 * (2 * l + 1))) ∪
      (range (2 * k)).image (fun j => (j, M l Q * (2 * l + 1) + j)) ∪
      (range (M l Q) ×ˢ range (2 * l)).image
        (fun x => (2 * k + x.1 * (2 * l) + x.2, x.1 * (2 * l + 1))) ∪
      (range (M l Q) ×ˢ range (2 * l)).image
        (fun x => (2 * k + x.1 * (2 * l) + x.2, x.1 * (2 * l + 1) + 1 + x.2))
  | _ => ∅

variable {k l Q r : ℕ}

lemma mem_rel0 {t : ℕ × ℕ} : t ∈ rel k l Q r 0 ↔
    ((∃ a c e, ((a < M l Q ∧ c < 2 * k) ∧ e < 2) ∧
        (a * (2 * l + 1), 2 * (c * M l Q + a) + e) = t) ∨
      (∃ q m c, ((q < Q ∧ m < H l) ∧ c < 2 * l) ∧
        ((q * H l + m) * (2 * l + 1), Y1 k l Q + q * P0 l + m + c) = t)) ∨
    (∃ a p, (a < M l Q ∧ p < pad k l Q r) ∧
      (a * (2 * l + 1), PB k l Q + a * pad k l Q r + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {t : ℕ × ℕ} : t ∈ rel k l Q r 1 ↔
    (∃ c a e c2, (((c < 2 * k ∧ a < M l Q) ∧ e < 2) ∧ c2 < 2 * k) ∧
      (2 * (c * M l Q + a) + e, c * (2 * k) + c2) = t) ∨
    (∃ q y p, ((q < Q ∧ y < P0 l) ∧ p < X l) ∧
      (Y1 k l Q + q * P0 l + y, T0 k + q * T l + y % (2 * l) * X l + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {t : ℕ × ℕ} : t ∈ rel k l Q r 2 ↔
    (∃ h u, (h < T0 k ∧ u < r) ∧ (h, h * r + u) = t) ∨
    (∃ q s p i, (((q < Q ∧ s < 2 * l) ∧ p < X l) ∧ i < l) ∧
      (T0 k + q * T l + s * X l + p, Z0 k r + q * H l + closer p i * (2 * l) + s) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {t : ℕ × ℕ} : t ∈ rel k l Q r 3 ↔
    (∃ h u c, ((h < T0 k ∧ u < r) ∧ c < 2 * k) ∧ (h * r + u, h * (2 * k) + c) = t) ∨
    (∃ q b s x, (((q < Q ∧ b < 2 * l) ∧ s < 2 * l) ∧ x < X5 l) ∧
      (Z0 k r + q * H l + b * (2 * l) + s, F0 k + q * F l + b * X5 l + x) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {t : ℕ × ℕ} : t ∈ rel k l Q r 4 ↔
    (t.1 < F0 k ∧ t.2 < 2 * k) ∨
    (∃ q b x, ((q < Q ∧ b < 2 * l) ∧ x < X5 l) ∧
      (F0 k + q * F l + b * X5 l + x, 2 * k + q * X5 l + x) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {t : ℕ × ℕ} : t ∈ rel k l Q r 5 ↔
    (((∃ a i, (a < M l Q ∧ i < k) ∧ (closer a i, a * (2 * l + 1)) = t) ∨
      (∃ j < 2 * k, (j, M l Q * (2 * l + 1) + j) = t)) ∨
      (∃ a i, (a < M l Q ∧ i < 2 * l) ∧ (2 * k + a * (2 * l) + i, a * (2 * l + 1)) = t)) ∨
    (∃ a i, (a < M l Q ∧ i < 2 * l) ∧
      (2 * k + a * (2 * l) + i, a * (2 * l + 1) + 1 + i) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma first_lt {a c e : ℕ} (ha : a < M l Q) (hc : c < 2 * k) (he : e < 2) :
    2 * (c * M l Q + a) + e < Y1 k l Q := by
  have h1 : (c + 1) * M l Q ≤ 2 * k * M l Q := Nat.mul_le_mul_right _ (by omega)
  unfold Y1
  nlinarith

lemma hub_lt {c c2 : ℕ} (hc : c < 2 * k) (hc2 : c2 < 2 * k) : c * (2 * k) + c2 < T0 k := by
  have := radix_lt (b' := 0) hc2 hc
  unfold T0
  omega

lemma meet_lt {h u : ℕ} (hh : h < T0 k) (hu : u < r) : h * r + u < Z0 k r := by
  have := radix_lt (b' := 0) hu hh
  unfold Z0
  omega

lemma four_lt {h c : ℕ} (hh : h < T0 k) (hc : c < 2 * k) : h * (2 * k) + c < F0 k := by
  have := radix_lt (b' := 0) hc hh
  unfold F0
  unfold T0 at this
  omega

lemma band_lt {q m c : ℕ} (hq : q < Q) (hm : m < H l) (hc : c < 2 * l) :
    q * P0 l + m + c < Q * P0 l := by
  have h1 := Nat.mul_le_mul_right (P0 l) (show q + 1 ≤ Q from hq)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : m + c < P0 l := by unfold P0; omega
  omega

lemma seg_lt {s p : ℕ} (hs : s < 2 * l) (hp : p < X l) : s * X l + p < T l := by
  have := radix_lt (b' := 0) hp hs
  unfold T
  omega

lemma cell_lt {b s : ℕ} (hb : b < 2 * l) (hs : s < 2 * l) : b * (2 * l) + s < H l := by
  have := radix_lt (b' := 0) hs hb
  unfold H
  omega

lemma x4_lt {b x : ℕ} (hb : b < 2 * l) (hx : x < X5 l) : b * X5 l + x < F l := by
  have := radix_lt (b' := 0) hx hb
  unfold F
  omega

lemma lap_lt {y : ℕ} (hy : y < P0 l) : y / (2 * l) < 2 * l + 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [P0, H] at hy
  · rw [Nat.div_lt_iff_lt_mul (by omega)]
    have e : (2 * l + 1) * (2 * l) = 2 * l * (2 * l) + 2 * l := by ring
    unfold P0 H at hy
    omega

/-- Chain `x` of the cover's `2 k + 2 l + 1`. -/
def cw (k l x : ℕ) : Fin (2 * k + 2 * l + 1) := ClosedWalker.fin (2 * k + 2 * l + 1) x

lemma cw_inj {x y : ℕ} (hx : x < 2 * k + 2 * l + 1) (hy : y < 2 * k + 2 * l + 1)
    (h : cw k l x = cw k l y) : x = y := ClosedWalker.fin_inj hx hy h

/-- The chains: a first step of R8 by its chain `c`, a band tuple by `2 k` plus its holder's
residue mod `2 l`, the padding in chain `2 k + 2 l`; in `R1` to `R4` R8's tuples and the copies'
share chain numbers, R8's lying below; a closer's tuple by the closer, a private rest start's by
`2 k` plus its index. -/
def ch (k l Q r : ℕ) : ℕ → ℕ × ℕ → Fin (2 * k + 2 * l + 1)
  | 0, t => if t.2 < Y1 k l Q then cw k l (t.2 / 2 / M l Q)
      else if t.2 < PB k l Q then cw k l (2 * k + t.1 / (2 * l + 1) % (2 * l))
      else cw k l (2 * k + 2 * l)
  | 1, t => if t.1 < Y1 k l Q then cw k l (t.2 % (2 * k))
      else cw k l ((t.1 - Y1 k l Q) % P0 l / (2 * l))
  | 2, t => if t.1 < T0 k then cw k l 0 else cw k l ((t.2 - Z0 k r) % H l / (2 * l))
  | 3, t => if t.1 < Z0 k r then cw k l (t.2 % (2 * k)) else cw k l ((t.1 - Z0 k r) % (2 * l))
  | 4, t => if t.1 < F0 k then cw k l t.2 else cw k l ((t.1 - F0 k) % F l / X5 l)
  | 5, t => if t.1 < 2 * k then cw k l t.1 else cw k l (2 * k + (t.1 - 2 * k) % (2 * l))
  | _, _ => cw k l 0

lemma ch0a {a c e : ℕ} (ha : a < M l Q) (hc : c < 2 * k) (he : e < 2) :
    ch k l Q r 0 (a * (2 * l + 1), 2 * (c * M l Q + a) + e) = cw k l c := by
  have h1 := first_lt (l := l) (Q := Q) ha hc he
  simp only [ch, h1, ↓reduceIte]
  congr 1
  have h3 : (2 * (c * M l Q + a) + e) / 2 = c * M l Q + a := by omega
  rw [h3, radix_div ha]

lemma ch0b {q m c : ℕ} (hq : q < Q) (hm : m < H l) (hc : c < 2 * l) :
    ch k l Q r 0 ((q * H l + m) * (2 * l + 1), Y1 k l Q + q * P0 l + m + c) =
      cw k l (2 * k + (q * H l + m) % (2 * l)) := by
  have h1 : ¬ (Y1 k l Q + q * P0 l + m + c < Y1 k l Q) := by omega
  have h2 : Y1 k l Q + q * P0 l + m + c < PB k l Q := by
    have := band_lt hq hm hc
    unfold PB
    omega
  simp only [ch, h1, h2, ↓reduceIte]
  rw [Nat.mul_div_cancel _ (by omega : 0 < 2 * l + 1)]

lemma ch0p {a p : ℕ} :
    ch k l Q r 0 (a * (2 * l + 1), PB k l Q + a * pad k l Q r + p) = cw k l (2 * k + 2 * l) := by
  have h1 : ¬ (PB k l Q + a * pad k l Q r + p < Y1 k l Q) := by unfold PB; omega
  have h2 : ¬ (PB k l Q + a * pad k l Q r + p < PB k l Q) := by omega
  simp only [ch, h1, h2, ↓reduceIte]

lemma ch1a {c a e c2 : ℕ} (hc : c < 2 * k) (ha : a < M l Q) (he : e < 2) (hc2 : c2 < 2 * k) :
    ch k l Q r 1 (2 * (c * M l Q + a) + e, c * (2 * k) + c2) = cw k l c2 := by
  have h1 := first_lt (l := l) (Q := Q) ha hc he
  simp only [ch, h1, ↓reduceIte]
  rw [radix_mod hc2]

lemma ch1b {q y p : ℕ} (hy : y < P0 l) :
    ch k l Q r 1 (Y1 k l Q + q * P0 l + y, p) = cw k l (y / (2 * l)) := by
  have h1 : ¬ (Y1 k l Q + q * P0 l + y < Y1 k l Q) := by omega
  simp only [ch, h1, ↓reduceIte]
  have h2 : Y1 k l Q + q * P0 l + y - Y1 k l Q = q * P0 l + y := by omega
  rw [h2, radix_mod hy]

lemma ch2a {h y : ℕ} (hh : h < T0 k) : ch k l Q r 2 (h, y) = cw k l 0 := by
  simp only [ch, hh, ↓reduceIte]

lemma ch2b {q s p i x : ℕ} (hs : s < 2 * l) (hi : i < l) :
    ch k l Q r 2 (T0 k + x, Z0 k r + q * H l + closer p i * (2 * l) + s) =
      cw k l (closer p i) := by
  have h1 : ¬ (T0 k + x < T0 k) := by omega
  simp only [ch, h1, ↓reduceIte]
  have hb := closer_lt (a := p) hi
  have h2 : Z0 k r + q * H l + closer p i * (2 * l) + s - Z0 k r =
      q * H l + (closer p i * (2 * l) + s) := by omega
  rw [h2, radix_mod (cell_lt hb hs), radix_div hs]

lemma ch3a {h u c : ℕ} (hh : h < T0 k) (hu : u < r) (hc : c < 2 * k) :
    ch k l Q r 3 (h * r + u, h * (2 * k) + c) = cw k l c := by
  have h1 := meet_lt hh hu
  simp only [ch, h1, ↓reduceIte]
  rw [radix_mod hc]

lemma ch3b {q b s y : ℕ} (hs : s < 2 * l) :
    ch k l Q r 3 (Z0 k r + q * H l + b * (2 * l) + s, y) = cw k l s := by
  have h1 : ¬ (Z0 k r + q * H l + b * (2 * l) + s < Z0 k r) := by omega
  simp only [ch, h1, ↓reduceIte]
  have h2 : Z0 k r + q * H l + b * (2 * l) + s - Z0 k r = (q * (2 * l) + b) * (2 * l) + s := by
    unfold H
    have e : (q * (2 * l) + b) * (2 * l) = q * (2 * l * (2 * l)) + b * (2 * l) := by ring
    omega
  rw [h2, radix_mod hs]

lemma ch4a {t : ℕ × ℕ} (h : t.1 < F0 k) : ch k l Q r 4 t = cw k l t.2 := by
  simp only [ch, h, ↓reduceIte]

lemma ch4b {q b x y : ℕ} (hb : b < 2 * l) (hx : x < X5 l) :
    ch k l Q r 4 (F0 k + q * F l + b * X5 l + x, y) = cw k l b := by
  have h1 : ¬ (F0 k + q * F l + b * X5 l + x < F0 k) := by omega
  simp only [ch, h1, ↓reduceIte]
  have h2 : F0 k + q * F l + b * X5 l + x - F0 k = q * F l + (b * X5 l + x) := by omega
  rw [h2, radix_mod (x4_lt hb hx), radix_div hx]

lemma ch5lo {t : ℕ × ℕ} (h : t.1 < 2 * k) : ch k l Q r 5 t = cw k l t.1 := by
  simp only [ch, h, ↓reduceIte]

lemma ch5b {a i y : ℕ} (hi : i < 2 * l) :
    ch k l Q r 5 (2 * k + a * (2 * l) + i, y) = cw k l (2 * k + i) := by
  have h1 : ¬ (2 * k + a * (2 * l) + i < 2 * k) := by omega
  simp only [ch, h1, ↓reduceIte]
  have h2 : 2 * k + a * (2 * l) + i - 2 * k = a * (2 * l) + i := by omega
  rw [h2, radix_mod hi]

/-- Two copies' holders: the later copy's holder index is larger only when its copy is not
earlier, and its band then lies past the earlier band. -/
lemma band_le {q q' m m' c : ℕ} (hm : m < H l) (hm' : m' < H l) (hc : c < 2 * l)
    (h : q * H l + m + 2 * l ≤ q' * H l + m') :
    q * P0 l + m + c ≤ q' * P0 l + m' := by
  have hqq : q ≤ q' := by
    by_contra hlt
    have h1 := Nat.mul_le_mul_right (H l) (show q' + 1 ≤ q from not_le.mp hlt)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  rcases Nat.eq_or_lt_of_le hqq with rfl | hlt
  · omega
  · have h1 := Nat.mul_le_mul_right (P0 l) (show q + 1 ≤ q' from hlt)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : m + c < P0 l := by unfold P0; omega
    omega

lemma ch_chain (k l Q r : ℕ) :
    ∀ i < 6, ∀ t ∈ rel k l Q r i, ∀ t' ∈ rel k l Q r i, ch k l Q r i t = ch k l Q r i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with (⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩ | ⟨q, m, c, ⟨⟨hq, hm⟩, hc⟩, rfl⟩) |
        ⟨a, p, ⟨ha, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with (⟨a', c', e', ⟨⟨ha', hc'⟩, he'⟩, rfl⟩ |
        ⟨q', m', c', ⟨⟨hq', hm'⟩, hc'⟩, rfl⟩) | ⟨a', p', ⟨ha', hp'⟩, rfl⟩
    · rw [ch0a ha hc he, ch0a ha' hc' he'] at h
      have hcc := cw_inj (by omega) (by omega) h
      subst hcc
      dsimp only
      rcases lt_trichotomy a a' with h1 | rfl | h1
      · exact Or.inl ⟨Nat.mul_le_mul_right _ h1.le, by omega⟩
      · omega
      · exact Or.inr ⟨Nat.mul_le_mul_right _ h1.le, by omega⟩
    · rw [ch0a ha hc he, ch0b hq' hm' hc'] at h
      have := Nat.mod_lt (q' * H l + m') (show 0 < 2 * l by omega)
      have := cw_inj (by omega) (by omega) h
      omega
    · rw [ch0a ha hc he, ch0p] at h
      have := cw_inj (by omega) (by omega) h
      omega
    · rw [ch0b hq hm hc, ch0a ha' hc' he'] at h
      have := Nat.mod_lt (q * H l + m) (show 0 < 2 * l by omega)
      have := cw_inj (by omega) (by omega) h
      omega
    · rw [ch0b hq hm hc, ch0b hq' hm' hc'] at h
      have h0 := Nat.mod_lt (q * H l + m) (show 0 < 2 * l by omega)
      have h0' := Nat.mod_lt (q' * H l + m') (show 0 < 2 * l by omega)
      have hres : (q * H l + m) % (2 * l) = (q' * H l + m') % (2 * l) := by
        have := cw_inj (by omega) (by omega) h
        omega
      dsimp only
      rcases lt_trichotomy (q * H l + m) (q' * H l + m') with h1 | h1 | h1
      · have h2 := ClusterRows.add_le_of_mod_eq hres h1
        exact Or.inl ⟨Nat.mul_le_mul_right _ h1.le, by have := band_le hm hm' hc h2; omega⟩
      · obtain ⟨rfl, rfl⟩ := radix_inj hm hm' h1
        rcases le_total c c' with h2 | h2
        · exact Or.inl ⟨le_refl _, by omega⟩
        · exact Or.inr ⟨le_refl _, by omega⟩
      · have h2 := ClusterRows.add_le_of_mod_eq hres.symm h1
        exact Or.inr ⟨Nat.mul_le_mul_right _ h1.le, by have := band_le hm' hm hc' h2; omega⟩
    · rw [ch0b hq hm hc, ch0p] at h
      have := Nat.mod_lt (q * H l + m) (show 0 < 2 * l by omega)
      have := cw_inj (by omega) (by omega) h
      omega
    · rw [ch0p, ch0a ha' hc' he'] at h
      have := cw_inj (by omega) (by omega) h
      omega
    · rw [ch0p, ch0b hq' hm' hc'] at h
      have := Nat.mod_lt (q' * H l + m') (show 0 < 2 * l by omega)
      have := cw_inj (by omega) (by omega) h
      omega
    · dsimp only
      rcases lt_trichotomy a a' with h1 | rfl | h1
      · exact Or.inl ⟨Nat.mul_le_mul_right _ h1.le, by have := radix_lt (b' := p') hp h1; omega⟩
      · rcases le_total p p' with h2 | h2
        · exact Or.inl ⟨le_refl _, by omega⟩
        · exact Or.inr ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨Nat.mul_le_mul_right _ h1.le, by have := radix_lt (b' := p) hp' h1; omega⟩
  · rcases mem_rel1.mp ht with ⟨c, a, e, c2, ⟨⟨⟨hc, ha⟩, he⟩, hc2⟩, rfl⟩ |
        ⟨q, y, p, ⟨⟨hq, hy⟩, hp⟩, rfl⟩ <;>
      rcases mem_rel1.mp ht' with ⟨c', a', e', c2', ⟨⟨⟨hc', ha'⟩, he'⟩, hc2'⟩, rfl⟩ |
        ⟨q', y', p', ⟨⟨hq', hy'⟩, hp'⟩, rfl⟩
    · rw [ch1a hc ha he hc2, ch1a hc' ha' he' hc2'] at h
      have hcc := cw_inj (by omega) (by omega) h
      subst hcc
      dsimp only
      rcases lt_trichotomy c c' with h1 | rfl | h1
      · have h2 := Nat.mul_le_mul_right (M l Q) (show c + 1 ≤ c' from h1)
        rw [Nat.add_mul, Nat.one_mul] at h2
        exact Or.inl ⟨by omega, (radix_lt (b' := c2) hc2 h1).le⟩
      · rcases le_total (2 * (c * M l Q + a) + e) (2 * (c * M l Q + a') + e') with h2 | h2
        · exact Or.inl ⟨h2, le_refl _⟩
        · exact Or.inr ⟨h2, le_refl _⟩
      · have h2 := Nat.mul_le_mul_right (M l Q) (show c' + 1 ≤ c from h1)
        rw [Nat.add_mul, Nat.one_mul] at h2
        exact Or.inr ⟨by omega, (radix_lt (b' := c2) hc2 h1).le⟩
    · have h1 := first_lt (l := l) (Q := Q) ha hc he
      have h2 := hub_lt hc hc2
      exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have h1 := first_lt (l := l) (Q := Q) ha' hc' he'
      have h2 := hub_lt hc' hc2'
      exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rw [ch1b hy, ch1b hy'] at h
      have hlap := cw_inj (by have := lap_lt hy; omega) (by have := lap_lt hy'; omega) h
      have hl : 0 < 2 * l := by
        rcases Nat.eq_zero_or_pos l with h0 | h0
        · subst h0
          simp [P0, H] at hy
        · omega
      have hs := Nat.mod_lt y hl
      have hs' := Nat.mod_lt y' hl
      dsimp only
      rcases lt_trichotomy q q' with h1 | rfl | h1
      · have h3 := radix_lt (b' := y') hy h1
        have h4 := radix_lt (b' := y' % (2 * l) * X l + p') (seg_lt hs hp) h1
        exact Or.inl ⟨by omega, by omega⟩
      · have hy1 := Nat.div_add_mod y (2 * l)
        have hy2 := Nat.div_add_mod y' (2 * l)
        rw [hlap] at hy1
        rcases lt_trichotomy y y' with h1 | rfl | h1
        · have h2 : y % (2 * l) < y' % (2 * l) := by omega
          have h3 := radix_lt (b' := p') hp h2
          exact Or.inl ⟨by omega, by omega⟩
        · rcases le_total p p' with h2 | h2
          · exact Or.inl ⟨le_refl _, by omega⟩
          · exact Or.inr ⟨le_refl _, by omega⟩
        · have h2 : y' % (2 * l) < y % (2 * l) := by omega
          have h3 := radix_lt (b' := p) hp' h2
          exact Or.inr ⟨by omega, by omega⟩
      · have h3 := radix_lt (b' := y) hy' h1
        have h4 := radix_lt (b' := y % (2 * l) * X l + p) (seg_lt hs' hp') h1
        exact Or.inr ⟨by omega, by omega⟩
  · rcases mem_rel2.mp ht with ⟨h0, u, ⟨hh, hu⟩, rfl⟩ | ⟨q, s, p, i, ⟨⟨⟨hq, hs⟩, hp⟩, hi⟩, rfl⟩ <;>
      rcases mem_rel2.mp ht' with ⟨h0', u', ⟨hh', hu'⟩, rfl⟩ |
        ⟨q', s', p', i', ⟨⟨⟨hq', hs'⟩, hp'⟩, hi'⟩, rfl⟩
    · dsimp only
      rcases lt_trichotomy h0 h0' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, (radix_lt (b' := u') hu h1).le⟩
      · rcases le_total u u' with h2 | h2
        · exact Or.inl ⟨le_refl _, by omega⟩
        · exact Or.inr ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨h1.le, (radix_lt (b' := u) hu' h1).le⟩
    · have := meet_lt hh hu
      exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have := meet_lt hh' hu'
      exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have e1 : T0 k + q * T l + s * X l + p = T0 k + (q * T l + s * X l + p) := by omega
      have e2 : T0 k + q' * T l + s' * X l + p' = T0 k + (q' * T l + s' * X l + p') := by omega
      rw [e1, e2, ch2b hs hi, ch2b hs' hi'] at h
      have hb := closer_lt (a := p) hi
      have hb' := closer_lt (a := p') hi'
      have hbb := cw_inj (by omega) (by omega) h
      rw [← hbb]
      dsimp only
      rcases lt_trichotomy q q' with h1 | rfl | h1
      · have h3 := radix_lt (b' := s' * X l + p') (seg_lt hs hp) h1
        have h4 := radix_lt (b' := closer p i * (2 * l) + s') (cell_lt hb hs) h1
        exact Or.inl ⟨by omega, by omega⟩
      · rcases lt_trichotomy s s' with h2 | rfl | h2
        · have h3 := radix_lt (b' := p') hp h2
          exact Or.inl ⟨by omega, by omega⟩
        · rcases le_total p p' with h3 | h3
          · exact Or.inl ⟨by omega, le_refl _⟩
          · exact Or.inr ⟨by omega, le_refl _⟩
        · have h3 := radix_lt (b' := p) hp' h2
          exact Or.inr ⟨by omega, by omega⟩
      · have h3 := radix_lt (b' := s * X l + p) (seg_lt hs' hp') h1
        have h4 := radix_lt (b' := closer p i * (2 * l) + s) (cell_lt hb hs') h1
        exact Or.inr ⟨by omega, by omega⟩
  · rcases mem_rel3.mp ht with ⟨h0, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩ |
        ⟨q, b, s, x, ⟨⟨⟨hq, hb⟩, hs⟩, hx⟩, rfl⟩ <;>
      rcases mem_rel3.mp ht' with ⟨h0', u', c', ⟨⟨hh', hu'⟩, hc'⟩, rfl⟩ |
        ⟨q', b', s', x', ⟨⟨⟨hq', hb'⟩, hs'⟩, hx'⟩, rfl⟩
    · rw [ch3a hh hu hc, ch3a hh' hu' hc'] at h
      have hcc := cw_inj (by omega) (by omega) h
      subst hcc
      dsimp only
      rcases lt_trichotomy h0 h0' with h1 | rfl | h1
      · exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, (radix_lt (b' := c) hc h1).le⟩
      · rcases le_total u u' with h2 | h2
        · exact Or.inl ⟨by omega, le_refl _⟩
        · exact Or.inr ⟨by omega, le_refl _⟩
      · exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, (radix_lt (b' := c) hc h1).le⟩
    · have := meet_lt hh hu
      have := four_lt hh hc
      exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have := meet_lt hh' hu'
      have := four_lt hh' hc'
      exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rw [ch3b hs, ch3b hs'] at h
      have hss := cw_inj (by omega) (by omega) h
      have hss' : s = s' := by omega
      subst hss'
      dsimp only
      rcases lt_trichotomy q q' with h1 | rfl | h1
      · have h3 := radix_lt (b' := b' * (2 * l) + s) (cell_lt hb hs) h1
        have h4 := radix_lt (b' := b' * X5 l + x') (x4_lt hb hx) h1
        exact Or.inl ⟨by omega, by omega⟩
      · rcases lt_trichotomy b b' with h2 | rfl | h2
        · have h3 := radix_lt (b' := s) hs h2
          have h4 := radix_lt (b' := x') hx h2
          exact Or.inl ⟨by omega, by omega⟩
        · rcases le_total x x' with h3 | h3
          · exact Or.inl ⟨le_refl _, by omega⟩
          · exact Or.inr ⟨le_refl _, by omega⟩
        · have h3 := radix_lt (b' := s) hs h2
          have h4 := radix_lt (b' := x) hx' h2
          exact Or.inr ⟨by omega, by omega⟩
      · have h3 := radix_lt (b' := b * (2 * l) + s) (cell_lt hb' hs) h1
        have h4 := radix_lt (b' := b * X5 l + x) (x4_lt hb' hx') h1
        exact Or.inr ⟨by omega, by omega⟩
  · rcases mem_rel4.mp ht with ⟨h1, h2⟩ | ⟨q, b, x, ⟨⟨hq, hb⟩, hx⟩, rfl⟩ <;>
      rcases mem_rel4.mp ht' with ⟨h1', h2'⟩ | ⟨q', b', x', ⟨⟨hq', hb'⟩, hx'⟩, rfl⟩
    · rw [ch4a h1, ch4a h1'] at h
      have hjj := cw_inj (by omega) (by omega) h
      rcases le_total t.1 t'.1 with h3 | h3
      · exact Or.inl ⟨h3, hjj.le⟩
      · exact Or.inr ⟨h3, hjj.ge⟩
    · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
    · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rw [ch4b hb hx, ch4b hb' hx'] at h
      have hbb := cw_inj (by omega) (by omega) h
      subst hbb
      dsimp only
      rcases lt_trichotomy q q' with h1 | rfl | h1
      · have h3 := radix_lt (b' := b * X5 l + x') (x4_lt hb hx) h1
        have h4 := radix_lt (b' := x') hx h1
        exact Or.inl ⟨by omega, by omega⟩
      · rcases le_total x x' with h3 | h3
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · have h3 := radix_lt (b' := b * X5 l + x) (x4_lt hb hx') h1
        have h4 := radix_lt (b' := x) hx' h1
        exact Or.inr ⟨by omega, by omega⟩
  · have hform : ∀ s ∈ rel k l Q r 5, 2 * k ≤ s.1 → ∃ a i, (a < M l Q ∧ i < 2 * l) ∧
        s.1 = 2 * k + a * (2 * l) + i ∧ a * (2 * l + 1) ≤ s.2 ∧ s.2 ≤ a * (2 * l + 1) + 2 * l := by
      intro s hs hge
      rcases mem_rel5.mp hs with ((⟨a, i, ⟨-, hi⟩, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨a, i, ⟨ha, hi⟩, rfl⟩) |
          ⟨a, i, ⟨ha, hi⟩, rfl⟩
      · have := closer_lt (a := a) hi
        dsimp only at hge
        omega
      · dsimp only at hge
        omega
      · exact ⟨a, i, ⟨ha, hi⟩, rfl, le_refl _, by omega⟩
      · exact ⟨a, i, ⟨ha, hi⟩, rfl, by omega, by dsimp only; omega⟩
    by_cases h1 : t.1 < 2 * k <;> by_cases h1' : t'.1 < 2 * k
    · rw [ch5lo h1, ch5lo h1'] at h
      have hxx := cw_inj (by omega) (by omega) h
      rcases le_total t.2 t'.2 with h3 | h3
      · exact Or.inl ⟨hxx.le, h3⟩
      · exact Or.inr ⟨hxx.ge, h3⟩
    · obtain ⟨a', i', ⟨-, hi'⟩, e1', -, -⟩ := hform t' ht' (not_lt.mp h1')
      have e2 : t' = (2 * k + a' * (2 * l) + i', t'.2) := Prod.ext e1' rfl
      rw [ch5lo h1, e2, ch5b hi'] at h
      have := cw_inj (by omega) (by omega) h
      omega
    · obtain ⟨a, i, ⟨-, hi⟩, e1, -, -⟩ := hform t ht (not_lt.mp h1)
      have e2 : t = (2 * k + a * (2 * l) + i, t.2) := Prod.ext e1 rfl
      rw [ch5lo h1', e2, ch5b hi] at h
      have := cw_inj (by omega) (by omega) h
      omega
    · obtain ⟨a, i, ⟨ha, hi⟩, e1, h2, h3⟩ := hform t ht (not_lt.mp h1)
      obtain ⟨a', i', ⟨ha', hi'⟩, e1', h2', h3'⟩ := hform t' ht' (not_lt.mp h1')
      have e2 : t = (2 * k + a * (2 * l) + i, t.2) := Prod.ext e1 rfl
      have e2' : t' = (2 * k + a' * (2 * l) + i', t'.2) := Prod.ext e1' rfl
      rw [e2, e2', ch5b hi, ch5b hi'] at h
      have hii := cw_inj (by omega) (by omega) h
      have hii' : i = i' := by omega
      subst hii'
      rcases lt_trichotomy a a' with h4 | rfl | h4
      · have h5 := radix_lt (b' := i) hi h4
        have h6 := Nat.mul_le_mul_right (2 * l + 1) (show a + 1 ≤ a' from h4)
        rw [Nat.add_mul, Nat.one_mul] at h6
        exact Or.inl ⟨by omega, by omega⟩
      · rcases le_total t.2 t'.2 with h5 | h5
        · exact Or.inl ⟨by omega, h5⟩
        · exact Or.inr ⟨by omega, h5⟩
      · have h5 := radix_lt (b' := i) hi h4
        have h6 := Nat.mul_le_mul_right (2 * l + 1) (show a' + 1 ≤ a from h4)
        rw [Nat.add_mul, Nat.one_mul] at h6
        exact Or.inr ⟨by omega, by omega⟩

/-- The family as a chain graph with `2 k + 2 l + 1` chains. -/
abbrev graph (k l Q r : ℕ) : ChainGraph ℕ ℕ (2 * k + 2 * l + 1) :=
  SixDomains.graph (ch k l Q r) (ch_chain k l Q r)

lemma t0 {a c e : ℕ} (ha : a < M l Q) (hc : c < 2 * k) (he : e < 2) :
    (6 * (a * (2 * l + 1)), 6 * (2 * (c * M l Q + a) + e) + 1) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 0) (a := a * (2 * l + 1))
    (b := 2 * (c * M l Q + a) + e) (by norm_num)
    (mem_rel0.mpr (Or.inl (Or.inl ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩)))

lemma t0b {q m c : ℕ} (hq : q < Q) (hm : m < H l) (hc : c < 2 * l) :
    (6 * ((q * H l + m) * (2 * l + 1)), 6 * (Y1 k l Q + q * P0 l + m + c) + 1) ∈
      (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 0) (a := (q * H l + m) * (2 * l + 1))
    (b := Y1 k l Q + q * P0 l + m + c) (by norm_num)
    (mem_rel0.mpr (Or.inl (Or.inr ⟨q, m, c, ⟨⟨hq, hm⟩, hc⟩, rfl⟩)))

lemma t0p {a p : ℕ} (ha : a < M l Q) (hp : p < pad k l Q r) :
    (6 * (a * (2 * l + 1)), 6 * (PB k l Q + a * pad k l Q r + p) + 1) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 0) (a := a * (2 * l + 1))
    (b := PB k l Q + a * pad k l Q r + p) (by norm_num)
    (mem_rel0.mpr (Or.inr ⟨a, p, ⟨ha, hp⟩, rfl⟩))

lemma t1 {c a e c2 : ℕ} (hc : c < 2 * k) (ha : a < M l Q) (he : e < 2) (hc2 : c2 < 2 * k) :
    (6 * (2 * (c * M l Q + a) + e) + 1, 6 * (c * (2 * k) + c2) + 2) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 1) (a := 2 * (c * M l Q + a) + e)
    (b := c * (2 * k) + c2) (by norm_num)
    (mem_rel1.mpr (Or.inl ⟨c, a, e, c2, ⟨⟨⟨hc, ha⟩, he⟩, hc2⟩, rfl⟩))

lemma t1b {q y p : ℕ} (hq : q < Q) (hy : y < P0 l) (hp : p < X l) :
    (6 * (Y1 k l Q + q * P0 l + y) + 1, 6 * (T0 k + q * T l + y % (2 * l) * X l + p) + 2) ∈
      (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 1) (a := Y1 k l Q + q * P0 l + y)
    (b := T0 k + q * T l + y % (2 * l) * X l + p) (by norm_num)
    (mem_rel1.mpr (Or.inr ⟨q, y, p, ⟨⟨hq, hy⟩, hp⟩, rfl⟩))

lemma t2 {h u : ℕ} (hh : h < T0 k) (hu : u < r) :
    (6 * h + 2, 6 * (h * r + u) + 3) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 2) (a := h) (b := h * r + u) (by norm_num)
    (mem_rel2.mpr (Or.inl ⟨h, u, ⟨hh, hu⟩, rfl⟩))

lemma t2b {q s p i : ℕ} (hq : q < Q) (hs : s < 2 * l) (hp : p < X l) (hi : i < l) :
    (6 * (T0 k + q * T l + s * X l + p) + 2,
      6 * (Z0 k r + q * H l + closer p i * (2 * l) + s) + 3) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 2) (a := T0 k + q * T l + s * X l + p)
    (b := Z0 k r + q * H l + closer p i * (2 * l) + s) (by norm_num)
    (mem_rel2.mpr (Or.inr ⟨q, s, p, i, ⟨⟨⟨hq, hs⟩, hp⟩, hi⟩, rfl⟩))

lemma t3 {h u c : ℕ} (hh : h < T0 k) (hu : u < r) (hc : c < 2 * k) :
    (6 * (h * r + u) + 3, 6 * (h * (2 * k) + c) + 4) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 3) (a := h * r + u) (b := h * (2 * k) + c)
    (by norm_num) (mem_rel3.mpr (Or.inl ⟨h, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩))

lemma t3b {q b s x : ℕ} (hq : q < Q) (hb : b < 2 * l) (hs : s < 2 * l) (hx : x < X5 l) :
    (6 * (Z0 k r + q * H l + b * (2 * l) + s) + 3, 6 * (F0 k + q * F l + b * X5 l + x) + 4) ∈
      (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 3) (a := Z0 k r + q * H l + b * (2 * l) + s)
    (b := F0 k + q * F l + b * X5 l + x) (by norm_num)
    (mem_rel3.mpr (Or.inr ⟨q, b, s, x, ⟨⟨⟨hq, hb⟩, hs⟩, hx⟩, rfl⟩))

lemma t4 {x j : ℕ} (hx : x < F0 k) (hj : j < 2 * k) :
    (6 * x + 4, 6 * j + 5) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 4) (a := x) (b := j) (by norm_num)
    (mem_rel4.mpr (Or.inl ⟨hx, hj⟩))

lemma t4b {q b x : ℕ} (hq : q < Q) (hb : b < 2 * l) (hx : x < X5 l) :
    (6 * (F0 k + q * F l + b * X5 l + x) + 4, 6 * (2 * k + q * X5 l + x) + 5) ∈
      (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 4) (a := F0 k + q * F l + b * X5 l + x)
    (b := 2 * k + q * X5 l + x) (by norm_num)
    (mem_rel4.mpr (Or.inr ⟨q, b, x, ⟨⟨hq, hb⟩, hx⟩, rfl⟩))

lemma t5 {a i : ℕ} (ha : a < M l Q) (hi : i < k) :
    (6 * closer a i + 5, 6 * (a * (2 * l + 1))) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 5) (a := closer a i) (b := a * (2 * l + 1))
    (by norm_num) (mem_rel5.mpr (Or.inl (Or.inl (Or.inl ⟨a, i, ⟨ha, hi⟩, rfl⟩))))

lemma t5d {j : ℕ} (hj : j < 2 * k) :
    (6 * j + 5, 6 * (M l Q * (2 * l + 1) + j)) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 5) (a := j) (b := M l Q * (2 * l + 1) + j)
    (by norm_num) (mem_rel5.mpr (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))))

lemma t5b {a i : ℕ} (ha : a < M l Q) (hi : i < 2 * l) :
    (6 * (2 * k + a * (2 * l) + i) + 5, 6 * (a * (2 * l + 1))) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 5) (a := 2 * k + a * (2 * l) + i)
    (b := a * (2 * l + 1)) (by norm_num) (mem_rel5.mpr (Or.inl (Or.inr ⟨a, i, ⟨ha, hi⟩, rfl⟩)))

lemma t5bd {a i : ℕ} (ha : a < M l Q) (hi : i < 2 * l) :
    (6 * (2 * k + a * (2 * l) + i) + 5, 6 * (a * (2 * l + 1) + 1 + i)) ∈ (graph k l Q r).E := by
  change _ ∈ E (rel k l Q r)
  simpa using mem_E_of (R := rel k l Q r) (i := 5) (a := 2 * k + a * (2 * l) + i)
    (b := a * (2 * l + 1) + 1 + i) (by norm_num) (mem_rel5.mpr (Or.inr ⟨a, i, ⟨ha, hi⟩, rfl⟩))

lemma k0 {a c e : ℕ} (ha : a < M l Q) (hc : c < 2 * k) (he : e < 2) :
    (graph k l Q r).chainOf (6 * (a * (2 * l + 1)), 6 * (2 * (c * M l Q + a) + e) + 1) =
      cw k l c := by
  rw [chainOf_eq]
  have h1 : 6 * (a * (2 * l + 1)) % 6 = 0 := by omega
  have h2 : 6 * (a * (2 * l + 1)) / 6 = a * (2 * l + 1) := by omega
  have h3 : (6 * (2 * (c * M l Q + a) + e) + 1) / 6 = 2 * (c * M l Q + a) + e := by omega
  simp only [h1, h2, h3]
  exact ch0a ha hc he

lemma k0b {q m c : ℕ} (hq : q < Q) (hm : m < H l) (hc : c < 2 * l) :
    (graph k l Q r).chainOf (6 * ((q * H l + m) * (2 * l + 1)),
      6 * (Y1 k l Q + q * P0 l + m + c) + 1) = cw k l (2 * k + (q * H l + m) % (2 * l)) := by
  rw [chainOf_eq]
  have h1 : 6 * ((q * H l + m) * (2 * l + 1)) % 6 = 0 := by omega
  have h2 : 6 * ((q * H l + m) * (2 * l + 1)) / 6 = (q * H l + m) * (2 * l + 1) := by omega
  have h3 : (6 * (Y1 k l Q + q * P0 l + m + c) + 1) / 6 = Y1 k l Q + q * P0 l + m + c := by
    omega
  simp only [h1, h2, h3]
  exact ch0b hq hm hc

lemma k4 {x j : ℕ} (hx : x < F0 k) :
    (graph k l Q r).chainOf (6 * x + 4, 6 * j + 5) = cw k l j := by
  rw [chainOf_eq]
  have h1 : (6 * x + 4) % 6 = 4 := by omega
  have h2 : (6 * x + 4) / 6 = x := by omega
  have h3 : (6 * j + 5) / 6 = j := by omega
  simp only [h1, h2, h3]
  exact ch4a (t := (x, j)) hx

lemma k4b {q b x y : ℕ} (hb : b < 2 * l) (hx : x < X5 l) :
    (graph k l Q r).chainOf (6 * (F0 k + q * F l + b * X5 l + x) + 4, 6 * y + 5) = cw k l b := by
  rw [chainOf_eq]
  have h1 : (6 * (F0 k + q * F l + b * X5 l + x) + 4) % 6 = 4 := by omega
  have h2 : (6 * (F0 k + q * F l + b * X5 l + x) + 4) / 6 = F0 k + q * F l + b * X5 l + x := by
    omega
  have h3 : (6 * y + 5) / 6 = y := by omega
  simp only [h1, h2, h3]
  exact ch4b hb hx

lemma k5 {c y : ℕ} (hc : c < 2 * k) :
    (graph k l Q r).chainOf (6 * c + 5, 6 * y) = cw k l c := by
  rw [chainOf_eq]
  have h1 : (6 * c + 5) % 6 = 5 := by omega
  have h2 : (6 * c + 5) / 6 = c := by omega
  have h3 : 6 * y / 6 = y := by omega
  simp only [h1, h2, h3]
  exact ch5lo (t := (c, y)) hc

lemma k5b {a i y : ℕ} (hi : i < 2 * l) :
    (graph k l Q r).chainOf (6 * (2 * k + a * (2 * l) + i) + 5, 6 * y) = cw k l (2 * k + i) := by
  rw [chainOf_eq]
  have h1 : (6 * (2 * k + a * (2 * l) + i) + 5) % 6 = 5 := by omega
  have h2 : (6 * (2 * k + a * (2 * l) + i) + 5) / 6 = 2 * k + a * (2 * l) + i := by omega
  have h3 : 6 * y / 6 = y := by omega
  simp only [h1, h2, h3]
  exact ch5b hi

section Degrees

lemma card_le_two_images {S : Finset (ℕ × ℕ)} {n1 n2 : ℕ} {f1 f2 : ℕ → ℕ × ℕ}
    (h : S ⊆ (range n1).image f1 ∪ (range n2).image f2) : S.card ≤ n1 + n2 :=
  (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range _).le)
      (Finset.card_image_le.trans (Finset.card_range _).le)))

lemma card_le_three_images {S : Finset (ℕ × ℕ)} {n1 n2 n3 : ℕ} {f1 f2 f3 : ℕ → ℕ × ℕ}
    (h : S ⊆ ((range n1).image f1 ∪ (range n2).image f2) ∪ (range n3).image f3) :
    S.card ≤ n1 + n2 + n3 :=
  (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range _).le)
        (Finset.card_image_le.trans (Finset.card_range _).le)))
    (Finset.card_image_le.trans (Finset.card_range _).le)))

lemma card_le_four_images {S : Finset (ℕ × ℕ)} {n1 n2 n3 n4 : ℕ} {f1 f2 f3 f4 : ℕ → ℕ × ℕ}
    (h : S ⊆ (((range n1).image f1 ∪ (range n2).image f2) ∪ (range n3).image f3) ∪
      (range n4).image f4) : S.card ≤ n1 + n2 + n3 + n4 :=
  (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range _).le)
          (Finset.card_image_le.trans (Finset.card_range _).le)))
      (Finset.card_image_le.trans (Finset.card_range _).le)))
    (Finset.card_image_le.trans (Finset.card_range _).le)))

lemma out1 (y : ℕ) : ((rel k l Q r 1).filter (fun t => t.1 = y)).card ≤ 2 * k + X l := by
  apply card_le_two_images (f1 := fun c2 => (y, y / 2 / M l Q * (2 * k) + c2))
    (f2 := fun p => (y, T0 k + (y - Y1 k l Q) / P0 l * T l +
      (y - Y1 k l Q) % P0 l % (2 * l) * X l + p))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel1.mp ht with ⟨c, a, e, c2, ⟨⟨⟨-, ha⟩, he⟩, hc2⟩, rfl⟩ |
      ⟨q, y', p, ⟨⟨-, hy⟩, hp⟩, rfl⟩
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c2, Finset.mem_range.mpr hc2, ?_⟩)
    have h3 : (2 * (c * M l Q + a) + e) / 2 = c * M l Q + a := by omega
    rw [h3, radix_div ha]
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, ?_⟩)
    have h3 : Y1 k l Q + q * P0 l + y' - Y1 k l Q = q * P0 l + y' := by omega
    rw [h3, radix_div hy, radix_mod hy]

lemma in1 (y : ℕ) : ((rel k l Q r 0).filter (fun t => t.2 = y)).card ≤ 1 + 2 * l + 1 := by
  apply card_le_three_images (f1 := fun _ => (y / 2 % M l Q * (2 * l + 1), y))
    (f2 := fun c => (((y - Y1 k l Q) / P0 l * H l + ((y - Y1 k l Q) % P0 l - c)) *
      (2 * l + 1), y))
    (f3 := fun _ => ((y - PB k l Q) / pad k l Q r * (2 * l + 1), y))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel0.mp ht with (⟨a, c, e, ⟨⟨ha, -⟩, he⟩, rfl⟩ | ⟨q, m, c, ⟨⟨-, hm⟩, hc⟩, rfl⟩) |
      ⟨a, p, ⟨-, hp⟩, rfl⟩
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), ?_⟩))
    have h3 : (2 * (c * M l Q + a) + e) / 2 = c * M l Q + a := by omega
    rw [h3, radix_mod ha]
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩))
    have hP : m + c < P0 l := by unfold P0; omega
    have h3 : Y1 k l Q + q * P0 l + m + c - Y1 k l Q = q * P0 l + (m + c) := by omega
    rw [h3, radix_div hP, radix_mod hP, Nat.add_sub_cancel]
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
      (by norm_num), ?_⟩)
    have h3 : PB k l Q + a * pad k l Q r + p - PB k l Q = a * pad k l Q r + p := by omega
    rw [h3, radix_div hp]

lemma out2 (y : ℕ) : ((rel k l Q r 2).filter (fun t => t.1 = y)).card ≤ r + l := by
  apply card_le_two_images (f1 := fun u => (y, y * r + u))
    (f2 := fun i => (y, Z0 k r + (y - T0 k) / T l * H l +
      closer ((y - T0 k) % T l % X l) i * (2 * l) + (y - T0 k) % T l / X l))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel2.mp ht with ⟨h0, u, ⟨-, hu⟩, rfl⟩ | ⟨q, s, p, i, ⟨⟨⟨-, hs⟩, hp⟩, hi⟩, rfl⟩
  · dsimp only at h1
    subst h1
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩)
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩)
    have h3 : T0 k + q * T l + s * X l + p - T0 k = q * T l + (s * X l + p) := by omega
    have hseg := seg_lt hs hp
    rw [h3, radix_div hseg, radix_mod hseg, radix_div hp, radix_mod hp]

lemma in2 (y : ℕ) :
    ((rel k l Q r 1).filter (fun t => t.2 = y)).card ≤ 2 * M l Q + (2 * l + 1) := by
  apply card_le_two_images (f1 := fun j => (2 * (y / (2 * k) * M l Q) + j, y))
    (f2 := fun j => (Y1 k l Q + (y - T0 k) / T l * P0 l + (j * (2 * l) + (y - T0 k) % T l / X l),
      y))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel1.mp ht with ⟨c, a, e, c2, ⟨⟨⟨-, ha⟩, he⟩, hc2⟩, rfl⟩ |
      ⟨q, y', p, ⟨⟨-, hy⟩, hp⟩, rfl⟩
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨2 * a + e, Finset.mem_range.mpr
      (by omega), ?_⟩)
    rw [radix_div hc2]
    ext
    · dsimp only
      ring
    · rfl
  · dsimp only at h1
    subst h1
    have hl : 0 < 2 * l := by
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · subst h0
        simp [P0, H] at hy
      · omega
    have hs := Nat.mod_lt y' hl
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y' / (2 * l), Finset.mem_range.mpr
      (lap_lt hy), ?_⟩)
    have h3 : T0 k + q * T l + y' % (2 * l) * X l + p - T0 k =
        q * T l + (y' % (2 * l) * X l + p) := by omega
    have hseg := seg_lt hs hp
    have h4 := Nat.div_add_mod' y' (2 * l)
    rw [h3, radix_div hseg, radix_mod hseg, radix_div hp]
    ext
    · dsimp only
      omega
    · rfl

lemma out3 (y : ℕ) : ((rel k l Q r 3).filter (fun t => t.1 = y)).card ≤ 2 * k + X5 l := by
  apply card_le_two_images (f1 := fun c => (y, y / r * (2 * k) + c))
    (f2 := fun x => (y, F0 k + (y - Z0 k r) / H l * F l +
      (y - Z0 k r) % H l / (2 * l) * X5 l + x))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel3.mp ht with ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ |
      ⟨q, b, s, x, ⟨⟨⟨-, hb⟩, hs⟩, hx⟩, rfl⟩
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩)
    rw [radix_div hu]
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, ?_⟩)
    have h3 : Z0 k r + q * H l + b * (2 * l) + s - Z0 k r = q * H l + (b * (2 * l) + s) := by
      omega
    have hcell := cell_lt hb hs
    rw [h3, radix_div hcell, radix_mod hcell, radix_div hs]

lemma in3 (y : ℕ) : ((rel k l Q r 2).filter (fun t => t.2 = y)).card ≤ 1 + X l := by
  apply card_le_two_images (f1 := fun _ => (y / r, y))
    (f2 := fun p => (T0 k + (y - Z0 k r) / H l * T l + (y - Z0 k r) % H l % (2 * l) * X l + p, y))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel2.mp ht with ⟨h0, u, ⟨-, hu⟩, rfl⟩ | ⟨q, s, p, i, ⟨⟨⟨-, hs⟩, hp⟩, hi⟩, rfl⟩
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
      (by norm_num), ?_⟩)
    rw [radix_div hu]
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, ?_⟩)
    have hb := closer_lt (a := p) hi
    have h3 : Z0 k r + q * H l + closer p i * (2 * l) + s - Z0 k r =
        q * H l + (closer p i * (2 * l) + s) := by omega
    have hcell := cell_lt hb hs
    rw [h3, radix_div hcell, radix_mod hcell, radix_mod hs]

lemma out4 (y : ℕ) : ((rel k l Q r 4).filter (fun t => t.1 = y)).card ≤ 2 * k + 1 := by
  apply card_le_two_images (f1 := fun j => (y, j))
    (f2 := fun _ => (y, 2 * k + (y - F0 k) / F l * X5 l + (y - F0 k) % F l % X5 l))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel4.mp ht with ⟨-, h2⟩ | ⟨q, b, x, ⟨⟨-, hb⟩, hx⟩, rfl⟩
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t.2, Finset.mem_range.mpr h2, ?_⟩)
    exact Prod.ext h1.symm rfl
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr
      (by norm_num), ?_⟩)
    have h3 : F0 k + q * F l + b * X5 l + x - F0 k = q * F l + (b * X5 l + x) := by omega
    have hx4 := x4_lt hb hx
    rw [h3, radix_div hx4, radix_mod hx4, radix_mod hx]

lemma in4 (y : ℕ) : ((rel k l Q r 3).filter (fun t => t.2 = y)).card ≤ r + 2 * l := by
  apply card_le_two_images (f1 := fun u => (y / (2 * k) * r + u, y))
    (f2 := fun s => (Z0 k r + (y - F0 k) / F l * H l + (y - F0 k) % F l / X5 l * (2 * l) + s, y))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel3.mp ht with ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ |
      ⟨q, b, s, x, ⟨⟨⟨-, hb⟩, hs⟩, hx⟩, rfl⟩
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩)
    rw [radix_div hc]
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, ?_⟩)
    have h3 : F0 k + q * F l + b * X5 l + x - F0 k = q * F l + (b * X5 l + x) := by omega
    have hx4 := x4_lt hb hx
    rw [h3, radix_div hx4, radix_mod hx4, radix_div hx]

lemma out5 (y : ℕ) : ((rel k l Q r 5).filter (fun t => t.1 = y)).card ≤ M l Q + 1 + 1 + 1 := by
  apply card_le_four_images (f1 := fun a => (y, a * (2 * l + 1)))
    (f2 := fun _ => (y, M l Q * (2 * l + 1) + y))
    (f3 := fun _ => (y, (y - 2 * k) / (2 * l) * (2 * l + 1)))
    (f4 := fun _ => (y, (y - 2 * k) / (2 * l) * (2 * l + 1) + 1 + (y - 2 * k) % (2 * l)))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel5.mp ht with ((⟨a, i, ⟨ha, -⟩, rfl⟩ | ⟨j, -, rfl⟩) | ⟨a, i, ⟨-, hi⟩, rfl⟩) |
      ⟨a, i, ⟨-, hi⟩, rfl⟩
  · dsimp only at h1
    subst h1
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩)))
  · dsimp only at h1
    subst h1
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), rfl⟩)))
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), ?_⟩))
    have h3 : 2 * k + a * (2 * l) + i - 2 * k = a * (2 * l) + i := by omega
    rw [h3, radix_div hi]
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), ?_⟩)
    have h3 : 2 * k + a * (2 * l) + i - 2 * k = a * (2 * l) + i := by omega
    rw [h3, radix_div hi, radix_mod hi]

lemma in5 (y : ℕ) : ((rel k l Q r 4).filter (fun t => t.2 = y)).card ≤ F0 k + 2 * l := by
  apply card_le_two_images (f1 := fun x => (x, y))
    (f2 := fun b => (F0 k + (y - 2 * k) / X5 l * F l + b * X5 l + (y - 2 * k) % X5 l, y))
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel4.mp ht with ⟨h2, -⟩ | ⟨q, b, x, ⟨⟨-, hb⟩, hx⟩, rfl⟩
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr h2, ?_⟩)
    exact Prod.ext rfl h1.symm
  · dsimp only at h1
    subst h1
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, ?_⟩)
    have h3 : 2 * k + q * X5 l + x - 2 * k = q * X5 l + x := by omega
    rw [h3, radix_div hx, radix_mod hx]

/-- Every value outside the holders' domain has degree at most `top`. -/
lemma deg_le {v : ℕ} (hv : v % 6 ≠ 0) : (graph k l Q r).deg v ≤ top k l Q r := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  unfold top
  rcases h6 with h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have h1 := out1 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    have h2 := in1 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    omega
  · have h1 := out2 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    have h2 := in2 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    omega
  · have h1 := out3 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    have h2 := in3 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    omega
  · have h1 := out4 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    have h2 := in4 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    omega
  · have h1 := out5 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    have h2 := in5 (k := k) (l := l) (Q := Q) (r := r) (v / 6)
    omega

/-- A holder's padding alone lifts its degree past `top`. -/
lemma deg_holder {a : ℕ} (ha : a < M l Q) :
    top k l Q r < (graph k l Q r).deg (6 * (a * (2 * l + 1))) := by
  have hsub : (range (pad k l Q r)).image
      (fun p => (a * (2 * l + 1), PB k l Q + a * pad k l Q r + p)) ⊆
      (rel k l Q r 0).filter (fun t => t.1 = a * (2 * l + 1)) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inr ⟨a, p, ⟨ha, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hinj : Function.Injective
      (fun p => (a * (2 * l + 1), PB k l Q + a * pad k l Q r + p)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * (a * (2 * l + 1)) % 6 = 0 := by omega
  have h7 : 6 * (a * (2 * l + 1)) / 6 = a * (2 * l + 1) := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

end Degrees

section Holder

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph k l Q r).deg v ≤ (graph k l Q r).deg u)

include hpos in
/-- In an order non-increasing in degree, at holder `a`'s turn every tuple with no other value of
the holders' domain is live. -/
lemma mem_live_holder {a : ℕ} (ha : a < M l Q) {e : ℕ × ℕ} (he : e ∈ (graph k l Q r).E)
    (h1 : e.1 = 6 * (a * (2 * l + 1)) ∨ e.1 % 6 ≠ 0)
    (h2 : e.2 = 6 * (a * (2 * l + 1)) ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * (a * (2 * l + 1))) → u % 6 = 0 := by
    intro u hu
    by_contra hne
    have h3 := hpos u _ hu
    have h4 := deg_le (k := k) (l := l) (Q := Q) (r := r) hne
    have h5 := deg_holder (k := k) (r := r) ha
    omega
  refine ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)
  · rcases h2 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)

end Holder

/-- A tuple into holder `a`: from one of its closers or one of its private rest starts. -/
lemma into_holder {a x : ℕ} (ha : a < M l Q) (hE : (x, 6 * (a * (2 * l + 1))) ∈ (graph k l Q r).E) :
    (∃ i < k, x = 6 * closer a i + 5) ∨ (∃ i < 2 * l, x = 6 * (2 * k + a * (2 * l) + i) + 5) := by
  have hd := decode (R := rel k l Q r) hE
  have h5 : x % 6 = 5 := by omega
  have h6 : 6 * (a * (2 * l + 1)) / 6 = a * (2 * l + 1) := by omega
  rw [h5, h6] at hd
  rcases mem_rel5.mp hd.1 with ((⟨a', i, ⟨-, hi⟩, h⟩ | ⟨j, -, h⟩) | ⟨a', i, ⟨-, hi⟩, h⟩) |
      ⟨a', i, ⟨-, hi⟩, h⟩
  · have haa : a' * (2 * l + 1) = a * (2 * l + 1) := congrArg Prod.snd h
    have haa' : a' = a := Nat.eq_of_mul_eq_mul_right (by omega) haa
    have hx : closer a' i = x / 6 := congrArg Prod.fst h
    subst haa'
    exact Or.inl ⟨i, hi, by omega⟩
  · have h1 : M l Q * (2 * l + 1) + j = a * (2 * l + 1) := congrArg Prod.snd h
    have h2 := Nat.mul_le_mul_right (2 * l + 1) (show a + 1 ≤ M l Q from ha)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  · have haa : a' * (2 * l + 1) = a * (2 * l + 1) := congrArg Prod.snd h
    have haa' : a' = a := Nat.eq_of_mul_eq_mul_right (by omega) haa
    have hx : 2 * k + a' * (2 * l) + i = x / 6 := congrArg Prod.fst h
    subst haa'
    exact Or.inr ⟨i, hi, by omega⟩
  · have hmm : a' * (2 * l + 1) + 1 + i = a * (2 * l + 1) := congrArg Prod.snd h
    rcases lt_or_ge a' a with h3 | h3
    · have := Nat.mul_le_mul_right (2 * l + 1) (show a' + 1 ≤ a from h3)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have := Nat.mul_le_mul_right (2 * l + 1) h3
      omega

/-- A tuple out of one of R8's values of the fourth domain goes to a closer. -/
lemma from_four {x y : ℕ} (hx : x < F0 k) (hE : (6 * x + 4, y) ∈ (graph k l Q r).E) :
    y % 6 = 5 ∧ y / 6 < 2 * k := by
  have hd := decode (R := rel k l Q r) hE
  have h4 : (6 * x + 4) % 6 = 4 := by omega
  have h5 : (6 * x + 4) / 6 = x := by omega
  rw [h4, h5] at hd
  refine ⟨by omega, ?_⟩
  rcases mem_rel4.mp hd.1 with ⟨-, h2⟩ | ⟨q, b, x', -, h⟩
  · exact h2
  · have : F0 k + q * F l + b * X5 l + x' = x := congrArg Prod.fst h
    omega

/-- A tuple out of one of R8's meeting values goes to one of R8's values of the fourth domain. -/
lemma from_meet {z y : ℕ} (hz : z < Z0 k r) (hE : (6 * z + 3, y) ∈ (graph k l Q r).E) :
    y % 6 = 4 ∧ y / 6 < F0 k := by
  have hd := decode (R := rel k l Q r) hE
  have h3 : (6 * z + 3) % 6 = 3 := by omega
  have h4 : (6 * z + 3) / 6 = z := by omega
  rw [h3, h4] at hd
  refine ⟨by omega, ?_⟩
  rcases mem_rel3.mp hd.1 with ⟨h, u, c, ⟨⟨hh, -⟩, hc⟩, h'⟩ | ⟨q, b, s, x, -, h'⟩
  · have : h * (2 * k) + c = y / 6 := congrArg Prod.snd h'
    have := four_lt hh hc
    omega
  · have : Z0 k r + q * H l + b * (2 * l) + s = z := congrArg Prod.fst h'
    omega

/-- A copy's value of the fourth domain feeds exactly one rest start. -/
lemma from_four_copy {q b x y : ℕ} (hb : b < 2 * l) (hx : x < X5 l)
    (hE : (6 * (F0 k + q * F l + b * X5 l + x) + 4, y) ∈ (graph k l Q r).E) :
    y = 6 * (2 * k + q * X5 l + x) + 5 := by
  have hd := decode (R := rel k l Q r) hE
  have h4 : (6 * (F0 k + q * F l + b * X5 l + x) + 4) % 6 = 4 := by omega
  have h5 : (6 * (F0 k + q * F l + b * X5 l + x) + 4) / 6 = F0 k + q * F l + b * X5 l + x := by
    omega
  rw [h4, h5] at hd
  rcases mem_rel4.mp hd.1 with ⟨h1, -⟩ | ⟨q', b', x', ⟨⟨-, hb'⟩, hx'⟩, h⟩
  · dsimp only at h1
    omega
  · have h1 : F0 k + q' * F l + b' * X5 l + x' = F0 k + q * F l + b * X5 l + x :=
      congrArg Prod.fst h
    have h2 : 2 * k + q' * X5 l + x' = y / 6 := congrArg Prod.snd h
    have e1 : q' * F l + (b' * X5 l + x') = q * F l + (b * X5 l + x) := by omega
    obtain ⟨rfl, h3⟩ := radix_inj (x4_lt hb' hx') (x4_lt hb hx) e1
    obtain ⟨-, rfl⟩ := radix_inj hx' hx h3
    omega

/-- The rest-start index of holder `q (2 l)^2 + m`'s private rest start `i`, read in its copy. -/
lemma rest_index {q m i : ℕ} :
    2 * k + (q * H l + m) * (2 * l) + i = 2 * k + q * X5 l + (m * (2 * l) + i) := by
  have e : (q * H l + m) * (2 * l) = q * X5 l + m * (2 * l) := by unfold X5; ring
  omega

lemma local_lt {m i : ℕ} (hm : m < H l) (hi : i < 2 * l) : m * (2 * l) + i < X5 l := by
  have := radix_lt (b' := 0) hi hm
  unfold X5
  omega

lemma holder_lt {q m : ℕ} (hq : q < Q) (hm : m < H l) : q * H l + m < M l Q := by
  have := Nat.mul_le_mul_right (H l) (show q + 1 ≤ Q from hq)
  rw [Nat.add_mul, Nat.one_mul] at this
  unfold M
  omega

/-- A tuple out of a closer goes to a holder taking that closer, or to the closer's dummy. -/
lemma from_closer {c u : ℕ} (hc : c < 2 * k) (hE : (6 * c + 5, u) ∈ (graph k l Q r).E) :
    (∃ a < M l Q, ∃ i < k, closer a i = c ∧ u = 6 * (a * (2 * l + 1))) ∨
      u = 6 * (M l Q * (2 * l + 1) + c) := by
  have hd := decode (R := rel k l Q r) hE
  have h5 : (6 * c + 5) % 6 = 5 := by omega
  have h6 : (6 * c + 5) / 6 = c := by omega
  rw [h5, h6] at hd
  have hu : u % 6 = 0 := by omega
  rcases mem_rel5.mp hd.1 with ((⟨a, i, ⟨ha, hi⟩, h⟩ | ⟨j, -, h⟩) | ⟨a, i, -, h⟩) | ⟨a, i, -, h⟩
  · have h1 : closer a i = c := congrArg Prod.fst h
    have h2 : a * (2 * l + 1) = u / 6 := congrArg Prod.snd h
    exact Or.inl ⟨a, ha, i, hi, h1, by omega⟩
  · have h1 : j = c := congrArg Prod.fst h
    have h2 : M l Q * (2 * l + 1) + j = u / 6 := congrArg Prod.snd h
    exact Or.inr (by omega)
  · have h1 : 2 * k + a * (2 * l) + i = c := congrArg Prod.fst h
    omega
  · have h1 : 2 * k + a * (2 * l) + i = c := congrArg Prod.fst h
    omega

/-- A tuple out of holder `a`'s private rest start `i` goes to the holder or to its dummy. -/
lemma from_private {a i u : ℕ} (hi : i < 2 * l)
    (hE : (6 * (2 * k + a * (2 * l) + i) + 5, u) ∈ (graph k l Q r).E) :
    u = 6 * (a * (2 * l + 1)) ∨ u = 6 * (a * (2 * l + 1) + 1 + i) := by
  have hd := decode (R := rel k l Q r) hE
  have h5 : (6 * (2 * k + a * (2 * l) + i) + 5) % 6 = 5 := by omega
  have h6 : (6 * (2 * k + a * (2 * l) + i) + 5) / 6 = 2 * k + a * (2 * l) + i := by omega
  rw [h5, h6] at hd
  have hu : u % 6 = 0 := by omega
  rcases mem_rel5.mp hd.1 with ((⟨a', i', ⟨-, hi'⟩, h⟩ | ⟨j, hj, h⟩) | ⟨a', i', ⟨-, hi'⟩, h⟩) |
      ⟨a', i', ⟨-, hi'⟩, h⟩
  · have h1 : closer a' i' = 2 * k + a * (2 * l) + i := congrArg Prod.fst h
    have := closer_lt (a := a') hi'
    omega
  · have h1 : j = 2 * k + a * (2 * l) + i := congrArg Prod.fst h
    omega
  · have h1 : 2 * k + a' * (2 * l) + i' = 2 * k + a * (2 * l) + i := congrArg Prod.fst h
    have h2 : a' * (2 * l + 1) = u / 6 := congrArg Prod.snd h
    obtain ⟨haa, -⟩ := radix_inj hi' hi (by omega : a' * (2 * l) + i' = a * (2 * l) + i)
    rw [haa] at h2
    exact Or.inl (by omega)
  · have h1 : 2 * k + a' * (2 * l) + i' = 2 * k + a * (2 * l) + i := congrArg Prod.fst h
    have h2 : a' * (2 * l + 1) + 1 + i' = u / 6 := congrArg Prod.snd h
    obtain ⟨haa, hii⟩ := radix_inj hi' hi (by omega : a' * (2 * l) + i' = a * (2 * l) + i)
    rw [haa, hii] at h2
    exact Or.inr (by omega)

/-- A value of the holders' domain with an out-tuple is a holder. -/
lemma holder_of_out {u y : ℕ} (hu : u % 6 = 0) (hE : (u, y) ∈ (graph k l Q r).E) :
    ∃ a < M l Q, u = 6 * (a * (2 * l + 1)) := by
  have hd := decode (R := rel k l Q r) hE
  rw [hu] at hd
  rcases mem_rel0.mp hd.1 with (⟨a, c, e, ⟨⟨ha, -⟩, -⟩, h⟩ | ⟨q, m, c, ⟨⟨hq, hm⟩, -⟩, h⟩) |
      ⟨a, p, ⟨ha, -⟩, h⟩
  · have h1 : a * (2 * l + 1) = u / 6 := congrArg Prod.fst h
    exact ⟨a, ha, by omega⟩
  · have h1 : (q * H l + m) * (2 * l + 1) = u / 6 := congrArg Prod.fst h
    exact ⟨q * H l + m, holder_lt hq hm, by omega⟩
  · have h1 : a * (2 * l + 1) = u / 6 := congrArg Prod.fst h
    exact ⟨a, ha, by omega⟩

/-- Only holder `a` takes all of `a`'s closers. -/
lemma owns_S (hk : 2 ≤ k) (hM : M l Q ≤ 2 ^ k) {a u : ℕ} (ha : a < M l Q)
    (h : ∀ x ∈ S k a, (x, u) ∈ (graph k l Q r).E) : u = 6 * (a * (2 * l + 1)) := by
  have hmem : ∀ i < k, (6 * closer a i + 5, u) ∈ (graph k l Q r).E := fun i hi =>
    h _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  rcases from_closer (closer_lt (a := a) (show 0 < k by omega)) (hmem 0 (by omega)) with
    ⟨a', ha', -, -, -, hu⟩ | hu
  · have hsub : S k a ⊆ S k a' := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' := Finset.mem_range.mp hi
      rcases from_closer (closer_lt (a := a) hi') (hmem i hi') with
        ⟨a'', ha'', i'', hi'', hc'', hu'⟩ | hu'
      · rw [hu] at hu'
        have h1 : a' * (2 * l + 1) = a'' * (2 * l + 1) := by omega
        have h2 : a' = a'' := Nat.eq_of_mul_eq_mul_right (by omega) h1
        rw [← h2] at hc''
        exact Finset.mem_image.mpr ⟨i'', Finset.mem_range.mpr hi'', by rw [hc'']⟩
      · rw [hu] at hu'
        have := Nat.mul_le_mul_right (2 * l + 1) (show a' + 1 ≤ M l Q from ha')
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    have heq : S k a = S k a' := Finset.eq_of_subset_of_card_le hsub (by rw [card_S, card_S])
    have := S_inj (k := k) (by omega) (by omega) heq
    rw [this]
    exact hu
  · rcases from_closer (closer_lt (a := a) (show 1 < k by omega)) (hmem 1 (by omega)) with
      ⟨a'', ha'', -, -, -, hu'⟩ | hu'
    · rw [hu] at hu'
      have := Nat.mul_le_mul_right (2 * l + 1) (show a'' + 1 ≤ M l Q from ha'')
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · rw [hu] at hu'
      have h1 : closer a 0 = closer a 1 := by omega
      have := closer_inj h1
      omega

section Holder

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph k l Q r).deg v ≤ (graph k l Q r).deg u)

include hpos in
/-- At its turn holder `a`'s closers are rest starts. -/
lemma mem_restStarts_closer {a i : ℕ} (ha : a < M l Q) (hi : i < k) :
    6 * closer a i + 5 ∈ (graph k l Q r).restStarts
      ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1))))) (6 * (a * (2 * l + 1))) := by
  have hc := closer_lt (a := a) hi
  rw [(graph k l Q r).mem_restStarts]
  refine ⟨mem_live_holder hpos ha (t5 ha hi) (Or.inr (by omega)) (Or.inl rfl), ?_, ?_⟩
  · rintro ⟨e', he', h2, h1, hch⟩
    dsimp only at h1 h2
    have he'' : (e'.1, 6 * (a * (2 * l + 1))) ∈ (graph k l Q r).E := by
      rw [← h2]
      exact he'
    rcases into_holder ha he'' with ⟨i', hi', hx⟩ | ⟨i', hi', hx⟩
    · have he1 : e' = (6 * closer a i' + 5, 6 * (a * (2 * l + 1))) := Prod.ext hx h2
      rw [he1, k5 (closer_lt hi'), k5 hc] at hch
      have := cw_inj (by have := closer_lt (a := a) hi'; omega) (by omega) hch
      apply h1
      rw [he1]
      dsimp only
      rw [this]
    · have he1 : e' = (6 * (2 * k + a * (2 * l) + i') + 5, 6 * (a * (2 * l + 1))) :=
        Prod.ext hx h2
      rw [he1, k5b hi', k5 hc] at hch
      have := cw_inj (by omega) (by omega) hch
      omega
  · refine ⟨(6 * closer a i + 5, 6 * (M l Q * (2 * l + 1) + closer a i)), t5d hc, rfl, ?_, ?_⟩
    · dsimp only
      have := Nat.mul_le_mul_right (2 * l + 1) (show a + 1 ≤ M l Q from ha)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · rw [k5 hc, k5 hc]

include hpos in
/-- At its turn holder `a`'s private rest starts are rest starts. -/
lemma mem_restStarts_private {a i : ℕ} (ha : a < M l Q) (hi : i < 2 * l) :
    6 * (2 * k + a * (2 * l) + i) + 5 ∈ (graph k l Q r).restStarts
      ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1))))) (6 * (a * (2 * l + 1))) := by
  rw [(graph k l Q r).mem_restStarts]
  refine ⟨mem_live_holder hpos ha (t5b ha hi) (Or.inr (by omega)) (Or.inl rfl), ?_, ?_⟩
  · rintro ⟨e', he', h2, h1, hch⟩
    dsimp only at h1 h2
    have he'' : (e'.1, 6 * (a * (2 * l + 1))) ∈ (graph k l Q r).E := by
      rw [← h2]
      exact he'
    rcases into_holder ha he'' with ⟨i', hi', hx⟩ | ⟨i', hi', hx⟩
    · have hc' := closer_lt (a := a) hi'
      have he1 : e' = (6 * closer a i' + 5, 6 * (a * (2 * l + 1))) := Prod.ext hx h2
      rw [he1, k5 hc', k5b hi] at hch
      have := cw_inj (by omega) (by omega) hch
      omega
    · have he1 : e' = (6 * (2 * k + a * (2 * l) + i') + 5, 6 * (a * (2 * l + 1))) :=
        Prod.ext hx h2
      rw [he1, k5b hi', k5b hi] at hch
      have := cw_inj (by omega) (by omega) hch
      apply h1
      rw [he1]
      dsimp only
      have hii : i' = i := by omega
      rw [hii]
  · refine ⟨(6 * (2 * k + a * (2 * l) + i) + 5, 6 * (a * (2 * l + 1) + 1 + i)), t5bd ha hi, rfl,
      by dsimp only; omega, ?_⟩
    rw [k5b hi, k5b hi]

include hpos in
/-- Every closer of holder `a` reaches each of R8's meeting values through a value of the fourth
domain joined thin there. -/
lemma rIn_closer_nonempty {a h u i : ℕ} (ha : a < M l Q) (hh : h < T0 k) (hu : u < r)
    (hi : i < k) :
    ((graph k l Q r).rIn ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
      (6 * (h * r + u) + 3) (6 * closer a i + 5)).Nonempty := by
  have hc := closer_lt (a := a) hi
  have hk : 0 < 2 * k := by omega
  have hq := four_lt hh hk
  refine ⟨6 * (h * (2 * k) + 0) + 4, (graph k l Q r).mem_rIn.mpr ⟨?_, ?_, ?_⟩⟩
  · exact mem_live_holder hpos ha (t3 hh hu hk) (Or.inr (by omega)) (Or.inr (by omega))
  · exact mem_live_holder hpos ha (t4 hq hc) (Or.inr (by omega)) (Or.inr (by omega))
  · rintro ⟨e', he', h1, h2, hch⟩
    dsimp only at h1 h2
    have he'' : (6 * (h * (2 * k) + 0) + 4, e'.2) ∈ (graph k l Q r).E := by
      rw [← h1]
      exact he'
    obtain ⟨h5, hlt⟩ := from_four hq he''
    have he1 : e' = (6 * (h * (2 * k) + 0) + 4, 6 * (e'.2 / 6) + 5) := Prod.ext h1 (by omega)
    rw [he1, k4 hq, k4 hq] at hch
    have := cw_inj (by omega) (by omega) hch
    apply h2
    rw [he1]
    dsimp only
    rw [this]

include hpos in
/-- At its turn holder `a`'s rest starts reaching one of R8's meeting values are its closers. -/
lemma rset_holder {a h u : ℕ} (ha : a < M l Q) (hh : h < T0 k) (hu : u < r) :
    (graph k l Q r).rset ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
      (6 * (a * (2 * l + 1))) (6 * (h * r + u) + 3) = S k a := by
  ext x5
  rw [(graph k l Q r).mem_rset]
  constructor
  · rintro ⟨hx, ⟨x4, hx4⟩⟩
    obtain ⟨hl, -, -⟩ := (graph k l Q r).mem_restStarts.mp hx
    have hE := ((graph k l Q r).mem_liveAt.mp hl).1
    obtain ⟨h1, h2, -⟩ := (graph k l Q r).mem_rIn.mp hx4
    have hE1 := ((graph k l Q r).mem_liveAt.mp h1).1
    have hE2 := ((graph k l Q r).mem_liveAt.mp h2).1
    obtain ⟨h4, hlt⟩ := from_meet (meet_lt hh hu) hE1
    have hx4e : x4 = 6 * (x4 / 6) + 4 := by omega
    rw [hx4e] at hE2
    obtain ⟨-, hlt5⟩ := from_four hlt hE2
    rcases into_holder ha hE with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · omega
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    exact ⟨mem_restStarts_closer hpos ha hi', rIn_closer_nonempty hpos ha hh hu hi'⟩

include hpos in
/-- Holder `a`'s fat first steps reach every one of R8's meeting values. -/
lemma mem_fwdMeet_holder {a h u : ℕ} (ha : a < M l Q) (hh : h < T0 k) (hu : u < r) :
    6 * (h * r + u) + 3 ∈ (graph k l Q r).fwdMeet
      ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1))))) (6 * (a * (2 * l + 1))) := by
  have hk : 0 < 2 * k := by unfold T0 at hh; nlinarith
  have hdiv : h / (2 * k) * (2 * k) + h % (2 * k) = h := Nat.div_add_mod' h (2 * k)
  have hc : h / (2 * k) < 2 * k := by
    rw [Nat.div_lt_iff_lt_mul hk]
    unfold T0 at hh
    exact hh
  have hc2 : h % (2 * k) < 2 * k := Nat.mod_lt _ hk
  have e1 := t1 (l := l) (Q := Q) (r := r) hc ha (by norm_num : 1 < 2) hc2
  rw [hdiv] at e1
  refine (graph k l Q r).mem_fwdMeet
    (mem_live_holder hpos ha (t0 ha hc (by norm_num : 1 < 2)) (Or.inl rfl) (Or.inr (by omega)))
    ⟨(6 * (a * (2 * l + 1)), 6 * (2 * (h / (2 * k) * M l Q + a) + 0) + 1),
      t0 ha hc (by norm_num), rfl, by dsimp only; omega,
      by rw [k0 ha hc (by norm_num), k0 ha hc (by norm_num)]⟩
    (mem_live_holder hpos ha e1 (Or.inr (by omega)) (Or.inr (by omega)))
    (mem_live_holder hpos ha (t2 hh hu) (Or.inr (by omega)) (Or.inr (by omega)))

include hpos in
/-- At its turn holder `a` keys each of R8's meeting values with its closers. -/
lemma mem_ukeys_holder (hk : 0 < k) {a h u : ℕ} (ha : a < M l Q) (hh : h < T0 k) (hu : u < r) :
    (6 * (h * r + u) + 3, S k a) ∈ (graph k l Q r).ukeys pos (6 * (a * (2 * l + 1))) := by
  have hrs := rset_holder hpos ha hh hu
  have hne : ((graph k l Q r).rset ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
      (6 * (a * (2 * l + 1))) (6 * (h * r + u) + 3)).Nonempty := by
    rw [hrs]
    exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩⟩
  have := (graph k l Q r).mem_ukeys (mem_fwdMeet_holder hpos ha hh hu) hne
  rwa [hrs] at this

include hpos in
/-- At its turn one of R8's values of the fourth domain reaches exactly holder `a`'s closers. -/
lemma startsFrom_holder {a x : ℕ} (ha : a < M l Q) (hx : x < F0 k) :
    startsFrom ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
      (6 * (a * (2 * l + 1))) (6 * x + 4) = S k a := by
  ext x5
  rw [mem_startsFrom]
  constructor
  · rintro ⟨h1, h2⟩
    have hE1 := ((graph k l Q r).mem_liveAt.mp h1).1
    have hE2 := ((graph k l Q r).mem_liveAt.mp h2).1
    obtain ⟨-, hlt⟩ := from_four hx hE1
    rcases into_holder ha hE2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · omega
  · intro hx5
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx5
    have hi' := Finset.mem_range.mp hi
    have hc := closer_lt (a := a) hi'
    exact ⟨mem_live_holder hpos ha (t4 hx hc) (Or.inr (by omega)) (Or.inr (by omega)),
      mem_live_holder hpos ha (t5 ha hi') (Or.inr (by omega)) (Or.inl rfl)⟩

include hpos in
/-- At its turn holder `a`'s joint `U` at one of R8's meeting values holds each of its `2 k`
values of the fourth domain with `a`'s closers. -/
lemma mem_jointU_holder (hk : 0 < k) {a h u c : ℕ} (ha : a < M l Q) (hh : h < T0 k) (hu : u < r)
    (hc : c < 2 * k) :
    (6 * (h * (2 * k) + c) + 4, S k a) ∈
      jointU ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1))))) (6 * (a * (2 * l + 1)))
        (6 * (h * r + u) + 3) := by
  classical
  have hS := startsFrom_holder hpos ha (four_lt hh hc)
  have hne : (startsFrom ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
      (6 * (a * (2 * l + 1))) (6 * (h * (2 * k) + c) + 4)).Nonempty := by
    rw [hS]
    exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩⟩
  rw [← hS]
  unfold jointU
  refine Finset.mem_image.mpr ⟨6 * (h * (2 * k) + c) + 4, Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(6 * (h * r + u) + 3, 6 * (h * (2 * k) + c) + 4),
      Finset.mem_filter.mpr ⟨mem_live_holder hpos ha (t3 hh hu hc) (Or.inr (by omega))
        (Or.inr (by omega)), rfl⟩, rfl⟩, hne⟩, rfl⟩

include hpos in
/-- Every entry of holder `a`'s joint `U` at one of R8's meeting values comes with `a`'s
closers. -/
lemma jointU_snd_holder {a h u : ℕ} (ha : a < M l Q) (hh : h < T0 k) (hu : u < r)
    {p : ℕ × Finset ℕ}
    (hp : p ∈ jointU ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
      (6 * (a * (2 * l + 1))) (6 * (h * r + u) + 3)) : p.2 = S k a := by
  classical
  unfold jointU at hp
  obtain ⟨x4, hx4, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hx4z, -⟩ := Finset.mem_filter.mp hx4
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx4z
  obtain ⟨heA, he1⟩ := Finset.mem_filter.mp he
  have hE : (6 * (h * r + u) + 3, e.2) ∈ (graph k l Q r).E := by
    rw [← he1]
    exact ((graph k l Q r).mem_liveAt.mp heA).1
  obtain ⟨h4, hlt⟩ := from_meet (meet_lt hh hu) hE
  change startsFrom _ _ e.2 = S k a
  have he2 : e.2 = 6 * (e.2 / 6) + 4 := by omega
  rw [he2]
  exact startsFrom_holder hpos ha hlt

include hpos in
lemma card_jointU_holder (hk : 0 < k) {a h u : ℕ} (ha : a < M l Q) (hh : h < T0 k)
    (hu : u < r) :
    2 * k ≤ (jointU ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
      (6 * (a * (2 * l + 1))) (6 * (h * r + u) + 3)).card := by
  classical
  calc 2 * k = ((range (2 * k)).image (fun c => (6 * (h * (2 * k) + c) + 4, S k a))).card := by
        rw [Finset.card_image_of_injective _ (fun c c' hcc => by
          have := congrArg Prod.fst hcc
          dsimp only at this
          omega), Finset.card_range]
    _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
        exact mem_jointU_holder hpos hk ha hh hu (Finset.mem_range.mp hc)

include hpos in
/-- Holder `q (2 l)^2 + m`'s band reaches every two-step value of its copy, through a tuple fat
at the holder. -/
lemma mem_fwdTwo_holder (hl : 0 < l) {q m s p : ℕ} (hq : q < Q) (hm : m < H l) (hs : s < 2 * l)
    (hp : p < X l) :
    6 * (T0 k + q * T l + s * X l + p) + 2 ∈ (graph k l Q r).fwdTwo
      ((graph k l Q r).liveAt pos (pos (6 * ((q * H l + m) * (2 * l + 1)))))
      (6 * ((q * H l + m) * (2 * l + 1))) := by
  have ha : q * H l + m < M l Q := by
    have := Nat.mul_le_mul_right (H l) (show q + 1 ≤ Q from hq)
    rw [Nat.add_mul, Nat.one_mul] at this
    unfold M
    omega
  obtain ⟨c, hc, hcs⟩ := ClusterRows.exists_band hl hs m
  have hy : m + c < P0 l := by unfold P0; omega
  have e1 := t1b (k := k) (r := r) hq hy hp
  rw [hcs] at e1
  have e2 : Y1 k l Q + q * P0 l + (m + c) = Y1 k l Q + q * P0 l + m + c := by omega
  rw [e2] at e1
  have hc' : (if c = 0 then 1 else 0) < 2 * l := by split_ifs <;> omega
  refine (graph k l Q r).mem_fwdTwo
    (mem_live_holder hpos ha (t0b hq hm hc) (Or.inl rfl) (Or.inr (by omega)))
    ⟨(6 * ((q * H l + m) * (2 * l + 1)),
      6 * (Y1 k l Q + q * P0 l + m + (if c = 0 then 1 else 0)) + 1), t0b hq hm hc', rfl,
      by dsimp only; split_ifs <;> omega, by rw [k0b hq hm hc', k0b hq hm hc]⟩
    (mem_live_holder hpos ha e1 (Or.inr (by omega)) (Or.inr (by omega)))

include hpos in
/-- At holder `q (2 l)^2 + m`'s turn, each of its copy's meeting values reaches each of the
holder's private rest starts through the one value of the fourth domain between them, joined thin
there. -/
lemma mem_rIn_private {q m i b s : ℕ} (hq : q < Q) (hm : m < H l) (hi : i < 2 * l)
    (hb : b < 2 * l) (hs : s < 2 * l) :
    6 * (F0 k + q * F l + b * X5 l + (m * (2 * l) + i)) + 4 ∈
      (graph k l Q r).rIn
        ((graph k l Q r).liveAt pos (pos (6 * ((q * H l + m) * (2 * l + 1)))))
        (6 * (Z0 k r + q * H l + b * (2 * l) + s) + 3)
        (6 * (2 * k + (q * H l + m) * (2 * l) + i) + 5) := by
  have ha : q * H l + m < M l Q := by
    have := Nat.mul_le_mul_right (H l) (show q + 1 ≤ Q from hq)
    rw [Nat.add_mul, Nat.one_mul] at this
    unfold M
    omega
  have hx := local_lt hm hi
  have e4 := t4b (k := k) (r := r) hq hb hx
  rw [← rest_index] at e4
  refine (graph k l Q r).mem_rIn.mpr ⟨mem_live_holder hpos ha (t3b hq hb hs hx)
    (Or.inr (by omega)) (Or.inr (by omega)),
    mem_live_holder hpos ha e4 (Or.inr (by omega)) (Or.inr (by omega)), ?_⟩
  rintro ⟨e', he', h1, h2, -⟩
  dsimp only at h1 h2
  have he'' : (6 * (F0 k + q * F l + b * X5 l + (m * (2 * l) + i)) + 4, e'.2) ∈
      (graph k l Q r).E := by
    rw [← h1]
    exact he'
  have := from_four_copy hb hx he''
  apply h2
  rw [this, rest_index]

/-- The B content of holder `q (2 l)^2 + m`'s private rest start `i` at its copy's two-step value
`(s, p)`. -/
noncomputable def Bc (pos : ℕ → ℕ) (k l Q r q m i s p : ℕ) : Finset (ℕ × Finset ℕ) :=
  (graph k l Q r).bnode ((graph k l Q r).liveAt pos (pos (6 * ((q * H l + m) * (2 * l + 1)))))
    (6 * (T0 k + q * T l + s * X l + p) + 2) (6 * (2 * k + (q * H l + m) * (2 * l) + i) + 5)

include hpos in
/-- That B content holds one pair for each of the set's `l` chains. -/
lemma card_Bc {q m i s p : ℕ} (hq : q < Q) (hm : m < H l) (hi : i < 2 * l) (hs : s < 2 * l)
    (hp : p < X l) : l ≤ (Bc pos k l Q r q m i s p).card := by
  have ha : q * H l + m < M l Q := by
    have := Nat.mul_le_mul_right (H l) (show q + 1 ≤ Q from hq)
    rw [Nat.add_mul, Nat.one_mul] at this
    unfold M
    omega
  have hsub : (range l).image (fun j => (6 * (Z0 k r + q * H l + closer p j * (2 * l) + s) + 3,
      (graph k l Q r).rIn
        ((graph k l Q r).liveAt pos (pos (6 * ((q * H l + m) * (2 * l + 1)))))
        (6 * (Z0 k r + q * H l + closer p j * (2 * l) + s) + 3)
        (6 * (2 * k + (q * H l + m) * (2 * l) + i) + 5))) ⊆ Bc pos k l Q r q m i s p := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj' := Finset.mem_range.mp hj
    exact (graph k l Q r).mem_bnode (mem_live_holder hpos ha (t2b hq hs hp hj')
      (Or.inr (by omega)) (Or.inr (by omega)))
      ⟨_, mem_rIn_private hpos hq hm hi (closer_lt hj') hs⟩
  have hinj : Function.Injective (fun j => (6 * (Z0 k r + q * H l + closer p j * (2 * l) + s) + 3,
      (graph k l Q r).rIn
        ((graph k l Q r).liveAt pos (pos (6 * ((q * H l + m) * (2 * l + 1)))))
        (6 * (Z0 k r + q * H l + closer p j * (2 * l) + s) + 3)
        (6 * (2 * k + (q * H l + m) * (2 * l) + i) + 5))) := by
    intro j j' h
    simp only [Prod.mk.injEq] at h
    have h1 : closer p j * (2 * l) + s = closer p j' * (2 * l) + s := by omega
    obtain ⟨h2, -⟩ := radix_inj hs hs h1
    exact closer_inj h2
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at this

include hpos in
/-- Distinct rest starts, segments and sets give holder `q (2 l)^2 + m` distinct B contents. -/
lemma Bc_inj (hl : 0 < l) {q m i s p i' s' p' : ℕ} (hq : q < Q) (hm : m < H l) (hi : i < 2 * l)
    (hs : s < 2 * l) (hp : p < X l) (hs' : s' < 2 * l) (hp' : p' < X l)
    (h : Bc pos k l Q r q m i s p = Bc pos k l Q r q m i' s' p') : i = i' ∧ s = s' ∧ p = p' := by
  have ha := holder_lt hq hm
  have key : ∀ j < l, s = s' ∧ i = i' ∧ p.testBit j = p'.testBit j := by
    intro j hj
    have hb := closer_lt (a := p) hj
    have hmem : (6 * (Z0 k r + q * H l + closer p j * (2 * l) + s) + 3,
        (graph k l Q r).rIn
          ((graph k l Q r).liveAt pos (pos (6 * ((q * H l + m) * (2 * l + 1)))))
          (6 * (Z0 k r + q * H l + closer p j * (2 * l) + s) + 3)
          (6 * (2 * k + (q * H l + m) * (2 * l) + i) + 5)) ∈ Bc pos k l Q r q m i' s' p' := by
      rw [← h]
      exact (graph k l Q r).mem_bnode (mem_live_holder hpos ha (t2b hq hs hp hj)
        (Or.inr (by omega)) (Or.inr (by omega))) ⟨_, mem_rIn_private hpos hq hm hi hb hs⟩
    obtain ⟨hq1, hq2⟩ := (graph k l Q r).of_mem_bnode hmem
    dsimp only at hq1 hq2
    have hE1 := (graph k l Q r).mem_E_of_liveAt hq1
    have hd := decode (R := rel k l Q r) hE1
    have e2 : (6 * (T0 k + q * T l + s' * X l + p') + 2) % 6 = 2 := by omega
    have e3 : (6 * (T0 k + q * T l + s' * X l + p') + 2) / 6 = T0 k + q * T l + s' * X l + p' := by
      omega
    have e4 : (6 * (Z0 k r + q * H l + closer p j * (2 * l) + s) + 3) / 6 =
        Z0 k r + q * H l + closer p j * (2 * l) + s := by omega
    rw [e2, e3, e4] at hd
    rcases mem_rel2.mp hd.1 with ⟨h0, u, ⟨hh0, -⟩, hh⟩ |
        ⟨q'', s'', p'', j'', ⟨⟨⟨-, hs''⟩, hp''⟩, hj''⟩, hh⟩
    · have : h0 = T0 k + q * T l + s' * X l + p' := congrArg Prod.fst hh
      omega
    · have hh1 : T0 k + q'' * T l + s'' * X l + p'' = T0 k + q * T l + s' * X l + p' :=
        congrArg Prod.fst hh
      have hh2 : Z0 k r + q'' * H l + closer p'' j'' * (2 * l) + s'' =
          Z0 k r + q * H l + closer p j * (2 * l) + s := congrArg Prod.snd hh
      have e5 : q'' * T l + (s'' * X l + p'') = q * T l + (s' * X l + p') := by omega
      obtain ⟨hqq, e6⟩ := radix_inj (seg_lt hs'' hp'') (seg_lt hs' hp') e5
      obtain ⟨hss', hpp⟩ := radix_inj hp'' hp' e6
      rw [hqq] at hh2
      have e7 : closer p'' j'' * (2 * l) + s'' = closer p j * (2 * l) + s := by omega
      obtain ⟨hc, hss⟩ := radix_inj hs'' hs e7
      have hx4 := mem_rIn_private hpos hq hm hi hb hs
      rw [hq2] at hx4
      obtain ⟨-, hl2, -⟩ := (graph k l Q r).mem_rIn.mp hx4
      have h7 := from_four_copy hb (local_lt hm hi) ((graph k l Q r).mem_E_of_liveAt hl2)
      rw [rest_index] at h7
      refine ⟨by omega, by omega, ?_⟩
      rw [hpp] at hc
      have g1 := Bool.toNat_le (p.testBit j)
      have g2 := Bool.toNat_le (p'.testBit j'')
      unfold closer at hc
      have hjj : j'' = j := by omega
      subst hjj
      have g3 : (p'.testBit j'').toNat = (p.testBit j'').toNat := by omega
      cases ha1 : p.testBit j'' <;> cases ha2 : p'.testBit j'' <;> simp_all
  obtain ⟨hss, hii, -⟩ := key 0 hl
  refine ⟨hii, hss, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < l
  · exact (key j hj).2.2
  · have hkj : 2 ^ l ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold X at hp hp'
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

include hpos in
/-- Only holder `q (2 l)^2 + m` makes its B contents. -/
lemma owns_Bc (hl : 0 < l) {q m i s p u : ℕ} (hq : q < Q) (hm : m < H l) (hi : i < 2 * l)
    (hs : s < 2 * l) (hp : p < X l)
    (h : Bc pos k l Q r q m i s p ∈ (graph k l Q r).bkeys pos u) :
    u = 6 * ((q * H l + m) * (2 * l + 1)) := by
  have ha := holder_lt hq hm
  obtain ⟨y2, x5, hy2, hx5, hB⟩ := (graph k l Q r).of_mem_bkeys h
  have hb := closer_lt (a := p) hl
  have hmem : (6 * (Z0 k r + q * H l + closer p 0 * (2 * l) + s) + 3,
      (graph k l Q r).rIn
        ((graph k l Q r).liveAt pos (pos (6 * ((q * H l + m) * (2 * l + 1)))))
        (6 * (Z0 k r + q * H l + closer p 0 * (2 * l) + s) + 3)
        (6 * (2 * k + (q * H l + m) * (2 * l) + i) + 5)) ∈ Bc pos k l Q r q m i s p :=
    (graph k l Q r).mem_bnode (mem_live_holder hpos ha (t2b hq hs hp hl)
      (Or.inr (by omega)) (Or.inr (by omega))) ⟨_, mem_rIn_private hpos hq hm hi hb hs⟩
  rw [← hB] at hmem
  obtain ⟨-, hR⟩ := (graph k l Q r).of_mem_bnode hmem
  dsimp only at hR
  have hx4 := mem_rIn_private hpos hq hm hi hb hs
  rw [hR] at hx4
  obtain ⟨-, hl2, -⟩ := (graph k l Q r).mem_rIn.mp hx4
  have h7 := from_four_copy hb (local_lt hm hi) ((graph k l Q r).mem_E_of_liveAt hl2)
  obtain ⟨hl5, -, -⟩ := (graph k l Q r).mem_restStarts.mp hx5
  have hE5 := (graph k l Q r).mem_E_of_liveAt hl5
  rw [h7, ← rest_index] at hE5
  rcases from_private hi hE5 with hu | hu
  · exact hu
  · exfalso
    obtain ⟨y1, hy1⟩ := (graph k l Q r).out_of_mem_fwdTwo hy2
    have hE1 := (graph k l Q r).mem_E_of_liveAt hy1
    rw [hu] at hE1
    obtain ⟨a', -, h'⟩ := holder_of_out (by omega) hE1
    have h8 : (q * H l + m) * (2 * l + 1) + 1 + i = a' * (2 * l + 1) := by omega
    rcases lt_or_ge a' (q * H l + m) with h3 | h3
    · have := Nat.mul_le_mul_right (2 * l + 1) h3.le
      omega
    · rcases Nat.eq_or_lt_of_le h3 with h4 | h4
      · rw [← h4] at h8
        omega
      · have := Nat.mul_le_mul_right (2 * l + 1) (show q * H l + m + 1 ≤ a' from h4)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega

include hpos in
/-- Start-keying at holder `a` makes `(2 k)^2 r` U contents of `k` rest entries that no other
value makes. -/
lemma startNew_ge (hk : 2 ≤ k) (hM : M l Q ≤ 2 ^ k) {a : ℕ} (ha : a < M l Q) :
    T0 k * r * (2 * k + 1) ≤ (graph k l Q r).startNew pos (6 * (a * (2 * l + 1))) := by
  classical
  set D := range (T0 k) ×ˢ range r with hD
  set f : ℕ × ℕ → ℕ × Finset ℕ := fun x => (6 * (x.1 * r + x.2) + 3, S k a) with hf
  have hsum := (graph k l Q r).sum_le_startNew pos (6 * (a * (2 * l + 1))) (D.image f) (by
    intro key hkey
    obtain ⟨⟨h, u⟩, hx, rfl⟩ := Finset.mem_image.mp hkey
    simp only [hD, Finset.mem_product, Finset.mem_range] at hx
    refine ⟨mem_ukeys_holder hpos (by omega) ha hx.1 hx.2, fun v hv hmem => ?_⟩
    have hown := owns_S hk hM ha (fun x hx' => (graph k l Q r).preds_of_mem_ukeys hmem x hx')
    rw [hown] at hv
    exact lt_irrefl _ hv)
  have hinj : Set.InjOn f ↑D := by
    intro x hx y hy hxy
    simp only [hD, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    have h1 : 6 * (x.1 * r + x.2) + 3 = 6 * (y.1 * r + y.2) + 3 := congrArg Prod.fst hxy
    have h2 : x.1 * r + x.2 = y.1 * r + y.2 := by omega
    obtain ⟨h3, h4⟩ := radix_inj hx.2 hy.2 h2
    exact Prod.ext h3 h4
  rw [Finset.sum_image hinj] at hsum
  simp only [hf, card_S] at hsum
  rw [Finset.sum_const, hD, Finset.card_product, Finset.card_range, Finset.card_range,
    smul_eq_mul] at hsum
  exact hsum

include hpos in
/-- Joint keying at holder `a` makes `(2 k)^2 r` U contents of `2 k` entries, each naming `a`'s
closers, which feed no other value. -/
lemma jointNew_ge (hk : 2 ≤ k) (hM : M l Q ≤ 2 ^ k) {a : ℕ} (ha : a < M l Q) :
    T0 k * r * (4 * k + 1) ≤ (graph k l Q r).jointNew pos (6 * (a * (2 * l + 1))) := by
  classical
  set D := range (T0 k) ×ˢ range r with hD
  set f : ℕ × ℕ → ℕ × Finset (ℕ × Finset ℕ) := fun x => (6 * (x.1 * r + x.2) + 3,
    jointU ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1))))) (6 * (a * (2 * l + 1)))
      (6 * (x.1 * r + x.2) + 3)) with hf
  have hsum := (graph k l Q r).sum_le_jointNew pos (6 * (a * (2 * l + 1))) (D.image f) (by
    intro key hkey
    obtain ⟨⟨h, u⟩, hx, rfl⟩ := Finset.mem_image.mp hkey
    simp only [hD, Finset.mem_product, Finset.mem_range] at hx
    have hcard := card_jointU_holder hpos (by omega) ha hx.1 hx.2
    have hne : (jointU ((graph k l Q r).liveAt pos (pos (6 * (a * (2 * l + 1)))))
        (6 * (a * (2 * l + 1))) (6 * (h * r + u) + 3)).Nonempty :=
      Finset.card_pos.mp (by omega)
    refine ⟨(graph k l Q r).mem_jointKeys (mem_fwdMeet_holder hpos ha hx.1 hx.2) hne,
      fun v hv hsub => ?_⟩
    have hnames := names_eq hne (fun p hp => jointU_snd_holder hpos ha hx.1 hx.2 hp)
    simp only [hf] at hsub
    rw [hnames] at hsub
    have hown := owns_S hk hM ha (fun x hx' => (graph k l Q r).mem_preds.mp (hsub hx'))
    rw [hown] at hv
    exact lt_irrefl _ hv)
  have hinj : Set.InjOn f ↑D := by
    intro x hx y hy hxy
    simp only [hD, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    have h1 : 6 * (x.1 * r + x.2) + 3 = 6 * (y.1 * r + y.2) + 3 := congrArg Prod.fst hxy
    have h2 : x.1 * r + x.2 = y.1 * r + y.2 := by omega
    obtain ⟨h3, h4⟩ := radix_inj hx.2 hy.2 h2
    exact Prod.ext h3 h4
  rw [Finset.sum_image hinj] at hsum
  calc T0 k * r * (4 * k + 1) = ∑ _x ∈ D, (4 * k + 1) := by
        rw [Finset.sum_const, hD, Finset.card_product, Finset.card_range, Finset.card_range,
          smul_eq_mul]
    _ ≤ ∑ x ∈ D, (2 * (f x).2.card + 1) := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [hD, Finset.mem_product, Finset.mem_range] at hx
        have := card_jointU_holder hpos (by omega) ha hx.1 hx.2
        simp only [hf]
        omega
    _ ≤ _ := hsum

include hpos in
/-- Opposite-rest at holder `q (2 l)^2 + m` makes `(2 l)^2 2^l` B contents of `l` entries that no
other value makes. -/
lemma oppNew_ge (hl : 0 < l) {q m : ℕ} (hq : q < Q) (hm : m < H l) :
    2 * l * (2 * l) * X l * (2 * l + 1) ≤
      (graph k l Q r).oppNew pos (6 * ((q * H l + m) * (2 * l + 1))) := by
  classical
  have ha := holder_lt hq hm
  set D := (range (2 * l) ×ˢ range (2 * l)) ×ˢ range (X l) with hD
  set f : (ℕ × ℕ) × ℕ → Finset (ℕ × Finset ℕ) := fun x => Bc pos k l Q r q m x.1.1 x.1.2 x.2
    with hf
  have hsum := (graph k l Q r).sum_le_oppNew pos (6 * ((q * H l + m) * (2 * l + 1))) (D.image f)
    (by
    intro B hB
    obtain ⟨⟨⟨i, s⟩, p⟩, hx, rfl⟩ := Finset.mem_image.mp hB
    simp only [hD, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hi, hs⟩, hp⟩ := hx
    have hcard := card_Bc hpos hq hm hi hs hp
    have hne : (Bc pos k l Q r q m i s p).Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨(graph k l Q r).mem_bkeys (mem_fwdTwo_holder hpos hl hq hm hs hp)
      (mem_restStarts_private hpos ha hi) hne, fun v hv hmem => ?_⟩
    have hown := owns_Bc hpos hl hq hm hi hs hp hmem
    rw [hown] at hv
    exact lt_irrefl _ hv)
  have hinj : Set.InjOn f ↑D := by
    intro x hx y hy hxy
    simp only [hD, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    obtain ⟨h1, h2, h3⟩ := Bc_inj hpos hl hq hm hx.1.1 hx.1.2 hx.2 hy.1.2 hy.2 hxy
    exact Prod.ext (Prod.ext h1 h2) h3
  rw [Finset.sum_image hinj] at hsum
  calc 2 * l * (2 * l) * X l * (2 * l + 1) = ∑ _x ∈ D, (2 * l + 1) := by
        rw [Finset.sum_const, hD, Finset.card_product, Finset.card_product, Finset.card_range,
          Finset.card_range, smul_eq_mul]
    _ ≤ ∑ x ∈ D, (2 * (f x).card + 1) := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [hD, Finset.mem_product, Finset.mem_range] at hx
        have := card_Bc hpos hq hm hx.1.1 hx.1.2 hx.2
        simp only [hf]
        omega
    _ ≤ _ := hsum

include hpos in
/-- Every holder adds at least the cheapest of the three keyings' new contents. -/
theorem mixedLB_ge (hk : 2 ≤ k) (hl : 0 < l) (hM : M l Q ≤ 2 ^ k) :
    M l Q * min (T0 k * r * (2 * k + 1))
      (min (T0 k * r * (4 * k + 1)) (2 * l * (2 * l) * X l * (2 * l + 1))) ≤
      (graph k l Q r).mixedLB pos := by
  classical
  set D := range Q ×ˢ range (H l) with hD
  set g : ℕ × ℕ → ℕ := fun x => 6 * ((x.1 * H l + x.2) * (2 * l + 1)) with hg
  have hS : D.image g ⊆ (graph k l Q r).support := by
    intro v hv
    obtain ⟨⟨q, m⟩, hx, rfl⟩ := Finset.mem_image.mp hv
    simp only [hD, Finset.mem_product, Finset.mem_range] at hx
    have hpad : 0 < pad k l Q r := by unfold pad; omega
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, t0p (holder_lt hx.1 hx.2) hpad, rfl⟩)
  have hsum := (graph k l Q r).sum_le_mixedLB pos _ hS
  have hinj : Set.InjOn g ↑D := by
    intro x hx y hy hxy
    simp only [hD, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    have h1 : (x.1 * H l + x.2) * (2 * l + 1) = (y.1 * H l + y.2) * (2 * l + 1) := by
      simp only [hg] at hxy
      omega
    have h2 := Nat.eq_of_mul_eq_mul_right (by omega) h1
    obtain ⟨h3, h4⟩ := radix_inj hx.2 hy.2 h2
    exact Prod.ext h3 h4
  rw [Finset.sum_image hinj] at hsum
  calc M l Q * min (T0 k * r * (2 * k + 1))
        (min (T0 k * r * (4 * k + 1)) (2 * l * (2 * l) * X l * (2 * l + 1))) =
        ∑ _x ∈ D, min (T0 k * r * (2 * k + 1))
          (min (T0 k * r * (4 * k + 1)) (2 * l * (2 * l) * X l * (2 * l + 1))) := by
        rw [Finset.sum_const, hD, Finset.card_product, Finset.card_range, Finset.card_range,
          smul_eq_mul]
        rfl
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [hD, Finset.mem_product, Finset.mem_range] at hx
        have ha := holder_lt hx.1 hx.2
        exact min_le_min (startNew_ge hpos hk hM ha)
          (min_le_min (jointNew_ge hpos hk hM ha) (oppNew_ge hpos hl hx.1 hx.2))
    _ ≤ _ := hsum

end Holder

/-- `N`: the six relations' sizes summed, at most. -/
theorem card_N_le : (graph k l Q r).E.card ≤
    M l Q * (2 * k) * 2 + Q * H l * (2 * l) + M l Q * pad k l Q r +
    (2 * k * M l Q * 2 * (2 * k) + Q * P0 l * X l) + (T0 k * r + Q * (2 * l) * X l * l) +
    (T0 k * r * (2 * k) + Q * (2 * l) * (2 * l) * X5 l) + (F0 k * (2 * k) + Q * (2 * l) * X5 l) +
    (M l Q * k + 2 * k + M l Q * (2 * l) + M l Q * (2 * l)) := by
  change (E (rel k l Q r)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have c0 : (rel k l Q r 0).card ≤
      M l Q * (2 * k) * 2 + Q * H l * (2 * l) + M l Q * pad k l Q r := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_)) ?_) <;>
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c1 : (rel k l Q r 1).card ≤ 2 * k * M l Q * 2 * (2 * k) + Q * P0 l * X l := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c2 : (rel k l Q r 2).card ≤ T0 k * r + Q * (2 * l) * X l * l := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c3 : (rel k l Q r 3).card ≤ T0 k * r * (2 * k) + Q * (2 * l) * (2 * l) * X5 l := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c4 : (rel k l Q r 4).card ≤ F0 k * (2 * k) + Q * (2 * l) * X5 l := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (le_of_eq (by
      simp only [Finset.card_product, Finset.card_range])) ?_)
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c5 : (rel k l Q r 5).card ≤
      M l Q * k + 2 * k + M l Q * (2 * l) + M l Q * (2 * l) := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)) ?_) <;>
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  omega

/-- `2^k` outgrows `256 k^4` from `k = 30`. -/
lemma pow_ge256 (hk : 30 ≤ k) : 256 * k ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by nlinarith [sq_nonneg (n * n), sq_nonneg n]
    calc 256 * (n + 1) ^ 4 ≤ 2 * (256 * n ^ 4) := by nlinarith
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

/-- R18: with `k` pairs on both sides, `k^2` copies and `2^k` meeting values per hub, the value
keyed per value's new contents exceed `C (4 k + 1)^2 N` for the cover's `4 k + 1` chains once
`k ≥ 24 C + 30`, in any order non-increasing in degree. -/
theorem mixed_not_quadratic (C : ℕ) (hk : 24 * C + 30 ≤ k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph k k (k * k) (2 ^ k)).deg v ≤ (graph k k (k * k) (2 ^ k)).deg u) :
    C * (4 * k + 1) ^ 2 * (graph k k (k * k) (2 ^ k)).E.card <
      (graph k k (k * k) (2 ^ k)).mixedLB pos := by
  have hX := pow_ge256 (k := k) (by omega)
  have hk1 : 1 ≤ k := by omega
  have hM : M k (k * k) ≤ 2 ^ k := by
    have : M k (k * k) = 4 * k ^ 4 := by unfold M H; ring
    omega
  have h1 := mixedLB_ge (k := k) (l := k) (Q := k * k) (r := 2 ^ k) hpos (by omega) (by omega) hM
  have hN := card_N_le (k := k) (l := k) (Q := k * k) (r := 2 ^ k)
  have hmin : min (T0 k * 2 ^ k * (2 * k + 1)) (min (T0 k * 2 ^ k * (4 * k + 1))
      (2 * k * (2 * k) * X k * (2 * k + 1))) = T0 k * 2 ^ k * (2 * k + 1) := by
    apply min_eq_left
    apply le_min
    · exact Nat.mul_le_mul_left _ (by omega)
    · unfold T0 X
      exact le_refl _
  rw [hmin] at h1
  simp only [M, H, X, X5, P0, T0, F0, pad, top] at h1 hN
  generalize hBdef : 2 ^ k = B at h1 hN hX ⊢
  have hN' : (graph k k (k * k) B).E.card ≤ B * (14 * k ^ 4 + 10 * k ^ 3 + 4 * k ^ 2) +
      (32 * k ^ 8 + 96 * k ^ 7 + 48 * k ^ 6 + 64 * k ^ 5 + 32 * k ^ 4 + 2 * k) :=
    hN.trans (le_of_eq (by ring))
  have p2 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right hk1 (by norm_num)
  have p3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right hk1 (by norm_num)
  have p1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk1 (by norm_num)
  have p4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk1 (by norm_num)
  have p5 : k ^ 5 ≤ k ^ 8 := Nat.pow_le_pow_right hk1 (by norm_num)
  have p6 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk1 (by norm_num)
  have p7 : k ^ 7 ≤ k ^ 8 := Nat.pow_le_pow_right hk1 (by norm_num)
  have hq1 : B * (14 * k ^ 4 + 10 * k ^ 3 + 4 * k ^ 2) ≤ 28 * (k ^ 4 * B) := by
    have := Nat.mul_le_mul_left B (show 14 * k ^ 4 + 10 * k ^ 3 + 4 * k ^ 2 ≤ 28 * k ^ 4 by omega)
    calc _ ≤ B * (28 * k ^ 4) := this
      _ = 28 * (k ^ 4 * B) := by ring
  have hq2 : 274 * k ^ 8 ≤ 2 * (k ^ 4 * B) := by
    have h := Nat.mul_le_mul_left (k ^ 4) hX
    have e : k ^ 4 * (256 * k ^ 4) = 256 * k ^ 8 := by ring
    omega
  have hN30 : (graph k k (k * k) B).E.card ≤ 30 * (k ^ 4 * B) := by omega
  have hsq : (4 * k + 1) ^ 2 ≤ 25 * k ^ 2 := by nlinarith
  have hB1 : 0 < B := by
    have : 0 < k ^ 4 := by positivity
    omega
  have hpos' : 0 < k ^ 6 * B := by positivity
  have hC : 750 * C < 32 * k := by omega
  have hlow : 32 * k * (k ^ 6 * B) ≤
      k * k * (2 * k * (2 * k)) * (2 * k * (2 * k) * B * (2 * k + 1)) := by
    have e : k * k * (2 * k * (2 * k)) * (2 * k * (2 * k) * B * (2 * k + 1)) =
        32 * k * (k ^ 6 * B) + 16 * (k ^ 6 * B) := by ring
    omega
  calc C * (4 * k + 1) ^ 2 * (graph k k (k * k) B).E.card ≤
        C * (25 * k ^ 2) * (30 * (k ^ 4 * B)) := Nat.mul_le_mul (Nat.mul_le_mul_left C hsq) hN30
    _ = 750 * C * (k ^ 6 * B) := by ring
    _ < 32 * k * (k ^ 6 * B) := (Nat.mul_lt_mul_right hpos').mpr hC
    _ ≤ _ := hlow
    _ ≤ _ := h1

end MixedKeying

end BaseMonoidLattice
