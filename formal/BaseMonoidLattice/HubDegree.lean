/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.DegreeOrder
public import BaseMonoidLattice.HubWedge

/-!
# The degree order meets `N^1.5` at width 2

`docs/MULTI_BASE_LATTICE.md`, the hexagon, first bullet: the degree order is `O(w^1.5 N^1.5)`
(`degree_order_split`), and a width-2 hub instance meets that rate. The hub of `HubWedge.lean`
(`hexagon_hub_instance(d)` of `tools/multi_base/multi_base_k_cycle.py`) is read on `Fin M` with
its six relations named in `ZMod 6` (`restrict`, `hub`), which keeps its tuples and degrees
(`mem_restrict`, `restrict_deg`, `restrict_card`), so `degree_order_split` applies to it as
stated (`hub_loopless`, `hub_degree_order`). Its alphas have degree at least `2 d + 2`, and the
shared middle's values `x1`, `x2` and `z` at most `2 d`, `d + 1` and `2` (`deg_alpha`, `deg_x1`,
`deg_x2`, `deg_z`). So in any order non-increasing in degree every alpha is taken while the
whole middle is live, and its meeting values hold all `d^2` middle values (`middle_mem_meet3`):
the meeting values total at least `d^3` (`sum_meet3_ge`) against `N ≤ 12 d^2`
(`card_hub_E_le`), so `N^3 ≤ 1728 (∑ meet3)^2` (`hub_meets_rate`). Every chain graph on a finite
type has such an order (`exists_degree_order`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {w : ℕ}

section Members

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι]
  (G : ChainGraph V ι w)

omit [Fintype V] in
lemma mem_elimLive {pos : V → ℕ} {v : V} {e : V × V} :
    e ∈ G.elimLive pos v ↔ e ∈ G.E ∧ pos v ≤ pos e.1 ∧ pos v ≤ pos e.2 := by
  unfold elimLive
  rw [Finset.mem_filter]

lemma mem_S1 {pos : V → ℕ} {v u x : V} :
    x ∈ G.S1 pos v u ↔ (v, x) ∈ G.elimLive pos v ∧ (x, u) ∈ G.elimLive pos v := by
  unfold S1
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_meet3 {pos : V → ℕ} {v z : V} :
    z ∈ G.meet3 pos v ↔ ∃ u, (G.S1 pos v u).Nonempty ∧ (u, z) ∈ G.elimLive pos v := by
  unfold meet3
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

end Members

/-- Every chain graph on a finite type has an injective order non-increasing in degree. -/
theorem exists_degree_order {V : Type*} [LinearOrder V] [Finite V] {ι : Type*}
    [DecidableEq ι] (G : ChainGraph V ι w) :
    ∃ pos : V → ℕ, Function.Injective pos ∧ ∀ u v, pos u < pos v → G.deg v ≤ G.deg u := by
  classical
  have := Fintype.ofFinite V
  have hD : ∀ x, G.deg x ≤ ∑ y, G.deg y := fun x =>
    Finset.single_le_sum (f := fun y => G.deg y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have hidx : ∀ x, ((Fintype.equivFin V) x).val < Fintype.card V :=
    fun x => ((Fintype.equivFin V) x).isLt
  refine ⟨fun v => (∑ y, G.deg y - G.deg v) * Fintype.card V + ((Fintype.equivFin V) v).val,
    ?_, ?_⟩
  · intro u v h
    obtain ⟨-, h2⟩ := radix_inj (hidx u) (hidx v) h
    exact (Fintype.equivFin V).injective (Fin.ext h2)
  · intro u v h
    by_contra hlt
    have hv := hD v
    have hlt' : ∑ y, G.deg y - G.deg v < ∑ y, G.deg y - G.deg u := by omega
    have := radix_lt (b' := ((Fintype.equivFin V) u).val) (hidx v) hlt'
    dsimp only at h
    omega

/-- A chain graph on `ℕ` read on `Fin M`: its tuples with both values below `M`, with relation
names sent through `f`, which keeps the names used apart. -/
def restrict (G : ChainGraph ℕ ℕ w) (M : ℕ) {κ : Type*} [DecidableEq κ] (f : ℕ → κ)
    (hf : ∀ e ∈ G.E, ∀ e' ∈ G.E, f (G.rel e) = f (G.rel e') → G.rel e = G.rel e') :
    ChainGraph (Fin M) κ w where
  E := Finset.univ.filter (fun e : Fin M × Fin M => ((e.1 : ℕ), (e.2 : ℕ)) ∈ G.E)
  rel e := f (G.rel ((e.1 : ℕ), (e.2 : ℕ)))
  chainOf e := G.chainOf ((e.1 : ℕ), (e.2 : ℕ))
  isChain := by
    intro r c a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨haE, har, hac⟩ := ha
    obtain ⟨hbE, hbr, hbc⟩ := hb
    have hab := hf _ haE _ hbE (har.trans hbr.symm)
    exact G.isChain (G.rel ((a.1 : ℕ), (a.2 : ℕ))) c ((a.1 : ℕ), (a.2 : ℕ))
      (Finset.mem_filter.mpr ⟨haE, rfl, hac⟩) ((b.1 : ℕ), (b.2 : ℕ))
      (Finset.mem_filter.mpr ⟨hbE, hab.symm, hbc⟩)
  rel_out := by
    intro e he e' he' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact congrArg f (G.rel_out _ he _ he' (by simp only [h]))
  rel_in := by
    intro e he e' he' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact congrArg f (G.rel_in _ he _ he' (by simp only [h]))
  pass := Finset.univ.filter (fun e : Fin M × Fin M => ((e.1 : ℕ), (e.2 : ℕ)) ∈ G.E)
  pass_subset := Finset.Subset.refl _

variable {G : ChainGraph ℕ ℕ w} {M : ℕ} {κ : Type*} [DecidableEq κ] {f : ℕ → κ}
  {hf : ∀ e ∈ G.E, ∀ e' ∈ G.E, f (G.rel e) = f (G.rel e') → G.rel e = G.rel e'}

lemma mem_restrict {e : Fin M × Fin M} :
    e ∈ (G.restrict M f hf).E ↔ ((e.1 : ℕ), (e.2 : ℕ)) ∈ G.E := by
  change e ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma val_pair_injective :
    Function.Injective (fun e : Fin M × Fin M => ((e.1 : ℕ), (e.2 : ℕ))) := by
  intro e e' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- With every value below `M`, the read tuples satisfying a condition are the original ones
satisfying it. -/
lemma restrict_filter_image (hM : ∀ e ∈ G.E, e.1 < M ∧ e.2 < M) (p : ℕ × ℕ → Prop)
    [DecidablePred p] :
    ((G.restrict M f hf).E.filter (fun e => p ((e.1 : ℕ), (e.2 : ℕ)))).image
      (fun e : Fin M × Fin M => ((e.1 : ℕ), (e.2 : ℕ))) = G.E.filter p := by
  ext q
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [Finset.mem_filter, mem_restrict] at he
    exact he
  · rintro ⟨hq, hp⟩
    obtain ⟨a, b⟩ := q
    obtain ⟨ha, hb⟩ := hM _ hq
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    rw [Finset.mem_filter, mem_restrict]
    exact ⟨hq, hp⟩

lemma restrict_card (hM : ∀ e ∈ G.E, e.1 < M ∧ e.2 < M) :
    (G.restrict M f hf).E.card = G.E.card := by
  rw [← Finset.card_image_of_injective _ val_pair_injective]
  congr 1
  ext q
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact mem_restrict.mp he
  · intro hq
    obtain ⟨a, b⟩ := q
    obtain ⟨ha, hb⟩ := hM _ hq
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), mem_restrict.mpr hq, rfl⟩

lemma restrict_outdeg (hM : ∀ e ∈ G.E, e.1 < M ∧ e.2 < M) (v : Fin M) :
    (G.restrict M f hf).outdeg v = G.outdeg v.val := by
  unfold outdeg
  have e1 : (G.restrict M f hf).E.filter (fun e => e.1 = v) =
      (G.restrict M f hf).E.filter (fun e => (((e.1 : ℕ), (e.2 : ℕ))).1 = v.val) :=
    Finset.filter_congr (fun e _ => Fin.val_inj.symm)
  rw [e1, ← restrict_filter_image (f := f) (hf := hf) hM (fun q => q.1 = v.val),
    Finset.card_image_of_injective _ val_pair_injective]

lemma restrict_indeg (hM : ∀ e ∈ G.E, e.1 < M ∧ e.2 < M) (v : Fin M) :
    (G.restrict M f hf).indeg v = G.indeg v.val := by
  unfold indeg
  have e1 : (G.restrict M f hf).E.filter (fun e => e.2 = v) =
      (G.restrict M f hf).E.filter (fun e => (((e.1 : ℕ), (e.2 : ℕ))).2 = v.val) :=
    Finset.filter_congr (fun e _ => Fin.val_inj.symm)
  rw [e1, ← restrict_filter_image (f := f) (hf := hf) hM (fun q => q.2 = v.val),
    Finset.card_image_of_injective _ val_pair_injective]

lemma restrict_deg (hM : ∀ e ∈ G.E, e.1 < M ∧ e.2 < M) (v : Fin M) :
    (G.restrict M f hf).deg v = G.deg v.val := by
  unfold deg
  rw [restrict_outdeg hM, restrict_indeg hM]

end ChainGraph

namespace SixDomains

/-- A six-domain graph's relation names, `e.1 % 6`, stay apart in `ZMod 6`. -/
lemma rel_inj_zmod {w : ℕ} {R : ℕ → Finset (ℕ × ℕ)} {ch : ℕ → ℕ × ℕ → Fin w}
    {hch : ∀ i < 6, ∀ t ∈ R i, ∀ t' ∈ R i, ch i t = ch i t' → Comparable t t'} :
    ∀ e ∈ (graph ch hch).E, ∀ e' ∈ (graph ch hch).E,
      (((graph ch hch).rel e : ℕ) : ZMod 6) = (((graph ch hch).rel e' : ℕ) : ZMod 6) →
      (graph ch hch).rel e = (graph ch hch).rel e' := by
  intro e _ e' _ h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  change e.1 % 6 % 6 = e'.1 % 6 % 6 at h
  change e.1 % 6 = e'.1 % 6
  omega

end SixDomains

namespace HubWedge

open SixDomains

variable {d : ℕ}

/-- A bound on the hub's raw values. -/
def rawB (d : ℕ) : ℕ := 2 * (d * d) + d + 1

/-- The hub's values, as numbers, lie below `hubM d`. -/
def hubM (d : ℕ) : ℕ := 6 * rawB d

lemma hubM_pos (d : ℕ) : 0 < hubM d := by
  unfold hubM rawB
  omega

lemma raw_lt {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (h : t ∈ rel d i) :
    t.1 < rawB d ∧ t.2 < rawB d := by
  unfold rawB
  interval_cases i
  · rcases mem_rel0.mp h with ⟨s, hs, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel1.mp h with ⟨j, hj, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel2.mp h with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · have := radix_lt_sq hj hu
      dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel3.mp h with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · have := radix_lt_sq hj hu
      dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel4.mp h with ⟨j, hj, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel5.mp h with ⟨s, hs, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega

/-- Every tuple of the hub joins values below `hubM d`. -/
lemma hub_lt : ∀ e ∈ (graph d).E, e.1 < hubM d ∧ e.2 < hubM d := by
  rintro ⟨a, b⟩ he
  have hb := raw_lt (Nat.mod_lt a (by norm_num)) (raw_mem (R := rel d) he)
  dsimp only at hb ⊢
  unfold hubM
  constructor <;> omega

/-- The hub read on `Fin (hubM d)`, its six relations named in `ZMod 6`. -/
def hub (d : ℕ) : ChainGraph (Fin (hubM d)) (ZMod 6) 2 :=
  (graph d).restrict (hubM d) (fun n => (n : ZMod 6)) rel_inj_zmod

/-- The number `n` as a value of the hub. -/
def vtx (d n : ℕ) : Fin (hubM d) := ⟨n % hubM d, Nat.mod_lt _ (hubM_pos d)⟩

lemma vtx_val {n : ℕ} (h : n < hubM d) : (vtx d n).val = n := Nat.mod_eq_of_lt h

lemma hub_deg {n : ℕ} (h : n < hubM d) : (hub d).deg (vtx d n) = (graph d).deg n := by
  unfold hub
  rw [ChainGraph.restrict_deg hub_lt, vtx_val h]

lemma mem_hub_E {a b : ℕ} (ha : a < hubM d) (hb : b < hubM d) :
    (vtx d a, vtx d b) ∈ (hub d).E ↔ (a, b) ∈ (graph d).E := by
  unfold hub
  rw [ChainGraph.mem_restrict]
  dsimp only
  rw [vtx_val ha, vtx_val hb]

lemma hub_loopless : ∀ e ∈ (hub d).E, e.1 ≠ e.2 := by
  intro e he h
  unfold hub at he
  have he' := ChainGraph.mem_restrict.mp he
  have hs := dom_step (R := rel d) he'
  rw [h] at hs
  omega

lemma outdeg_raw (v : ℕ) :
    (graph d).outdeg v = ((rel d (v % 6)).filter (fun t => t.1 = v / 6)).card :=
  SixDomains.outdeg_eq v

lemma indeg_raw (v : ℕ) :
    (graph d).indeg v = ((rel d ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
  SixDomains.indeg_eq v

/-- An alpha has its hub tuple and its `d` private tuples each way: degree at least
`2 d + 2`. -/
lemma deg_alpha {s : ℕ} (hs : s < d) : 2 * d + 2 ≤ (graph d).deg (6 * s) := by
  unfold ChainGraph.deg
  rw [outdeg_raw, indeg_raw]
  have h0 : 6 * s % 6 = 0 := by omega
  have h1 : 6 * s / 6 = s := by omega
  rw [h0, h1, show (0 + 5) % 6 = 5 by norm_num]
  have hout : d + 1 ≤ ((rel d 0).filter (fun t => t.1 = s)).card := by
    have hsub : insert (s, 0) ((range d).image (fun u => (s, 1 + (s * d + u)))) ⊆
        (rel d 0).filter (fun t => t.1 = s) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rw [Finset.mem_filter, mem_rel0]
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · exact ⟨Or.inl ⟨s, hs, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨s, u, ⟨hs, Finset.mem_range.mp hu⟩, rfl⟩, rfl⟩
    have hnot : (s, 0) ∉ (range d).image (fun u => (s, 1 + (s * d + u))) := by
      rw [Finset.mem_image]
      rintro ⟨u, -, h⟩
      simp only [Prod.mk.injEq] at h
      omega
    have hinj : Set.InjOn (fun u => (s, 1 + (s * d + u))) ((range d : Finset ℕ) : Set ℕ) := by
      intro u _ u' _ h
      simp only [Prod.mk.injEq] at h
      omega
    calc d + 1 = (insert (s, 0) ((range d).image (fun u => (s, 1 + (s * d + u))))).card := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
            Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  have hin : d + 1 ≤ ((rel d 5).filter (fun t => t.2 = s)).card := by
    have hsub : insert (0, s) ((range d).image (fun u => (1 + (s * d + u), s))) ⊆
        (rel d 5).filter (fun t => t.2 = s) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rw [Finset.mem_filter, mem_rel5]
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · exact ⟨Or.inl ⟨s, hs, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨s, u, ⟨hs, Finset.mem_range.mp hu⟩, rfl⟩, rfl⟩
    have hnot : (0, s) ∉ (range d).image (fun u => (1 + (s * d + u), s)) := by
      rw [Finset.mem_image]
      rintro ⟨u, -, h⟩
      simp only [Prod.mk.injEq] at h
      omega
    have hinj : Set.InjOn (fun u => (1 + (s * d + u), s)) ((range d : Finset ℕ) : Set ℕ) := by
      intro u _ u' _ h
      simp only [Prod.mk.injEq] at h
      omega
    calc d + 1 = (insert (0, s) ((range d).image (fun u => (1 + (s * d + u), s)))).card := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
            Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- `x1`, value `0` of domain 1, has the `d` alphas behind it and the `d` values `x2` ahead:
degree at most `2 d`. -/
lemma deg_x1 : (graph d).deg 1 ≤ 2 * d := by
  unfold ChainGraph.deg
  rw [outdeg_raw, indeg_raw]
  change ((rel d 1).filter (fun t => t.1 = 0)).card + ((rel d 0).filter (fun t => t.2 = 0)).card
    ≤ 2 * d
  have hout : ((rel d 1).filter (fun t => t.1 = 0)).card ≤ d := by
    have hsub : (rel d 1).filter (fun t => t.1 = 0) ⊆ (range d).image (fun j => (0, j)) := by
      intro t ht
      rw [Finset.mem_filter, mem_rel1] at ht
      obtain ⟨h, h1⟩ := ht
      rcases h with ⟨j, hj, rfl⟩ | ⟨s, u, -, rfl⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · dsimp only at h1
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (range d).card := Finset.card_image_le
      _ = d := Finset.card_range d
  have hin : ((rel d 0).filter (fun t => t.2 = 0)).card ≤ d := by
    have hsub : (rel d 0).filter (fun t => t.2 = 0) ⊆ (range d).image (fun s => (s, 0)) := by
      intro t ht
      rw [Finset.mem_filter, mem_rel0] at ht
      obtain ⟨h, h1⟩ := ht
      rcases h with ⟨s, hs, rfl⟩ | ⟨s, u, -, rfl⟩
      · exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
      · dsimp only at h1
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (range d).card := Finset.card_image_le
      _ = d := Finset.card_range d
  omega

/-- `x2_j` has `x1` behind it and its run of `d` middle values ahead: degree at most
`d + 1`. -/
lemma deg_x2 {j : ℕ} (hj : j < d) : (graph d).deg (6 * j + 2) ≤ d + 1 := by
  unfold ChainGraph.deg
  rw [outdeg_raw, indeg_raw]
  have h0 : (6 * j + 2) % 6 = 2 := by omega
  have h1 : (6 * j + 2) / 6 = j := by omega
  rw [h0, h1, show (2 + 5) % 6 = 1 by norm_num]
  have hout : ((rel d 2).filter (fun t => t.1 = j)).card ≤ d := by
    have hsub : (rel d 2).filter (fun t => t.1 = j) ⊆
        (range d).image (fun u => (j, j * d + u)) := by
      intro t ht
      rw [Finset.mem_filter, mem_rel2] at ht
      obtain ⟨h, h1⟩ := ht
      rcases h with ⟨j', u, ⟨-, hu⟩, rfl⟩ | ⟨s, u, -, rfl⟩
      · dsimp only at h1
        subst h1
        exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩
      · dsimp only at h1
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (range d).card := Finset.card_image_le
      _ = d := Finset.card_range d
  have hin : ((rel d 1).filter (fun t => t.2 = j)).card ≤ 1 := by
    have hsub : (rel d 1).filter (fun t => t.2 = j) ⊆ {(0, j)} := by
      intro t ht
      rw [Finset.mem_filter, mem_rel1] at ht
      obtain ⟨h, h1⟩ := ht
      rcases h with ⟨j', -, rfl⟩ | ⟨s, u, -, rfl⟩
      · dsimp only at h1
        subst h1
        exact Finset.mem_singleton_self _
      · dsimp only at h1
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  omega

/-- A middle value has one tuple each way: degree at most `2`. -/
lemma deg_z {j u : ℕ} (hj : j < d) (hu : u < d) : (graph d).deg (6 * (j * d + u) + 3) ≤ 2 := by
  have hlt := radix_lt_sq hj hu
  unfold ChainGraph.deg
  rw [outdeg_raw, indeg_raw]
  have h0 : (6 * (j * d + u) + 3) % 6 = 3 := by omega
  have h1 : (6 * (j * d + u) + 3) / 6 = j * d + u := by omega
  rw [h0, h1, show (3 + 5) % 6 = 2 by norm_num]
  have hout : ((rel d 3).filter (fun t => t.1 = j * d + u)).card ≤ 1 := by
    have hsub : (rel d 3).filter (fun t => t.1 = j * d + u) ⊆ {(j * d + u, j)} := by
      intro t ht
      rw [Finset.mem_filter, mem_rel3] at ht
      obtain ⟨h, h1⟩ := ht
      rcases h with ⟨j', u', ⟨-, hu'⟩, rfl⟩ | ⟨s, u', -, rfl⟩
      · dsimp only at h1
        obtain ⟨rfl, rfl⟩ := radix_inj hu' hu h1
        exact Finset.mem_singleton_self _
      · dsimp only at h1
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  have hin : ((rel d 2).filter (fun t => t.2 = j * d + u)).card ≤ 1 := by
    have hsub : (rel d 2).filter (fun t => t.2 = j * d + u) ⊆ {(j, j * d + u)} := by
      intro t ht
      rw [Finset.mem_filter, mem_rel2] at ht
      obtain ⟨h, h1⟩ := ht
      rcases h with ⟨j', u', ⟨-, hu'⟩, rfl⟩ | ⟨s, u', -, rfl⟩
      · dsimp only at h1
        obtain ⟨rfl, rfl⟩ := radix_inj hu' hu h1
        exact Finset.mem_singleton_self _
      · dsimp only at h1
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  omega

lemma alpha_lt {s : ℕ} (hs : s < d) : 6 * s < hubM d := by
  unfold hubM rawB
  omega

lemma z_lt {j u : ℕ} (hj : j < d) (hu : u < d) : 6 * (j * d + u) + 3 < hubM d := by
  have := radix_lt_sq hj hu
  unfold hubM rawB
  omega

/-- In any order non-increasing in degree, each alpha is taken while the middle is live, and
its meeting values hold every middle value. -/
theorem middle_mem_meet3 (pos : Fin (hubM d) → ℕ)
    (hdeg : ∀ u v, pos u < pos v → (hub d).deg v ≤ (hub d).deg u) {s j u : ℕ}
    (hs : s < d) (hj : j < d) (hu : u < d) :
    vtx d (6 * (j * d + u) + 3) ∈ (hub d).meet3 pos (vtx d (6 * s)) := by
  have hv : 6 * s < hubM d := alpha_lt hs
  have hx : 1 < hubM d := by
    unfold hubM rawB
    omega
  have hy : 6 * j + 2 < hubM d := by
    unfold hubM rawB
    omega
  have hz : 6 * (j * d + u) + 3 < hubM d := z_lt hj hu
  have dv : 2 * d + 2 ≤ (hub d).deg (vtx d (6 * s)) := by
    rw [hub_deg hv]
    exact deg_alpha hs
  have early : ∀ y, (hub d).deg y ≤ 2 * d + 1 → pos (vtx d (6 * s)) ≤ pos y := by
    intro y hy'
    by_contra h
    have := hdeg y (vtx d (6 * s)) (by omega)
    omega
  have px : pos (vtx d (6 * s)) ≤ pos (vtx d 1) := by
    refine early _ ?_
    rw [hub_deg hx]
    have := deg_x1 (d := d)
    omega
  have py : pos (vtx d (6 * s)) ≤ pos (vtx d (6 * j + 2)) := by
    refine early _ ?_
    rw [hub_deg hy]
    have := deg_x2 hj
    omega
  have pz : pos (vtx d (6 * s)) ≤ pos (vtx d (6 * (j * d + u) + 3)) := by
    refine early _ ?_
    rw [hub_deg hz]
    have := deg_z hj hu
    omega
  have ex : (vtx d (6 * s), vtx d 1) ∈ (hub d).E := (mem_hub_E hv hx).mpr (e0 hs)
  have ey : (vtx d 1, vtx d (6 * j + 2)) ∈ (hub d).E := (mem_hub_E hx hy).mpr (e1 hj)
  have ez : (vtx d (6 * j + 2), vtx d (6 * (j * d + u) + 3)) ∈ (hub d).E :=
    (mem_hub_E hy hz).mpr (e2 hj hu)
  refine (hub d).mem_meet3.mpr ⟨vtx d (6 * j + 2), ⟨vtx d 1, ?_⟩, ?_⟩
  · exact (hub d).mem_S1.mpr ⟨(hub d).mem_elimLive.mpr ⟨ex, le_refl _, px⟩,
      (hub d).mem_elimLive.mpr ⟨ey, px, py⟩⟩
  · exact (hub d).mem_elimLive.mpr ⟨ez, py, pz⟩

/-- The meeting values of any order non-increasing in degree total at least `d^3`. -/
theorem sum_meet3_ge (pos : Fin (hubM d) → ℕ)
    (hdeg : ∀ u v, pos u < pos v → (hub d).deg v ≤ (hub d).deg u) :
    d * (d * d) ≤ ∑ v, ((hub d).meet3 pos v).card := by
  have hmid : ∀ s < d, d * d ≤ ((hub d).meet3 pos (vtx d (6 * s))).card := by
    intro s hs
    have hsub : (range d ×ˢ range d).image (fun p => vtx d (6 * (p.1 * d + p.2) + 3)) ⊆
        (hub d).meet3 pos (vtx d (6 * s)) := by
      intro z hz
      obtain ⟨⟨j, u⟩, hp, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hj, hu⟩ := Finset.mem_product.mp hp
      exact middle_mem_meet3 pos hdeg hs (Finset.mem_range.mp hj) (Finset.mem_range.mp hu)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => vtx d (6 * (p.1 * d + p.2) + 3))
        ((range d ×ˢ range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨j, u⟩ hp ⟨j', u'⟩ hp' h
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
      have h1 := congrArg Fin.val h
      dsimp only at h1
      rw [vtx_val (z_lt hp.1 hp.2), vtx_val (z_lt hp'.1 hp'.2)] at h1
      obtain ⟨e1, e2⟩ := radix_inj (B := d) hp.2 hp'.2 (by omega : j * d + u = j' * d + u')
      exact Prod.ext e1 e2
    calc d * d
        = ((range d ×ˢ range d).image (fun p => vtx d (6 * (p.1 * d + p.2) + 3))).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  have hA : Set.InjOn (fun s => vtx d (6 * s)) ((range d : Finset ℕ) : Set ℕ) := by
    intro s hs s' hs' h
    have h1 := congrArg Fin.val h
    dsimp only at h1
    rw [vtx_val (alpha_lt (Finset.mem_range.mp hs)),
      vtx_val (alpha_lt (Finset.mem_range.mp hs'))] at h1
    omega
  calc d * (d * d) = ∑ _s ∈ range d, d * d := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ s ∈ range d, ((hub d).meet3 pos (vtx d (6 * s))).card :=
        Finset.sum_le_sum (fun s hs => hmid s (Finset.mem_range.mp hs))
    _ = ∑ v ∈ (range d).image (fun s => vtx d (6 * s)), ((hub d).meet3 pos v).card :=
        (Finset.sum_image (f := fun v => ((hub d).meet3 pos v).card) hA).symm
    _ ≤ ∑ v, ((hub d).meet3 pos v).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Each relation of the hub holds at most `2 d^2` tuples. -/
lemma card_rel_le (i : ℕ) : (rel d i).card ≤ 2 * (d * d) := by
  have hdd : d ≤ d * d := Nat.le_mul_self d
  have hA : ∀ (f : ℕ → ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ),
      ((range d).image f ∪ (range d ×ˢ range d).image g).card ≤ 2 * (d * d) := by
    intro f g
    calc _ ≤ ((range d).image f).card + ((range d ×ˢ range d).image g).card :=
          Finset.card_union_le _ _
      _ ≤ (range d).card + (range d ×ˢ range d).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = d + d * d := by rw [Finset.card_range, Finset.card_product, Finset.card_range]
      _ ≤ 2 * (d * d) := by omega
  have hB : ∀ (f g : ℕ × ℕ → ℕ × ℕ),
      ((range d ×ˢ range d).image f ∪ (range d ×ˢ range d).image g).card ≤ 2 * (d * d) := by
    intro f g
    calc _ ≤ ((range d ×ˢ range d).image f).card + ((range d ×ˢ range d).image g).card :=
          Finset.card_union_le _ _
      _ ≤ (range d ×ˢ range d).card + (range d ×ˢ range d).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (d * d) := by
          rw [Finset.card_product, Finset.card_range]
          ring
  match i with
  | 0 => exact hA _ _
  | 1 => exact hA _ _
  | 2 => exact hB _ _
  | 3 => exact hB _ _
  | 4 => exact hA _ _
  | 5 => exact hA _ _
  | _ + 6 => simp [rel]

/-- The hub holds at most `12 d^2` tuples. -/
lemma card_hub_E_le : (hub d).E.card ≤ 12 * (d * d) := by
  unfold hub
  rw [ChainGraph.restrict_card hub_lt]
  change (SixDomains.E (rel d)).card ≤ _
  rw [SixDomains.card_E]
  calc ∑ i ∈ range 6, (rel d i).card ≤ ∑ _i ∈ range 6, 2 * (d * d) :=
        Finset.sum_le_sum (fun i _ => card_rel_le i)
    _ = 12 * (d * d) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- The degree order meets `N^1.5` at width 2: on the hub, every order non-increasing in degree
has `N^3 ≤ 1728 (∑ meet3)^2`, its meeting values at least `N^1.5 / 42`. -/
theorem hub_meets_rate (pos : Fin (hubM d) → ℕ)
    (hdeg : ∀ u v, pos u < pos v → (hub d).deg v ≤ (hub d).deg u) :
    (hub d).E.card ^ 3 ≤ 1728 * (∑ v, ((hub d).meet3 pos v).card) ^ 2 := by
  have h1 := sum_meet3_ge pos hdeg
  have h2 := card_hub_E_le (d := d)
  generalize (hub d).E.card = N at h2 ⊢
  generalize ∑ v, ((hub d).meet3 pos v).card = S at h1 ⊢
  calc N ^ 3 ≤ (12 * (d * d)) ^ 3 := Nat.pow_le_pow_left h2 3
    _ = 1728 * (d * (d * d)) ^ 2 := by ring
    _ ≤ 1728 * S ^ 2 := by gcongr

/-- Both sides on the same graph: for every injective order non-increasing in degree, the hub's
meeting values are at least `d^3` and at most `degree_order_split`'s bound at any split `T`; and
such an order exists. -/
theorem hub_degree_order (pos : Fin (hubM d) → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → (hub d).deg v ≤ (hub d).deg u) (T : ℕ) :
    d * (d * d) ≤ ∑ v, ((hub d).meet3 pos v).card ∧
      ∑ v, ((hub d).meet3 pos v).card ≤ 4 * 2 * (hub d).E.card * T +
        (hub d).E.card * (Finset.univ.filter (fun v => T < (hub d).deg v)).card :=
  ⟨sum_meet3_ge pos hdeg, (hub d).degree_order_split pos hpos hdeg hub_loopless T⟩

end HubWedge

end BaseMonoidLattice
