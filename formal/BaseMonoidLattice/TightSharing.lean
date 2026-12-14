/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Tight
public import BaseMonoidLattice.TheoremG

/-!
# Sharing: the values listing each R3 tuple on the tight family

`docs/MULTI_BASE_LATTICE.md`, "Sharing". A value `v` lists a tuple `e` as a thin-start backward
meeting edge (`Lists`) when `e` is live at `v`, runs from one of `v`'s meeting values (three live
steps on from a tuple fat at `v`), and ends at a live in-neighbour of a live tuple into `v` thin
at `v`. On a finite graph the thin-start backward meeting edges that Theorem G counts are the sum,
over tuples, of the number of values listing each (`sum_listers`, `card_listers`).

The tight family is read here under any chain cover `cov`, with any number of chains (`cgraph`).
When the cover keeps every
alpha's runs in one chain, the values listing a core R3 tuple, from a block value to a backward
hub of its block, are exactly the alphas whose tuple from `x5 = 0` shares its chain with none of
their private tuples (`listers_core_cover`): a backward hub leads only to `x5 = 0`, which leads
only to the alphas, and an alpha lists the tuple exactly when its tuple from `x5 = 0` is thin.
When the cover keeps each alpha's private tuples in one chain, a private R3 tuple is listed by no
value (`listers_priv_cover`): it leads only to its alpha's private tuple, which is then fat.

Under the stated cover every alpha's tuple from `x5 = 0` is thin, so each core R3 tuple has
`w^3` listers (`ncard_listers_core`). `chK` is the stated cover with the last alpha's private
tuples moved into the chain of `x5 = 0`, the partition of R5 that the checker's greedy chain cover
builds (`TightGreedy.lean`); under it the last alpha's tuple from `x5 = 0` is fat and each core R3
tuple has `w^3 - 1` listers (`ncard_listers_core_K`). Degrees do not read the cover, so both
covers have the same fat-thin orders (`isOrder_iff_K`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `v` lists `e` as a thin-start backward meeting edge: `e` is live at `v`, runs from a value
three live steps on from a tuple fat at `v`, and ends at a live in-neighbour of a live tuple into
`v` thin at `v`. -/
def Lists (pos : V → ℕ) (v : V) (e : V × V) : Prop :=
  (∃ y1 y2, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v ∧
    (y2, e.1) ∈ G.live pos v) ∧
  (∃ t ∈ G.live pos v, t.2 = v ∧ ¬ G.FatIn t ∧ (e.2, t.1) ∈ G.live pos v) ∧
  e ∈ G.live pos v

variable [Fintype V]

/-- `M(v)`, the meeting values of `v`'s fat-forward product: three live steps on, the first from
a tuple fat at `v`. It is `meet` of `TheoremG.lean` read for any names of the relations. -/
noncomputable def ffMeet (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => ∃ y1 y2, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧
    (y1, y2) ∈ G.live pos v ∧ (y2, z) ∈ G.live pos v)

lemma mem_ffMeet {pos : V → ℕ} {v z : V} :
    z ∈ G.ffMeet pos v ↔ ∃ y1 y2, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧
      (y1, y2) ∈ G.live pos v ∧ (y2, z) ∈ G.live pos v := by
  classical
  unfold ffMeet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- `v` lists `e` exactly when `e` is live at `v`, runs from one of `v`'s meeting values, and ends
behind one of `v`'s thin backward starts. -/
lemma lists_iff {pos : V → ℕ} {v : V} {e : V × V} :
    G.Lists pos v e ↔ e.1 ∈ G.ffMeet pos v ∧ e.2 ∈ G.behindThin pos v ∧ e ∈ G.live pos v := by
  rw [G.mem_ffMeet, G.mem_behindThin]
  constructor
  · rintro ⟨h1, ⟨t, ht, ht2, htF, hl⟩, h3⟩
    exact ⟨h1, ⟨t, G.mem_thinIn.mpr ⟨ht, ht2, htF⟩, hl⟩, h3⟩
  · rintro ⟨h1, ⟨t, ht, hl⟩, h3⟩
    obtain ⟨ht', ht2, htF⟩ := G.mem_thinIn.mp ht
    exact ⟨h1, ⟨t, ht', ht2, htF, hl⟩, h3⟩

/-- The values listing `e` as a thin-start backward meeting edge. -/
noncomputable def listers (pos : V → ℕ) (e : V × V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.Lists pos v e)

lemma mem_listers {pos : V → ℕ} {e : V × V} {v : V} :
    v ∈ G.listers pos e ↔ G.Lists pos v e := by
  classical
  unfold listers
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- On a finite graph the number of values listing `e` is the size of the set of them. -/
lemma card_listers (pos : V → ℕ) (e : V × V) :
    (G.listers pos e).card = {v | G.Lists pos v e}.ncard := by
  have h : {v | G.Lists pos v e} = (G.listers pos e : Set V) := by
    ext v
    rw [Finset.mem_coe, G.mem_listers, Set.mem_ofPred_eq]
  rw [h, Set.ncard_coe_finset]

/-- The thin-start backward meeting edges, summed over the values, are the sum over the tuples of
the number of values listing each. -/
theorem sum_listers (pos : V → ℕ) :
    ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (G.ffMeet pos v) x4 =
      ∑ e ∈ G.E, (G.listers pos e).card := by
  classical
  have hv : ∀ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (G.ffMeet pos v) x4 =
      (G.E.filter (fun e => e.1 ∈ G.ffMeet pos v ∧ e.2 ∈ G.behindThin pos v ∧
        e ∈ G.live pos v)).card := by
    intro v
    have e1 : G.E.filter (fun e => e.1 ∈ G.ffMeet pos v ∧ e.2 ∈ G.behindThin pos v ∧
        e ∈ G.live pos v) =
        (G.ffMeet pos v ×ˢ G.behindThin pos v).filter (fun e => e ∈ G.live pos v) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨-, h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨G.live_subset pos v h3, h1, h2, h3⟩
    rw [e1, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x4 _ => ?_)
    unfold rcount
    rw [Finset.card_filter]
  calc ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (G.ffMeet pos v) x4
      = ∑ v, (G.E.filter (fun e => e.1 ∈ G.ffMeet pos v ∧ e.2 ∈ G.behindThin pos v ∧
          e ∈ G.live pos v)).card := Finset.sum_congr rfl (fun v _ => hv v)
    _ = ∑ v, ∑ e ∈ G.E, (if e.1 ∈ G.ffMeet pos v ∧ e.2 ∈ G.behindThin pos v ∧
          e ∈ G.live pos v then 1 else 0) :=
        Finset.sum_congr rfl (fun v _ => Finset.card_filter _ _)
    _ = ∑ e ∈ G.E, ∑ v, (if e.1 ∈ G.ffMeet pos v ∧ e.2 ∈ G.behindThin pos v ∧
          e ∈ G.live pos v then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ G.E, (G.listers pos e).card := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [← Finset.card_filter]
        exact congrArg Finset.card (Finset.ext fun v => by
          rw [Finset.mem_filter, G.mem_listers, G.lists_iff]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)

end ChainGraph

namespace Tight

open SixDomains

variable {w : ℕ}

/-- A backward hub leads only to `x5 = 0`. -/
lemma succ_bid {g c3 b : ℕ} (hg : g < H w) (hc3 : c3 < w)
    (h : (6 * bid w g c3 + 4, b) ∈ E (rel w)) : b = 5 := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * bid w g c3 + 4) % 6 = 4 := by omega
  have e2 : (6 * bid w g c3 + 4) / 6 = bid w g c3 := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel4.mp hr with ⟨g', c3', -, h'⟩ | hdg
  · have := congrArg Prod.snd h'
    dsimp only at this
    omega
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    have := congrArg Prod.fst h'
    dsimp only at this
    have := bid_lt_M hg hc3
    have := off_le_yid w v s
    have hw : 1 ≤ w := by omega
    have := M_le_off hw
    omega

/-- `x5 = 0` leads only to the alphas. -/
lemma succ_x5 {b : ℕ} (hw : 1 ≤ w) (h : (5, b) ∈ E (rel w)) : ∃ a < M w, b = 6 * a := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (5 : ℕ) % 6 = 5 := by norm_num
  have e2 : (5 : ℕ) / 6 = 0 := by norm_num
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel5.mp hr with ⟨v, hv, h'⟩ | ⟨v, s, -, h'⟩
  · have := congrArg Prod.snd h'
    dsimp only at this
    exact ⟨v, hv, by omega⟩
  · have := congrArg Prod.fst h'
    dsimp only at this
    have := off_le_yid w v s
    have := one_le_off hw
    omega

/-- Under the stated cover a run's tuples lie in the run's chain. -/
lemma ch_run {c a k : ℕ} (hc : c < w) (ha : a < M w) (hk : k < 2) :
    (ch w 0 (a, xid w c a k)).val = c := by
  have h := craw0_core hc ha hk
  simp only [ch]
  omega

/-- Under the stated cover the tuples from `x5 = 0` lie in chain `0`. -/
lemma ch_core {v : ℕ} (hw : 1 ≤ w) : (ch w 5 (0, v)).val = 0 := by
  have h := craw5_core (v := v) hw
  simp only [ch]
  omega

/-- Under the stated cover the private tuples into the alphas lie in chain `w`. -/
lemma ch_priv {v s : ℕ} : (ch w 5 (yid w v s, v)).val = w := by
  have h := craw5_priv (w := w) (v := v) (s := s)
  simp only [ch]
  omega

/-- The tight family under a chain cover `cov` with `K` chains: tuples of one relation in one chain
of `cov` are comparable. The stated cover gives `graph`. -/
abbrev cgraph {K : ℕ} (cov : ℕ → ℕ × ℕ → Fin K)
    (hcov : ∀ i < 6, ∀ t ∈ rel w i, ∀ t' ∈ rel w i, cov i t = cov i t' → Comparable t t') :
    ChainGraph ℕ ℕ K :=
  SixDomains.graph cov hcov

section Cover

variable {K : ℕ} {cov : ℕ → ℕ × ℕ → Fin K}
  (hcov : ∀ i < 6, ∀ t ∈ rel w i, ∀ t' ∈ rel w i, cov i t = cov i t' → Comparable t t')

/-- When an alpha is processed, a tuple with no other alpha as an end is live, under any cover:
only alphas are processed before it. -/
lemma live_at_alpha_cover (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {v : ℕ}
    (hv : IsAlpha w v) {x y : ℕ} (hxy : (x, y) ∈ E (rel w)) (hx : x % 6 = 0 → x = v)
    (hy : y % 6 = 0 → y = v) : (x, y) ∈ (cgraph cov hcov).live pos v := by
  apply (cgraph cov hcov).mem_live_of hxy
  intro u hu
  have hua := before_alpha hw ho hv hu
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only at h
    subst h
    have := hx hua.1
    subst this
    exact lt_irrefl _ hu
  · simp only at h
    subst h
    have := hy hua.1
    subst this
    exact lt_irrefl _ hu

/-- A run's first tuple is fat at its alpha when the cover keeps the run in one chain. -/
lemma fatOut_run {a c : ℕ} (hc : c < w) (ha : a < M w)
    (hrun : cov 0 (a, xid w c a 0) = cov 0 (a, xid w c a 1)) :
    (cgraph cov hcov).FatOut (6 * a, 6 * xid w c a 0 + 1) := by
  refine ⟨(6 * a, 6 * xid w c a 1 + 1), mE0c hc ha (by norm_num), rfl, ?_, ?_⟩
  · intro h
    have h' : 6 * xid w c a 1 + 1 = 6 * xid w c a 0 + 1 := h
    unfold xid at h'
    omega
  · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
    have e1 : (6 * a) % 6 = 0 := by omega
    have e2 : (6 * a) / 6 = a := by omega
    have e3 : ∀ k, (6 * xid w c a k + 1) / 6 = xid w c a k := fun k => by omega
    simp only [e1, e2, e3]
    exact hrun.symm

/-- An alpha's tuple from `x5 = 0` is fat there exactly when the cover puts one of the alpha's
private tuples in its chain. -/
lemma fatIn_x5_iff (hw : 1 ≤ w) {a : ℕ} (ha : a < M w) :
    (cgraph cov hcov).FatIn (5, 6 * a) ↔ ∃ s < P w, cov 5 (yid w a s, a) = cov 5 (0, a) := by
  have e1 : ∀ s, (6 * yid w a s + 5) % 6 = 5 := fun s => by omega
  have e2 : ∀ s, (6 * yid w a s + 5) / 6 = yid w a s := fun s => by omega
  have e3 : (6 * a) / 6 = a := by omega
  constructor
  · rintro ⟨⟨x, y⟩, he', h2, h1, hc⟩
    dsimp only at h2 h1
    subst h2
    rcases pred_alpha he' with rfl | ⟨s, hs, rfl⟩
    · exact absurd rfl h1
    · refine ⟨s, hs, ?_⟩
      rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq] at hc
      simp only [e1, e2, e3] at hc
      exact hc
  · rintro ⟨s, hs, h⟩
    refine ⟨(6 * yid w a s + 5, 6 * a), mE5p ha hs, rfl, ?_, ?_⟩
    · intro h1
      have h1' : 6 * yid w a s + 5 = 5 := h1
      have := off_le_yid w a s
      have := one_le_off hw
      omega
    · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
      simp only [e1, e2, e3]
      exact h

/-- A private tuple into an alpha is fat there when the cover puts another of the alpha's private
tuples in its chain. -/
lemma fatIn_priv_cover {a s s' : ℕ} (ha : a < M w) (hs' : s' < P w) (hne : s' ≠ s)
    (h : cov 5 (yid w a s', a) = cov 5 (yid w a s, a)) :
    (cgraph cov hcov).FatIn (6 * yid w a s + 5, 6 * a) := by
  refine ⟨(6 * yid w a s' + 5, 6 * a), mE5p ha hs', rfl, ?_, ?_⟩
  · intro h1
    have h1' : 6 * yid w a s' + 5 = 6 * yid w a s + 5 := h1
    unfold yid at h1'
    omega
  · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
    have e1 : ∀ t, (6 * yid w a t + 5) % 6 = 5 := fun t => by omega
    have e2 : ∀ t, (6 * yid w a t + 5) / 6 = yid w a t := fun t => by omega
    have e3 : (6 * a) / 6 = a := by omega
    simp only [e1, e2, e3]
    exact h

/-- An alpha lists every core R3 tuple when the cover keeps its runs in one chain and its tuple
from `x5 = 0` thin. -/
lemma alpha_lists_cover (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {a g s c3 : ℕ}
    (ha : a < M w) (hg : g < H w) (hs : s < L w) (hc3 : c3 < w)
    (hrun : ∀ c < w, cov 0 (a, xid w c a 0) = cov 0 (a, xid w c a 1))
    (hx5 : ∀ s < P w, cov 5 (yid w a s, a) ≠ cov 5 (0, a)) :
    (cgraph cov hcov).Lists pos (6 * a) (6 * zid w g s + 3, 6 * bid w g c3 + 4) := by
  have hv : IsAlpha w (6 * a) := ⟨by omega, by omega⟩
  have live : ∀ {x y : ℕ}, (x, y) ∈ E (rel w) → x % 6 ≠ 0 → y % 6 ≠ 0 →
      (x, y) ∈ (cgraph cov hcov).live pos (6 * a) := fun hxy hx hy =>
    live_at_alpha_cover hcov hw ho hv hxy (fun h => absurd h hx) (fun h => absurd h hy)
  obtain ⟨c, c2, hc, hc2, rfl⟩ := hub_split hg
  have hm := mE0c hc ha (show 0 < 2 by norm_num)
  refine ⟨⟨6 * xid w c a 0 + 1, 6 * hid w c c2 + 2,
      live_at_alpha_cover hcov hw ho hv hm (fun _ => rfl) (fun h => by omega),
      fatOut_run hcov hc ha (hrun c hc), live (mE1c hc ha hc2) (by omega) (by omega),
      live (mE2c hg hs) (by omega) (by omega)⟩,
    ⟨(5, 6 * a), live_at_alpha_cover hcov hw ho hv (mE5c ha) (fun h => by omega) (fun _ => rfl),
      rfl, fun h => ?_, live (mE4c hg hc3) (by omega) (by omega)⟩,
    live (mE3c hg hs hc3) (by omega) (by omega)⟩
  obtain ⟨s', hs', h'⟩ := (fatIn_x5_iff hcov hw ha).mp h
  exact hx5 s' hs' h'

/-- Under a cover keeping every run in one chain, the values listing a core R3 tuple are exactly
the alphas whose tuple from `x5 = 0` shares its chain with none of their private tuples. -/
theorem listers_core_cover (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos)
    (hrun : ∀ a < M w, ∀ c < w, cov 0 (a, xid w c a 0) = cov 0 (a, xid w c a 1))
    {g s c3 : ℕ} (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    {v | (cgraph cov hcov).Lists pos v (6 * zid w g s + 3, 6 * bid w g c3 + 4)} =
      ↑(((range (M w)).filter (fun a => ∀ s < P w, cov 5 (yid w a s, a) ≠ cov 5 (0, a))).image
        (fun a => 6 * a)) := by
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨-, ⟨t, htl, ht2, htF, hl⟩, -⟩
    have h5 := succ_bid hg hc3 ((cgraph cov hcov).live_subset pos _ hl)
    have hE : (5, v) ∈ E (rel w) := by
      have h := (cgraph cov hcov).live_subset pos _ htl
      have he : t = (5, v) := Prod.ext h5 ht2
      rw [he] at h
      exact h
    obtain ⟨a, ha, rfl⟩ := succ_x5 hw hE
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, fun s' hs' h => htF ?_⟩, rfl⟩
    have he : t = (5, 6 * a) := Prod.ext h5 ht2
    rw [he]
    exact (fatIn_x5_iff hcov hw ha).mpr ⟨s', hs', h⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, hx5⟩ := Finset.mem_filter.mp ha
    exact alpha_lists_cover hcov hw ho (Finset.mem_range.mp ha) hg hs hc3
      (hrun a (Finset.mem_range.mp ha)) hx5

/-- A private R3 tuple is listed by no value when the cover keeps each alpha's private tuples in
one chain: it leads only to its alpha's private tuple, which is then fat. -/
theorem listers_priv_cover (hw : 1 ≤ w) {pos : ℕ → ℕ}
    (hpriv : ∀ a < M w, ∀ s < P w, ∀ s' < P w, cov 5 (yid w a s', a) = cov 5 (yid w a s, a))
    {a s : ℕ} (ha : a < M w) (hs : s < P w) :
    {v | (cgraph cov hcov).Lists pos v (6 * yid w a s + 3, 6 * yid w a s + 4)} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨-, ⟨t, htl, ht2, hthin, hl⟩, -⟩
  have h5 := succ_y hw (by norm_num) (by norm_num) ((cgraph cov hcov).live_subset pos _ hl)
  have hE : (6 * yid w a s + 5, v) ∈ E (rel w) := by
    have h := (cgraph cov hcov).live_subset pos _ htl
    have he : t = (6 * yid w a s + 5, v) := Prod.ext (h5.trans (by norm_num)) ht2
    rw [he] at h
    exact h
  have hr := raw_mem hE
  have hd := dom_step hE
  have e1 : (6 * yid w a s + 5) % 6 = 5 := by omega
  have e2 : (6 * yid w a s + 5) / 6 = yid w a s := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel5.mp hr with ⟨v', -, h'⟩ | ⟨v', s', ⟨-, hs'⟩, h'⟩
  · have := congrArg Prod.fst h'
    dsimp only at this
    have := off_le_yid w a s
    have := one_le_off hw
    omega
  · have k1 : yid w v' s' = yid w a s := congrArg Prod.fst h'
    have k2 : v' = v / 6 := congrArg Prod.snd h'
    obtain ⟨hva, -⟩ := yid_inj hs' hs k1
    have hv6 : v = 6 * a := by omega
    apply hthin
    have he : t = (6 * yid w a s + 5, 6 * a) :=
      Prod.ext (h5.trans (by norm_num)) (ht2.trans hv6)
    rw [he]
    obtain ⟨s2, hs2, hne⟩ : ∃ s2 < P w, s2 ≠ s := by
      by_cases h0 : s = 0
      · exact ⟨1, by have := (P_bounds w).2.2; omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    exact fatIn_priv_cover hcov ha hs2 hne (hpriv a ha s hs s2 hs2)

end Cover

/-- The stated cover keeps every run in one chain. -/
lemma ch_runs : ∀ a < M w, ∀ c < w, ch w 0 (a, xid w c a 0) = ch w 0 (a, xid w c a 1) :=
  fun _ ha _ hc =>
    Fin.ext ((ch_run (k := 0) hc ha (by norm_num)).trans (ch_run (k := 1) hc ha (by norm_num)).symm)

/-- The stated cover keeps each alpha's private tuples in one chain. -/
lemma ch_privs :
    ∀ a < M w, ∀ s < P w, ∀ s' < P w, ch w 5 (yid w a s', a) = ch w 5 (yid w a s, a) :=
  fun _ _ _ _ _ _ => Fin.ext (ch_priv.trans ch_priv.symm)

/-- Under the stated cover no alpha's tuple from `x5 = 0` shares its chain with a private
tuple. -/
lemma ch_x5 (hw : 1 ≤ w) {a : ℕ} : ∀ s < P w, ch w 5 (yid w a s, a) ≠ ch w 5 (0, a) := by
  intro s _ h
  have h' := congrArg Fin.val h
  rw [ch_priv, ch_core hw] at h'
  omega

/-- Under the stated cover the values listing a core R3 tuple are exactly the `M` alphas. -/
theorem listers_core (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {g s c3 : ℕ}
    (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    {v | (graph w hw).Lists pos v (6 * zid w g s + 3, 6 * bid w g c3 + 4)} =
      ↑((range (M w)).image (fun a => 6 * a)) := by
  have hf : (range (M w)).filter
      (fun a => ∀ s < P w, ch w 5 (yid w a s, a) ≠ ch w 5 (0, a)) = range (M w) :=
    Finset.filter_true_of_mem (fun _ _ => ch_x5 hw)
  rw [← hf]
  exact listers_core_cover (ch_chain hw) hw ho ch_runs hg hs hc3

/-- Under the stated cover each core R3 tuple is listed by exactly `w^3` values. -/
theorem ncard_listers_core (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {g s c3 : ℕ}
    (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    {v | (graph w hw).Lists pos v (6 * zid w g s + 3, 6 * bid w g c3 + 4)}.ncard = w ^ 3 := by
  rw [listers_core hw ho hg hs hc3, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun a b h => by
      have h' : 6 * a = 6 * b := h
      omega), Finset.card_range]
  unfold M
  ring

/-- Under the stated cover a private R3 tuple is listed by no value. -/
theorem listers_priv (hw : 1 ≤ w) {pos : ℕ → ℕ} {a s : ℕ} (ha : a < M w) (hs : s < P w) :
    {v | (graph w hw).Lists pos v (6 * yid w a s + 3, 6 * yid w a s + 4)} = ∅ :=
  listers_priv_cover (ch_chain hw) hw ch_privs ha hs

/-- The stated cover with the last alpha's private tuples moved into the chain of the tuples from
`x5 = 0`. The checker's greedy chain cover (`chain_partition`, best fit by tail) partitions R5
this way (`TightGreedy.gcov5_iff_chK`): the tuples from `x5 = 0` come first and form one chain
ending at the last alpha, the earlier alphas' private tuples start a second, and the last alpha's
private tuples fit best on the first. -/
def chK (w i : ℕ) (t : ℕ × ℕ) : Fin (w + 1) :=
  if i = 5 ∧ t.2 + 1 = M w ∧ 1 ≤ t.1 then 0 else ch w i t

lemma chK_of {i : ℕ} {t : ℕ × ℕ} (h : i = 5 ∧ t.2 + 1 = M w ∧ 1 ≤ t.1) : chK w i t = 0 := by
  unfold chK
  exact ite_eq_left h

lemma chK_of_not {i : ℕ} {t : ℕ × ℕ} (h : ¬ (i = 5 ∧ t.2 + 1 = M w ∧ 1 ≤ t.1)) :
    chK w i t = ch w i t := by
  unfold chK
  exact ite_eq_right h

/-- Under `chK` the tuples from `x5 = 0` lie in chain `0`. -/
lemma chK_core {v : ℕ} (hw : 1 ≤ w) : (chK w 5 (0, v)).val = 0 := by
  rw [chK_of_not (i := 5) (t := (0, v)) (fun h => absurd h.2.2 (by norm_num))]
  exact ch_core hw

/-- Under `chK` the last alpha's private tuples lie in chain `0` and the others in chain `w`. -/
lemma chK_priv {v s : ℕ} (hw : 1 ≤ w) :
    (chK w 5 (yid w v s, v)).val = if v + 1 = M w then 0 else w := by
  by_cases hl : v + 1 = M w
  · rw [chK_of (i := 5) (t := (yid w v s, v))
      ⟨rfl, hl, le_trans (one_le_off hw) (off_le_yid w v s)⟩]
    simp [hl]
  · rw [chK_of_not (i := 5) (t := (yid w v s, v)) (fun h => hl h.2.1), ch_priv]
    simp [hl]

/-- `chK` is a chain cover of the tight family. -/
lemma chK_chain (hw : 1 ≤ w) :
    ∀ i < 6, ∀ t ∈ rel w i, ∀ t' ∈ rel w i, chK w i t = chK w i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  by_cases hi5 : i = 5
  · subst hi5
    have hval := congrArg Fin.val h
    rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, ⟨hv, -⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨v', hv', rfl⟩ | ⟨v', s', ⟨hv', -⟩, rfl⟩
    · rcases le_total v v' with hle | hle
      · exact Or.inl ⟨le_rfl, hle⟩
      · exact Or.inr ⟨le_rfl, hle⟩
    · rw [chK_core hw, chK_priv hw] at hval
      split_ifs at hval with hl
      · exact Or.inl ⟨Nat.zero_le _, show v ≤ v' by omega⟩
      · omega
    · rw [chK_priv hw, chK_core hw] at hval
      split_ifs at hval with hl
      · exact Or.inr ⟨Nat.zero_le _, show v' ≤ v by omega⟩
      · omega
    · exact ch_chain hw 5 (by norm_num) _ ht _ ht' (Fin.ext (ch_priv.trans ch_priv.symm))
  · rw [chK_of_not (i := i) (t := t) (fun h => hi5 h.1),
      chK_of_not (i := i) (t := t') (fun h => hi5 h.1)] at h
    exact ch_chain hw i hi t ht t' ht' h

/-- The tight family under `chK`. -/
abbrev graphK (w : ℕ) (hw : 1 ≤ w) : ChainGraph ℕ ℕ (w + 1) := cgraph (chK w) (chK_chain hw)

/-- Degrees do not read the cover, so the fat-thin orders of `graph` are those of `graphK`. -/
lemma isOrder_iff_K (hw : 1 ≤ w) (pos : ℕ → ℕ) : IsOrder w hw pos ↔
    Function.Injective pos ∧ ∀ u v, pos u < pos v → (graphK w hw).deg v ≤ (graphK w hw).deg u :=
  Iff.rfl

/-- `chK` keeps every run in one chain. -/
lemma chK_runs : ∀ a < M w, ∀ c < w, chK w 0 (a, xid w c a 0) = chK w 0 (a, xid w c a 1) := by
  intro a ha c hc
  rw [chK_of_not (i := 0) (t := (a, xid w c a 0)) (fun h => absurd h.1 (by norm_num)),
    chK_of_not (i := 0) (t := (a, xid w c a 1)) (fun h => absurd h.1 (by norm_num))]
  exact ch_runs a ha c hc

/-- `chK` keeps each alpha's private tuples in one chain. -/
lemma chK_privs (hw : 1 ≤ w) :
    ∀ a < M w, ∀ s < P w, ∀ s' < P w, chK w 5 (yid w a s', a) = chK w 5 (yid w a s, a) :=
  fun _ _ _ _ _ _ => Fin.ext ((chK_priv hw).trans (chK_priv hw).symm)

/-- Under `chK` an alpha's tuple from `x5 = 0` shares its chain with none of its private tuples
exactly when the alpha is not the last. -/
lemma chK_x5_iff (hw : 1 ≤ w) {a : ℕ} (ha : a < M w) :
    (∀ s < P w, chK w 5 (yid w a s, a) ≠ chK w 5 (0, a)) ↔ a + 1 < M w := by
  constructor
  · intro h
    by_contra hl
    have hl' : a + 1 = M w := by omega
    apply h 0 (by have := (P_bounds w).2.2; omega)
    apply Fin.ext
    rw [chK_priv hw, chK_core hw]
    simp [hl']
  · intro hl s _ h'
    have hval := congrArg Fin.val h'
    rw [chK_priv hw, chK_core hw] at hval
    split_ifs at hval <;> omega

/-- Under `chK` the values listing a core R3 tuple are exactly the alphas other than the last. -/
theorem listers_core_K (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {g s c3 : ℕ}
    (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    {v | (graphK w hw).Lists pos v (6 * zid w g s + 3, 6 * bid w g c3 + 4)} =
      ↑((range (M w - 1)).image (fun a => 6 * a)) := by
  have hf : (range (M w)).filter
      (fun a => ∀ s < P w, chK w 5 (yid w a s, a) ≠ chK w 5 (0, a)) = range (M w - 1) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨ha, h⟩
      have := (chK_x5_iff hw ha).mp h
      omega
    · intro ha
      exact ⟨by omega, (chK_x5_iff hw (by omega)).mpr (by omega)⟩
  rw [← hf]
  exact listers_core_cover (chK_chain hw) hw ho chK_runs hg hs hc3

/-- Under `chK` each core R3 tuple is listed by exactly `w^3 - 1` values. -/
theorem ncard_listers_core_K (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos)
    {g s c3 : ℕ} (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    {v | (graphK w hw).Lists pos v (6 * zid w g s + 3, 6 * bid w g c3 + 4)}.ncard =
      w ^ 3 - 1 := by
  rw [listers_core_K hw ho hg hs hc3, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun a b h => by
      have h' : 6 * a = 6 * b := h
      omega), Finset.card_range]
  unfold M
  rw [show w * w * w = w ^ 3 by ring]

/-- Under `chK` a private R3 tuple is listed by no value. -/
theorem listers_priv_K (hw : 1 ≤ w) {pos : ℕ → ℕ} {a s : ℕ} (ha : a < M w) (hs : s < P w) :
    {v | (graphK w hw).Lists pos v (6 * yid w a s + 3, 6 * yid w a s + 4)} = ∅ :=
  listers_priv_cover (chK_chain hw) hw (chK_privs hw) ha hs

end Tight

end BaseMonoidLattice
