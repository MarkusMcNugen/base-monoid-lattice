/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremK

/-!
# The fat pass of the two-phase value, split by chain pair at mixed values

`low_pass` of `tools/multi_base/multi_base_hexagon_hybrid.py` with `fat` set, the first pass of
the two-phase value's fat-thin phase. The values are taken in an order; each pays for the
products of its pieces and then loses its fat tuples. A value with a high wedge is mixed, and its
products are split by chain pair: one piece per alive in-chain `a` and out-chain `b` whose wedge
is not high, walking forward from the fat out-tuples of chain `b` and backward from the in-tuples
of chain `a`. A value that is not mixed has one such piece over all its chains.

`lowProducts` counts, for each piece, the meeting values three steps on that both walks reach and
that are not mixed, the walks passing only through values that are not mixed. The checker's walks
reach at least these values and it pays at least four per product, so `lowFat` is a lower bound
on the pass's size.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- One step forward from `S` along the tuples of `A`, leaving only values outside `M`. -/
def lstepF (A : Finset (V × V)) (M S : Finset V) : Finset V :=
  (A.filter (fun e => e.1 ∈ S ∧ e.1 ∉ M)).image Prod.snd

/-- One step backward from `S` along the tuples of `A`, leaving only values outside `M`. -/
def lstepB (A : Finset (V × V)) (M S : Finset V) : Finset V :=
  (A.filter (fun e => e.2 ∈ S ∧ e.2 ∉ M)).image Prod.fst

/-- The meeting values a piece pays for: two steps on from the forward first values `F`, two
steps back from the backward first values `B`, and outside `M`. -/
def pieceMeet (A : Finset (V × V)) (M F B : Finset V) : Finset V :=
  (lstepF A M (lstepF A M F) ∩ lstepB A M (lstepB A M B)).filter (fun z => z ∉ M)

/-- The backward meeting edges a piece pays for: tuples of `A` from a meeting value it pays for to
a value outside `M` one step back from its backward first values `B`. -/
def pieceEdges (A : Finset (V × V)) (M F B : Finset V) : ℕ :=
  (A.filter (fun e => e.1 ∈ pieceMeet A M F B ∧ e.2 ∈ lstepB A M B ∧ e.2 ∉ M)).card

/-- The targets of `v`'s alive out-tuples in chain `b`, when that chain's out-run is fat. -/
def fatStarts (A : Finset (V × V)) (v : V) (b : Fin w) : Finset V :=
  (A.filter (fun e => e.1 = v ∧ G.chainOf e = b ∧ 2 ≤ (G.outRun v b).card)).image Prod.snd

/-- The sources of `v`'s alive in-tuples in chain `a`. -/
def inStarts (A : Finset (V × V)) (v : V) (a : Fin w) : Finset V :=
  (A.filter (fun e => e.2 = v ∧ G.chainOf e = a)).image Prod.fst

/-- A mixed value's pieces: an alive in-chain and an alive out-chain whose wedge is not in `H`. -/
def lowPairs (A : Finset (V × V)) (H : Finset (V × Fin w × Fin w)) (v : V) :
    Finset (Fin w × Fin w) :=
  (((A.filter (fun e => e.2 = v)).image G.chainOf) ×ˢ
    ((A.filter (fun e => e.1 = v)).image G.chainOf)).filter (fun p => (v, p.1, p.2) ∉ H)

/-- The products `v` pays for with `A` alive and high wedges `H`. -/
def lowProducts (A : Finset (V × V)) (H : Finset (V × Fin w × Fin w)) (v : V) : ℕ :=
  if v ∈ H.image Prod.fst then
    ∑ p ∈ G.lowPairs A H v,
      (pieceMeet A (H.image Prod.fst) (G.fatStarts A v p.2) (G.inStarts A v p.1)).card
  else
    (pieceMeet A (H.image Prod.fst) (univ.biUnion (G.fatStarts A v))
      (univ.biUnion (G.inStarts A v))).card

/-- The out-chains of `v`'s alive out-tuples whose wedge with in-chain `a` is not in `H`. -/
def allowedOut (A : Finset (V × V)) (H : Finset (V × Fin w × Fin w)) (v : V) (a : Fin w) :
    Finset (Fin w) :=
  ((A.filter (fun e => e.1 = v)).image G.chainOf).filter (fun b => (v, a, b) ∉ H)

/-- A mixed value's groups: the distinct nonempty sets of out-chains its alive in-chains allow. -/
def groupKeys (A : Finset (V × V)) (H : Finset (V × Fin w × Fin w)) (v : V) :
    Finset (Finset (Fin w)) :=
  (((A.filter (fun e => e.2 = v)).image G.chainOf).image (G.allowedOut A H v)).filter
    (fun K => K.Nonempty)

/-- The in-chains of group `K`: the alive in-chains allowing exactly the out-chains `K`. -/
def groupIns (A : Finset (V × V)) (H : Finset (V × Fin w × Fin w)) (v : V)
    (K : Finset (Fin w)) : Finset (Fin w) :=
  ((A.filter (fun e => e.2 = v)).image G.chainOf).filter (fun a => G.allowedOut A H v a = K)

/-- The backward meeting edges `v` pays for with `A` alive and high wedges `H` when a mixed
value's in-chains that allow the same out-chains share one product (`group_pairs`): one fat
piece per group, one over all chains at a value that is not mixed. -/
def groupedCost (A : Finset (V × V)) (H : Finset (V × Fin w × Fin w)) (v : V) : ℕ :=
  if v ∈ H.image Prod.fst then
    ∑ K ∈ G.groupKeys A H v, pieceEdges A (H.image Prod.fst) (K.biUnion (G.fatStarts A v))
      ((G.groupIns A H v K).biUnion (G.inStarts A v))
  else
    pieceEdges A (H.image Prod.fst) (univ.biUnion (G.fatStarts A v))
      (univ.biUnion (G.inStarts A v))

/-- The tuples of `A` that die at `v`'s turn: its fat out-tuples and its fat in-tuples. -/
def fatDying (A : Finset (V × V)) (v : V) : Finset (V × V) :=
  A.filter (fun e => (e.1 = v ∧ 2 ≤ (G.outRun v (G.chainOf e)).card) ∨
    (e.2 = v ∧ 2 ≤ (G.inRun v (G.chainOf e)).card))

/-- The pass along a list of values, `A` alive at its start. -/
def lowFatFrom (H : Finset (V × Fin w × Fin w)) : List V → Finset (V × V) → ℕ
  | [], _ => 0
  | v :: L, A => G.lowProducts A H v + lowFatFrom H L (A \ G.fatDying A v)

/-- The pass's products along `order`, every tuple alive at its start. -/
def lowFat (H : Finset (V × Fin w × Fin w)) (order : List V) : ℕ :=
  G.lowFatFrom H order G.E

/-- A pass along a list of values paying `c A v` at each, `A` alive at its start, each value's
fat tuples dying at its turn. -/
def foldFrom (c : Finset (V × V) → V → ℕ) : List V → Finset (V × V) → ℕ
  | [], _ => 0
  | v :: L, A => c A v + foldFrom c L (A \ G.fatDying A v)

/-- The grouped fat pass's backward meeting edges along `order`, every tuple alive at its
start. -/
def groupedFat (H : Finset (V × Fin w × Fin w)) (order : List V) : ℕ :=
  G.foldFrom (fun A v => G.groupedCost A H v) order G.E

/-- The wedges of local degree at least `T`: `(x, a, b)` for an in-tuple of `x` in chain `a` and
an out-tuple of `x` in chain `b`. -/
def highAt (T : ℕ) : Finset (V × Fin w × Fin w) :=
  ((G.E ×ˢ G.E).filter (fun p => p.1.2 = p.2.1 ∧
    T ≤ G.localDeg p.1.2 (G.chainOf p.1) (G.chainOf p.2))).image
    (fun p => (p.1.2, G.chainOf p.1, G.chainOf p.2))

/-- `A`'s tuples whose values satisfying `p` are all `v`. -/
def keepFor (p : V → Bool) (A : Finset (V × V)) (v : V) : Finset (V × V) :=
  A.filter (fun e => (p e.1 = true → e.1 = v) ∧ (p e.2 = true → e.2 = v))

variable {G}

lemma lstepF_mono {A A' : Finset (V × V)} {M S S' : Finset V} (hA : A ⊆ A') (hS : S ⊆ S') :
    lstepF A M S ⊆ lstepF A' M S' := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨heA, h1, h2⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hA heA, hS h1, h2⟩, rfl⟩

lemma lstepB_mono {A A' : Finset (V × V)} {M S S' : Finset V} (hA : A ⊆ A') (hS : S ⊆ S') :
    lstepB A M S ⊆ lstepB A' M S' := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨heA, h1, h2⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hA heA, hS h1, h2⟩, rfl⟩

lemma pieceMeet_mono {A A' : Finset (V × V)} {M F F' B B' : Finset V} (hA : A ⊆ A')
    (hF : F ⊆ F') (hB : B ⊆ B') : pieceMeet A M F B ⊆ pieceMeet A' M F' B' := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
  obtain ⟨hf, hb⟩ := Finset.mem_inter.mp hz1
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
    ⟨lstepF_mono hA (lstepF_mono hA hF) hf, lstepB_mono hA (lstepB_mono hA hB) hb⟩, hz2⟩

lemma fatStarts_mono {A A' : Finset (V × V)} (hA : A ⊆ A') (v : V) (b : Fin w) :
    G.fatStarts A v b ⊆ G.fatStarts A' v b := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨heA, h⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hA heA, h⟩, rfl⟩

lemma inStarts_mono {A A' : Finset (V × V)} (hA : A ⊆ A') (v : V) (a : Fin w) :
    G.inStarts A v a ⊆ G.inStarts A' v a := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨heA, h⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hA heA, h⟩, rfl⟩

lemma lowPairs_mono {A A' : Finset (V × V)} (hA : A ⊆ A') (H : Finset (V × Fin w × Fin w))
    (v : V) : G.lowPairs A H v ⊆ G.lowPairs A' H v := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp1
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp2⟩
  · exact Finset.image_subset_image (Finset.filter_subset_filter _ hA) ha
  · exact Finset.image_subset_image (Finset.filter_subset_filter _ hA) hb

/-- More tuples alive never lowers a value's products. -/
lemma lowProducts_mono {A A' : Finset (V × V)} (hA : A ⊆ A') (H : Finset (V × Fin w × Fin w))
    (v : V) : G.lowProducts A H v ≤ G.lowProducts A' H v := by
  unfold lowProducts
  split_ifs with hv
  · calc ∑ p ∈ G.lowPairs A H v,
          (pieceMeet A (H.image Prod.fst) (G.fatStarts A v p.2) (G.inStarts A v p.1)).card
        ≤ ∑ p ∈ G.lowPairs A H v,
          (pieceMeet A' (H.image Prod.fst) (G.fatStarts A' v p.2) (G.inStarts A' v p.1)).card :=
          Finset.sum_le_sum (fun p _ => Finset.card_le_card
            (pieceMeet_mono hA (fatStarts_mono hA v p.2) (inStarts_mono hA v p.1)))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (lowPairs_mono hA H v)
          (fun _ _ _ => Nat.zero_le _)
  · exact Finset.card_le_card (pieceMeet_mono hA
      (Finset.biUnion_mono (fun b _ => fatStarts_mono hA v b))
      (Finset.biUnion_mono (fun a _ => inStarts_mono hA v a)))

lemma pieceEdges_mono {A A' : Finset (V × V)} {M F F' B B' : Finset V} (hA : A ⊆ A')
    (hF : F ⊆ F') (hB : B ⊆ B') : pieceEdges A M F B ≤ pieceEdges A' M F' B' := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨heA, h1, h2, h3⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hA heA, pieceMeet_mono hA hF hB h1, lstepB_mono hA hB h2, h3⟩

lemma le_of_mem_highAt {T : ℕ} {q : V × Fin w × Fin w} (hq : q ∈ G.highAt T) :
    T ≤ G.localDeg q.1 q.2.1 q.2.2 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact (Finset.mem_filter.mp hp).2.2

lemma mem_highAt {T : ℕ} {u x y : V} (h1 : (u, x) ∈ G.E) (h2 : (x, y) ∈ G.E)
    (hT : T ≤ G.localDeg x (G.chainOf (u, x)) (G.chainOf (x, y))) :
    (x, G.chainOf (u, x), G.chainOf (x, y)) ∈ G.highAt T :=
  Finset.mem_image.mpr ⟨((u, x), (x, y)), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨h1, h2⟩, rfl, hT⟩, rfl⟩

variable (G) in
/-- Along a list without repeats, each value of its leading run satisfying `p` pays at least its
products with every tuple of the run's other values satisfying `p` removed. -/
theorem lowFatFrom_ge (H : Finset (V × Fin w × Fin w)) (p : V → Bool) :
    ∀ (L : List V) (A : Finset (V × V)), L.Nodup →
      ((L.takeWhile p).map (fun v => G.lowProducts (keepFor p A v) H v)).sum ≤
        G.lowFatFrom H L A
  | [], _, _ => by simp
  | v :: L, A, hnd => by
    obtain ⟨hv, hL⟩ := List.nodup_cons.mp hnd
    by_cases hp : p v = true
    · rw [List.takeWhile_cons_of_pos hp, List.map_cons, List.sum_cons]
      simp only [lowFatFrom]
      have h1 : G.lowProducts (keepFor p A v) H v ≤ G.lowProducts A H v :=
        lowProducts_mono (Finset.filter_subset _ _) H v
      have h2 := lowFatFrom_ge H p L (A \ G.fatDying A v) hL
      have h3 : ((L.takeWhile p).map (fun u => G.lowProducts (keepFor p A u) H u)).sum ≤
          ((L.takeWhile p).map
            (fun u => G.lowProducts (keepFor p (A \ G.fatDying A v) u) H u)).sum := by
        apply List.sum_le_sum
        intro u hu
        apply lowProducts_mono _ H u
        intro e he
        obtain ⟨heA, h1e, h2e⟩ := Finset.mem_filter.mp he
        have huv : u ≠ v := fun h => hv (h ▸ (List.takeWhile_sublist _).subset hu)
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heA, fun hd => ?_⟩, h1e, h2e⟩
        rcases (Finset.mem_filter.mp hd).2 with ⟨h, -⟩ | ⟨h, -⟩
        · have hpe : p e.1 = true := by rw [h]; exact hp
          exact huv ((h1e hpe).symm.trans h)
        · have hpe : p e.2 = true := by rw [h]; exact hp
          exact huv ((h2e hpe).symm.trans h)
      omega
    · rw [List.takeWhile_cons_of_neg hp]
      simp

omit [LinearOrder V] in
/-- In a list non-increasing in `f`, the leading run above `θ` is everything above `θ`. -/
lemma takeWhile_eq_filter_of_pairwise {f : V → ℕ} (θ : ℕ) :
    ∀ {L : List V}, L.Pairwise (fun u v => f v ≤ f u) →
      L.takeWhile (fun u => decide (θ < f u)) = L.filter (fun u => decide (θ < f u))
  | [], _ => rfl
  | v :: L, h => by
    rw [List.pairwise_cons] at h
    by_cases hv : θ < f v
    · rw [List.takeWhile_cons_of_pos (by simpa using hv),
        List.filter_cons_of_pos (by simpa using hv), takeWhile_eq_filter_of_pairwise θ h.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hv),
        List.filter_cons_of_neg (by simpa using hv)]
      symm
      rw [List.filter_eq_nil_iff]
      intro u hu
      have := h.1 u hu
      simp only [decide_eq_true_eq]
      omega

variable (G) in
/-- In an order without repeats, non-increasing in degree, the values of `S`, each in the order
and of degree above `θ`, pay at least their products with the tuples of every other value of
degree above `θ` removed. -/
theorem sum_le_lowFat (H : Finset (V × Fin w × Fin w)) (θ : ℕ) (order : List V)
    (hnd : order.Nodup) (hsort : order.Pairwise (fun u v => G.deg v ≤ G.deg u))
    (S : Finset V) (hS : ∀ v ∈ S, v ∈ order ∧ θ < G.deg v) :
    ∑ v ∈ S, G.lowProducts (keepFor (fun u => decide (θ < G.deg u)) G.E v) H v ≤
      G.lowFat H order := by
  have h1 := G.lowFatFrom_ge H (fun u => decide (θ < G.deg u)) order G.E hnd
  rw [takeWhile_eq_filter_of_pairwise θ hsort] at h1
  have hnd' := hnd.filter (fun u => decide (θ < G.deg u))
  rw [← List.sum_toFinset _ hnd'] at h1
  have hsub : S ⊆ (order.filter (fun u => decide (θ < G.deg u))).toFinset := by
    intro v hv
    obtain ⟨h1, h2⟩ := hS v hv
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨h1, by simpa using h2⟩
  calc _ ≤ ∑ v ∈ (order.filter (fun u => decide (θ < G.deg u))).toFinset,
        G.lowProducts (keepFor (fun u => decide (θ < G.deg u)) G.E v) H v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := h1

variable (G) in
/-- Along a list without repeats, each value `u` of its leading run satisfying `p` pays at least
`g u` when it does so at every alive set from its kept tuples up to `A₀`. -/
theorem foldFrom_ge (c : Finset (V × V) → V → ℕ) (p : V → Bool) (A₀ : Finset (V × V))
    (g : V → ℕ) :
    ∀ (L : List V) (A : Finset (V × V)), L.Nodup →
      (∀ u ∈ L.takeWhile p, keepFor p A₀ u ⊆ A) →
      (∀ u ∈ L.takeWhile p, ∀ A', keepFor p A₀ u ⊆ A' → A' ⊆ A₀ → g u ≤ c A' u) →
      A ⊆ A₀ → ((L.takeWhile p).map g).sum ≤ G.foldFrom c L A
  | [], _, _, _, _, _ => by simp
  | v :: L, A, hnd, hkeep, hg, hA => by
    obtain ⟨hv, hL⟩ := List.nodup_cons.mp hnd
    by_cases hp : p v = true
    · have hrun : (v :: L).takeWhile p = v :: L.takeWhile p := List.takeWhile_cons_of_pos hp
      rw [hrun, List.map_cons, List.sum_cons]
      simp only [foldFrom]
      have hmem : v ∈ (v :: L).takeWhile p := by
        rw [hrun]
        exact List.mem_cons.mpr (Or.inl rfl)
      have h1 : g v ≤ c A v := hg v hmem A (hkeep v hmem) hA
      have hk' : ∀ u ∈ L.takeWhile p, keepFor p A₀ u ⊆ A \ G.fatDying A v := by
        intro u hu e he
        have hu' : u ∈ (v :: L).takeWhile p := by
          rw [hrun]
          exact List.mem_cons.mpr (Or.inr hu)
        have heA := hkeep u hu' he
        obtain ⟨-, h1e, h2e⟩ := Finset.mem_filter.mp he
        have huv : u ≠ v := fun h => hv (h ▸ (List.takeWhile_sublist _).subset hu)
        refine Finset.mem_sdiff.mpr ⟨heA, fun hd => ?_⟩
        rcases (Finset.mem_filter.mp hd).2 with ⟨h, -⟩ | ⟨h, -⟩
        · have hpe : p e.1 = true := by rw [h]; exact hp
          exact huv ((h1e hpe).symm.trans h)
        · have hpe : p e.2 = true := by rw [h]; exact hp
          exact huv ((h2e hpe).symm.trans h)
      have hg' : ∀ u ∈ L.takeWhile p, ∀ A', keepFor p A₀ u ⊆ A' → A' ⊆ A₀ → g u ≤ c A' u := by
        intro u hu
        have hu' : u ∈ (v :: L).takeWhile p := by
          rw [hrun]
          exact List.mem_cons.mpr (Or.inr hu)
        exact hg u hu'
      have h2 := foldFrom_ge c p A₀ g L (A \ G.fatDying A v) hL hk' hg'
        ((Finset.sdiff_subset).trans hA)
      omega
    · rw [List.takeWhile_cons_of_neg hp]
      simp

variable (G) in
/-- In an order without repeats, non-increasing in degree, the values of `S`, each in the order
and of degree above `θ`, pay at least `g v` when they do so at every alive set from their kept
tuples up to `E`. -/
theorem sum_le_foldFrom (c : Finset (V × V) → V → ℕ) (θ : ℕ) (order : List V)
    (hnd : order.Nodup) (hsort : order.Pairwise (fun u v => G.deg v ≤ G.deg u))
    (S : Finset V) (hS : ∀ v ∈ S, v ∈ order ∧ θ < G.deg v) (g : V → ℕ)
    (hg : ∀ v ∈ S, ∀ A', keepFor (fun u => decide (θ < G.deg u)) G.E v ⊆ A' → A' ⊆ G.E →
      g v ≤ c A' v) :
    ∑ v ∈ S, g v ≤ G.foldFrom c order G.E := by
  have h1 := G.foldFrom_ge c (fun u => decide (θ < G.deg u)) G.E
    (fun u => if u ∈ S then g u else 0) order G.E hnd
    (fun _ _ => Finset.filter_subset _ _)
    (fun u _ A' hA' hA'' => by
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte]
        exact hg u hu A' hA' hA''
      · simp only [hu, ↓reduceIte]
        exact Nat.zero_le _)
    (Finset.Subset.refl _)
  rw [takeWhile_eq_filter_of_pairwise θ hsort] at h1
  have hnd' := hnd.filter (fun u => decide (θ < G.deg u))
  rw [← List.sum_toFinset _ hnd'] at h1
  have hsub : S ⊆ (order.filter (fun u => decide (θ < G.deg u))).toFinset := by
    intro v hv
    obtain ⟨h1, h2⟩ := hS v hv
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨h1, by simpa using h2⟩
  calc ∑ v ∈ S, g v = ∑ v ∈ S, (if v ∈ S then g v else 0) :=
        Finset.sum_congr rfl (fun v hv => by simp only [hv, ↓reduceIte])
    _ ≤ ∑ v ∈ (order.filter (fun u => decide (θ < G.deg u))).toFinset,
        (if v ∈ S then g v else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := h1

end ChainGraph

end BaseMonoidLattice
