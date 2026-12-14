/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.WedgePhase

/-!
# The backward-keyed wedge phase

`docs/MULTI_BASE_LATTICE.md`, R15: 'two-phase keyed backward', the wedge phase as `hybrid_value`
with `share_halves = 'g'` builds it (`meet` with `by_state = 'g'` in
`tools/multi_base/multi_base_hexagon_hybrid.py`). A wedge with a product pays one, its two heads,
and per backward two-step state `(x4, e)`: per entry, a third step `(z, c_out)` back from `x4` with
an allowed forward chain at `z`, a state group, and then a node `G` over the entries. Each item
costs its full size the first time its key is stored and one after. The keys here are coarser
than the checker's (a head by the states of its two levels, without their path counts), so they
meet at least as often, and a lower bound on this phase holds for the checker's.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

/-- A stored node's key: a head by its two levels, a state group by its head, value and allowed
chains, a node `G` by its backward state, head and entries. -/
inductive KKey (V : Type*) (w : ℕ) where
  | head (fwd : Bool) (l1 l2 : Finset (V × Fin w))
  | group (l1 l2 : Finset (V × Fin w)) (z : V) (allowed : Finset (Fin w))
  | gnode (x4 : V) (e : Fin w) (l1 l2 : Finset (V × Fin w)) (entries : Finset (V × Fin w))
  deriving DecidableEq

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The backward third steps from `(x4, e)`: tuples `(z, x4)` whose wedge at `x4` is not done. -/
def third (D : Finset (V × Fin w × Fin w)) (x4 : V) (e : Fin w) : Finset (V × Fin w) :=
  (G.E.filter (fun t => t.2 = x4 ∧ (x4, G.chainOf t, e) ∉ D)).image (fun t => (t.1, G.chainOf t))

/-- The forward chains allowed at `z` against the backward chain `c_out`. -/
def allowed (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) (z : V) (cout : Fin w) :
    Finset (Fin w) :=
  ((G.wf3 D q).filter (fun s => s.1 = z ∧ (z, s.2, cout) ∉ D)).image Prod.snd

/-- The entries of the node `G` at `(x4, e)`: its third steps with an allowed forward chain. -/
def entries (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) (x4 : V) (e : Fin w) :
    Finset (V × Fin w) :=
  (G.third D x4 e).filter (fun s => (G.allowed D q s.1 s.2).Nonempty)

/-- The state groups and node `G` stored at one backward two-step state, with their full
sizes. -/
noncomputable def gItems (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w)
    (xe : V × Fin w) : List (KKey V w × ℕ) :=
  ((G.entries D q xe.1 xe.2).toList.map (fun s =>
    (KKey.group (G.wf1 q) (G.wf2 D q) s.1 (G.allowed D q s.1 s.2),
      1 + ∑ c ∈ G.allowed D q s.1 s.2, (1 + G.fpreds D (G.wf2 D q) (s.1, c))))) ++
  (if (G.entries D q xe.1 xe.2).Nonempty then
    [(KKey.gnode xe.1 xe.2 (G.wf1 q) (G.wf2 D q) (G.entries D q xe.1 xe.2),
      1 + 2 * (G.entries D q xe.1 xe.2).card)] else [])

/-- A wedge's stored items in turn: its two heads, then per backward two-step state its state
groups and node `G`. -/
noncomputable def items (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    List (KKey V w × ℕ) :=
  [(KKey.head true (G.wf1 q) (G.wf2 D q),
      2 * (G.wf1 q).card + ∑ s ∈ G.wf2 D q, (1 + G.fpreds D (G.wf1 q) s)),
    (KKey.head false (G.wb1 q) (G.wb2 D q),
      2 * (G.wb1 q).card + ∑ s ∈ G.wb2 D q, (1 + G.bpreds D (G.wb1 q) s))] ++
  (G.wb2 D q).toList.flatMap (G.gItems D q)

/-- Paying for items in turn against a store of keys: an item's full size the first time its
key is stored, one after. Returns the cost and the store. -/
def payItems : List (KKey V w × ℕ) → Finset (KKey V w) → ℕ × Finset (KKey V w)
  | [], S => (0, S)
  | x :: rest, S =>
      ((if x.1 ∈ S then 1 else x.2) + (payItems rest (insert x.1 S)).1,
        (payItems rest (insert x.1 S)).2)

/-- Items whose keys are distinct and not yet stored are each paid in full. -/
theorem payItems_ge (P : KKey V w → Prop) [DecidablePred P] :
    ∀ (L : List (KKey V w × ℕ)) (S : Finset (KKey V w)),
      ((L.filter (fun x => P x.1)).map Prod.fst).Nodup →
      (∀ x ∈ L, P x.1 → x.1 ∉ S) →
      ((L.filter (fun x => P x.1)).map Prod.snd).sum ≤ (payItems L S).1 := by
  intro L
  induction L with
  | nil => intro S _ _; simp [payItems]
  | cons x rest ih =>
    intro S hnd hS
    by_cases hx : P x.1
    · have hnd' : ((rest.filter (fun x => P x.1)).map Prod.fst).Nodup ∧
          x.1 ∉ (rest.filter (fun x => P x.1)).map Prod.fst := by
        simp only [List.filter_cons, hx, decide_true, ↓reduceIte, List.map_cons,
          List.nodup_cons] at hnd
        exact ⟨hnd.2, hnd.1⟩
      have hS' : ∀ y ∈ rest, P y.1 → y.1 ∉ insert x.1 S := by
        intro y hy hPy hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · apply hnd'.2
          rw [← h]
          exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simpa using hPy⟩, rfl⟩
        · exact hS y (List.mem_cons_of_mem _ hy) hPy h
      have h1 := ih (insert x.1 S) hnd'.1 hS'
      have hxS := hS x (List.mem_cons_self) hx
      simp only [List.filter_cons, hx, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
        payItems, hxS]
      omega
    · have hnd' : ((rest.filter (fun x => P x.1)).map Prod.fst).Nodup := by
        simpa [List.filter_cons, hx] using hnd
      have hS' : ∀ y ∈ rest, P y.1 → y.1 ∉ insert x.1 S := by
        intro y hy hPy hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hx (h ▸ hPy)
        · exact hS y (List.mem_cons_of_mem _ hy) hPy h
      have h1 := ih (insert x.1 S) hnd' hS'
      simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte, payItems]
      omega

/-- The store after paying for items holds exactly the earlier store and the items' keys. -/
theorem payItems_store :
    ∀ (L : List (KKey V w × ℕ)) (S : Finset (KKey V w)),
      (payItems L S).2 = S ∪ (L.map Prod.fst).toFinset := by
  intro L
  induction L with
  | nil => intro S; simp [payItems]
  | cons x rest ih =>
    intro S
    simp only [payItems, ih, List.map_cons, List.toFinset_cons]
    ext k
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- The backward-keyed phase over an order of the high wedges: the done set grows as they are
taken, and the store as each wedge with a product pays one and its items. -/
noncomputable def keyedPhase : List (V × Fin w × Fin w) → Finset (V × Fin w × Fin w) →
    Finset (KKey V w) → ℕ
  | [], _, _ => 0
  | q :: rest, D, S =>
      if (G.products D q).Nonempty then
        1 + (payItems (G.items D q) S).1 +
          keyedPhase rest (insert q D) (payItems (G.items D q) S).2
      else keyedPhase rest (insert q D) S

/-- The full sizes of the nodes `G` a wedge stores. -/
noncomputable def gnodeSum (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  ∑ xe ∈ G.wb2 D q,
    if (G.entries D q xe.1 xe.2).Nonempty then 1 + 2 * (G.entries D q xe.1 xe.2).card else 0

/-- Whether `k` is a node `G` stored under the first level `l1`. -/
def gnodeOf (l1 : Finset (V × Fin w)) : KKey V w → Bool
  | KKey.gnode _ _ l1' _ _ => decide (l1' = l1)
  | _ => false

/-- A wedge whose nodes `G` are not yet stored pays them in full. -/
theorem gnodeSum_le_pay (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w)
    (S : Finset (KKey V w)) (hS : ∀ k ∈ S, gnodeOf (G.wf1 q) k = false) :
    G.gnodeSum D q ≤ (payItems (G.items D q) S).1 := by
  let gi : V × Fin w → List (KKey V w × ℕ) := fun xe =>
    if (G.entries D q xe.1 xe.2).Nonempty then
      [(KKey.gnode xe.1 xe.2 (G.wf1 q) (G.wf2 D q) (G.entries D q xe.1 xe.2),
        1 + 2 * (G.entries D q xe.1 xe.2).card)] else []
  have hg : ∀ xe, (G.gItems D q xe).filter (fun x => decide (gnodeOf (G.wf1 q) x.1 = true)) =
      gi xe := by
    intro xe
    unfold gItems
    rw [List.filter_append, List.filter_map]
    have h0 : (G.entries D q xe.1 xe.2).toList.filter
        ((fun x => decide (gnodeOf (G.wf1 q) x.1 = true)) ∘ (fun s =>
          (KKey.group (G.wf1 q) (G.wf2 D q) s.1 (G.allowed D q s.1 s.2),
            1 + ∑ c ∈ G.allowed D q s.1 s.2, (1 + G.fpreds D (G.wf2 D q) (s.1, c))))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s _
      simp [gnodeOf]
    rw [h0, List.map_nil, List.nil_append]
    simp only [gi]
    split_ifs <;> simp [gnodeOf]
  have hfilt : (G.items D q).filter (fun x => decide (gnodeOf (G.wf1 q) x.1 = true)) =
      (G.wb2 D q).toList.flatMap gi := by
    unfold items
    rw [List.filter_append, List.filter_flatMap,
      show (fun xe => (G.gItems D q xe).filter (fun x => decide (gnodeOf (G.wf1 q) x.1 = true)))
        = gi from funext hg]
    simp [gnodeOf]
  have hnd : (((G.items D q).filter (fun x => decide (gnodeOf (G.wf1 q) x.1 = true))).map
      Prod.fst).Nodup := by
    rw [hfilt, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun xe _ => ?_, ?_⟩
    · simp only [gi]
      split_ifs <;> simp
    · refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList (G.wb2 D q))
      intro a b _ _ hab k hka hkb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hka
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hkb
      dsimp only [gi] at hx hy
      split_ifs at hx hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hx hy
      rw [hx, hy] at hxy
      simp only [KKey.gnode.injEq] at hxy
      exact hab (Prod.ext hxy.1.symm hxy.2.1.symm)
  have hsum : ((((G.items D q).filter (fun x => decide (gnodeOf (G.wf1 q) x.1 = true))).map
      Prod.snd).sum) = G.gnodeSum D q := by
    have key : ∀ L : List (V × Fin w), ((L.flatMap gi).map Prod.snd).sum =
        (L.map (fun xe => ((gi xe).map Prod.snd).sum)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih => simp [List.flatMap_cons, ih]
    rw [hfilt, key]
    unfold gnodeSum
    rw [← Finset.sum_map_toList]
    congr 1
    apply List.map_congr_left
    intro xe _
    simp only [gi]
    split_ifs <;> simp
  rw [← hsum]
  refine payItems_ge (fun k => gnodeOf (G.wf1 q) k = true) (G.items D q) S hnd ?_
  intro x _ hx hxS
  rw [hS x.1 hxS] at hx
  exact Bool.false_ne_true hx

/-- Every node `G` a wedge stores is under its own first level. -/
lemma items_gnode {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w}
    {x : KKey V w × ℕ} (hx : x ∈ G.items D q) {l1 : Finset (V × Fin w)}
    (h : gnodeOf l1 x.1 = true) : G.wf1 q = l1 := by
  unfold items at hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [gnodeOf] at h
  · obtain ⟨xe, -, hx⟩ := List.mem_flatMap.mp hx
    unfold gItems at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
      simp [gnodeOf] at h
    · split_ifs at hx
      · simp only [List.mem_singleton] at hx
        rw [hx] at h
        simpa [gnodeOf] using h
      · simp at hx

/-- The full sizes of the nodes `G` stored by the wedges of `W` along an order, each against the
done set of the wedges before it. -/
noncomputable def gnodePhase (W : Finset (V × Fin w × Fin w)) :
    List (V × Fin w × Fin w) → Finset (V × Fin w × Fin w) → ℕ
  | [], _ => 0
  | q :: rest, D =>
      (if q ∈ W ∧ (G.products D q).Nonempty then G.gnodeSum D q else 0) +
        gnodePhase W rest (insert q D)

/-- The wedges of `W` pay their nodes `G` in full when no earlier wedge of the order shares their
first level and the store starts without their nodes. -/
theorem gnodePhase_le (W : Finset (V × Fin w × Fin w)) :
    ∀ (order : List (V × Fin w × Fin w)) (D : Finset (V × Fin w × Fin w))
      (S : Finset (KKey V w)),
      order.Pairwise (fun q' q => q ∈ W → G.wf1 q' ≠ G.wf1 q) →
      (∀ q ∈ order, q ∈ W → ∀ k ∈ S, gnodeOf (G.wf1 q) k = false) →
      G.gnodePhase W order D ≤ G.keyedPhase order D S := by
  intro order
  induction order with
  | nil => intro D S _ _; simp [gnodePhase, keyedPhase]
  | cons q rest ih =>
    intro D S hpw hS
    rw [List.pairwise_cons] at hpw
    have hrest : ∀ q'' ∈ rest, q'' ∈ W → ∀ k ∈ S, gnodeOf (G.wf1 q'') k = false :=
      fun q'' hq'' hW => hS q'' (List.mem_cons_of_mem _ hq'') hW
    by_cases hp : (G.products D q).Nonempty
    · have hS' : ∀ q'' ∈ rest, q'' ∈ W →
          ∀ k ∈ (payItems (G.items D q) S).2, gnodeOf (G.wf1 q'') k = false := by
        intro q'' hq'' hW k hk
        rw [payItems_store] at hk
        rcases Finset.mem_union.mp hk with hk | hk
        · exact hrest q'' hq'' hW k hk
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
          cases hb : gnodeOf (G.wf1 q'') x.1
          · rfl
          · exact absurd (G.items_gnode hx hb) (hpw.1 q'' hq'' hW)
      have h1 := ih (insert q D) _ hpw.2 hS'
      simp only [gnodePhase, keyedPhase, hp, ↓reduceIte, and_true]
      by_cases hW : q ∈ W
      · have h2 := G.gnodeSum_le_pay D q S (hS q List.mem_cons_self hW)
        simp only [hW, ↓reduceIte]
        omega
      · simp only [hW, ↓reduceIte]
        omega
    · simp only [gnodePhase, keyedPhase, hp, ↓reduceIte, and_false, Nat.zero_add]
      exact ih (insert q D) S hpw.2 hrest

end ChainGraph

end BaseMonoidLattice
