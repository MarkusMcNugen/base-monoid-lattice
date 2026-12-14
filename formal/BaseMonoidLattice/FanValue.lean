/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.PeelValue

/-!
# Fan values

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A fan reads a closed walk of `m` values from its value `v` at offset `0`
through the triangles at offsets `0`, `j` and `j + 1`, for `j` from `1` to `m - 2`. With the kept
triples of each triangle given (`K j`), the fan's tail from a value `u` at offset `i` takes each
kept step out of `u` times the tail after it, and closes back to `v` (`fanTail`); the fan value
takes each kept start pair times its tail (`fanVal`). A set lies in a tail's expansion exactly when
it is the tuples of a walk of kept steps closed back to `v` (`mem_exp_fanTail`), and in the fan
value's exactly when it is the tuples of a closed walk whose every triangle is kept
(`mem_exp_fanVal`). Each tail is one subterm shared by every step into it, so the value has at most
eight distinct subterms per kept triple, plus two (`size_fanVal_le`), and with every kept triple at
its offsets' positions it is valid for the positions of its tuples (`valid_fanVal`). Over the
triples a set of cycles keeps at each triangle of the fan from a position `p` (`fanTriples`), the
fan value stands for exactly that set when its triangles decide membership (`exp_fanVal`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

section Fan

variable {V : Type*} [DecidableEq V]

/-- The fan's tail from `u` at offset `i`: `r` steps kept by `K` with the fan's value `v`, then the
pair back to `v`. -/
noncomputable def fanTail (K : ℕ → Finset (V × V × V)) (v : V) : ℕ → ℕ → V → FVal (V × V)
  | 0, _, u => FVal.leaf (u, v)
  | r + 1, i, u => FVal.sumOver ((K i).filter (fun q => q.1 = v ∧ q.2.1 = u))
      (fun q => FVal.mul (FVal.leaf (u, q.2.2)) (fanTail K v r (i + 1) q.2.2))

/-- The fan value over `m` offsets: each kept start pair times its tail of `m - 2` kept steps. -/
noncomputable def fanVal (K : ℕ → Finset (V × V × V)) (m : ℕ) : FVal (V × V) :=
  FVal.sumOver ((K 1).image (fun q => (q.1, q.2.1)))
    (fun vu => FVal.mul (FVal.leaf vu) (fanTail K vu.1 (m - 2) 1 vu.2))

/-- The tuples of a walk `y` from offset `i` over `r` steps, closed back to `v`. -/
def walkSet (y : ℕ → V) (v : V) (i r : ℕ) : Finset (V × V) :=
  (Finset.Ico i (i + r)).image (fun j => (y j, y (j + 1))) ∪ {(y (i + r), v)}

/-- A walk's first step and the walk after it. -/
lemma walkSet_succ (y : ℕ → V) (v : V) (i r : ℕ) :
    walkSet y v i (r + 1) = {(y i, y (i + 1))} ∪ walkSet y v (i + 1) r := by
  unfold walkSet
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : i < i + (r + 1)), Finset.image_insert,
    show i + (r + 1) = i + 1 + r by omega, Finset.insert_eq, Finset.union_assoc]

/-- Walks agreeing from offset `i` to `i + r` have the same tuples there. -/
lemma walkSet_congr {y y' : ℕ → V} (v : V) (i r : ℕ) (h : ∀ j, i ≤ j → j ≤ i + r → y j = y' j) :
    walkSet y v i r = walkSet y' v i r := by
  unfold walkSet
  rw [h (i + r) (by omega) le_rfl]
  congr 1
  apply Finset.image_congr
  intro j hj
  obtain ⟨hij, hjr⟩ := Finset.mem_Ico.mp hj
  simp only
  rw [h j hij (by omega), h (j + 1) (by omega) (by omega)]

/-- A set lies in a tail's expansion exactly when it is the tuples of a walk of `r` kept steps from
`u` at offset `i`, closed back to `v`. -/
lemma mem_exp_fanTail (K : ℕ → Finset (V × V × V)) (v : V) :
    ∀ (r i : ℕ) (u : V) (X : Finset (V × V)), X ∈ (fanTail K v r i u).exp ↔
      ∃ y : ℕ → V, y i = u ∧ (∀ j ∈ Finset.Ico i (i + r), (v, y j, y (j + 1)) ∈ K j) ∧
        X = walkSet y v i r
  | 0, i, u, X => by
      change X ∈ ({{(u, v)}} : Finset (Finset (V × V))) ↔ _
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨fun _ => u, rfl, fun j hj => ?_, ?_⟩
        · rw [add_zero, Finset.Ico_self] at hj
          exact absurd hj (Finset.notMem_empty j)
        · unfold walkSet
          rw [add_zero, Finset.Ico_self, Finset.image_empty, Finset.empty_union]
      · rintro ⟨y, rfl, -, rfl⟩
        unfold walkSet
        rw [add_zero, Finset.Ico_self, Finset.image_empty, Finset.empty_union]
  | r + 1, i, u, X => by
      unfold fanTail
      rw [FVal.mem_exp_sumOver]
      constructor
      · rintro ⟨q, hq, hX⟩
        obtain ⟨hqK, hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
        obtain ⟨y', hy'1, hc', rfl⟩ := (mem_exp_fanTail K v r (i + 1) q.2.2 S).mp hS
        set y : ℕ → V := fun j => if j = i then u else y' j with hy
        have hyi : y i = u := ite_eq_left rfl
        have hyj : ∀ j, i + 1 ≤ j → y j = y' j := fun j hj => ite_eq_right (by omega)
        refine ⟨y, hyi, fun j hj => ?_, ?_⟩
        · obtain ⟨hij, hjr⟩ := Finset.mem_Ico.mp hj
          rcases Nat.eq_or_lt_of_le hij with rfl | hlt
          · rw [hyi, hyj (i + 1) le_rfl, hy'1]
            have hq' : q = (v, u, q.2.2) := Prod.ext hq1 (Prod.ext hq2 rfl)
            rw [← hq']
            exact hqK
          · rw [hyj j hlt, hyj (j + 1) (by omega)]
            exact hc' j (Finset.mem_Ico.mpr ⟨hlt, by omega⟩)
        · rw [walkSet_succ, hyi, hyj (i + 1) le_rfl, hy'1,
            walkSet_congr v (i + 1) r (fun j hj _ => hyj j hj)]
      · rintro ⟨y, hyi, hc, rfl⟩
        refine ⟨(v, y i, y (i + 1)), Finset.mem_filter.mpr
          ⟨hc i (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩), rfl, hyi⟩, ?_⟩
        refine mem_exp_mul_leaf_left.mpr ⟨walkSet y v (i + 1) r,
          (mem_exp_fanTail K v r (i + 1) (y (i + 1)) _).mpr ⟨y, rfl, fun j hj => ?_, rfl⟩, ?_⟩
        · obtain ⟨hij, hjr⟩ := Finset.mem_Ico.mp hj
          exact hc j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        · rw [walkSet_succ, hyi]

/-- A set lies in the fan value's expansion exactly when it is the tuples of a closed walk of `m`
values whose every triangle at offsets `0`, `j` and `j + 1` is kept. -/
lemma mem_exp_fanVal (K : ℕ → Finset (V × V × V)) {m : ℕ} (hm : 3 ≤ m) (X : Finset (V × V)) :
    X ∈ (fanVal K m).exp ↔ ∃ y : ℕ → V,
      (∀ j ∈ Finset.Ico 1 (m - 1), (y 0, y j, y (j + 1)) ∈ K j) ∧
        X = walkSet y (y 0) 0 (m - 1) := by
  unfold fanVal
  rw [FVal.mem_exp_sumOver]
  have hm1 : 1 + (m - 2) = m - 1 := by omega
  constructor
  · rintro ⟨⟨v, u⟩, -, hX⟩
    obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
    obtain ⟨y', hy'1, hc', rfl⟩ := (mem_exp_fanTail K v (m - 2) 1 u S).mp hS
    set y : ℕ → V := fun j => if j = 0 then v else y' j with hy
    have hy0 : y 0 = v := ite_eq_left rfl
    have hyj : ∀ j, 1 ≤ j → y j = y' j := fun j hj => ite_eq_right (by omega)
    refine ⟨y, fun j hj => ?_, ?_⟩
    · obtain ⟨h1j, hjm⟩ := Finset.mem_Ico.mp hj
      rw [hy0, hyj j h1j, hyj (j + 1) (by omega)]
      exact hc' j (Finset.mem_Ico.mpr ⟨h1j, by omega⟩)
    · rw [show m - 1 = (m - 2) + 1 by omega, walkSet_succ, hy0, hyj 1 le_rfl, hy'1,
        walkSet_congr v 1 (m - 2) (fun j hj _ => hyj j hj)]
  · rintro ⟨y, hc, rfl⟩
    have h1 : 1 ∈ Finset.Ico 1 (m - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    refine ⟨(y 0, y 1), Finset.mem_image.mpr ⟨(y 0, y 1, y 2), hc 1 h1, rfl⟩, ?_⟩
    refine mem_exp_mul_leaf_left.mpr ⟨walkSet y (y 0) 1 (m - 2),
      (mem_exp_fanTail K (y 0) (m - 2) 1 (y 1) _).mpr ⟨y, rfl, fun j hj => ?_, rfl⟩, ?_⟩
    · obtain ⟨h1j, hjm⟩ := Finset.mem_Ico.mp hj
      exact hc j (Finset.mem_Ico.mpr ⟨h1j, by omega⟩)
    · rw [show m - 1 = (m - 2) + 1 by omega, walkSet_succ, zero_add]

/-- The step out of a kept triple `q` at offset `i`, with `s` kept steps after it. -/
noncomputable def fanStep (K : ℕ → Finset (V × V × V)) (s i : ℕ) (q : V × V × V) :
    FVal (V × V) :=
  FVal.mul (FVal.leaf (q.2.1, q.2.2)) (fanTail K q.1 s (i + 1) q.2.2)

/-- The kept triples at offset `i` out of the pair `vu`. -/
def keptFrom (K : ℕ → Finset (V × V × V)) (i : ℕ) (vu : V × V) : Finset (V × V × V) :=
  (K i).filter (fun q => q.1 = vu.1 ∧ q.2.1 = vu.2)

/-- The subterms owned by offset `i` with `s` kept steps after it: each kept triple's step and leaf,
and the spine of each kept pair's union. -/
noncomputable def fanOwn (K : ℕ → Finset (V × V × V)) (s i : ℕ) : Finset (FVal (V × V)) :=
  (K i).biUnion (fun q => {fanStep K s i q, FVal.leaf (q.2.1, q.2.2)}) ∪
    ((K i).image (fun q => (q.1, q.2.1))).biUnion
      (fun vu => FVal.spineOver (keptFrom K i vu) (fanStep K s i))

/-- The closing leaves of the kept triples at offset `i`. -/
noncomputable def fanClose (K : ℕ → Finset (V × V × V)) (i : ℕ) : Finset (FVal (V × V)) :=
  (K i).image (fun q => FVal.leaf (q.2.2, q.1))

/-- An offset owns at most four subterms per kept triple there. -/
lemma card_fanOwn_le (K : ℕ → Finset (V × V × V)) (s i : ℕ) :
    (fanOwn K s i).card ≤ 4 * (K i).card := by
  have h1 : ((K i).biUnion (fun q => ({fanStep K s i q, FVal.leaf (q.2.1, q.2.2)} :
      Finset (FVal (V × V))))).card ≤ 2 * (K i).card := by
    calc _ ≤ ∑ q ∈ K i, ({fanStep K s i q, FVal.leaf (q.2.1, q.2.2)} :
          Finset (FVal (V × V))).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ K i, 2 := Finset.sum_le_sum (fun q _ => Finset.card_le_two)
      _ = 2 * (K i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpart : ∑ vu ∈ (K i).image (fun q => (q.1, q.2.1)), (keptFrom K i vu).card =
      (K i).card := by
    rw [Finset.card_eq_sum_card_image (fun q => (q.1, q.2.1)) (K i)]
    apply Finset.sum_congr rfl
    intro vu _
    unfold keptFrom
    congr 1
  have h2 : (((K i).image (fun q => (q.1, q.2.1))).biUnion
      (fun vu => FVal.spineOver (keptFrom K i vu) (fanStep K s i))).card ≤ 2 * (K i).card := by
    calc _ ≤ ∑ vu ∈ (K i).image (fun q => (q.1, q.2.1)),
          (FVal.spineOver (keptFrom K i vu) (fanStep K s i)).card := Finset.card_biUnion_le
      _ ≤ ∑ vu ∈ (K i).image (fun q => (q.1, q.2.1)), ((keptFrom K i vu).card + 1) :=
          Finset.sum_le_sum (fun vu _ => FVal.card_spineOver_le _ _)
      _ = (K i).card + ((K i).image (fun q => (q.1, q.2.1))).card := by
          rw [Finset.sum_add_distrib, hpart, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 * (K i).card := by
          have := Finset.card_image_le (s := K i) (f := fun q => (q.1, q.2.1))
          omega
  unfold fanOwn
  have := Finset.card_union_le ((K i).biUnion (fun q => ({fanStep K s i q,
    FVal.leaf (q.2.1, q.2.2)} : Finset (FVal (V × V))))) (((K i).image
      (fun q => (q.1, q.2.1))).biUnion (fun vu => FVal.spineOver (keptFrom K i vu)
        (fanStep K s i)))
  omega

/-- A union over a set whose members' values agree with another function's has that function's
spine. -/
lemma spineOver_congr {β : Type*} {S : Finset β} {f g : β → FVal (V × V)}
    (h : ∀ b ∈ S, f b = g b) : FVal.spineOver S f = FVal.spineOver S g := by
  unfold FVal.spineOver
  rw [List.map_congr_left (fun b hb => h b (Finset.mem_toList.mp hb))]

/-- The subterms of a tail of `s + 1` kept steps from offset `i` are owned by its offsets, or are
closing leaves of its last offset, or `zero`. -/
lemma nodes_fanTail_subset (K : ℕ → Finset (V × V × V)) (v : V) :
    ∀ (s i : ℕ) (u : V), (fanTail K v (s + 1) i u).nodes ⊆
      (Finset.range (s + 1)).biUnion (fun t => fanOwn K (s - t) (i + t)) ∪
        fanClose K (i + s) ∪ {FVal.zero} := by
  intro s
  induction s with
  | zero =>
      intro i u x hx
      have hsub := FVal.nodes_sumOver_subset ((K i).filter (fun q => q.1 = v ∧ q.2.1 = u))
        (fun q => FVal.mul (FVal.leaf (u, q.2.2)) (fanTail K v 0 (i + 1) q.2.2))
      change x ∈ (FVal.sumOver _ _).nodes at hx
      rcases Finset.mem_union.mp (hsub hx) with h | h
      · rcases ((K i).filter (fun q => q.1 = v ∧ q.2.1 = u)).eq_empty_or_nonempty with he | he
        · rw [he, FVal.spineOver, Finset.toList_empty, List.map_nil] at h
          exact Finset.mem_union_right _ h
        · obtain ⟨q0, hq0⟩ := he
          obtain ⟨hq0K, hq01, hq02⟩ := Finset.mem_filter.mp hq0
          have hF : (K i).filter (fun q => q.1 = v ∧ q.2.1 = u) = keptFrom K i (q0.1, q0.2.1) := by
            unfold keptFrom
            rw [hq01, hq02]
          rw [hF, spineOver_congr (g := fanStep K 0 i) (fun q hq => by
            obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.mp hq
            simp only at hq1 hq2
            unfold fanStep
            rw [hq1, hq2, hq01, hq02])] at h
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨0, Finset.mem_range.mpr (by omega), ?_⟩))
          rw [add_zero]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(q0.1, q0.2.1), Finset.mem_image.mpr ⟨q0, hq0K, rfl⟩, h⟩)
      · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hqK, hq1, hq2⟩ := Finset.mem_filter.mp hq
        have hown : ∀ y ∈ ({fanStep K 0 i q, FVal.leaf (q.2.1, q.2.2)} :
            Finset (FVal (V × V))), y ∈ (Finset.range (0 + 1)).biUnion
              (fun t => fanOwn K (0 - t) (i + t)) ∪ fanClose K (i + 0) ∪ {FVal.zero} := by
          intro y hy
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨0, Finset.mem_range.mpr (by omega), ?_⟩))
          rw [add_zero]
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hqK, hy⟩)
        change x ∈ insert _ ((FVal.leaf (u, q.2.2)).nodes ∪
          (fanTail K v 0 (i + 1) q.2.2).nodes) at hxq
        rcases Finset.mem_insert.mp hxq with rfl | hxq
        · apply hown
          refine Finset.mem_insert.mpr (Or.inl ?_)
          unfold fanStep
          rw [← hq1, ← hq2]
        · rcases Finset.mem_union.mp hxq with hxq | hxq
          · change x ∈ ({FVal.leaf (u, q.2.2)} : Finset (FVal (V × V))) at hxq
            rw [Finset.mem_singleton.mp hxq]
            apply hown
            rw [← hq2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · change x ∈ ({FVal.leaf (q.2.2, v)} : Finset (FVal (V × V))) at hxq
            rw [Finset.mem_singleton.mp hxq]
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            rw [add_zero, ← hq1]
            exact Finset.mem_image.mpr ⟨q, hqK, rfl⟩
  | succ s ih =>
      intro i u x hx
      have hsub := FVal.nodes_sumOver_subset ((K i).filter (fun q => q.1 = v ∧ q.2.1 = u))
        (fun q => FVal.mul (FVal.leaf (u, q.2.2)) (fanTail K v (s + 1) (i + 1) q.2.2))
      change x ∈ (FVal.sumOver _ _).nodes at hx
      have hown : ∀ y ∈ fanOwn K (s + 1) i, y ∈ (Finset.range (s + 1 + 1)).biUnion
          (fun t => fanOwn K (s + 1 - t) (i + t)) ∪ fanClose K (i + (s + 1)) ∪ {FVal.zero} := by
        intro y hy
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨0, Finset.mem_range.mpr (by omega), ?_⟩))
        rw [add_zero, Nat.sub_zero]
        exact hy
      rcases Finset.mem_union.mp (hsub hx) with h | h
      · rcases ((K i).filter (fun q => q.1 = v ∧ q.2.1 = u)).eq_empty_or_nonempty with he | he
        · rw [he, FVal.spineOver, Finset.toList_empty, List.map_nil] at h
          exact Finset.mem_union_right _ h
        · obtain ⟨q0, hq0⟩ := he
          obtain ⟨hq0K, hq01, hq02⟩ := Finset.mem_filter.mp hq0
          have hF : (K i).filter (fun q => q.1 = v ∧ q.2.1 = u) = keptFrom K i (q0.1, q0.2.1) := by
            unfold keptFrom
            rw [hq01, hq02]
          rw [hF, spineOver_congr (g := fanStep K (s + 1) i) (fun q hq => by
            obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.mp hq
            simp only at hq1 hq2
            unfold fanStep
            rw [hq1, hq2, hq01, hq02])] at h
          exact hown x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(q0.1, q0.2.1), Finset.mem_image.mpr ⟨q0, hq0K, rfl⟩, h⟩))
      · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hqK, hq1, hq2⟩ := Finset.mem_filter.mp hq
        change x ∈ insert _ ((FVal.leaf (u, q.2.2)).nodes ∪
          (fanTail K v (s + 1) (i + 1) q.2.2).nodes) at hxq
        rcases Finset.mem_insert.mp hxq with rfl | hxq
        · apply hown
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hqK, ?_⟩)
          refine Finset.mem_insert.mpr (Or.inl ?_)
          unfold fanStep
          rw [← hq1, ← hq2]
        · rcases Finset.mem_union.mp hxq with hxq | hxq
          · change x ∈ ({FVal.leaf (u, q.2.2)} : Finset (FVal (V × V))) at hxq
            rw [Finset.mem_singleton.mp hxq]
            apply hown
            refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hqK, ?_⟩)
            rw [← hq2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · rcases Finset.mem_union.mp (ih (i + 1) q.2.2 hxq) with hx' | hx'
            · rcases Finset.mem_union.mp hx' with hx' | hx'
              · obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx'
                refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                  ⟨t + 1, Finset.mem_range.mpr (by
                    have := Finset.mem_range.mp ht
                    omega), ?_⟩))
                rw [show s + 1 - (t + 1) = s - t by omega, show i + (t + 1) = i + 1 + t by omega]
                exact hxt
              · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                rw [show i + (s + 1) = i + 1 + s by omega]
                exact hx'
            · exact Finset.mem_union_right _ hx'

/-- The fan value over `m ≥ 3` offsets has at most eight distinct subterms per kept triple, plus
two. -/
theorem size_fanVal_le (K : ℕ → Finset (V × V × V)) {m : ℕ} (hm : 3 ≤ m) :
    (fanVal K m).size ≤ 8 * ∑ j ∈ Finset.Ico 1 (m - 1), (K j).card + 2 := by
  set img := (K 1).image (fun q => (q.1, q.2.1)) with himg
  set g : V × V → FVal (V × V) :=
    fun vu => FVal.mul (FVal.leaf vu) (fanTail K vu.1 (m - 2) 1 vu.2) with hg
  set B := (Finset.range (m - 3 + 1)).biUnion (fun t => fanOwn K (m - 3 - t) (1 + t)) ∪
    fanClose K (1 + (m - 3)) ∪ {FVal.zero} with hB
  have hsub : (fanVal K m).nodes ⊆ FVal.spineOver img g ∪ img.image g ∪
      img.image FVal.leaf ∪ B := by
    intro x hx
    unfold fanVal at hx
    rcases Finset.mem_union.mp (FVal.nodes_sumOver_subset _ _ hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · obtain ⟨vu, hvu, hxvu⟩ := Finset.mem_biUnion.mp h
      change x ∈ insert (g vu) ((FVal.leaf vu).nodes ∪
        (fanTail K vu.1 (m - 2) 1 vu.2).nodes) at hxvu
      rcases Finset.mem_insert.mp hxvu with rfl | hxvu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hvu)))
      · rcases Finset.mem_union.mp hxvu with h' | h'
        · change x ∈ ({FVal.leaf vu} : Finset (FVal (V × V))) at h'
          rw [Finset.mem_singleton.mp h']
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvu))
        · rw [show m - 2 = m - 3 + 1 by omega] at h'
          exact Finset.mem_union_right _ (nodes_fanTail_subset K vu.1 (m - 3) 1 vu.2 h')
  have hsum : ∑ j ∈ Finset.Ico 1 (m - 1), (K j).card =
      ∑ t ∈ Finset.range (m - 3 + 1), (K (1 + t)).card := by
    rw [Finset.sum_Ico_eq_sum_range, show m - 1 - 1 = m - 3 + 1 by omega]
  have hown : ((Finset.range (m - 3 + 1)).biUnion
      (fun t => fanOwn K (m - 3 - t) (1 + t))).card ≤
        4 * ∑ j ∈ Finset.Ico 1 (m - 1), (K j).card := by
    rw [hsum, Finset.mul_sum]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun t _ => card_fanOwn_le K _ _))
  have hK1 : (K 1).card ≤ ∑ j ∈ Finset.Ico 1 (m - 1), (K j).card :=
    Finset.single_le_sum (f := fun j => (K j).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hKl : (K (1 + (m - 3))).card ≤ ∑ j ∈ Finset.Ico 1 (m - 1), (K j).card :=
    Finset.single_le_sum (f := fun j => (K j).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hclose : (fanClose K (1 + (m - 3))).card ≤ (K (1 + (m - 3))).card := Finset.card_image_le
  have hBc : B.card ≤ 4 * ∑ j ∈ Finset.Ico 1 (m - 1), (K j).card + (K (1 + (m - 3))).card + 1 := by
    rw [hB]
    have hu4 := Finset.card_union_le ((Finset.range (m - 3 + 1)).biUnion
      (fun t => fanOwn K (m - 3 - t) (1 + t)) ∪ fanClose K (1 + (m - 3))) {FVal.zero}
    have hu5 := Finset.card_union_le ((Finset.range (m - 3 + 1)).biUnion
      (fun t => fanOwn K (m - 3 - t) (1 + t))) (fanClose K (1 + (m - 3)))
    have hz : ({FVal.zero} : Finset (FVal (V × V))).card = 1 := Finset.card_singleton _
    omega
  have himgc : img.card ≤ (K 1).card := Finset.card_image_le
  have hsp := FVal.card_spineOver_le img g
  have hig : (img.image g).card ≤ img.card := Finset.card_image_le
  have hil : (img.image FVal.leaf).card ≤ img.card := Finset.card_image_le
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (FVal.spineOver img g ∪ img.image g ∪ img.image FVal.leaf) B
  have hu2 := Finset.card_union_le (FVal.spineOver img g ∪ img.image g) (img.image FVal.leaf)
  have hu3 := Finset.card_union_le (FVal.spineOver img g) (img.image g)
  change (fanVal K m).nodes.card ≤ _
  omega

variable {m : ℕ} [NeZero m]

/-- A cycle's tuples are those of its walk read from any position `p`, closed back to `p`. -/
lemma tupleSet_eq_walkSet (hm : 1 ≤ m) (c : ZMod m → V) (p : ZMod m) :
    tupleSet c = walkSet (fun j => c (p + (j : ZMod m))) (c p) 0 (m - 1) := by
  have hlast : p + ((m - 1 : ℕ) : ZMod m) + 1 = p := by
    rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel hm, ZMod.natCast_self, add_zero]
  unfold walkSet tupleSet
  ext e
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico,
    Finset.mem_singleton, zero_add, zero_le]
  constructor
  · rintro ⟨i, rfl⟩
    have hj : (i - p).val < m := ZMod.val_lt _
    have hi : p + (((i - p).val : ℕ) : ZMod m) = i := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    rcases Nat.lt_or_ge (i - p).val (m - 1) with h | h
    · refine Or.inl ⟨(i - p).val, h, ?_⟩
      rw [Nat.cast_succ, ← add_assoc, hi]
    · have he : (i - p).val = m - 1 := by omega
      refine Or.inr ?_
      rw [← hi, he, hlast]
  · rintro (⟨j, -, rfl⟩ | rfl)
    · exact ⟨p + (j : ZMod m), by rw [Nat.cast_succ, add_assoc]⟩
    · exact ⟨p + ((m - 1 : ℕ) : ZMod m), by rw [hlast]⟩

/-- The triples a set of cycles keeps at the triangle of offsets `0`, `j` and `j + 1` from `p`. -/
noncomputable def fanTriples (S : Finset (ZMod m → V)) (p : ZMod m) (j : ℕ) :
    Finset (V × V × V) :=
  S.image (fun c => (c p, c (p + (j : ZMod m)), c (p + ((j + 1 : ℕ) : ZMod m))))

omit [DecidableEq V] in
/-- A walk whose every step is a tuple of `E`, anchored at its position at `p`, reads every
position's value in that position. -/
lemma pos_of_steps {κ : V → ZMod m} {E : Finset (V × V)} (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1)
    {c : ZMod m → V} (hc : ∀ i, (c i, c (i + 1)) ∈ E) {p : ZMod m} (hp : κ (c p) = p)
    (i : ZMod m) : κ (c i) = i := by
  have hn : ∀ n : ℕ, κ (c (p + (n : ZMod m))) = p + (n : ZMod m) := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc, hE _ (hc _), ih]
  have h := hn (i - p).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

omit [DecidableEq V] [NeZero m] in
/-- A walk of kept steps from offset `i` reads each later value in its position when every kept
triple of offset `j` sits at positions `p`, `p + j` and `p + j + 1`. -/
lemma pos_of_kept {κ : V → ZMod m} {K : ℕ → Finset (V × V × V)} {p : ZMod m}
    (hK : ∀ j, ∀ q ∈ K j, κ q.1 = p ∧ κ q.2.1 = p + (j : ZMod m) ∧
      κ q.2.2 = p + ((j + 1 : ℕ) : ZMod m))
    {v : V} {y : ℕ → V} {i r : ℕ} (hc : ∀ j ∈ Finset.Ico i (i + r), (v, y j, y (j + 1)) ∈ K j)
    {j : ℕ} (hij : i < j) (hjr : j ≤ i + r) : κ (y j) = p + (j : ZMod m) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact (hK j' _ (hc j' (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))).2.2

omit [NeZero m] in
/-- Offsets below `m` sit at distinct positions. -/
lemma add_natCast_ne {p : ZMod m} {i j : ℕ} (hij : i ≠ j) (hi : i < m) (hj : j < m) :
    p + (i : ZMod m) ≠ p + (j : ZMod m) := by
  intro h
  have h' := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h'
  exact hij h'

omit [NeZero m] in
/-- A tail from `u` at offset `i`, closing back to `v` at offset `m - 1`, is valid for the positions
of its tuples' first values when every kept triple sits at its offsets' positions. -/
lemma valid_fanTail {κ : V → ZMod m} {K : ℕ → Finset (V × V × V)} {p : ZMod m}
    (hK : ∀ j, ∀ q ∈ K j, κ q.1 = p ∧ κ q.2.1 = p + (j : ZMod m) ∧
      κ q.2.2 = p + ((j + 1 : ℕ) : ZMod m)) (v : V) :
    ∀ (r i : ℕ) (u : V), i + r + 1 = m → κ u = p + (i : ZMod m) →
      (fanTail K v r i u).Valid (fun b : V × V => κ b.1)
  | 0, _, _, _, _ => trivial
  | r + 1, i, u, hir, hu => by
      unfold fanTail
      apply FVal.valid_sumOver
      · intro q hq
        obtain ⟨hqK, -, hq2⟩ := Finset.mem_filter.mp hq
        have hq3 := (hK i q hqK).2.2
        refine FVal.valid_mul.mpr ⟨trivial,
          valid_fanTail hK v r (i + 1) q.2.2 (by omega) hq3, ?_⟩
        intro A hA B hB
        rw [FVal.exp, Finset.mem_singleton] at hA
        subst hA
        obtain ⟨y, hy1, hc, rfl⟩ := (mem_exp_fanTail K v r (i + 1) q.2.2 B).mp hB
        rw [Finset.image_singleton, Finset.disjoint_singleton_left]
        intro hmem
        obtain ⟨e, he, hek⟩ := Finset.mem_image.mp hmem
        have hpos : ∀ j, i + 1 ≤ j → j ≤ i + 1 + r → κ (y j) = p + (j : ZMod m) := by
          intro j hj1 hj2
          rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
          · rw [hy1, hq3]
          · exact pos_of_kept hK hc hlt hj2
        unfold walkSet at he
        rcases Finset.mem_union.mp he with he | he
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          rw [hpos j hj1 (by omega), hu] at hek
          exact add_natCast_ne (by omega) (by omega) (by omega) hek
        · rw [Finset.mem_singleton.mp he] at hek
          simp only at hek
          rw [hpos (i + 1 + r) (by omega) le_rfl, hu] at hek
          exact add_natCast_ne (by omega) (by omega) (by omega) hek
      · intro q hq q' hq' hne
        rw [Finset.disjoint_left]
        intro X hX hX'
        obtain ⟨hqK, hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq'K, hq'1, hq'2⟩ := Finset.mem_filter.mp hq'
        obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
        obtain ⟨S', hS', hSS⟩ := mem_exp_mul_leaf_left.mp hX'
        have hkey : ∀ q'' ∈ (K i).filter (fun q => q.1 = v ∧ q.2.1 = u), ∀ T ∈
            (fanTail K v r (i + 1) q''.2.2).exp, ∀ e ∈ T, κ e.1 ≠ p + (i : ZMod m) := by
          intro q'' hq'' T hT e he hek
          obtain ⟨hq''K, -, -⟩ := Finset.mem_filter.mp hq''
          have hq''3 := (hK i q'' hq''K).2.2
          obtain ⟨y, hy1, hc, rfl⟩ := (mem_exp_fanTail K v r (i + 1) q''.2.2 T).mp hT
          have hpos : ∀ j, i + 1 ≤ j → j ≤ i + 1 + r → κ (y j) = p + (j : ZMod m) := by
            intro j hj1 hj2
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
            · rw [hy1, hq''3]
            · exact pos_of_kept hK hc hlt hj2
          unfold walkSet at he
          rcases Finset.mem_union.mp he with he | he
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            rw [hpos j hj1 (by omega)] at hek
            exact add_natCast_ne (by omega) (by omega) (by omega) hek
          · rw [Finset.mem_singleton.mp he] at hek
            simp only at hek
            rw [hpos (i + 1 + r) (by omega) le_rfl] at hek
            exact add_natCast_ne (by omega) (by omega) (by omega) hek
        have hmem : (u, q.2.2) ∈ {(u, q'.2.2)} ∪ S' := hSS ▸ Finset.mem_union_left _
          (Finset.mem_singleton_self _)
        rcases Finset.mem_union.mp hmem with h | h
        · have h2 : q.2.2 = q'.2.2 := (Prod.mk.inj (Finset.mem_singleton.mp h)).2
          exact hne (Prod.ext (hq1.trans hq'1.symm) (Prod.ext (hq2.trans hq'2.symm) h2))
        · exact hkey q' hq' S' hS' (u, q.2.2) h (by rw [← hu])

omit [NeZero m] in
/-- The fan value is valid for the positions of its tuples' first values when every kept triple
sits at its offsets' positions. -/
theorem valid_fanVal (hm : 3 ≤ m) {κ : V → ZMod m} {K : ℕ → Finset (V × V × V)} {p : ZMod m}
    (hK : ∀ j, ∀ q ∈ K j, κ q.1 = p ∧ κ q.2.1 = p + (j : ZMod m) ∧
      κ q.2.2 = p + ((j + 1 : ℕ) : ZMod m)) :
    (fanVal K m).Valid (fun b : V × V => κ b.1) := by
  have hv : ∀ vu ∈ (K 1).image (fun q => (q.1, q.2.1)),
      κ vu.1 = p ∧ κ vu.2 = p + ((1 : ℕ) : ZMod m) := by
    intro vu hvu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hvu
    exact ⟨(hK 1 q hq).1, (hK 1 q hq).2.1⟩
  have hkey : ∀ vu ∈ (K 1).image (fun q => (q.1, q.2.1)), ∀ T ∈
      (fanTail K vu.1 (m - 2) 1 vu.2).exp, ∀ e ∈ T, κ e.1 ≠ p := by
    intro vu hvu T hT e he hek
    obtain ⟨y, hy1, hc, rfl⟩ := (mem_exp_fanTail K vu.1 (m - 2) 1 vu.2 T).mp hT
    have hpos : ∀ j, 1 ≤ j → j ≤ 1 + (m - 2) → κ (y j) = p + (j : ZMod m) := by
      intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
      · rw [hy1, (hv vu hvu).2]
      · exact pos_of_kept hK hc hlt hj2
    unfold walkSet at he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      rw [hpos j hj1 (by omega)] at hek
      exact add_natCast_ne (p := p) (i := j) (j := 0) (by omega) (by omega) (by omega)
        (by rw [Nat.cast_zero, add_zero]; exact hek)
    · rw [Finset.mem_singleton.mp he] at hek
      simp only at hek
      rw [hpos (1 + (m - 2)) (by omega) le_rfl] at hek
      exact add_natCast_ne (p := p) (i := 1 + (m - 2)) (j := 0) (by omega) (by omega)
        (by omega) (by rw [Nat.cast_zero, add_zero]; exact hek)
  unfold fanVal
  apply FVal.valid_sumOver
  · intro vu hvu
    refine FVal.valid_mul.mpr ⟨trivial,
      valid_fanTail hK vu.1 (m - 2) 1 vu.2 (by omega) (hv vu hvu).2, ?_⟩
    intro A hA B hB
    rw [FVal.exp, Finset.mem_singleton] at hA
    subst hA
    rw [Finset.image_singleton, Finset.disjoint_singleton_left]
    intro hmem
    obtain ⟨e, he, hek⟩ := Finset.mem_image.mp hmem
    exact hkey vu hvu B hB e he (hek.trans (hv vu hvu).1)
  · intro vu hvu vu' hvu' hne
    rw [Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
    obtain ⟨S', hS', hSS⟩ := mem_exp_mul_leaf_left.mp hX'
    have hmem : vu ∈ {vu'} ∪ S' := hSS ▸ Finset.mem_union_left _ (Finset.mem_singleton_self _)
    rcases Finset.mem_union.mp hmem with h | h
    · exact hne (Finset.mem_singleton.mp h)
    · exact hkey vu' hvu' S' hS' vu h (hv vu hvu).1

variable [Fintype V]

/-- Over the triples a set of cycles keeps, the fan value from `p` stands for exactly that set when
its triangles decide membership: a cycle lies in the set once each of its triangles is a triangle
of some member. -/
theorem exp_fanVal (hm : 3 ≤ m) {κ : V → ZMod m} {E : Finset (V × V)}
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) {S : Finset (ZMod m → V)} (hS : S ⊆ cycles κ E)
    (p : ZMod m)
    (hclosed : ∀ c ∈ cycles κ E, (∀ j ∈ Finset.Ico 1 (m - 1),
      (c p, c (p + (j : ZMod m)), c (p + ((j + 1 : ℕ) : ZMod m))) ∈ fanTriples S p j) →
        c ∈ S) :
    (fanVal (fanTriples S p) m).exp = S.image tupleSet := by
  ext X
  rw [mem_exp_fanVal _ hm, Finset.mem_image]
  constructor
  · rintro ⟨y, hcond, rfl⟩
    have hwit : ∀ j ∈ Finset.Ico 1 (m - 1), ∃ s ∈ S, s p = y 0 ∧
        s (p + (j : ZMod m)) = y j ∧ s (p + ((j + 1 : ℕ) : ZMod m)) = y (j + 1) := by
      intro j hj
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (hcond j hj)
      simp only [Prod.mk.injEq] at heq
      exact ⟨s, hs, heq.1, heq.2.1, heq.2.2⟩
    have hstep : ∀ s ∈ S, ∀ i, (s i, s (i + 1)) ∈ E := fun s hs i =>
      (Finset.mem_filter.mp (hS hs)).2.2 i
    set c : ZMod m → V := fun i => y (i - p).val with hcdef
    have hcy : ∀ j, j < m → c (p + (j : ZMod m)) = y j := by
      intro j hj
      change y (p + (j : ZMod m) - p).val = y j
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hj]
    have hlast : p + ((m - 1 : ℕ) : ZMod m) + 1 = p := by
      rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self,
        add_zero]
    have hcp : c p = y 0 := by
      have := hcy 0 (by omega)
      rwa [Nat.cast_zero, add_zero] at this
    have hE' : ∀ i, (c i, c (i + 1)) ∈ E := by
      intro i
      have hi : p + (((i - p).val : ℕ) : ZMod m) = i := by
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      have hj := ZMod.val_lt (i - p)
      set j := (i - p).val with hjdef
      rw [← hi]
      rcases Nat.lt_or_ge j (m - 1) with h | h
      · rw [show p + (j : ZMod m) + 1 = p + ((j + 1 : ℕ) : ZMod m) by
          rw [Nat.cast_succ, add_assoc], hcy j hj, hcy (j + 1) (by omega)]
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · obtain ⟨s, hs, hs0, hs1, -⟩ := hwit 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
          rw [h0, zero_add, ← hs0, ← hs1, Nat.cast_one]
          exact hstep s hs p
        · obtain ⟨s, hs, -, hs1, hs2⟩ := hwit j (Finset.mem_Ico.mpr ⟨h0, h⟩)
          have := hstep s hs (p + (j : ZMod m))
          rwa [show p + (j : ZMod m) + 1 = p + ((j + 1 : ℕ) : ZMod m) by
            rw [Nat.cast_succ, add_assoc], hs1, hs2] at this
      · have he : j = m - 1 := by omega
        rw [he, hlast, hcy (m - 1) (by omega), hcp]
        obtain ⟨s, hs, hs0, -, hs2⟩ := hwit (m - 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [show m - 2 + 1 = m - 1 by omega] at hs2
        have := hstep s hs (p + ((m - 1 : ℕ) : ZMod m))
        rwa [hlast, hs0, hs2] at this
    have hpos : κ (c p) = p := by
      obtain ⟨s, hs, hs0, -, -⟩ := hwit 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      rw [hcp, ← hs0]
      exact dom_of_mem_cycles hE (hS hs) p
    have hcyc : c ∈ cycles κ E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos_of_steps hE hE' hpos 0, hE'⟩
    refine ⟨c, hclosed c hcyc (fun j hj => ?_), ?_⟩
    · obtain ⟨h1j, hjm⟩ := Finset.mem_Ico.mp hj
      rw [hcp, hcy j (by omega), hcy (j + 1) (by omega)]
      exact hcond j hj
    · rw [tupleSet_eq_walkSet (by omega) c p, hcp]
      exact walkSet_congr _ 0 (m - 1) (fun j _ hj => hcy j (by omega))
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun j => c (p + (j : ZMod m)), fun j hj => ?_, ?_⟩
    · simp only [Nat.cast_zero, add_zero]
      exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
    · rw [tupleSet_eq_walkSet (by omega) c p]
      simp only [Nat.cast_zero, add_zero]

/-- The triples a set of cycles keeps sit at their offsets' positions. -/
lemma pos_fanTriples {κ : V → ZMod m} {E : Finset (V × V)} (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1)
    {S : Finset (ZMod m → V)} (hS : S ⊆ cycles κ E) (p : ZMod m) (j : ℕ) :
    ∀ q ∈ fanTriples S p j, κ q.1 = p ∧ κ q.2.1 = p + (j : ZMod m) ∧
      κ q.2.2 = p + ((j + 1 : ℕ) : ZMod m) := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
  have hd := dom_of_mem_cycles hE (hS hc)
  exact ⟨hd p, hd _, hd _⟩

/-- The cycles of `E` that a predicate on each triangle of the fan from `p` keeps have a value
valid for the positions of its tuples, with at most eight distinct subterms per triple they keep at
a triangle, plus two. -/
theorem exists_fan_value_filter (hm : 3 ≤ m) {κ : V → ZMod m} {E : Finset (V × V)}
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (p : ZMod m) (B : ℕ → V × V × V → Prop)
    [∀ j, DecidablePred (B j)] :
    ∃ t : FVal (V × V), t.Valid (fun b : V × V => κ b.1) ∧
      t.exp = ((cycles κ E).filter (fun c : ZMod m → V => ∀ j ∈ Finset.Ico 1 (m - 1),
        B j (c p, c (p + (j : ZMod m)), c (p + ((j + 1 : ℕ) : ZMod m))))).image tupleSet ∧
      t.size ≤ 8 * ∑ j ∈ Finset.Ico 1 (m - 1), (fanTriples ((cycles κ E).filter
        (fun c : ZMod m → V => ∀ j ∈ Finset.Ico 1 (m - 1),
          B j (c p, c (p + (j : ZMod m)), c (p + ((j + 1 : ℕ) : ZMod m))))) p j).card + 2 := by
  set S : Finset (ZMod m → V) := (cycles κ E).filter (fun c : ZMod m → V =>
    ∀ j ∈ Finset.Ico 1 (m - 1), B j (c p, c (p + (j : ZMod m)), c (p + ((j + 1 : ℕ) : ZMod m))))
    with hSdef
  have hS : S ⊆ cycles κ E := Finset.filter_subset _ _
  have hclosed : ∀ c ∈ cycles κ E, (∀ j ∈ Finset.Ico 1 (m - 1),
      (c p, c (p + (j : ZMod m)), c (p + ((j + 1 : ℕ) : ZMod m))) ∈ fanTriples S p j) →
        c ∈ S := by
    intro c hc hall
    refine Finset.mem_filter.mpr ⟨hc, fun j hj => ?_⟩
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (hall j hj)
    rw [← heq]
    exact (Finset.mem_filter.mp hs).2 j hj
  exact ⟨fanVal (fanTriples S p) m, valid_fanVal hm (fun j => pos_fanTriples hE hS p j),
    exp_fanVal hm hE hS p hclosed, size_fanVal_le _ hm⟩

end Fan

end CutValue

end BaseMonoidLattice
