/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SharedReadings

/-!
# With only a clock shared, the kernels form an exact Boolean cube

`docs/MULTI_BASE_LATTICE.md`, "Geometry of tracks": with only a clock shared, the kernels of the
projections onto sets of tracks form an exact Boolean k-cube, meet the union of the sets and join
their intersection; each vertex carries that subsystem's whole lattice, each face is a subsystem,
and a new track doubles the cube and leaves every measured face valid.

The clock is a letter `t`, and every other letter lies in at most one track. The vertex of a set
`S` of tracks is the kernel `K S` of the projection onto the clock and the tracks of `S`
(`vertexHom`, `K`, `K_rel`); when every track carries the clock and `S` is not empty it is just
the kernel of the projection onto the tracks of `S` (`K_of_nonempty`). The vertex of the empty set
is the clock's kernel: two disjoint sets of tracks keep the tick count in common, so their kernels
join to it, not to the whole relation. Meet is union (`K_union`) and join is intersection
(`K_inter`, by merging the letters of `S`'s tracks from one word with the rest from the other,
`SharedReadings.merge`, which agree since they share only the clock). With a letter of its own on
every track the vertices are distinct and ordered against inclusion (`K_le_iff`, `K_injective`).
Each vertex carries the subsystem's base, embedded in the clock and its tracks (`vertex_base`),
with its whole lattice the filter above it (`vertex_lattice`); the face below a vertex lies in that
lattice (`face_le`). A new track doubles the vertices (`card_double`) and keeps every old vertex
(`new_track`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace ClockCube

open SharedReadings

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] (A : ι → Finset α) (t : α)

/-- The projection onto the clock and onto each track of `S`. -/
def vertexHom (S : Finset ι) : FreeMonoid α →* FreeMonoid α × (S → FreeMonoid α) :=
  (filterHom {t}).prod (MonoidHom.pi fun i : S => filterHom (A i))

/-- The vertex of `S`: words with the same ticks and the same projection onto each track of `S`. -/
def K (S : Finset ι) : Con (FreeMonoid α) := Con.ker (vertexHom A t S)

omit [DecidableEq ι] in
lemma filterHom_eq_iff (B : Finset α) (x y : FreeMonoid α) :
    filterHom B x = filterHom B y ↔ x.toList.filter (· ∈ B) = y.toList.filter (· ∈ B) := by
  rw [← Con.ker_rel]
  exact ker_rel_iff B x y

omit [DecidableEq ι] in
theorem K_rel (S : Finset ι) (x y : FreeMonoid α) :
    K A t S x y ↔ x.toList.filter (· ∈ ({t} : Finset α)) = y.toList.filter (· ∈ ({t} : Finset α)) ∧
      ∀ i ∈ S, x.toList.filter (· ∈ A i) = y.toList.filter (· ∈ A i) := by
  rw [K, Con.ker_rel, vertexHom, MonoidHom.prod_apply, MonoidHom.prod_apply, Prod.ext_iff,
    filterHom_eq_iff, funext_iff]
  simp only [MonoidHom.pi_apply, filterHom_eq_iff, Subtype.forall]

omit [DecidableEq ι] in
lemma filter_sub (l : List α) {B C : Finset α} (h : C ⊆ B) :
    (l.filter (· ∈ B)).filter (· ∈ C) = l.filter (· ∈ C) := by
  rw [List.filter_filter]
  congr 1
  funext a
  by_cases hc : a ∈ C
  · simp [hc, h hc]
  · simp [hc]

omit [DecidableEq ι] in
/-- When every track carries the clock, a nonempty set's vertex is the kernel of the projection
onto its tracks. -/
theorem K_of_nonempty (ht : ∀ i, t ∈ A i) {S : Finset ι} (hS : S.Nonempty)
    (x y : FreeMonoid α) :
    K A t S x y ↔ ∀ i ∈ S, x.toList.filter (· ∈ A i) = y.toList.filter (· ∈ A i) := by
  rw [K_rel]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨i, hi⟩ := hS
  have hsub : ({t} : Finset α) ⊆ A i := by simp [ht i]
  rw [← filter_sub x.toList hsub, ← filter_sub y.toList hsub, h i hi]

/-- Meet is union. -/
theorem K_union (S T : Finset ι) : K A t (S ∪ T) = K A t S ⊓ K A t T := by
  apply Con.ext
  intro x y
  rw [Con.inf_iff_and, K_rel, K_rel, K_rel]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, fun i hi => h i (Or.inl hi)⟩, ⟨h0, fun i hi => h i (Or.inr hi)⟩⟩
  · rintro ⟨⟨h0, h1⟩, ⟨-, h2⟩⟩
    exact ⟨h0, fun i hi => hi.elim (h1 i) (h2 i)⟩

omit [DecidableEq ι] in
/-- The vertices are ordered against inclusion. -/
theorem K_anti {S T : Finset ι} (h : S ⊆ T) : K A t T ≤ K A t S := by
  intro x y hxy
  rw [K_rel] at hxy ⊢
  exact ⟨hxy.1, fun i hi => hxy.2 i (h hi)⟩

/-- Join is intersection: two words agreeing on the clock and on the tracks of `S ∩ T` are joined
through a third with the first's tracks of `S` and the second's tracks of `T`. -/
theorem K_inter (hpriv : ∀ a, a ≠ t → ∀ i j, a ∈ A i → a ∈ A j → i = j) (S T : Finset ι) :
    K A t (S ∩ T) = K A t S ⊔ K A t T := by
  apply le_antisymm
  · intro x y hxy
    rw [K_rel] at hxy
    obtain ⟨hclock, htr⟩ := hxy
    set A₁ : Finset α := S.biUnion A ∪ {t} with hA₁
    set A₂ : Finset α := (T \ S).biUnion A ∪ {t} with hA₂
    have hint : ∀ a, a ∈ A₁ → a ∈ A₂ → a = t := by
      intro a h1 h2
      by_contra hne
      simp only [hA₁, hA₂, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.mem_sdiff] at h1 h2
      rcases h1 with ⟨i, hi, hai⟩ | h1
      · rcases h2 with ⟨j, ⟨-, hjS⟩, haj⟩ | h2
        · exact hjS (hpriv a hne i j hai haj ▸ hi)
        · exact hne h2
      · exact hne h1
    have hboth : ∀ l : List α, l.filter (fun a => decide (a ∈ A₁) && decide (a ∈ A₂)) =
        l.filter (· ∈ ({t} : Finset α)) := by
      intro l
      congr 1
      funext a
      by_cases ha : a = t
      · subst ha
        simp [hA₁, hA₂]
      · have hn : ¬ (a ∈ A₁ ∧ a ∈ A₂) := fun h => ha (hint a h.1 h.2)
        simp only [Finset.mem_singleton, ha, decide_false, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        tauto
    have hboth' : ∀ l : List α, l.filter (fun a => decide (a ∈ A₂) && decide (a ∈ A₁)) =
        l.filter (· ∈ ({t} : Finset α)) := by
      intro l
      rw [← hboth l]
      congr 1
      funext a
      exact Bool.and_comm _ _
    have hs : (x.toList.filter (· ∈ A₁)).filter (· ∈ A₂) =
        (y.toList.filter (· ∈ A₂)).filter (· ∈ A₁) := by
      rw [List.filter_filter, List.filter_filter, hboth, hboth', hclock]
    obtain ⟨w, hw1, hw2⟩ := merge A₁ A₂ _ (x.toList.filter (· ∈ A₁))
      (y.toList.filter (· ∈ A₂)) le_rfl (fun a ha => by simpa using (List.mem_filter.mp ha).2)
      (fun a ha => by simpa using (List.mem_filter.mp ha).2) hs
    have ht₁ : ({t} : Finset α) ⊆ A₁ := by simp [hA₁]
    have ht₂ : ({t} : Finset α) ⊆ A₂ := by simp [hA₂]
    have hS₁ : ∀ i ∈ S, A i ⊆ A₁ := fun i hi a ha => by
      simp only [hA₁, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl ⟨i, hi, ha⟩
    have hT₂ : ∀ i ∈ T, i ∉ S → A i ⊆ A₂ := fun i hi hiS a ha => by
      simp only [hA₂, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
      exact Or.inl ⟨i, ⟨hi, hiS⟩, ha⟩
    have hwS : ∀ i ∈ S, w.filter (· ∈ A i) = x.toList.filter (· ∈ A i) := fun i hi => by
      rw [← filter_sub w (hS₁ i hi), hw1, filter_sub _ (hS₁ i hi)]
    have h1 : K A t S x (FreeMonoid.ofList w) := by
      rw [K_rel, FreeMonoid.toList_ofList]
      refine ⟨?_, fun i hi => (hwS i hi).symm⟩
      rw [← filter_sub w ht₁, hw1, filter_sub _ ht₁]
    have h2 : K A t T (FreeMonoid.ofList w) y := by
      rw [K_rel, FreeMonoid.toList_ofList]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [← filter_sub w ht₂, hw2, filter_sub _ ht₂]
      · by_cases hiS : i ∈ S
        · rw [hwS i hiS, htr i (Finset.mem_inter.mpr ⟨hiS, hi⟩)]
        · rw [← filter_sub w (hT₂ i hi hiS), hw2, filter_sub _ (hT₂ i hi hiS)]
    exact (K A t S ⊔ K A t T).trans (le_sup_left (a := K A t S) (b := K A t T) h1)
      (le_sup_right (a := K A t S) (b := K A t T) h2)
  · exact sup_le (K_anti A t Finset.inter_subset_left) (K_anti A t Finset.inter_subset_right)

omit [DecidableEq ι] in
/-- With a letter of its own on every track, the vertices are ordered exactly against
inclusion ... -/
theorem K_le_iff (hpriv : ∀ a, a ≠ t → ∀ i j, a ∈ A i → a ∈ A j → i = j)
    (hp : ∀ i, ∃ p ∈ A i, p ≠ t) {S T : Finset ι} : K A t T ≤ K A t S ↔ S ⊆ T := by
  refine ⟨fun h i hiS => ?_, K_anti A t⟩
  by_contra hiT
  obtain ⟨p, hpi, hpt⟩ := hp i
  have h1 : K A t T (FreeMonoid.of p) 1 := by
    rw [K_rel]
    refine ⟨by simp [hpt], fun j hj => ?_⟩
    have hpj : p ∉ A j := fun hpj => hiT (hpriv p hpt i j hpi hpj ▸ hj)
    simp [hpj]
  have h2 := (K_rel A t S _ _).mp (h h1)
  have := h2.2 i hiS
  simp [hpi] at this

omit [DecidableEq ι] in
/-- ... so they are distinct: an exact cube. -/
theorem K_injective (hpriv : ∀ a, a ≠ t → ∀ i j, a ∈ A i → a ∈ A j → i = j)
    (hp : ∀ i, ∃ p ∈ A i, p ≠ t) : Function.Injective (K A t) := fun _ _ h =>
  le_antisymm ((K_le_iff A t hpriv hp).mp h.ge) ((K_le_iff A t hpriv hp).mp h.le)

omit [DecidableEq ι] in
/-- The subsystem's base: words up to the clock and the tracks of `S`, embedded in them. -/
noncomputable def vertex_base (S : Finset ι) :
    (K A t S).Quotient ≃* MonoidHom.mrange (vertexHom A t S) :=
  Con.quotientKerEquivRange (vertexHom A t S)

omit [DecidableEq ι] in
/-- Each vertex carries the subsystem's whole lattice: the filter above it. -/
noncomputable def vertex_lattice (S : Finset ι) :
    {d : Con (FreeMonoid α) // K A t S ≤ d} ≃o Con (K A t S).Quotient :=
  Con.correspondence (c := K A t S)

omit [DecidableEq ι] in
/-- The face below a vertex lies in that vertex's lattice. -/
theorem face_le {U S : Finset ι} (h : U ⊆ S) : K A t S ≤ K A t U := K_anti A t h

omit [DecidableEq α] [DecidableEq ι] in
/-- A new track doubles the vertices ... -/
theorem card_double [Fintype ι] :
    Fintype.card (Finset (Option ι)) = 2 * Fintype.card (Finset ι) := by
  rw [Fintype.card_finset, Fintype.card_finset, Fintype.card_option, pow_succ, mul_comm]

omit [DecidableEq ι] in
/-- ... and keeps every old vertex. -/
theorem new_track (B : Finset α) (S : Finset ι) :
    K (fun o : Option ι => o.elim B A) t (S.map ⟨some, Option.some_injective ι⟩) = K A t S := by
  apply Con.ext
  intro x y
  rw [K_rel, K_rel]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun i hi => h (some i) (Finset.mem_map_of_mem _ hi)⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun o ho => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ho
    exact h i hi

end ClockCube

end BaseMonoidLattice
