/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TrackCycles

/-!
# GYO acyclicity and track cycles

`docs/MULTI_BASE_LATTICE.md`, "Geometry of tracks": the hypergraph of shared letters, its GYO
reduction, and a letter shared by all three tracks of a triangle.

A hypergraph is a finite set of edges, each a track's letters (`HCyc` reads a track cycle over its
edges, `hcyc_iff`). GYO reduction drops a letter held by one edge only, an edge inside another, or
an empty edge (`GYOStep`), and a hypergraph is acyclic when it reduces to nothing (`Acyclic`).
Each step keeps every track cycle (`hcyc_step`): a cycle's letter lies in two edges
(`two_edges`), so it is never dropped, an edge inside another hands its pairs to the larger one,
and an empty edge holds no letter. So an acyclic hypergraph has no track cycle
(`acyclic_no_cycle`) and its agreeing tracks always synchronize (`acyclic_global`). The converse
fails: the four three-letter edges on four letters admit no GYO step (`k4_not_acyclic`) yet have
no track cycle (`k4_no_cycle`), so their agreeing tracks always synchronize (`k4_global`). A letter
shared by all three tracks of a triangle keeps the triangle's track cycle (`tri_cycle`): the
hypergraph stays cyclic (`tri_not_acyclic`) and some agreeing input has no synchronization
(`tri_no_global`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace TrackCycles

variable {α : Type*} [DecidableEq α]

/-- A track cycle of a hypergraph, its edges read as tracks. -/
def HCyc (H : Finset (Finset α)) (xs : List α) : Prop :=
  xs.Nodup ∧ 3 ≤ xs.length ∧
    (∀ k (hk : k + 1 < xs.length), ∃ E ∈ H, xs[k] ∈ E ∧ xs[k + 1] ∈ E) ∧
    (∃ E ∈ H, ∃ h : 0 < xs.length, xs[0] ∈ E ∧ xs[xs.length - 1] ∈ E) ∧
    ∀ E ∈ H, ∀ p q (hp : p < xs.length) (hq : q < xs.length), p < q → xs[p] ∈ E → xs[q] ∈ E →
      (q = p + 1 ∨ (p = 0 ∧ q = xs.length - 1)) ∧ ∀ r (hr : r < xs.length), xs[r] ∈ E →
        r = p ∨ r = q

omit [DecidableEq α] in
theorem hcyc_iff (H : Finset (Finset α)) (xs : List α) :
    HCyc H xs ↔ TrackCycle (fun E : H => (E : Finset α)) xs := by
  simp only [HCyc, TrackCycle, Subtype.exists, Subtype.forall, exists_prop]

/-- One GYO step: drop a letter held by one edge only, an edge inside another, or an empty
edge. -/
inductive GYOStep : Finset (Finset α) → Finset (Finset α) → Prop
  | ear {H : Finset (Finset α)} {E : Finset α} {v : α} (hE : E ∈ H) (hv : v ∈ E)
      (honly : ∀ F ∈ H, v ∈ F → F = E) : GYOStep H (insert (E.erase v) (H.erase E))
  | sub {H : Finset (Finset α)} {E F : Finset α} (hE : E ∈ H) (hF : F ∈ H) (hne : E ≠ F)
      (hsub : E ⊆ F) : GYOStep H (H.erase E)
  | empty {H : Finset (Finset α)} (h : ∅ ∈ H) : GYOStep H (H.erase ∅)

/-- Acyclic: GYO reduces the hypergraph to nothing. -/
def Acyclic (H : Finset (Finset α)) : Prop := Relation.ReflTransGen GYOStep H ∅

omit [DecidableEq α] in
/-- A track cycle's letter lies in two edges. -/
theorem two_edges {H : Finset (Finset α)} {xs : List α} (hc : HCyc H xs) (k : ℕ)
    (hk : k < xs.length) : ∃ E ∈ H, ∃ F ∈ H, E ≠ F ∧ xs[k] ∈ E ∧ xs[k] ∈ F := by
  obtain ⟨hnd, hlen, hcons, ⟨E₀, hE₀, h0, hE₀0, hE₀l⟩, honly⟩ := hc
  -- The edges to the previous and the next letter.
  obtain ⟨P, hP, p, hp, hpk, hpP', hkP', hpadj⟩ : ∃ P ∈ H, ∃ p, ∃ hp : p < xs.length, p ≠ k ∧
      xs[p] ∈ P ∧ xs[k] ∈ P ∧ (p + 1 = k ∨ (k = 0 ∧ p = xs.length - 1)) := by
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨E₀, hE₀, xs.length - 1, by omega, by omega, hE₀l, hE₀0, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨P, hP, h1, h2⟩ := hcons (k - 1) (by omega)
      refine ⟨P, hP, k - 1, by omega, by omega, h1, ?_, Or.inl (by omega)⟩
      simpa [show k - 1 + 1 = k by omega] using h2
  obtain ⟨N, hN, n, hn, hnk, hnN', hkN', hnadj⟩ : ∃ N ∈ H, ∃ n, ∃ hn : n < xs.length, n ≠ k ∧
      xs[n] ∈ N ∧ xs[k] ∈ N ∧ (k + 1 = n ∨ (n = 0 ∧ k = xs.length - 1)) := by
    by_cases hkl : k = xs.length - 1
    · subst hkl
      exact ⟨E₀, hE₀, 0, h0, by omega, hE₀0, hE₀l, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨N, hN, h1, h2⟩ := hcons k (by omega)
      exact ⟨N, hN, k + 1, by omega, by omega, h2, h1, Or.inl rfl⟩
  refine ⟨P, hP, N, hN, fun hPN => ?_, hkP', hkN'⟩
  subst hPN
  have hpn : p ≠ n := by omega
  -- Three letters of the cycle in one edge.
  rcases lt_or_gt_of_ne hpk with h1 | h1
  · rcases lt_or_gt_of_ne hnk with h2 | h2
    · rcases lt_or_gt_of_ne hpn with h3 | h3
      · have := (honly P hP p k hp hk h1 hpP' hkP').2 n hn hnN'
        omega
      · have := (honly P hP n k hn hk h2 hnN' hkP').2 p hp hpP'
        omega
    · have := (honly P hP p k hp hk h1 hpP' hkP').2 n hn hnN'
      omega
  · rcases lt_or_gt_of_ne hnk with h2 | h2
    · have := (honly P hP n k hn hk h2 hnN' hkP').2 p hp hpP'
      omega
    · rcases lt_or_gt_of_ne hpn with h3 | h3
      · have := (honly P hP k p hk hp h1 hkP' hpP').2 n hn hnN'
        omega
      · have := (honly P hP k n hk hn h2 hkP' hnN').2 p hp hpP'
        omega

/-- Every GYO step keeps every track cycle. -/
theorem hcyc_step {H H' : Finset (Finset α)} (h : GYOStep H H') {xs : List α}
    (hc : HCyc H xs) : HCyc H' xs := by
  obtain ⟨hnd, hlen, hcons, ⟨E₀, hE₀, h0, hE₀0, hE₀l⟩, honly⟩ := id hc
  cases h with
  | @ear E v hE hv hone =>
    have hvx : ∀ k (hk : k < xs.length), xs[k] ≠ v := by
      intro k hk hkv
      obtain ⟨F₁, hF₁, F₂, hF₂, hne, h₁, h₂⟩ := two_edges hc k hk
      rw [hkv] at h₁ h₂
      exact hne ((hone F₁ hF₁ h₁).trans (hone F₂ hF₂ h₂).symm)
    have hmove : ∀ F ∈ H, ∀ a b : α, a ≠ v → b ≠ v → a ∈ F → b ∈ F →
        ∃ G ∈ insert (E.erase v) (H.erase E), a ∈ G ∧ b ∈ G := by
      intro F hF a b ha hb haF hbF
      by_cases hFE : F = E
      · subst hFE
        exact ⟨F.erase v, Finset.mem_insert_self _ _, Finset.mem_erase.mpr ⟨ha, haF⟩,
          Finset.mem_erase.mpr ⟨hb, hbF⟩⟩
      · exact ⟨F, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hFE, hF⟩), haF, hbF⟩
    refine ⟨hnd, hlen, fun k hk => ?_, ?_, fun G hG p q hp hq hpq hpG hqG => ?_⟩
    · obtain ⟨F, hF, h1, h2⟩ := hcons k hk
      exact hmove F hF _ _ (hvx k (by omega)) (hvx (k + 1) hk) h1 h2
    · obtain ⟨G, hG, h1, h2⟩ := hmove E₀ hE₀ _ _ (hvx 0 h0) (hvx _ (by omega)) hE₀0 hE₀l
      exact ⟨G, hG, h0, h1, h2⟩
    · rcases Finset.mem_insert.mp hG with rfl | hG'
      · have hpE := (Finset.mem_erase.mp hpG).2
        have hqE := (Finset.mem_erase.mp hqG).2
        refine ⟨(honly E hE p q hp hq hpq hpE hqE).1, fun r hr hrG => ?_⟩
        exact (honly E hE p q hp hq hpq hpE hqE).2 r hr (Finset.mem_erase.mp hrG).2
      · exact honly G (Finset.mem_of_mem_erase hG') p q hp hq hpq hpG hqG
  | @sub E F hE hF hne hsub =>
    have hmove : ∀ G ∈ H, ∀ a b : α, a ∈ G → b ∈ G → ∃ G' ∈ H.erase E, a ∈ G' ∧ b ∈ G' := by
      intro G hG a b ha hb
      by_cases hGE : G = E
      · subst hGE
        exact ⟨F, Finset.mem_erase.mpr ⟨Ne.symm hne, hF⟩, hsub ha, hsub hb⟩
      · exact ⟨G, Finset.mem_erase.mpr ⟨hGE, hG⟩, ha, hb⟩
    refine ⟨hnd, hlen, fun k hk => ?_, ?_, fun G hG => honly G (Finset.mem_of_mem_erase hG)⟩
    · obtain ⟨G, hG, h1, h2⟩ := hcons k hk
      exact hmove G hG _ _ h1 h2
    · obtain ⟨G, hG, h1, h2⟩ := hmove E₀ hE₀ _ _ hE₀0 hE₀l
      exact ⟨G, hG, h0, h1, h2⟩
  | empty hemp =>
    have hmove : ∀ G ∈ H, ∀ a : α, a ∈ G → G ∈ H.erase ∅ := by
      intro G hG a ha
      refine Finset.mem_erase.mpr ⟨fun h => ?_, hG⟩
      rw [h] at ha
      simp at ha
    refine ⟨hnd, hlen, fun k hk => ?_, ?_, fun G hG => honly G (Finset.mem_of_mem_erase hG)⟩
    · obtain ⟨G, hG, h1, h2⟩ := hcons k hk
      exact ⟨G, hmove G hG _ h1, h1, h2⟩
    · exact ⟨E₀, hmove E₀ hE₀ _ hE₀0, h0, hE₀0, hE₀l⟩

/-- An acyclic hypergraph has no track cycle. -/
theorem acyclic_no_cycle {H : Finset (Finset α)} (h : Acyclic H) : ∀ xs, ¬ HCyc H xs := by
  unfold Acyclic at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro xs hc
    obtain ⟨-, hlen, hcons, -, -⟩ := hc
    obtain ⟨E, hE, -, -⟩ := hcons 0 (by omega)
    simp at hE
  | head hstep _ ih =>
    intro xs hc
    exact ih xs (hcyc_step hstep hc)

/-- So the agreeing tracks of an acyclic hypergraph always synchronize. -/
theorem acyclic_global {H : Finset (Finset α)} (h : Acyclic H) (w : H → List α)
    (hov : Over (fun E : H => (E : Finset α)) w) (hag : Agree (fun E : H => (E : Finset α)) w) :
    Global (fun E : H => (E : Finset α)) w :=
  (agree_global_iff (A := fun E : H => (E : Finset α))).mpr
    (fun xs hc => acyclic_no_cycle h xs ((hcyc_iff H xs).mpr hc)) w hov hag

/-- The four three-letter edges on four letters. -/
def K4 : Finset (Finset (Fin 4)) := {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}}

/-- No GYO step applies to them, so they are not acyclic. -/
theorem k4_not_acyclic : ¬ Acyclic K4 := by
  intro h
  unfold Acyclic at h
  rcases Relation.ReflTransGen.cases_head h with h0 | ⟨H₁, hstep, -⟩
  · exact absurd h0 (by decide)
  · cases hstep with
    | @ear E v hE hv hone =>
      have key : ∀ E ∈ K4, ∀ v ∈ E, ∃ F ∈ K4, v ∈ F ∧ F ≠ E := by decide
      obtain ⟨F, hF, hvF, hFE⟩ := key E hE v hv
      exact hFE (hone F hF hvF)
    | @sub E F hE hF hne hsub =>
      have key : ∀ E ∈ K4, ∀ F ∈ K4, E ≠ F → ¬ E ⊆ F := by decide
      exact key E hE F hF hne hsub
    | empty hemp => exact absurd hemp (by decide)

/-- Yet they have no track cycle: any three letters lie in one edge. -/
theorem k4_no_cycle : ∀ xs, ¬ HCyc K4 xs := by
  intro xs hc
  obtain ⟨hnd, hlen, -, -, honly⟩ := hc
  have h01 : xs[0] ≠ xs[1] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega
  have h02 : xs[0] ≠ xs[2] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega
  have h12 : xs[1] ≠ xs[2] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ E ∈ K4, a ∈ E ∧ b ∈ E ∧ c ∈ E := by
    decide
  obtain ⟨E, hE, ha, hb, hc⟩ := key _ _ _ h01 h02 h12
  have := (honly E hE 0 1 (by omega) (by omega) (by omega) ha hb).2 2 (by omega) hc
  omega

/-- So their agreeing tracks always synchronize, though they are not acyclic. -/
theorem k4_global (w : K4 → List (Fin 4)) (hov : Over (fun E : K4 => (E : Finset (Fin 4))) w)
    (hag : Agree (fun E : K4 => (E : Finset (Fin 4))) w) :
    Global (fun E : K4 => (E : Finset (Fin 4))) w :=
  (agree_global_iff (A := fun E : K4 => (E : Finset (Fin 4)))).mpr
    (fun xs hc => k4_no_cycle xs ((hcyc_iff K4 xs).mpr hc)) w hov hag

/-- A triangle `0 1`, `1 2`, `2 0` with a letter `3` shared by all three tracks. -/
def Tri : Finset (Finset (Fin 4)) := {{0, 1, 3}, {1, 2, 3}, {0, 2, 3}}

/-- The shared letter keeps the triangle's track cycle. -/
theorem tri_cycle : HCyc Tri [0, 1, 2] := by
  have hl : ([0, 1, 2] : List (Fin 4)).length = 3 := rfl
  refine ⟨by decide, by omega, fun k hk => ?_, ⟨{0, 2, 3}, by decide, by omega, by simp,
    by simp⟩, fun E hE p q hp hq hpq hpE hqE => ?_⟩
  · have hk2 : k < 2 := by omega
    interval_cases k
    · exact ⟨{0, 1, 3}, by decide, by simp, by simp⟩
    · exact ⟨{1, 2, 3}, by decide, by simp, by simp⟩
  · have hp3 : p < 3 := by omega
    have hq3 : q < 3 := by omega
    simp only [Tri, Finset.mem_insert, Finset.mem_singleton] at hE
    refine ⟨by omega, fun r hr hrE => ?_⟩
    have hr3 : r < 3 := by omega
    interval_cases p <;> interval_cases q <;> interval_cases r <;>
      rcases hE with rfl | rfl | rfl <;> simp_all

/-- So the hypergraph stays cyclic ... -/
theorem tri_not_acyclic : ¬ Acyclic Tri := fun h => acyclic_no_cycle h _ tri_cycle

/-- ... and some agreeing input of its tracks has no synchronization. -/
theorem tri_no_global : ∃ w : Tri → List (Fin 4), Over (fun E : Tri => (E : Finset (Fin 4))) w ∧
    Agree (fun E : Tri => (E : Finset (Fin 4))) w ∧
      ¬ Global (fun E : Tri => (E : Finset (Fin 4))) w :=
  no_global_of_cycle _ ((hcyc_iff Tri _).mp tri_cycle)

end TrackCycles

end BaseMonoidLattice
