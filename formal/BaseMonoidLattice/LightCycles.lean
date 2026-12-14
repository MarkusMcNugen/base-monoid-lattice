/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThinCycles
public import BaseMonoidLattice.Reverse

/-!
# Cycles without a heavy fat end

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. Call a value heavy when its degree is at least `T`. A tuple has no heavy fat end
when neither of its ends is a heavy value at which it is fat (`lightT`). A light value has fewer
than `T` tuples out of it, and a heavy value at most one tuple per chain that is thin at it
(Lemma C), so once `w ≤ T` each value has at most `T` such tuples out of it
(`card_out_light_le`), and the cycles all of whose tuples have no heavy fat end have a value of
size at most `3 N T^⌈(k-2)/2⌉` (`light_valueSize_le`): with `T = 4 w`, `3 N (4 w)^⌈(k-2)/2⌉`.
These are the cycles a cut at every heavy fat end leaves whole. A piece between two such cuts
leaves its first value by any tuple and then runs through tuples with no heavy fat end; paths of
one tuple of `S` and then `L` of a set with at most `w` tuples out of each value number at most
`w^L |S|` (`ThinCycles.pathsVia`, `card_pathsVia_le`), so the pieces of `L + 1` tuples number at
most `T^L N` (`card_pieces_le`). One side suffices: tuples leaving their first value light or thin
there number at most `T` out of each value (`lightOutT`, `card_out_lightOut_le`), so the cycles
whose heavy fat ends are all fat on the way in only, or on the way out only, keep the same bound
(`lightOut_valueSize_le`, `lightIn_valueSize_le`); a cycle outside both has a heavy fat end on the
way in and another on the way out.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ThinCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The paths of `L + 1` tuples whose first tuple lies in `S` and whose other `L` lie in `T`. -/
def pathsVia (S T : Finset (V × V)) (L : ℕ) : Finset (Fin (L + 2) → V) :=
  Finset.univ.filter (fun p => (p 0, p 1) ∈ S ∧ ∀ i : Fin L, (p i.succ.castSucc, p i.succ.succ) ∈ T)

lemma mem_pathsVia {S T : Finset (V × V)} {L : ℕ} {p : Fin (L + 2) → V} :
    p ∈ pathsVia S T L ↔
      (p 0, p 1) ∈ S ∧ ∀ i : Fin L, (p i.succ.castSucc, p i.succ.succ) ∈ T := by
  simp [pathsVia]

lemma card_pathsVia_zero_le (S T : Finset (V × V)) : (pathsVia S T 0).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (fun p => (p 0, p 1))
  · intro p hp
    exact (mem_pathsVia.mp (Finset.mem_coe.mp hp)).1
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    funext i
    fin_cases i
    · exact hpq.1
    · exact hpq.2

/-- A path of one tuple of `S` then `L + 1` of `T` is one of `S` then `L` of `T`, and one more
tuple of `T` out of its last value. -/
lemma card_pathsVia_succ_le (S T : Finset (V × V)) {w : ℕ}
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) (L : ℕ) :
    (pathsVia S T (L + 1)).card ≤ w * (pathsVia S T L).card := by
  have himg : (pathsVia S T (L + 1)).image dropLast ⊆ pathsVia S T L := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h0, hrest⟩ := mem_pathsVia.mp hq
    refine mem_pathsVia.mpr ⟨h0, fun i => ?_⟩
    have h := hrest i.castSucc
    have e1 : ((i.castSucc).succ.castSucc : Fin (L + 3)) = (i.succ.castSucc).castSucc :=
      Fin.ext (by simp)
    have e2 : ((i.castSucc).succ.succ : Fin (L + 3)) = (i.succ.succ).castSucc :=
      Fin.ext (by simp)
    rw [e1, e2] at h
    exact h
  calc (pathsVia S T (L + 1)).card
      ≤ w * ((pathsVia S T (L + 1)).image dropLast).card := by
        apply Finset.card_le_mul_card_image
        intro p _
        calc ((pathsVia S T (L + 1)).filter (fun q => dropLast q = p)).card
            ≤ (T.filter (fun e => e.1 = p (Fin.last (L + 1)))).card := by
              apply Finset.card_le_card_of_injOn
                (fun q => (p (Fin.last (L + 1)), q (Fin.last (L + 2))))
              · intro q hq
                have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
                apply Finset.mem_coe.mpr
                rw [Finset.mem_filter]
                refine ⟨?_, rfl⟩
                have h := (mem_pathsVia.mp hq'.1).2 (Fin.last L)
                have e1 : ((Fin.last L).succ.castSucc : Fin (L + 3)) =
                    (Fin.last (L + 1)).castSucc := Fin.ext (by simp)
                have e2 : ((Fin.last L).succ.succ : Fin (L + 3)) = Fin.last (L + 2) :=
                  Fin.ext (by simp)
                rw [e1, e2] at h
                rw [← hq'.2]
                exact h
              · intro q1 hq1 q2 hq2 h12
                have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
                have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
                have hl : q1 (Fin.last (L + 2)) = q2 (Fin.last (L + 2)) := (Prod.mk.inj h12).2
                funext i
                rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
                · have h1 := congrFun e1 j
                  have h2 := congrFun e2 j
                  unfold dropLast at h1 h2
                  rw [h1, h2]
                · exact hl
          _ ≤ w := hdeg _
    _ ≤ w * (pathsVia S T L).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- With at most `w` tuples of `T` out of each value, the paths of one tuple of `S` and then `L`
tuples of `T` number at most `w^L |S|`. -/
theorem card_pathsVia_le (S T : Finset (V × V)) {w : ℕ}
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) :
    ∀ L : ℕ, (pathsVia S T L).card ≤ w ^ L * S.card
  | 0 => by simpa using card_pathsVia_zero_le S T
  | L + 1 => by
    calc (pathsVia S T (L + 1)).card ≤ w * (pathsVia S T L).card :=
          card_pathsVia_succ_le S T hdeg L
      _ ≤ w * (w ^ L * S.card) := Nat.mul_le_mul_left _ (card_pathsVia_le S T hdeg L)
      _ = w ^ (L + 1) * S.card := by ring

end ThinCycles

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

open Classical in
/-- The tuples with no heavy fat end: at each end the value has degree below `T` or the tuple is
thin there. -/
noncomputable def lightT (T : ℕ) : Finset (V × V) :=
  G.E.filter (fun e => (G.deg e.1 < T ∨ ¬ G.FatOut e) ∧ (G.deg e.2 < T ∨ ¬ G.FatIn e))

lemma lightT_subset (T : ℕ) : G.lightT T ⊆ G.E := by
  classical
  unfold lightT
  exact Finset.filter_subset _ _

lemma mem_lightT {T : ℕ} {e : V × V} :
    e ∈ G.lightT T ↔
      e ∈ G.E ∧ (G.deg e.1 < T ∨ ¬ G.FatOut e) ∧ (G.deg e.2 < T ∨ ¬ G.FatIn e) := by
  classical
  unfold lightT
  rw [Finset.mem_filter]

/-- Each value has at most `T` tuples with no heavy fat end going out, once `w ≤ T`. -/
lemma card_out_light_le (T : ℕ) (hwT : w ≤ T) (x : V) :
    ((G.lightT T).filter (fun e => e.1 = x)).card ≤ T := by
  classical
  by_cases hx : G.deg x < T
  · calc ((G.lightT T).filter (fun e => e.1 = x)).card
        ≤ (G.E.filter (fun e => e.1 = x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (G.lightT_subset T))
      _ = G.outdeg x := rfl
      _ ≤ G.deg x := Nat.le_add_right _ _
      _ ≤ T := hx.le
  · have hheavy : T ≤ G.deg x := not_lt.mp hx
    set L := (G.lightT T).filter (fun e => e.1 = x) with hL
    have hLE : L ⊆ G.E := fun e he => G.lightT_subset T (Finset.mem_filter.mp he).1
    have key := G.lemmaC_out L hLE x (by
      intro e he hfat
      have he' := Finset.mem_filter.mp he
      obtain ⟨_, hout, hin⟩ := G.mem_lightT.mp he'.1
      rcases hfat with ⟨h1, hfo⟩ | ⟨h2, hfi⟩
      · rcases hout with h | h
        · rw [h1] at h
          exact absurd hheavy (not_le.mpr h)
        · exact h hfo
      · rcases hin with h | h
        · rw [h2] at h
          exact absurd hheavy (not_le.mpr h)
        · exact h hfi)
    rw [Finset.filter_true_of_mem (fun e he => (Finset.mem_filter.mp he).2)] at key
    exact key.trans hwT

/-- The cycles of `k ≥ 2` tuples with no heavy fat end, split at the middle and keyed by their
first value and split value: a value of size at most `3 N T^⌈(k-2)/2⌉`, `N` the tuples. -/
theorem light_valueSize_le [Fintype V] (T : ℕ) (hT : 0 < T) (hwT : w ≤ T) (k : ℕ)
    (hk : 2 ≤ k) :
    ThinCycles.valueSize (G.lightT T) (k / 2) (k - k / 2) ≤
      3 * T ^ (k - k / 2 - 1) * G.E.card :=
  (ThinCycles.valueSize_half_le (G.lightT T) hT (G.card_out_light_le T hwT) k hk).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (G.lightT_subset T)))

open Classical in
/-- The tuples whose first value is light or which are thin there. -/
noncomputable def lightOutT (T : ℕ) : Finset (V × V) :=
  G.E.filter (fun e => G.deg e.1 < T ∨ ¬ G.FatOut e)

lemma lightOutT_subset (T : ℕ) : G.lightOutT T ⊆ G.E := by
  classical
  unfold lightOutT
  exact Finset.filter_subset _ _

lemma mem_lightOutT {T : ℕ} {e : V × V} :
    e ∈ G.lightOutT T ↔ e ∈ G.E ∧ (G.deg e.1 < T ∨ ¬ G.FatOut e) := by
  classical
  unfold lightOutT
  rw [Finset.mem_filter]

/-- Each value has at most `T` tuples out of it that leave it light or thin, once `w ≤ T`. -/
lemma card_out_lightOut_le (T : ℕ) (hwT : w ≤ T) (x : V) :
    ((G.lightOutT T).filter (fun e => e.1 = x)).card ≤ T := by
  classical
  by_cases hx : G.deg x < T
  · calc ((G.lightOutT T).filter (fun e => e.1 = x)).card
        ≤ (G.E.filter (fun e => e.1 = x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (G.lightOutT_subset T))
      _ = G.outdeg x := rfl
      _ ≤ G.deg x := Nat.le_add_right _ _
      _ ≤ T := hx.le
  · have hheavy : T ≤ G.deg x := not_lt.mp hx
    calc ((G.lightOutT T).filter (fun e => e.1 = x)).card
        ≤ (Finset.univ : Finset (Fin w)).card := by
          apply Finset.card_le_card_of_injOn G.chainOf (fun _ _ => Finset.mem_univ _)
          intro a ha b hb hab
          have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          obtain ⟨_, hao⟩ := G.mem_lightOutT.mp ha'.1
          obtain ⟨hbE, _⟩ := G.mem_lightOutT.mp hb'.1
          have hthin : ¬ G.FatOut a := by
            rcases hao with h | h
            · rw [ha'.2] at h
              exact absurd hheavy (not_le.mpr h)
            · exact h
          by_contra hne
          apply hthin
          refine ⟨b, hbE, hb'.2.trans ha'.2.symm, ?_, hab.symm⟩
          intro h2
          exact hne (Prod.ext (ha'.2.trans hb'.2.symm) h2.symm)
      _ = w := by simp
      _ ≤ T := hwT

/-- The cycles of `k ≥ 2` tuples each leaving its first value light or thin there (every heavy fat
end of such a cycle is fat on the way in only): a value of size at most `3 N T^⌈(k-2)/2⌉`. -/
theorem lightOut_valueSize_le [Fintype V] (T : ℕ) (hT : 0 < T) (hwT : w ≤ T) (k : ℕ)
    (hk : 2 ≤ k) :
    ThinCycles.valueSize (G.lightOutT T) (k / 2) (k - k / 2) ≤
      3 * T ^ (k - k / 2 - 1) * G.E.card :=
  (ThinCycles.valueSize_half_le (G.lightOutT T) hT (G.card_out_lightOut_le T hwT) k hk).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (G.lightOutT_subset T)))

/-- Read on the reversed relations: the cycles of `k ≥ 2` tuples each entering its second value
light or thin there (every heavy fat end is fat on the way out only) have a value of size at most
`3 N T^⌈(k-2)/2⌉`. -/
theorem lightIn_valueSize_le [Fintype V] (T : ℕ) (hT : 0 < T) (hwT : w ≤ T) (k : ℕ)
    (hk : 2 ≤ k) :
    ThinCycles.valueSize (G.reverse.lightOutT T) (k / 2) (k - k / 2) ≤
      3 * T ^ (k - k / 2 - 1) * G.E.card := by
  have h := G.reverse.lightOut_valueSize_le T hT hwT k hk
  rwa [G.reverse_E_card] at h

/-- A piece between two cuts leaves its first value by any tuple and continues by tuples with no
heavy fat end: such paths of one tuple and then `L` more number at most `T^L N`. -/
theorem card_pieces_le [Fintype V] (T : ℕ) (hwT : w ≤ T) (L : ℕ) :
    (ThinCycles.pathsVia G.E (G.lightT T) L).card ≤ T ^ L * G.E.card :=
  ThinCycles.card_pathsVia_le G.E (G.lightT T) (G.card_out_light_le T hwT) L

end ChainGraph

end BaseMonoidLattice
