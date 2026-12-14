/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FatThin

/-!
# Two chains meeting at a middle value

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Two chains `C1` of pairs `(a, b)` and `C2` of pairs `(b, s)` meet at their
middle values `b`. A middle's fan-in is its number of partners in `C1` and its fan-out its number
in `C2` (`fanIn`, `fanOut`); a middle with both at least two is a product hub. A value strictly
between two middles that one last value meets has that value as its only partner, so each last
value meets at most two middles of fan-out at least two (`card_hubsInto_le`), and each first value
at most two of fan-in at least two (`card_hubsOf_le`). The pairs `(a, s)` joined through a middle
that is not a product hub form a chain (`compThin`, `isChain_compThin`): through two different
middles they are ordered by the middles, and through one middle one side is a single value. Lemma A
for one chain then bounds the sum of their smaller weights (`sum_min_compThin_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- A middle's partners before it in `C1`. -/
def fanIn (C1 : Finset (α × β)) (b : β) : ℕ := (C1.filter (fun e => e.2 = b)).card

/-- A middle's partners after it in `C2`. -/
def fanOut (C2 : Finset (β × γ)) (b : β) : ℕ := (C2.filter (fun e => e.1 = b)).card

/-- A set with no member strictly between two others has at most two members. -/
lemma card_le_two_of_no_middle {B : Finset β}
    (h : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x < y → y < z → False) : B.card ≤ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hsub : B ⊆ {B.min' hne, B.max' hne} := by
      intro y hy
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact h _ (B.min'_mem hne) y hy _ (B.max'_mem hne)
        (lt_of_le_of_ne (B.min'_le y hy) (Ne.symm hn.1)) (lt_of_le_of_ne (B.le_max' y hy) hn.2)
    calc B.card ≤ ({B.min' hne, B.max' hne} : Finset β).card := Finset.card_le_card hsub
      _ ≤ ({B.max' hne} : Finset β).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]

omit [LinearOrder γ] in
/-- A middle with fan-out at least two has a partner other than any given value. -/
lemma exists_fanOut_ne {C2 : Finset (β × γ)} {b : β} (h : 2 ≤ fanOut C2 b) (s : γ) :
    ∃ s', (b, s') ∈ C2 ∧ s' ≠ s := by
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two h) (b, s)
  obtain ⟨heC, heb⟩ := Finset.mem_filter.mp he
  refine ⟨e.2, ?_, fun h2 => hne (Prod.ext heb h2)⟩
  rw [← heb]
  exact heC

omit [LinearOrder α] in
/-- A middle with fan-in at least two has a partner other than any given value. -/
lemma exists_fanIn_ne {C1 : Finset (α × β)} {b : β} (h : 2 ≤ fanIn C1 b) (a : α) :
    ∃ a', (a', b) ∈ C1 ∧ a' ≠ a := by
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two h) (a, b)
  obtain ⟨heC, heb⟩ := Finset.mem_filter.mp he
  refine ⟨e.1, ?_, fun h1 => hne (Prod.ext h1 heb)⟩
  rw [← heb]
  exact heC

/-- Each last value meets at most two middles of fan-out at least two: one strictly between two
others would have that value as its only partner. -/
theorem card_hubsInto_le {C2 : Finset (β × γ)} (hC : IsChain' C2) (s : γ) :
    ((C2.filter (fun e => e.2 = s ∧ 2 ≤ fanOut C2 e.1)).image Prod.fst).card ≤ 2 := by
  apply card_le_two_of_no_middle
  intro x hx y hy z hz hxy hyz
  obtain ⟨ex, hex, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ey, hey, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨ez, hez, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hexC, hexs, -⟩ := Finset.mem_filter.mp hex
  obtain ⟨-, -, hy2⟩ := Finset.mem_filter.mp hey
  obtain ⟨hezC, hezs, -⟩ := Finset.mem_filter.mp hez
  obtain ⟨s', hs'C, hs's⟩ := exists_fanOut_ne hy2 s
  have h1 : s ≤ s' := by
    rcases hC ex hexC (ey.1, s') hs'C with ⟨_, h⟩ | ⟨h, _⟩
    · rwa [hexs] at h
    · exact absurd h (not_le.mpr hxy)
  have h2 : s' ≤ s := by
    rcases hC (ey.1, s') hs'C ez hezC with ⟨_, h⟩ | ⟨h, _⟩
    · rwa [hezs] at h
    · exact absurd h (not_le.mpr hyz)
  exact hs's (le_antisymm h2 h1)

/-- Each first value meets at most two middles of fan-in at least two: one strictly between two
others would have that value as its only partner. -/
theorem card_hubsOf_le {C1 : Finset (α × β)} (hC : IsChain' C1) (a : α) :
    ((C1.filter (fun e => e.1 = a ∧ 2 ≤ fanIn C1 e.2)).image Prod.snd).card ≤ 2 := by
  apply card_le_two_of_no_middle
  intro x hx y hy z hz hxy hyz
  obtain ⟨ex, hex, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ey, hey, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨ez, hez, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hexC, hexa, -⟩ := Finset.mem_filter.mp hex
  obtain ⟨-, -, hy2⟩ := Finset.mem_filter.mp hey
  obtain ⟨hezC, heza, -⟩ := Finset.mem_filter.mp hez
  obtain ⟨a', ha'C, ha'a⟩ := exists_fanIn_ne hy2 a
  have h1 : a ≤ a' := by
    rcases hC ex hexC (a', ey.2) ha'C with ⟨h, _⟩ | ⟨_, h⟩
    · rwa [hexa] at h
    · exact absurd h (not_le.mpr hxy)
  have h2 : a' ≤ a := by
    rcases hC (a', ey.2) ha'C ez hezC with ⟨h, _⟩ | ⟨_, h⟩
    · rwa [heza] at h
    · exact absurd h (not_le.mpr hyz)
  exact ha'a (le_antisymm h2 h1)

/-- The pairs `(a, s)` joined through a middle `b` that has at most one partner on one side. -/
def compThin (C1 : Finset (α × β)) (C2 : Finset (β × γ)) : Finset (α × γ) :=
  ((C1 ×ˢ C2).filter (fun p => p.1.2 = p.2.1 ∧ (fanIn C1 p.1.2 ≤ 1 ∨ fanOut C2 p.1.2 ≤ 1))).image
    (fun p => (p.1.1, p.2.2))

lemma mem_compThin {C1 : Finset (α × β)} {C2 : Finset (β × γ)} {q : α × γ} :
    q ∈ compThin C1 C2 ↔ ∃ b, (q.1, b) ∈ C1 ∧ (b, q.2) ∈ C2 ∧
      (fanIn C1 b ≤ 1 ∨ fanOut C2 b ≤ 1) := by
  unfold compThin
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpC, hpb, hth⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpC
    refine ⟨p.1.2, h1, ?_, hth⟩
    rw [hpb]
    exact h2
  · rintro ⟨b, h1, h2, hth⟩
    exact ⟨((q.1, b), (b, q.2)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, rfl, hth⟩,
      rfl⟩

omit [LinearOrder α] in
/-- Two partners of a middle with fan-in at most one are equal. -/
lemma eq_of_fanIn_le_one {C1 : Finset (α × β)} {a a' : α} {b : β} (h : fanIn C1 b ≤ 1)
    (ha : (a, b) ∈ C1) (ha' : (a', b) ∈ C1) : a = a' := by
  have := Finset.card_le_one.mp h (a, b) (Finset.mem_filter.mpr ⟨ha, rfl⟩) (a', b)
    (Finset.mem_filter.mpr ⟨ha', rfl⟩)
  exact (Prod.mk.inj this).1

omit [LinearOrder γ] in
/-- Two partners of a middle with fan-out at most one are equal. -/
lemma eq_of_fanOut_le_one {C2 : Finset (β × γ)} {b : β} {s s' : γ} (h : fanOut C2 b ≤ 1)
    (hs : (b, s) ∈ C2) (hs' : (b, s') ∈ C2) : s = s' := by
  have := Finset.card_le_one.mp h (b, s) (Finset.mem_filter.mpr ⟨hs, rfl⟩) (b, s')
    (Finset.mem_filter.mpr ⟨hs', rfl⟩)
  exact (Prod.mk.inj this).2

/-- The pairs joined through middles that are not product hubs form a chain. -/
theorem isChain_compThin {C1 : Finset (α × β)} {C2 : Finset (β × γ)} (hC1 : IsChain' C1)
    (hC2 : IsChain' C2) : IsChain' (compThin C1 C2) := by
  have step : ∀ (a a' : α) (b b' : β) (s s' : γ), (a, b) ∈ C1 → (a', b') ∈ C1 → (b, s) ∈ C2 →
      (b', s') ∈ C2 → b < b' → a ≤ a' ∧ s ≤ s' := by
    intro a a' b b' s s' h1 h1' h2 h2' hbb
    refine ⟨?_, ?_⟩
    · rcases hC1 (a, b) h1 (a', b') h1' with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h (not_le.mpr hbb)
    · rcases hC2 (b, s) h2 (b', s') h2' with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (not_le.mpr hbb)
  intro q hq q' hq'
  obtain ⟨b, h1, h2, hth⟩ := mem_compThin.mp hq
  obtain ⟨b', h1', h2', hth'⟩ := mem_compThin.mp hq'
  rcases lt_trichotomy b b' with hbb | rfl | hbb
  · exact Or.inl (step _ _ _ _ _ _ h1 h1' h2 h2' hbb)
  · rcases hth with hin | hout
    · have ha := eq_of_fanIn_le_one hin h1 h1'
      rcases le_total q.2 q'.2 with h | h
      · exact Or.inl ⟨ha.le, h⟩
      · exact Or.inr ⟨ha.ge, h⟩
    · have hs := eq_of_fanOut_le_one hout h2 h2'
      rcases le_total q.1 q'.1 with h | h
      · exact Or.inl ⟨h, hs.le⟩
      · exact Or.inr ⟨h, hs.ge⟩
  · exact Or.inr (step _ _ _ _ _ _ h1' h1 h2' h2 hbb)

/-- Lemma A over the pairs joined through middles that are not product hubs. -/
theorem sum_min_compThin_le {C1 : Finset (α × β)} {C2 : Finset (β × γ)} (hC1 : IsChain' C1)
    (hC2 : IsChain' C2) (f : α → ℕ) (g : γ → ℕ) :
    ∑ q ∈ compThin C1 C2, min (f q.1) (g q.2) ≤
      ∑ x ∈ (compThin C1 C2).image Prod.fst, f x + ∑ y ∈ (compThin C1 C2).image Prod.snd, g y :=
  chain_sum_min_le (isChain_compThin hC1 hC2) f g

end BaseMonoidLattice
