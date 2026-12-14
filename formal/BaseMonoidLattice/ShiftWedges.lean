/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ShiftLattice

/-!
# R16: every wedge on a hexagon is low

`docs/MULTI_BASE_LATTICE.md`, R16, on the shift lattice of `ShiftLattice.lean` under its design
cover (the cover `R16Heavy.lean` reads its heavy pairs under). Its only high wedges are its
holders' padding runs (`highAt_holds`), and a padding first step has no out-tuple
(`pad_dead`). So every wedge whose out-tuple leads on has local degree below `T`
(`wedge_low`), for every threshold `T` from `max (s + 3) (2 w + 1) 4`, and every wedge on a
hexagon is low (`hexagon_wedges_low`), at the checker's `4 W` for the cover's `W = w + 1` chains
whenever `s ≤ 4 w + 1` (`hexagon_wedges_low_4W`), the doc's `s = 3 w - 3` among them.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace ShiftLattice

variable {w n s : ℕ}

/-- A holder's padding first steps have no out-tuple. -/
lemma pad_dead {y z : ℕ} (hy : y % 6 = 1) (hpad : 2 * nb w n ≤ y / 6) :
    (y, z) ∉ (graph w n s).E := by
  intro h
  have hd := SixDomains.decode h
  rw [hy] at hd
  obtain ⟨k, e, c, ⟨⟨hk, he⟩, hc⟩, ht⟩ := mem_rel1.mp hd.1
  simp only [Prod.mk.injEq] at ht
  omega

/-- Every wedge whose out-tuple leads on has local degree below `T`: at a holder its out-tuple
is a block's first step, in a chain below `w`, and elsewhere every wedge is low. -/
theorem wedge_low {T : ℕ} (hT1 : s + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT3 : 4 ≤ T) {u x y z : ℕ}
    (h2 : (x, y) ∈ (graph w n s).E) (h3 : (y, z) ∈ (graph w n s).E) :
    (graph w n s).localDeg x ((graph w n s).chainOf (u, x)) ((graph w n s).chainOf (x, y)) <
      T := by
  by_cases hx : x % 6 = 0
  · have hd := SixDomains.decode h2
    rw [hx] at hd
    obtain ⟨hr, hy⟩ := hd
    rcases mem_rel0.mp hr with ⟨i, b, e, ⟨⟨hi, hb⟩, he⟩, ht⟩ | ⟨i, p, ⟨hi, hp⟩, ht⟩
    · have hch : ((graph w n s).chainOf (x, y)).val < w := by
        change (ch w n s (x % 6) (x / 6, y / 6)).val < w
        rw [hx, ← ht, ch0 hi hb he, fin_val (by omega)]
        exact hb
      have := localDeg_holder_low (n := n) (s := s) hx ((graph w n s).chainOf (u, x)) hch
      omega
    · exfalso
      simp only [Prod.mk.injEq] at ht
      exact pad_dead (by omega) (by omega) h3
  · exact localDeg_low (n := n) (s := s) hx _ _ hT1 hT2 hT3

/-- Every wedge on a hexagon of the shift lattice is low. -/
theorem hexagon_wedges_low {T : ℕ} (hT1 : s + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT3 : 4 ≤ T)
    (x : Fin 6 → ℕ) (hx : ∀ j : Fin 6, (x j, x (j + 1)) ∈ (graph w n s).E) (j : Fin 6) :
    (graph w n s).localDeg (x j) ((graph w n s).chainOf (x (j - 1), x j))
      ((graph w n s).chainOf (x j, x (j + 1))) < T :=
  wedge_low hT1 hT2 hT3 (hx j) (hx (j + 1))

/-- At the checker's threshold `4 W` for the cover's `W = w + 1` chains, every wedge on a
hexagon is low whenever `s ≤ 4 w + 1`. -/
theorem hexagon_wedges_low_4W (hs : s ≤ 4 * w + 1) (x : Fin 6 → ℕ)
    (hx : ∀ j : Fin 6, (x j, x (j + 1)) ∈ (graph w n s).E) (j : Fin 6) :
    (graph w n s).localDeg (x j) ((graph w n s).chainOf (x (j - 1), x j))
      ((graph w n s).chainOf (x j, x (j + 1))) < 4 * (w + 1) :=
  hexagon_wedges_low (by omega) (by omega) (by omega) x hx j

end ShiftLattice

end BaseMonoidLattice
