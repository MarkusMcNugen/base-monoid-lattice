/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SubsetFamily

/-!
# The cross family: R8's count through crossed backward hubs

`docs/MULTI_BASE_LATTICE.md`, O2: the cross family (`multi_base_hexagon_startkey.py cross`) is
R8's subset family with each backward hub feeding only its own chain's closer and, in each block,
chain `c`'s meeting values cut into runs of `r` shifted by `c r / w`, one backward hub per run
(`crossBack`). With runs of `r = 2 w^2` a meeting value's backward hubs change exactly when the
next value is a multiple of `2 w` (`hubs_succ_eq_iff`), the closers stay below the alphas in
degree (`crossBack_narrow`), and the start-keyed count is R8's exact count (`cross_extra_eq`).
With runs of `w` every closer has more in-tuples than an alpha's degree (`alpha_lt_closer`), so
in any order non-increasing in degree the closers come first, no alpha keeps a rest start
(`restStarts_alpha_eq_empty`), and the count is zero (`cross_w_extra_eq`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace SubsetFamily

open SixDomains

/-- The cross family's backward side: in chain `c` a block's meeting values run in runs of `r`
shifted by `c r / w`, each run into one backward hub, which feeds only chain `c`'s closer. -/
def crossBack (w run r : ℕ) : Back w run where
  nb := run / r + 2
  q := fun t c => (t + c * r / w) / r
  G := fun b j => decide (b % w = j)
  q_lt := by
    intro t ht c hc
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      simp
    · have hw : 0 < w := by omega
      have h1 : c * r / w < r := by
        rw [Nat.div_lt_iff_lt_mul hw]
        nlinarith
      have h2 := Nat.div_add_mod' run r
      have h3 := Nat.mod_lt run hr
      rw [Nat.div_lt_iff_lt_mul hr, Nat.add_mul]
      omega
  q_mono := fun _ _ _ _ h _ => Nat.div_le_div_right (by omega)
  reach := fun _ _ _ _ _ hj => ⟨_, hj, by simp [radix_mod hj]⟩

variable {w run : ℕ}

/-- The values below `k w` with remainder `j < w` mod `w`: `k` of them. -/
lemma card_mod {k j : ℕ} (hj : j < w) :
    ((range (k * w)).filter (fun b => decide (b % w = j) = true)).card = k := by
  have h : (range (k * w)).filter (fun b => decide (b % w = j) = true) =
      (range k).image (fun i => i * w + j) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨hb, hbj⟩
      refine ⟨b / w, (Nat.div_lt_iff_lt_mul (by omega)).mpr hb, ?_⟩
      rw [← hbj]
      exact Nat.div_add_mod' b w
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, radix_mod hj⟩
      have : (i + 1) * w ≤ k * w := Nat.mul_le_mul_right _ (by omega)
      nlinarith
  rw [h, Finset.card_image_of_injective _ (fun i i' h => (radix_inj hj hj h).1),
    Finset.card_range]

/-- At the defaults, runs of `2 w^2` in blocks of `2 w^3`, the backward hubs per chain and block
number `w + 2`. -/
lemma crossBack_nb (hw : 0 < w) : (crossBack w (2 * w ^ 3) (2 * w * w)).nb = w + 2 := by
  change 2 * w ^ 3 / (2 * w * w) + 2 = w + 2
  rw [show 2 * w ^ 3 = w * (2 * w * w) by ring, Nat.mul_div_cancel _ (by positivity)]

/-- So each closer takes `w^2 (w + 2)` backward hubs, below the alphas. -/
lemma crossBack_narrow (hw : 0 < w) : Narrow (crossBack w (2 * w ^ 3) (2 * w * w)) := by
  intro j
  rcases lt_or_ge j w with hj | hj
  · have e : (range (w * w * (crossBack w (2 * w ^ 3) (2 * w * w)).nb * w)).filter
        (fun b => (crossBack w (2 * w ^ 3) (2 * w * w)).G b j = true) =
        (range (w * w * (w + 2) * w)).filter (fun b => decide (b % w = j) = true) := by
      rw [crossBack_nb hw]
      rfl
    rw [e, card_mod hj]
    have key : w * w * (w + 2) ≤ w + 2 * w ^ 3 := by
      rcases Nat.lt_or_ge w 2 with h2 | h2
      · interval_cases w
        norm_num
      · have : 2 * (w * w) ≤ w * (w * w) := Nat.mul_le_mul_right _ h2
        have e3 : w ^ 3 = w * (w * w) := by ring
        nlinarith
    exact le_max_of_le_left key
  · have e : (range (w * w * (crossBack w (2 * w ^ 3) (2 * w * w)).nb * w)).filter
        (fun b => (crossBack w (2 * w ^ 3) (2 * w * w)).G b j = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b _ hb
      change decide (b % w = j) = true at hb
      rw [decide_eq_true_eq] at hb
      have := Nat.mod_lt b hw
      omega
    rw [e, Finset.card_empty]
    exact Nat.zero_le _

/-- The cross family's start-keyed count is R8's exact count: with `w ≥ 1` closers and
`m ≥ 2^w - 1` alphas, at the default runs, `|Z| (w 2^(w-1) - 2^w + 1)` with `|Z| = 2 w^5`. -/
theorem cross_extra_eq {m : ℕ} (hw : 0 < w) (hm : 2 ^ w - 1 ≤ m) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph (feeds w) (crossBack w (2 * w ^ 3) (2 * w * w)) m).deg v ≤
        (graph (feeds w) (crossBack w (2 * w ^ 3) (2 * w * w)) m).deg u) :
    (graph (feeds w) (crossBack w (2 * w ^ 3) (2 * w * w)) m).extraDistinct pos =
      2 * w ^ 5 * (w * 2 ^ (w - 1) + 1 - 2 ^ w) := by
  rw [feeds_extra_eq hw hm (crossBack_narrow hw) hpos, show w * w * (2 * w ^ 3) = 2 * w ^ 5 by ring]

/-- The backward hubs meeting value `h run + t` joins, one per chain. -/
def hubs (K : Back w run) (h t : ℕ) : Finset ℕ :=
  (range w).image (fun c => (h * K.nb + K.q t c) * w + c)

/-- Two meeting values of a block join the same backward hubs exactly when every chain's run
index agrees. -/
lemma hubs_eq_iff (K : Back w run) (h t t' : ℕ) :
    hubs K h t = hubs K h t' ↔ ∀ c < w, K.q t c = K.q t' c := by
  constructor
  · intro heq c hc
    have hm : (h * K.nb + K.q t c) * w + c ∈ hubs K h t' :=
      heq ▸ Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩
    obtain ⟨c', hc', hcc⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, rfl⟩ := radix_inj (Finset.mem_range.mp hc') hc hcc
    omega
  · intro hq
    exact Finset.image_congr (fun c hc => by
      rw [hq c (Finset.mem_range.mp (Finset.mem_coe.mp hc))])

/-- With runs of `2 w^2`, chain `c`'s run index steps from `t` to `t + 1` exactly when
`2 w^2` divides `t + 1 + 2 w c`. -/
lemma cross_q_succ (hw : 0 < w) {t c : ℕ} :
    (crossBack w run (2 * w * w)).q (t + 1) c = (crossBack w run (2 * w * w)).q t c ↔
      ¬ (2 * w * w ∣ t + 1 + 2 * w * c) := by
  change (t + 1 + c * (2 * w * w) / w) / (2 * w * w) = (t + c * (2 * w * w) / w) / (2 * w * w) ↔
    ¬ (2 * w * w ∣ t + 1 + 2 * w * c)
  have hd : c * (2 * w * w) / w = 2 * w * c := by
    rw [show c * (2 * w * w) = 2 * w * c * w by ring, Nat.mul_div_cancel _ hw]
  rw [hd, show t + 1 + 2 * w * c = t + 2 * w * c + 1 by ring, Nat.succ_div]
  constructor
  · intro h hdvd
    simp only [hdvd, ↓reduceIte] at h
    omega
  · intro h
    simp only [h, ↓reduceIte, Nat.add_zero]

/-- With runs of `2 w^2` a meeting value's backward hubs change exactly when the next value of
its block is a multiple of `2 w`: every `2 w` values. -/
theorem hubs_succ_eq_iff (hw : 0 < w) (h t : ℕ) :
    hubs (crossBack w run (2 * w * w)) h (t + 1) = hubs (crossBack w run (2 * w * w)) h t ↔
      ¬ (2 * w ∣ t + 1) := by
  rw [hubs_eq_iff]
  simp only [cross_q_succ hw]
  constructor
  · intro hall hd
    obtain ⟨k, hk⟩ := hd
    have hkc : w ∣ k + (w - 1) * k % w := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod_mod, show k + (w - 1) * k = w * k by
        obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring, Nat.mul_mod_right]
    obtain ⟨d, hd⟩ := hkc
    apply hall ((w - 1) * k % w) (Nat.mod_lt _ hw)
    exact ⟨d, by rw [hk, show 2 * w * k + 2 * w * ((w - 1) * k % w) =
      2 * w * (k + (w - 1) * k % w) by ring, hd]; ring⟩
  · intro hn c _ hdvd
    apply hn
    have h1 : 2 * w ∣ t + 1 + 2 * w * c := (Dvd.intro w rfl).trans hdvd
    have h2 : 2 * w ∣ 2 * w * c := Dvd.intro c rfl
    have h3 := Nat.dvd_sub h1 h2
    rwa [Nat.add_sub_cancel] at h3

/-- At the default sizes with runs of `w`, the backward hubs per chain and block number
`2 w^2 + 2`. -/
lemma crossBack_w_nb (hw : 0 < w) : (crossBack w (2 * w ^ 3) w).nb = 2 * w * w + 2 := by
  change 2 * w ^ 3 / w + 2 = 2 * w * w + 2
  rw [show 2 * w ^ 3 = 2 * w * w * w by ring, Nat.mul_div_cancel _ hw]

/-- With runs of `w` every closer has more in-tuples than any alpha's degree. -/
theorem alpha_lt_closer (hw : 2 ≤ w) {a j : ℕ} (hj : j < w) :
    (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).deg (6 * a) <
      (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).indeg (6 * j + 5) := by
  have h1 := deg_alpha_le (F := feeds w) (K := crossBack w (2 * w ^ 3) w) (m := w ^ 3) (a := a)
  have h2 := indeg_closer_ge (F := feeds w) (K := crossBack w (2 * w ^ 3) w) (m := w ^ 3) hj
  have e : (range (w * w * (crossBack w (2 * w ^ 3) w).nb * w)).filter
      (fun b => (crossBack w (2 * w ^ 3) w).G b j = true) =
      (range (w * w * (2 * w * w + 2) * w)).filter (fun b => decide (b % w = j) = true) := by
    rw [crossBack_w_nb (by omega)]
    rfl
  rw [e, card_mod hj] at h2
  unfold P at h1
  have e4 : w * w * (2 * w * w + 2) = 2 * w ^ 4 + 2 * w ^ 2 := by ring
  have h43 : 2 * w ^ 3 ≤ w ^ 4 := by
    have : 2 * w ^ 3 ≤ w * w ^ 3 := Nat.mul_le_mul_right _ hw
    nlinarith
  have h31 : 4 * w ≤ w ^ 3 := by
    have : 2 * 2 ≤ w * w := Nat.mul_le_mul hw hw
    nlinarith
  have h21 : 4 ≤ w ^ 2 := by nlinarith
  omega

/-- With runs of `w`, in an order non-increasing in degree and taking each value once, every
closer comes before every alpha, so at its turn no alpha below `w^3` keeps a rest start. -/
theorem restStarts_alpha_eq_empty (hw : 2 ≤ w) {pos : ℕ → ℕ} (hinj : Function.Injective pos)
    (hpos : ∀ u v, pos u < pos v →
      (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).deg v ≤
        (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).deg u)
    {a : ℕ} (ha : a < w ^ 3) :
    (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).restStarts
      ((graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).liveAt pos (pos (6 * a)))
      (6 * a) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x5 hx5
  rw [ChainGraph.mem_restStarts] at hx5
  obtain ⟨hl, hthin, hfat⟩ := hx5
  have hE := ((graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).mem_liveAt.mp hl).1
  have hd := decode (R := rel (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)) hE
  have h5 : x5 % 6 = 5 := by omega
  have h6 : 6 * a / 6 = a := by omega
  rw [h5, h6] at hd
  rcases mem_rel5.mp hd.1 with ⟨v, j, ⟨⟨-, hj⟩, -⟩, h⟩ | ⟨k, -, h⟩ | ⟨a', p, ⟨ha', hp⟩, h⟩
  · simp only [Prod.mk.injEq] at h
    have hx : x5 = 6 * j + 5 := by omega
    have hne : pos x5 ≠ pos (6 * a) := fun h' => by
      have := hinj h'
      omega
    have hlt : pos x5 < pos (6 * a) := by
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact h'
      · have h1 := hpos (6 * a) x5 h'
        have h2 := alpha_lt_closer hw hj (a := a)
        have h3 : (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).indeg (6 * j + 5) ≤
            (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).deg (6 * j + 5) :=
          Nat.le_add_left _ _
        rw [hx] at h1
        omega
    exact ((graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).mem_liveAt.mp hl).2.1
      ⟨hlt, hfat⟩
  · simp only [Prod.mk.injEq] at h
    omega
  · simp only [Prod.mk.injEq] at h
    apply hthin
    have hx5 : x5 = 6 * (off (crossBack w (2 * w ^ 3) w).nb w (w ^ 3) (2 * w ^ 3) +
        a' * P w (w ^ 3) (2 * w ^ 3) + p) + 5 := by omega
    rw [hx5, show a = a' by omega]
    exact fatIn_priv ha' hp

/-- With runs of `w` no rest start survives: in an order non-increasing in degree and taking each
value once, the start-keyed count is zero. -/
theorem cross_w_extra_eq (hw : 2 ≤ w) {pos : ℕ → ℕ} (hinj : Function.Injective pos)
    (hpos : ∀ u v, pos u < pos v →
      (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).deg v ≤
        (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).deg u) :
    (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).extraDistinct pos = 0 := by
  classical
  rw [(graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).extraDistinct_eq pos ∅
    (Finset.empty_subset _) ?_, Finset.sum_empty]
  intro k hk _
  obtain ⟨v, -, hkv⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨-, hk2⟩ := (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).of_mem_ukeys hkv
  have hlive : (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).liveAt pos (pos v) ⊆
      (graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).E :=
    fun e he => ((graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).mem_liveAt.mp he).1
  have hsub := Finset.card_le_card (fun x (hx : x ∈ k.2) =>
    ((graph (feeds w) (crossBack w (2 * w ^ 3) w) (w ^ 3)).mem_rset.mp (hk2 ▸ hx)).1)
  by_cases hv : v % 6 = 0 ∧ v / 6 < w ^ 3
  · obtain ⟨a, rfl⟩ : ∃ a, v = 6 * a := ⟨v / 6, by omega⟩
    rw [restStarts_alpha_eq_empty hw hinj hpos (by omega), Finset.card_empty] at hsub
    omega
  · have := restStarts_le (F := feeds w) hlive (v := v) (by omega)
    omega

end SubsetFamily

end BaseMonoidLattice
