/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.StaircaseFunnel
public import BaseMonoidLattice.CaseCPairs
public import BaseMonoidLattice.LowPass

/-!
# The staircase funnel's wedges are low and its pairs light

`docs/MULTI_BASE_LATTICE.md`, O3: the staircase funnel (`staircase_funnel` in
`tools/multi_base/multi_base_hexagon_probe.py`, its two-step values numbered value-major) as six
relations (`rel`). Value `i` runs into its two first steps `2 i` and `2 i + 1` (`r0`), both
joined to its `s` two-step values `i s + j` (`r1`); two-step value `i s + j` joins meeting value
`i + j` (`StaircaseFunnel.lean`'s `r2Value`); meeting value `k` joins its own `x4` (`r3`), `x4 = k`
the rest start `k / b` (`r4`), and rest start `q` every value whose window `i .. i + s - 1` touches
block `q` (`r5`). Its largest width is at least `⌈s / 2⌉` (`le_maxWidth`, from `width_r2Value`),
in each of its six rotations (`rot`, `le_maxWidth_rot`).

With `1 ≤ b`, `2 b ≤ s` and `4 ≤ s`, every value's in-degree plus out-degree stays below `2 s`
(`deg_lt`), so under any chain cover every wedge has local degree below `4 W` (`no_high_wedge`):
the wedge phase takes nothing. And under any cover, in each of the six rotations, a pair's users
are successors of its rest start and three-step predecessors of its meeting value, at most `s`,
`2`, `b` or `1` of them (`users_card_le`), never above `2 W`: no heavy pairs (`no_heavy_pairs`).
The doc's `s = 3 w`, `b = w` meets these conditions from `w = 2` (`doc_conditions`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Staircase

open FlatCycles CaseCPairs

/-- `R0`: each value to its two first steps. -/
def r0 (n : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range 2).image (fun x => (x.1, 2 * x.1 + x.2))

/-- `R1`: both first steps of value `i` to its `s` two-step values `i s + j`. -/
def r1 (n s : ℕ) : Finset (ℕ × ℕ) :=
  ((range n ×ˢ range 2) ×ˢ range s).image (fun x => (2 * x.1.1 + x.1.2, x.1.1 * s + x.2))

/-- `R3`: each meeting value to its own `x4`. -/
def r3 (n s : ℕ) : Finset (ℕ × ℕ) := (range (n + s - 1)).image (fun k => (k, k))

/-- `R4`: `x4 = k` to the rest start `k / b`. -/
def r4 (n s b : ℕ) : Finset (ℕ × ℕ) := (range (n + s - 1)).image (fun k => (k, k / b))

/-- `R5`: rest start `q` to every value whose window touches block `q`. -/
def r5 (n s b : ℕ) : Finset (ℕ × ℕ) :=
  (range ((n + s - 2) / b + 1) ×ˢ range n).filter (fun x => x.1 * b < x.2 + s ∧ x.2 < x.1 * b + b)

/-- The six relations. -/
def rel (n s b : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => r0 n
  | 1 => r1 n s
  | 2 => r2Value n s
  | 3 => r3 n s
  | 4 => r4 n s b
  | 5 => r5 n s b
  | _ => ∅

/-- The relations read from domain `t`: relation `j` is relation `j + t` mod `6`. -/
def rot (n s b t : ℕ) (j : ℕ) : Finset (ℕ × ℕ) := rel n s b ((j + t) % 6)

variable {n s b : ℕ}

/-! ### Degrees -/

lemma card_le_range {S : Finset (ℕ × ℕ)} (f : ℕ × ℕ → ℕ) {k : ℕ} (hf : ∀ t ∈ S, f t < k)
    (hinj : ∀ t ∈ S, ∀ t' ∈ S, f t = f t' → t = t') : S.card ≤ k :=
  card_le_of_injOn' f hf hinj

lemma out0 (x : ℕ) : ((r0 n).filter (fun t => t.1 = x)).card ≤ 2 := by
  apply card_le_range (fun t => t.2 - 2 * t.1)
  · intro t ht
    obtain ⟨ht, -⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨i, e⟩, he, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_product, Finset.mem_range] at he
    dsimp only
    omega
  · intro t ht t' ht' h
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨⟨i, e⟩, -, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨i', e'⟩, -, rfl⟩ := Finset.mem_image.mp ht'
    dsimp only at h h1 h1' ⊢
    subst h1
    subst h1'
    rw [show e = e' by omega]

lemma in0 (hb : 1 ≤ b) (x : ℕ) : ((r5 n s b).filter (fun t => t.2 = x)).card ≤ s + b - 1 := by
  apply card_le_range (fun t => t.1 * b + b - x - 1)
  · intro t ht
    obtain ⟨ht, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp ht
    omega
  · intro t ht t' ht' h
    obtain ⟨ht, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h2'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, h3', h4'⟩ := Finset.mem_filter.mp ht'
    have hq : t.1 * b = t'.1 * b := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega) hq
    exact Prod.ext this (h2.trans h2'.symm)

lemma out1 (y : ℕ) : ((r1 n s).filter (fun t => t.1 = y)).card ≤ s := by
  apply card_le_range (fun t => t.2 % s)
  · intro t ht
    obtain ⟨ht, -⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨⟨i, e⟩, j⟩, he, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_product, Finset.mem_range] at he
    dsimp only
    rw [radix_mod he.2]
    exact he.2
  · intro t ht t' ht' h
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨⟨⟨i, e⟩, j⟩, he, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨⟨i', e'⟩, j'⟩, he', rfl⟩ := Finset.mem_image.mp ht'
    simp only [Finset.mem_product, Finset.mem_range] at he he'
    dsimp only at h h1 h1'
    rw [radix_mod he.2, radix_mod he'.2] at h
    have hi : i = i' := by omega
    have he2 : e = e' := by omega
    subst hi he2 h
    rfl

lemma in1 (y : ℕ) : ((r0 n).filter (fun t => t.2 = y)).card ≤ 1 := by
  apply card_le_range (fun _ => 0) (fun _ _ => Nat.one_pos)
  intro t ht t' ht' _
  obtain ⟨ht, h2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨⟨i, e⟩, he, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨⟨i', e'⟩, he', rfl⟩ := Finset.mem_image.mp ht'
  simp only [Finset.mem_product, Finset.mem_range] at he he'
  dsimp only at h2 h2'
  have hi : i = i' := by omega
  subst hi
  rw [show e = e' by omega]

lemma out2 (y : ℕ) : ((r2Value n s).filter (fun t => t.1 = y)).card ≤ 1 := by
  apply card_le_range (fun _ => 0) (fun _ _ => Nat.one_pos)
  intro t ht t' ht' _
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := mem_r2Value.mp ht
  obtain ⟨i', j', ⟨hi', hj'⟩, rfl⟩ := mem_r2Value.mp ht'
  dsimp only at h1 h1'
  obtain ⟨rfl, rfl⟩ := radix_inj hj hj' (h1.trans h1'.symm)
  rfl

lemma in2 (y : ℕ) : ((r1 n s).filter (fun t => t.2 = y)).card ≤ 2 := by
  apply card_le_range (fun t => t.1 % 2)
  · intro t _
    exact Nat.mod_lt _ (by norm_num)
  · intro t ht t' ht' h
    obtain ⟨ht, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h2'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨⟨⟨i, e⟩, j⟩, he, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨⟨i', e'⟩, j'⟩, he', rfl⟩ := Finset.mem_image.mp ht'
    simp only [Finset.mem_product, Finset.mem_range] at he he'
    dsimp only at h h2 h2'
    obtain ⟨rfl, rfl⟩ := radix_inj he.2 he'.2 (h2.trans h2'.symm)
    rw [show e = e' by omega]

lemma out3 (k : ℕ) : ((r3 n s).filter (fun t => t.1 = k)).card ≤ 1 := by
  apply card_le_range (fun _ => 0) (fun _ _ => Nat.one_pos)
  intro t ht t' ht' _
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp ht'
  dsimp only at h1 h1'
  subst h1 h1'
  rfl

lemma in3 (k : ℕ) : ((r2Value n s).filter (fun t => t.2 = k)).card ≤ s := by
  apply card_le_range (fun t => t.1 % s)
  · intro t ht
    obtain ⟨ht, -⟩ := Finset.mem_filter.mp ht
    obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := mem_r2Value.mp ht
    dsimp only
    rw [radix_mod hj]
    exact hj
  · intro t ht t' ht' h
    obtain ⟨ht, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h2'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := mem_r2Value.mp ht
    obtain ⟨i', j', ⟨hi', hj'⟩, rfl⟩ := mem_r2Value.mp ht'
    dsimp only at h h2 h2'
    rw [radix_mod hj, radix_mod hj'] at h
    subst h
    have hi : i = i' := by omega
    subst hi
    rfl

lemma out4 (k : ℕ) : ((r4 n s b).filter (fun t => t.1 = k)).card ≤ 1 := by
  apply card_le_range (fun _ => 0) (fun _ _ => Nat.one_pos)
  intro t ht t' ht' _
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp ht'
  dsimp only at h1 h1'
  subst h1 h1'
  rfl

lemma in4 (k : ℕ) : ((r3 n s).filter (fun t => t.2 = k)).card ≤ 1 := by
  apply card_le_range (fun _ => 0) (fun _ _ => Nat.one_pos)
  intro t ht t' ht' _
  obtain ⟨ht, h2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp ht'
  dsimp only at h2 h2'
  subst h2 h2'
  rfl

lemma out5 (q : ℕ) : ((r5 n s b).filter (fun t => t.1 = q)).card ≤ s + b - 1 := by
  apply card_le_range (fun t => t.2 + s - q * b - 1)
  · intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp ht
    subst h1
    omega
  · intro t ht t' ht' h
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, h3', h4'⟩ := Finset.mem_filter.mp ht'
    subst h1
    rw [h1'] at h3' h4'
    exact Prod.ext h1'.symm (by omega)

lemma in5 (hb : 1 ≤ b) (q : ℕ) : ((r4 n s b).filter (fun t => t.2 = q)).card ≤ b := by
  apply card_le_range (fun t => t.1 % b)
  · intro t _
    exact Nat.mod_lt _ (by omega)
  · intro t ht t' ht' h
    obtain ⟨ht, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h2'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp ht'
    dsimp only at h h2 h2'
    have e1 := Nat.div_add_mod' u b
    have e2 := Nat.div_add_mod' u' b
    rw [h2, ← h2', h] at e1
    rw [show u = u' by omega]

/-- Every value's in-degree plus out-degree stays below `2 s`. -/
lemma deg_lt (hb : 1 ≤ b) (hbs : 2 * b ≤ s) (hs : 4 ≤ s) (v : ℕ) :
    ((rel n s b ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card +
      ((rel n s b (v % 6)).filter (fun t => t.1 = v / 6)).card < 2 * s := by
  have h6 : v % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rcases (show v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 by
    omega) with h | h | h | h | h | h <;> rw [h]
  · have := in0 (n := n) (s := s) hb (v / 6)
    have := out0 (n := n) (v / 6)
    change ((r5 n s b).filter _).card + ((r0 n).filter _).card < _
    omega
  · have := in1 (n := n) (v / 6)
    have := out1 (n := n) (s := s) (v / 6)
    change ((r0 n).filter _).card + ((r1 n s).filter _).card < _
    omega
  · have := in2 (n := n) (s := s) (v / 6)
    have := out2 (n := n) (s := s) (v / 6)
    change ((r1 n s).filter _).card + ((r2Value n s).filter _).card < _
    omega
  · have := in3 (n := n) (s := s) (v / 6)
    have := out3 (n := n) (s := s) (v / 6)
    change ((r2Value n s).filter _).card + ((r3 n s).filter _).card < _
    omega
  · have := in4 (n := n) (s := s) (v / 6)
    have := out4 (n := n) (s := s) (b := b) (v / 6)
    change ((r3 n s).filter _).card + ((r4 n s b).filter _).card < _
    omega
  · have := in5 (n := n) (s := s) hb (v / 6)
    have := out5 (n := n) (s := s) (b := b) (v / 6)
    change ((r4 n s b).filter _).card + ((r5 n s b).filter _).card < _
    omega

/-- The largest width is at least `⌈s / 2⌉`, R2's. -/
lemma le_maxWidth (hn : (s + 1) / 2 ≤ n) : (s + 1) / 2 ≤ maxWidth (rel n s b) := by
  calc (s + 1) / 2 = width (r2Value n s) := (width_r2Value hn).symm
    _ = width (rel n s b 2) := rfl
    _ ≤ maxWidth (rel n s b) :=
        Finset.le_sup (f := fun j => width (rel n s b j)) (Finset.mem_range.mpr (by norm_num))

/-- In every rotation the largest width is at least `⌈s / 2⌉`. -/
lemma le_maxWidth_rot (hn : (s + 1) / 2 ≤ n) (t : ℕ) (ht : t < 6) :
    (s + 1) / 2 ≤ maxWidth (rot n s b t) := by
  have hidx : ((8 - t) % 6 + t) % 6 = 2 := by omega
  calc (s + 1) / 2 = width (r2Value n s) := (width_r2Value hn).symm
    _ = width (rot n s b t ((8 - t) % 6)) := by
        unfold rot
        rw [hidx]
        rfl
    _ ≤ maxWidth (rot n s b t) :=
        Finset.le_sup (f := fun j => width (rot n s b t j))
          (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))

/-- Under any chain cover every wedge has local degree below `4 W`: the wedge phase takes
nothing. -/
theorem no_high_wedge (hb : 1 ≤ b) (hbs : 2 * b ≤ s) (hs : 4 ≤ s) (hn : (s + 1) / 2 ≤ n)
    {w : ℕ} (ch : ℕ → ℕ × ℕ → Fin w)
    (hch : ∀ i < 6, ∀ t ∈ rel n s b i, ∀ t' ∈ rel n s b i, ch i t = ch i t' → Comparable t t') :
    (SixDomains.graph ch hch).highAt (4 * maxWidth (rel n s b)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  have hT := ChainGraph.le_of_mem_highAt hq
  have hW := le_maxWidth (b := b) hn
  have hin : ((SixDomains.graph ch hch).inRun q.1 q.2.1).card ≤
      (SixDomains.graph ch hch).indeg q.1 := by
    rw [← ChainGraph.sum_card_inRun]
    exact Finset.single_le_sum
      (f := fun a => ((SixDomains.graph ch hch).inRun q.1 a).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2.1)
  have hout : ((SixDomains.graph ch hch).outRun q.1 q.2.2).card ≤
      (SixDomains.graph ch hch).outdeg q.1 := by
    rw [← ChainGraph.sum_card_outRun]
    exact Finset.single_le_sum
      (f := fun c => ((SixDomains.graph ch hch).outRun q.1 c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2.2)
  rw [SixDomains.indeg_eq] at hin
  rw [SixDomains.outdeg_eq] at hout
  have hd := deg_lt (n := n) hb hbs hs q.1
  unfold ChainGraph.localDeg at hT
  omega

/-- A user of a pair is a successor of its rest start and a three-step predecessor of its meeting
value. -/
lemma users_spec {R : ℕ → Finset (ℕ × ℕ)} {ch : ℕ → ℕ × ℕ → ℕ} {z x5 v : ℕ}
    (hv : v ∈ users R ch z x5) :
    (x5, v) ∈ R 5 ∧ ∃ y1 y2, (v, y1) ∈ R 0 ∧ (y1, y2) ∈ R 1 ∧ (y2, z) ∈ R 2 := by
  obtain ⟨hh, y2, hy⟩ := mem_users.mp hv
  obtain ⟨y1, h0, -, h1, h2⟩ := mem_witness.mp hy
  exact ⟨(mem_holders.mp hh).1, y1, y2, h0, h1, h2⟩

/-- Rotation `0`: a pair's users are three-step predecessors of its meeting value, at most `s`. -/
lemma users_rot0 (ch : ℕ → ℕ × ℕ → ℕ) (z x5 : ℕ) :
    (users (rot n s b 0) ch z x5).card ≤ s := by
  have key : ∀ v ∈ users (rot n s b 0) ch z x5, v ≤ z ∧ z - v < s := by
    intro v hv
    obtain ⟨-, y1, y2, h0, h1, h2⟩ := users_spec hv
    have h0' : (v, y1) ∈ r0 n := h0
    have h1' : (y1, y2) ∈ r1 n s := h1
    have h2' : (y2, z) ∈ r2Value n s := h2
    obtain ⟨⟨i, e⟩, he, hi⟩ := Finset.mem_image.mp h0'
    obtain ⟨⟨⟨i', e'⟩, j'⟩, he', hi'⟩ := Finset.mem_image.mp h1'
    obtain ⟨i'', j'', ⟨-, hj''⟩, hi''⟩ := mem_r2Value.mp h2'
    simp only [Prod.mk.injEq] at hi hi' hi''
    simp only [Finset.mem_product, Finset.mem_range] at he he'
    obtain ⟨rfl, rfl⟩ := radix_inj hj'' he'.2 (hi''.1.trans hi'.2.symm)
    omega
  calc (users (rot n s b 0) ch z x5).card ≤ (range s).card :=
        Finset.card_le_card_of_injOn (fun v => z - v)
          (fun v hv => Finset.mem_coe.mpr (Finset.mem_range.mpr
            (key v (Finset.mem_coe.mp hv)).2))
          (fun v hv v' hv' h => by
            have h1 := key v (Finset.mem_coe.mp hv)
            have h2 := key v' (Finset.mem_coe.mp hv')
            dsimp only at h
            omega)
    _ = s := Finset.card_range s

/-- Rotation `1`: a pair's users are first steps of one value, at most `2`. -/
lemma users_rot1 (ch : ℕ → ℕ × ℕ → ℕ) (z x5 : ℕ) :
    (users (rot n s b 1) ch z x5).card ≤ 2 := by
  have key : ∀ v ∈ users (rot n s b 1) ch z x5, 2 * x5 ≤ v ∧ v - 2 * x5 < 2 := by
    intro v hv
    have h5 : (x5, v) ∈ r0 n := (users_spec hv).1
    obtain ⟨⟨i, e⟩, he, hi⟩ := Finset.mem_image.mp h5
    simp only [Prod.mk.injEq] at hi
    simp only [Finset.mem_product, Finset.mem_range] at he
    omega
  calc (users (rot n s b 1) ch z x5).card ≤ (range 2).card :=
        Finset.card_le_card_of_injOn (fun v => v - 2 * x5)
          (fun v hv => Finset.mem_coe.mpr (Finset.mem_range.mpr
            (key v (Finset.mem_coe.mp hv)).2))
          (fun v hv v' hv' h => by
            have h1 := key v (Finset.mem_coe.mp hv)
            have h2 := key v' (Finset.mem_coe.mp hv')
            dsimp only at h
            omega)
    _ = 2 := Finset.card_range 2

/-- Rotation `2`: a pair's users are two-step values of one first step reaching one rest start,
at most `b`. -/
lemma users_rot2 (hb : 1 ≤ b) (ch : ℕ → ℕ × ℕ → ℕ) (z x5 : ℕ) :
    (users (rot n s b 2) ch z x5).card ≤ b := by
  have key : ∀ v ∈ users (rot n s b 2) ch z x5, ∃ j, j < s ∧ v = x5 / 2 * s + j ∧
      (x5 / 2 + j) / b = z := by
    intro v hv
    obtain ⟨h5, y1, y2, h0, h1, h2⟩ := users_spec hv
    have h5' : (x5, v) ∈ r1 n s := h5
    have h0' : (v, y1) ∈ r2Value n s := h0
    have h1' : (y1, y2) ∈ r3 n s := h1
    have h2' : (y2, z) ∈ r4 n s b := h2
    obtain ⟨⟨⟨i, e⟩, j⟩, he, hi⟩ := Finset.mem_image.mp h5'
    simp only [Prod.mk.injEq] at hi
    simp only [Finset.mem_product, Finset.mem_range] at he
    obtain ⟨i0, j0, ⟨-, hj0⟩, hv0⟩ := mem_r2Value.mp h0'
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h1'
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2'
    simp only [Prod.mk.injEq] at hv0 hu hp
    obtain ⟨rfl, rfl⟩ := radix_inj hj0 he.2 (hv0.1.trans hi.2.symm)
    have hx : x5 / 2 = i0 := by omega
    refine ⟨j0, hj0, ?_, ?_⟩
    · rw [hx]
      exact hi.2.symm
    · rw [hx]
      have hp' : i0 + j0 = p := by omega
      rw [hp']
      exact hp.2
  calc (users (rot n s b 2) ch z x5).card ≤ (range b).card :=
        Finset.card_le_card_of_injOn (fun v => (x5 / 2 + v % s) % b)
          (fun v _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))))
          (fun v hv v' hv' h => by
            obtain ⟨j, hj, rfl, hz⟩ := key v (Finset.mem_coe.mp hv)
            obtain ⟨j', hj', rfl, hz'⟩ := key v' (Finset.mem_coe.mp hv')
            dsimp only at h
            rw [radix_mod hj, radix_mod hj'] at h
            have e1 := Nat.div_add_mod' (x5 / 2 + j) b
            have e2 := Nat.div_add_mod' (x5 / 2 + j') b
            rw [hz, h] at e1
            rw [hz'] at e2
            rw [show j = j' by omega])
    _ = b := Finset.card_range b

/-- Rotations `3`, `4` and `5`: a pair's users are successors of one value along a relation of
out-degree one, at most `1`. -/
lemma users_rot345 {t : ℕ} (ht : 3 ≤ t ∧ t < 6) (ch : ℕ → ℕ × ℕ → ℕ) (z x5 : ℕ) :
    (users (rot n s b t) ch z x5).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro v hv v' hv'
  have h5 := (users_spec hv).1
  have g5 := (users_spec hv').1
  obtain ⟨h3, h6⟩ := ht
  interval_cases t
  · have h5' : (x5, v) ∈ r2Value n s := h5
    have g5' : (x5, v') ∈ r2Value n s := g5
    obtain ⟨i, j, ⟨-, hj⟩, hi⟩ := mem_r2Value.mp h5'
    obtain ⟨k, l, ⟨-, hl⟩, hk⟩ := mem_r2Value.mp g5'
    simp only [Prod.mk.injEq] at hi hk
    obtain ⟨rfl, rfl⟩ := radix_inj hj hl (hi.1.trans hk.1.symm)
    omega
  · have h5' : (x5, v) ∈ r3 n s := h5
    have g5' : (x5, v') ∈ r3 n s := g5
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h5'
    obtain ⟨u', -, hu'⟩ := Finset.mem_image.mp g5'
    simp only [Prod.mk.injEq] at hu hu'
    omega
  · have h5' : (x5, v) ∈ r4 n s b := h5
    have g5' : (x5, v') ∈ r4 n s b := g5
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h5'
    obtain ⟨u', -, hu'⟩ := Finset.mem_image.mp g5'
    simp only [Prod.mk.injEq] at hu hu'
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨hu1, rfl⟩ := hu'
    rw [hu1]

/-- In each rotation a pair has at most `s` users. -/
theorem users_card_le (hb : 1 ≤ b) (hbs : b ≤ s) (hs : 2 ≤ s) {t : ℕ} (ht : t < 6)
    (ch : ℕ → ℕ × ℕ → ℕ) (z x5 : ℕ) : (users (rot n s b t) ch z x5).card ≤ s := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h3
  · exact users_rot0 ch z x5
  · exact (users_rot1 ch z x5).trans hs
  · exact (users_rot2 hb ch z x5).trans hbs
  · exact (users_rot345 ⟨h3, ht⟩ ch z x5).trans (by omega)

/-- Under any cover, in every rotation, no pair has more than `2 W` users: no heavy pairs. -/
theorem no_heavy_pairs (hb : 1 ≤ b) (hbs : b ≤ s) (hs : 2 ≤ s) (hn : (s + 1) / 2 ≤ n)
    {t : ℕ} (ht : t < 6) (ch : ℕ → ℕ × ℕ → ℕ) : heavyPairs (rot n s b t) ch = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨v, z⟩ hp
  obtain ⟨x5, -, hheavy, -⟩ := mem_heavyPairs.mp hp
  have h1 := users_card_le (n := n) hb hbs hs ht ch z x5
  have h2 := le_maxWidth_rot (b := b) hn t ht
  omega

/-- The doc's staircase funnel, `s = 3 w`, `b = w`, meets the conditions from `w = 2`. -/
theorem doc_conditions {w : ℕ} (hw : 2 ≤ w) :
    1 ≤ w ∧ 2 * w ≤ 3 * w ∧ 4 ≤ 3 * w ∧ w ≤ 3 * w ∧ 2 ≤ 3 * w := by
  omega

end Staircase

end BaseMonoidLattice
