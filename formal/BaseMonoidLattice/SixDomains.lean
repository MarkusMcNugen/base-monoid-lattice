/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Spike

/-!
# Six domains in one order

A family given by six raw relations `R i` over the naturals, relation `i`
from domain `i` to domain `i + 1`, read as one chain graph over the
naturals: value `x` of domain `i` is `6 x + i`, which keeps each domain's
order, and a chain function on raw tuples names each tuple's chain. With
it come the mixed-radix facts the families' value names need.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}

/-- A tuple of the pass is live at `v` when no value processed before `v`
is one of its ends. -/
lemma mem_live_of (G : ChainGraph V ι w) {pos : V → ℕ} {v : V} {e : V × V} (he : e ∈ G.pass)
    (h : ∀ u, pos u < pos v → u ≠ e.1 ∧ u ≠ e.2) : e ∈ G.live pos v := by
  rw [G.mem_live]
  refine ⟨he, fun u hu hfat => ?_⟩
  rcases hfat with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact (h u hu).1 h1.symm
  · exact (h u hu).2 h2.symm

end ChainGraph

/-- Mixed radix: a larger leading digit gives a larger number. -/
lemma radix_lt {B a a' b b' : ℕ} (hb : b < B) (h : a < a') : a * B + b < a' * B + b' := by
  have : (a + 1) * B ≤ a' * B := Nat.mul_le_mul_right B (by omega)
  rw [Nat.add_mul, one_mul] at this
  omega

lemma radix_inj {B a a' b b' : ℕ} (hb : b < B) (hb' : b' < B) (h : a * B + b = a' * B + b') :
    a = a' ∧ b = b' := by
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · have := radix_lt (b' := b') hb h1
    omega
  · omega
  · have := radix_lt (b' := b) hb' h1
    omega

lemma radix_mod {B a b : ℕ} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

lemma radix_div {B a b : ℕ} (hb : b < B) : (a * B + b) / B = a := by
  have hB : 0 < B := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hb, zero_add]

/-- A set that a map sends injectively below `n` has at most `n` members. -/
lemma card_le_of_injOn' {S : Finset (ℕ × ℕ)} (f : ℕ × ℕ → ℕ) {n : ℕ} (hf : ∀ t ∈ S, f t < n)
    (hinj : ∀ t ∈ S, ∀ t' ∈ S, f t = f t' → t = t') : S.card ≤ n := by
  calc S.card ≤ (range n).card :=
        Finset.card_le_card_of_injOn f (fun t ht => Finset.mem_range.mpr (hf t ht))
          (fun t ht t' ht' h => hinj t (Finset.mem_coe.mp ht) t' (Finset.mem_coe.mp ht') h)
    _ = n := Finset.card_range n

namespace SixDomains

/-- Value `x` of domain `i` is `6 x + i`; a tuple of relation `i` runs from
domain `i` to domain `i + 1`. -/
def enc (i : ℕ) (t : ℕ × ℕ) : ℕ × ℕ := (6 * t.1 + i, 6 * t.2 + (i + 1) % 6)

lemma enc_injective (i : ℕ) : Function.Injective (enc i) := by
  intro a b h
  simp only [enc, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

variable (R : ℕ → Finset (ℕ × ℕ))

/-- The tuples of all six relations. -/
def E : Finset (ℕ × ℕ) := (range 6).biUnion (fun i => (R i).image (enc i))

variable {R}

lemma mem_E {e : ℕ × ℕ} : e ∈ E R ↔ ∃ i < 6, ∃ t ∈ R i, enc i t = e := by
  simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

lemma mem_E_of {i a b : ℕ} (hi : i < 6) (h : (a, b) ∈ R i) :
    (6 * a + i, 6 * b + (i + 1) % 6) ∈ E R :=
  mem_E.mpr ⟨i, hi, (a, b), h, rfl⟩

/-- A tuple read back: the raw tuple lies in the relation of its first
value's domain, and its second value lies one domain on. -/
lemma decode {a b : ℕ} (h : (a, b) ∈ E R) :
    (a / 6, b / 6) ∈ R (a % 6) ∧ b % 6 = (a % 6 + 1) % 6 := by
  obtain ⟨i, hi, t, ht, he⟩ := mem_E.mp h
  simp only [enc, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have h1 : (6 * t.1 + i) % 6 = i := by omega
  have h2 : (6 * t.1 + i) / 6 = t.1 := by omega
  have h3 : (6 * t.2 + (i + 1) % 6) / 6 = t.2 := by omega
  rw [h1, h2, h3]
  exact ⟨ht, by omega⟩

lemma raw_mem {a b : ℕ} (h : (a, b) ∈ E R) : (a / 6, b / 6) ∈ R (a % 6) := (decode h).1

lemma dom_step {a b : ℕ} (h : (a, b) ∈ E R) : b % 6 = (a % 6 + 1) % 6 := (decode h).2

variable (R) in
/-- `N`: the six relations' sizes summed. -/
lemma card_E : (E R).card = ∑ i ∈ range 6, (R i).card := by
  unfold E
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => Finset.card_image_of_injective _ (enc_injective i))
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨t', -, h⟩ := Finset.mem_image.mp he'
    simp only [enc, Prod.mk.injEq] at h
    have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    omega

variable (R) in
lemma out_filter (v : ℕ) :
    (E R).filter (fun e => e.1 = v) =
      ((R (v % 6)).filter (fun t => t.1 = v / 6)).image (enc (v % 6)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(a / 6, b / 6), ⟨(decode h).1, rfl⟩, ?_⟩
    have := (decode h).2
    simp only [enc, Prod.mk.injEq]
    omega
  · rintro ⟨t, ⟨ht, h1⟩, h⟩
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨mem_E_of (a := t.1) (b := t.2) (Nat.mod_lt v (by norm_num)) ht, by omega⟩

variable (R) in
lemma in_filter (v : ℕ) :
    (E R).filter (fun e => e.2 = v) =
      ((R ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).image (enc ((v % 6 + 5) % 6)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h, rfl⟩
    have h2 := (decode h).2
    have hi : (b % 6 + 5) % 6 = a % 6 := by omega
    rw [hi]
    refine ⟨(a / 6, b / 6), ⟨(decode h).1, rfl⟩, ?_⟩
    simp only [enc, Prod.mk.injEq]
    omega
  · rintro ⟨t, ⟨ht, h1⟩, h⟩
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨mem_E_of (a := t.1) (b := t.2) (Nat.mod_lt _ (by norm_num)) ht, by omega⟩

/-- The chain graph of six raw relations, with a chain function whose
classes in each relation are chains; every tuple is in the fat-thin
order's pass. -/
def graph {w : ℕ} (ch : ℕ → ℕ × ℕ → Fin w)
    (hch : ∀ i < 6, ∀ t ∈ R i, ∀ t' ∈ R i, ch i t = ch i t' → Comparable t t') :
    ChainGraph ℕ ℕ w where
  E := E R
  rel e := e.1 % 6
  chainOf e := ch (e.1 % 6) (e.1 / 6, e.2 / 6)
  isChain := by
    intro r c a ha b hb
    rw [Finset.mem_filter] at ha hb
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_E.mp ha.1
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_E.mp hb.1
    have hr := ha.2.1
    have hr' := hb.2.1
    have hc := ha.2.2
    have hc' := hb.2.2
    simp only [enc] at hr hr' hc hc'
    have e1 : (6 * t.1 + i) % 6 = i := by omega
    have e2 : (6 * t'.1 + i') % 6 = i' := by omega
    have e3 : (6 * t.1 + i) / 6 = t.1 := by omega
    have e4 : (6 * t'.1 + i') / 6 = t'.1 := by omega
    have e5 : (6 * t.2 + (i + 1) % 6) / 6 = t.2 := by omega
    have e6 : (6 * t'.2 + (i' + 1) % 6) / 6 = t'.2 := by omega
    rw [e1, e3, e5] at hc
    rw [e2, e4, e6] at hc'
    have hii : i' = i := by omega
    subst hii
    have hcmp := hch _ hi t ht t' ht' (hc.trans hc'.symm)
    unfold Comparable at hcmp ⊢
    simp only [enc]
    omega
  rel_out := by
    intro e _ e' _ h
    rw [h]
  rel_in := by
    intro e he e' he' h
    have h1 := (decode (a := e.1) (b := e.2) he).2
    have h2 := (decode (a := e'.1) (b := e'.2) he').2
    rw [h] at h1
    omega
  pass := E R
  pass_subset := Finset.Subset.refl _

variable {w : ℕ} {ch : ℕ → ℕ × ℕ → Fin w}
  {hch : ∀ i < 6, ∀ t ∈ R i, ∀ t' ∈ R i, ch i t = ch i t' → Comparable t t'}

lemma outdeg_eq (v : ℕ) :
    (graph ch hch).outdeg v = ((R (v % 6)).filter (fun t => t.1 = v / 6)).card := by
  change ((E R).filter (fun e => e.1 = v)).card = _
  rw [out_filter, Finset.card_image_of_injective _ (enc_injective _)]

lemma indeg_eq (v : ℕ) :
    (graph ch hch).indeg v = ((R ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card := by
  change ((E R).filter (fun e => e.2 = v)).card = _
  rw [in_filter, Finset.card_image_of_injective _ (enc_injective _)]

lemma chainOf_eq (e : ℕ × ℕ) : (graph ch hch).chainOf e = ch (e.1 % 6) (e.1 / 6, e.2 / 6) :=
  rfl

lemma chainOf_enc {i a b : ℕ} (hi : i < 6) :
    (graph ch hch).chainOf (6 * a + i, 6 * b + (i + 1) % 6) = ch i (a, b) := by
  rw [chainOf_eq]
  have h1 : (6 * a + i) % 6 = i := by omega
  have h2 : (6 * a + i) / 6 = a := by omega
  have h3 : (6 * b + (i + 1) % 6) / 6 = b := by omega
  simp only [h1, h2, h3]

/-- `v` has no meeting value when every tuple out of domain `0` is fat at a
value processed before `v`: a live closed walk through the six domains
would use one. -/
lemma meeting_empty_of {pos : ℕ → ℕ} {v : ℕ}
    (h0 : ∀ a b, (a, b) ∈ E R → a % 6 = 0 →
      ∃ u, pos u < pos v ∧ (graph ch hch).FatAt u (a, b)) :
    (graph ch hch).meeting pos v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨y2, h3, ⟨y1, h1, -, h2⟩, x4, x5, h4, h5, h6⟩ := (graph ch hch).mem_meeting.mp hz
  have dl : ∀ {a b : ℕ}, (a, b) ∈ (graph ch hch).live pos v → b % 6 = (a % 6 + 1) % 6 :=
    fun h => dom_step ((graph ch hch).live_subset pos v h)
  have dead : ∀ {a b : ℕ}, (a, b) ∈ (graph ch hch).live pos v → a % 6 ≠ 0 := by
    intro a b h ha
    obtain ⟨u, hu, hfat⟩ := h0 a b ((graph ch hch).live_subset pos v h) ha
    exact (graph ch hch).not_fat_of_live h hu hfat
  have d1 := dl h1
  have d2 := dl h2
  have d3 := dl h3
  have d4 := dl h4
  have d5 := dl h5
  have d6 := dl h6
  have n1 := dead h1
  have n2 := dead h2
  have n3 := dead h3
  have n4 := dead h4
  have n5 := dead h5
  have n6 := dead h6
  omega

end SixDomains

end BaseMonoidLattice
