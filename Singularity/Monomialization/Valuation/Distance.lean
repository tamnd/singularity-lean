/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.DivisibleHull
import Singularity.Monomialization.Valuation.Kaplansky
import Singularity.Valuation.ArtinSchreier

/-!
# The distance and Artin-Schreier defect extensions

Definitions 4.7.1 and 4.7.2 and Theorem 4.7.3(a) of Volume 10 of the handbook. Let `(L, w) / (K, v)` be an extension of valued fields and `Γ̃` the divisible hull of the value group. A cut of `Γ̃` is recorded by its lower set. The distance `dist(a, K)` of `a ∈ L \ K` is the cut whose lower set is the smallest initial segment of `Γ̃` containing the values `w(a - c)`, `c ∈ K` (Definition 4.7.1). Over a henselian field `K` of characteristic `p`, an Artin-Schreier defect extension is an extension `K(ϑ) / K` of degree `p` with `ϑ^p - ϑ ∈ K` and `e = f = 1`. It is independent if its distance is `H^-` for a convex subgroup `H` of `Γ̃`, and dependent otherwise (Definition 4.7.2). This does not depend on the generator: another generator `ϑ'` with `ϑ'^p - ϑ' ∈ K` is `i ϑ + c` with `c ∈ K` and `i ≠ 0` in `𝔽_p`, and `dist(ϑ', K) = dist(ϑ, K)`. Theorem 4.7.3(a) says that every value `w(ϑ - c)` is negative and that there is no largest one, so `dist(ϑ, K) ≤ 0^-`.

## Main definitions

* `Singularity.Monomialization.cutAdd`, `Singularity.Monomialization.cutNSMul` and `Singularity.Monomialization.convexCut`: the cuts `δ + β`, `n δ` and `H^-` of Section 4.7. The cut `β^-` is `LowerSet.Iio β`.
* `Singularity.Monomialization.ValueHull W`: the divisible hull `Γ̃` of the value group of `W`.
* `Singularity.Monomialization.hullVal W` and `Singularity.Monomialization.addVal W`: the additive valuation `w` with values in `Γ̃`, and in `Γ̃ ∪ {∞}`.
* `Singularity.Monomialization.distanceCut K W a`: Definition 4.7.1, the distance `dist(a, K)`.
* `Singularity.Monomialization.IsArtinSchreierDefectExtension K W p ϑ`, `Singularity.Monomialization.IsIndependentDefectExtension K W p ϑ` and `Singularity.Monomialization.IsDependentDefectExtension K W p ϑ`: Definition 4.7.2.

## Main results

* `Singularity.Monomialization.hullVal_sub_mem_distanceCut` and `Singularity.Monomialization.distanceCut_le`: `w(a - c) < dist(a, K)` for every `c ∈ K`, and `dist(a, K)` is the least cut with this property.
* `Singularity.Monomialization.distanceCut_sub_algebraMap` and `Singularity.Monomialization.distanceCut_algebraMap_mul`: the two rules after Definition 4.7.1, `dist(a - c, K) = dist(a, K)` and `dist(b a, K) = dist(a, K) + v(b)`.
* `Singularity.Monomialization.exists_nsmul_eq_hullVal`: every element of `Γ̃` has a positive multiple which is a value `w(x)`.
* `Singularity.Monomialization.finrank_adjoin_eq_of_sub_mem`: if `ϑ ∉ K` and `ϑ^p - ϑ ∈ K`, then `[K(ϑ) : K] = p`.
* `Singularity.Monomialization.distanceCut_mul_add`, `Singularity.Monomialization.IsArtinSchreierDefectExtension.exists_eq_mul_add`, `Singularity.Monomialization.IsArtinSchreierDefectExtension.of_adjoin_eq`, `Singularity.Monomialization.IsArtinSchreierDefectExtension.distanceCut_eq_of_adjoin_eq`, `Singularity.Monomialization.IsArtinSchreierDefectExtension.isIndependentDefectExtension_iff_of_adjoin_eq` and `Singularity.Monomialization.IsArtinSchreierDefectExtension.isDependentDefectExtension_iff_of_adjoin_eq`: Definition 4.7.2 does not depend on the generator. If `K(ϑ') = K(ϑ)` with `ϑ'^p - ϑ' ∈ K`, then `ϑ' = i ϑ + c` with `c ∈ K` and `i ≠ 0` in `𝔽_p`, so `dist(ϑ', K) = dist(ϑ, K)`, and `ϑ'` gives an independent extension if and only if `ϑ` does.
* `Singularity.Monomialization.exists_hullVal_sub_lt_of_isImmediate`: Theorem 4.6.4(a) with the values `hullVal`. If `F / K` is immediate, then `w(x - K)` has no largest element for `x ∈ F` outside `K`.
* `Singularity.Monomialization.IsArtinSchreierDefectExtension.hullVal_sub_neg`, `Singularity.Monomialization.IsArtinSchreierDefectExtension.exists_hullVal_sub_lt` and `Singularity.Monomialization.IsArtinSchreierDefectExtension.distanceCut_le_Iio`: Theorem 4.7.3(a).

## The proof

The proof of Theorem 4.7.3(a) is the book's, except for the case `w(ϑ - c) > 0`, where the book applies Hensel's lemma to `T^p - T - (ϑ'^p - ϑ')` with `ϑ' = ϑ - c`. Here a henselian field is one whose valuation has a unique extension to every algebraic extension (`IsHenselian`, Definition 4.5.1), and the case is done with this property. The polynomial `T^p - T - (ϑ^p - ϑ)` is the minimal polynomial of `ϑ`, so there is a `K`-embedding `τ` of `K(ϑ)` into `L` with `τ(ϑ) = ϑ + 1`. The valuation ring of `L` pulled back along `τ` extends `v`, so it is the restriction of `w` to `K(ϑ)`. So `w(τ(ϑ')) > 0` when `w(ϑ') > 0`, and then `1 = τ(ϑ') - ϑ'` has positive value, which is false. The case `w(ϑ - c) = 0` uses `f = 1`, and the absence of a largest value is Theorem 4.6.4(a) (`exists_valuation_sub_lt`), as in the book.

The independence of Definition 4.7.2 from the generator is proved as in the book, with one change. The book uses that `σ : ϑ ↦ ϑ + 1` generates the Galois group of `K(ϑ) / K`, so an element fixed by `σ` lies in `K`. Here `τ` is the `K`-embedding of `K(ϑ)` into `L` with `τ(ϑ) = ϑ + 1`, and an element `z` of `K(ϑ)` fixed by `τ` lies in `K`: otherwise `K(z) = K(ϑ)`, since `[K(ϑ) : K] = p` is prime, so `τ` would fix `ϑ`.

## Choices

A cut `(Λ^L, Λ^R)` of `Γ̃` is its lower set `Λ^L`, a `LowerSet Γ̃`, with `Λ^R` the complement. Cuts are ordered by inclusion of their lower sets, which is the order of `LowerSet`. For `γ ∈ Γ̃`, `γ < δ` is `γ ∈ δ` and `γ > δ` is `γ ∉ δ`.

The book's `Γ̃` is the divisible hull `Γ_v ⊗ ℚ` of the value group of `K`, in which the value group `Γ_w` of an algebraic extension `L` embeds. Here `Γ̃` is the divisible hull of `Γ_w`, Mathlib's `DivisibleHull`, with the order reversed so that the valuation is additive, as in the book: `w(x) ≤ w(y)` if and only if `|y| ≤ |x|` for the multiplicative valuation of Mathlib. For `L / K` algebraic every element of `Γ_w` has a positive multiple in `Γ_v`, so the divisible hulls of `Γ_v` and `Γ_w` are the same group. The definitions take any extension `L`; the book takes `L` algebraic over `K`, for instance an algebraic closure.

The value `w(x)` of `x ≠ 0` is `hullVal W x`, and `hullVal W 0 = 0`; the statements use `hullVal` only at nonzero elements. The distance is defined with `addVal W`, which has `addVal W 0 = ∞`, so `dist(a, K) = ∞` for `a ∈ K`; the book only uses the distance for `a ∉ K`.

An Artin-Schreier defect extension is a property of `ϑ ∈ L` for a valuation ring `W` of `L`: the restriction of `W` to `K` is henselian, `[K(ϑ) : K] = p`, `ϑ^p - ϑ ∈ K`, and the restriction of `W` to `K(ϑ)` is immediate over `K`. Since `[K(ϑ) : K] = d e f = p`, `d = p` is `e = f = 1`. The characteristic `p` of `K` is a hypothesis of the theorems, as `[CharP K p]` with `p` prime. A subgroup `H` of `Γ̃` is convex if `H` is order connected, `Set.OrdConnected`.
-/

open Polynomial

universe u v

namespace Singularity.Monomialization

section Cut

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The cut `δ + β` of Section 4.7, whose lower set is `Λ^L + β`, the set of `γ` with `γ - β ∈ Λ^L`. -/
def cutAdd (δ : LowerSet Γ) (β : Γ) : LowerSet Γ where
  carrier := {γ | γ - β ∈ δ}
  lower' _ _ h hγ := δ.lower (sub_le_sub_right h _) hγ

@[simp]
theorem mem_cutAdd {δ : LowerSet Γ} {β γ : Γ} : γ ∈ cutAdd δ β ↔ γ - β ∈ δ :=
  Iff.rfl

/-- The cut `H^-` of Section 4.7, whose lower set is the set of `γ` with `γ < h` for every `h ∈ H`. The book uses it for a convex subgroup `H`. -/
def convexCut (H : AddSubgroup Γ) : LowerSet Γ where
  carrier := {γ | ∀ h ∈ H, γ < h}
  lower' _ _ h hγ k hk := h.trans_lt (hγ k hk)

omit [IsOrderedAddMonoid Γ] in
@[simp]
theorem mem_convexCut {H : AddSubgroup Γ} {γ : Γ} : γ ∈ convexCut H ↔ ∀ h ∈ H, γ < h :=
  Iff.rfl

omit [IsOrderedAddMonoid Γ] in
/-- For a convex subgroup `H`, `γ < H^-` if and only if `γ < 0` and `γ ∉ H`. -/
theorem mem_convexCut_iff_of_ordConnected {H : AddSubgroup Γ} (hH : (H : Set Γ).OrdConnected)
    {γ : Γ} : γ ∈ convexCut H ↔ γ < 0 ∧ γ ∉ H := by
  rw [mem_convexCut]
  refine ⟨fun h => ⟨h 0 H.zero_mem, fun hγ => lt_irrefl γ (h γ hγ)⟩, fun ⟨hγ, hγH⟩ k hk => ?_⟩
  by_contra hkγ
  exact hγH (hH.out hk H.zero_mem ⟨not_lt.mp hkγ, hγ.le⟩)

variable [Module ℚ Γ] [PosSMulMono ℚ Γ]

/-- The cut `n δ` of Section 4.7, whose lower set is `n Λ^L`, the set of `n γ` with `γ ∈ Λ^L` (`mem_cutNSMul_iff`). It is defined as the set of `γ` with `γ / n ∈ Λ^L`. -/
def cutNSMul (n : ℕ) (δ : LowerSet Γ) : LowerSet Γ where
  carrier := {γ | ((n : ℚ)⁻¹) • γ ∈ δ}
  lower' _ _ h hγ := δ.lower (smul_le_smul_of_nonneg_left h (by positivity)) hγ

omit [IsOrderedAddMonoid Γ] in
theorem mem_cutNSMul_iff {n : ℕ} (hn : n ≠ 0) {δ : LowerSet Γ} {γ : Γ} :
    γ ∈ cutNSMul n δ ↔ ∃ μ ∈ δ, n • μ = γ := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  constructor
  · intro h
    refine ⟨((n : ℚ)⁻¹) • γ, h, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  · rintro ⟨μ, hμ, rfl⟩
    change ((n : ℚ)⁻¹) • (n • μ) ∈ δ
    rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- A `ℚ`-vector space is divisible: `γ = n μ` for some `μ`, for every `n ≠ 0`. -/
theorem exists_nsmul_eq {Γ' : Type*} [AddCommGroup Γ'] [Module ℚ Γ'] {n : ℕ} (hn : n ≠ 0)
    (γ : Γ') : ∃ μ : Γ', n • μ = γ :=
  ⟨((n : ℚ)⁻¹) • γ, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]⟩

end Cut

section Hull

variable {L : Type v} [Field L] (W : ValuationSubring L)

/-- The divisible hull `Γ̃` of the value group `Γ_w` of `W`, with the order of the additive valuation of the book: the order dual of the multiplicative value group of Mathlib, written additively, and made divisible with Mathlib's `DivisibleHull`. -/
abbrev ValueHull : Type v :=
  DivisibleHull (Additive W.ValueGroupˣᵒᵈ)

open Classical in
/-- The value `w(x) ∈ Γ̃` of `x ≠ 0` for the additive valuation `w` of the book. It is `0` at `x = 0`, where the book has `w(0) = ∞` (`addVal`). -/
noncomputable def hullVal (x : L) : ValueHull W :=
  if hx : x = 0 then 0 else
    DivisibleHull.coe (Additive.ofMul (OrderDual.toDual
      (Units.mk0 (W.valuation x) ((Valuation.ne_zero_iff _).mpr hx))))

open Classical in
/-- The additive valuation `w : L → Γ̃ ∪ {∞}` of the book, with `w(0) = ∞`. -/
noncomputable def addVal (x : L) : WithTop (ValueHull W) :=
  if x = 0 then ⊤ else hullVal W x

variable {W}

theorem hullVal_of_ne_zero {x : L} (hx : x ≠ 0) :
    hullVal W x = DivisibleHull.coe (Additive.ofMul (OrderDual.toDual
      (Units.mk0 (W.valuation x) ((Valuation.ne_zero_iff _).mpr hx)))) := by
  simp [hullVal, hx]

theorem addVal_of_ne_zero {x : L} (hx : x ≠ 0) : addVal W x = hullVal W x := by
  simp [addVal, hx]

/-- For nonzero `x` and `y`, `w(x) ≤ w(y)` if and only if `|y| ≤ |x|` for the multiplicative valuation. -/
theorem hullVal_le_hullVal_iff {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    hullVal W x ≤ hullVal W y ↔ W.valuation y ≤ W.valuation x := by
  rw [hullVal_of_ne_zero hx, hullVal_of_ne_zero hy, DivisibleHull.coe, DivisibleHull.coe,
    DivisibleHull.mk_le_mk]
  simp [← Units.val_le_val]

theorem hullVal_lt_hullVal_iff {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    hullVal W x < hullVal W y ↔ W.valuation y < W.valuation x := by
  rw [lt_iff_not_ge, hullVal_le_hullVal_iff hy hx, not_le]

theorem hullVal_eq_hullVal_iff {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    hullVal W x = hullVal W y ↔ W.valuation x = W.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, hullVal_le_hullVal_iff hx hy,
    hullVal_le_hullVal_iff hy hx, and_comm]

@[simp]
theorem hullVal_one : hullVal W (1 : L) = 0 := by
  rw [hullVal_of_ne_zero one_ne_zero]
  have h : Units.mk0 (W.valuation (1 : L)) ((Valuation.ne_zero_iff _).mpr one_ne_zero) = 1 :=
    Units.ext (by simp)
  rw [h, toDual_one, ofMul_one, DivisibleHull.coe, DivisibleHull.mk_zero]

theorem hullVal_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    hullVal W (x * y) = hullVal W x + hullVal W y := by
  rw [hullVal_of_ne_zero hx, hullVal_of_ne_zero hy, hullVal_of_ne_zero (mul_ne_zero hx hy),
    ← DivisibleHull.coe_add, ← ofMul_mul, ← toDual_mul]
  congr 3
  exact Units.ext (by simp)

theorem hullVal_pow {x : L} (hx : x ≠ 0) (n : ℕ) : hullVal W (x ^ n) = n • hullVal W x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hullVal_mul (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem hullVal_inv {x : L} (hx : x ≠ 0) : hullVal W x⁻¹ = -hullVal W x := by
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← hullVal_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, hullVal_one]

theorem hullVal_neg (x : L) : hullVal W (-x) = hullVal W x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  rw [hullVal_eq_hullVal_iff (neg_ne_zero.mpr hx) hx, Valuation.map_neg]

/-- `w(x) < 0` if and only if `|x| > 1`. -/
theorem hullVal_neg_iff {x : L} (hx : x ≠ 0) : hullVal W x < 0 ↔ 1 < W.valuation x := by
  rw [← hullVal_one (W := W), hullVal_lt_hullVal_iff hx one_ne_zero, map_one]

/-- The ultrametric equality: if `w(x) < w(y)`, then `w(x + y) = w(x)`. -/
theorem hullVal_add_eq_of_lt {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (h : hullVal W x < hullVal W y) :
    x + y ≠ 0 ∧ hullVal W (x + y) = hullVal W x := by
  rw [hullVal_lt_hullVal_iff hx hy] at h
  have hv : W.valuation (x + y) = W.valuation x := Valuation.map_add_eq_of_lt_left _ h
  have hxy : x + y ≠ 0 := fun h0 => hx ((Valuation.zero_iff W.valuation).mp (by
    rw [← hv, h0, map_zero]))
  exact ⟨hxy, (hullVal_eq_hullVal_iff hxy hx).mpr hv⟩

/-- Every element `γ` of `Γ̃` has a positive multiple `n γ` which is a value `w(x)`, since `Γ̃` is the divisible hull of the value group. -/
theorem exists_nsmul_eq_hullVal (γ : ValueHull W) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : L, x ≠ 0 ∧ n • γ = hullVal W x := by
  induction γ using DivisibleHull.ind with
  | mk m s =>
    obtain ⟨x, hx⟩ := W.valuation_surjective (OrderDual.ofDual m.toMul : W.ValueGroupˣ)
    have hx0 : x ≠ 0 := fun h0 => (OrderDual.ofDual m.toMul).ne_zero (by rw [← hx, h0, map_zero])
    refine ⟨s, s.pos, x, hx0, ?_⟩
    have hu : Units.mk0 (W.valuation x) ((Valuation.ne_zero_iff _).mpr hx0) =
        OrderDual.ofDual m.toMul := Units.ext hx
    rw [hullVal_of_ne_zero hx0, hu, DivisibleHull.nsmul_mk, DivisibleHull.coe,
      DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
    simp

end Hull

section Distance

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

variable (K W) in
/-- **Definition 4.7.1 (distance).** The distance `dist(a, K)` of `a ∈ L` is the cut of `Γ̃` whose lower set is the smallest initial segment of `Γ̃` containing the values `w(a - c)`, `c ∈ K`: the set of `γ` with `γ ≤ w(a - c)` for some `c ∈ K`. The book uses it for `a ∉ K`. -/
def distanceCut (a : L) : LowerSet (ValueHull W) where
  carrier := {γ | ∃ c : K, (γ : WithTop (ValueHull W)) ≤ addVal W (a - algebraMap K L c)}
  lower' _ _ h := fun ⟨c, hc⟩ => ⟨c, (WithTop.coe_le_coe.mpr h).trans hc⟩

theorem sub_algebraMap_ne_zero {a : L} (ha : a ∉ Set.range (algebraMap K L)) (c : K) :
    a - algebraMap K L c ≠ 0 :=
  fun h => ha ⟨c, (sub_eq_zero.mp h).symm⟩

theorem mem_distanceCut_iff {a : L} (ha : a ∉ Set.range (algebraMap K L)) {γ : ValueHull W} :
    γ ∈ distanceCut K W a ↔ ∃ c : K, γ ≤ hullVal W (a - algebraMap K L c) := by
  change (∃ c : K, _) ↔ _
  simp only [addVal_of_ne_zero (sub_algebraMap_ne_zero ha _), WithTop.coe_le_coe]

/-- **Definition 4.7.1.** `w(a - c) < dist(a, K)` for every `c ∈ K`. -/
theorem hullVal_sub_mem_distanceCut {a : L} (ha : a ∉ Set.range (algebraMap K L)) (c : K) :
    hullVal W (a - algebraMap K L c) ∈ distanceCut K W a :=
  (mem_distanceCut_iff ha).mpr ⟨c, le_rfl⟩

/-- **Definition 4.7.1.** `dist(a, K)` is the least cut `δ` with `w(a - c) < δ` for every `c ∈ K`. -/
theorem distanceCut_le {a : L} (ha : a ∉ Set.range (algebraMap K L)) {δ : LowerSet (ValueHull W)}
    (hδ : ∀ c : K, hullVal W (a - algebraMap K L c) ∈ δ) : distanceCut K W a ≤ δ := by
  intro γ hγ
  obtain ⟨c, hc⟩ := (mem_distanceCut_iff ha).mp hγ
  exact δ.lower hc (hδ c)

/-- The first rule after Definition 4.7.1: `dist(a - c, K) = dist(a, K)` for `c ∈ K`, since `K - c = K`. -/
theorem distanceCut_sub_algebraMap (a : L) (c : K) :
    distanceCut K W (a - algebraMap K L c) = distanceCut K W a :=
  SetLike.ext fun _ => by
    change (∃ c' : K, _) ↔ (∃ c' : K, _)
    exact ⟨fun ⟨c', h⟩ => ⟨c + c', by rwa [map_add, ← sub_sub]⟩,
      fun ⟨c', h⟩ => ⟨c' - c, by rwa [map_sub, sub_sub, add_sub_cancel]⟩⟩

/-- The second rule after Definition 4.7.1: `dist(b a, K) = dist(a, K) + v(b)` for `b ∈ K^×`, since `b K = K` and `w(b a - b c) = v(b) + w(a - c)`. -/
theorem distanceCut_algebraMap_mul {a : L} (ha : a ∉ Set.range (algebraMap K L)) {b : K}
    (hb : b ≠ 0) :
    distanceCut K W (algebraMap K L b * a) =
      cutAdd (distanceCut K W a) (hullVal W (algebraMap K L b)) := by
  have hb' : algebraMap K L b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  have hba : algebraMap K L b * a ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    exact ha ⟨c / b, by rw [map_div₀, hc, mul_div_cancel_left₀ _ hb']⟩
  have key : ∀ c : K, algebraMap K L b * a - algebraMap K L c =
      algebraMap K L b * (a - algebraMap K L (c / b)) := fun c => by
    rw [map_div₀, mul_sub, mul_div_cancel₀ _ hb']
  refine SetLike.ext fun γ => ?_
  rw [mem_cutAdd, mem_distanceCut_iff hba, mem_distanceCut_iff ha]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / b, ?_⟩
    rw [key, hullVal_mul hb' (sub_algebraMap_ne_zero ha _)] at hc
    rwa [sub_le_iff_le_add']
  · rintro ⟨c, hc⟩
    refine ⟨b * c, ?_⟩
    rw [key, mul_div_cancel_left₀ _ hb, hullVal_mul hb' (sub_algebraMap_ne_zero ha _)]
    rwa [sub_le_iff_le_add'] at hc

end Distance

section Defect

variable {K : Type u} {L : Type u} [Field K] [Field L] [Algebra K L]

variable (K) in
/-- **Definition 4.7.2 (Artin-Schreier defect extension).** For a valuation ring `W` of `L` whose restriction `v` to `K` is henselian, `K(ϑ) / K` is an Artin-Schreier defect extension: `[K(ϑ) : K] = p`, `ϑ^p - ϑ ∈ K`, and the restriction of `W` to `K(ϑ)` is immediate over `K`, that is, `d = p`. The book takes `K` of characteristic `p`. -/
structure IsArtinSchreierDefectExtension (W : ValuationSubring L) (p : ℕ) (ϑ : L) : Prop where
  isHenselian : IsHenselian (W.comap (algebraMap K L))
  finrank_adjoin : Module.finrank K (IntermediateField.adjoin K {ϑ}) = p
  sub_mem : ϑ ^ p - ϑ ∈ Set.range (algebraMap K L)
  isImmediate : IsImmediate K (W.comap (algebraMap (IntermediateField.adjoin K {ϑ}) L))

variable (K) in
/-- **Definition 4.7.2, independent defect.** An Artin-Schreier defect extension `K(ϑ) / K` is independent if `dist(ϑ, K) = H^-` for a convex subgroup `H` of `Γ̃`. -/
def IsIndependentDefectExtension (W : ValuationSubring L) (p : ℕ) (ϑ : L) : Prop :=
  IsArtinSchreierDefectExtension K W p ϑ ∧ ∃ H : AddSubgroup (ValueHull W),
    (H : Set (ValueHull W)).OrdConnected ∧ distanceCut K W ϑ = convexCut H

variable (K) in
/-- **Definition 4.7.2, dependent defect.** An Artin-Schreier defect extension `K(ϑ) / K` is dependent if it is not independent: `dist(ϑ, K)` is not `H^-` for any convex subgroup `H` of `Γ̃`. -/
def IsDependentDefectExtension (W : ValuationSubring L) (p : ℕ) (ϑ : L) : Prop :=
  IsArtinSchreierDefectExtension K W p ϑ ∧ ¬∃ H : AddSubgroup (ValueHull W),
    (H : Set (ValueHull W)).OrdConnected ∧ distanceCut K W ϑ = convexCut H

/-- Comparing values along a map of fields: `|a| ≤ |b|` for the restriction `W ∩ A` if and only if `|f(a)| ≤ |f(b)|` for `W`. -/
theorem valuation_comap_le_iff {A : Type*} [Field A] (W : ValuationSubring L) (f : A →+* L)
    (a b : A) :
    (W.comap f).valuation a ≤ (W.comap f).valuation b ↔ W.valuation (f a) ≤ W.valuation (f b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hb' : f b ≠ 0 := (_root_.map_ne_zero f).mpr hb
  rw [← div_le_one₀ ((Valuation.pos_iff _).mpr hb), ← map_div₀,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
    ← ValuationSubring.valuation_le_one_iff, map_div₀, map_div₀,
    div_le_one₀ ((Valuation.pos_iff _).mpr hb')]

/-- Theorem 4.6.4(a) with the values `hullVal`: if the restriction of `W` to an intermediate field `F` is immediate over `K`, then for `x ∈ F` outside `K` the set `w(x - K)` has no largest element. -/
theorem exists_hullVal_sub_lt_of_isImmediate {W : ValuationSubring L} {F : IntermediateField K L}
    (hF : IsImmediate K (W.comap (algebraMap F L))) {x : L} (hx : x ∈ F)
    (hxK : x ∉ Set.range (algebraMap K L)) (c : K) :
    ∃ c' : K, hullVal W (x - algebraMap K L c) < hullVal W (x - algebraMap K L c') := by
  have hgL : ∀ c : K, algebraMap F L (⟨x, hx⟩ - algebraMap K F c) = x - algebraMap K L c :=
    fun c => by
      rw [map_sub, ← IsScalarTower.algebraMap_apply]
      rfl
  have hg : (⟨x, hx⟩ : F) ∉ Set.range (algebraMap K F) := fun ⟨d, hd⟩ => hxK ⟨d, by
    rw [IsScalarTower.algebraMap_apply K F L, hd]
    rfl⟩
  obtain ⟨c', hc'⟩ := exists_valuation_sub_lt hF hg c
  refine ⟨c', ?_⟩
  rw [← not_le, valuation_comap_le_iff, hgL, hgL, not_le] at hc'
  exact (hullVal_lt_hullVal_iff (sub_algebraMap_ne_zero hxK c)
    (sub_algebraMap_ne_zero hxK c')).mpr hc'

/-- If `ϑ ∉ K` and `ϑ^p - ϑ = a ∈ K` in characteristic `p`, then `T^p - T - a` is irreducible, so `[K(ϑ) : K] = p`: a root `x ∈ K` would make `ϑ - x` a root of `T^p - T`, an element of the prime field. -/
theorem finrank_adjoin_eq_of_sub_mem {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ϑ : L}
    (hϑK : ϑ ∉ Set.range (algebraMap K L)) {a : K} (ha : algebraMap K L a = ϑ ^ p - ϑ) :
    Module.finrank K (IntermediateField.adjoin K {ϑ}) = p := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hϑroot : ϑ ^ p - ϑ - algebraMap K L a = 0 := by rw [ha, sub_self]
  have hirr : Irreducible (artinSchreierPoly p a) := by
    refine artinSchreierPoly_irreducible p fun x hx => hϑK ?_
    have hxroot : algebraMap K L x ^ p - algebraMap K L x - algebraMap K L a = 0 := by
      rw [← map_pow, ← map_sub, ← map_sub, hx, map_zero]
    have hy := sub_pow_eq_sub_of_artinSchreier p hϑroot hxroot
    have h0root : (0 : L) ^ p - 0 - 0 = 0 := by rw [zero_pow hp.out.ne_zero, sub_self, sub_self]
    have hmem : ϑ - algebraMap K L x ∈ (artinSchreierPoly p (0 : L)).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots (artinSchreierPoly_monic p (0 : L)).ne_zero, IsRoot.def,
        eval_artinSchreierPoly, hy, sub_self, sub_zero]
    rw [artinSchreierPoly_roots_toFinset p h0root] at hmem
    obtain ⟨n, -, hn⟩ := Finset.mem_image.mp hmem
    exact ⟨x + n, by rw [map_add, map_natCast, ← zero_add (n : L), hn, add_sub_cancel]⟩
  have hroot : aeval ϑ (artinSchreierPoly p a) = 0 := by
    rw [artinSchreierPoly, map_sub, map_sub, map_pow, aeval_X, aeval_C]
    exact hϑroot
  have hmon := artinSchreierPoly_monic p a
  have hint : IsIntegral K ϑ := ⟨_, hmon, by rwa [← aeval_def]⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon,
    artinSchreierPoly_natDegree]

/-- After Definition 4.7.2: `dist(i a + c, K) = dist(a, K)` for `c ∈ K` and `i ≠ 0` in the prime field `𝔽_p`, that is, `i^p = i`. Here `w(i) = 0` since `i^(p-1) = 1`. -/
theorem distanceCut_mul_add {W : ValuationSubring L} {p : ℕ} [hp : Fact p.Prime] {a : L}
    (ha : a ∉ Set.range (algebraMap K L)) {i : K} (hi0 : i ≠ 0) (hip : i ^ p = i) (c : K) :
    distanceCut K W (algebraMap K L i * a + algebraMap K L c) = distanceCut K W a := by
  have hi : algebraMap K L i ≠ 0 := (_root_.map_ne_zero _).mpr hi0
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hv : hullVal W (algebraMap K L i) = 0 := by
    have h1 : i ^ (p - 1) = 1 :=
      mul_right_cancel₀ hi0 (by rw [pow_sub_one_mul hp.out.ne_zero, hip, one_mul])
    have h2 := hullVal_pow (W := W) hi (p - 1)
    rw [← map_pow, h1, map_one, hullVal_one] at h2
    exact le_antisymm ((nsmul_le_nsmul_iff_right hp1).mp (by rw [← h2, nsmul_zero]))
      ((nsmul_le_nsmul_iff_right hp1).mp (by rw [← h2, nsmul_zero]))
  rw [← sub_neg_eq_add, ← map_neg, distanceCut_sub_algebraMap, distanceCut_algebraMap_mul ha hi0,
    hv]
  exact SetLike.ext fun γ => by rw [mem_cutAdd, sub_zero]

namespace IsArtinSchreierDefectExtension

variable {W : ValuationSubring L} {p : ℕ} [hp : Fact p.Prime] {ϑ : L}

theorem not_mem_range (h : IsArtinSchreierDefectExtension K W p ϑ) :
    ϑ ∉ Set.range (algebraMap K L) := by
  intro hϑ
  have h1 : IntermediateField.adjoin K {ϑ} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.mem_bot.mpr hϑ)
  have h2 := h.finrank_adjoin
  rw [h1, IntermediateField.finrank_bot] at h2
  exact hp.out.one_lt.ne h2

theorem finiteDimensional (h : IsArtinSchreierDefectExtension K W p ϑ) :
    FiniteDimensional K (IntermediateField.adjoin K {ϑ}) :=
  Module.finite_of_finrank_pos (by rw [h.finrank_adjoin]; exact hp.out.pos)

theorem isIntegral (h : IsArtinSchreierDefectExtension K W p ϑ) : IsIntegral K ϑ := by
  have := h.finiteDimensional
  have hg : IsIntegral K (IntermediateField.AdjoinSimple.gen K ϑ) := Algebra.IsIntegral.isIntegral _
  simpa using hg.map (IsScalarTower.toAlgHom K (IntermediateField.adjoin K {ϑ}) L)

variable [CharP K p]

/-- The minimal polynomial of `ϑ` is the Artin-Schreier polynomial `T^p - T - a`, `a = ϑ^p - ϑ`. -/
theorem minpoly_eq (h : IsArtinSchreierDefectExtension K W p ϑ) {a : K}
    (ha : algebraMap K L a = ϑ ^ p - ϑ) : minpoly K ϑ = artinSchreierPoly p a := by
  have hint := h.isIntegral
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (artinSchreierPoly_monic p a) (minpoly.dvd K ϑ ?_) ?_).symm
  · simp [artinSchreierPoly, ha]
  · rw [artinSchreierPoly_natDegree, ← IntermediateField.adjoin.finrank hint, h.finrank_adjoin]

/-- The `K`-embedding `τ` of `K(ϑ)` into `L` with `τ(ϑ) = ϑ + 1`. It exists because `T^p - T - (ϑ^p - ϑ)` is the minimal polynomial of `ϑ` and has the root `ϑ + 1`. -/
theorem exists_algHom_gen (h : IsArtinSchreierDefectExtension K W p ϑ) :
    ∃ τ : IntermediateField.adjoin K {ϑ} →ₐ[K] L,
      τ (IntermediateField.AdjoinSimple.gen K ϑ) = ϑ + 1 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a, ha⟩ := h.sub_mem
  let pb := IntermediateField.adjoin.powerBasis h.isIntegral
  have hroot : aeval (ϑ + 1) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, h.minpoly_eq ha]
    simp [artinSchreierPoly, add_pow_char, ha]
  exact ⟨pb.lift (ϑ + 1) hroot, pb.lift_gen (ϑ + 1) hroot⟩

/-- **Theorem 4.7.3(a).** If `K(ϑ) / K` is an Artin-Schreier defect extension, then `w(ϑ - c) < 0` for every `c ∈ K`. -/
theorem hullVal_sub_neg (h : IsArtinSchreierDefectExtension K W p ϑ) (c : K) :
    hullVal W (ϑ - algebraMap K L c) < 0 := by
  set F := IntermediateField.adjoin K {ϑ}
  have := h.finiteDimensional
  set g := IntermediateField.AdjoinSimple.gen K ϑ
  have hgL : ∀ c : K, algebraMap F L (g - algebraMap K F c) = ϑ - algebraMap K L c := fun c => by
    rw [map_sub, IntermediateField.AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  -- the embedding `τ` of `K(ϑ)` with `τ(ϑ) = ϑ + 1`
  obtain ⟨τ, hτgen⟩ := h.exists_algHom_gen
  have hτ : ∀ c : K, τ (g - algebraMap K F c) = ϑ + 1 - algebraMap K L c := fun c => by
    rw [map_sub, AlgHom.commutes]
    congr 1
  -- `W` pulled back along `τ` is the restriction of `W` to `K(ϑ)`
  obtain ⟨W₀, -, huniq⟩ := h.isHenselian F inferInstance
  have hext : W.comap (τ : F →+* L) = W.comap (algebraMap F L) := by
    have h1 : IsExtension (W.comap (algebraMap K L)) (W.comap (algebraMap F L)) := by
      unfold IsExtension
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    rw [huniq _ h1]
    refine huniq _ ?_
    show (W.comap (τ : F →+* L)).comap (algebraMap K F) = W.comap (algebraMap K L)
    rw [ValuationSubring.comap_comap, AlgHom.comp_algebraMap]
  have hlt : ∀ y : F, W.valuation (τ y) < 1 ↔ W.valuation (algebraMap F L y) < 1 := fun y => by
    have h1 := valuation_comap_le_iff W (τ : F →+* L) 1 y
    have h2 := valuation_comap_le_iff W (algebraMap F L) 1 y
    rw [hext] at h1
    simp only [map_one, RingHom.coe_coe] at h1 h2
    rw [← not_le, ← not_le, ← h1, h2]
  -- the case `w(ϑ - c) > 0`
  have hpos : ∀ c : K, ¬W.valuation (ϑ - algebraMap K L c) < 1 := fun c hc => by
    have hc' : W.valuation (ϑ + 1 - algebraMap K L c) < 1 := by
      rw [← hτ c, hlt, hgL c]
      exact hc
    have h1 := Valuation.map_sub_lt W.valuation hc' hc
    rw [show ϑ + 1 - algebraMap K L c - (ϑ - algebraMap K L c) = 1 by ring, map_one] at h1
    exact lt_irrefl _ h1
  -- the case `w(ϑ - c) = 0`
  have hzero : ∀ c : K, W.valuation (ϑ - algebraMap K L c) ≠ 1 := fun c hc => by
    have hc' : (W.comap (algebraMap F L)).valuation (g - algebraMap K F c) = 1 := by
      have h1 := valuation_comap_le_iff W (algebraMap F L) (g - algebraMap K F c) 1
      have h2 := valuation_comap_le_iff W (algebraMap F L) 1 (g - algebraMap K F c)
      simp only [hgL, hc, map_one] at h1 h2
      exact le_antisymm (h1.mpr le_rfl) (h2.mpr le_rfl)
    obtain ⟨u, hu⟩ := exists_valuation_sub_lt_one h.isImmediate.2 hc'
    refine hpos (c + u) ?_
    rw [← map_one (W.comap (algebraMap F L)).valuation, ← not_le, valuation_comap_le_iff,
      not_le, map_sub, hgL, map_one] at hu
    rw [map_add, ← sub_sub, IsScalarTower.algebraMap_apply K F L u]
    exact hu
  have hne := sub_algebraMap_ne_zero h.not_mem_range c
  rw [hullVal_neg_iff hne]
  exact lt_of_le_of_ne (not_lt.mp (hpos c)) (hzero c).symm

omit [CharP K p] in
/-- **Theorem 4.7.3(a).** If `K(ϑ) / K` is an Artin-Schreier defect extension, then `w(ϑ - K)` has no largest element. -/
theorem exists_hullVal_sub_lt (h : IsArtinSchreierDefectExtension K W p ϑ) (c : K) :
    ∃ c' : K, hullVal W (ϑ - algebraMap K L c) < hullVal W (ϑ - algebraMap K L c') :=
  exists_hullVal_sub_lt_of_isImmediate h.isImmediate
    (IntermediateField.mem_adjoin_simple_self K ϑ) h.not_mem_range c

/-- **Theorem 4.7.3(a).** If `K(ϑ) / K` is an Artin-Schreier defect extension, then `dist(ϑ, K) ≤ 0^-`. -/
theorem distanceCut_le_Iio (h : IsArtinSchreierDefectExtension K W p ϑ) :
    distanceCut K W ϑ ≤ LowerSet.Iio 0 := by
  intro γ hγ
  obtain ⟨c, hc⟩ := (mem_distanceCut_iff h.not_mem_range).mp hγ
  exact hc.trans_lt (h.hullVal_sub_neg c)

/-- After Definition 4.7.2: if `K(ϑ') = K(ϑ)` with `ϑ'^p - ϑ' ∈ K`, then `ϑ' = i ϑ + c` with `c ∈ K` and `i ≠ 0` in the prime field `𝔽_p`, that is, `i^p = i`. As in the book, `τ(ϑ')` is a root of the Artin-Schreier polynomial of `ϑ'`, so `τ(ϑ') = ϑ' + i`, and `z = ϑ' - i ϑ` is fixed by `τ`. If `z ∉ K`, then `K(z) = K(ϑ)` since `p` is prime, so `τ` is the identity of `K(ϑ)`, which is false since `τ(ϑ) = ϑ + 1`. The book says instead that `τ` generates the Galois group. -/
theorem exists_eq_mul_add (h : IsArtinSchreierDefectExtension K W p ϑ) {ϑ' : L}
    (hE : IntermediateField.adjoin K {ϑ'} = IntermediateField.adjoin K {ϑ})
    (hϑ' : ϑ' ^ p - ϑ' ∈ Set.range (algebraMap K L)) :
    ∃ i c : K, i ≠ 0 ∧ i ^ p = i ∧ ϑ' = algebraMap K L i * ϑ + algebraMap K L c := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have := h.finiteDimensional
  set E := IntermediateField.adjoin K {ϑ}
  obtain ⟨τ, hτ⟩ := h.exists_algHom_gen
  -- an element of `K(ϑ)` fixed by `τ` lies in `K`
  have hfix : ∀ z : E, τ z = algebraMap E L z →
      algebraMap E L z ∈ Set.range (algebraMap K L) := fun z hτz => by
    have hle : IntermediateField.adjoin K {algebraMap E L z} ≤ E :=
      IntermediateField.adjoin_simple_le_iff.mpr z.2
    have hdvd := IntermediateField.finrank_dvd_of_le_right hle
    rw [h.finrank_adjoin] at hdvd
    rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hpz
    · exact IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp
        (IntermediateField.finrank_eq_one_iff.mp h1))
    · exfalso
      have hEz : E = IntermediateField.adjoin K {algebraMap E L z} :=
        (IntermediateField.eq_of_le_of_finrank_eq hle (by rw [hpz, h.finrank_adjoin])).symm
      have hτE : τ = E.val := IntermediateField.algHom_ext_of_eq_adjoin K hEz fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hτz
      have h1 := hτ
      rw [hτE] at h1
      simp at h1
  -- `τ(ϑ') = ϑ' + n` with `n ∈ 𝔽_p`
  obtain ⟨a', ha'⟩ := hϑ'
  have hmem : ϑ' ∈ E := hE ▸ IntermediateField.mem_adjoin_simple_self K ϑ'
  obtain ⟨y, hyL⟩ : ∃ y : E, algebraMap E L y = ϑ' := ⟨⟨ϑ', hmem⟩, rfl⟩
  have hy : y ^ p - y = algebraMap K E a' := (algebraMap E L).injective (by
    rw [map_sub, map_pow, hyL, ← IsScalarTower.algebraMap_apply, ha'])
  have hτy : τ y ^ p - τ y - algebraMap K L a' = 0 := by
    rw [← map_pow, ← map_sub, hy, AlgHom.commutes, sub_self]
  have hϑ'root : ϑ' ^ p - ϑ' - algebraMap K L a' = 0 := by rw [ha', sub_self]
  have hj := sub_pow_eq_sub_of_artinSchreier p hτy hϑ'root
  have h0root : (0 : L) ^ p - 0 - 0 = 0 := by rw [zero_pow hp.out.ne_zero, sub_self, sub_self]
  have hmemj : τ y - ϑ' ∈ (artinSchreierPoly p (0 : L)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (artinSchreierPoly_monic p (0 : L)).ne_zero, IsRoot.def,
      eval_artinSchreierPoly, hj, sub_self, sub_zero]
  rw [artinSchreierPoly_roots_toFinset p h0root] at hmemj
  obtain ⟨n, -, hn⟩ := Finset.mem_image.mp hmemj
  have hτy' : τ y = ϑ' + n := by
    rw [zero_add] at hn
    rw [hn]
    ring
  -- `ϑ' - n ϑ` is fixed by `τ`
  obtain ⟨z, hz⟩ : ∃ z : E, z = y - algebraMap K E n * IntermediateField.AdjoinSimple.gen K ϑ :=
    ⟨_, rfl⟩
  have hzL : algebraMap E L z = ϑ' - algebraMap K L n * ϑ := by
    rw [hz, map_sub, map_mul, hyL, ← IsScalarTower.algebraMap_apply,
      IntermediateField.AdjoinSimple.algebraMap_gen]
  have hτz : τ z = algebraMap E L z := by
    rw [hzL, hz, map_sub, map_mul, AlgHom.commutes, hτ, hτy', map_natCast]
    ring
  obtain ⟨c, hc⟩ := hfix z hτz
  refine ⟨n, c, fun hn0 => ?_, by rw [← frobenius_def, map_natCast], by rw [hc, hzL]; ring⟩
  -- if `n = 0`, then `τ` fixes `ϑ'`, so `ϑ' ∈ K`, which is false since `[K(ϑ') : K] = p`
  rw [← map_natCast (algebraMap K L), hn0, map_zero, add_zero, ← hyL] at hτy'
  obtain ⟨c', hc'⟩ := hfix y hτy'
  have h1 : IntermediateField.adjoin K {ϑ'} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr
      (IntermediateField.mem_bot.mpr ⟨c', hc'.trans hyL⟩)
  have h2 : Module.finrank K (IntermediateField.adjoin K {ϑ'}) = p := by
    rw [hE]
    exact h.finrank_adjoin
  rw [h1, IntermediateField.finrank_bot] at h2
  exact hp.out.one_lt.ne h2

omit hp [CharP K p] in
/-- Another generator `ϑ'` of `K(ϑ)` with `ϑ'^p - ϑ' ∈ K` gives the same Artin-Schreier defect extension. -/
theorem of_adjoin_eq (h : IsArtinSchreierDefectExtension K W p ϑ) {ϑ' : L}
    (hE : IntermediateField.adjoin K {ϑ'} = IntermediateField.adjoin K {ϑ})
    (hϑ' : ϑ' ^ p - ϑ' ∈ Set.range (algebraMap K L)) :
    IsArtinSchreierDefectExtension K W p ϑ' where
  isHenselian := h.isHenselian
  finrank_adjoin := by
    rw [hE]
    exact h.finrank_adjoin
  sub_mem := hϑ'
  isImmediate := by
    rw [hE]
    exact h.isImmediate

/-- **Definition 4.7.2 does not depend on the generator.** If `K(ϑ') = K(ϑ)` with `ϑ'^p - ϑ' ∈ K`, then `dist(ϑ', K) = dist(ϑ, K)`, since `ϑ' = i ϑ + c` (`exists_eq_mul_add`, `distanceCut_mul_add`). -/
theorem distanceCut_eq_of_adjoin_eq (h : IsArtinSchreierDefectExtension K W p ϑ) {ϑ' : L}
    (hE : IntermediateField.adjoin K {ϑ'} = IntermediateField.adjoin K {ϑ})
    (hϑ' : ϑ' ^ p - ϑ' ∈ Set.range (algebraMap K L)) :
    distanceCut K W ϑ' = distanceCut K W ϑ := by
  obtain ⟨i, c, hi0, hip, rfl⟩ := h.exists_eq_mul_add hE hϑ'
  exact distanceCut_mul_add h.not_mem_range hi0 hip c

/-- **Definition 4.7.2 does not depend on the generator.** If `K(ϑ') = K(ϑ)` with `ϑ'^p - ϑ' ∈ K`, then `K(ϑ') / K` is independent if and only if `K(ϑ) / K` is. -/
theorem isIndependentDefectExtension_iff_of_adjoin_eq
    (h : IsArtinSchreierDefectExtension K W p ϑ) {ϑ' : L}
    (hE : IntermediateField.adjoin K {ϑ'} = IntermediateField.adjoin K {ϑ})
    (hϑ' : ϑ' ^ p - ϑ' ∈ Set.range (algebraMap K L)) :
    IsIndependentDefectExtension K W p ϑ' ↔ IsIndependentDefectExtension K W p ϑ := by
  unfold IsIndependentDefectExtension
  rw [h.distanceCut_eq_of_adjoin_eq hE hϑ']
  exact and_congr_left fun _ => iff_of_true (h.of_adjoin_eq hE hϑ') h

/-- **Definition 4.7.2 does not depend on the generator.** If `K(ϑ') = K(ϑ)` with `ϑ'^p - ϑ' ∈ K`, then `K(ϑ') / K` is dependent if and only if `K(ϑ) / K` is. -/
theorem isDependentDefectExtension_iff_of_adjoin_eq
    (h : IsArtinSchreierDefectExtension K W p ϑ) {ϑ' : L}
    (hE : IntermediateField.adjoin K {ϑ'} = IntermediateField.adjoin K {ϑ})
    (hϑ' : ϑ' ^ p - ϑ' ∈ Set.range (algebraMap K L)) :
    IsDependentDefectExtension K W p ϑ' ↔ IsDependentDefectExtension K W p ϑ := by
  unfold IsDependentDefectExtension
  rw [h.distanceCut_eq_of_adjoin_eq hE hϑ']
  exact and_congr_left fun _ => iff_of_true (h.of_adjoin_eq hE hϑ') h

end IsArtinSchreierDefectExtension

end Defect

end Singularity.Monomialization
