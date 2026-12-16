/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.CompMul
import Singularity.Flows.Proof.Level.FibreEquiv
import Singularity.Flows.Proof.Level.Terminal

/-!
# Composition of power series is associative, and deck transformations compose

This file is part L3b of item F23 of the plan for Statement F (issue #1434). Over a spherically
complete field, composition of power series is associative
(`Singularity.Polydisc.comp_compFamily`), the composition `δ' ∘ δ` (`Singularity.Polydisc.compFamily`) of two automorphisms
of the closed unit polydisc is one
(`Singularity.Polydisc.IsUnitPolydiscAutomorphism.compFamily`), and the composition of two deck
transformations of a power series model is a deck transformation
(`Singularity.Model.PowerSeriesModel.IsDeckTransformation.compFamily`). This is the field
`compFamily` of the deck properties
(`Singularity.Model.PowerSeriesModel.DeckProperties`).

## Main results

* `Singularity.Polydisc.comp_finsuppProd`: `(δ'^x) ∘ δ = (δ' ∘ δ)^x`.
* `Singularity.Polydisc.comp_compFamily`: `f ∘ (δ' ∘ δ) = (f ∘ δ') ∘ δ`.
* `Finsupp.exists_eq_single_of_degree_eq_one`: an exponent of degree `1` is a variable.
* `Singularity.Polydisc.valuation_det_linear_compFamily_sub_lt`: the determinant of the linear
  part of `δ' ∘ δ` is close to `det L(δ') det L(δ)`.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.compFamily`: automorphisms of the closed unit
  polydisc compose.
* `Singularity.Model.PowerSeriesModel.IsDeckTransformation.compFamily`: deck transformations
  compose.

## Proof

The associativity is proved coefficientwise, by summing the family `a_x (δ'^x)_v (δ^v)_u` over
pairs `(x, v)` first over `v` and then over `x`. With weight `s^2` for `δ` and `s` for `δ'`, where
`s < 1` bounds the constant terms, its terms are at most a constant times `s^(|x| + |v|)`, so the
family tends to `0`.

For the automorphisms, let `s < 1` bound the constant terms of `δ`. The coefficients of `δ' ∘ δ` are sums of products of
integral coefficients, so they are integral. Its constant terms are sums of the constant term of
`δ'` and of terms of absolute value at most `s`. Its linear part is `L(δ') L(δ) + Δ`, where `Δ`
collects the terms `a_v (δ^v)_(e_b)` with `|v| ≠ 1`, which vanish for `v = 0` and are at most
`s^(|v| - 1) ≤ s` otherwise. Hence the determinant of the linear part is within `s` of
`det L(δ') det L(δ)`, which has absolute value `1`, so it has absolute value `1` too.

For deck transformations, the base map and the sup norms of the combinations
`∑_s c_s(X) Φ(h_s)` are kept by `δ'` and then by `δ`, since `f ∘ (δ' ∘ δ) = (f ∘ δ') ∘ δ`
(`Singularity.Polydisc.comp_compFamily`), and `f ∘ δ'` is bounded when `f` is.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Finsupp

/-- An exponent of degree `1` is a variable. -/
theorem exists_eq_single_of_degree_eq_one {σ : Type*} {v : σ →₀ ℕ} (h : v.degree = 1) :
    ∃ i, v = single i 1 := by
  classical
  have hc : Multiset.card (toMultiset v) = 1 := by
    rw [card_toMultiset, ← h, degree_apply]
    rfl
  obtain ⟨i, hi⟩ := Multiset.card_eq_one.1 hc
  exact ⟨i, by rw [← toMultiset_toFinsupp v, hi, Multiset.toFinsupp_singleton]⟩

end Finsupp

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Monomials of a composite.** `(δ'^x) ∘ δ = (δ' ∘ δ)^x` for an integral family `δ'`. -/
theorem comp_finsuppProd (hsc : IsSphericallyComplete w) {δ δ' : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    (hδ' : ∀ m, HasIntegralCoeffs w (δ' m)) (x : Fin j →₀ ℕ) :
    comp w δ (x.prod fun i e => δ' i ^ e) = x.prod fun i e => compFamily w δ δ' i ^ e := by
  rw [Finsupp.prod, comp_prod hsc hδ hδ0 _ fun i _ => (hδ' i).pow _, Finsupp.prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := comp_prod hsc hδ hδ0 (Finset.range (x i)) fun _ _ => hδ' i
  simp only [Finset.prod_const, Finset.card_range] at h
  exact h

/-- **Associativity.** For integral families `δ` and `δ'` with constant terms in the open unit disc
and a bounded series `f`, `f ∘ (δ' ∘ δ) = (f ∘ δ') ∘ δ`. -/
theorem comp_compFamily (hsc : IsSphericallyComplete w) {δ δ' : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    (hδ' : ∀ m, HasIntegralCoeffs w (δ' m)) (hδ'0 : ∀ m, w (constantCoeff (δ' m)) < 1)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    comp w (compFamily w δ δ') f = comp w δ (comp w δ' f) := by
  classical
  ext u
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨s, hs0, hs1, hs⟩ := InOpenUnitPolydisc.exists_le_sq (w := w)
    (z := Sum.elim (fun m => constantCoeff (δ m)) fun m => constantCoeff (δ' m))
    fun i => by cases i <;> simp [hδ0, hδ'0]
  have hs2 : s ^ 2 ≤ s := pow_le_of_le_one zero_le hs1.le two_ne_zero
  -- the weight of `δ` is `s^2`, that of `δ'` is `s`
  have hmon := valuation_coeff_finsuppProd_mul_pow_le fun m =>
    valuation_coeff_mul_pow_le_of_integral (hs2.trans hs1.le) (hδ m) (hs (Sum.inl m))
  let k : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) → P := fun y =>
    coeff y.1 f * coeff y.2 (y.1.prod fun i e => δ' i ^ e) * coeff u (y.2.prod fun i e => δ i ^ e)
  have hk : TendsToZero w k := by
    refine tendsToZero_of_mul_le_pow (fun y => y.1.degree + y.2.degree) (fun N =>
      ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
        fun y hy => ⟨le_trans (Nat.le_add_right _ _) hy, le_trans (Nat.le_add_left _ _) hy⟩)
      (pow_pos (pow_pos hs0 2) u.degree) hs1 (C := C) fun y => ?_
    refine le_of_mul_le_mul_right ?_ (pow_pos hs0 y.2.degree)
    calc w (k y) * (s ^ 2) ^ u.degree * s ^ y.2.degree =
          (w (coeff y.1 f * coeff y.2 (y.1.prod fun i e => δ' i ^ e)) * s ^ y.2.degree) *
            (w (coeff u (y.2.prod fun i e => δ i ^ e)) * (s ^ 2) ^ u.degree) := by
          simp only [k, map_mul]; ring
      _ ≤ (C * s ^ y.1.degree) * (s ^ 2) ^ y.2.degree :=
          mul_le_mul (valuation_coeff_mul_coeff_mul_pow_le hs1.le hδ'
            (fun m => (hs (Sum.inr m)).trans hs2) hC y.2 y.1) (hmon y.2 u) zero_le zero_le
      _ = C * s ^ (y.1.degree + y.2.degree) * s ^ y.2.degree := by ring
  obtain ⟨Y, hY⟩ := hk.exists_hasValuedSum hsc
  have h1 : HasValuedSum w
      (fun x => coeff x f * coeff u (x.prod fun i e => compFamily w δ δ' i ^ e)) Y :=
    hY.prod_fst hk fun x => by
      have := (hasValuedSum_coeff_comp hsc hδ hδ0
        (HasIntegralCoeffs.finsuppProd hδ' x).isUnitBounded u).mul_left (coeff x f)
      rw [comp_finsuppProd hsc hδ hδ0 hδ' x] at this
      exact this.congr fun v => (mul_assoc _ _ _).symm
  have h2 : HasValuedSum w
      (fun v => coeff v (comp w δ' f) * coeff u (v.prod fun i e => δ i ^ e)) Y :=
    hY.prod_snd hk fun v => (hasValuedSum_coeff_comp hsc hδ' hδ'0 hf v).mul_right _
  rw [(hasValuedSum_coeff_comp hsc hδ hδ0 (hf.comp hδ') u).unique h2]
  change valuedSum w _ = Y
  exact h1.valuedSum_eq

/-- **The linear part of a composition.** Over a spherically complete field, for integral
families `δ` and `δ'` whose constant terms of `δ` lie in the open unit disc, the determinant of the
linear part of `δ' ∘ δ` is within distance `< 1` of `det L(δ') det L(δ)`. -/
theorem valuation_det_linear_compFamily_sub_lt (hsc : IsSphericallyComplete w)
    {δ δ' : Fin j → MvPowerSeries (Fin j) P} (hδi : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) (hδ'i : ∀ m, HasIntegralCoeffs w (δ' m)) :
    w ((Matrix.of fun a b => coeff (Finsupp.single b 1) (Polydisc.compFamily w δ δ' a)).det -
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ' a)).det *
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ a)).det) < 1 := by
  classical
  obtain ⟨s, hs0, hs1, hs⟩ := InOpenUnitPolydisc.exists_le_sq (w := w)
    (z := fun m => constantCoeff (δ m)) hδ0
  have hs' : ∀ m, w (constantCoeff (δ m)) ≤ s :=
    fun m => (hs m).trans (pow_le_of_le_one zero_le hs1.le two_ne_zero)
  have hmon := valuation_coeff_finsuppProd_mul_pow_le fun m =>
    valuation_coeff_mul_pow_le_of_integral hs1.le (hδi m) (hs' m)
  have hsum := fun a => hasValuedSum_coeff_comp hsc hδi hδ0 (hδ'i a).isUnitBounded
  set L : (Fin j → MvPowerSeries (Fin j) P) → Matrix (Fin j) (Fin j) P :=
    fun τ => Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a) with hL
  change w ((L (Polydisc.compFamily w δ δ')).det - (L δ').det * (L δ).det) < 1
  have hA : ∀ a b, w ((L δ' * L δ) a b) ≤ 1 := fun a b => by
    simp only [hL, Matrix.mul_apply, Matrix.of_apply]
    exact w.map_sum_le fun i _ => by
      rw [map_mul]
      exact mul_le_one' (hδ'i a _) (hδi i _)
  have hΔ : ∀ a b, w ((L (Polydisc.compFamily w δ δ') - L δ' * L δ) a b) ≤ s * 1 := fun a b => by
    have hS : ∑ v ∈ Finset.univ.image fun i => Finsupp.single i 1,
        coeff v (δ' a) * coeff (Finsupp.single b 1) (v.prod fun i e => δ i ^ e) =
        (L δ' * L δ) a b := by
      rw [Finset.sum_image fun i _ i' _ h => Finsupp.single_left_injective one_ne_zero h]
      simp [hL, Matrix.mul_apply, Finsupp.prod_single_index]
    rw [mul_one, Matrix.sub_apply, ← hS]
    refine (hsum a _).valuation_sub_sum_le _ fun v hv => ?_
    rw [map_mul]
    refine (mul_le_mul (hδ'i a v) ?_ zero_le zero_le).trans_eq (one_mul s)
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [coeff_one]
    have hd : 2 ≤ v.degree := by
      by_contra hlt
      have h1 : v.degree = 1 := by
        have : v.degree ≠ 0 := fun h => hv0 ((Finsupp.degree_eq_zero_iff v).1 h)
        omega
      obtain ⟨i, rfl⟩ := Finsupp.exists_eq_single_of_degree_eq_one h1
      exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have := hmon v (Finsupp.single b 1)
    rw [Finsupp.degree_single, pow_one] at this
    refine le_of_mul_le_mul_right (this.trans ?_) hs0
    calc s ^ v.degree ≤ s ^ 2 := pow_le_pow_of_le_one zero_le hs1.le hd
      _ = s * s := sq s
  have hdet := Model.valuation_det_add_sub_det_le (w := w) (L δ' * L δ)
    (L (Polydisc.compFamily w δ δ') - L δ' * L δ) (fun _ => 1) hs1.le hA hΔ
  simp only [add_sub_cancel, Finset.prod_const_one, mul_one] at hdet
  rw [← Matrix.det_mul]
  exact hdet.trans_lt hs1

/-- **Automorphisms compose.** Over a spherically complete field, the composition `δ' ∘ δ` of two
automorphisms of the closed unit polydisc is an automorphism of the closed unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.compFamily (hsc : IsSphericallyComplete w)
    {δ δ' : Fin j → MvPowerSeries (Fin j) P} (hδ : IsUnitPolydiscAutomorphism w δ)
    (hδ' : IsUnitPolydiscAutomorphism w δ') :
    IsUnitPolydiscAutomorphism w (Polydisc.compFamily w δ δ') := by
  classical
  have hδi : ∀ m, HasIntegralCoeffs w (δ m) := fun m => hδ.1 m
  have hδ'i : ∀ m, HasIntegralCoeffs w (δ' m) := fun m => hδ'.1 m
  obtain ⟨s, -, hs1, hs⟩ := InOpenUnitPolydisc.exists_le_sq (w := w)
    (z := fun m => constantCoeff (δ m)) hδ.2.1
  have hs' : ∀ m, w (constantCoeff (δ m)) ≤ s :=
    fun m => (hs m).trans (pow_le_of_le_one zero_le hs1.le two_ne_zero)
  have hmon := valuation_coeff_finsuppProd_mul_pow_le fun m =>
    valuation_coeff_mul_pow_le_of_integral hs1.le (hδi m) (hs' m)
  have hsum := fun a => hasValuedSum_coeff_comp hsc hδi hδ.2.1 (hδ'i a).isUnitBounded
  refine ⟨fun a => HasIntegralCoeffs.comp hδi (hδ'i a), fun a => ?_, ?_⟩
  · -- the constant term
    rw [← coeff_zero_eq_constantCoeff_apply]
    refine ((hsum a 0).valuation_le (C := max (w (constantCoeff (δ' a))) s) fun v => ?_).trans_lt
      (max_lt (hδ'.2.1 a) hs1)
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [map_mul]
      have := hmon v 0
      rw [map_zero, pow_zero, mul_one] at this
      exact ((mul_le_mul (hδ'i a v) (this.trans (pow_le_of_le_one zero_le hs1.le fun h =>
        hv ((Finsupp.degree_eq_zero_iff v).1 h))) zero_le zero_le).trans_eq (one_mul s)).trans
        (le_max_right _ _)
  · -- the linear part
    have h := valuation_det_linear_compFamily_sub_lt hsc hδi hδ.2.1 hδ'i
    have hAdet : w ((Matrix.of fun a b => coeff (Finsupp.single b 1) (δ' a)).det *
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ a)).det) = 1 := by
      rw [map_mul, hδ'.2.2, hδ.2.2, one_mul]
    exact (Valuation.map_eq_of_sub_lt w (h.trans_le hAdet.ge)).trans hAdet

end Polydisc

namespace Model

namespace PowerSeriesModel

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

/-- **Deck transformations compose.** Over a spherically complete field, the composition `δ' ∘ δ`
of two deck transformations of a power series model is a deck transformation. -/
theorem IsDeckTransformation.compFamily (hw : IsSphericallyComplete w)
    {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {δ δ' : Fin j → MvPowerSeries (Fin j) P}
    (hδ : S.IsDeckTransformation hj δ) (hδ' : S.IsDeckTransformation hj δ') :
    S.IsDeckTransformation hj (Polydisc.compFamily w δ δ') := by
  have hδi : ∀ m, HasIntegralCoeffs w (δ m) := fun m => hδ.1.1 m
  have hδ'i : ∀ m, HasIntegralCoeffs w (δ' m) := fun m => hδ'.1.1 m
  have hcomp : ∀ f, IsUnitBounded w f →
      comp w (Polydisc.compFamily w δ δ') f = comp w δ (comp w δ' f) :=
    fun f hf => comp_compFamily hw hδi hδ.1.2.1 hδ'i hδ'.1.2.1 hf
  refine ⟨hδ.1.compFamily hw hδ'.1, fun m => ?_, fun r c h hc => ?_⟩
  · rw [hcomp _ (S.isUnitBounded_baseMap hj m), hδ'.2.1 m, hδ.2.1 m]
  · rw [show (fun s => comp w (Polydisc.compFamily w δ δ') (c s)) =
        fun s => comp w δ (comp w δ' (c s)) from funext fun s => hcomp _ (hc s),
      hδ.2.2 r (fun s => comp w δ' (c s)) h fun s => (hc s).comp hδ'i, hδ'.2.2 r c h hc]

end PowerSeriesModel

end Model

end Singularity
