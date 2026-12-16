/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.SupNorm
import Singularity.Link.ValuationRing

/-!
# Reduction of restricted power series

This file is item F9 of the plan for Statement F. Let `v` be a real valuation of a field `K`, with valuation ring `𝒪_v` and residue field `κ_v`. The restricted power series on the closed unit polydisc whose coefficients lie in `𝒪_v`, that is the series of norm at most `1` of the Tate algebra `K⟨T⟩`, reduce to polynomials over `κ_v`. The Tate algebra itself is a domain, since its Gauss norm is multiplicative.

## Main definitions

* `Singularity.Polydisc.unitRestricted v`: the restricted series on the unit polydisc with all coefficients in `𝒪_v`, as a subring of `K[[T]]`.
* `Singularity.Polydisc.reduction v`: the ring map `f ↦ f̄` to `κ_v[T]` that reduces each coefficient.

## Main results

* `Singularity.Polydisc.isDomain_gaussRestricted`: over a domain with `v(a) = 0` only for `a = 0`, the restricted series form a domain.
* `Singularity.Polydisc.reduction_eq_zero_iff`: `f̄ = 0` if and only if `|f| < 1`.
* `Singularity.Polydisc.reduction_surjective`: every polynomial over `κ_v` is the reduction of a polynomial with coefficients in `𝒪_v`.

## Proof

A restricted series has only finitely many coefficients of value at least `1`, so the reduction of a series of `unitRestricted v` has finite support. The coefficients of a product are finite sums of products of coefficients, and the residue map is a ring map, so the reduction is a ring map. The norm of a restricted series of positive norm is attained (`Singularity.IsGaussRestricted.finite_attained`), so it is less than `1` exactly when every coefficient has value less than `1`. The domain property is the Gauss lemma `Singularity.gaussNorm_mul_of_isGaussRestricted`, with Mathlib's `MvPowerSeries.gaussNorm_eq_zero_iff`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries IsLocalRing NNReal

namespace Singularity.Polydisc

section Domain

variable {A σ : Type*} [CommRing A] {v : MulRingSeminorm A} {r : σ → ℝ}

/-- **The Tate algebra is a domain.** If `A` is a domain and `v(a) = 0` only for `a = 0`, the restricted power series on a polydisc of positive radii form a domain, since the Gauss norm is multiplicative on them. -/
theorem isDomain_gaussRestricted [IsDomain A] (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    (hv0 : ∀ a, v a = 0 → a = 0) : IsDomain (gaussRestricted v hv r hr) := by
  have hz : ∀ {f : MvPowerSeries σ A}, IsGaussRestricted v r f → gaussNorm v r f = 0 → f = 0 :=
    fun hf h => (gaussNorm_eq_zero_iff v r _ (map_zero v) (apply_nonneg v) hv0 hr
      (hf.hasGaussNorm hr)).1 h
  have : NoZeroDivisors (gaussRestricted v hv r hr) := ⟨fun {f g} hfg => by
    have hf : IsGaussRestricted v r (f : MvPowerSeries σ A) := f.2
    have hg : IsGaussRestricted v r (g : MvPowerSeries σ A) := g.2
    have h := gaussNorm_mul_of_isGaussRestricted hv hr hf hg
    rw [show (f : MvPowerSeries σ A) * g = 0 from congrArg Subtype.val hfg,
      gaussNorm_zero _ _ (map_zero v)] at h
    rcases mul_eq_zero.1 h.symm with h0 | h0
    · exact Or.inl (Subtype.ext (hz hf h0))
    · exact Or.inr (Subtype.ext (hz hg h0))⟩
  exact NoZeroDivisors.to_isDomain _

end Domain

section Reduction

variable {K σ : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- The seminorm `|a| = v(a)` of a real valuation is ultrametric. -/
theorem isNonarchimedean_seminormOfValuation :
    IsNonarchimedean (seminormOfValuation v (RingHom.id K)) := fun a b => by
  simp only [seminormOfValuation_apply, RingHom.id_apply]
  exact_mod_cast v.map_add a b

/-- On the unit polydisc the term of exponent `t` of a series is the value of its coefficient. -/
theorem gaussTerm_one (f : MvPowerSeries σ K) (t : σ →₀ ℕ) :
    gaussTerm (seminormOfValuation v (RingHom.id K)) 1 f t = v (coeff t f) := by
  simp [gaussTerm, Finsupp.prod]

/-- The restricted series on the closed unit polydisc with all coefficients in the valuation ring of `v`: the elements of norm at most `1` of the Tate algebra `K⟨T⟩`. -/
def unitRestricted : Subring (MvPowerSeries σ K) where
  carrier := {f | IsGaussRestricted (seminormOfValuation v (RingHom.id K)) 1 f ∧
    ∀ t, v (coeff t f) ≤ 1}
  mul_mem' {f g} hf hg :=
    ⟨hf.1.mul (isNonarchimedean_seminormOfValuation v) (fun _ => one_pos) hg.1, fun t => by
      classical
      rw [coeff_mul]
      refine v.map_sum_le fun x _ => ?_
      rw [map_mul]
      exact mul_le_one' (hf.2 _) (hg.2 _)⟩
  one_mem' := ⟨by simpa only [MvPolynomial.coe_one] using
      isGaussRestricted_coe (v := seminormOfValuation v (RingHom.id K)) (r := 1) (1 : MvPolynomial σ K),
    fun t => by
    classical
    rw [coeff_one]
    split_ifs <;> simp⟩
  add_mem' {f g} hf hg :=
    ⟨hf.1.add (isNonarchimedean_seminormOfValuation v) (fun _ => one_pos) hg.1, fun t => by
      rw [map_add]
      exact v.map_add_le (hf.2 t) (hg.2 t)⟩
  zero_mem' := ⟨by simpa only [MvPolynomial.coe_zero] using
      isGaussRestricted_coe (v := seminormOfValuation v (RingHom.id K)) (r := 1) (0 : MvPolynomial σ K),
    fun t => by simp⟩
  neg_mem' {f} hf := ⟨hf.1.neg, fun t => by rw [map_neg, Valuation.map_neg]; exact hf.2 t⟩

variable {v}

/-- A series of `unitRestricted v` is restricted on the unit polydisc. -/
theorem isGaussRestricted_of_mem_unitRestricted (f : unitRestricted v (σ := σ)) :
    IsGaussRestricted (seminormOfValuation v (RingHom.id K)) 1 (f : MvPowerSeries σ K) :=
  f.2.1

/-- The coefficients of a series of `unitRestricted v` lie in the valuation ring. -/
theorem valuation_coeff_le_one (f : unitRestricted v (σ := σ)) (t : σ →₀ ℕ) :
    v (coeff t (f : MvPowerSeries σ K)) ≤ 1 :=
  f.2.2 t

/-- The coefficient of exponent `t` of a series of `unitRestricted v`, as an element of the valuation ring. -/
def coeffInt (f : unitRestricted v (σ := σ)) (t : σ →₀ ℕ) : v.valuationSubring :=
  ⟨coeff t (f : MvPowerSeries σ K), (v.mem_valuationSubring_iff _).2 (f.2.2 t)⟩

@[simp]
theorem coe_coeffInt (f : unitRestricted v (σ := σ)) (t : σ →₀ ℕ) :
    (coeffInt f t : K) = coeff t (f : MvPowerSeries σ K) :=
  rfl

/-- An element of the valuation ring has residue `0` exactly when its value is less than `1`. -/
theorem residue_eq_zero_iff_valuation_lt_one (a : v.valuationSubring) :
    residue v.valuationSubring a = 0 ↔ v a < 1 := by
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]

/-- Only finitely many coefficients of a series of `unitRestricted v` have a nonzero residue. -/
theorem finite_residue_coeffInt_ne_zero (f : unitRestricted v (σ := σ)) :
    {t | residue v.valuationSubring (coeffInt f t) ≠ 0}.Finite :=
  (f.2.1 1 one_pos).subset fun t ht => by
    show 1 ≤ gaussTerm _ _ _ t
    rw [gaussTerm_one]
    have := mt (residue_eq_zero_iff_valuation_lt_one (coeffInt f t)).2 ht
    exact_mod_cast not_lt.1 this

variable (v) in
/-- **Reduction.** The polynomial `f̄` over the residue field `κ_v` whose coefficients are the residues of those of a series `f` of `unitRestricted v`. -/
noncomputable def reductionFun (f : unitRestricted v (σ := σ)) :
    MvPolynomial σ (ResidueField v.valuationSubring) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
    (fun t => residue v.valuationSubring (coeffInt f t)) (finite_residue_coeffInt_ne_zero f))

/-- The coefficients of the reduction are the residues of the coefficients. -/
theorem coeff_reductionFun (f : unitRestricted v (σ := σ)) (t : σ →₀ ℕ) :
    (reductionFun v f).coeff t = residue v.valuationSubring (coeffInt f t) :=
  rfl

/-- The coefficient of a product in `unitRestricted v` is the sum of the products of coefficients, in the valuation ring. -/
theorem coeffInt_mul [DecidableEq σ] (f g : unitRestricted v (σ := σ)) (t : σ →₀ ℕ) :
    coeffInt (f * g) t = ∑ x ∈ Finset.antidiagonal t, coeffInt f x.1 * coeffInt g x.2 := by
  apply Subtype.ext
  push_cast
  simp [coeff_mul]

variable (v) in
/-- **Reduction** of the restricted series of norm at most `1` on the unit polydisc to polynomials over the residue field, as a ring map. -/
noncomputable def reduction :
    unitRestricted v (σ := σ) →+* MvPolynomial σ (ResidueField v.valuationSubring) where
  toFun := reductionFun v
  map_one' := by
    classical
    refine MvPolynomial.ext _ _ fun t => ?_
    rw [coeff_reductionFun, MvPolynomial.coeff_one]
    split_ifs with h
    · rw [← map_one (residue v.valuationSubring)]
      exact congrArg _ (Subtype.ext (by simp [coeff_one, ← h]))
    · rw [residue_eq_zero_iff_valuation_lt_one]
      simp [coeff_one, Ne.symm h]
  map_mul' f g := by
    classical
    refine MvPolynomial.ext _ _ fun t => ?_
    simp only [coeff_reductionFun, MvPolynomial.coeff_mul, coeffInt_mul, map_sum, map_mul]
  map_zero' := by
    refine MvPolynomial.ext _ _ fun t => ?_
    rw [coeff_reductionFun, (residue_eq_zero_iff_valuation_lt_one _).2 (by simp)]
    simp
  map_add' f g := by
    refine MvPolynomial.ext _ _ fun t => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_reductionFun, coeff_reductionFun, coeff_reductionFun,
      ← map_add]
    exact congrArg _ (Subtype.ext (by simp))

/-- The coefficients of the reduction are the residues of the coefficients. -/
theorem coeff_reduction (f : unitRestricted v (σ := σ)) (t : σ →₀ ℕ) :
    (reduction v f).coeff t = residue v.valuationSubring (coeffInt f t) :=
  rfl

/-- **The kernel of the reduction.** A series of `unitRestricted v` reduces to `0` if and only if all its coefficients have value less than `1`. -/
theorem reduction_eq_zero_iff_forall (f : unitRestricted v (σ := σ)) :
    reduction v f = 0 ↔ ∀ t, v (coeff t (f : MvPowerSeries σ K)) < 1 := by
  constructor
  · intro h t
    have := congrArg (fun P : MvPolynomial σ (ResidueField v.valuationSubring) => P.coeff t) h
    simp only [coeff_reduction] at this
    exact (residue_eq_zero_iff_valuation_lt_one _).1 (this.trans (by simp))
  · intro h
    refine MvPolynomial.ext _ _ fun t => ?_
    rw [coeff_reduction, (residue_eq_zero_iff_valuation_lt_one _).2 (h t)]
    simp

/-- **The kernel of the reduction**, with the norm. A series of `unitRestricted v` reduces to `0` if and only if its Gauss norm on the unit polydisc is less than `1`. -/
theorem reduction_eq_zero_iff (f : unitRestricted v (σ := σ)) :
    reduction v f = 0 ↔
      gaussNorm (seminormOfValuation v (RingHom.id K)) 1 (f : MvPowerSeries σ K) < 1 := by
  have hr : ∀ i : σ, 0 < (1 : σ → ℝ) i := fun _ => one_pos
  rw [reduction_eq_zero_iff_forall]
  constructor
  · intro h
    rcases (gaussNorm_nonneg (seminormOfValuation v (RingHom.id K)) 1 (f : MvPowerSeries σ K)
      (apply_nonneg _)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact one_pos
    · obtain ⟨t, ht⟩ := (f.2.1.finite_attained hr h0).2
      have ht' : gaussTerm _ 1 (f : MvPowerSeries σ K) t = _ := ht
      rw [← ht', gaussTerm_one]
      exact_mod_cast h t
  · intro h t
    have := (gaussTerm_le hr f.2.1 t).trans_lt h
    rw [gaussTerm_one] at this
    exact_mod_cast this

/-- **Every polynomial over the residue field is a reduction**, of a polynomial with coefficients in the valuation ring. -/
theorem reduction_surjective :
    Function.Surjective (reduction v (σ := σ)) := by
  intro P
  obtain ⟨Q, rfl⟩ :=
    MvPolynomial.map_surjective (f := residue v.valuationSubring) residue_surjective P
  let f : MvPowerSeries σ K :=
    ((Q.map v.valuationSubring.subtype : MvPolynomial σ K) : MvPowerSeries σ K)
  have hf : f ∈ unitRestricted v := by
    refine ⟨isGaussRestricted_coe _, fun t => ?_⟩
    simp only [f, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
    exact (v.mem_valuationSubring_iff _).1 (Q.coeff t).2
  refine ⟨⟨f, hf⟩, MvPolynomial.ext _ _ fun t => ?_⟩
  rw [coeff_reduction, MvPolynomial.coeff_map]
  exact congrArg _ (Subtype.ext (by simp [f, coeffInt, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]))

end Reduction

end Singularity.Polydisc
