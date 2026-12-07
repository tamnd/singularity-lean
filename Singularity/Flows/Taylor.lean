/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Monomialization.PBasis.Taylor

/-!
# The exact group law of the Taylor map

This file proves Corollary 18.2.6(a) of Volume 10, which is Theorem 3.3.5(b). Let `B` be a finite `p`-basis of a field `K` and `T_B : K → K[[X]]` its Taylor map (`Singularity.IsRingPBasis.taylor`). Applying `T_B` coefficientwise in new variables `Y` to `T_B(g)` gives the same as substituting `X + Y` for `X` in `T_B(g)`:

  `T_B^{(Y)} ∘ T_B^{(X)} = T_B^{(X + Y)}`.

Both sides are ring maps `K → K[[X, Y]]` with constant term the identity that send `b ∈ B` to `b + X_b + Y_b`, so they agree by the uniqueness in Theorem 3.3.5(c) with `2|B|` variables.

The variables `X, Y` are indexed by `ι ⊕ ι`, with `X_i = X (inl i)` and `Y_i = X (inr i)`. The equivalent identity of Hasse derivatives, `D^{(J)} D^{(I)} = C(I + J, I) D^{(I + J)}`, needs the coefficients of the substitution `X ↦ X + Y` and is not proved here.

## Main definitions

* `Singularity.sumFlatten`: the ring map `R[[X]][[Y]] → R[[X, Y]]`, with `X` indexed by `σ` and `Y` by `τ`.
* `Singularity.extendCoeffwise θ`: for a ring map `θ : R → R[[Y]]`, the ring map `R[[X]] → R[[X, Y]]` that applies `θ` to each coefficient, `∑_I h_I X^I ↦ ∑_I θ(h_I) X^I`.

## Main results

* `Singularity.IsRingPBasis.taylor_comp`: Corollary 18.2.6(a), the exact group law of the Taylor map.
-/

open MvPowerSeries

noncomputable section

namespace Singularity

section Flatten

variable {σ τ R : Type*} [CommSemiring R]

variable (σ τ) in
/-- The splitting `ℕ^{(σ ⊕ τ)} ≅ ℕ^{(σ)} × ℕ^{(τ)}` of the exponents of `X^I Y^J`. -/
def sumSplit : (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ) := Finsupp.sumFinsuppAddEquivProdFinsupp

/-- The underlying function of `Singularity.sumFlatten`: the coefficient of `X^I Y^J` is the coefficient of `Y^J` in the coefficient of `X^I`. -/
def sumFlattenFun (F : MvPowerSeries σ (MvPowerSeries τ R)) : MvPowerSeries (σ ⊕ τ) R :=
  fun n => coeff (sumSplit σ τ n).2
    (coeff (sumSplit σ τ n).1 F)

theorem coeff_sumFlattenFun (F : MvPowerSeries σ (MvPowerSeries τ R)) (n : σ ⊕ τ →₀ ℕ) :
    coeff n (sumFlattenFun F) = coeff (sumSplit σ τ n).2
      (coeff (sumSplit σ τ n).1 F) := rfl

/-- The ring map `R[[X]][[Y]] → R[[X, Y]]` with `X` indexed by `σ` and `Y` by `τ`: the coefficient of `X^I Y^J` is the coefficient of `Y^J` in the coefficient of `X^I`. -/
def sumFlatten : MvPowerSeries σ (MvPowerSeries τ R) →+* MvPowerSeries (σ ⊕ τ) R where
  toFun := sumFlattenFun
  map_one' := by
    classical
    ext n
    have h : n = 0 ↔ (sumSplit σ τ n).1 = 0 ∧ (sumSplit σ τ n).2 = 0 := by
      rw [← EmbeddingLike.map_eq_zero_iff (f := sumSplit σ τ), Prod.ext_iff, Prod.fst_zero,
        Prod.snd_zero]
    rw [coeff_sumFlattenFun, coeff_one, coeff_one]
    by_cases h1 : (sumSplit σ τ n).1 = 0 <;> by_cases h2 : (sumSplit σ τ n).2 = 0 <;>
      simp [h, h1, h2, coeff_one]
  map_mul' F G := by
    classical
    ext n
    rw [coeff_sumFlattenFun, coeff_mul, map_sum, coeff_mul]
    simp_rw [coeff_mul, coeff_sumFlattenFun]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun q => ((sumSplit σ τ).symm (q.1.1, q.2.1), (sumSplit σ τ).symm (q.1.2, q.2.2)))
      (fun u => (((sumSplit σ τ u.1).1, (sumSplit σ τ u.2).1),
        ((sumSplit σ τ u.1).2, (sumSplit σ τ u.2).2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at h ⊢
      rw [← map_add, Prod.mk_add_mk, h.1, h.2, Prod.mk.eta, (sumSplit σ τ).symm_apply_apply]
    · rintro ⟨u, w⟩ h
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at h ⊢
      rw [← h, map_add]
      exact ⟨rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ -
      simp
    · rintro ⟨u, w⟩ -
      simp
    · rintro ⟨⟨a, b⟩, c, d⟩ -
      simp
  map_zero' := by
    ext n
    rw [coeff_sumFlattenFun]
    simp
  map_add' F G := by
    ext n
    rw [coeff_sumFlattenFun]
    simp [coeff_sumFlattenFun]

/-- The coefficient of `X^I Y^J` in `sumFlatten F` is the coefficient of `Y^J` in the coefficient of `X^I` in `F`. -/
theorem coeff_sumFlatten (F : MvPowerSeries σ (MvPowerSeries τ R)) (n : σ ⊕ τ →₀ ℕ) :
    coeff n (sumFlatten F) = coeff (sumSplit σ τ n).2 (coeff (sumSplit σ τ n).1 F) := rfl

/-- `sumFlatten` sends the monomial `(c Y^J) X^I` to `c X^I Y^J`. -/
theorem sumFlatten_monomial (a : σ →₀ ℕ) (b : τ →₀ ℕ) (c : R) :
    sumFlatten (monomial a (monomial b c)) = monomial ((sumSplit σ τ).symm (a, b)) c := by
  classical
  ext n
  have h : n = (sumSplit σ τ).symm (a, b) ↔ (sumSplit σ τ n).1 = a ∧ (sumSplit σ τ n).2 = b := by
    rw [AddEquiv.eq_symm_apply, Prod.ext_iff]
  rw [coeff_sumFlatten, coeff_monomial, coeff_monomial]
  by_cases h1 : (sumSplit σ τ n).1 = a <;> by_cases h2 : (sumSplit σ τ n).2 = b <;>
    simp [h, h1, h2, coeff_monomial]

@[simp]
theorem sumFlatten_C_C (c : R) :
    sumFlatten (C (C c) : MvPowerSeries σ (MvPowerSeries τ R)) = C c := by
  rw [← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply, sumFlatten_monomial,
    ← Prod.zero_eq_mk, map_zero, monomial_zero_eq_C_apply]

@[simp]
theorem sumFlatten_C_X (j : τ) :
    sumFlatten (C (X j) : MvPowerSeries σ (MvPowerSeries τ R)) = X (Sum.inr j) := by
  have h : (sumSplit σ τ).symm (0, Finsupp.single j 1) = Finsupp.single (Sum.inr j) 1 := by
    rw [AddEquiv.symm_apply_eq]
    ext k <;> simp [sumSplit]
  rw [X_def, ← monomial_zero_eq_C_apply, sumFlatten_monomial, X_def, h]

@[simp]
theorem sumFlatten_X (i : σ) :
    sumFlatten (X i : MvPowerSeries σ (MvPowerSeries τ R)) = X (Sum.inl i) := by
  have h : (sumSplit σ τ).symm (Finsupp.single i 1, 0) = Finsupp.single (Sum.inl i) 1 := by
    rw [AddEquiv.symm_apply_eq]
    ext k <;> simp [sumSplit]
  rw [X_def, ← map_one (C : R →+* MvPowerSeries τ R), ← monomial_zero_eq_C_apply,
    sumFlatten_monomial, X_def, h]

/-- The ring map `R[[X]] → R[[X, Y]]` that applies `θ : R → R[[Y]]` to each coefficient, `∑_I h_I X^I ↦ ∑_I θ(h_I) X^I`. This is the coefficientwise extension of Section 18.2. -/
def extendCoeffwise (θ : R →+* MvPowerSeries τ R) : MvPowerSeries σ R →+* MvPowerSeries (σ ⊕ τ) R :=
  sumFlatten.comp (MvPowerSeries.map θ)

/-- The coefficient of `X^I Y^J` in the coefficientwise extension of `θ` is the coefficient of `Y^J` in `θ(h_I)`. -/
theorem coeff_extendCoeffwise (θ : R →+* MvPowerSeries τ R) (f : MvPowerSeries σ R)
    (n : σ ⊕ τ →₀ ℕ) :
    coeff n (extendCoeffwise θ f) = coeff (sumSplit σ τ n).2 (θ (coeff (sumSplit σ τ n).1 f)) :=
  rfl

theorem constantCoeff_extendCoeffwise (θ : R →+* MvPowerSeries τ R) (f : MvPowerSeries σ R) :
    constantCoeff (extendCoeffwise θ f) = constantCoeff (θ (constantCoeff f)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_extendCoeffwise, map_zero, Prod.fst_zero,
    Prod.snd_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

end Flatten

section Taylor

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {x : ι → K}

/-- **Corollary 18.2.6(a)**, the exact group law of the Taylor map, which is Theorem 3.3.5(b): `T_B^{(Y)} ∘ T_B^{(X)} = T_B^{(X + Y)}`. Applying `T_B` coefficientwise in the variables `Y_i = X (inr i)` to `T_B(g)` in the variables `X_i = X (inl i)` gives `T_B(g)` with `X_i + Y_i` substituted for `X_i`. -/
theorem IsRingPBasis.taylor_comp (hx : IsRingPBasis p x) (g : K) :
    extendCoeffwise hx.taylor (hx.taylor g) =
      subst (fun i => (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (ι ⊕ ι) K)) (hx.taylor g) := by
  have ha : HasSubst (fun i => (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (ι ⊕ ι) K)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  obtain ⟨θ, -, hθ⟩ := hx.existsUnique_ringHom_mvPowerSeries
    (fun i => C (x i) + X (Sum.inl i) + X (Sum.inr i)) fun i => by simp
  have h1 : (extendCoeffwise hx.taylor).comp hx.taylor = θ := hθ _ ⟨fun f => by
      rw [RingHom.comp_apply, constantCoeff_extendCoeffwise, hx.taylor_constantCoeff,
        hx.taylor_constantCoeff], fun i => by
      simp [extendCoeffwise, hx.taylor_coord]
      ring⟩
  have h2 : (substAlgHom ha).toRingHom.comp hx.taylor = θ := hθ _ ⟨fun f => by
      have hf : constantCoeff (hx.taylor f - C f) = 0 := by
        rw [map_sub, hx.taylor_constantCoeff, constantCoeff_C, sub_self]
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
        ← add_sub_cancel (C f) (hx.taylor f), subst_add ha, subst_C, map_add,
        constantCoeff_subst_eq_zero ha (fun i => by simp) hf, constantCoeff_C, add_zero], fun i => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
        hx.taylor_coord, subst_add ha, subst_C, subst_X ha, add_assoc]⟩
  have h := congrArg (fun φ : K →+* MvPowerSeries (ι ⊕ ι) K => φ g) (h1.trans h2.symm)
  simpa using h

end Taylor

end Singularity

end
