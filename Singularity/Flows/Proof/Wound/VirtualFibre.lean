/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisSeparable
import Singularity.Flows.Proof.Model.VirtualBase
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Virtual coordinates are a universal fibre

Part of the leaf route to `Singularity.Model.ExistsFibreSystem` in the plan for Statement F (issue
#1434). Let `Φ : F → P[[X_0, ..., X_{n-1}]]` be virtual coordinates over `η`, where `P` has
characteristic `p` and `F` has relative `p`-degree at most `n` over `k`.

* `Φ` is a contractive fibre over `k`: its constant terms are `η`, its coefficients are at most
  `|η(h)|`, and it is constant on `k`.
* Every contractive fibre `Ψ'` over any subfield, in an isometric extension `Q` of `P` and in any
  number of variables, is a substitution of `Φ` by integral series without constant terms. This is
  the uniqueness of virtual coordinates with `ρ = 1`, after mapping `Φ` to `Q`.
* For a separating transcendence basis `y` of `F` over `k` with `n` members, the linear part of
  `Φ` on `y` is invertible. The `p`-basis derivations `∂_a` with `∂_a(y_b) = δ_{ab}` give, through
  `η`, a left inverse of the transposed matrix, since a derivation is determined by the linear
  parts of the virtual coordinates.

So `Φ` is a universal fibre over `k` for `y`.

## Main results

* `Singularity.Model.IsVirtualCoordinates.exists_subst_eq_of_isContractiveFibre`
* `Singularity.Model.IsVirtualCoordinates.det_ne_zero`
* `Singularity.Model.IsVirtualCoordinates.isUniversalFibre`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

namespace IsVirtualCoordinates

variable {k F P : Type u} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p n : ℕ}
  {w : Valuation P ℝ≥0} {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries (Fin n) P}

/-- Virtual coordinates are a contractive fibre over `k`. -/
theorem isContractiveFibre (hΦ : IsVirtualCoordinates p w η Φ) : IsContractiveFibre w ⊥ η Φ where
  constantCoeff_eq := hΦ.constantCoeff_eq
  valuation_coeff_le := hΦ.valuation_coeff_le
  eq_C h hh := by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hh
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

/-- **Contractive fibres factor through virtual coordinates.** Every contractive fibre over a
subfield `B`, in an isometric extension `Q` of `P` and in any number of variables, is a
substitution of the virtual coordinates by integral series without constant terms. -/
theorem exists_subst_eq_of_isContractiveFibre [Fact p.Prime] [CharP P p]
    (hΦ : IsVirtualCoordinates p w η Φ) (hdeg : PDegreeLE k F p n) {B : IntermediateField k F}
    {Q : Type u} [Field Q] [Algebra k Q] {w' : Valuation Q ℝ≥0} (i : P →ₐ[k] Q)
    (hi : ∀ x, w' (i x) = w x) {m' : ℕ} {Ψ' : F →ₐ[k] MvPowerSeries (Fin m') Q}
    (hΨ' : IsContractiveFibre w' B (i.comp η) Ψ') :
    ∃ τ : Fin n → MvPowerSeries (Fin m') Q,
      (∀ l, constantCoeff (τ l) = 0 ∧ ∀ u, w' (coeff u (τ l)) ≤ 1) ∧
        ∀ h, Ψ' h = subst τ (MvPowerSeries.map (i : P →+* Q) (Φ h)) := by
  have : CharP Q p := charP_of_injective_ringHom (i : P →+* Q).injective p
  obtain ⟨β, hβ0, hβ1, hβ⟩ := (hΦ.map i hi).exists_subst_eq hdeg Ψ' hΨ'.constantCoeff_eq
    (ρ := 1) fun h u _ => by rw [one_mul]; exact hΨ'.valuation_coeff_le h u
  refine ⟨β, fun l => ⟨hβ0 l, hβ1 l⟩, fun h => ?_⟩
  rw [← hβ h, AlgHom.comp_apply, mapAlgHom_apply]

/-- **The linear part of virtual coordinates is invertible on a separating basis.** For a
separating transcendence basis `y` of `F` over `k` with `n` members, the matrix of the
coefficients of `X_b` in `Φ(y_a)` is invertible. -/
theorem det_ne_zero [Fact p.Prime] [CharP P p] (hΦ : IsVirtualCoordinates p w η Φ)
    (hdeg : PDegreeLE k F p n) {y : Fin n → F} (hy : AlgebraicIndependent k y)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range y)) F] :
    (Matrix.of fun a b => coeff (Finsupp.single b 1) (Φ (y a))).det ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : CharP F p := (η : F →+* P).charP (η : F →+* P).injective p
  have hB := Singularity.Algebra.isPBasis_of_algebraicIndependent (p := p) hy
  let D : Fin n → Derivation k F F := fun a =>
    Singularity.Algebra.pBasisDerivation hB fun x => if (x : F) = y a then 1 else 0
  have hD : ∀ a b, D a (y b) = if a = b then 1 else 0 := by
    intro a b
    have := Singularity.Algebra.pBasisDerivation_apply hB
      (fun x => if (x : F) = y a then 1 else 0)
      ⟨y b, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    change D a (y b) = if y b = y a then 1 else 0 at this
    rw [this]
    by_cases h : a = b
    · rw [ite_eq_left (congrArg y h.symm), ite_eq_left h]
    · rw [ite_eq_right fun e => h (hy.injective e).symm, ite_eq_right h]
  let f : Fin n → F →ₗ[k] P := fun a => η.toLinearMap ∘ₗ (D a).toLinearMap
  have hf : ∀ a (g h : F), f a (g * h) = η g * f a h + η h * f a g := by
    intro a g h
    change η (D a (g * h)) = η g * η (D a h) + η h * η (D a g)
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have hfp : ∀ a (g : F), f a (g ^ p) = 0 := by
    intro a g
    change η (D a (g ^ p)) = 0
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  choose z hz using fun i : Fin n => hΦ.exists_boxEq_linExt 1 (MvPolynomial.X i)
  have hC : (Matrix.of fun a i => linComb (f a) (z i)) *
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (Φ (y a))).transpose = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : f a (y b) = if a = b then 1 else 0 := by
      change η (D a (y b)) = _
      rw [hD, apply_ite η, map_one, map_zero]
    rw [← h2, hΦ.linComb_eq hdeg (hf a) (hfp a) hz (y b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, Matrix.transpose_apply, Matrix.of_apply, mul_comm]
  intro h0
  have h1 := congrArg Matrix.det hC
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- **Virtual coordinates are a universal fibre.** For a separating transcendence basis `y` of
`F` over `k` with `n` members, the virtual coordinates are a universal fibre over `k` for `y`. -/
theorem isUniversalFibre [Fact p.Prime] [CharP P p] (hΦ : IsVirtualCoordinates p w η Φ)
    (hdeg : PDegreeLE k F p n) {y : Fin n → F} (hy : AlgebraicIndependent k y)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range y)) F) :
    IsUniversalFibre w ⊥ η y Φ where
  isContractiveFibre := hΦ.isContractiveFibre
  det_ne_zero := have := hsep; hΦ.det_ne_zero hdeg hy
  factor _ _ _ _ i hi _ _ hΨ' := hΦ.exists_subst_eq_of_isContractiveFibre hdeg i hi hΨ'

end IsVirtualCoordinates

end Model

end Singularity
