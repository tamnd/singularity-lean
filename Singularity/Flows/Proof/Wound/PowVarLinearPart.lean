/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PthRootExtension
import Singularity.Flows.Taylor
import Singularity.Flows.Proof.Polydisc.IntegralPow
import Singularity.Flows.Proof.Wound.DichotomySplit
import Singularity.Flows.Proof.Wound.PowVarSubst
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Linear part of `X_i ↦ X_i^p` and contractive fibres along a `p`-th root

This file is part of item R-W of the plan for Statement F (issue #1434). It has three facts used
when a fibre is carried from a field `M` to a field `M'` generated over the image of `M` by a
`p`-th root `z` of an element `ι(f)`.

First, every element of `M'` has its `p`-th power in the image of `M`. Second, for `p ≥ 2` the
substitution `X_i ↦ X_i^p` has no linear term in the variable `i` and the identity linear part in
the other variables. So if `c` has no constant terms and an invertible linear part, a vector
killed by the linear part of `c` after `X_i ↦ X_i^p` vanishes away from `i`. Third, a contractive
fibre `Ψ` over `B` for `η ∘ ι` and an integral substitution `c` without constant terms give a
contractive fibre `Ψ'` over the image of `B` for `η`, as soon as `Ψ'(ι h) = c^*(Ψ h)` for every
`h`.

## Main results

* `Singularity.AlgHom.exists_pow_eq_of_sup_eq_top`: every `x ∈ M'` has `x^p = ι(h)` for some `h`.
* `Singularity.Polydisc.coeff_single_powVarSubst`: the linear part of `X_i ↦ X_i^p`.
* `Singularity.Polydisc.eq_zero_of_mulVec_linearPart_subst_powVarSubst`: the kernel of the linear
  part of `c` after `X_i ↦ X_i^p` lies on the line of the variable `i`.
* `Singularity.Model.IsContractiveFibre.map_of_pow_eq`: the contractive fibre `Ψ'` over the image
  of `B`.

## Proof

The elements of `M'` with `p`-th power in the image of `ι` are the preimage of that image under
the Frobenius, an intermediate field over `k`. It holds the image of `ι` and `z`, so it is all of
`M'`. For the fibre, the constant terms of `Ψ'` and `η` agree on the image of `ι`, as `c` has no
constant terms, and at `z`, since their `p`-th powers agree there and the Frobenius of a field is
injective; `Singularity.AlgHom.ringHom_ext_of_pow_eq` then makes them equal. For `x^p = ι(h)`
the series `Ψ'(x)^p = c^*(Ψ h)` has coefficients at most `|η(x)|^p`, and the bound on `p`-th
roots (`Singularity.Polydisc.valuation_coeff_le_of_pow_le`) bounds the coefficients of `Ψ'(x)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal IntermediateField
open scoped Matrix

universe u

namespace Singularity

section Root

variable {k M M' : Type*} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M']

/-- Let `ι : M →ₐ[k] M'` and `z ^ p = ι f`, and let the field range of `ι` and `z` generate `M'`
over `k`. Then the `p`-th power of every element of `M'` lies in the field range of `ι`. -/
theorem AlgHom.exists_pow_eq_of_sup_eq_top (p : ℕ) [Fact p.Prime] [CharP M' p] (ι : M →ₐ[k] M')
    {z : M'} {f : M} (hz : z ^ p = ι f) (htop : ι.fieldRange ⊔ k⟮z⟯ = ⊤) (x : M') :
    ∃ h, x ^ p = ι h := by
  have hle : ι.fieldRange ⊔ k⟮z⟯ ≤
      (ι.fieldRange.toSubfield.comap (frobenius M' p)).toIntermediateField (K := k) fun c => by
        show frobenius M' p (algebraMap k M' c) ∈ ι.fieldRange
        exact AlgHom.mem_fieldRange.2
          ⟨algebraMap k M c ^ p, by rw [map_pow, ι.commutes, frobenius_def]⟩ := by
    refine sup_le (fun y hy => ?_) (adjoin_simple_le_iff.2 ?_)
    · obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      show frobenius M' p (ι b) ∈ ι.fieldRange
      exact AlgHom.mem_fieldRange.2 ⟨b ^ p, by rw [map_pow, frobenius_def]⟩
    · show frobenius M' p z ∈ ι.fieldRange
      exact AlgHom.mem_fieldRange.2 ⟨f, by rw [frobenius_def, hz]⟩
  have hx : x ∈ ι.fieldRange ⊔ k⟮z⟯ := by
    rw [htop]
    exact IntermediateField.mem_top
  have hx' : frobenius M' p x ∈ ι.fieldRange := hle hx
  obtain ⟨h, hh⟩ := AlgHom.mem_fieldRange.1 hx'
  exact ⟨h, by rw [hh, frobenius_def]⟩

end Root

namespace Polydisc

section LinearPart

variable {R σ : Type*} [CommRing R] [DecidableEq σ] {p : ℕ} {i : σ}

/-- For `p ≥ 2` the coefficient of `X_m` in the image of `X_j` under `X_i ↦ X_i^p` is `0` for
`j = i`, and `1` or `0` according as `m = j` or not for `j ≠ i`. -/
theorem coeff_single_powVarSubst (hp : 2 ≤ p) (j m : σ) :
    coeff (Finsupp.single m 1) (powVarSubst (R := R) p i j) =
      if j = i then 0 else if m = j then 1 else 0 := by
  by_cases hj : j = i
  · rw [hj, powVarSubst_self, coeff_X_pow]
    have hne : Finsupp.single m 1 ≠ Finsupp.single i p := fun h => by
      rcases (Finsupp.single_eq_single_iff _ _ _ _).1 h with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
    simp [hne]
  · simp [powVarSubst_of_ne hj, coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), hj]

variable {P : Type*} [Field P] [Fintype σ]

/-- Let `c` have no constant terms and an invertible linear part, and let `p ≥ 2`. A vector `u`
killed by the linear part of `c` after `X_i ↦ X_i^p` has `u_l = 0` for every `l ≠ i`. -/
theorem eq_zero_of_mulVec_linearPart_subst_powVarSubst (hp : 2 ≤ p)
    {c : σ → MvPowerSeries σ P} (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (c a)).det ≠ 0) {u : σ → P}
    (hu : (Matrix.of fun a b =>
      coeff (Finsupp.single b 1) (subst (powVarSubst p i) (c a))) *ᵥ u = 0)
    {l : σ} (hl : l ≠ i) : u l = 0 := by
  have hs : ∀ j, constantCoeff (powVarSubst (R := P) p i j) = 0 :=
    constantCoeff_powVarSubst (by omega)
  have hL : (Matrix.of fun a b =>
      coeff (Finsupp.single b 1) (subst (powVarSubst p i) (c a))) =
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (c a)) *
        Matrix.of fun j m => coeff (Finsupp.single m 1) (powVarSubst (R := P) p i j) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply]
    exact coeff_single_subst hs (c a) b
  rw [hL, ← Matrix.mulVec_mulVec] at hu
  have h := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hu) l
  simpa [Matrix.mulVec, dotProduct, coeff_single_powVarSubst hp, hl] using h

end LinearPart

end Polydisc

namespace Model

open Polydisc

variable {k M M' Q : Type u} [Field k] [Field M] [Field M'] [Field Q] [Algebra k M]
  [Algebra k M'] [Algebra k Q] {w : Valuation Q ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP M' p]
  [CharP Q p] {σ τ : Type*} [Finite σ]

/-- Let `ι : M →ₐ[k] M'` with `z ^ p = ι f`, where the field range of `ι` and `z` generate `M'`,
and let `Ψ` be a contractive fibre over `B` for `η ∘ ι`. If `c` is an integral substitution
without constant terms and `Ψ'(ι h) = c^*(Ψ h)` for every `h`, then `Ψ'` is a contractive fibre
over the image of `B` for `η`. -/
theorem IsContractiveFibre.map_of_pow_eq {ι : M →ₐ[k] M'} {B : IntermediateField k M}
    {η : M' →ₐ[k] Q} {Ψ : M →ₐ[k] MvPowerSeries σ Q} (hΨ : IsContractiveFibre w B (η.comp ι) Ψ)
    {c : σ → MvPowerSeries τ Q} (hc0 : ∀ l, constantCoeff (c l) = 0)
    (hc : ∀ l u, w (coeff u (c l)) ≤ 1) {z : M'} {f : M} (hz : z ^ p = ι f)
    (htop : ι.fieldRange ⊔ k⟮z⟯ = ⊤) {Ψ' : M' →ₐ[k] MvPowerSeries τ Q}
    (hΨ' : ∀ h, Ψ' (ι h) = subst c (Ψ h)) : IsContractiveFibre w (B.map ι) η Ψ' := by
  have hs := hasSubst_of_constantCoeff_zero hc0
  have hι : ∀ h, constantCoeff (Ψ' (ι h)) = η (ι h) := fun h => by
    rw [hΨ', constantCoeff_subst_of_constantCoeff_zero hs hc0, hΨ.constantCoeff_eq,
      AlgHom.comp_apply]
  have hz' : constantCoeff (Ψ' z) = η z := by
    have h1 := hι f
    rw [← hz] at h1
    simp only [map_pow] at h1
    refine frobenius_inj Q p ?_
    rw [frobenius_def, frobenius_def]
    exact h1
  have hext := AlgHom.ringHom_ext_of_pow_eq p ι hz htop
    (h₁ := (constantCoeff : MvPowerSeries τ Q →+* Q).comp (Ψ' : M' →+* MvPowerSeries τ Q))
    (h₂ := (η : M' →+* Q)) hι hz'
  refine ⟨fun x => RingHom.congr_fun hext x, fun x u => ?_, fun x hx => ?_⟩
  · obtain ⟨h, hh⟩ := AlgHom.exists_pow_eq_of_sup_eq_top p ι hz htop x
    refine valuation_coeff_le_of_pow_le (p := p) ?_
    rw [← map_pow w, ← map_pow η, ← map_pow Ψ', hh, hΨ']
    exact LineFlows.coeff_subst_le w hc0 hc (hΨ.valuation_coeff_le h) _
  · obtain ⟨b, hb, rfl⟩ := IntermediateField.mem_map.1 hx
    rw [hΨ', hΨ.eq_C b hb, subst_C, AlgHom.comp_apply]

end Model

end Singularity
