/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Singularity.Monomialization.Wild.ExchangePoint

/-!
# Separating polynomials at a local ring

This file is part of the bridge for Statement P (issue #1432): the clause `sep` of the log coordinates of the localized
frame, in item B1. Let `R` be a local `k`-algebra and `W : Fin d → R` elements whose residues `W̄` are algebraically
independent over `k`, with the residue field `κ` of `R` separable algebraic over `k(W̄)`. Then every `f ∈ R` is a
simple root modulo the maximal ideal of a polynomial over `k` in `f` and `W`.

## Main results

* `exists_sep_poly`: in a field `κ`, for `w` algebraically independent over `k` and `θ` separable over `k(w)`, some
  `q ∈ k[X_o : o ∈ Option (Fin d)]` has `q(θ, w) = 0` and `∂q/∂X_none (θ, w) ≠ 0`.
* `exists_sep_of_isSeparable`: for every `f ∈ R`, some `q` over `k` has `q(f, W)` in the maximal ideal of `R` and
  `∂q/∂X_none (f, W)` a unit of `R`.

## The proof

Let `p` be the minimal polynomial of `θ = f̄` over `F = k(w)`. It is separable, so `p'(θ) ≠ 0`. The ring
`S = k[w]` has `F` as a fraction field, so clearing the denominators of `p` gives `Q ∈ S[Y]` with `Q = b p` for some
nonzero `b ∈ S`. Then `Q(θ) = 0` and `Q'(θ) = b p'(θ) ≠ 0`. Since `w` is algebraically independent, `S` is the
polynomial ring `k[X_i]`, and `Q` read in the variables `Option (Fin d)` (`Monomialization.polyOption`) is the
polynomial `q`. For the local ring, apply this to `θ = f̄` and `w = W̄` and lift through the residue map:
`q(f, W)` has residue `0`, and `∂q/∂X_none (f, W)` has a nonzero residue, so it is a unit.

No perfectness of `k` is used here. It is used only to find `W`, as lifts of a separating transcendence basis of `κ`.
The clause `sep` itself, in the vocabulary of the log coordinates, is stated where that vocabulary is available.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity.Bridge.Separation

variable {k : Type*} [Field k]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Separating polynomials in a field. Let `w` be algebraically independent over `k` and `θ` separable over
`F = k(w)`. Clearing the denominators of the minimal polynomial of `θ` in `S = k[w]` and reading it in the variables
`Option (Fin d)` gives `q` with `q(θ, w) = 0` and `∂q/∂X_none (θ, w) ≠ 0`. -/
theorem exists_sep_poly {κ : Type*} [Field κ] [Algebra k κ] {d : ℕ} {w : Fin d → κ}
    (hw : AlgebraicIndependent k w) {θ : κ}
    (hθ : IsSeparable (IntermediateField.adjoin k (Set.range w)) θ) :
    ∃ q : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o θ w) q = 0 ∧
      MvPolynomial.aeval (fun o => Option.elim o θ w) (MvPolynomial.pderiv none q) ≠ 0 := by
  -- the minimal polynomial `p` of `θ` over `F` is separable
  have h0 := minpoly.aeval (IntermediateField.adjoin k (Set.range w)) θ
  have h1 := Polynomial.Separable.aeval_derivative_ne_zero hθ h0
  -- `S` is a fraction ring of `F` (scoped instances), and `Q` is `p` with cleared denominators
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (Algebra.adjoin k (Set.range w)))
    (minpoly (IntermediateField.adjoin k (Set.range w)) θ)
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (Algebra.adjoin k (Set.range w)))
    (minpoly (IntermediateField.adjoin k (Set.range w)) θ)
  have hQ0 : Polynomial.aeval θ Q = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ _ h0
  have hQ1 : Polynomial.aeval θ (Polynomial.derivative Q) ≠ 0 := by
    rw [← Polynomial.aeval_map_algebraMap (IntermediateField.adjoin k (Set.range w)) θ
        (Polynomial.derivative Q),
      ← Polynomial.derivative_map, hQ,
      ← IsScalarTower.algebraMap_smul (IntermediateField.adjoin k (Set.range w)) b,
      Polynomial.derivative_smul, Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C]
    refine mul_ne_zero ((map_ne_zero _).2 ?_) h1
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb)
  -- back to polynomials over `k` through `φ : S ≃ k[X_i]`
  let φ : Algebra.adjoin k (Set.range w) →+* MvPolynomial (Fin d) k :=
    hw.aevalEquiv.symm.toAlgHom.toRingHom
  have hφ : (MvPolynomial.aeval w).toRingHom.comp φ =
      algebraMap (Algebra.adjoin k (Set.range w)) κ :=
    RingHom.ext fun s => (hw.algebraMap_aevalEquiv _).symm.trans
      (congrArg (algebraMap (Algebra.adjoin k (Set.range w)) κ) (hw.aevalEquiv.apply_symm_apply s))
  have hval : ∀ P : Polynomial (Algebra.adjoin k (Set.range w)),
      MvPolynomial.aeval (fun o => Option.elim o θ w) (Monomialization.polyOption (P.map φ)) =
        Polynomial.aeval θ P := fun P => by
    rw [Monomialization.aeval_polyOption, Polynomial.map_map]
    -- the value at `some i` is `w i` and the value at `none` is `θ`, both by `rfl`
    change (P.map ((MvPolynomial.aeval w).toRingHom.comp φ)).eval θ = _
    rw [hφ, Polynomial.eval_map_algebraMap]
  refine ⟨Monomialization.polyOption (Q.map φ), by rw [hval, hQ0], ?_⟩
  rw [Monomialization.pderiv_none_polyOption, Polynomial.derivative_map, hval]
  exact hQ1

/-- Separating polynomials at a local ring. Let `W` be elements of a local `k`-algebra `R` whose residues `W̄` are
algebraically independent, with the residue field separable over `k(W̄)`. For `f ∈ R`, the polynomial `q` of
`exists_sep_poly` for the residue of `f` has `q(f, W)` in the maximal ideal and `∂q/∂X_none (f, W)` a unit. -/
theorem exists_sep_of_isSeparable {R : Type*} [CommRing R] [IsLocalRing R] [Algebra k R] {d : ℕ}
    (W : Fin d → R)
    (hW : AlgebraicIndependent k (residue R ∘ W))
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (residue R ∘ W)))
      (ResidueField R))
    (f : R) : ∃ q : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ maximalIdeal R ∧
      IsUnit (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q)) := by
  obtain ⟨q, hq0, hq1⟩ := exists_sep_poly hW (Algebra.IsSeparable.isSeparable _ (residue R f))
  -- the residue of a value at `(f, W)` is the value at `(f̄, W̄)`
  have hx : (fun o => Option.elim o (residue R f) (residue R ∘ W)) =
      fun o => IsScalarTower.toAlgHom k R (ResidueField R) (Option.elim o f W) := by
    funext o
    cases o <;> rfl
  have hres : ∀ g, residue R (MvPolynomial.aeval (fun o => Option.elim o f W) g) =
      MvPolynomial.aeval (fun o => Option.elim o (residue R f) (residue R ∘ W)) g := fun g => by
    rw [hx]
    exact MvPolynomial.comp_aeval_apply (fun o => Option.elim o f W)
      (IsScalarTower.toAlgHom k R (ResidueField R)) g
  exact ⟨q, (residue_eq_zero_iff _).1 (by rw [hres]; exact hq0),
    (residue_ne_zero_iff_isUnit _).1 (by rw [hres]; exact hq1)⟩

end Singularity.Bridge.Separation
