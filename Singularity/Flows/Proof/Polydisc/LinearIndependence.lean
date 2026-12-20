/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.LinearInverse

/-!
# Algebraic independence from an invertible linear part

Part of item R-W of the plan for Statement F (issue #1434). Let `k ⊆ L` be fields, `E` an
intermediate field, `P` a field and `Φ : L → P[[X_0, ..., X_{n-1}]]` a ring map sending every
element of `E` to a constant series. If the matrix of the coefficients of `X_b` in `Φ(t_a)` has
nonzero determinant, then `t_0, ..., t_{n-1}` are algebraically independent over `E`.

## Main results

* `Singularity.Polydisc.algebraicIndependent_of_det_ne_zero`: elements of `L` whose images under
  `Φ` have an invertible linear part are algebraically independent over `E`.

## Proof

The constant terms of `Φ` on `E` form an injective ring map `ρ : E → P`, and `Φ(b)` is the
constant series `ρ(b)`. A relation `q(t) = 0` over `E` gives `R(Φ(t)) = 0` for the polynomial `R`
obtained by applying `ρ` to the coefficients of `q`. Write `Φ(t_a) = z_a + v_a` with `z_a ∈ P`
and `v_a` without constant term. The polynomial `S(Y) = R(Y + z)` then satisfies `S(v) = 0`, and
`v` has the same linear part as `Φ(t)`. A substitution without constant terms and with invertible
linear part has an inverse substitution (`Singularity.Model.exists_subst_inverse_of_mul_eq_one`),
so it is injective and `S = 0`. Shifting back,
`R(Y) = S(Y - z) = 0`, and `q = 0` since `ρ` is injective.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Polydisc

variable {k L P : Type*} [Field k] [Field L] [Algebra k L] [Field P] {n : ℕ}

/-- **Algebraic independence from an invertible linear part.** Let `Φ : L → P[[X]]` be a ring map
sending the intermediate field `E` to constant series. If the coefficients of `X_b` in `Φ(t_a)`
form a matrix with nonzero determinant, then the `t_a` are algebraically independent over `E`. -/
theorem algebraicIndependent_of_det_ne_zero {E : IntermediateField k L}
    (Φ : L →+* MvPowerSeries (Fin n) P) (hE : ∀ b ∈ E, Φ b = C (constantCoeff (Φ b)))
    {t : Fin n → L}
    (hdet : (Matrix.of fun a b : Fin n => coeff (Finsupp.single b 1) (Φ (t a))).det ≠ 0) :
    AlgebraicIndependent E t := by
  classical
  let ρ : E →+* P := constantCoeff.comp (Φ.comp (algebraMap E L))
  let z : Fin n → P := fun a => constantCoeff (Φ (t a))
  let v : Fin n → MvPowerSeries (Fin n) P := fun a => Φ (t a) - C (z a)
  have hv0 : ∀ a, constantCoeff (v a) = 0 := fun a => by simp [v, z]
  have hvdet : (Matrix.of fun a b : Fin n => coeff (Finsupp.single b 1) (v a)).det ≠ 0 := by
    refine ne_of_eq_of_ne (congrArg Matrix.det ?_) hdet
    ext a b
    simp [v, coeff_C]
  -- The substitution of `v` has an inverse substitution `G`, so it is injective.
  obtain ⟨G, hG0, -, hGv⟩ := Model.exists_subst_inverse_of_mul_eq_one v
    (Matrix.of fun a b : Fin n => coeff (Finsupp.single b 1) (v a)) _ hv0 (fun _ _ => rfl)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hvdet))
  have hinj : ∀ F : MvPowerSeries (Fin n) P, subst v F = 0 → F = 0 := fun F hF => calc
    F = subst (fun a => subst G (v a)) F := by
      rw [show (fun a => subst G (v a)) = X from funext hGv, subst_self, id_eq]
    _ = subst G (subst v F) := (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hv0)
      (hasSubst_of_constantCoeff_zero hG0) F).symm
    _ = 0 := by rw [hF, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hG0), map_zero]
  -- `Φ` on `E` is `ρ` followed by the constant series.
  have hcomp : Φ.comp (algebraMap E L) = (algebraMap P (MvPowerSeries (Fin n) P)).comp ρ :=
    RingHom.ext fun b => by
      rw [← c_eq_algebraMap]
      exact hE b b.2
  -- Translation by `z` on polynomials over `P`, and its inverse.
  let up : MvPolynomial (Fin n) P →ₐ[P] MvPolynomial (Fin n) P :=
    MvPolynomial.aeval fun a => MvPolynomial.X a + MvPolynomial.C (z a)
  let down : MvPolynomial (Fin n) P →ₐ[P] MvPolynomial (Fin n) P :=
    MvPolynomial.aeval fun a => MvPolynomial.X a - MvPolynomial.C (z a)
  have hdown : down.comp up = AlgHom.id P _ :=
    MvPolynomial.algHom_ext fun a => by simp [up, down]
  have hup : (MvPolynomial.aeval v).comp up = MvPolynomial.aeval fun a => Φ (t a) :=
    MvPolynomial.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C, up, v,
        ← c_eq_algebraMap, sub_add_cancel]
  refine (algebraicIndependent_iff ..).2 fun q hq => ?_
  have hR : MvPolynomial.aeval (fun a => Φ (t a)) (q.map ρ) = 0 := by
    have h := congrArg Φ hq
    rw [MvPolynomial.map_aeval, map_zero, hcomp, ← MvPolynomial.eval₂Hom_map_hom] at h
    rw [MvPolynomial.aeval_eq_eval₂Hom]
    exact h
  have hsubst :
      subst v ((up (q.map ρ) : MvPolynomial (Fin n) P) : MvPowerSeries (Fin n) P) = 0 := by
    rw [subst_coe, ← AlgHom.comp_apply, hup, hR]
  have hzero : up (q.map ρ) = 0 :=
    MvPolynomial.coe_eq_zero_iff.1 (hinj _ hsubst)
  have hmap : q.map ρ = 0 := calc
    q.map ρ = (down.comp up) (q.map ρ) := by rw [hdown]; rfl
    _ = 0 := by rw [AlgHom.comp_apply, hzero, map_zero]
  exact MvPolynomial.map_injective ρ ρ.injective (hmap.trans (map_zero _).symm)

end Singularity.Polydisc
