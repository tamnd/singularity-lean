/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.HullDefs

/-!
# Smooth zeros of polynomial systems are separable

Part of item F25 of the plan for Statement F (issue #1434), the algebraic input of the proof that
the zeros of an integral family with a Jacobian of constant absolute value are separable.

Let `a` be a zero of `j` polynomials `g_i` in `j` variables over a field `F`, at which the
Jacobian determinant `det (∂g_i / ∂X_m)(a)` does not vanish. Applying the universal derivation `d`
of `L = F(a)` to `g_i(a) = 0` gives `∑_m (∂g_i / ∂X_m)(a) d a_m = 0`, so every `d a_m` vanishes, and
then `d` vanishes on `L`. So `Ω[L/F] = 0`: the extension is formally unramified and essentially of
finite type, hence finite and separable.

A finite extension of a closed subfield of a spherically complete field is again closed, since it
is a finite-dimensional space over a complete nontrivially valued field.

## Main results

* `Singularity.Polydisc.derivation_aeval_eq_sum`: the chain rule
  `D (g(x)) = ∑_m (∂_m g)(x) • D (x_m)` for a derivation that kills the coefficients.
* `Singularity.Polydisc.finiteDimensional_isSeparable_of_jacobian`: the Jacobian criterion.
* `Singularity.Polydisc.isValuedClosed_adjoin_of_isIntegral`: finite extensions of closed fields
  are closed.
* `Singularity.Polydisc.valueAt_coe`: the value of a polynomial is its evaluation.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

namespace Singularity.Polydisc

section Jacobian

/-- **Chain rule.** For a derivation `D` that kills the coefficients,
`D (g(x)) = ∑_m (∂_m g)(x) • D (x_m)`. -/
theorem derivation_aeval_eq_sum {R A M σ : Type*} [Fintype σ] [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    (D : Derivation R A M) (x : σ → A) (g : MvPolynomial σ R) :
    D (aeval x g) = ∑ m, aeval x (pderiv m g) • D (x m) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e : ∀ m, aeval x (pderiv m (p * X i)) • D (x m) =
        x i • (aeval x (pderiv m p) • D (x m)) + if m = i then aeval x p • D (x m) else 0 := by
      intro m
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X, add_smul, mul_smul, mul_smul, add_comm]
      by_cases h : m = i
      · subst h
        simp
      · simp [Ne.symm h, h]
    rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_add_distrib, ← Finset.smul_sum, ← hp,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, add_comm]

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {j : ℕ}

/-- If `∑_m M_im • v_m = 0` for every `i` and `M` has a nonzero determinant, then `v = 0`. -/
private theorem eq_zero_of_sum_smul_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {M : Matrix (Fin j) (Fin j) K} (hM : M.det ≠ 0) {v : Fin j → V}
    (hv : ∀ i, ∑ m, M i m • v m = 0) (m' : Fin j) : v m' = 0 := by
  have h : ∑ i, M⁻¹ m' i • ∑ m, M i m • v m = v m' := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM), Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [← h]
  simp [hv]

/-- **Jacobian criterion.** A zero `a` of `j` polynomials in `j` variables over `F`, at which the
Jacobian determinant does not vanish, generates a finite separable extension of `F`. -/
theorem finiteDimensional_isSeparable_of_jacobian {g : Fin j → MvPolynomial (Fin j) F}
    {a : Fin j → L} (hg : ∀ i, aeval a (g i) = 0)
    (hdet : (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0) :
    FiniteDimensional F (IntermediateField.adjoin F (Set.range a)) ∧
      Algebra.IsSeparable F (IntermediateField.adjoin F (Set.range a)) := by
  set K := IntermediateField.adjoin F (Set.range a)
  let a' : Fin j → K := fun m => ⟨a m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩
  have hval : ∀ q : MvPolynomial (Fin j) F, ((aeval a' q : K) : L) = aeval a q := fun q => by
    show K.val (aeval a' q) = _
    rw [comp_aeval_apply]
    rfl
  have hdet' : (Matrix.of fun i m => aeval a' (pderiv m (g i))).det ≠ 0 := by
    intro h0
    apply hdet
    have := congrArg K.val.toRingHom h0
    rw [map_zero, RingHom.map_det] at this
    rw [← this]
    congr 1
    ext i m
    exact (hval _).symm
  let D := KaehlerDifferential.D F K
  have hDa : ∀ m, D (a' m) = 0 := by
    refine eq_zero_of_sum_smul_eq_zero hdet' fun i => ?_
    have h0 : aeval a' (g i) = 0 := Subtype.ext ((hval _).trans (hg i))
    simp only [Matrix.of_apply]
    rw [← derivation_aeval_eq_sum, h0, map_zero]
  have hD : ∀ x : K, D x = 0 := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact hDa m
    | algebraMap c => exact D.map_algebraMap c
    | add x y hx hy ihx ihy =>
      exact (congrArg D (show (⟨x + y, _⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl)).trans
        (by rw [map_add, ihx, ihy, add_zero])
    | inv x hx ih =>
      exact (congrArg D (show (⟨x⁻¹, _⟩ : K) = (⟨x, hx⟩ : K)⁻¹ from rfl)).trans
        (by rw [Derivation.leibniz_inv, ih, smul_zero])
    | mul x y hx hy ihx ihy =>
      exact (congrArg D (show (⟨x * y, _⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl)).trans
        (by rw [Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero])
  have hΩ : ∀ ω : Ω[K⁄F], ω = 0 := fun ω => by
    have hle : Submodule.span K (Set.range D) ≤ ⊥ :=
      Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hD x)
    rw [KaehlerDifferential.span_range_derivation] at hle
    exact (Submodule.mem_bot K).1 (hle Submodule.mem_top)
  have : Algebra.FormallyUnramified F K := ⟨⟨fun x y => by rw [hΩ x, hΩ y]⟩⟩
  exact ⟨Algebra.FormallyUnramified.finite_of_free F K,
    Algebra.FormallyUnramified.isSeparable F K⟩

end Jacobian

section Closed

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **A finite extension of a closed field is closed.** Let `(P, w)` be spherically complete and
`F` a closed subfield on which `w` is not trivial. The field generated over `F` by a finite set of
elements integral over `F` is closed. -/
theorem isValuedClosed_adjoin_of_isIntegral (hsc : IsSphericallyComplete w) {F : Subfield P}
    (hF : IsValuedClosed w (F : Set P)) (hFv : ∃ x ∈ F, w x ≠ 0 ∧ w x ≠ 1)
    {T : Set P} (hT : T.Finite) (hTi : ∀ x ∈ T, IsIntegral F x) :
    IsValuedClosed w ((IntermediateField.adjoin F T : IntermediateField F P) : Set P) := by
  obtain ⟨x₀, hx₀F, hx₀0, hx₀1⟩ := hFv
  let : Valued P ℝ≥0 := Valued.mk' w
  have : (Valued.v : Valuation P ℝ≥0).IsNontrivial := ⟨⟨x₀, hx₀0, hx₀1⟩⟩
  have : CompleteSpace P := Arc.completeSpace_of_isSphericallyComplete hsc
  let := T3CompletionDegree.rankOne (Valued.v : Valuation P ℝ≥0)
  let := Valued.toNormedField P ℝ≥0
  have hFcl : IsClosed (F : Set P) := closure_subset_iff_isClosed.1 fun x hx =>
    hF (T3PDegreeAtMostM.mem_closure_iff_valuation.1 hx)
  have : CompleteSpace F := hFcl.completeSpace_coe
  let : NontriviallyNormedField F := NontriviallyNormedField.ofNormNeOne
    ⟨⟨x₀, hx₀F⟩, fun h => hx₀0 (by rw [show x₀ = 0 from congrArg Subtype.val h, map_zero]), by
      change ‖x₀‖ ≠ 1
      rw [T3CompletionDegree.norm_eq]
      exact_mod_cast hx₀1⟩
  have : ContinuousSMul F P :=
    ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  have : Finite T := hT.to_subtype
  have : FiniteDimensional F (IntermediateField.adjoin F T) :=
    IntermediateField.finiteDimensional_adjoin hTi
  have hcl := Submodule.closed_of_finiteDimensional (𝕜 := F)
    (IntermediateField.adjoin F T).toSubalgebra.toSubmodule
  exact fun x hx => hcl.closure_subset (T3PDegreeAtMostM.mem_closure_iff_valuation.2 hx)

/-- The value of a polynomial at a point is its evaluation. -/
theorem valueAt_coe {σ : Type*} (x : σ → P) (g : MvPolynomial σ P) :
    valueAt w x (g : MvPowerSeries σ P) = MvPolynomial.eval x g := by
  refine HasValueAt.valueAt_eq (hasValueAt_iff_hasValuedSum.2 ?_)
  have h := hasValuedSum_of_support_subset (w := w)
    (g := fun u => MvPowerSeries.coeff u (g : MvPowerSeries σ P) * pointMonomial x u) g.support
    fun u hu => by rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hu, zero_mul]
  simpa only [MvPolynomial.coeff_coe, MvPolynomial.eval_eq, pointMonomial, Finsupp.prod] using h

end Closed

end Singularity.Polydisc
