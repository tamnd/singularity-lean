/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Henselian
import Singularity.Control.PowerSeriesAdic
import Singularity.Flows.Proof.Polydisc.AlgHomExt

/-!
# Algebra maps into power series with prescribed values on a separating basis

Item PC.9 of issue #1432, the existence half of the factorization lemma. Let `k ⊆ K` be fields, let
`t` be a family of elements of `K` algebraically independent over `k`, and let `K` be finite and
separable over the subfield `E = k(t)` it generates. Let `σ` be finite and let `g_i` be power series
over `K` in the variables `σ` with constant terms `g_i(0) = t_i`. Then there is a `k`-algebra map
`Φ : K → K[[σ]]` with `Φ(t_i) = g_i` whose constant term is the identity, and it is unique.

The proof has three steps.
1. The map on `E`. Through `E ≅ k(X_i)`, the map `P ↦ P(g)` on polynomials extends to fractions,
   since a nonzero `P` goes to a series with constant term `P(t) ≠ 0`, which is a unit.
2. The root. Let `y` generate `K` over `E` and let `F` be its minimal polynomial, mapped to
   `K[[σ]]` by step 1. The ring `K[[σ]]` is complete for the ideal `(σ)` of the variables, so it is
   Henselian there. The constant term of `F(y)` is `0`, and the constant term of `F'(y)` is nonzero
   since `F` is separable. So `F` has a root `Y` with `Y ≡ y` modulo `(σ)`.
3. The map. `Φ` sends `y` to `Y`. Its constant term is an `E`-algebra map `K → K` fixing `y`, so it is
   the identity.
Uniqueness is `Singularity.Polydisc.algHom_ext_of_isSeparable`.

With `σ = Fin d`, `t = ξ` and `g_i = ξ_i (1 + X_i)` on a monomial coordinate and `ξ_i + X_i`
otherwise, this gives the constructor of `Singularity.Charts.IsCoordinateBall`: a coordinate ball `q`
exists on coordinates `ξ` that form a separating transcendence basis.

Two models. With `K = E = k(x, y)`, `g_x = x` and `g_y = y + xX`, the generator is trivial and `Φ` is
the translation `y ↦ y + xX`. Over a field of characteristic 2, with `K = k(x, y)(u)` and
`u² + u = y`, the same `g` gives `Φ(u) = u + Σ_{n ≥ 0} (xX)^(2^n)`, the root of `U² + U = y + xX` with
constant term `u` that step 2 produces.

## Main results

* `Singularity.SeparableLift.baseHom`: the map of step 1 on `k(t)`.
* `Singularity.SeparableLift.exists_algHom`: the existence of `Φ`.
* `Singularity.SeparableLift.existsUnique_algHom`: `Φ` is unique.
-/

open MvPowerSeries Polynomial

namespace Singularity.SeparableLift

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι σ : Type*} {t : ι → K}
  {g : ι → MvPowerSeries σ K}

/-- The constant term of `P(g)` is `P(t)` when each `g_i` has constant term `t_i`. -/
theorem constantCoeff_aeval (hg : ∀ i, constantCoeff (g i) = t i) (P : MvPolynomial ι k) :
    constantCoeff (MvPolynomial.aeval g P) = MvPolynomial.aeval t P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hg]

/-- For `t` algebraically independent, `P(g)` is a unit for every nonzero `P`. -/
theorem isUnit_aeval (ht : AlgebraicIndependent k t) (hg : ∀ i, constantCoeff (g i) = t i)
    {P : MvPolynomial ι k} (hP : P ∈ nonZeroDivisors (MvPolynomial ι k)) :
    IsUnit (MvPolynomial.aeval g P) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_aeval hg]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
    (algebraicIndependent_iff_injective_aeval.mp ht)).mpr (nonZeroDivisors.ne_zero hP))

/-- The map `k(t) → K[[σ]]` sending `t_i` to `g_i`: the extension of `P ↦ P(g)` to fractions, read
through `k(t) ≅ k(X_i)`. -/
noncomputable def baseHom (ht : AlgebraicIndependent k t) (hg : ∀ i, constantCoeff (g i) = t i) :
    IntermediateField.adjoin k (Set.range t) →+* MvPowerSeries σ K :=
  (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι k))
    (S := FractionRing (MvPolynomial ι k)) (g := (MvPolynomial.aeval g).toRingHom)
    fun P => isUnit_aeval ht hg P.2).comp ht.aevalEquivField.symm.toRingHom

theorem baseHom_aevalEquivField (ht : AlgebraicIndependent k t)
    (hg : ∀ i, constantCoeff (g i) = t i) (P : MvPolynomial ι k) :
    baseHom ht hg (ht.aevalEquivField
      (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) P)) = MvPolynomial.aeval g P := by
  simp [baseHom, IsLocalization.lift_eq]

/-- The member `t_i` of `k(t)`. -/
theorem mk_eq_aevalEquivField (ht : AlgebraicIndependent k t) (i : ι) :
    (⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range t)) =
      ht.aevalEquivField
        (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.X i)) :=
  Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])

/-- The map of step 1 sends `t_i` to `g_i`. -/
theorem baseHom_mk (ht : AlgebraicIndependent k t) (hg : ∀ i, constantCoeff (g i) = t i) (i : ι) :
    baseHom ht hg ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = g i := by
  rw [mk_eq_aevalEquivField ht, baseHom_aevalEquivField, MvPolynomial.aeval_X]

/-- The map of step 1 is the identity on constant terms. -/
theorem constantCoeff_comp_baseHom (ht : AlgebraicIndependent k t)
    (hg : ∀ i, constantCoeff (g i) = t i) :
    (constantCoeff : MvPowerSeries σ K →+* K).comp (baseHom ht hg) =
      algebraMap (IntermediateField.adjoin k (Set.range t)) K := by
  have h : ((constantCoeff : MvPowerSeries σ K →+* K).comp (baseHom ht hg)).comp
      (ht.aevalEquivField : FractionRing (MvPolynomial ι k) →+*
        IntermediateField.adjoin k (Set.range t)) =
      (algebraMap (IntermediateField.adjoin k (Set.range t)) K).comp ht.aevalEquivField := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι k)) (RingHom.ext fun P => ?_)
    change constantCoeff (baseHom ht hg (ht.aevalEquivField
        (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) P))) =
      ((ht.aevalEquivField
        (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) P) : _) : K)
    rw [baseHom_aevalEquivField, constantCoeff_aeval hg, ht.aevalEquivField_algebraMap_apply_coe]
  refine RingHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := ht.aevalEquivField.surjective x
  exact DFunLike.congr_fun h a

/-- **Existence.** Let `t` be algebraically independent over `k` with `K` finite and separable over
`k(t)`, and let `g_i` be power series over `K` in finitely many variables with constant terms `t_i`.
Then some `k`-algebra map `Φ : K → K[[σ]]` with constant term the identity sends each `t_i` to `g_i`. -/
theorem exists_algHom [Finite σ] (ht : AlgebraicIndependent k t)
    [FiniteDimensional (IntermediateField.adjoin k (Set.range t)) K]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K]
    (hg : ∀ i, constantCoeff (g i) = t i) :
    ∃ Φ : K →ₐ[k] MvPowerSeries σ K, (∀ x, constantCoeff (Φ x) = x) ∧ ∀ i, Φ (t i) = g i := by
  set E := IntermediateField.adjoin k (Set.range t)
  set ψ := baseHom ht hg
  have hψ := constantCoeff_comp_baseHom ht hg
  let pb := Field.powerBasisOfFiniteOfSeparable E K
  set F := (minpoly E pb.gen).map ψ
  have hev : ∀ (Z : MvPowerSeries σ K) (p : E[X]),
      constantCoeff ((p.map ψ).eval Z) = aeval (constantCoeff Z) p := by
    intro Z p
    rw [eval_map, hom_eval₂, hψ, aeval_def]
  have hsep : (minpoly E pb.gen).Separable := Algebra.IsSeparable.isSeparable E pb.gen
  -- Step 2: the Hensel root.
  have := isAdicComplete_varIdeal (σ := σ) (R := K)
  have h₁ : F.eval (MvPowerSeries.C pb.gen) ∈ varIdeal σ K :=
    mem_varIdeal_of_constantCoeff_eq_zero (by rw [hev, MvPowerSeries.constantCoeff_C, minpoly.aeval])
  have h₂ : IsUnit (Ideal.Quotient.mk (varIdeal σ K) (F.derivative.eval (MvPowerSeries.C pb.gen))) := by
    refine IsUnit.map _ (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_))
    rw [derivative_map, hev, MvPowerSeries.constantCoeff_C]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E _)
  obtain ⟨Y, hY, hYsub⟩ := HenselianRing.is_henselian F
    ((minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)).map ψ) _ h₁ h₂
  have hY0 : constantCoeff Y = pb.gen := by
    have := constantCoeff_eq_zero_of_mem_varIdeal hYsub
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  -- Step 3: the map, through the `E`-algebra structure of `K[[σ]]` given by `ψ`.
  let _ : Algebra E (MvPowerSeries σ K) := ψ.toAlgebra
  have hroot : aeval Y (minpoly E pb.gen) = 0 := by
    rw [aeval_def, ← eval_map]
    exact hY
  set Φ₀ : K →+* MvPowerSeries σ K := (pb.lift Y hroot : K →ₐ[E] MvPowerSeries σ K).toRingHom
  have hΦE : ∀ e : E, Φ₀ (algebraMap E K e) = ψ e := fun e => (pb.lift Y hroot).commutes e
  have hΦy : Φ₀ pb.gen = Y := pb.lift_gen Y hroot
  let χ : K →ₐ[E] K :=
    { (constantCoeff : MvPowerSeries σ K →+* K).comp Φ₀ with
      commutes' := fun e => by
        change constantCoeff (Φ₀ (algebraMap E K e)) = _
        rw [hΦE, ← RingHom.comp_apply, hψ] }
  have hχ : χ = AlgHom.id E K := pb.algHom_ext (by
    change constantCoeff (Φ₀ pb.gen) = pb.gen
    rw [hΦy, hY0])
  refine ⟨{ Φ₀ with
    commutes' := fun c => by
      change Φ₀ (algebraMap k K c) = _
      rw [IsScalarTower.algebraMap_apply k E K, hΦE]
      have : algebraMap k E c = ht.aevalEquivField
          (algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.C c)) :=
        Subtype.ext (by
          rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_C]
          rfl)
      rw [this, baseHom_aevalEquivField, MvPolynomial.aeval_C] }, fun x => ?_, fun i => ?_⟩
  · exact DFunLike.congr_fun hχ x
  · change Φ₀ (algebraMap E K ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩) = g i
    rw [hΦE, baseHom_mk]

/-- **Existence and uniqueness.** Under the hypotheses of `exists_algHom`, exactly one `k`-algebra
map `Φ : K → K[[σ]]` with constant term the identity sends each `t_i` to `g_i`. -/
theorem existsUnique_algHom [Finite σ] (ht : AlgebraicIndependent k t)
    [FiniteDimensional (IntermediateField.adjoin k (Set.range t)) K]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K]
    (hg : ∀ i, constantCoeff (g i) = t i) :
    ∃! Φ : K →ₐ[k] MvPowerSeries σ K, (∀ x, constantCoeff (Φ x) = x) ∧ ∀ i, Φ (t i) = g i := by
  obtain ⟨Φ, h0, h1⟩ := exists_algHom ht hg
  exact ⟨Φ, ⟨h0, h1⟩, fun Ψ hΨ => Polydisc.algHom_ext_of_isSeparable t Ψ Φ
    (fun x => by rw [hΨ.1, h0]) (fun i => by rw [hΨ.2, h1])⟩

end Singularity.SeparableLift
