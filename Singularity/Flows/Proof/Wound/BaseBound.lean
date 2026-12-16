/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Flows.Proof.Large.Hahn
import Singularity.Flows.Proof.Level.Isometric.Embed
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis
import Singularity.Flows.Proof.Wound.FiniteOrbits
import Singularity.Flows.Terminal.HasseBound

/-!
# The bound on wound transporters over a field with a finite `p`-basis

Let `k₁` be a field of characteristic `p` with a finite absolute `p`-basis `u`, and let `E₁ = k₁((t^ℝ))` be the Hahn field over `k₁` with the absolute value `|f| = exp (-ord f)`. This file shows that the constants `u_s` form an orthonormal `p`-basis of `E₁`, and deduces from the bound on wound transporters (`Singularity.Wound.unitriangularNormLeOneOfWound`) that a lower unitriangular matrix over `E₁` stabilizing the span of a wound set over `k₁` has integral entries. For an algebraically closed `k₁` this is `Singularity.Wound.absVal_le_one_of_isWound`, with the empty `p`-basis.

This is a step of item F33 of the plan for the proof of Statement F (issue #1434): the finite orbit lemma over a field with a finite `p`-basis.

## Main results

* `Singularity.Wound.constResidueEquiv`: the residue field of `E₁` is `k₁`, through the residues of the constants.
* `Singularity.Wound.isOrthonormalPBasis_algebraMap`: the constants `u_s` form an orthonormal `p`-basis of `E₁`.
* `Singularity.Wound.absVal_le_one_of_isWound_pBasis`: the bound on lower unitriangular matrices over `E₁` stabilizing the span of a wound set.

## The proof

The residue field of `E₁` is `k₁`, so the residues of the constants `u_s` form a `p`-basis of it. Every value of `E₁` is a `p`-th power, and `E₁` is spherically complete, so lifts of a finite `p`-basis of the residue field form an orthonormal `p`-basis (`Singularity.isOrthonormalPBasis_of_isSphericallyComplete`). The lifts are chosen to be the constants. The values of the monomials `t^γ` have all `p`-power roots `t^(γ / p^e)`, which is the remaining hypothesis of the bound on wound transporters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal HahnSeries

universe u

namespace Singularity

namespace Wound

variable {p : ℕ} [Fact p.Prime] {k₁ : Type u} [Field k₁]

/-- The residue of a constant of `k₁((t^ℝ))`. -/
noncomputable def constResidue :
    k₁ →+* LargeField.ResidueField (Charts.absVal (κ := k₁)) :=
  (IsLocalRing.residue _).comp ((HahnSeries.C : k₁ →+* HahnSeries ℝ k₁).codRestrict
    (Charts.absVal (κ := k₁)).valuationSubring fun c =>
      (Valuation.mem_valuationSubring_iff _ _).2 (Charts.absVal_C_le_one c))

theorem constResidue_apply (c : k₁) :
    constResidue c = LargeField.res Charts.absVal (HahnSeries.C c : HahnSeries ℝ k₁) :=
  (LargeField.res_of_le_one (Charts.absVal_C_le_one c)).symm

/-- **The residue field of `k₁((t^ℝ))` is `k₁`**, through the residues of the constants. -/
noncomputable def constResidueEquiv :
    k₁ ≃+* LargeField.ResidueField (Charts.absVal (κ := k₁)) :=
  RingEquiv.ofBijective constResidue (by
    convert LargeField.res_C_bijective (κ := k₁) using 1
    funext c
    exact constResidue_apply c)

theorem constResidueEquiv_apply (c : k₁) : constResidueEquiv c = constResidue c :=
  rfl

variable [CharP k₁ p]

/-- Every value of `k₁((t^ℝ))` is a `p`-th power of a value. -/
theorem exists_absVal_eq_pow {x : HahnSeries ℝ k₁} (hx : x ≠ 0) :
    ∃ c : HahnSeries ℝ k₁, Charts.absVal x = Charts.absVal c ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpos : 0 < Charts.absVal x ^ ((p : ℝ)⁻¹) :=
    NNReal.rpow_pos (pos_iff_ne_zero.2 ((map_ne_zero _).2 hx))
  obtain ⟨c, hc⟩ := Charts.exists_absVal_eq (κ := k₁) hpos
  exact ⟨c, by rw [hc, NNReal.rpow_inv_natCast_pow _ hp]⟩

/-- Every value of `k₁((t^ℝ))` is the value of an element with all `p`-power roots, a monomial
`t^γ` with the roots `t^(γ / p^e)`. -/
theorem exists_absVal_eq_forall_root (r : ℝ≥0) :
    ∃ x : HahnSeries ℝ k₁, Charts.absVal x = r ∧ ∀ e : ℕ, ∃ y, y ^ p ^ e = x := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, map_zero _, fun e => ⟨0, zero_pow (pow_ne_zero e hp)⟩⟩
  refine ⟨single (-Real.log r) 1, Charts.absVal_single_neg_log (pos_iff_ne_zero.2 hr),
    fun e => ⟨single (-Real.log r / (p ^ e : ℕ)) 1, ?_⟩⟩
  have hpe : ((p ^ e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero e hp)
  rw [single_pow, one_pow, nsmul_eq_mul, mul_div_cancel₀ _ hpe]

/-- **The constants of a `p`-basis are an orthonormal `p`-basis.** If `u` is a finite `p`-basis
of `k₁`, then the constants `u_s` form an orthonormal `p`-basis of `k₁((t^ℝ))`. -/
theorem isOrthonormalPBasis_algebraMap [ExpChar (HahnSeries ℝ k₁) p] {j : ℕ} {u : Fin j → k₁}
    (hu : IsAbsolutePBasis p u) :
    IsOrthonormalPBasis p (Charts.absVal (κ := k₁))
      fun s => algebraMap k₁ (HahnSeries ℝ k₁) (u s) := by
  classical
  have : CharP (HahnSeries ℝ k₁) p :=
    charP_of_injective_algebraMap (algebraMap k₁ (HahnSeries ℝ k₁)).injective p
  set e := constResidueEquiv (k₁ := k₁)
  have : CharP (LargeField.ResidueField (Charts.absVal (κ := k₁))) p :=
    charP_of_injective_ringHom (f := e.toRingHom) e.injective p
  have hτ : IsAbsolutePBasis p fun s => e (u s) := hu.map e
  obtain ⟨f, hf⟩ := hτ.exists_equiv_image
  -- The lifts of the residues are constants.
  set ℓ : LargeField.ResidueField (Charts.absVal (κ := k₁)) →
      (Charts.absVal (κ := k₁)).valuationSubring := fun y =>
    ⟨HahnSeries.C (e.symm y), (Valuation.mem_valuationSubring_iff _ _).2
      (Charts.absVal_C_le_one _)⟩ with hℓ
  have hres : ∀ y, IsLocalRing.residue _ (ℓ y) = y := fun y => e.apply_symm_apply y
  have ho := (isOrthonormalPBasis_of_isSphericallyComplete Charts.isSphericallyComplete_absVal
    (fun x hx => exists_absVal_eq_pow hx) hτ.isPBasis_image hres).comp_equiv f
  convert ho using 1
  funext s
  simp only [Function.comp_apply, hℓ, hf, RingEquiv.symm_apply_apply, algebraMap_hahnSeries_apply]

/-- **The bound on wound transporters over a field with a finite `p`-basis.** Let `u` be a
finite `p`-basis of `k₁` and `J` a wound set of polynomials of bounded total degree over `k₁`.
Then a lower unitriangular matrix over `k₁((t^ℝ))` whose linear substitution stabilizes the span
of `J` has entries of absolute value at most `1`. -/
theorem absVal_le_one_of_isWound_pBasis {j m : ℕ} {u : Fin j → k₁} (hu : IsAbsolutePBasis p u)
    {J : Set (MvPolynomial (Fin m) k₁)} (hJ : BoundedTotalDegree J) (hW : IsWound J)
    {τ : Matrix (Fin m) (Fin m) (HahnSeries ℝ k₁)} (hτ : IsLowerUnitriangular τ)
    (h : (spanMap (algebraMap k₁ (HahnSeries ℝ k₁)) J).map (linearSubst τ).toLinearMap =
      spanMap (algebraMap k₁ (HahnSeries ℝ k₁)) J) (a l : Fin m) :
    Charts.absVal (τ a l) ≤ 1 := by
  have : CharP (HahnSeries ℝ k₁) p :=
    charP_of_injective_algebraMap (algebraMap k₁ (HahnSeries ℝ k₁)).injective p
  have hone : ∀ x : k₁, x ≠ 0 → Charts.absVal (algebraMap k₁ (HahnSeries ℝ k₁) x) = 1 ∧
      Charts.absVal (algebraMap k₁ (HahnSeries ℝ k₁) x) = 1 := fun x hx => by
    rw [algebraMap_hahnSeries_apply]
    exact ⟨Charts.absVal_C hx, Charts.absVal_C hx⟩
  have ho : IsOrthonormalPBasis p (Charts.absVal (κ := k₁))
      (Sum.elim (fun s => algebraMap k₁ (HahnSeries ℝ k₁) (u s)) (Fin.elim0 : Fin 0 → _)) := by
    convert (isOrthonormalPBasis_algebraMap hu).comp_equiv (Equiv.sumEmpty (Fin j) (Fin 0))
      using 1
    funext s
    rcases s with s | s
    · rfl
    · exact s.elim0
  exact unitriangularNormLeOneOfWound (p := p) k₁ j m u J hu hJ hW (HahnSeries ℝ k₁)
    Charts.absVal exists_absVal_eq_forall_root (algebraMap k₁ _) (algebraMap k₁ _) 0 Fin.elim0
    hone ho τ hτ h a l

end Wound

end Singularity
