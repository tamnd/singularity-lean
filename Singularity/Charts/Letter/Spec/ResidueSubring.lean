/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.HenselValue
import Singularity.Charts.Letter.Spec.SmallInvIdeal
import Singularity.Charts.Proof.Words.Generic

/-!
# The residues of the admissible subring

Fix a polynomial `U` over the integers `𝒪_K` of `K`, a point `P₀` and parameters `c₀`, with
`(P₀, c₀)` admissible for `U`, and write `π₀ = evalWithInv U P₀ c₀`. This file describes the
residues of the admissible subring `admissibleSubring U P₀ c₀`, and gives three ways to see that
an admissible element is a unit modulo the small elements of the subring.

## Main results

* `Charts.Letter.residueSubring`: the residues of the admissible elements of the closed unit ball.
* `Charts.Letter.coe_residueSubring`: they are the residues of the values `π₀ a`,
  `a ∈ 𝒪_K[Y, X]`, so the image of `k_K[X][1/Ū]`, not the residue field of `K(c₀)`.
* `Charts.Letter.residue_evalWithInv_eq_zero_iff`: at a Gauss point, the residue of `π₀ a`
  vanishes exactly when `a ∈ smallInvIdeal U`.
* `Charts.Letter.exists_mul_sub_one_of_residue`, `Charts.Letter.exists_mul_sub_one_of_sub`: an
  admissible `x` has an admissible `y` with `|x y - 1| < 1` when its residue is invertible in the
  residue subring, or when `x` is near a unit of `𝒪_K`.
* `Charts.Letter.inv_mem_of_mul_eq_eval`: a factor of `U(P₀, c₀)` in the subring has its inverse
  in the subring.
* `Charts.Letter.exists_integral_isAdmissibleAt`: a nonzero polynomial over `K`, scaled by a
  constant, has coefficients in `𝒪_K` and is admissible at generic constants.

This is part of block B3.4b (the Henselian specialization of a letter) in the proof of
Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}

/-- The residues of the admissible elements of the closed unit ball. -/
noncomputable def residueSubring (U : MvPolynomial (Fin n) (unitBall K)) (P₀ : K →ₐ[k] Ω)
    (c₀ : Fin n → Ω) : Subring κ :=
  ((admissibleSubring U P₀ c₀).comap (absVal (κ := κ)).integer.subtype).map residueRingHom

variable {U : MvPolynomial (Fin n) (unitBall K)} {P₀ : K →ₐ[k] HahnSeries ℝ κ}
  {c₀ : Fin n → HahnSeries ℝ κ}

theorem mem_residueSubring {r : κ} :
    r ∈ residueSubring U P₀ c₀ ↔
      ∃ x ∈ admissibleSubring U P₀ c₀, absVal x ≤ 1 ∧ residue x = r := by
  rw [residueSubring, Subring.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, y.2, rfl⟩
  · rintro ⟨x, hx, h1, rfl⟩
    exact ⟨⟨x, h1⟩, hx, rfl⟩

/-- The residues of the admissible subring are those of the values of `π₀`. -/
theorem coe_residueSubring (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀) :
    (residueSubring U P₀ c₀ : Set κ) = Set.range fun a => residue (evalWithInv U P₀ c₀ a) := by
  ext r
  rw [SetLike.mem_coe, mem_residueSubring]
  constructor
  · rintro ⟨x, ⟨g, a, hg, rfl⟩, -, rfl⟩
    exact ⟨a, (Monomialization.residue_eq_of_absVal_sub_lt_one
      (hg.absVal_sub_lt_and_le_one (isAdmissiblePoint_evalWithInv hA)).1).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, evalWithInv_mem_admissibleSubring U P₀ c₀ a,
      (isAdmissiblePoint_evalWithInv hA).1 a, rfl⟩

/-- At a Gauss point, the kernel of the residue of `π₀` is `smallInvIdeal U`. -/
theorem residue_evalWithInv_eq_zero_iff (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    (hG : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀)
    (a : MvPolynomial (Option (Fin n)) (unitBall K)) :
    residue (evalWithInv U P₀ c₀ a) = 0 ↔ a ∈ smallInvIdeal U := by
  rw [residue_eq_zero_iff ((isAdmissiblePoint_evalWithInv hA).1 a)]
  exact ⟨mem_smallInvIdeal_of_absVal_lt_one hA hG, (isAdmissiblePoint_evalWithInv hA).2 a⟩

/-- An admissible `x` whose residue is invertible in the residue subring is a unit modulo the
small elements of the admissible subring. -/
theorem exists_mul_sub_one_of_residue (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    {x : Ω} (hx : x ∈ admissibleSubring U P₀ c₀) {r : κ} (hr : r ∈ residueSubring U P₀ c₀)
    (hxr : residue x * r = 1) :
    ∃ y ∈ admissibleSubring U P₀ c₀, absVal (x * y - 1) < 1 := by
  obtain ⟨y, hy, hy1, rfl⟩ := mem_residueSubring.1 hr
  refine ⟨y, hy, ?_⟩
  have hx1 := absVal_le_one_of_mem_admissibleSubring hA hx
  have hle : absVal (x * y - 1) ≤ 1 :=
    absVal_le_one_of_mem_admissibleSubring hA (sub_mem (mul_mem hx hy) (one_mem _))
  refine (residue_eq_zero_iff hle).1 ?_
  have e : residue (x * y - 1) + residue (1 : Ω) = residue (x * y) := by
    rw [← Monomialization.residue_add, sub_add_cancel]
  rw [Monomialization.residue_mul hx1 hy1, hxr,
    show residue (1 : Ω) = 1 by simpa using Monomialization.residue_C (1 : κ)] at e
  linear_combination e

/-- An `x` near a unit `r` of `𝒪_K` (read through `P₀`) is a unit modulo the small elements of
the admissible subring, with `y = P₀ r⁻¹`. -/
theorem exists_mul_sub_one_of_sub (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    {x : Ω} (r : unitBall K) (hr : absVal ((r : K) : Ω) = 1)
    (hxr : absVal (x - P₀ (r : K)) < 1) :
    ∃ y ∈ admissibleSubring U P₀ c₀, absVal (x * y - 1) < 1 := by
  have hr0 : (r : K) ≠ 0 := fun h => by simp [h] at hr
  have hinv : (r : K)⁻¹ ∈ unitBall K := by
    show absVal (((r : K)⁻¹ : K) : Ω) ≤ 1
    rw [IntermediateField.coe_inv, map_inv₀, hr, inv_one]
  refine ⟨P₀ (r : K)⁻¹, apply_mem_admissibleSubring U P₀ c₀ ⟨_, hinv⟩, ?_⟩
  have e : x * P₀ (r : K)⁻¹ - 1 = (x - P₀ (r : K)) * P₀ (r : K)⁻¹ := by
    rw [sub_mul, ← map_mul, mul_inv_cancel₀ hr0, map_one]
  have hP : absVal (P₀ (r : K)⁻¹) = 1 :=
    (hA.isPt _).trans (by rw [IntermediateField.coe_inv, map_inv₀, hr, inv_one])
  rw [e, map_mul, hP, mul_one]
  exact hxr

/-- A factor `x` of `U(P₀, c₀)` whose cofactor is admissible has its inverse in the admissible
subring. -/
theorem inv_mem_of_mul_eq_eval (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    {x w : Ω} (hw : w ∈ admissibleSubring U P₀ c₀)
    (hxw : x * w = eval₂ ((P₀ : K →+* Ω).comp (unitBall K).subtype) c₀ U) :
    x⁻¹ ∈ admissibleSubring U P₀ c₀ := by
  have hu : eval₂ ((P₀ : K →+* Ω).comp (unitBall K).subtype) c₀ U ≠ 0 := by
    have h := hA.ne_zero
    rwa [evalAt_apply, eval₂_map] at h
  have hxw0 : x * w ≠ 0 := by rw [hxw]; exact hu
  have e : x⁻¹ = w * (eval₂ ((P₀ : K →+* Ω).comp (unitBall K).subtype) c₀ U)⁻¹ := by
    rw [← hxw, mul_inv, mul_left_comm, mul_inv_cancel₀ (right_ne_zero_of_mul hxw0), mul_one]
  rw [e]
  exact mul_mem hw (inv_eval_mem_admissibleSubring U P₀ c₀)

/-- **Integral forms of a denominator.** A nonzero `Ũ` over `K`, divided by a coefficient of
largest absolute value, has coefficients in `𝒪_K`, and it is admissible at the constants
`(α₀, t₀)` when these are generic over the residues of `P₀`. -/
theorem exists_integral_isAdmissibleAt {N : ℕ} (Ũ : MvPolynomial (Fin N) K) (hŨ : Ũ ≠ 0)
    {P₀ : K →ₐ[k] Ω} (hP₀ : IsPt P₀) {α₀ : Fin N → κ} {t₀ : κ}
    (gen : Words.IsGenericTupleOver k (residueFieldImage P₀)
      (Fin.snoc (α := fun _ => κ) α₀ t₀)) :
    ∃ (r : K) (U₀ : MvPolynomial (Fin N) (unitBall K)), r ≠ 0 ∧
      map (unitBall K).subtype U₀ = C r * Ũ ∧
      IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P₀
        (constParams α₀ t₀) := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Ũ.support.exists_max_image (fun d => absVal ((Ũ.coeff d : K) : Ω))
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hŨ))
  have hu0 : Ũ.coeff d₀ ≠ 0 := mem_support_iff.1 hd₀
  -- Divide by the coefficient of largest absolute value.
  have hle : ∀ d, absVal (((Ũ.coeff d₀)⁻¹ * Ũ.coeff d : K) : Ω) ≤ 1 := by
    intro d
    by_cases h0 : Ũ.coeff d = 0
    · rw [h0, mul_zero, IntermediateField.coe_zero, map_zero]
      exact zero_le_one
    rw [IntermediateField.coe_mul, map_mul, IntermediateField.coe_inv, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax d (mem_support_iff.2 h0)) zero_le
  have hrange : C (Ũ.coeff d₀)⁻¹ * Ũ ∈ Set.range (map (unitBall K).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨(Ũ.coeff d₀)⁻¹ * Ũ.coeff d, hle d⟩, (MvPolynomial.coeff_C_mul _ _ _).symm⟩
  obtain ⟨U₀, hU₀⟩ := hrange
  refine ⟨(Ũ.coeff d₀)⁻¹, U₀, inv_ne_zero hu0, hU₀, ?_⟩
  have hc1 : U₀.coeff d₀ = 1 := by
    apply Subtype.ext
    have h := congrArg (fun p => p.coeff d₀) hU₀
    rw [coeff_map, coeff_C_mul, inv_mul_cancel₀ hu0] at h
    simpa using h
  -- `P₀` on `𝒪_K`, landing in the closed unit ball of `Ω`, and its residues.
  let φ : unitBall K →+* (absVal (κ := κ)).integer :=
    ((P₀ : K →+* Ω).comp (unitBall K).subtype).codRestrict _ fun z => (hP₀ z).trans_le z.2
  let F := IntermediateField.adjoin k (residueFieldImage P₀)
  let ψ : unitBall K →+* F := (residueRingHom.comp φ).codRestrict F fun z =>
    IntermediateField.subset_adjoin k _ ⟨(z : K), (hP₀ z).trans_le z.2, rfl⟩
  let cα : Fin N → (absVal (κ := κ)).integer := fun i => ⟨HahnSeries.C (α₀ i), absVal_C_le_one _⟩
  have hind : AlgebraicIndependent F α₀ := by
    have h := (show AlgebraicIndependent F (Fin.snoc (α := fun _ => κ) α₀ t₀) from gen).comp
      Fin.castSucc (Fin.castSucc_injective N)
    simpa using h
  set v := evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc (map (unitBall K).subtype U₀))
  have hvw : v = (absVal (κ := κ)).integer.subtype (eval₂ φ cα U₀) := by
    rw [eval₂_comp_left]
    simp only [v, evalAt_apply, eval₂_rename, eval₂_map]
    refine congrArg₂ (fun f g => eval₂ f g U₀) (RingHom.ext fun _ => rfl) (funext fun i => ?_)
    simp [cα]
  have h1 : absVal v ≤ 1 := by
    rw [hvw]
    exact (eval₂ φ cα U₀).2
  -- The residue of `v` is a polynomial in `α₀` over the residues of `P₀`, nonzero (its
  -- coefficient at `d₀` is `1`), so it does not vanish.
  have hres : residue v ≠ 0 := by
    rw [hvw]
    change residueRingHom (eval₂ φ cα U₀) ≠ 0
    have hψ : residueRingHom.comp φ = (algebraMap F κ).comp ψ := RingHom.ext fun _ => rfl
    have hα : (residueRingHom ∘ cα) = α₀ := funext fun i => Monomialization.residue_C (α₀ i)
    rw [eval₂_comp_left, hψ, hα, ← eval₂_map, ← aeval_def]
    intro h
    have h0 : map ψ U₀ = 0 := (injective_iff_map_eq_zero _).1 hind _ h
    have h2 := congrArg (fun p => p.coeff d₀) h0
    rw [coeff_map, hc1, map_one] at h2
    simp at h2
  refine ⟨hP₀, fun i => ?_, le_antisymm h1 ?_⟩
  · cases i using Fin.lastCases with
    | last => rw [constParams_last]; exact absVal_C_le_one _
    | cast j => rw [constParams_castSucc]; exact absVal_C_le_one _
  · exact not_lt.1 fun h => hres (Monomialization.residue_eq_zero_of_absVal_lt_one h)

/-- The bridge between the two ways of writing an integral denominator in the first variables. -/
theorem isAdmissibleAt_map_rename {N : ℕ} {U₀ : MvPolynomial (Fin N) (unitBall K)}
    {P₀ : K →ₐ[k] Ω} {c₀ : Fin (N + 1) → Ω}
    (h : IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P₀ c₀) :
    IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₀)) P₀ c₀ := by
  rwa [map_rename]

end Singularity.Charts.Letter
