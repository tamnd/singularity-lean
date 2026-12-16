/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Lipschitz.Symbol
import Singularity.Charts.Letter.Spec.HenselValue
import Singularity.Charts.Letter.Spec.SmallInvIdeal
import Singularity.Charts.Proof.HenselFunClosure

/-!
# Hensel's lemma in the admissible subring

Part S2 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Fix an admissible Gauss point `(P₀, c₀)` for `U`, and write `adm` for the
admissible subring of Hensel values at `(P₀, c₀)` (`Charts.Letter.admissibleSubring`). A square
system `F` with coefficients in `adm`, a near root `z₀` in `adm` and a Jacobian determinant that
has a near inverse `y` in `adm` has exactly one root near `z₀`, and this root lies in `adm`.

## Main results

* `Charts.Letter.exists_unique_solution_mem_admissibleSubring`: the square system form.
* `Charts.Letter.exists_unique_root_mem_admissibleSubring`: the form for one polynomial in one
  variable.

## The proof

Choose for each `s ∈ adm` a Henselian function `g s` with residue `a s` and value `s` at
`π₀ = evalWithInv U P₀ c₀`. Replace each coefficient `s` of `F` by a variable `X s` of
`B = 𝒪_K[Y, X][X s : s ∈ adm]`, and send `X s` to `g s π` over each point `π`. The reduction of the
new system at the residues of `z₀` vanishes, and its Jacobian determinant is a unit: in both cases
the lift `a'` of the reduction has `|π₀ a'| < 1` by the residue bound, so lies in the ideal by
`Charts.Letter.mem_smallInvIdeal_of_absVal_lt_one`. The Hensel closure
(`Charts.HenselFun.IsHenselFun.hensel`) gives Henselian solutions, and their values at `π₀` are
the root. Uniqueness is the uniqueness of solutions of the Hensel system over `adm` modulo its ball
ideal, at the inclusion (`Charts.HenselSystem.IsSolution.unique`).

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
  {U : MvPolynomial (Fin n) (unitBall K)} {P₀ : K →ₐ[k] HahnSeries ℝ κ}
  {c₀ : Fin n → HahnSeries ℝ κ}

/-- Two roots near `z₀` of a square system over `adm` with a near inverse of the Jacobian
determinant are equal: both are solutions of one Hensel system over `adm` at the inclusion. -/
private theorem eq_of_root_of_root (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    {m : ℕ} (F : Fin m → MvPolynomial (Fin m) Ω)
    (hF : ∀ i d, (F i).coeff d ∈ admissibleSubring U P₀ c₀)
    (z₀ : Fin m → Ω) (hz₀ : ∀ l, z₀ l ∈ admissibleSubring U P₀ c₀)
    (hF₀ : ∀ i, absVal (eval z₀ (F i)) < 1)
    (y : Ω) (hy : y ∈ admissibleSubring U P₀ c₀)
    (hdet : absVal (eval z₀ (jacobianDet F) * y - 1) < 1) {z z' : Fin m → Ω}
    (hz : ∀ i, eval z (F i) = 0) (hzz : ∀ l, absVal (z l - z₀ l) < 1)
    (hz' : ∀ i, eval z' (F i) = 0) (hzz' : ∀ l, absVal (z' l - z₀ l) < 1) : z = z' := by
  classical
  set R := admissibleSubring U P₀ c₀
  have hB : R ≤ Valuation.integer (absVal (κ := κ)) := fun x hx =>
    absVal_le_one_of_mem_admissibleSubring hA hx
  let φ : Ω → R := fun x => if h : x ∈ R then ⟨x, h⟩ else 0
  have hφ : φ 0 = 0 := by simp [φ]
  have hF' : ∀ i, map R.subtype (mvMapCoeffs φ (F i)) = F i := fun i => by
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_map, coeff_mvMapCoeffs hφ]
    simp [φ, hF i d]
  have hev : ∀ (w : Fin m → R) (Q : MvPolynomial (Fin m) R),
      ((aeval w Q : R) : Ω) = eval (fun l => (w l : Ω)) (map R.subtype Q) := fun w Q => by
    rw [eval_map]
    exact HenselSystem.apply_aeval_eq_eval₂ R.subtype w Q
  have hJ : map R.subtype (jacobianDet fun i => mvMapCoeffs φ (F i)) = jacobianDet F := by
    rw [← jacobianDet_map]
    exact congrArg jacobianDet (funext hF')
  let p : HenselSystem R (ballIdeal hB) :=
    { m := m
      G := fun i => mvMapCoeffs φ (F i)
      y₀ := fun l => ⟨z₀ l, hz₀ l⟩
      hG := fun i => mem_ballIdeal.2 (by rw [hev, hF']; exact hF₀ i)
      hJ := ⟨⟨y, hy⟩, mem_ballIdeal.2 (by
        show absVal (((aeval (fun l => (⟨z₀ l, hz₀ l⟩ : R)) _ : R) : Ω) * y - 1) < 1
        rw [hev, hJ]
        exact hdet)⟩ }
  have hsol : ∀ w : Fin m → Ω, (∀ i, eval w (F i) = 0) → (∀ l, absVal (w l - z₀ l) < 1) →
      p.IsSolution R.subtype w := fun w hw hww =>
    ⟨fun i => by rw [← eval_map, hF']; exact hw i, hww⟩
  exact HenselSystem.IsSolution.unique (isAdmissiblePoint_subtype hB) (hsol z hz hzz)
    (hsol z' hz' hzz')

/-- `x` is the value at `π₀` of a Henselian function of `(A, I)`. -/
private def IsVal {A : Type u} [CommRing A] (I : Ideal A) (π₀ : A →+* Ω) (x : Ω) : Prop :=
  ∃ g a, HenselFun.IsHenselFun I g a ∧ x = g π₀

/-- The existence half, for any `(A, I)` and admissible `π₀` whose small values come from `I`. -/
private theorem exists_root_isVal {A : Type u} [CommRing A] {I : Ideal A} {π₀ : A →+* Ω}
    (hπ₀ : IsAdmissiblePoint I π₀) (hI : ∀ a, absVal (π₀ a) < 1 → a ∈ I) {m : ℕ}
    (F : Fin m → MvPolynomial (Fin m) Ω) (hF : ∀ i d, IsVal I π₀ ((F i).coeff d))
    (z₀ : Fin m → Ω) (hz₀ : ∀ l, IsVal I π₀ (z₀ l)) (hF₀ : ∀ i, absVal (eval z₀ (F i)) < 1)
    (y : Ω) (hy : IsVal I π₀ y) (hdet : absVal (eval z₀ (jacobianDet F) * y - 1) < 1) :
    ∃ z : Fin m → Ω, (∀ l, IsVal I π₀ (z l)) ∧ (∀ l, absVal (z l - z₀ l) < 1) ∧
      ∀ i, eval z (F i) = 0 := by
  classical
  -- A Henselian function `g s` with value `s` at `π₀`, for each value `s`.
  choose g a hg hgs using fun s : Subtype (IsVal I π₀) => s.2
  -- The coefficients become variables `X s`, sent to `g s π` over `π`.
  let T : (A →+* Ω) → (MvPolynomial (Subtype (IsVal I π₀)) A →+* Ω) := fun π =>
    eval₂Hom π fun s => g s π
  let τ : MvPolynomial (Subtype (IsVal I π₀)) A →+* A ⧸ I :=
    eval₂Hom (Ideal.Quotient.mk I) fun s => Ideal.Quotient.mk I (a s)
  have hT : ∀ b a', Ideal.Quotient.mk I a' = τ b →
      HenselFun.IsHenselFun I (fun π => T π b) a' := fun b a' h =>
    HenselFun.IsHenselFun.eval₂ (fun π => π) (Ideal.Quotient.mk I)
      (fun b' _ h' => (HenselFun.isHenselFun_apply b').of_sub_mem (Ideal.Quotient.eq.1 h'.symm))
      (fun π s => g s π) a hg b a' h
  have hTX : ∀ s, T π₀ (X s) = s.1 := fun s => (eval₂Hom_X' _ _ _).trans (hgs s).symm
  let φ : Ω → MvPolynomial (Subtype (IsVal I π₀)) A := fun x =>
    if h : IsVal I π₀ x ∧ x ≠ 0 then X ⟨x, h.1⟩ else 0
  have hφ : φ 0 = 0 := by simp [φ]
  let G := fun i : Fin m => mvMapCoeffs φ (F i)
  have hmap : ∀ i, map (T π₀) (G i) = F i := fun i => by
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_map, coeff_mvMapCoeffs hφ]
    by_cases h : (F i).coeff d = 0
    · rw [h, hφ, map_zero]
    · simp only [φ, hF i d, h, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
      exact hTX _
  have hJF : map (T π₀) (jacobianDet G) = jacobianDet F := by
    rw [← jacobianDet_map]
    exact congrArg jacobianDet (funext hmap)
  -- The residues of `z₀`, and the residue bound at `π₀`.
  let y₀ : Fin m → A := fun l => a ⟨z₀ l, hz₀ l⟩
  have hz₀' : (fun l => g ⟨z₀ l, hz₀ l⟩ π₀) = z₀ := funext fun l => (hgs _).symm
  have hres : ∀ P, absVal (eval₂ (T π₀) z₀ P) < 1 →
      eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P = 0 := fun P hP => by
    obtain ⟨a', ha'⟩ :=
      Ideal.Quotient.mk_surjective (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P)
    have h := ((HenselFun.IsHenselFun.eval₂ T τ hT (fun π l => g ⟨z₀ l, hz₀ l⟩ π) y₀
      (fun l => hg _) P a' ha').absVal_sub_lt_and_le_one hπ₀).1
    change absVal (eval₂ (T π₀) (fun l => g ⟨z₀ l, hz₀ l⟩ π₀) P - π₀ a') < 1 at h
    rw [hz₀'] at h
    have h' : absVal (π₀ a') < 1 := by
      rw [show π₀ a' = eval₂ (T π₀) z₀ P - (eval₂ (T π₀) z₀ P - π₀ a') by ring]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt hP h)
    rw [← ha', Ideal.Quotient.eq_zero_iff_mem]
    exact hI _ h'
  have hG' : ∀ i, eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (G i) = 0 := fun i =>
    hres _ (by rw [← eval_map, hmap]; exact hF₀ i)
  have hJ' : IsUnit (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (jacobianDet G)) := by
    have h := hres (jacobianDet G * C (X ⟨y, hy⟩) - 1) (by
      rw [← eval_map, map_sub, map_mul, map_C, map_one, hJF, eval_sub, eval_mul, eval_C, map_one,
        hTX]
      exact hdet)
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_one, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one _ h
  -- The Henselian solutions, read at `π₀`.
  obtain ⟨w, hw, hsol⟩ := HenselFun.IsHenselFun.hensel T τ hT G y₀ hG' hJ'
  refine ⟨w π₀, fun l => ⟨_, _, hw l, rfl⟩, fun l => ?_, fun i => ?_⟩
  · have h1 := ((hw l).absVal_sub_lt_and_le_one hπ₀).1
    have h2 := ((hg ⟨z₀ l, hz₀ l⟩).absVal_sub_lt_and_le_one hπ₀).1
    rw [← hgs] at h2
    rw [show w π₀ l - z₀ l = (w π₀ l - π₀ (y₀ l)) - (z₀ l - π₀ (y₀ l)) by ring]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt h1 h2)
  · rw [← hmap i, eval_map]
    exact hsol π₀ hπ₀ i

/-- **Hensel's lemma in the admissible subring.** At an admissible Gauss point `(P₀, c₀)`, a square
system `F` with coefficients in `adm`, a near root `z₀` in `adm` and a near inverse `y ∈ adm` of
its Jacobian determinant at `z₀` has exactly one root `z` near `z₀`, and `z` lies in `adm`. -/
theorem exists_unique_solution_mem_admissibleSubring
    (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    (hG : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀) {m : ℕ}
    (F : Fin m → MvPolynomial (Fin m) Ω) (hF : ∀ i d, (F i).coeff d ∈ admissibleSubring U P₀ c₀)
    (z₀ : Fin m → Ω) (hz₀ : ∀ l, z₀ l ∈ admissibleSubring U P₀ c₀)
    (hF₀ : ∀ i, absVal (eval z₀ (F i)) < 1)
    (y : Ω) (hy : y ∈ admissibleSubring U P₀ c₀)
    (hdet : absVal (eval z₀ (jacobianDet F) * y - 1) < 1) :
    ∃ z : Fin m → Ω, (∀ l, z l ∈ admissibleSubring U P₀ c₀) ∧ (∀ l, absVal (z l - z₀ l) < 1) ∧
      (∀ i, eval z (F i) = 0) ∧
      ∀ z' : Fin m → Ω, (∀ i, eval z' (F i) = 0) → (∀ l, absVal (z' l - z₀ l) < 1) → z' = z := by
  obtain ⟨z, hzR, hzz, hz⟩ := exists_root_isVal (isAdmissiblePoint_evalWithInv hA)
    (fun _ ha => mem_smallInvIdeal_of_absVal_lt_one hA hG ha) F hF z₀ hz₀ hF₀ y hy hdet
  exact ⟨z, hzR, hzz, hz, fun z' hz' hzz' =>
    eq_of_root_of_root hA F hF z₀ hz₀ hF₀ y hy hdet hz' hzz' hz hzz⟩

/-- **Newton's lemma in the admissible subring**, one variable. At an admissible Gauss point
`(P₀, c₀)`, a polynomial `G` with coefficients in `adm`, a near root `θ₀ ∈ adm` and a near
inverse `y ∈ adm` of `G'(θ₀)` give exactly one root `θ` of `G` near `θ₀`, and `θ ∈ adm`. -/
theorem exists_unique_root_mem_admissibleSubring
    (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀)
    (hG : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀) (G : Polynomial Ω)
    (hGc : ∀ i, G.coeff i ∈ admissibleSubring U P₀ c₀)
    (θ₀ : Ω) (hθ₀ : θ₀ ∈ admissibleSubring U P₀ c₀) (hG₀ : absVal (G.eval θ₀) < 1)
    (y : Ω) (hy : y ∈ admissibleSubring U P₀ c₀)
    (hdet : absVal (G.derivative.eval θ₀ * y - 1) < 1) :
    ∃ θ ∈ admissibleSubring U P₀ c₀, absVal (θ - θ₀) < 1 ∧ G.eval θ = 0 ∧
      ∀ θ', G.eval θ' = 0 → absVal (θ' - θ₀) < 1 → θ' = θ := by
  have hev : ∀ (P : Polynomial Ω) (w : Fin 1 → Ω),
      eval w (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) Ω) P) = P.eval (w 0) := fun P w => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, eval_X]
    exact congrArg (fun f => Polynomial.eval₂ f (w 0) P) (RingHom.ext fun c => eval_C c)
  have hF : ∀ (_ : Fin 1) d, (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) Ω) G).coeff d ∈
      admissibleSubring U P₀ c₀ := fun _ d => by
    rw [Polynomial.aeval_eq_sum_range, coeff_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [coeff_smul, smul_eq_mul, X_pow_eq_monomial, coeff_monomial]
    split_ifs
    · exact Subring.mul_mem _ (hGc i) (Subring.one_mem _)
    · rw [mul_zero]
      exact Subring.zero_mem _
  have hJ : ∀ w : Fin 1 → Ω,
      eval w (jacobianDet fun _ : Fin 1 => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) Ω) G) =
        G.derivative.eval (w 0) := fun w => by
    rw [jacobianDet, Matrix.det_fin_one, Matrix.of_apply, Derivation.map_aeval, pderiv_X_self,
      smul_eq_mul, mul_one, hev]
  obtain ⟨z, hzR, hzz, hz, hu⟩ := exists_unique_solution_mem_admissibleSubring hA hG
    (fun _ => Polynomial.aeval (X 0) G) hF (fun _ => θ₀) (fun _ => hθ₀)
    (fun _ => by rw [hev]; exact hG₀) y hy (by rw [hJ]; exact hdet)
  refine ⟨z 0, hzR 0, hzz 0, by rw [← hev G z]; exact hz 0, fun θ' hθ' hθθ' => ?_⟩
  exact congrFun (hu (fun _ => θ') (fun _ => by rw [hev]; exact hθ') fun _ => hθθ') 0

end Singularity.Charts.Letter
