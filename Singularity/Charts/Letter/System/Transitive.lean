/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.FinTrdeg
import Singularity.Charts.Large
import Singularity.Charts.Letter.System.Grade

/-!
# Transitivity and the lift for the classes over `k`

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-3: the axioms `trans` and `lift` of
the move system on the classes over `k`.

For `trans`, let `Ω` be large over `k` and `K` essentially of finite type over `k`. Two points
`P` and `Q` of `K` over `k` give the isometric embedding `Q ∘ P⁻¹` of `P(K)`, a field of finite
transcendence degree over `k`. It extends to an isometric automorphism `g` of `Ω`, and `g` fixes
`k` since `P` and `Q` do. So the isometric `k`-automorphisms act transitively on the classes over
`k`.

For `lift`, the lift of `Charts.exists_isometry_smul_eq_self_residueAut` fixes a representative
`P` of the class exactly, so it carries a point over `k` to itself and fixes `k`.

## Main results

* `exists_isometricAut_comp_eq`: two points over `k` differ by an isometric `k`-automorphism.
* `exists_isometricAut_smul_eq`: the isometric `k`-automorphisms act transitively on the classes
  over `k` (the axiom `trans`).
* `exists_smul_eq_self_and_res_eq`: an automorphism of `κ` over `k` fixing the defining field of
  the grade of `y` is the residue map of an isometric `k`-automorphism fixing `y` (the axiom
  `lift`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### Transitivity -/

/-- Over a large model, two points `P` and `Q` of a field `K` essentially of finite type over `k`
differ by an isometric `k`-automorphism: the isometric embedding `Q ∘ P⁻¹` of `P(K)` extends to
an isometric automorphism of `Ω`, which fixes `k` since `P` and `Q` do. -/
theorem exists_isometricAut_comp_eq (hL : IsLarge k κ) [Algebra.EssFiniteType k K]
    {P Q : K →ₐ[k] HahnSeries ℝ κ} (hP : P ∈ pointsOver K) (hQ : Q ∈ pointsOver K) :
    ∃ g : isometricAut k κ, ∀ f : K,
      (g : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) (P f) = Q f := by
  set e : K ≃ₐ[k] P.fieldRange := AlgEquiv.ofInjectiveField P
  set σ : P.fieldRange →+* HahnSeries ℝ κ := (Q : K →+* HahnSeries ℝ κ).comp (e.symm : _ →+* K)
  have hσ : ∀ c : K, σ (e c) = Q c := fun c => by
    simp only [σ, RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.symm_apply_apply]
  have hσi : IsIsometricEmbedding σ := fun f => by
    obtain ⟨c, rfl⟩ := e.surjective f
    rw [hσ]
    exact (hQ c).trans (hP c).symm
  have hFt : Algebra.trdeg k P.fieldRange ≤ Cardinal.aleph0 :=
    (e.trdeg_eq.symm : Algebra.trdeg k P.fieldRange = Algebra.trdeg k K).trans_le
      (trdeg_lt_aleph0 k K).le
  obtain ⟨g, hg, hgσ⟩ := (hL _ hFt).1 σ hσi
  have hgP : ∀ c : K, g (P c) = Q c := fun c => (hgσ (e c)).trans (hσ c)
  have hk : ∀ c : k, g (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k (HahnSeries ℝ κ) c :=
    fun c => by rw [← P.commutes c, hgP, Q.commutes, P.commutes]
  exact ⟨⟨AlgEquiv.ofRingEquiv hk, mem_isometricAut.2 hg⟩, hgP⟩

/-- **The axiom `trans`.** Over a large model, for `K` essentially of finite type over `k`, the
isometric `k`-automorphisms act transitively on the classes over `k`. -/
theorem exists_isometricAut_smul_eq (hL : IsLarge k κ) [Algebra.EssFiniteType k K]
    (y z : PointClassOver K) : ∃ g : isometricAut k κ, g • y = z := by
  obtain ⟨P, rfl⟩ := exists_eq_mkPointClassOver y
  obtain ⟨Q, rfl⟩ := exists_eq_mkPointClassOver z
  obtain ⟨g, hg⟩ := exists_isometricAut_comp_eq hL P.2 Q.2
  refine ⟨g, ?_⟩
  rw [smul_mkPointClassOver]
  exact congrArg mkPointClassOver (Subtype.ext (AlgHom.ext hg))

/-! ### The lift -/

/-- **The axiom `lift`.** An automorphism of `κ` over `k` fixing the defining field of the grade
of `y` is the residue map of an isometric `k`-automorphism fixing `y`. -/
theorem exists_smul_eq_self_and_res_eq {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (y : PointClassOver K) (τ : κ ≃ₐ[k] κ)
    (hτ : ∀ t ∈ defField (grade y), τ t = t) :
    ∃ g : isometricAut k κ, g • y = y ∧ isometricAut.res g = τ := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  obtain ⟨P, rfl⟩ := exists_eq_mkPointClassOver y
  obtain ⟨g, hgP, hgτ⟩ :=
    exists_isometry_smul_eq_self_residueAut h0 (toIsoPoint P) τ.toRingEquiv fun c hc => hτ c hc
  refine ⟨isometricAut.ofSmulEq hgP, ?_, AlgEquiv.ext fun c => DFunLike.congr_fun hgτ c⟩
  rw [smul_mkPointClassOver, smulPt_ofSmulEq]

end

end Singularity.Charts.Letter
