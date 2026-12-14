/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.System.ConnectedNilpotent
import Singularity.Charts.Proof.Words.MoveSystem

/-!
# Connected subgroups of the move system on the classes over `k`

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-7, part 1: the objects that carry
the nilpotence of connected subgroups (item T-4) to the move system on the classes over `k`.

Over a finitely generated `K`, a graded-trivial automorphism `g` moves a point `P` over `k` so
that every coefficient of every value lies in the closure `κ₁` of a finite set over `κ₀`. The
coefficient action over `κ₁` fixes the moved point, so its conjugate by `g` fixes the class of
`P` and acts on `κ` as the automorphism itself. The fibre of a move system with the grade of the
classes over `k` is the set of graded classes over `k` of `P`, and conjugation by this
identification embeds the finite-rank-support group of the move system into the equivariant
permutations.

## Main definitions

* `Letter.conjCoeffAut`: the coefficient action over `κ₁` conjugated by `g`.
* `Letter.fiberEquiv`: the fibre of the move system through `y₀` as the graded classes over `k`
  of a point with the grade of `y₀`.
* `Letter.fiberGroupEmbedding`: the finite-rank-support group of the move system as a group of
  equivariant permutations.

## Main results

* `Letter.exists_Gp_coeff_mem_closure`: a good base point, up to `Gp`.
* `Letter.conjCoeffAut_smul_mk`, `Letter.res_conjCoeffAut`: the conjugated action fixes the
  class of `P` and acts on `κ` as the automorphism itself.
* `Letter.eRk_le_of_le`, `Letter.isFlat_of_le`: the algebraic matroids of `κ` over `κ₀ ≤ κ₁`.
* `Letter.fiberGroupEmbedding_injective`: the embedding is injective.
-/

open Cardinal Singularity.Dimension

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### A good base point -/

/-- **A good base point.** Let `κ` be algebraically closed of characteristic `p` with
`trdeg_k κ > ℵ₀`, and let `K` be finitely generated over `k`. For a point `P` over `k`, some
graded-trivial isometric `k`-automorphism `g` puts every coefficient of every value of `g ∘ P` in
the closure over `κ₀` of a finite set. The automorphism of
`exists_gradedTrivial_coeff_mem_closure_finite` sends the values of `P` on `k` to the constants,
so it fixes `k`. -/
theorem exists_Gp_coeff_mem_closure {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (hK : K.FG) (κ₀ : IntermediateField k κ) (P : pointsOver K) :
    ∃ g ∈ Gp k κ, ∃ S : Finset κ, ∀ f : K, ∀ r,
      ((g : Ω ≃ₐ[k] Ω) (P.1 f)).coeff r ∈ (AlgebraicIndependent.matroid κ₀ κ).closure S := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  obtain ⟨ρ, hρ, S, hk, hS⟩ := exists_gradedTrivial_coeff_mem_closure_finite h0 hK
    (gradedMoveFixingFlat_of_aleph0_lt h0 κ₀) (toIsoPoint P) (toIsoPoint_isResOverK P)
  have hρk : ∀ c : k, ρ (algebraMap k Ω c) = algebraMap k Ω c := fun c => by
    have e := hk c
    change ρ (P.1 (algebraMap k K c)) = _ at e
    rwa [AlgHom.commutes] at e
  refine ⟨isometricAut.ofIso ⟨ρ, gradedTrivial_le_isometryGroup hρ⟩ hρk,
    mem_Gp.2 (mem_kGp.2 ?_), S, hS⟩
  change ((isometricAut.toIso (isometricAut.ofIso ⟨ρ, gradedTrivial_le_isometryGroup hρ⟩ hρk) :
    isometryGroup (κ := κ)) : Ω ≃+* Ω) ∈ gradedTrivial
  rw [isometricAut.toIso_ofIso]
  exact hρ

/-! ### The conjugated coefficient action -/

variable (κ₁ : IntermediateField k κ)

/-- The coefficient action over `κ₁` conjugated by `g`: `σ ↦ g⁻¹ * coeffAut κ₁ σ * g`. -/
def conjCoeffAut (g : isometricAut k κ) : (κ ≃ₐ[κ₁] κ) →* isometricAut k κ where
  toFun σ := g⁻¹ * coeffAut κ₁ σ * g
  map_one' := by rw [map_one, mul_one, inv_mul_cancel]
  map_mul' σ τ := by
    rw [map_mul]
    group

theorem conjCoeffAut_apply (g : isometricAut k κ) (σ : κ ≃ₐ[κ₁] κ) :
    conjCoeffAut κ₁ g σ = g⁻¹ * coeffAut κ₁ σ * g :=
  rfl

variable {κ₁}

/-- When every coefficient of every value of `g ∘ P` lies in `κ₁`, the conjugated coefficient
action fixes the class of `P`. -/
theorem conjCoeffAut_smul_mk {g : isometricAut k κ} {P : pointsOver K}
    (hP : ∀ f r, ((g : Ω ≃ₐ[k] Ω) (P.1 f)).coeff r ∈ κ₁) (σ : κ ≃ₐ[κ₁] κ) :
    conjCoeffAut κ₁ g σ • mkPointClassOver P = mkPointClassOver P := by
  rw [conjCoeffAut_apply, mul_smul, mul_smul, smul_mkPointClassOver g, smul_mkPointClassOver,
    smulPt_eq_self (P := smulPt g P) (g := coeffAut κ₁ σ)
      (fun f => coeffEquiv_eq_self_of_coeff_mem σ (hP f)),
    ← smul_mkPointClassOver, inv_smul_smul]

/-- For `g ∈ Gp`, the conjugated coefficient action acts on `κ` as the automorphism itself. -/
theorem res_conjCoeffAut {g : isometricAut k κ} (hg : g ∈ Gp k κ) (σ : κ ≃ₐ[κ₁] κ) (c : κ) :
    isometricAut.res (conjCoeffAut κ₁ g σ) c = σ c := by
  rw [conjCoeffAut_apply, map_mul, map_mul, map_inv, Gp_res hg, inv_one, one_mul, mul_one,
    isometricAut.res_apply, coeffAut_apply]
  have e : coeffEquiv σ.toRingEquiv (HahnSeries.C c) = HahnSeries.C (σ c) := by
    ext r
    rw [coeffEquiv_coeff, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    split_ifs
    · rfl
    · exact map_zero _
  rw [e, Monomialization.residue_C]

/-! ### The algebraic matroids over a tower -/

variable {κ₀ : IntermediateField k κ}

theorem closure_subset_closure_of_le (h : κ₀ ≤ κ₁) (s : Set κ) :
    (AlgebraicIndependent.matroid κ₀ κ).closure s ⊆
      (AlgebraicIndependent.matroid κ₁ κ).closure s := by
  rw [closure_algebraicMatroid_tower (K := k) (L := κ₀),
    closure_algebraicMatroid_tower (K := k) (L := κ₁)]
  refine Matroid.closure_subset_closure _ (Set.union_subset_union_left _ ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.1, h x.2⟩, rfl⟩

theorem indep_of_le (h : κ₀ ≤ κ₁) {J : Set κ} (hJ : (AlgebraicIndependent.matroid κ₁ κ).Indep J) :
    (AlgebraicIndependent.matroid κ₀ κ).Indep J :=
  (Matroid.indep_iff_forall_notMem_closure_sdiff (M := AlgebraicIndependent.matroid κ₀ κ)
    (Set.subset_univ _)).2 fun _ he hcl =>
      (Matroid.indep_iff_forall_notMem_closure_sdiff (M := AlgebraicIndependent.matroid κ₁ κ)
        (Set.subset_univ _)).1 hJ he (closure_subset_closure_of_le h _ hcl)

/-- The rank over a larger field is at most the rank over a smaller one. -/
theorem eRk_le_of_le (h : κ₀ ≤ κ₁) (X : Set κ) :
    (AlgebraicIndependent.matroid κ₁ κ).eRk X ≤ (AlgebraicIndependent.matroid κ₀ κ).eRk X := by
  obtain ⟨J, hJ⟩ := (AlgebraicIndependent.matroid κ₁ κ).exists_isBasis X
  rw [← hJ.encard_eq_eRk, ← (indep_of_le h hJ.indep).eRk_eq_encard]
  exact Matroid.eRk_mono _ hJ.subset

/-- A flat over `κ₀` that contains `κ₁` is a flat over `κ₁`. -/
theorem isFlat_of_le (h : κ₀ ≤ κ₁) {B : Set κ} (hB : (AlgebraicIndependent.matroid κ₀ κ).IsFlat B)
    (hκ : (κ₁ : Set κ) ⊆ B) : (AlgebraicIndependent.matroid κ₁ κ).IsFlat B := by
  have e : ∀ L : IntermediateField k κ, (L : Set κ) ⊆ B →
      (AlgebraicIndependent.matroid L κ).closure B =
        (AlgebraicIndependent.matroid k κ).closure B := by
    intro L hL
    rw [closure_algebraicMatroid_tower (K := k) (L := L), Set.union_eq_right.2]
    rintro _ ⟨x, rfl⟩
    exact hL x.2
  rw [Matroid.isFlat_iff_closure_eq, e κ₁ hκ, ← e κ₀ ((SetLike.coe_subset_coe.2 h).trans hκ),
    hB.closure]

/-! ### The fibre and the finite-rank-support group -/

variable {I : Type*} {N n : ℕ}
  (S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n)

/-- When the move system has the grade of the classes over `k`, its fibre through `y₀` is the set
of graded classes over `k` of a point `P` with the grade of `y₀`. -/
def fiberEquiv (hgrade : S.grade = grade) {y₀ : PointClassOver K} {P : pointsOver K}
    (h : grade (mkPointClassOver P) = grade y₀) : S.Fiber y₀ ≃ gradedClassesOver K P :=
  Equiv.subtypeEquivRight (p := fun y => S.grade y = S.grade y₀)
    (q := fun y => y ∈ gradedClassesOver K P) fun y => by
      rw [hgrade, ← h]
      exact Iff.rfl

variable {S}

theorem coe_fiberEquiv (hgrade : S.grade = grade) {y₀ : PointClassOver K} {P : pointsOver K}
    (h : grade (mkPointClassOver P) = grade y₀) (y : S.Fiber y₀) :
    ((fiberEquiv S hgrade h y : gradedClassesOver K P) : PointClassOver K) = y.1 :=
  rfl

theorem coe_fiberEquiv_symm (hgrade : S.grade = grade) {y₀ : PointClassOver K}
    {P : pointsOver K} (h : grade (mkPointClassOver P) = grade y₀) (y : gradedClassesOver K P) :
    ((fiberEquiv S hgrade h).symm y).1 = y :=
  rfl

/-- **The fibre group embedding.** When the move system has the grade and the graded-trivial
subgroup of the classes over `k`, conjugation by `fiberEquiv` sends its finite-rank-support group
to equivariant permutations. -/
def fiberGroupEmbedding (hgrade : S.grade = grade) (hGp : S.Gp = Gp k κ) {y₀ : PointClassOver K}
    {P : pointsOver K} (h : grade (mkPointClassOver P) = grade y₀) :
    S.finiteRankSupportSubgroup y₀ →* equivariantPermsOver K P where
  toFun γ := ⟨(fiberEquiv S hgrade h).permCongr γ.1, fun t ht y => by
    obtain ⟨hG, -⟩ := γ.2
    exact Subtype.ext (hG t (by rw [hGp]; exact ht) ((fiberEquiv S hgrade h).symm y)
      ((fiberEquiv S hgrade h).symm (t • y)) rfl)⟩
  map_one' := Subtype.ext (Equiv.ext fun y => by simp)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun y => by simp)

theorem fiberGroupEmbedding_apply (hgrade : S.grade = grade) (hGp : S.Gp = Gp k κ)
    {y₀ : PointClassOver K} {P : pointsOver K} (h : grade (mkPointClassOver P) = grade y₀)
    (γ : S.finiteRankSupportSubgroup y₀) (y : gradedClassesOver K P) :
    (((fiberGroupEmbedding hgrade hGp h γ).1 y : gradedClassesOver K P) : PointClassOver K) =
      (γ.1 ((fiberEquiv S hgrade h).symm y)).1 :=
  rfl

theorem fiberGroupEmbedding_injective (hgrade : S.grade = grade) (hGp : S.Gp = Gp k κ)
    {y₀ : PointClassOver K} {P : pointsOver K} (h : grade (mkPointClassOver P) = grade y₀) :
    Function.Injective (fiberGroupEmbedding hgrade hGp h) := fun _ _ hγ =>
  Subtype.ext ((fiberEquiv S hgrade h).permCongr.injective (congrArg Subtype.val hγ))

end

end Singularity.Charts.Letter
