/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.System.ConnectedNilpotent
import Singularity.Charts.Proof.Words.FiberAction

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

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-! ### The coefficient action on the finite-rank-support group -/

/-- Two stabilizer elements with the same action on the parameters act alike on the
finite-rank-support group. -/
theorem _root_.Singularity.Words.MoveSystem.smul_eq_smul_of_res_eq {F L 𝒜 Y Ξ J : Type*}
    [Field F] [Field L] [Algebra F L] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ}
    {S : Words.MoveSystem F L 𝒜 Y Ξ J N n} {y₀ : Y} {g g' : S.Stab y₀}
    (h : ∀ c : L, g • c = g' • c) (γ : S.finiteRankSupportSubgroup y₀) : g • γ = g' • γ := by
  obtain ⟨-, Z, -, hZ⟩ := γ.2
  have hσ : ∀ t ∈ Z, (g'⁻¹ * g) • t = t := fun t _ => by rw [mul_smul, h, inv_smul_smul]
  refine Subtype.ext (Equiv.ext fun x => ?_)
  change g • γ.1 (g⁻¹ • x) = g' • γ.1 (g'⁻¹ • x)
  have e : g'⁻¹ • x = (g'⁻¹ * g) • g⁻¹ • x := by rw [mul_smul, smul_inv_smul]
  rw [e, hZ _ hσ, mul_smul, smul_inv_smul]

variable (S) in
/-- The conjugated coefficient action as a map to the stabilizer of the class of `P`. -/
def stabCoeff {g : isometricAut k κ} {P : pointsOver K}
    (hP : ∀ f r, ((g : Ω ≃ₐ[k] Ω) (P.1 f)).coeff r ∈ κ₁) :
    (κ ≃ₐ[κ₁] κ) →* S.Stab (mkPointClassOver P) where
  toFun σ := Words.MoveSystem.Stab.mk S (conjCoeffAut κ₁ g σ) (conjCoeffAut_smul_mk hP σ)
  map_one' := Subtype.ext (map_one (conjCoeffAut κ₁ g))
  map_mul' σ τ := Subtype.ext (map_mul (conjCoeffAut κ₁ g) σ τ)

theorem stabCoeff_smul (hres : S.res = isometricAut.res) {g : isometricAut k κ} (hg : g ∈ Gp k κ)
    {P : pointsOver K} (hP : ∀ f r, ((g : Ω ≃ₐ[k] Ω) (P.1 f)).coeff r ∈ κ₁) (σ : κ ≃ₐ[κ₁] κ)
    (c : κ) : stabCoeff S hP σ • c = σ c := by
  rw [Words.MoveSystem.Stab.smul_def, hres]
  exact res_conjCoeffAut hg σ c

/-- The fibre group embedding carries the action through `stabCoeff` to the coefficient action
on the equivariant permutations of the moved point. The conjugating automorphism `g` is in `Gp`,
which commutes with the finite-rank-support group. -/
theorem fiberGroupEmbedding_smul (hgrade : S.grade = grade) (hGp : S.Gp = Gp k κ)
    {g : isometricAut k κ} (hg : g ∈ Gp k κ) {P : pointsOver K}
    (hP : ∀ f r, ((g : Ω ≃ₐ[k] Ω) (P.1 f)).coeff r ∈ κ₁)
    (h : grade (mkPointClassOver (smulPt g P)) = grade (mkPointClassOver P)) (σ : κ ≃ₐ[κ₁] κ)
    (γ : S.finiteRankSupportSubgroup (mkPointClassOver P)) :
    fiberGroupEmbedding hgrade hGp h (stabCoeff S hP σ • γ) =
      coeffAutRestrict K κ₁ (P := smulPt g P) hP σ • fiberGroupEmbedding hgrade hGp h γ := by
  refine Subtype.ext (Equiv.ext fun y => Subtype.ext ?_)
  obtain ⟨hG, -⟩ := γ.2
  have hτ : g⁻¹ * ((coeffAut κ₁ σ)⁻¹ * g * coeffAut κ₁ σ) ∈ S.Gp := by
    rw [hGp]
    refine mul_mem (inv_mem hg) ?_
    simpa using (Gp_normal (k := k) (κ := κ)).conj_mem g hg (coeffAut κ₁ σ)⁻¹
  have key := hG _ hτ
    ((fiberEquiv S hgrade h).symm ((coeffAutRestrict K κ₁ (P := smulPt g P) hP σ)⁻¹ • y))
    ((stabCoeff S hP σ)⁻¹ • (fiberEquiv S hgrade h).symm y) (by
      change (conjCoeffAut κ₁ g σ)⁻¹ • (y : PointClassOver K) =
        _ • (coeffAut κ₁ σ)⁻¹ • (y : PointClassOver K)
      rw [conjCoeffAut_apply, smul_smul]
      congr 1
      group)
  change conjCoeffAut κ₁ g σ •
      (γ.1 ((stabCoeff S hP σ)⁻¹ • (fiberEquiv S hgrade h).symm y)).1 =
    coeffAut κ₁ σ •
      (γ.1 ((fiberEquiv S hgrade h).symm
        ((coeffAutRestrict K κ₁ (P := smulPt g P) hP σ)⁻¹ • y))).1
  rw [key, smul_smul, conjCoeffAut_apply]
  congr 1
  group

/-- When the automorphisms of `κ` over `κ₁ ⊇ κ₀` act on the finite-rank-support group through
stabilizer elements with the same action on `κ`, the supports of rank at most `n` over `κ₀` give
supports of rank at most `n` over `κ₁`. -/
theorem hasBoundedSupport_of_smul_eq {y₀ : PointClassOver K} (hκ : S.defField (S.grade y₀) ≤ κ₁)
    [MulAction (κ ≃ₐ[κ₁] κ) (S.finiteRankSupportSubgroup y₀)] (ψ : (κ ≃ₐ[κ₁] κ) → S.Stab y₀)
    (hψ : ∀ σ (c : κ), ψ σ • c = σ c)
    (hact : ∀ σ (γ : S.finiteRankSupportSubgroup y₀), σ • γ = ψ σ • γ) :
    HasBoundedSupport (κ ≃ₐ[κ₁] κ) (AlgebraicIndependent.matroid κ₁ κ)
      (S.finiteRankSupportSubgroup y₀) n := by
  intro γ
  obtain ⟨A, -, hAn, hAγ⟩ := S.hasBoundedSupport_finiteRankSupportSubgroup y₀ γ
  refine ⟨(AlgebraicIndependent.matroid κ₁ κ).closure A, Matroid.isFlat_closure _, ?_,
    fun σ hσ => ?_⟩
  · rw [Matroid.eRk_closure_eq]
    exact (eRk_le_of_le hκ A).trans hAn
  · rw [hact]
    exact hAγ (ψ σ) fun a ha =>
      (hψ σ a).trans (hσ (Matroid.subset_closure _ A (Set.subset_univ _) ha))

/-- Under the same action, a connected subgroup for the stabilizer over `κ₀` is connected for the
automorphisms of `κ` over `κ₁`, when `κ₁` has finite rank over `κ₀`. A generic element over the
closure `B` of a defining flat and `κ₁` generates it over `B`, and the type orbits over `B` for
the two groups agree. -/
theorem isConnectedSubgroup_of_smul_eq [IsAlgClosed κ]
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ) {y₀ : PointClassOver K}
    (hκ : S.defField (S.grade y₀) ≤ κ₁)
    (hfin : (AlgebraicIndependent.matroid (S.defField (S.grade y₀)) κ).IsRkFinite (κ₁ : Set κ))
    [MulDistribMulAction (κ ≃ₐ[κ₁] κ) (S.finiteRankSupportSubgroup y₀)]
    (ψ : (κ ≃ₐ[κ₁] κ) → S.Stab y₀) (hψ : ∀ σ (c : κ), ψ σ • c = σ c)
    (hact : ∀ σ (γ : S.finiteRankSupportSubgroup y₀), σ • γ = ψ σ • γ)
    {H : Subgroup (S.finiteRankSupportSubgroup y₀)}
    (hH : IsConnectedSubgroup (S.Stab y₀)
      (AlgebraicIndependent.matroid (S.defField (S.grade y₀)) κ) H) :
    IsConnectedSubgroup (κ ≃ₐ[κ₁] κ) (AlgebraicIndependent.matroid κ₁ κ) H := by
  have hG := S.isHomogeneousAction_stab hinf y₀
  have hF := S.hasBoundedSupport_finiteRankSupportSubgroup y₀
  obtain ⟨A, g, hA, rfl⟩ := hH
  set M := AlgebraicIndependent.matroid (S.defField (S.grade y₀)) κ
  have hB : IsFinFlat M (M.closure (A ∪ κ₁)) := isFinFlat_closure (hA.2.union hfin)
  have hAB : A ⊆ M.closure (A ∪ κ₁) :=
    M.subset_closure_of_subset' Set.subset_union_left (Set.subset_univ _)
  have hκB : (κ₁ : Set κ) ⊆ M.closure (A ∪ κ₁) :=
    M.subset_closure_of_subset' Set.subset_union_right (Set.subset_univ _)
  obtain ⟨x, hx⟩ := exists_isGenericOver_orbitSubgroup hG hF hA hB hAB g
  refine ⟨M.closure (A ∪ κ₁), x, ⟨isFlat_of_le hκ hB.1 hκB, Matroid.eRk_lt_top_iff.1
    ((eRk_le_of_le hκ _).trans_lt (Matroid.eRk_lt_top_iff.2 hB.2))⟩, ?_⟩
  rw [← hx.orbitSubgroup_eq hG hF hA hB hAB]
  have e : typeOrbit (S.Stab y₀) (M.closure (A ∪ κ₁)) x =
      typeOrbit (κ ≃ₐ[κ₁] κ) (M.closure (A ∪ κ₁)) x := by
    ext z
    rw [mem_typeOrbit_iff, mem_typeOrbit_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      have hfix := (mem_fixingSubgroup_iff _).1 hτ
      let σ : κ ≃ₐ[κ₁] κ := AlgEquiv.ofRingEquiv (f := (S.res τ.val).toRingEquiv) fun c =>
        hfix c.1 (hκB c.2)
      refine ⟨σ, (mem_fixingSubgroup_iff _).2 fun a ha => hfix a ha, ?_⟩
      rw [hact]
      exact Words.MoveSystem.smul_eq_smul_of_res_eq (fun c => hψ σ c) x
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨ψ σ, (mem_fixingSubgroup_iff _).2 fun a ha =>
        (hψ σ a).trans ((mem_fixingSubgroup_iff _).1 hσ a ha), (hact σ x).symm⟩
  simp only [orbitSubgroup, e]

/-! ### Connected subgroups are nilpotent -/

/-- **Item Θ2e.** Let `κ` be algebraically closed of characteristic `p` with `trdeg_k κ > ℵ₀`,
and let `K` be generated over `k` by a finite set. A move system on the classes over `k` with the
grade, the action on `κ` and the graded-trivial subgroup of the classes over `k` has nilpotent
connected subgroups. At `y₀ = [P]`, a good base point `g • P` has its coefficients in a field
`κ₁` of finite rank over the defining field of `y₀`. The automorphisms of `κ` over `κ₁` act on
the finite-rank-support group through `stabCoeff`, and T-4 applies to the fibre group
embedding. -/
theorem connectedNilpotent {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) {T : Finset K}
    (hT : IntermediateField.adjoin k (T : Set K) = ⊤)
    (S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n)
    (hgrade : S.grade = grade) (hres : S.res = isometricAut.res) (hGp : S.Gp = Gp k κ) :
    S.ConnectedNilpotent := by
  intro y₀ H hH
  obtain ⟨P, rfl⟩ : ∃ P, mkPointClassOver P = y₀ := by
    obtain ⟨P, hP⟩ := y₀.2
    exact ⟨P, Subtype.ext hP⟩
  set κ₀ := S.defField (S.grade (mkPointClassOver P))
  have hK : K.FG := IntermediateField.essFiniteType_iff.1 (IntermediateField.fg_top_iff.1 ⟨T, hT⟩)
  obtain ⟨g, hg, S₁, hS₁⟩ := exists_Gp_coeff_mem_closure h0 hK κ₀ P
  set κ₁ : IntermediateField k κ := closureField k ((κ₀ : Set κ) ∪ S₁)
  have hc : (κ₁ : Set κ) = (AlgebraicIndependent.matroid k κ).closure ((κ₀ : Set κ) ∪ S₁) :=
    coe_closureField _
  have hκ₁ : (κ₁ : Set κ) = (AlgebraicIndependent.matroid κ₀ κ).closure S₁ := by
    rw [hc, closure_algebraicMatroid_tower (K := k) (L := κ₀),
      Words.range_algebraMap_intermediateField]
  have hP : ∀ f r, ((g : Ω ≃ₐ[k] Ω) (P.1 f)).coeff r ∈ κ₁ := fun f r => by
    rw [← SetLike.mem_coe, hκ₁]
    exact hS₁ f r
  have hκ : κ₀ ≤ κ₁ := fun c hc' => by
    rw [← SetLike.mem_coe, hc]
    exact Matroid.subset_closure _ _ (Set.subset_univ _) (Or.inl hc')
  have hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ := by
    rw [← AlgebraicIndependent.matroid_e k κ, Matroid.isRkFinite_ground_iff_rankFinite,
      Matroid.rankFinite_iff_cRank_lt_aleph0, AlgebraicIndependent.matroid_cRank_eq]
    exact not_lt.2 h0.le
  have hinf₁ : ¬ (AlgebraicIndependent.matroid κ₁ κ).IsRkFinite Set.univ :=
    Words.not_isRkFinite_univ_intermediateField κ₁ (by
      rw [hc]
      exact ((S.defField_fin _).union (Matroid.isRkFinite_of_finite _ S₁.finite_toSet)).closure)
      hinf
  have hfin : (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite (κ₁ : Set κ) := by
    rw [hκ₁]
    exact (Matroid.isRkFinite_of_finite _ S₁.finite_toSet).closure
  have h : grade (mkPointClassOver (smulPt g P)) = grade (mkPointClassOver P) := by
    rw [← smul_mkPointClassOver, grade_smul, Gp_grade hg]
  let _ : MulDistribMulAction (κ ≃ₐ[κ₁] κ) (S.finiteRankSupportSubgroup (mkPointClassOver P)) :=
    MulDistribMulAction.compHom _ (stabCoeff S hP)
  exact isNilpotent_of_isConnectedSubgroup_of_injective κ₁ h0 (P := smulPt g P) hP hT
    (fiberGroupEmbedding hgrade hGp h) (fiberGroupEmbedding_injective hgrade hGp h)
    (fiberGroupEmbedding_smul hgrade hGp hg hP h) (isHomogeneousAction_algebraicMatroid hinf₁)
    (hasBoundedSupport_of_smul_eq hκ (stabCoeff S hP) (stabCoeff_smul hres hg hP)
      fun _ _ => rfl)
    (isConnectedSubgroup_of_smul_eq hinf hκ hfin (stabCoeff S hP) (stabCoeff_smul hres hg hP)
      (fun _ _ => rfl) hH)

end

end Singularity.Charts.Letter
