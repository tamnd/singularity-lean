/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedIntegralClosure
import Singularity.Frames.GradedPair
import Singularity.Frames.WallCoordField
import Singularity.Scheme.IntegralClosureIdealSheaf

/-!
# The integral closure of an invariant ideal sheaf is invariant

This file proves Input 1 of (DS.4c) PR 8b2 of the plan for P2 (item DS.4c of issue #1432): if the
ideal sheaf `J` of a link frame `A` is invariant, so is the integral closure of `J ^ m`
(`LinkFrame.IsInvariant.integralClosurePowSheaf`).

Let `φ : R → K` be an injective ring map into a field graded by independent subgroups `K_ℓ`, with
`1 ∈ K_0` and `K_ℓ K_m ⊆ K_{ℓ + m}`, such that `φ(R)` is the sum of its intersections with the
`K_ℓ`. The subgroups `R_ℓ = φ⁻¹(K_ℓ)` make `R` a graded ring (`gradedRingWeightComap`), and an
ideal `I` of `R` is homogeneous exactly when `φ(I)` is graded by the `K_ℓ`
(`isHomogeneous_iff_isGradedBy`). So the homogeneity of the integral closure of `I ^ m`
(`Algebra.isHomogeneous_integralClosurePow`) gives `isGradedBy_map_integralClosurePow`. For a link
frame, `R` is the ring of sections of `U_x` and the sections of the integral closure sheaf on `U_x`
are the integral closure of the sections of `J ^ m` (`integralClosurePowSheaf_ideal`).

## Main results

* `Singularity.isGradedBy_map_integralClosurePow`: the image of the integral closure of `I ^ m` is
  graded when the image of `I` is.
* `Singularity.LinkFrame.IsInvariant.integralClosurePowSheaf`: the integral closure of the powers
  of an invariant ideal sheaf are invariant.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

section Ring

variable {R K : Type*} [CommRing R] [Field K] {r : ℕ} {W : (Fin r → ℤ) → AddSubgroup K}
  {φ : R →+* K}

variable (W φ) in
/-- The grading `R_ℓ = φ⁻¹(K_ℓ)` of `R` pulled back along `φ`. -/
def weightComap (ℓ : Fin r → ℤ) : AddSubgroup R :=
  (W ℓ).comap φ.toAddMonoidHom

theorem mem_weightComap {ℓ : Fin r → ℤ} {x : R} : x ∈ weightComap W φ ℓ ↔ φ x ∈ W ℓ :=
  Iff.rfl

theorem iSupIndep_weightComap (hind : iSupIndep W) (hφ : Function.Injective φ) :
    iSupIndep (weightComap W φ) := fun ℓ => by
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx, hx'⟩
  refine AddSubgroup.mem_bot.2 (hφ ?_)
  rw [map_zero]
  refine AddSubgroup.mem_bot.1 ((hind ℓ).le_bot ⟨hx, ?_⟩)
  have : (⨆ j, ⨆ (_ : j ≠ ℓ), weightComap W φ j).map φ.toAddMonoidHom ≤
      ⨆ j, ⨆ (_ : j ≠ ℓ), W j := by
    rw [AddSubgroup.map_iSup]
    refine iSup_mono fun j => ?_
    rw [AddSubgroup.map_iSup]
    exact iSup_mono fun _ => AddSubgroup.map_comap_le _ _
  exact this ⟨x, hx', rfl⟩

theorem isInternal_weightComap (hind : iSupIndep W) (hφ : Function.Injective φ)
    (hR : IsGradedBy W φ.range.toAddSubgroup) : DirectSum.IsInternal (weightComap W φ) := by
  refine ⟨(iSupIndep_weightComap hind hφ).dfinsuppSumAddHom_injective, fun x => ?_⟩
  have hx : φ x ∈ φ.range.toAddSubgroup := ⟨x, rfl⟩
  rw [hR] at hx
  obtain ⟨y, hy⟩ : ∃ y, φ (DirectSum.coeAddMonoidHom (weightComap W φ) y) = φ x := by
    refine AddSubgroup.iSup_induction
      (C := fun z => ∃ y, φ (DirectSum.coeAddMonoidHom (weightComap W φ) y) = z) _ hx
      (fun ℓ z hz => ?_) ⟨0, by rw [map_zero, map_zero]⟩
      fun z z' ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by rw [map_add, map_add, hy, hy']⟩
    obtain ⟨⟨a, rfl⟩, ha⟩ := hz
    exact ⟨DirectSum.of _ ℓ ⟨a, ha⟩, by rw [DirectSum.coeAddMonoidHom_of]⟩
  exact ⟨y, hφ hy⟩

/-- The graded ring structure of `R` given by `R_ℓ = φ⁻¹(K_ℓ)`. -/
@[instance_reducible]
noncomputable def gradedRingWeightComap (h1 : (1 : K) ∈ W 0)
    (hmul : ∀ ℓ m a b, a ∈ W ℓ → b ∈ W m → a * b ∈ W (ℓ + m)) (hind : iSupIndep W)
    (hφ : Function.Injective φ) (hR : IsGradedBy W φ.range.toAddSubgroup) :
    GradedRing (weightComap W φ) where
  one_mem := by
    rw [mem_weightComap, map_one]
    exact h1
  mul_mem := fun ⦃i j⦄ {a b} ha hb => by
    rw [mem_weightComap, map_mul]
    exact hmul i j _ _ ha hb
  toDecomposition := (isInternal_weightComap hind hφ hR).chooseDecomposition

/-- For a grading `𝒜` of `R` with `𝒜 ℓ = φ⁻¹(K_ℓ)`, an ideal is homogeneous exactly when its image
is graded by the `K_ℓ`. -/
theorem isHomogeneous_iff_isGradedBy (hind : iSupIndep W) (hφ : Function.Injective φ)
    (𝒜 : (Fin r → ℤ) → AddSubgroup R) [GradedRing 𝒜] (h𝒜 : ∀ ℓ x, x ∈ 𝒜 ℓ ↔ φ x ∈ W ℓ)
    (J : Ideal R) : J.IsHomogeneous 𝒜 ↔ IsGradedBy W (J.toAddSubgroup.map φ.toAddMonoidHom) := by
  classical
  constructor
  · intro hJ
    refine le_antisymm ?_ (iSup_le fun ℓ => inf_le_left)
    rintro _ ⟨x, hx, rfl⟩
    change φ x ∈ _
    rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]
    exact AddSubgroup.sum_mem _ fun ℓ _ => AddSubgroup.mem_iSup_of_mem ℓ
      ⟨⟨_, hJ ℓ hx, rfl⟩, (h𝒜 ℓ _).1 (SetLike.coe_mem _)⟩
  · intro hS ℓ x hx
    have hv : ∀ y : R, φ (DirectSum.decompose 𝒜 y ℓ - y) ∈ ⨆ (μ) (_ : μ ≠ ℓ), W μ := by
      intro y
      induction y using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous μ y =>
        by_cases hμ : μ = ℓ
        · subst hμ
          rw [DirectSum.decompose_coe, DirectSum.of_eq_same, sub_self, map_zero]
          exact zero_mem _
        · rw [DirectSum.decompose_of_mem_ne 𝒜 y.2 hμ, zero_sub, map_neg]
          exact neg_mem (AddSubgroup.mem_iSup_of_mem μ (AddSubgroup.mem_iSup_of_mem hμ
            ((h𝒜 _ _).1 y.2)))
      | add a b ha hb =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
          add_sub_add_comm, map_add]
        exact add_mem ha hb
    have hu := IsWeightFamily.mem_of_isGradedBy hind hS
      ((h𝒜 ℓ _).1 (SetLike.coe_mem (DirectSum.decompose 𝒜 x ℓ))) (hv x) (by rw [← map_sub, sub_sub_cancel]; exact ⟨x, hx, rfl⟩)
    obtain ⟨y, hy, hyx⟩ := hu
    rwa [← hφ hyx]

/-- **The integral closure of a graded ideal is graded.** Let `φ : R → K` be injective, with `φ(R)`
and `φ(I)` graded by the independent multiplicative family `K_ℓ`. Then the image of the integral
closure of `I ^ m` is graded. -/
theorem isGradedBy_map_integralClosurePow (h1 : (1 : K) ∈ W 0)
    (hmul : ∀ ℓ m a b, a ∈ W ℓ → b ∈ W m → a * b ∈ W (ℓ + m)) (hind : iSupIndep W)
    (φ : R →+* K) (hφ : Function.Injective φ) (hR : IsGradedBy W φ.range.toAddSubgroup)
    {I : Ideal R} (hI : IsGradedBy W (I.toAddSubgroup.map φ.toAddMonoidHom)) (m : ℕ) :
    IsGradedBy W ((Algebra.integralClosurePow I m).toAddSubgroup.map φ.toAddMonoidHom) := by
  have : IsDomain R := Function.Injective.isDomain φ hφ
  let _ := gradedRingWeightComap h1 hmul hind hφ hR
  rw [← isHomogeneous_iff_isGradedBy hind hφ (weightComap W φ) fun _ _ => Iff.rfl] at hI ⊢
  exact Algebra.isHomogeneous_integralClosurePow _ hI m

end Ring

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **Input 1 of (DS.4c) PR 8b2.** The integral closure of the powers of an invariant ideal sheaf
are invariant. -/
theorem IsInvariant.integralClosurePowSheaf {J : A.X.IdealSheafData} (hJ : A.IsInvariant J)
    (m : ℕ) : A.IsInvariant (Singularity.integralClosurePowSheaf J m) := fun x =>
  isGradedBy_map_integralClosurePow A.one_mem_weight A.mul_mem_weight A.independent _
    (CubeFrame.injective_sectionsToFunctionField_stableOpen A x) (A.graded x) (hJ x) m

end LinkFrame

end Singularity
