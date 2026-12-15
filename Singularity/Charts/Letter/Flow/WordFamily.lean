/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Flow.FiberAut
import Singularity.Charts.Letter.GaussFamily
import Singularity.Charts.Proof.Words.GoodShape

/-!
# An equivariant extension of a good shape is a word family

Part of block B3.4a of round R1 of Statement C (issue #1435). Let `(u, h)` extend a shape `sh`
equivariantly (`ExtendsEquivariantly`), and fix a class `y₀` with defining field `L₀`. Each
`h y₀ α s` lies in the finite rank support group at `y₀`, on which the automorphisms of `κ` over
`L₀` act (`Words.MoveSystem.instAlgEquivAction`). When `sh` is good, `(u y₀, h y₀)` is a word
family over `L₀` (`IsWordFamily`), the input of the additive cover statements of block B3.3.

An element of the finite rank support group is determined by its value at the base point `y₀`, and
at a generic tuple `h y₀ α s` moves `y₀` by the run of `sh`. So additivity, nontriviality and
commutation of `h` at generic tuples are the matching fields of `Words.IsGoodShapeAt` at `y₀`.
Equivariance is the `smul` field of the extension, read at a lift to the stabilizer of `y₀`.

* `Words.isGenericTupleOver_empty_iff`: a tuple is generic over the empty set exactly when it is
  algebraically independent over the base field.
* `isGenericFamilyOver_blocks_iff`: the `M` blocks of length `N` of a tuple of length `M * N` form a
  family generic over `L` exactly when the tuple is algebraically independent over `L`.
* `fiberFamily_apply_congr`: a family of fibre permutations takes the same values at equal classes.
* `ExtendsEquivariantly.stab_smul_apply` and `ExtendsEquivariantly.smul_eq`: where `u` does not
  vanish, `h` at `y₀` commutes with the stabilizer of `y₀` and with the automorphisms over `L₀`.
* `ExtendsEquivariantly.isWordFamily`: the word family at each class.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set MvPolynomial

namespace Singularity.Words

variable {F κ ι : Type*} [Field F] [Field κ] [Algebra F κ] {a : ι → κ}

/-- A tuple is generic over the empty set exactly when it is algebraically independent over `F`. -/
theorem isGenericTupleOver_empty_iff :
    IsGenericTupleOver F (∅ : Set κ) a ↔ AlgebraicIndependent F a := by
  have e : range (algebraMap F κ) = (IntermediateField.adjoin F (∅ : Set κ) : Set κ) := by
    rw [IntermediateField.adjoin_empty, IntermediateField.coe_bot]
  rw [isGenericTupleOver_iff, algebraicIndependent_iff_forall_notMem_closure (F := F), e]
  simp only [closure_adjoin_union]

end Singularity.Words

namespace Singularity.Charts.Letter

universe u

variable {F κ : Type u} [Field F] [Field κ] [Algebra F κ] {𝒜 Y Ξ I : Type*} [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Words.MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I}
  {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : Words.Shape I M}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

/-- The `M` blocks of length `N` of a tuple of length `M * N` form a family generic over `L`
exactly when the tuple is algebraically independent over `L`. -/
theorem isGenericFamilyOver_blocks_iff {L : IntermediateField F κ} (α : Fin (M * N) → κ) :
    Words.IsGenericFamilyOver F (L : Set κ) (fun i j => α (finProdFinEquiv (i, j))) ↔
      AlgebraicIndependent L α := by
  rw [Words.IsGenericFamilyOver, Words.isGenericTupleOver_intermediateField_iff]
  exact algebraicIndependent_equiv finProdFinEquiv

/-- A family of fibre permutations takes the same values at equal classes, on points of the two
fibres with the same underlying class. -/
theorem fiberFamily_apply_congr {y₁ y₂ : Y} (e : y₁ = y₂) (β : Fin (M * N) → κ) (t : κ)
    (z : S.Fiber y₁) (z' : S.Fiber y₂) (hz : z.1 = z'.1) :
    ((h y₁ β t : Equiv.Perm (S.Fiber y₁)) z).1 = ((h y₂ β t : Equiv.Perm (S.Fiber y₂)) z').1 := by
  subst e; rw [show z = z' from Subtype.ext hz]

namespace ExtendsEquivariantly

variable (hext : ExtendsEquivariantly S R sh u h)
include hext

/-- Where `u` does not vanish, `h` at `y₀` commutes with the stabilizer of `y₀`. -/
theorem stab_smul_apply {y₀ : Y} (g : S.Stab y₀) {α : Fin (M * N) → κ} (s : κ)
    (hu : aeval α (u y₀) ≠ 0) (y : S.Fiber y₀) :
    (h y₀ (fun i => g • α i) (g • s) : Equiv.Perm (S.Fiber y₀)) (g • y) =
      g • (h y₀ α s : Equiv.Perm (S.Fiber y₀)) y := by
  have hy : S.grade (g • y).1 = S.grade (g.val • y₀) := by rw [g.val_smul_eq]; exact (g • y).2
  refine Subtype.ext ((fiberFamily_apply_congr (h := h) g.val_smul_eq.symm (fun i => g • α i)
    (g • s) (g • y) ⟨(g • y).1, hy⟩ rfl).trans ?_)
  exact hext.smul g.val y₀ α s y _ hu rfl

/-- Where `u` does not vanish, `h` at `y₀` commutes with the automorphisms of `κ` over the defining
field of `y₀`. -/
theorem smul_eq {y₀ : Y} (σ : κ ≃ₐ[S.defField (S.grade y₀)] κ) (α : Fin (M * N) → κ) (s : κ)
    (hu : aeval α (u y₀) ≠ 0) : σ • h y₀ α s = h y₀ (fun i => σ (α i)) (σ s) := by
  have hσ := S.algEquivLift_smul σ
  have key := hext.stab_smul_apply (S.algEquivLift σ) s hu
  simp only [hσ] at key
  refine Subtype.ext (Equiv.ext fun y => ?_)
  rw [S.algEquiv_smul_eq_stab_smul σ _ hσ, Words.MoveSystem.finiteRankSupportSubgroup.smul_apply,
    ← key, smul_inv_smul]

/-- At each class `y₀`, an equivariant extension of a good shape is a word family over the
defining field of `y₀`. -/
theorem isWordFamily (hgood : Words.IsGoodShape S R sh) (y₀ : Y) :
    IsWordFamily (S.defField (S.grade y₀)) (u y₀) (h y₀) := by
  -- at a tuple independent over the defining field, the shape is good at `y₀` for its blocks
  have hat : ∀ α, AlgebraicIndependent (S.defField (S.grade y₀)) α →
      Words.IsGoodShapeAt S R sh y₀ (fun i j => α (finProdFinEquiv (i, j))) :=
    fun α hα => hgood y₀ _ ((isGenericFamilyOver_blocks_iff α).2 hα)
  refine ⟨hext.ne y₀, hext.smul_eq, fun α hα s t => ?_, fun α hα => ?_,
    fun α β hα hβ s t => ?_, hext.spec y₀⟩
  · replace hα := Words.isGenericTupleOver_empty_iff.1 hα
    have gα := fun s y => hext.gen y₀ α s y hα
    refine Words.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
      (Subtype.ext ?_)
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, gα]
    exact (hat α hα).isAdditiveAt s t
  · replace hα := Words.isGenericTupleOver_empty_iff.1 hα
    obtain ⟨s, hs⟩ := (hat α hα).exists_evalShape_ne
    refine ⟨s, fun h1 => hs ?_⟩
    have h2 := hext.gen y₀ α s (S.fiberBasePoint y₀) hα
    rw [h1] at h2
    exact h2.symm
  · replace hα := Words.isGenericTupleOver_empty_iff.1 hα
    replace hβ := Words.isGenericTupleOver_empty_iff.1 hβ
    have gα := fun s y => hext.gen y₀ α s y hα
    have gβ := fun s y => hext.gen y₀ β s y hβ
    show h y₀ α s * h y₀ β t = h y₀ β t * h y₀ α s
    refine Words.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
      (Subtype.ext ?_)
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, gα, gβ]
    exact (hat α hα).evalShape_comm _ ((isGenericFamilyOver_blocks_iff β).2 hβ) s t

end ExtendsEquivariantly

end Singularity.Charts.Letter
