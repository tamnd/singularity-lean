/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Singularity.Flows.Proof.Frame.Wound
import Singularity.Flows.Proof.Large.Residue
import Singularity.Flows.Proof.PBasis.Orthonormal

/-!
# Triangular frames

This file is the first part of item F32 of the plan for the proof of Statement F (issue #1434), and the triangular frame part of item F29a. It sets up the triangular frames whose reductions the descent of the proof of Statement F asks to be wound.

Let `E` be a field of characteristic `p` with a rank one valuation `v : E → ℝ≥0`, written multiplicatively as in `Singularity/Flows/Proof/Large/Defs.lean`. A triangular frame of `E` (`Singularity.Wound.TriangularFrame p v`) consists of the following data.

* A perfect subfield `P₀` of `E` whose values are all of `ℝ≥0`.
* An orthonormal `p`-basis `u : Fin j → E` of `E` (`Singularity.IsOrthonormalPBasis`).
* A subfield `B` of `E`, the field of definition of the relations.
* A lower triangular `m × m` matrix `M` over `E` whose diagonal entries are nonzero and lie in `P₀`. In the descent, `M` expresses the frame vectors through coordinates of norm one.
* A set `I` of polynomials in `m` variables with coefficients in `B` and bounded total degree, the relations of the frame.

The initial reductions of `M` and `I` (`Singularity.Wound.initialReductions v M I`) are the reductions to the residue field of `v` of the polynomials `G` with coefficients of absolute value at most `1` such that the linear substitution `linearSubst M G` lies in the `E`-span of `I`. They form a subspace over the residue field, and they have bounded total degree since `M` is invertible. The frame is wound (`Singularity.Wound.TriangularFrame.IsWound`) when this subspace is wound in the sense of item F27 (`Singularity.Wound.IsWound`), over the residue field of `v`.

## Main definitions

* `Singularity.Wound.BoundedTotalDegree J`: the total degrees of the members of `J` are bounded.
* `Singularity.Wound.initialReductions v M I`: the initial reductions, a subspace over the residue field.
* `Singularity.Wound.TriangularFrame p v`: a triangular frame of `(E, v)`.
* `Singularity.Wound.TriangularFrame.IsWound`: the initial reductions of the frame are wound.

## Main results

* `Singularity.Wound.totalDegree_linearSubst_le`: a linear substitution does not raise the total degree.
* `Singularity.Wound.BoundedTotalDegree.span_fg`: a set of bounded total degree spans a finite dimensional space, so that the constancy of stabilizing curves (`Singularity.Wound.IsWoundOver.eq_map_C_of_fg`) applies to it.
* `Singularity.Wound.isWound_span_iff`: woundness of a set is woundness of its span.
* `Singularity.Wound.boundedTotalDegree_initialReductions`: the initial reductions of an invertible matrix and a set of bounded total degree have bounded total degree.
* `Singularity.Wound.TriangularFrame.det_ne_zero` and `Singularity.Wound.TriangularFrame.linearSubst_inv_apply`: the matrix of a frame is invertible, and so is its linear substitution.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

namespace Singularity

namespace Wound

variable {m : ℕ}

section Degree

variable {R : Type*} [CommRing R]

/-- The set `J` of polynomials has bounded total degree. -/
def BoundedTotalDegree (J : Set (MvPolynomial (Fin m) R)) : Prop :=
  ∃ N, ∀ G ∈ J, G.totalDegree ≤ N

/-- A linear substitution does not raise the total degree: it maps homogeneous polynomials of
degree `d` to homogeneous polynomials of degree `d`. -/
theorem totalDegree_linearSubst_le (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    (linearSubst g G).totalDegree ≤ G.totalDegree := by
  classical
  have hlin : ∀ a, (∑ l, C (g a l) * X l : MvPolynomial (Fin m) R).IsHomogeneous 1 := fun a =>
    IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X R l).C_mul (g a l)
  conv_lhs => rw [← sum_homogeneousComponent G]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have h := ((homogeneousComponent_isHomogeneous i G).aeval _ hlin).totalDegree_le
  rw [one_mul] at h
  exact h.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- A change of coefficients does not raise the total degree. -/
theorem totalDegree_map_le {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin m) R) :
    (MvPolynomial.map f G).totalDegree ≤ G.totalDegree :=
  Finset.sup_mono (support_map_subset f G)

/-- An injective change of coefficients keeps the total degree. -/
theorem totalDegree_map_of_injective {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (G : MvPolynomial (Fin m) R) :
    (MvPolynomial.map f G).totalDegree = G.totalDegree := by
  rw [totalDegree, support_map_of_injective G hf, totalDegree]

theorem BoundedTotalDegree.mono {J₁ J₂ : Set (MvPolynomial (Fin m) R)} (h : J₁ ⊆ J₂)
    (hJ : BoundedTotalDegree J₂) : BoundedTotalDegree J₁ := by
  obtain ⟨N, hN⟩ := hJ
  exact ⟨N, fun G hG => hN G (h hG)⟩

/-- The span of a set of bounded total degree has bounded total degree. -/
theorem BoundedTotalDegree.span {J : Set (MvPolynomial (Fin m) R)} (hJ : BoundedTotalDegree J) :
    BoundedTotalDegree (Submodule.span R J : Set (MvPolynomial (Fin m) R)) := by
  obtain ⟨N, hN⟩ := hJ
  have hle : Submodule.span R J ≤ restrictTotalDegree (Fin m) R N :=
    Submodule.span_le.2 fun G hG => (mem_restrictTotalDegree _ N G).2 (hN G hG)
  exact ⟨N, fun G hG => (mem_restrictTotalDegree _ N G).1 (hle hG)⟩

/-- The span of the image of a set of bounded total degree under a change of coefficients has
bounded total degree. -/
theorem BoundedTotalDegree.spanMap {S : Type*} [CommRing S] (φ : R →+* S)
    {J : Set (MvPolynomial (Fin m) R)} (hJ : BoundedTotalDegree J) :
    BoundedTotalDegree (spanMap φ J : Set (MvPolynomial (Fin m) S)) := by
  obtain ⟨N, hN⟩ := hJ
  refine BoundedTotalDegree.span ⟨N, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact (totalDegree_map_le φ G).trans (hN G hG)

/-- A set of bounded total degree over a field spans a finite dimensional space. -/
theorem BoundedTotalDegree.span_fg {κ : Type*} [Field κ] {J : Set (MvPolynomial (Fin m) κ)}
    (hJ : BoundedTotalDegree J) : (Submodule.span κ J).FG := by
  obtain ⟨N, hN⟩ := hJ
  have hle : Submodule.span κ J ≤ restrictTotalDegree (Fin m) κ N :=
    Submodule.span_le.2 fun G hG => (mem_restrictTotalDegree _ N G).2 (hN G hG)
  exact (Submodule.fg_iff_finiteDimensional _).2 (Submodule.finiteDimensional_of_le hle)

end Degree

section Span

variable {κ : Type*} [Field κ]

/-- Woundness of a set is woundness of its span. -/
theorem isWound_span_iff {J : Set (MvPolynomial (Fin m) κ)} :
    IsWound (Submodule.span κ J : Set (MvPolynomial (Fin m) κ)) ↔ IsWound J :=
  isWoundOver_congr_span Submodule.span_span

end Span

section Reductions

variable {E : Type*} [Field E] (v : Valuation E ℝ≥0)

/-- **Initial reductions.** The reductions to the residue field of `v` of the polynomials `G` with
coefficients of absolute value at most `1` such that the linear substitution `linearSubst M G` lies
in the `E`-span of `I`. They form a subspace over the residue field. -/
noncomputable def initialReductions (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) :
    Submodule (LargeField.ResidueField v) (MvPolynomial (Fin m) (LargeField.ResidueField v)) where
  carrier := {Gb | ∃ G : MvPolynomial (Fin m) v.valuationSubring,
    linearSubst M (MvPolynomial.map (algebraMap v.valuationSubring E) G) ∈ Submodule.span E I ∧
      MvPolynomial.map (IsLocalRing.residue v.valuationSubring) G = Gb}
  add_mem' := by
    rintro _ _ ⟨G, hG, rfl⟩ ⟨H, hH, rfl⟩
    exact ⟨G + H, by rw [map_add, map_add]; exact add_mem hG hH, by rw [map_add]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c _ ⟨G, hG, rfl⟩
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨C c' * G, ?_, ?_⟩
    · rw [map_mul, map_mul, map_C, linearSubst_C, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hG
    · rw [map_mul, map_C, smul_eq_C_mul]

variable {v}

theorem mem_initialReductions {M : Matrix (Fin m) (Fin m) E} {I : Set (MvPolynomial (Fin m) E)}
    {Gb : MvPolynomial (Fin m) (LargeField.ResidueField v)} :
    Gb ∈ initialReductions v M I ↔ ∃ G : MvPolynomial (Fin m) v.valuationSubring,
      linearSubst M (MvPolynomial.map (algebraMap v.valuationSubring E) G) ∈ Submodule.span E I ∧
        MvPolynomial.map (IsLocalRing.residue v.valuationSubring) G = Gb :=
  Iff.rfl

/-- The reduction of a polynomial with coefficients of absolute value at most `1` whose
substitution lies in the span of `I` is an initial reduction. -/
theorem map_residue_mem_initialReductions {M : Matrix (Fin m) (Fin m) E}
    {I : Set (MvPolynomial (Fin m) E)} {G : MvPolynomial (Fin m) v.valuationSubring}
    (hG : linearSubst M (MvPolynomial.map (algebraMap v.valuationSubring E) G) ∈
      Submodule.span E I) :
    MvPolynomial.map (IsLocalRing.residue v.valuationSubring) G ∈ initialReductions v M I :=
  ⟨G, hG, rfl⟩

/-- **Initial reductions have bounded total degree.** If `M` has a left inverse `M'` and `I` has
bounded total degree, then so have the initial reductions of `M` and `I`. -/
theorem boundedTotalDegree_initialReductions {M M' : Matrix (Fin m) (Fin m) E}
    (hM : M * M' = 1) {I : Set (MvPolynomial (Fin m) E)} (hI : BoundedTotalDegree I) :
    BoundedTotalDegree
      (initialReductions v M I : Set (MvPolynomial (Fin m) (LargeField.ResidueField v))) := by
  obtain ⟨N, hN⟩ := hI.span
  refine ⟨N, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  have hinv : linearSubst M' (linearSubst M (MvPolynomial.map (algebraMap v.valuationSubring E) G)) =
      MvPolynomial.map (algebraMap v.valuationSubring E) G := by
    rw [← linearSubst_mul_apply, hM, linearSubst_one]
    rfl
  calc (MvPolynomial.map (IsLocalRing.residue v.valuationSubring) G).totalDegree
      ≤ G.totalDegree := totalDegree_map_le _ G
    _ = (MvPolynomial.map (algebraMap v.valuationSubring E) G).totalDegree :=
        (totalDegree_map_of_injective Subtype.val_injective G).symm
    _ ≤ (linearSubst M (MvPolynomial.map (algebraMap v.valuationSubring E) G)).totalDegree := by
        have h := totalDegree_linearSubst_le M'
          (linearSubst M (MvPolynomial.map (algebraMap v.valuationSubring E) G))
        rwa [hinv] at h
    _ ≤ N := hN _ hG

end Reductions

section Frame

/-- **Triangular frames** (Section 19.3). A triangular frame of a field `E` of characteristic `p`
with a rank one valuation `v` consists of a perfect subfield `P₀` of `E` on which `v` takes every
value in `ℝ≥0`, an orthonormal `p`-basis `u : Fin j → E` of `E`, a subfield `B` of `E`, a lower
triangular `m × m` matrix `M` over `E` whose diagonal entries are nonzero and lie in `P₀`, and a set
`I` of polynomials in `m` variables with coefficients in `B` and bounded total degree. -/
structure TriangularFrame (p : ℕ) {E : Type*} [Field E] [ExpChar E p] (v : Valuation E ℝ≥0) where
  /-- The perfect subfield of constants. -/
  P₀ : Subfield E
  /-- Every member of `P₀` is a `p`-th power in `P₀`. -/
  exists_pow_eq : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x
  /-- Every value is the value of a member of `P₀`. -/
  exists_valuation_eq : ∀ r : ℝ≥0, ∃ x ∈ P₀, v x = r
  /-- The length of the `p`-basis. -/
  j : ℕ
  /-- The orthonormal `p`-basis. -/
  u : Fin j → E
  isOrthonormalPBasis : IsOrthonormalPBasis p v u
  /-- The field of definition of the relations. -/
  B : Subfield E
  /-- The number of frame vectors. -/
  m : ℕ
  /-- The triangular matrix of the frame. -/
  M : Matrix (Fin m) (Fin m) E
  isLowerTriangular : M.IsLowerTriangular
  diag_mem : ∀ a, M a a ∈ P₀
  diag_ne_zero : ∀ a, M a a ≠ 0
  /-- The relations of the frame. -/
  I : Set (MvPolynomial (Fin m) E)
  coeff_mem : ∀ G ∈ I, ∀ α, G.coeff α ∈ B
  boundedTotalDegree : BoundedTotalDegree I

namespace TriangularFrame

variable {p : ℕ} {E : Type*} [Field E] [ExpChar E p] {v : Valuation E ℝ≥0}
  (F : TriangularFrame p v)

/-- The determinant of the matrix of a frame is the product of its diagonal entries. -/
theorem det_eq_prod : F.M.det = ∏ a, F.M a a :=
  Matrix.det_of_isLowerTriangular _ F.isLowerTriangular

theorem det_ne_zero : F.M.det ≠ 0 := by
  rw [F.det_eq_prod]
  exact Finset.prod_ne_zero_iff.2 fun a _ => F.diag_ne_zero a

theorem mul_inv : F.M * F.M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 F.det_ne_zero)

theorem inv_mul : F.M⁻¹ * F.M = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 F.det_ne_zero)

/-- The linear substitution of the matrix of a frame is invertible. -/
theorem linearSubst_inv_apply (G : MvPolynomial (Fin F.m) E) :
    linearSubst F.M⁻¹ (linearSubst F.M G) = G := by
  rw [← linearSubst_mul_apply, F.mul_inv, linearSubst_one]
  rfl

theorem linearSubst_apply_inv (G : MvPolynomial (Fin F.m) E) :
    linearSubst F.M (linearSubst F.M⁻¹ G) = G := by
  rw [← linearSubst_mul_apply, F.inv_mul, linearSubst_one]
  rfl

/-- The initial reductions of a frame: the reductions of the polynomials `G` with coefficients of
absolute value at most `1` such that `linearSubst M G` lies in the span of the relations. -/
noncomputable def initialReductions :
    Submodule (LargeField.ResidueField v) (MvPolynomial (Fin F.m) (LargeField.ResidueField v)) :=
  Wound.initialReductions v F.M F.I

/-- The initial reductions of a frame have bounded total degree. -/
theorem boundedTotalDegree_initialReductions :
    BoundedTotalDegree
      (F.initialReductions : Set (MvPolynomial (Fin F.m) (LargeField.ResidueField v))) :=
  Wound.boundedTotalDegree_initialReductions F.mul_inv F.boundedTotalDegree

/-- A frame is wound when its initial reductions are wound over the residue field of `v`. -/
def IsWound : Prop :=
  Wound.IsWound (F.initialReductions : Set (MvPolynomial (Fin F.m) (LargeField.ResidueField v)))

/-- Stabilizing curves of the initial reductions of a wound frame are constant. -/
theorem IsWound.eq_map_C {F : TriangularFrame p v} (hF : F.IsWound)
    {L : Type*} [Field L] [Algebra (LargeField.ResidueField v) L] [Algebra.IsSeparable
      (LargeField.ResidueField v) L]
    {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial L)} (hγ : IsLowerUnitriangular γ)
    (hs : Stabilizes (Polynomial.C.comp (algebraMap (LargeField.ResidueField v) L))
      (F.initialReductions : Set (MvPolynomial (Fin F.m) (LargeField.ResidueField v))) γ) :
    γ = (γ.map Polynomial.constantCoeff).map Polynomial.C :=
  (Wound.IsWound.isWoundOver hF L).eq_map_C_of_fg
    F.boundedTotalDegree_initialReductions.span_fg hγ hs

end TriangularFrame

end Frame

end Wound

end Singularity
