/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Singularity.Flows.Proof.Frame.Triangular
import Singularity.Flows.Proof.Wound.Levels

/-!
# Carried spans of the members of bounded degree of an ideal

This file is part C2' of the canonical subgroup of item F41 (S9) of the plan for the proof of Statement F (issue #1434). The set `J` to which the canonical subgroup is applied is the set of members of total degree at most `N` of an ideal `I` of polynomials over a field `κ`. A ring map `φ : κ → E` to a field sends the span of `J` to the members of degree at most `N` of the extension of `I` (`Singularity.Wound.spanMap_inter_totalDegree_le`). So a linear substitution carries the span of `J` as soon as it carries the ideal, since it does not raise the total degree (`Singularity.Wound.carries_inter_totalDegree_le`).

The proof of the first statement writes a polynomial `G` over `E` through a basis `b` of `E` over `κ`: the coordinate polynomial `Singularity.Wound.basisCoordPoly b i G` has as coefficients the `i`-th coordinates of the coefficients of `G`. It has total degree at most that of `G`, it lies in `I` when `G` lies in the extension of `I`, and `G` is the sum of the `b i` times the images of the coordinate polynomials.

## Main definitions

* `Singularity.Wound.basisCoordPoly b i G`: the polynomial of the `i`-th coordinates of the coefficients of `G` in the basis `b`.

## Main results

* `Singularity.Wound.basisCoordPoly_mem`: the coordinate polynomials of a member of the extension of an ideal lie in the ideal.
* `Singularity.Wound.sum_smul_map_basisCoordPoly`: a polynomial is the sum of the basis vectors times the images of its coordinate polynomials.
* `Singularity.Wound.spanMap_inter_totalDegree_le`: the span of the image of the members of degree at most `N` of an ideal is the set of members of degree at most `N` of its extension.
* `Singularity.Wound.carries_inter_totalDegree_le`: a matrix that carries the ideal carries its members of degree at most `N`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity
namespace Wound

variable {m : ℕ}

section BasisCoord

variable {κ E : Type*} [Field κ] [Field E] [Algebra κ E] {ι : Type*} (b : Module.Basis ι κ E)

/-- The polynomial over `κ` whose coefficients are the `i`-th coordinates, in the basis `b` of
`E` over `κ`, of the coefficients of `G`. -/
noncomputable def basisCoordPoly (i : ι) (G : MvPolynomial (Fin m) E) : MvPolynomial (Fin m) κ :=
  ∑ β ∈ G.support, monomial β (b.coord i (G.coeff β))

theorem coeff_basisCoordPoly (i : ι) (G : MvPolynomial (Fin m) E) (α : Fin m →₀ ℕ) :
    (basisCoordPoly b i G).coeff α = b.coord i (G.coeff α) := by
  classical
  rw [basisCoordPoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : α ∈ G.support
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, notMem_support_iff.1 h, map_zero]

theorem basisCoordPoly_zero (i : ι) : basisCoordPoly b i (0 : MvPolynomial (Fin m) E) = 0 := by
  ext α
  simp [coeff_basisCoordPoly]

theorem basisCoordPoly_add (i : ι) (G H : MvPolynomial (Fin m) E) :
    basisCoordPoly b i (G + H) = basisCoordPoly b i G + basisCoordPoly b i H := by
  ext α
  simp [coeff_basisCoordPoly]

theorem basisCoordPoly_sum (i : ι) {τ : Type*} (s : Finset τ) (G : τ → MvPolynomial (Fin m) E) :
    basisCoordPoly b i (∑ j ∈ s, G j) = ∑ j ∈ s, basisCoordPoly b i (G j) := by
  ext α
  rw [coeff_basisCoordPoly, coeff_sum, coeff_sum, map_sum]
  simp only [coeff_basisCoordPoly]

theorem totalDegree_basisCoordPoly_le (i : ι) (G : MvPolynomial (Fin m) E) :
    (basisCoordPoly b i G).totalDegree ≤ G.totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  rw [mem_support_iff] at hα ⊢
  intro h
  rw [coeff_basisCoordPoly, h, map_zero] at hα
  exact hα rfl

theorem basisCoordPoly_monomial_mul_map (i : ι) (β : Fin m →₀ ℕ) (e : E)
    (F : MvPolynomial (Fin m) κ) :
    basisCoordPoly b i (monomial β e * MvPolynomial.map (algebraMap κ E) F) =
      monomial β (b.coord i e) * F := by
  ext α
  rw [coeff_basisCoordPoly, coeff_monomial_mul', coeff_monomial_mul']
  split_ifs
  · rw [coeff_map, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
  · exact map_zero _

/-- The coordinate polynomials of a member of the extension of an ideal `I` of polynomials over
`κ` to `E` lie in `I`. -/
theorem basisCoordPoly_mem {I : Ideal (MvPolynomial (Fin m) κ)} {G : MvPolynomial (Fin m) E}
    (hG : G ∈ I.map (MvPolynomial.map (algebraMap κ E))) (i : ι) : basisCoordPoly b i G ∈ I := by
  suffices h : ∀ β e, basisCoordPoly b i (monomial β e * G) ∈ I by
    simpa only [← C_apply, C_1, one_mul] using h 0 1
  change G ∈ Submodule.span (MvPolynomial (Fin m) E)
    (MvPolynomial.map (algebraMap κ E) '' (I : Set (MvPolynomial (Fin m) κ))) at hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    intro β e
    rw [basisCoordPoly_monomial_mul_map]
    exact I.mul_mem_left _ hF
  | zero =>
    intro β e
    rw [mul_zero, basisCoordPoly_zero]
    exact zero_mem I
  | add x y _ _ hx hy =>
    intro β e
    rw [mul_add, basisCoordPoly_add]
    exact add_mem (hx β e) (hy β e)
  | smul c x _ hx =>
    intro β e
    rw [smul_eq_mul, ← mul_assoc, c.as_sum, Finset.mul_sum, Finset.sum_mul, basisCoordPoly_sum]
    refine sum_mem fun γ _ => ?_
    rw [monomial_mul_monomial]
    exact hx _ _

/-- A polynomial over `E` is the sum of its coordinate polynomials times the basis vectors. -/
theorem sum_smul_map_basisCoordPoly [DecidableEq ι] (G : MvPolynomial (Fin m) E) :
    ∑ i ∈ G.support.biUnion (fun β => (b.repr (G.coeff β)).support),
      b i • MvPolynomial.map (algebraMap κ E) (basisCoordPoly b i G) = G := by
  ext α
  rw [coeff_sum]
  simp only [coeff_smul, coeff_map, coeff_basisCoordPoly, Module.Basis.coord_apply, smul_eq_mul]
  have key : ∀ i, b i * algebraMap κ E (b.repr (G.coeff α) i) = b.repr (G.coeff α) i • b i :=
    fun i => by rw [Algebra.smul_def, mul_comm]
  simp only [key]
  by_cases hα : α ∈ G.support
  · calc ∑ i ∈ G.support.biUnion (fun β => (b.repr (G.coeff β)).support),
          b.repr (G.coeff α) i • b i
        = ∑ i ∈ (b.repr (G.coeff α)).support, b.repr (G.coeff α) i • b i :=
          (Finset.sum_subset (f := fun i => b.repr (G.coeff α) i • b i)
            (Finset.subset_biUnion_of_mem _ hα) fun i _ hi => by
              rw [Finsupp.notMem_support_iff.1 hi, zero_smul]).symm
      _ = G.coeff α := by
          conv_rhs => rw [← b.linearCombination_repr (G.coeff α), Finsupp.linearCombination_apply,
            Finsupp.sum]
  · rw [notMem_support_iff.1 hα]
    simp

end BasisCoord

section FieldSpan

variable {κ E : Type*} [Field κ] [Field E]

/-- Over fields, the span of the image of the members of degree at most `N` of an ideal `I` is the
set of members of degree at most `N` of the extension of `I`. -/
theorem spanMap_inter_totalDegree_le (φ : κ →+* E) (I : Ideal (MvPolynomial (Fin m) κ)) (N : ℕ) :
    (spanMap φ {G | G ∈ I ∧ G.totalDegree ≤ N} : Set (MvPolynomial (Fin m) E)) =
      {G | G ∈ I.map (MvPolynomial.map φ) ∧ G.totalDegree ≤ N} := by
  ext G
  constructor
  · intro hG
    simp only [SetLike.mem_coe, spanMap] at hG
    simp only [Set.mem_ofPred_eq]
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, ⟨hFI, hFN⟩, rfl⟩ := hx
      exact ⟨Ideal.mem_map_of_mem _ hFI, (totalDegree_map_le φ F).trans hFN⟩
    | zero => exact ⟨zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      exact ⟨add_mem hx.1 hy.1, (totalDegree_add x y).trans (max_le hx.2 hy.2)⟩
    | smul r x _ hx =>
      refine ⟨?_, (totalDegree_smul_le r x).trans hx.2⟩
      rw [smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hx.1
  · classical
    rintro ⟨hGI, hGN⟩
    let _ : Algebra κ E := φ.toAlgebra
    let b := Module.Basis.ofVectorSpace κ E
    rw [SetLike.mem_coe, ← sum_smul_map_basisCoordPoly b G]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ⟨basisCoordPoly_mem b hGI i, (totalDegree_basisCoordPoly_le b i G).trans hGN⟩, rfl⟩)

/-- If the linear substitution of `A` carries the image of an ideal `I` under `T₂` into its
extension under `T₁`, it carries the members of `I` of degree at most `N` from `T₂` to `T₁`. No
triangularity of `A` is needed, since a linear substitution does not raise the total degree. -/
theorem carries_inter_totalDegree_le {T₁ T₂ : κ →+* E} {I : Ideal (MvPolynomial (Fin m) κ)}
    (N : ℕ) {A : Matrix (Fin m) (Fin m) E}
    (hI : ∀ G ∈ I, linearSubst A (MvPolynomial.map T₂ G) ∈ I.map (MvPolynomial.map T₁)) :
    Carries T₁ T₂ {G | G ∈ I ∧ G.totalDegree ≤ N} A := by
  intro G hG
  rw [← SetLike.mem_coe, spanMap_inter_totalDegree_le] at hG ⊢
  have hle : I.map (MvPolynomial.map T₂) ≤ (I.map (MvPolynomial.map T₁)).comap (linearSubst A) :=
    Ideal.map_le_iff_le_comap.2 fun F hF => hI F hF
  exact ⟨hle hG.1, (totalDegree_linearSubst_le A G).trans hG.2⟩

end FieldSpan

end Wound
end Singularity
