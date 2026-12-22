/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussDatum
import Singularity.Frames.HomogeneousCentre

/-!
# The base of the Gauss datum after a push

For Statement P (node SG0V10110G), item B4 (G11, the datum at the pushed point), on issue #1432. Let `A` be a link frame with function field `K`, and let `σ : K →ₐ[k] Ω` be an embedding into `Ω = HahnSeries ℝ κ`. The Gauss datum at `σ` has base `K₀ = σ(K^T)` and tuple `T = σ(t)`. This file proves the frame-side facts about this datum that the push of a datum uses, at any `σ`, without a point of the link.

* `trdeg_k K₀ = n(A)`, since `σ` restricts to an isomorphism `K^T ≅ K₀`.
* `|σ(·)|` is torus graded (`LinkFrame.IsTorusGraded`) when the valuation of a sum of elements of distinct weights is the largest valuation of a term. Then `T` is a Gauss tuple over `K₀` with the radii `|T_i|`. This holds when `|σ(·)|` is the valuation of a point of the link fixed by the torus.

## Main definitions

* `Singularity.LinkFrame.IsTorusGraded`: `|σ(·)|` is graded for the torus.

## Main results

* `Singularity.LinkFrame.trdeg_gaussBase`: `trdeg_k K₀ = n(A)`.
* `Singularity.LinkFrame.isGaussTuple_gaussCoord_of_isTorusGraded`: `T` is a Gauss tuple over `K₀` when `σ` is torus graded.
* `Singularity.LinkFrame.isTorusGraded_of_torusLink_eq`: `σ` is torus graded when it is isometric for a point of the link fixed by the torus.
* `Singularity.LinkFrame.absVal_gaussCoord_pos`: the radii `|T_i|` are positive.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry NNReal

namespace Singularity

open Charts

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

attribute [local instance] LinkFrame.algebraFunctionField

variable {κ : Type u} [Field κ] [Algebra k κ] (σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ)

/-- **The transcendence degree of `K₀`.** The base `K₀ = σ(K^T)` is isomorphic to `K^T`, so `trdeg_k K₀ = trdeg_k K^T = n(A)`. -/
theorem trdeg_gaussBase : Algebra.trdeg k (A.gaussBase σ) = A.n := by
  rw [gaussBase, ← (IntermediateField.equivMap A.invariantSubfield σ).trdeg_eq]
  exact A.trdeg_invariantField

/-- `|σ(·)|` is **graded for the torus**: on a sum of elements of distinct weights it is the largest value at a term. -/
def IsTorusGraded : Prop :=
  ∀ (s : Finset (Fin A.rank → ℤ)) (f : (Fin A.rank → ℤ) → A.X.functionField),
    (∀ ℓ ∈ s, f ℓ ∈ A.weight ℓ) → absVal (σ (∑ ℓ ∈ s, f ℓ)) = s.sup fun ℓ => absVal (σ (f ℓ))

variable {A σ} in
/-- A torus graded `σ` on a sum indexed by any finite set, with weights injective on it. The sum is reindexed by the set of its weights. -/
theorem IsTorusGraded.sum_eq (hσ : A.IsTorusGraded σ) {ι : Type*} {s : Finset ι}
    {ℓ : ι → Fin A.rank → ℤ} (hℓ : Set.InjOn ℓ s) {g : ι → A.X.functionField}
    (hg : ∀ i ∈ s, g i ∈ A.weight (ℓ i)) :
    absVal (σ (∑ i ∈ s, g i)) = s.sup fun i => absVal (σ (g i)) := by
  classical
  let F : (Fin A.rank → ℤ) → A.X.functionField := fun m =>
    if h : ∃ i ∈ s, ℓ i = m then g h.choose else 0
  have hF : ∀ i ∈ s, F (ℓ i) = g i := fun i hi => by
    have h : ∃ j ∈ s, ℓ j = ℓ i := ⟨i, hi, rfl⟩
    simp only [F, h, ↓reduceDIte]
    exact congrArg g (hℓ h.choose_spec.1 hi h.choose_spec.2)
  have hmem : ∀ m ∈ s.image ℓ, F m ∈ A.weight m := fun m hm => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    rw [hF i hi]
    exact hg i hi
  rw [← Finset.sum_congr rfl hF, ← Finset.sum_image hℓ, hσ _ F hmem, Finset.sup_image]
  exact Finset.sup_congr rfl fun i hi => by rw [Function.comp_apply, hF i hi]

/-- **`T` is a Gauss tuple over `K₀` when `σ` is torus graded** (Lemma 8.4.4(4)). A polynomial `P` over `K₀ = σ(K^T)` has coefficients `σ(c_d)` with `c_d ∈ K^T`, so `P(T) = σ(Σ_d c_d t^d)`. The monomials `c_d t^d` have the distinct weights `Σ_i d_i ℓ_i`, since the weights `ℓ_i` of the `t_i` are linearly independent. So `|P(T)| = max_d |σ(c_d)| |T|^d`. -/
theorem isGaussTuple_gaussCoord_of_isTorusGraded (hσ : A.IsTorusGraded σ) :
    IsGaussTuple (A.gaussBase σ) (A.gaussCoord σ) fun i => absVal (A.gaussCoord σ i) := by
  classical
  intro P
  set e := IntermediateField.equivMap A.invariantSubfield σ
  let c : (Fin A.j →₀ ℕ) → A.X.functionField := fun d => (e.symm (P.coeff d) : A.X.functionField)
  have hc : ∀ d, σ (c d) = (P.coeff d : HahnSeries ℝ κ) := fun d =>
    congrArg Subtype.val (e.apply_symm_apply (P.coeff d))
  have hc0 : ∀ d, c d ∈ A.weight 0 := fun d => (e.symm (P.coeff d)).2
  have hmem : ∀ d : Fin A.j →₀ ℕ, c d * ∏ i, A.torusCoord i ^ d i ∈
      A.weight (∑ i, ((d i : ℤ)) • (A.weightBasis i : Fin A.rank → ℤ)) := fun d => by
    have h := A.mul_mem_weight _ _ _ _ (hc0 d)
      (A.prod_zpow_mem_weight A.torusCoord_mem fun i => (d i : ℤ))
    simp only [zpow_natCast, zero_add] at h
    exact h
  have hinj : Set.InjOn (fun d : Fin A.j →₀ ℕ =>
      ∑ i, ((d i : ℤ)) • (A.weightBasis i : Fin A.rank → ℤ)) P.support := by
    intro d _ d' _ h
    have h0 := Fintype.linearIndependent_iff.1 A.linearIndependent_weightBasis
      (fun i => (d i : ℤ) - d' i) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 h)
    ext i
    have := h0 i
    omega
  have hP : MvPolynomial.aeval (A.gaussCoord σ) P =
      σ (∑ d ∈ P.support, c d * ∏ i, A.torusCoord i ^ d i) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod, hc]
    simp only [map_pow, gaussCoord]
    rfl
  rw [hP, hσ.sum_eq hinj fun d _ => hmem d]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [map_mul, map_mul, hc, map_prod, map_prod, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp only [map_pow, gaussCoord]

/-- **A torus fixed point gives a torus graded `σ`.** If `|σ(·)|` is the valuation of a valuative point `w` of the link fixed by the torus, then `σ` is torus graded (`LinkFrame.functionFieldValuation_sum_of_torusLink_eq`). -/
theorem isTorusGraded_of_torusLink_eq {w : A.Link} (hw : w.IsValuative) (hfix : torusLink w = w)
    (hσ : ∀ a, absVal (σ a) = w.functionFieldValuation hw a) : A.IsTorusGraded σ := by
  intro s f hf
  rw [hσ, functionFieldValuation_sum_of_torusLink_eq hfix hw (ℓ := id) (Set.injOn_id _) hf]
  simp only [hσ]

/-- **The radii are positive**: `T_i = σ(t_i)` is non-zero, since `t_i ≠ 0` and `σ` is injective. -/
theorem absVal_gaussCoord_pos (i : Fin A.j) : 0 < absVal (A.gaussCoord σ i) :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero σ).2 (A.torusCoord_ne_zero i)))

end LinkFrame

end Singularity
