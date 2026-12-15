/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Equivariant.Basic
import Singularity.Charts.Letter.Spec.Closure
import Singularity.Charts.Letter.Spec.GradedMatch
import Singularity.Charts.Letter.Spec.HenselClosure
import Singularity.Charts.Letter.Spec.MoveChain
import Singularity.Charts.Letter.Spec.UnitBallGen
import Singularity.Charts.Letter.System.Transformed
import Singularity.Charts.Proof.Words.FiberAction

/-!
# Three steps of the setup of the specialization

Part S5c-2a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Three steps, and two facts on constant parameters, used to assemble the setup of
the specialization.

## Main results

* `Singularity.Charts.Letter.constParams_eq` and `Singularity.Charts.Letter.constParams_abs_le`:
  the constant parameters are constant series, so they lie in the unit ball.
* `Singularity.Charts.Letter.frac_of_isHenselValue`: if `W` sends a unit-ball generating set of
  `K` to Hensel values, then every element of `K` is a fraction whose numerator and denominator
  `W` sends into the closure of `K[X][1/U]` evaluated at `(P₀, c₀)`.
* `Singularity.Charts.Letter.exists_isGenericTupleOver_isLegalShape`: block constants and a last
  tuple, jointly generic over the residues of a point, at which a good shape is legal and keeps
  the grade, and the last tuple is legal at every point with residues in their closure.
* `Singularity.Charts.Letter.exists_grTrivialAut_isMoveChain_shapeInv`: a move chain from `P₀` to
  a same-graded `W₀` gives a graded-trivial `γ` with `γ ∘ P₀ = W₀` that fixes the constants, and
  the inverse shape runs a chain from `P₀` to `γ⁻¹ ∘ P₀`.

## Proof outline

For the fractions, the elements of `K` that `W` sends into the closure form a `k`-subalgebra, which
contains the generators. For the constants, the residues of a point have finite rank, and `κ` has
infinite rank, so a generic tuple exists; the good shape is legal at its block part. For the match,
the constant series of a generic tuple form a Gauss point, so a graded-trivial `γ` matches `P₀`
with `W₀` and fixes them; it keeps the residues, so it carries the reversed chain.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-- The constant parameters are the constant series of `Fin.snoc α₀ t₀`. -/
theorem constParams_eq {n : ℕ} (α₀ : Fin n → κ) (t₀ : κ) :
    constParams α₀ t₀ = fun i => HahnSeries.C (Fin.snoc (α := fun _ => κ) α₀ t₀ i) := by
  funext i
  induction i using Fin.lastCases <;> simp

/-- The constant parameters lie in the unit ball. -/
theorem constParams_abs_le {n : ℕ} {α₀ : Fin n → κ} {t₀ : κ} (i : Fin (n + 1)) :
    absVal (constParams α₀ t₀ i) ≤ 1 := by
  rw [constParams_eq]
  exact absVal_C_le_one _

/-- **Fractions with values in the closure.** If `W` sends every element of a unit-ball generating
set of `K` to a Hensel value at `(P₀, c₀)`, then each `z ∈ K` is `a / b` with `W a` and `W b` in the
closure of `K[X][1/U]` evaluated at `(P₀, c₀)`. -/
theorem frac_of_isHenselValue {n : ℕ} {U : MvPolynomial (Fin n) K}
    {U₀ : MvPolynomial (Fin n) (unitBall K)} (hU : map (unitBall K).subtype U₀ = U)
    {P₀ W : K →ₐ[k] HahnSeries ℝ κ} {c₀ : Fin n → HahnSeries ℝ κ}
    (h : IsAdmissibleAt U P₀ c₀) {A : Finset K} (hA : IsUnitBallGenerating K A)
    (hW : ∀ a ∈ A, IsHenselValue U₀ P₀ c₀ (W a)) (z : K) :
    ∃ a b : K, b ≠ 0 ∧ z = a / b ∧
      W a ∈ Arc.valuedClosureSubring absVal (awayEval U P₀ c₀ h.ne_zero).range ∧
      W b ∈ Arc.valuedClosureSubring absVal (awayEval U P₀ c₀ h.ne_zero).range := by
  set R := Arc.valuedClosureSubring absVal (awayEval U P₀ c₀ h.ne_zero).range
  have hk : ∀ x : k, algebraMap k Ω x ∈ R := fun x => by
    have e : awayEval U P₀ c₀ h.ne_zero (algebraMap (MvPolynomial (Fin n) K)
        (Localization.Away U) (C (algebraMap k K x))) = algebraMap k Ω x := by
      rw [awayEval_algebraMap, evalAt_apply, eval₂_C, AlgHom.coe_toRingHom, P₀.commutes]
    rw [← e]
    exact AbsDominates.apply_mem _ _
  let B : Subalgebra k K :=
    { (R.comap (W : K →+* Ω)).toSubsemiring with
      algebraMap_mem' := fun x => show W (algebraMap k K x) ∈ R by rw [W.commutes]; exact hk x }
  have hAB : Algebra.adjoin k (A : Set K) ≤ B :=
    Algebra.adjoin_le fun a ha => (hW a ha).mem_valuedClosureSubring hU h
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2 z
  exact ⟨a, b, hb0, rfl, hAB ha, hAB hb⟩

/-- **Generic constants for a good shape.** At a point `P₀`, some block constants `α₀` and last
tuple `dv` are jointly generic over the residues of `P₀`. The good shape is legal at the class of
`P₀` for these constants and keeps its grade, and `dv` is legal at every point whose residues lie
in the closure of the residues of `P₀` and the block constants. -/
theorem exists_isGenericTupleOver_isLegalShape (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    {I : Type*} {N n M : ℕ}
    {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
    (hA2 : ∀ P : pointsOver K,
      (S.defField (S.grade (mkPointClassOver P)) : Set κ) = residueFieldImage P.1)
    {i₀ : I} {j₀ : Fin N} (R : S.AdditiveFamily i₀ j₀) {sh : Words.Shape I M}
    (hgood : Words.IsGoodShape S R sh) {P₀ : K →ₐ[k] HahnSeries ℝ κ} (hP₀ : P₀ ∈ pointsOver K) :
    ∃ (α₀ : Fin (M * N) → κ) (dv : Fin N → κ),
      Words.IsGenericTupleOver k (residueFieldImage P₀) (Sum.elim α₀ dv) ∧
      Words.MoveSystem.IsLegalShape R sh (fun j m => α₀ (finProdFinEquiv (j, m))) (dv j₀)
        (mkPointClassOver ⟨P₀, hP₀⟩) ∧
      S.grade (Words.MoveSystem.evalShape R sh (fun j m => α₀ (finProdFinEquiv (j, m))) (dv j₀)
        (mkPointClassOver ⟨P₀, hP₀⟩)) = S.grade (mkPointClassOver ⟨P₀, hP₀⟩) ∧
      ∀ P : pointsOver K, residueFieldImage P.1 ⊆
          (AlgebraicIndependent.matroid k κ).closure (residueFieldImage P₀ ∪ range α₀) →
        S.IsLegal (mkPointClassOver P) dv := by
  have hB : (AlgebraicIndependent.matroid k κ).IsRkFinite (residueFieldImage P₀) := by
    rw [← hA2 ⟨P₀, hP₀⟩]
    exact S.defField_fin _
  obtain ⟨w, hw⟩ :=
    Words.exists_isGenericTupleOver_of_not_isRkFinite (not_isRkFinite_matroid h0) hB
      (Fin (M * N) ⊕ Fin N)
  rw [← Sum.elim_comp_inl_inr w] at hw
  obtain ⟨h1, h2⟩ := Words.isGenericTupleOver_sumElim_iff.1 hw
  have hgen : Words.IsGenericFamilyOver k (S.defField (S.grade (mkPointClassOver ⟨P₀, hP₀⟩)) :
      Set κ) fun j m => (w ∘ Sum.inl) (finProdFinEquiv (j, m)) := by
    rw [hA2]
    exact h1.comp _ finProdFinEquiv.injective
  have hG := hgood _ _ hgen
  refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, hw, hG.isLegalShape _, hG.grade_evalShape _, fun P hP => ?_⟩
  rw [S.isLegal_iff_isGenericTupleOver, hA2]
  exact h2.of_subset_closure hP

/-- **Matching the end of a chain.** Let the block constants `α₀` and the last tuple `dv` be
jointly generic over the residues of `P₀`, and let a move chain run from `P₀` to a same-graded
point `W₀`. Then a graded-trivial `γ` has `γ ∘ P₀ = W₀` and fixes the constant series of `α₀` and
`dv`, and the inverse shape runs a chain from `P₀` to `γ⁻¹ ∘ P₀`. -/
theorem exists_grTrivialAut_isMoveChain_shapeInv {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) {I : Type*} {N M : ℕ}
    {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N} {i₀ : I}
    {α₀ : Fin (M * N) → κ} {dv : Fin N → κ} {F : IntermediateField k κ} {sh : Words.Shape I M}
    {P₀ W₀ : K →ₐ[k] HahnSeries ℝ κ} (hP₀ : P₀ ∈ pointsOver K) (hP₀F : residueFieldImage P₀ ⊆ F)
    (hW₀ : W₀ ∈ pointsOver K)
    (hgen : Words.IsGenericTupleOver k (residueFieldImage P₀) (Sum.elim α₀ dv))
    (hs : SameGraded P₀ W₀)
    (hC : IsMoveChain T i₀ α₀ dv (fun P => P ∈ pointsOver K ∧ residueFieldImage P ⊆ F) sh P₀ W₀) :
    ∃ γ ∈ grTrivialAut k κ, (∀ f, γ (P₀ f) = W₀ f) ∧
      (∀ i, γ (HahnSeries.C (α₀ i)) = HahnSeries.C (α₀ i)) ∧
      (∀ m, γ (HahnSeries.C (dv m)) = HahnSeries.C (dv m)) ∧
      IsMoveChain T i₀ α₀ dv (fun P => P ∈ pointsOver K ∧ residueFieldImage P ⊆ F)
        (Words.shapeInv sh) P₀ (((γ⁻¹ : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp P₀) := by
  obtain ⟨γ, hγ, hP, hc⟩ := exists_grTrivialAut_comp_eq_of_sameGraded h0
    (c := fun i => HahnSeries.C (Sum.elim α₀ dv (finSumFinEquiv.symm i)))
    (fun _ => absVal_C_le_one _)
    (isGaussTuple_C_of_algebraicIndependent P₀
      (hgen.comp _ finSumFinEquiv.symm.injective)).isGaussPoint hs
  have hα : ∀ i, γ (HahnSeries.C (α₀ i)) = HahnSeries.C (α₀ i) := fun i => by
    simpa using hc (finSumFinEquiv (Sum.inl i))
  have hdv : ∀ m, γ (HahnSeries.C (dv m)) = HahnSeries.C (dv m) := fun m => by
    simpa using hc (finSumFinEquiv (Sum.inr m))
  have hinv : ∀ x, γ x = x → γ⁻¹ x = x := fun x hx => by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hx]
  let γ' : isometricAut k κ := ⟨γ⁻¹, grTrivialAut_le_isometricAut (inv_mem hγ)⟩
  have hback := IsMoveChain.comp γ' (fun _ hQ => hQ.1)
    (fun Q hQ => ⟨comp_mem_pointsOver γ' hQ.1,
      (residueFieldImage_comp_of_mem_grTrivialAut (inv_mem hγ) Q).le.trans hQ.2⟩)
    (fun i => hinv _ (hα i)) (fun m => hinv _ (hdv m)) hW₀ (hC.shapeInv ⟨hP₀, hP₀F⟩)
  have hW : ((γ' : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp W₀ = P₀ := AlgHom.ext fun f => by
    show γ⁻¹ (W₀ f) = P₀ f
    rw [← hP f, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [hW] at hback
  exact ⟨γ, hγ, hP, hα, hdv, hback⟩

end Singularity.Charts.Letter
