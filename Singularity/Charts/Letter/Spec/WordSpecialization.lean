/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.Specialization
import Singularity.Charts.Letter.Spec.ClassAdditive
import Singularity.Charts.Letter.Spec.CoefficientMapWords
import Singularity.Charts.Letter.Spec.TransportFacts
import Singularity.Charts.Letter.System.Nilpotent

/-!
# Word specialization

Part G2c of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). An equality of two words of class maps at a tuple `x` passes to every tuple `x'`
at which each relation of `x` over the defining field vanishes and no letter hits the zero set of
the reduced denominator.

## Main results

* `WordTransportBase.exists_mem_Gp_smul_eq_mk_coeff_mem_closureField`: a graded-trivial move puts
  a class at a point whose coefficients lie in the closure of the defining field and a finite set.
* `WordTransportBase.wordSpecialization_of`: the word specialization of a word transport base.

## The proof

Move `y` by a graded-trivial `g` to the class `[P]` of a point whose coefficients lie in the
closure `κ₀` of the defining field `L` and a finite set; `κ` has infinite rank over `κ₀`. The
algebraic specialization gives `τ` over `L` such that every `κ₀`-relation of `τ ∘ x` vanishes at
`x'`; a lift of `τ` fixing `[P]` moves the equality to `τ ∘ x`. Evaluation at `x'` extends to an
algebra map `φ` on a subalgebra `Rs` containing `κ₀`, `τ ∘ x` and the inverses of the values of
the denominators. The coefficient map of `φ` fixes `P`, carries the words at `τ ∘ x` to the words
at `x'`, and keeps nearness.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial Cardinal Singularity.Dimension

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n M : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

namespace WordTransportBase

/-- **A good base point in a class.** A graded-trivial move puts the class `y` at a point whose
coefficients lie in the closure over `k` of the defining field of `y` and a finite set. -/
theorem exists_mem_Gp_smul_eq_mk_coeff_mem_closureField {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] [Algebra.EssFiniteType k K] (hc : IsAttachedSystem T S)
    (h0 : ℵ₀ < Algebra.trdeg k κ) (y : PointClassOver K) :
    ∃ g ∈ S.Gp, ∃ (P : pointsOver K) (S₀ : Finset κ), g • y = mkPointClassOver P ∧
      ∀ (f : K) (r : ℝ), (P.1 f).coeff r ∈
        closureField k ((S.defField (S.grade y) : Set κ) ∪ (S₀ : Set κ)) := by
  obtain ⟨P₀, rfl⟩ := exists_eq_mkPointClassOver y
  obtain ⟨g, hg, S₀, hS₀⟩ := exists_Gp_coeff_mem_closure h0
    (IntermediateField.essFiniteType_iff.1 inferInstance)
    (S.defField (S.grade (mkPointClassOver P₀))) P₀
  refine ⟨g, (hc.2.2.1 g).2 (Subgroup.mem_subgroupOf.1 hg), smulPt g P₀, S₀,
    smul_mkPointClassOver g P₀, fun f r => ?_⟩
  have h := hS₀ f r
  rw [closure_algebraicMatroid_tower (K := k) (L := S.defField (S.grade (mkPointClassOver P₀))),
    Words.range_algebraMap_intermediateField] at h
  rw [← SetLike.mem_coe, coe_closureField]
  exact h

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {sh : Words.Shape I M}
  (St : WordTransportBase S R sh)

/-- **Word specialization.** An equality of two words of class maps at `x` passes to every `x'`
at which each relation of `x` over the defining field vanishes and no letter hits the zero set of
the reduced denominator. -/
theorem wordSpecialization_of {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    [Algebra.EssFiniteType k K] (hc : IsAttachedSystem T S) (h0 : ℵ₀ < Algebra.trdeg k κ)
    (hA : Dimension.AlgebraicSpecialization k κ)
    (hH4 : ∀ (Rs : Subalgebra k κ) (φ : Rs →ₐ[k] κ), St.B.TransportCoeffs Rs φ) :
    St.WordSpecialization hc := by
  intro ι _ Λ₁ Λ₂ x x' y hsp hu hu' heq
  have h₁ : ∀ l ∈ Λ₁, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_left _ hl
  have h₂ : ∀ l ∈ Λ₂, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_right _ hl
  -- A good base point `g • y = [P]`, with `g` graded-trivial.
  obtain ⟨g, hg, P, S₀, hgy, hP⟩ := exists_mem_Gp_smul_eq_mk_coeff_mem_closureField hc h0 y
  have hsg : St.B.SameGradedTransport := fun _ _ h => St.B.sameGraded_transport h
  have hnear : St.B.PointNearTransport := fun _ _ _ _ h h' _ hQ hc' =>
    St.B.pointNear_transport h h' hQ hc'
  have hcomp : St.B.TransportComp := fun g _ _ h h' => St.B.transport_comp h g h'
  have hadm : AdmissibleAtComp (rename Fin.castSucc St.Ũ) := fun g _ _ h => h.comp g
  have hW := St.wordOnClasses_smul hc hsg hnear hcomp hadm
  have hmove (Λ : List (ParameterLetter ι (M * N))) (w : ι → κ) :
      g • St.wordOnClasses hc Λ w y = St.wordOnClasses hc Λ w (g • y) := by
    rw [hW, S.Gp_res g hg]
    rfl
  have hgr : S.grade (g • y) = S.grade y := by rw [S.grade_smul, S.Gp_grade g hg]
  have hred (w : Fin (M * N) → κ) := St.aeval_reducedDenominator_eq_of_grade_eq hc hgr w
  -- The closure `κ₀` of the defining field and the finite set; `κ` has infinite rank over it.
  set L := S.defField (S.grade y)
  let κ₀ : IntermediateField k κ := closureField k ((L : Set κ) ∪ S₀)
  have hcl : (κ₀ : Set κ) = (AlgebraicIndependent.matroid k κ).closure ((L : Set κ) ∪ S₀) :=
    coe_closureField _
  have hL : L ≤ κ₀ := fun c hc' => by
    rw [← SetLike.mem_coe, hcl]
    exact Matroid.subset_closure _ _ (Set.subset_univ _) (Or.inl hc')
  have hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ := by
    rw [← AlgebraicIndependent.matroid_e k κ, Matroid.isRkFinite_ground_iff_rankFinite,
      Matroid.rankFinite_iff_cRank_lt_aleph0, AlgebraicIndependent.matroid_cRank_eq]
    exact not_lt.2 h0.le
  have hinf₀ : ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite Set.univ :=
    Words.not_isRkFinite_univ_intermediateField κ₀ (by
      rw [hcl]
      exact ((S.defField_fin _).union (Matroid.isRkFinite_of_finite _ S₀.finite_toSet)).closure)
      hinf
  -- An automorphism `τ` over `L` with every `κ₀`-relation of `τ ∘ x` vanishing at `x'`, and a
  -- lift `σ` of it fixing `g • y`.
  obtain ⟨τ, hτ⟩ := hA L κ₀ hL hinf₀ x x' hsp
  obtain ⟨σ, hσ, hστ⟩ := S.lift (g • y) (τ.restrictScalars k) fun t ht => by
    rw [hgr] at ht
    exact τ.commutes ⟨t, ht⟩
  set z : ι → κ := fun i => τ (x i)
  have heqz : St.wordOnClasses hc Λ₁ z (g • y) = St.wordOnClasses hc Λ₂ z (g • y) := by
    have h := congrArg (σ • ·) (congrArg (g • ·) heq)
    simp only [hmove] at h
    rw [hW, hW, hσ, hστ] at h
    exact h
  -- Evaluation at `x'` on a subalgebra `Rs ⊇ κ₀` with the denominators at `z` invertible.
  have hev (w : ι → κ) (l : ParameterLetter ι (M * N)) :
      aeval w (rename l.1 (map (IntermediateField.inclusion hL).toRingHom
        (St.reducedDenominator hc y))) = aeval (w ∘ l.1) (St.reducedDenominator hc y) := by
    rw [aeval_rename, aeval_def, eval₂_map]
    rfl
  obtain ⟨Rs, φ, hκ₀, hzR, hunit⟩ := exists_subalgebra_algHom_of_specialization z x' hτ
    ((fun l : ParameterLetter ι (M * N) => rename l.1 (map (IntermediateField.inclusion hL).toRingHom
      (St.reducedDenominator hc y))) '' {l | l ∈ Λ₁ ++ Λ₂})
    (by
      rintro _ ⟨l, hl, rfl⟩
      rw [hev]
      exact hu' l hl)
  have hu₁ (l) (hl : l ∈ Λ₁ ++ Λ₂) :
      ∃ e : Rs, (e : κ) * aeval (z ∘ l.1) (St.reducedDenominator hc (g • y)) = 1 := by
    obtain ⟨e, he, h⟩ := hunit _ ⟨l, hl, rfl⟩
    exact ⟨⟨e, he⟩, by rw [hred, ← hev]; exact h⟩
  have hu₁' (l) (hl : l ∈ Λ₁ ++ Λ₂) :
      aeval (x' ∘ l.1) (St.reducedDenominator hc (g • y)) ≠ 0 := by
    rw [hred]
    exact hu' l hl
  -- The coefficient map of `φ` fixes `P`, whose leading coefficients are units of `Rs`.
  have hκR (c : κ) (h : c ∈ κ₀) : ∃ h' : c ∈ Rs, φ ⟨c, h'⟩ = c := hκ₀ ⟨c, h⟩
  have hPR : ∀ f, P.1 f ∈ seriesWithCoeffsIn Rs := fun f =>
    mem_seriesWithCoeffsIn.2 fun γ => (hκR _ (hP f γ)).1
  have hPφ : mapCoeffsComp Rs φ P.1 hPR = P.1 :=
    mapCoeffsComp_eq_self hPR fun f γ => (hκR _ (hP f γ)).2
  have hPu : ∀ f, f ≠ 0 → ∃ e : Rs, (e : κ) * (P.1 f).leadingCoeff = 1 := by
    intro f hf
    have hm : P.1 f ∈ seriesWithCoeffsIn κ₀.toSubalgebra := mem_seriesWithCoeffsIn.2 (hP f)
    have hlc : (P.1 f).leadingCoeff ∈ κ₀ := by
      rw [← coe_leadingCoeffOf ⟨_, hm⟩]
      exact (leadingCoeffOf _ _).2
    have hne : (P.1 f).leadingCoeff ≠ 0 := fun h =>
      (map_ne_zero P.1).2 hf (HahnSeries.leadingCoeff_eq_zero.1 h)
    exact ⟨⟨_, (hκR _ (inv_mem hlc)).1⟩, inv_mul_cancel₀ hne⟩
  -- The words at `z` go to the words at `x'`, and nearness passes along.
  have hy : mkPointClassOver ⟨P.1, P.2⟩ = g • y := hgy.symm
  have key (Λ : List (ParameterLetter ι (M * N))) (hΛ : ∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) :=
    St.mapCoeffsComp_wordAtPoint hc hsg (hH4 Rs φ) Λ (fun i => (hzR i).1) (fun i => (hzR i).2)
      P.2 hy hPR hPu hPφ (fun l hl => hu₁ l (hΛ l hl)) (fun l hl => hu₁' l (hΛ l hl))
  have hmk (Λ : List (ParameterLetter ι (M * N))) (w : ι → κ)
      (hw : ∀ l ∈ Λ, aeval (w ∘ l.1) (St.reducedDenominator hc (g • y)) ≠ 0) :=
    St.wordOnClasses_eq_mk_wordAtPoint hc hsg hnear Λ w P.2 hy hw
  have hz₀ (Λ : List (ParameterLetter ι (M * N))) (hΛ : ∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) :
      ∀ l ∈ Λ, aeval (z ∘ l.1) (St.reducedDenominator hc (g • y)) ≠ 0 := fun l hl => by
    obtain ⟨e, he⟩ := hu₁ l (hΛ l hl)
    exact right_ne_zero_of_mul_eq_one he
  obtain ⟨hm₁, hun₁, he₁⟩ := key Λ₁ h₁
  obtain ⟨hm₂, -, he₂⟩ := key Λ₂ h₂
  rw [hmk Λ₁ z (hz₀ Λ₁ h₁), hmk Λ₂ z (hz₀ Λ₂ h₂), mkPointClassOver_eq_iff] at heqz
  have hn := isNear_mapCoeffsComp (φ := φ) hm₁ hm₂ hun₁ heqz
  rw [he₁, he₂] at hn
  refine (smul_left_cancel_iff g).1 ?_
  rw [hmove, hmove, hmk Λ₁ x' fun l hl => hu₁' l (h₁ l hl),
    hmk Λ₂ x' fun l hl => hu₁' l (h₂ l hl)]
  exact mkPointClassOver_eq_iff.2 hn

end WordTransportBase

end Singularity.Charts.Letter
