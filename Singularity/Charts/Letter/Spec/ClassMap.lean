/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Interface
import Singularity.Charts.Proof.ThetaInterface
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.Chart.Gauss
import Singularity.Monomialization.Chart.Refinement

/-!
# The class map of a word transport base

Part G1a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `St` be a word transport base with denominator `Ũ`, over a move system `S`
attached to Gauss families. At a class `y`, the residues of a point of `y` on the coefficients
of `Ũ` give the reduced denominator, a polynomial over the defining field at `y`. At constants
`(α, s)` where it does not vanish, every point `Q` with the graded data of `y` is admissible
with the constant parameters, and the class map sends `y` to the class of the transport there.

## Main definitions

* `TransportBase.SameGradedTransport` and `TransportBase.PointNearTransport`: the transport keeps
  leading terms, and is Lipschitz in the point and the parameters. Part D2b proves both.
* `representative`: a point of a class.
* `WordTransportBase.reducedDenominator` and `WordTransportBase.classMap`.

## Main results

* `TransportBase.absVal_coeff_le_one`: the coefficients of the denominator are in the unit ball,
  since the base point is a Gauss point where the denominator is a unit.
* `WordTransportBase.residue_evalAt_constParams`: at a point with the graded data of `y`, the
  residue of `Ũ` at the constant parameters is the reduced denominator at `y`.
* `WordTransportBase.isAdmissibleAt_constParams` and `WordTransportBase.classMap_eq_mk_transport`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal Singularity.Monomialization

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### Transport facts -/

namespace TransportBase

variable {m : ℕ} {U : MvPolynomial (Fin m) K} (B : TransportBase K U)

/-- Every transport has the leading terms of its point (`TransportBase.sameGraded_transport` of
part D2b). -/
def SameGradedTransport : Prop :=
  ∀ ⦃Q : K →ₐ[k] Ω⦄ ⦃c : Fin m → Ω⦄ (h : IsAdmissibleAt U Q c), SameGraded Q (B.transport h)

/-- The transport is `ϑ`-near when the point is `ϑ`-near and the parameters move by at most `ϑ`
(`TransportBase.pointNear_transport` of part D2b). -/
def PointNearTransport : Prop :=
  ∀ ⦃Q Q' : K →ₐ[k] Ω⦄ ⦃c c' : Fin m → Ω⦄ (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U Q' c') (ϑ : ℝ≥0), PointNear K ϑ (Q : K →+* Ω) Q' →
    (∀ i, absVal (c' i - c i) ≤ ϑ) → PointNear K ϑ (B.transport h : K →+* Ω) (B.transport h')

variable {B}

theorem isPt_transport (H : B.SameGradedTransport) {Q : K →ₐ[k] Ω} {c : Fin m → Ω}
    (h : IsAdmissibleAt U Q c) : IsPt (B.transport h) := fun f =>
  (HasSameLeadingTerms.absVal_eq (H h) f).trans (h.isPt f)

variable (B)

include B in
/-- The coefficients of the denominator are in the unit ball: `P₀` is a Gauss point over its
image and `|U(P₀, c₀)| = 1`. -/
theorem absVal_coeff_le_one (d : Fin m →₀ ℕ) : absVal ((U.coeff d : K) : Ω) ≤ 1 := by
  let g : K →+* B.P₀.fieldRange.toSubfield :=
    (B.P₀ : K →+* Ω).codRestrict _ fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
  have h := B.gauss (map g U) d
  rw [coeff_map, aeval_def, eval₂_map] at h
  rw [← B.adm.isPt (U.coeff d), ← B.adm.abs_eval]
  exact h

end TransportBase

/-! ### Classes of points -/

/-- A point of the class `y`. -/
noncomputable def representative (y : PointClassOver K) : K →ₐ[k] Ω :=
  (exists_eq_mkPointClassOver y).choose.1

theorem representative_mem_pointsOver (y : PointClassOver K) :
    representative y ∈ pointsOver K :=
  (exists_eq_mkPointClassOver y).choose.2

theorem mkPointClassOver_representative (y : PointClassOver K) :
    mkPointClassOver ⟨representative y, representative_mem_pointsOver y⟩ = y :=
  (exists_eq_mkPointClassOver y).choose_spec

variable {I : Type*} {N n M : ℕ} {E : I → IntermediateField k (HahnSeries ℝ κ)}
  {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

/-! ### The reduced denominator -/

namespace WordTransportBase

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {sh : Words.Shape I M}
  (St : WordTransportBase S R sh)

theorem absVal_coeff_le_one (d : Fin (M * N) →₀ ℕ) : absVal ((St.Ũ.coeff d : K) : Ω) ≤ 1 := by
  simpa [coeff_rename_mapDomain _ (Fin.castSucc_injective _)] using
    St.B.absVal_coeff_le_one (d.mapDomain Fin.castSucc)

theorem residue_representative_mem (hc : IsAttachedSystem T S) (y : PointClassOver K)
    (d : Fin (M * N) →₀ ℕ) :
    residue (representative y (St.Ũ.coeff d)) ∈ S.defField (S.grade y) := by
  have h := hc.2.1 ⟨_, representative_mem_pointsOver y⟩
  rw [mkPointClassOver_representative] at h
  rw [← SetLike.mem_coe, h]
  exact (⟨St.Ũ.coeff d, ((mem_pointsOver.1 (representative_mem_pointsOver y)) _).trans_le
    (St.absVal_coeff_le_one d), rfl⟩ : ∃ f : K, absVal (representative y f) ≤ 1 ∧
      residue (representative y f) = residue (representative y (St.Ũ.coeff d)))

/-- The reduced denominator at `y`: the residues of a point of `y` on the coefficients of `Ũ`. -/
noncomputable def reducedDenominator (hc : IsAttachedSystem T S) (y : PointClassOver K) :
    MvPolynomial (Fin (M * N)) (S.defField (S.grade y)) :=
  ∑ d ∈ St.Ũ.support, monomial d ⟨_, St.residue_representative_mem hc y d⟩

theorem aeval_reducedDenominator (hc : IsAttachedSystem T S) (y : PointClassOver K)
    (α : Fin (M * N) → κ) : aeval α (St.reducedDenominator hc y) =
      ∑ d ∈ St.Ũ.support, residue (representative y (St.Ũ.coeff d)) * ∏ i, α i ^ d i := by
  simp only [reducedDenominator, map_sum, aeval_monomial, Finsupp.prod_pow]
  rfl

theorem evalAt_constParams (Q : K →ₐ[k] Ω) (α : Fin (M * N) → κ) (s : κ) :
    evalAt Q (constParams α s) (rename Fin.castSucc St.Ũ) =
      ∑ d ∈ St.Ũ.support, Q (St.Ũ.coeff d) * HahnSeries.C (∏ i, α i ^ d i) := by
  rw [evalAt_apply, eval₂_rename, eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [map_prod, map_pow]

/-- At a point with the graded data of `y`, the residue of `Ũ` at the constant parameters
`(α, s)` is the reduced denominator at `y` evaluated at `α`. -/
theorem residue_evalAt_constParams (hc : IsAttachedSystem T S) {y : PointClassOver K}
    {Q : K →ₐ[k] Ω} (hQ : Q ∈ pointsOver K) (hg : S.grade (mkPointClassOver ⟨Q, hQ⟩) = S.grade y)
    (α : Fin (M * N) → κ) (s : κ) :
    residue (evalAt Q (constParams α s) (rename Fin.castSucc St.Ũ)) =
      aeval α (St.reducedDenominator hc y) := by
  have hs : SameGraded (representative y) Q := by
    have h := (congrArg S.grade (mkPointClassOver_representative y)).trans hg.symm
    rw [hc.1, hc.1] at h
    exact IsoPoint.gcls_eq_gcls.1 (Subtype.ext_iff.1 h)
  rw [St.evalAt_constParams, St.aeval_reducedDenominator, residue_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine (residue_mul ?_ (absVal_C_le_one _)).trans ?_
  · exact ((mem_pointsOver.1 hQ) _).trans_le (St.absVal_coeff_le_one d)
  rw [residue_C]
  congr 1
  rcases eq_or_ne (St.Ũ.coeff d) 0 with h0 | h0
  · simp [h0]
  exact residue_eq_of_absVal_sub_lt_one ((hs _ h0).trans_le
    (((mem_pointsOver.1 (representative_mem_pointsOver y)) _).trans_le (St.absVal_coeff_le_one d)))

/-- Where the reduced denominator does not vanish, a point with the graded data of `y` is
admissible with the constant parameters. -/
theorem isAdmissibleAt_constParams (hc : IsAttachedSystem T S) {y : PointClassOver K}
    {Q : K →ₐ[k] Ω} (hQ : Q ∈ pointsOver K) (hg : S.grade (mkPointClassOver ⟨Q, hQ⟩) = S.grade y)
    {α : Fin (M * N) → κ} (h : aeval α (St.reducedDenominator hc y) ≠ 0) (s : κ) :
    IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q (constParams α s) where
  isPt := mem_pointsOver.1 hQ
  abs_le i := by
    induction i using Fin.lastCases with
    | last => rw [constParams_last]; exact absVal_C_le_one _
    | cast i => rw [constParams_castSucc]; exact absVal_C_le_one _
  abs_eval := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => h ?_)
    · rw [St.evalAt_constParams]
      refine Valuation.map_sum_le _ fun d _ => ?_
      rw [map_mul]
      exact mul_le_one' (((mem_pointsOver.1 hQ) _).trans_le (St.absVal_coeff_le_one d))
        (absVal_C_le_one _)
    rw [← St.residue_evalAt_constParams hc hQ hg α s]
    exact residue_eq_zero_of_absVal_lt_one hlt

/-! ### The class map -/

open Classical in
/-- The class map at the constants `(α, s)`: the class of the transport at a point of `y` with
the constant parameters, where the reduced denominator does not vanish; `y` elsewhere. -/
noncomputable def classMap (hc : IsAttachedSystem T S) (α : Fin (M * N) → κ) (s : κ)
    (y : PointClassOver K) : PointClassOver K :=
  if h : aeval α (St.reducedDenominator hc y) ≠ 0 then
    if hp : IsPt (St.B.transport (St.isAdmissibleAt_constParams hc (representative_mem_pointsOver y)
      (congrArg S.grade (mkPointClassOver_representative y)) h s)) then mkPointClassOver ⟨_, hp⟩
    else y
  else y

theorem classMap_of_eq_zero (hc : IsAttachedSystem T S) {α : Fin (M * N) → κ} (s : κ)
    {y : PointClassOver K} (h : aeval α (St.reducedDenominator hc y) = 0) :
    St.classMap hc α s y = y := by
  rw [classMap, dite_eq_right (not_not.2 h)]

/-- Where the reduced denominator does not vanish, the class map sends `y` to the class of the
transport at any point of `y`. -/
theorem classMap_eq_mk_transport (hc : IsAttachedSystem T S) (H1 : St.B.SameGradedTransport)
    (H2 : St.B.PointNearTransport) {y : PointClassOver K} {Q : K →ₐ[k] Ω} (hQ : Q ∈ pointsOver K)
    (hy : mkPointClassOver ⟨Q, hQ⟩ = y) {α : Fin (M * N) → κ}
    (h : aeval α (St.reducedDenominator hc y) ≠ 0) (s : κ) :
    St.classMap hc α s y = mkPointClassOver ⟨_, TransportBase.isPt_transport H1
      (St.isAdmissibleAt_constParams hc hQ (congrArg S.grade hy) h s)⟩ := by
  have hr := St.isAdmissibleAt_constParams hc (representative_mem_pointsOver y)
    (congrArg S.grade (mkPointClassOver_representative y)) h s
  rw [classMap, dite_eq_left h, dite_eq_left (TransportBase.isPt_transport H1 hr)]
  obtain ⟨ϑ, hϑ, hn⟩ :=
    mkPointClassOver_eq_iff.1 ((mkPointClassOver_representative y).trans hy.symm)
  exact mkPointClassOver_eq_iff.2 ⟨ϑ, hϑ, H2 hr _ ϑ hn fun i => by simp⟩

end WordTransportBase

end Singularity.Charts.Letter
