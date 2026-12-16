/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.CoeffSeries
import Singularity.Charts.Letter.Spec.WordOnClasses

/-!
# Words at points under a coefficient map

Part G1d of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). A point `Q` whose values have coefficients in a subalgebra `Rs` of `κ` goes, under
an algebra map `φ : Rs → κ`, to the point `mapCoeffsComp Rs φ Q`: apply `φ` to every
coefficient. If the transport commutes with this map, then so does a word of letters at a
point. Nearness of two such points also passes to their images.

## Main definitions

* `mapCoeffsComp`: the coefficient map on points.
* `TransportBase.TransportCoeffs`: the transport commutes with the coefficient map. Part H4
  proves it.

## Main statements

* `WordTransportBase.mapCoeffsComp_wordAtPoint`: the image of the word at the tuple `x` is the
  word at the image tuple.
* `isNear_mapCoeffsComp`: the coefficient map keeps nearness of points whose leading
  coefficients are units.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### The coefficient map on points -/

/-- The point `Q`, whose values have coefficients in `Rs`, with `φ` applied to every
coefficient. -/
noncomputable def mapCoeffsComp (Rs : Subalgebra k κ) (φ : Rs →ₐ[k] κ) (Q : K →ₐ[k] Ω)
    (hQ : ∀ f, Q f ∈ seriesWithCoeffsIn Rs) : K →ₐ[k] Ω :=
  (mapCoeffsOf Rs φ).comp (Q.codRestrict _ hQ)

@[simp]
theorem mapCoeffsComp_apply (Rs : Subalgebra k κ) (φ : Rs →ₐ[k] κ) (Q : K →ₐ[k] Ω)
    (hQ : ∀ f, Q f ∈ seriesWithCoeffsIn Rs) (f : K) :
    mapCoeffsComp Rs φ Q hQ f = mapCoeffsOf Rs φ ⟨Q f, hQ f⟩ :=
  rfl

theorem coeff_mapCoeffsComp {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} {Q : K →ₐ[k] Ω}
    (hQ : ∀ f, Q f ∈ seriesWithCoeffsIn Rs) (f : K) (γ : ℝ) :
    (mapCoeffsComp Rs φ Q hQ f).coeff γ =
      φ ⟨(Q f).coeff γ, mem_seriesWithCoeffsIn.1 (hQ f) γ⟩ :=
  rfl

/-- A coefficient map that fixes every coefficient of `Q` fixes `Q`. -/
theorem mapCoeffsComp_eq_self {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} {Q : K →ₐ[k] Ω}
    (hQ : ∀ f, Q f ∈ seriesWithCoeffsIn Rs)
    (h : ∀ f γ, φ ⟨(Q f).coeff γ, mem_seriesWithCoeffsIn.1 (hQ f) γ⟩ = (Q f).coeff γ) :
    mapCoeffsComp Rs φ Q hQ = Q :=
  AlgHom.ext fun f => HahnSeries.ext (funext (h f))

/-- Nearness of points passes through the coefficient map, when the first point has unit
leading coefficients. -/
theorem isNear_mapCoeffsComp {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} {Q₁ Q₂ : K →ₐ[k] Ω}
    (h₁ : ∀ f, Q₁ f ∈ seriesWithCoeffsIn Rs) (h₂ : ∀ f, Q₂ f ∈ seriesWithCoeffsIn Rs)
    (hu : ∀ f, f ≠ 0 → ∃ e : Rs, (e : κ) * (Q₁ f).leadingCoeff = 1)
    (h : IsNear K (Q₁ : K →+* Ω) (Q₂ : K →+* Ω)) :
    IsNear K (mapCoeffsComp Rs φ Q₁ h₁ : K →+* Ω) (mapCoeffsComp Rs φ Q₂ h₂ : K →+* Ω) := by
  obtain ⟨ϑ, hϑ, hn⟩ := h
  refine ⟨ϑ, hϑ, fun f => ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨e, he⟩ := hu f hf
  have hunit : IsUnit (leadingCoeffOf Rs ⟨Q₁ f, h₁ f⟩) :=
    IsUnit.of_mul_eq_one_right e (Subtype.ext (by
      rw [MulMemClass.coe_mul, coe_leadingCoeffOf, OneMemClass.coe_one]
      exact he))
  calc absVal ((mapCoeffsComp Rs φ Q₂ h₂ : K →+* Ω) f - (mapCoeffsComp Rs φ Q₁ h₁ : K →+* Ω) f)
      = absVal (mapCoeffsOf Rs φ ⟨Q₂ f, h₂ f⟩ - mapCoeffsOf Rs φ ⟨Q₁ f, h₁ f⟩) := rfl
    _ ≤ absVal (Q₂ f - Q₁ f) := absVal_mapCoeffsOf_sub_le _ _
    _ ≤ ϑ * absVal (Q₁ f) := hn f
    _ = ϑ * absVal (mapCoeffsOf Rs φ ⟨Q₁ f, h₁ f⟩) :=
      congrArg (ϑ * ·) (absVal_mapCoeffsOf_eq _ hunit).symm

/-! ### The transport and the coefficient map -/

namespace TransportBase

variable {m : ℕ} {U : MvPolynomial (Fin m) K} (B : TransportBase K U)

/-- At an admissible `(Q, c)` with coefficients in `Rs`, unit leading coefficients and a unit
constant term of `U(Q, c)`, the transport has coefficients in `Rs` and unit leading
coefficients, and `φ` applied to it is the transport at the image pair
(`TransportBase.transportCoeffs` of part H4). -/
def TransportCoeffs (Rs : Subalgebra k κ) (φ : Rs →ₐ[k] κ) : Prop :=
  ∀ (Q : K →ₐ[k] Ω) (c : Fin m → Ω) (hQ : ∀ f, Q f ∈ seriesWithCoeffsIn Rs)
    (hc : ∀ i, c i ∈ seriesWithCoeffsIn Rs) (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U (mapCoeffsComp Rs φ Q hQ) (fun i => mapCoeffsOf Rs φ ⟨c i, hc i⟩)),
    (∀ f, f ≠ 0 → ∃ e : Rs, (e : κ) * (Q f).leadingCoeff = 1) →
    (∃ e : Rs, (e : κ) * (evalAt Q c U).coeff 0 = 1) →
    ∃ hm : ∀ f, B.transport h f ∈ seriesWithCoeffsIn Rs,
      (∀ f, f ≠ 0 → ∃ e : Rs, (e : κ) * (B.transport h f).leadingCoeff = 1) ∧
      mapCoeffsComp Rs φ (B.transport h) hm = B.transport h'

end TransportBase

/-! ### Words at points -/

variable {I : Type*} {N n M : ℕ} {E : I → IntermediateField k (HahnSeries ℝ κ)}
  {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

namespace WordTransportBase

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {sh : Words.Shape I M}
  (St : WordTransportBase S R sh)

private theorem grade_mk_wordAtPoint (hc : IsAttachedSystem T S)
    (H1 : St.B.SameGradedTransport) {ι : Type*} (Λ : List (ParameterLetter ι (M * N)))
    (x : ι → κ) {P : K →ₐ[k] Ω} (hP : P ∈ pointsOver K) :
    S.grade (mkPointClassOver ⟨St.wordAtPoint Λ x P, St.wordAtPoint_mem_pointsOver H1 Λ x hP⟩) =
      S.grade (mkPointClassOver ⟨P, hP⟩) := by
  have key : ∀ {Q : K →ₐ[k] Ω} (hQ : Q ∈ pointsOver K), SameGraded P Q →
      S.grade (mkPointClassOver ⟨P, hP⟩) = S.grade (mkPointClassOver ⟨Q, hQ⟩) := by
    intro Q hQ h
    rw [hc.1, hc.1]
    exact Subtype.ext (IsoPoint.gcls_eq_gcls.2 h)
  exact (key _ (St.sameGraded_wordAtPoint H1 Λ x P)).symm

/-- The coefficient map carries the word at the tuple `x` at a point fixed by it to the word at
the image tuple `x'`, where the letters' denominators are units of `Rs` at `x` and do not
vanish at `x'`. -/
theorem mapCoeffsComp_wordAtPoint (hc : IsAttachedSystem T S) (H1 : St.B.SameGradedTransport)
    {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} (H4 : St.B.TransportCoeffs Rs φ) {ι : Type*}
    (Λ : List (ParameterLetter ι (M * N))) {x x' : ι → κ} (hx : ∀ i, x i ∈ Rs)
    (hx' : ∀ i, φ ⟨x i, hx i⟩ = x' i) {y : PointClassOver K} {P : K →ₐ[k] Ω}
    (hP : P ∈ pointsOver K) (hy : mkPointClassOver ⟨P, hP⟩ = y)
    (hPR : ∀ f, P f ∈ seriesWithCoeffsIn Rs)
    (hPu : ∀ f, f ≠ 0 → ∃ e : Rs, (e : κ) * (P f).leadingCoeff = 1)
    (hPφ : mapCoeffsComp Rs φ P hPR = P)
    (hu : ∀ l ∈ Λ, ∃ e : Rs, (e : κ) * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1)
    (hu' : ∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) :
    ∃ hm : ∀ f, St.wordAtPoint Λ x P f ∈ seriesWithCoeffsIn Rs,
      (∀ f, f ≠ 0 → ∃ e : Rs, (e : κ) * (St.wordAtPoint Λ x P f).leadingCoeff = 1) ∧
      mapCoeffsComp Rs φ (St.wordAtPoint Λ x P) hm = St.wordAtPoint Λ x' P := by
  subst hy
  induction Λ with
  | nil => exact ⟨hPR, hPu, hPφ⟩
  | cons l Λ ih =>
    obtain ⟨hm, hun, heq⟩ := ih (fun l' hl' => hu l' (List.mem_cons.2 (Or.inr hl')))
      (fun l' hl' => hu' l' (List.mem_cons.2 (Or.inr hl')))
    obtain ⟨e, he⟩ := hu l (List.mem_cons.2 (Or.inl rfl))
    have hW := St.wordAtPoint_mem_pointsOver H1 Λ x hP
    have hg := St.grade_mk_wordAtPoint hc H1 Λ x hP
    have h := St.isAdmissibleAt_constParams hc hW hg (right_ne_zero_of_mul_eq_one he)
      (aeval x l.2)
    have h'0 := St.isAdmissibleAt_constParams hc (St.wordAtPoint_mem_pointsOver H1 Λ x' hP)
      (St.grade_mk_wordAtPoint hc H1 Λ x' hP) (hu' l (List.mem_cons.2 (Or.inl rfl)))
      (aeval x' l.2)
    -- The last constant `aeval x l.2` lies in `Rs` and goes to `aeval x' l.2`.
    let xs : ι → Rs := fun i => ⟨x i, hx i⟩
    have hxs : ((aeval xs l.2 : Rs) : κ) = aeval x l.2 :=
      comp_aeval_apply xs Rs.val.toRingHom.toIntAlgHom l.2
    have hs : aeval x l.2 ∈ Rs := by
      rw [← hxs]
      exact (aeval xs l.2).2
    have hs' : φ ⟨aeval x l.2, hs⟩ = aeval x' l.2 := by
      rw [show (⟨aeval x l.2, hs⟩ : Rs) = aeval xs l.2 from Subtype.ext hxs.symm]
      exact (comp_aeval_apply xs φ.toRingHom.toIntAlgHom l.2).trans
        (congrArg (fun z => aeval z l.2) (funext hx'))
    have key : ∀ {a : κ} (ha : a ∈ Rs) (z : Ω) (hz : z ∈ seriesWithCoeffsIn Rs),
        z = HahnSeries.C a → mapCoeffsOf Rs φ ⟨z, hz⟩ = HahnSeries.C (φ ⟨a, ha⟩) := by
      rintro a ha _ _ rfl
      exact mapCoeffsOf_C ha
    have hcs : ∀ i, constParams (x ∘ l.1) (aeval x l.2) i ∈ seriesWithCoeffsIn Rs := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [constParams_last]
        exact seriesWithCoeffsIn.C_mem hs
      | cast i =>
        rw [constParams_castSucc]
        exact seriesWithCoeffsIn.C_mem (hx _)
    have himg : (fun i => mapCoeffsOf Rs φ ⟨constParams (x ∘ l.1) (aeval x l.2) i, hcs i⟩) =
        constParams (x' ∘ l.1) (aeval x' l.2) := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        rw [key hs _ _ (constParams_last (x ∘ l.1) (aeval x l.2)), hs', constParams_last]
      | cast i =>
        rw [key (hx (l.1 i)) _ _ (constParams_castSucc (x ∘ l.1) (aeval x l.2) i), hx',
          constParams_castSucc, Function.comp_apply]
    have h' : IsAdmissibleAt (rename Fin.castSucc St.Ũ) (mapCoeffsComp Rs φ _ hm)
        (fun i => mapCoeffsOf Rs φ ⟨constParams (x ∘ l.1) (aeval x l.2) i, hcs i⟩) := by
      rw [heq, himg]
      exact h'0
    have hR4 : ∃ e : Rs, (e : κ) * (evalAt (St.wordAtPoint Λ x P)
        (constParams (x ∘ l.1) (aeval x l.2)) (rename Fin.castSucc St.Ũ)).coeff 0 = 1 := by
      refine ⟨e, ?_⟩
      rw [← St.residue_evalAt_constParams hc hW hg (x ∘ l.1) (aeval x l.2)] at he
      exact he
    obtain ⟨hm₁, hun₁, heq₁⟩ := H4 _ _ hm hcs h h' hun hR4
    have hcongr : ∀ {Q Q' : K →ₐ[k] Ω} {c c' : Fin (M * N + 1) → Ω}
        (h₁ : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q c)
        (h₂ : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q' c'),
        Q = Q' → c = c' → St.B.transport h₁ = St.B.transport h₂ := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    rw [wordAtPoint_cons, wordAtPoint_cons, St.applyAtPoint_of_isAdmissibleAt h,
      St.applyAtPoint_of_isAdmissibleAt h'0]
    exact ⟨hm₁, hun₁, heq₁.trans (hcongr h' h'0 heq himg)⟩

end WordTransportBase

end Singularity.Charts.Letter
