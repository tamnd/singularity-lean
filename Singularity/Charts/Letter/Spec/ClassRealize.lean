/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.IntegerLetter
import Singularity.Charts.Letter.Spec.ClassMap
import Singularity.Charts.Letter.Spec.ClassPerm
import Singularity.Charts.Letter.Spec.Interface
import Singularity.Charts.Letter.Spec.TransportFacts
import Singularity.Charts.Letter.Spec.WordOnClasses

/-!
# Realizing a word from the setup

Part G3e of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `St` be a word transport base with an integral form `U₀` of its denominator,
and `B'` a second base with the same Gauss point whose transport inverts that of `St.B`. At
constants `α` of norm at most `1` in `k(ω)` where the reduced denominator does not vanish, the
letters given by the transports of `St.B` and `B'` at the parameters `(P α, s)` realize the class
map element pointwise.

## Main results

* `WordTransportBase.absVal_eval_eq_one_of_aeval_ne_zero`: if the reduced denominator at the
  class of `P₀` does not vanish at the residues of `P₀ α`, then `|U₀(α)| = 1`.
* `absVal_snoc_sub_constParams_lt_one`: the parameters `(Q α, t)` are within
  distance less than `1` of the constant parameters of their residues.
* `WordTransportBase.wordAtAdjoinConstantsPointwise_of_setup`: the realization.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See NOTICE.md.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : Words.Shape I M}
  (hc : IsAttachedSystem T S) (St : WordTransportBase S R sh)

local notation "Ω" => HahnSeries ℝ κ

/-! ### The fixing property -/

namespace TransportBase

variable {m : ℕ} {U : MvPolynomial (Fin m) K} (B : TransportBase K U)

/-- The transport agrees with its point wherever `W₀` agrees with `P₀`: such an `f` is a
numerator, since `P₀ f` is the value of the constant `f` at `(P₀, c₀)`. -/
theorem transport_apply_of_W₀_eq {Q : K →ₐ[k] Ω} {c : Fin m → Ω} (h : IsAdmissibleAt U Q c)
    {f : K} (hf : B.W₀ f = B.P₀ f) : B.transport h f = Q f := by
  have hm : f ∈ B.numerators := by
    change B.W₀ f ∈ Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range
    rw [hf]
    refine Polydisc.subset_valuedClosure _
      ⟨algebraMap (MvPolynomial (Fin m) K) (Localization.Away U) (C f), ?_⟩
    rw [awayEval_algebraMap, evalAt_apply, eval₂_C]
    rfl
  have e := (B.transport_spec h).absVal_sub_le hm
  rw [hf, sub_self, map_zero] at e
  exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm e zero_le))

end TransportBase

/-! ### The parameters `(Q α, t)` -/

private theorem absVal_snoc_le_one {n : ℕ} {Q : K →ₐ[k] Ω} (hQ : IsPt Q) {α : Fin n → K}
    (hα : ∀ i, absVal ((α i : K) : Ω) ≤ 1) {t : Ω} (ht : absVal t ≤ 1) (i : Fin (n + 1)) :
    absVal (Fin.snoc (α := fun _ => Ω) (fun i => Q (α i)) t i) ≤ 1 := by
  induction i using Fin.lastCases with
  | last => simpa using ht
  | cast i => simpa using (hQ _).trans_le (hα i)

/-- The parameters `(Q α, t)` are within distance less than `1` of the constant parameters of
their residues. -/
theorem absVal_snoc_sub_constParams_lt_one {n : ℕ} {Q : K →ₐ[k] Ω} (hQ : IsPt Q)
    {α : Fin n → K} (hα : ∀ i, absVal ((α i : K) : Ω) ≤ 1) {t : Ω} (ht : absVal t ≤ 1)
    (i : Fin (n + 1)) :
    absVal (Fin.snoc (α := fun _ => Ω) (fun i => Q (α i)) t i -
      constParams (fun i => (Q (α i)).coeff 0) (t.coeff 0) i) < 1 := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, constParams_last]
    exact absVal_sub_C_residue_lt_one ht
  | cast i =>
    rw [Fin.snoc_castSucc, constParams_castSucc]
    exact absVal_sub_C_residue_lt_one ((hQ _).trans_le (hα i))

private theorem exists_snoc_sub_constParams_le {n : ℕ} {Q : K →ₐ[k] Ω} (hQ : IsPt Q)
    {α : Fin n → K} (hα : ∀ i, absVal ((α i : K) : Ω) ≤ 1) {t : Ω} (ht : absVal t ≤ 1) :
    ∃ ϑ : ℝ≥0, ϑ < 1 ∧ ∀ i, absVal (Fin.snoc (α := fun _ => Ω) (fun i => Q (α i)) t i -
      constParams (fun i => (Q (α i)).coeff 0) (t.coeff 0) i) ≤ ϑ :=
  let d i := absVal (Fin.snoc (α := fun _ => Ω) (fun i => Q (α i)) t i -
    constParams (fun i => (Q (α i)).coeff 0) (t.coeff 0) i)
  ⟨Finset.univ.sup d,
    (Finset.sup_lt_iff zero_lt_one).2 fun i _ => absVal_snoc_sub_constParams_lt_one hQ hα ht i,
    fun i => Finset.le_sup (f := d) (Finset.mem_univ i)⟩

namespace WordTransportBase

/-- If the reduced denominator at the class of `P₀` does not vanish at the residues of `P₀ α`,
then `|U₀(α)| = 1`: the residue of `P₀ (U₀(α))` is that value. -/
theorem absVal_eval_eq_one_of_aeval_ne_zero {U₀ : MvPolynomial (Fin (M * N)) (unitBall K)}
    (hU : St.Ũ = map (unitBall K).subtype U₀) {α : Fin (M * N) → unitBall K}
    (hres : aeval (fun i => (St.B.P₀ (α i : K)).coeff 0)
      (St.reducedDenominator hc (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩)) ≠ 0) :
    absVal (((eval α U₀ : unitBall K) : K) : Ω) = 1 := by
  have hP₀ : IsPt St.B.P₀ := mem_pointsOver.1 St.hP₀
  have hα : ∀ i, absVal (((α i : unitBall K) : K) : Ω) ≤ 1 := fun i => (α i).2
  obtain ⟨ϑ, hϑ, hb⟩ := exists_snoc_sub_constParams_le hP₀ hα (t := 0) (by simp)
  have hlt := (absVal_evalAt_sub_le hP₀ (Q' := St.B.P₀) (fun f => by simp)
    (St.isAdmissibleAt_constParams hc St.hP₀ rfl hres _).abs_le
    (absVal_snoc_le_one hP₀ hα (by simp)) hb St.B.absVal_coeff_le_one).trans_lt
    (by simpa using hϑ)
  have e := St.residue_evalAt_constParams hc St.hP₀ rfl
    (fun i => (St.B.P₀ (α i : K)).coeff 0) ((0 : Ω).coeff 0)
  have e2 := evalAt_snoc_rename_castSucc U₀ α St.B.P₀ 0
  rw [← hU] at e2
  rw [← Monomialization.residue_eq_of_absVal_sub_lt_one hlt, e2] at e
  refine le_antisymm (eval α U₀).2 (not_lt.1 fun h => hres ?_)
  rw [← e]
  exact Monomialization.residue_eq_zero_of_absVal_lt_one ((hP₀ _).trans_lt h)

/-! ### The realization -/

/-- From the setup of `ExistsSetupWithHenselianInverse` and the letters of
`ExistsLetterOfBaseAtIntegerConstants`, the class map element is realized at adjoined
constants. -/
theorem wordAtAdjoinConstantsPointwise_of_setup
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (hL : ∀ (U₀ : MvPolynomial (Fin (M * N)) (unitBall K))
      (B : TransportBase K (rename Fin.castSucc (map (unitBall K).subtype U₀))) (A : Finset K),
      IsUnitBallGenerating K A →
      (∀ f ∈ A, IsHenselValue (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f)) →
      ∀ α : Fin (M * N) → unitBall K, absVal (((eval α U₀ : unitBall K) : K) : Ω) = 1 →
      ∃ ℓ : HenselianPointAction K 1, ∀ P (s : Fin 1 → Ω)
        (h : IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P
          (Fin.snoc (α := fun _ => Ω) (fun i => P (α i : K)) (s 0))), ℓ.act P s = B.transport h)
    (U₀ : MvPolynomial (Fin (M * N)) (unitBall K)) (hU : St.Ũ = map (unitBall K).subtype U₀)
    (B' : TransportBase K (rename Fin.castSucc St.Ũ)) (A : Finset K)
    (hP : B'.P₀ = St.B.P₀) (hc₀' : B'.c₀ = St.B.c₀) (hA : IsUnitBallGenerating K A)
    (hHA : ∀ f ∈ A, IsHenselValue (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
      IsHenselValue (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f))
    (hinv : ∀ Q c (h : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q c),
      (∀ h', B'.transport (Q := St.B.transport h) (c := c) h' = Q) ∧
      ∀ h', St.B.transport (Q := B'.transport h) (c := c) h' = Q)
    (hfix : ∀ f : K, IsSemiInvariant T f → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
      St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f)
    (ω : K) (hω : IsSemiInvariant T ω) (hωfix : (T i₀).Φ ((T i₀).ι ω) = (T i₀).ι ω) :
    WordAtAdjoinConstantsPointwise T i₀ S M (St.reducedDenominator hc)
      (St.classMapElement hc hinf hsh hG hW) ω := by
  have hsg := St.B.sameGradedTransport
  intro α hαω hα1 hres
  let α' : Fin (M * N) → unitBall K := fun i => ⟨α i, hα1 i⟩
  have h1 := St.absVal_eval_eq_one_of_aeval_ne_zero hc hU (α := α') (hres _ St.hP₀)
  -- The class clause, before `St` is taken apart.
  have hcls : ∀ P (hPt : P ∈ pointsOver K) (s : Ω), absVal s ≤ 1 →
      ∀ hA : IsAdmissibleAt (rename Fin.castSucc St.Ũ) P
        (Fin.snoc (α := fun _ => Ω) (fun i => P (α i)) s),
      ((St.classMapElement hc hinf hsh hG hW (mkPointClassOver ⟨P, hPt⟩)
        (fun i => (P (α i)).coeff 0) (s.coeff 0)).1 ⟨mkPointClassOver ⟨P, hPt⟩, rfl⟩).1 =
        mkPointClassOver ⟨St.B.transport hA, TransportBase.isPt_transport hsg hA⟩ := by
    intro P hPt s hs hA
    refine (St.classMapElement_apply hc hinf hsh hG hW _ _ _ _).trans ?_
    rw [St.classMap_eq_mk_transport hc hsg St.B.pointNearTransport hPt rfl (hres P hPt)]
    obtain ⟨ϑ, hϑ, hb⟩ := exists_snoc_sub_constParams_le (mem_pointsOver.1 hPt) hα1 hs
    exact mkPointClassOver_eq_iff.2
      ⟨ϑ, hϑ, St.B.pointNearTransport _ hA ϑ (fun f => by simp) hb⟩
  -- `k(ω)` is fixed where `ω` is (`IntermediateField.adjoin_algHom_ext`).
  have hext : ∀ φ ψ : K →ₐ[k] Ω, φ ω = ψ ω → ∀ i, φ (α i) = ψ (α i) := by
    intro φ ψ h i
    have e : φ.comp (IntermediateField.adjoin k ({ω} : Set K)).val =
        ψ.comp (IntermediateField.adjoin k ({ω} : Set K)).val :=
      IntermediateField.adjoin_algHom_ext k fun x hx => by
        obtain rfl := Set.mem_singleton_iff.1 hx
        exact h
    exact DFunLike.congr_fun e ⟨α i, hαω i⟩
  have tr : ∀ {B : TransportBase K (rename Fin.castSucc St.Ũ)} {Q c c'}
      (h : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q c)
      (h' : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q c'), c = c' →
      B.transport h = B.transport h' := by
    rintro B Q c c' h h' rfl
    rfl
  have hω₀ := hfix ω hω hωfix
  obtain ⟨Ũ, B, _, _, _, _, _, _, _⟩ := St
  subst hU
  have hadmP : ∀ P, IsPt P → ∀ s : Fin 1 → Ω, (∀ i, absVal (s i) ≤ 1) →
      IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P
        (Fin.snoc (α := fun _ => Ω) (fun i => P (α' i : K)) (s 0)) := fun P hP s hs =>
    isAdmissibleAt_snoc h1 hP (hs 0)
  obtain ⟨ℓ, hℓ⟩ := hL U₀ B A hA (fun f hf => (hHA f hf).1) α' h1
  obtain ⟨ℓi, hℓi⟩ := hL U₀ B' A hA (fun f hf => by rw [hP, hc₀']; exact (hHA f hf).2) α' h1
  refine ⟨ℓ, ℓi, fun P s hPt hs => ?_, fun P s hPt hs => ?_, fun P s hPt hs => ⟨?_, ?_⟩,
    fun P hPt s hs => ?_, fun f hf hff P hPt s hs => ?_⟩
  · rw [hℓ P s (hadmP P hPt s hs)]
    exact hsg _
  · rw [hℓi P s (hadmP P hPt s hs)]
    exact B'.sameGradedTransport _
  · have hA0 := hadmP P hPt s hs
    have hQ : ∀ i, B.transport hA0 (α' i : K) = P (α' i : K) := fun i =>
      B.transport_apply_of_W₀_eq hA0 (hext _ _ hω₀.1 i)
    rw [hℓ P s hA0, hℓi _ s (hadmP _ (TransportBase.isPt_transport hsg hA0) s hs)]
    refine (tr _ (B.isAdmissible_transport hA0) ?_).trans ((hinv P _ hA0).1 _)
    simp only [hQ]
  · have hA0 := hadmP P hPt s hs
    have hQ : ∀ i, B'.transport hA0 (α' i : K) = P (α' i : K) := fun i =>
      B'.transport_apply_of_W₀_eq hA0 (by rw [hP]; exact hext _ _ hω₀.2 i)
    rw [hℓi P s hA0,
      hℓ _ s (hadmP _ (TransportBase.isPt_transport B'.sameGradedTransport hA0) s hs)]
    refine (tr _ (B'.isAdmissible_transport hA0) ?_).trans ((hinv P _ hA0).2 _)
    simp only [hQ]
  · have hs' : ∀ i, absVal ((![s] : Fin 1 → Ω) i) ≤ 1 := Fin.forall_fin_one.2 (by simpa using hs)
    have hA0 := hadmP P hPt ![s] hs'
    rw [hℓ P ![s] hA0]
    exact ⟨_, hcls P hPt s hs hA0⟩
  · have hA0 := hadmP P hPt s hs
    rw [hℓ P s hA0, hℓi P s hA0]
    exact ⟨B.transport_apply_of_W₀_eq hA0 (hfix f hf hff).1,
      B'.transport_apply_of_W₀_eq hA0 (by rw [hP]; exact (hfix f hf hff).2)⟩

end WordTransportBase

end Singularity.Charts.Letter
