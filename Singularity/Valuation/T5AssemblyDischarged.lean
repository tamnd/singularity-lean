/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Assembly
import Singularity.Valuation.T5Perturb
import Singularity.Valuation.T9Assembly
import Singularity.Valuation.T4CompletionPrinciple

/-!
# The assembly of Target T5 with the proved hypotheses removed

This file is a step to Target T5 of the milestone HR3 (milestone S13, issue #678). The file `Singularity/Valuation/T5Assembly.lean` proves Part T5-R and the statement T5-HR from named hypotheses of type `Prop`. Some of these hypotheses are now proved in Lean. This file removes them from the hypotheses of the main theorems.

1. **Target T9.** `Singularity.T9Assembly.propertyMPseudoLimitStep_holds` proves `Singularity.PropertyMPseudoLimitStep`.
2. **Proposition 3.45.10.** `Singularity.T4CompletionPrinciple.purelyTranscendentalStep_holds` proves `Singularity.T4Assembly.PurelyTranscendentalStep p` for each `p`.
3. **Theorem P.** The file `Singularity/Valuation/T5Perturb.lean` proves its form of Theorem P (`Singularity.T5Perturb.DescentByPerturbation`) from the named statement `Singularity.T5Perturb.PerturbationSeparable`. This file proves that this form gives the form `Singularity.T5Assembly.DescentByPerturbation p` of the assembly (`descentByPerturbation_of_t5Perturb`). So `T5Perturb.PerturbationSeparable` gives the hypothesis `T5Assembly.DescentByPerturbation p` (`descentByPerturbation_of_perturbationSeparable`).

The two forms of Theorem P differ only in the presentation of the fields. In `T5Assembly`, `F` is a type with an embedding `ι : F → Ω`, and `B` is an intermediate field of `F/k`. In `T5Perturb`, `F` and `B` are intermediate fields of `Ω/k`. The bridge uses the field `ι F` and the field `ι B`. The `k`-isomorphism `F ≃ ι F` keeps the valuation, so it keeps the function field, the rank one, the algebraic extension `Ω` and the property M (Lemma P5, `Singularity.T5Perturb.hasPropertyM_of_algEquiv`). The field `B(η)` over `B` and the field `B ⊔ k(η)` over `k` have the same elements, and they have the same henselization in `Ω`. So there is no gap between the two forms.

Theorem 3.47.2 (`Singularity.T4Assembly.RationalFieldM`) is not proved on the main branch. `Singularity.T4RationalField.rationalFieldM_of_propertyM` proves it from the property M of Target T1. So it stays a hypothesis.

## Main definitions

* `T5DescentOpenHypotheses`: Theorem 3.47.2, the exchange of the levels, `T5Perturb.PerturbationSeparable` and Corollaries P' and P''.
* `T5OpenHypotheses`: the hypotheses of `T5DescentOpenHypotheses`, the approximate Frobenius grading and the purely inseparable step. It has no false statement: the false statements `Singularity.T5Assembly.SecondLevelExchange` and `Singularity.T5Assembly.AlgebraicTypeTermination` (handbook Theorem 9.71.8) are explicit hypotheses of the vacuous theorems. The bundle with the live forms is `Singularity.T5FrobeniusGrading.T5OpenHypotheses`.

## Main results

* `descentByPerturbation_of_t5Perturb`: `T5Perturb.DescentByPerturbation` gives `T5Assembly.DescentByPerturbation p`.
* `descentByPerturbation_of_perturbationSeparable`: `T5Perturb.PerturbationSeparable` gives `T5Assembly.DescentByPerturbation p`.
* `T5DescentOpenHypotheses.toT5DescentHypotheses` and `T5OpenHypotheses.toT5Hypotheses`: the reduced hypotheses give the hypotheses of `T5Assembly`.
* `hasPropertyM_of_not_hasFiniteDistance`: the case `λ₁ = ∞` from the exchange of the levels and Theorem 3.47.2 only.
* `propertyMSecondLevelTranscendental_of_rationalFieldM`: Theorem 3.47.2 gives `Singularity.PropertyMSecondLevelTranscendental p`.
* `propertyMSecondLevelAlgebraic_of_hypotheses`, `propertyMSecondLevel_of_hypotheses`, `henselianRationalSecondLevel_of_hypotheses` and `hasPropertyM_of_oneStepCase`: the main theorems of `T5Assembly` from the reduced hypotheses. The first three take a false statement as a hypothesis, so they are vacuous.

## What is not proved

* The hypotheses of `T5OpenHypotheses` are not proved here. So Target T5 is not proved here.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField

namespace Singularity

namespace T5AssemblyDischarged

universe u

/-! ### Theorem P -/

section Descent

variable {p : ℕ}

/-- **The bridge for Theorem P** (box E7 of the plan). The form `Singularity.T5Perturb.DescentByPerturbation` of Theorem P, with `F` and `B` as intermediate fields of `Ω/k`, gives the form `Singularity.T5Assembly.DescentByPerturbation p`, with `F` as a type and `B` as an intermediate field of `F/k`. The proof applies the first form to the fields `ι F` and `ι B`, with the embedding `ι : F → Ω`. The `k`-isomorphism `F ≃ ι F` keeps the valuation, so Lemma P5 moves the property M between `F` and `ι F`. The field `ι B ⊔ k(η)` is the field `(ι B)(η)` (`IntermediateField.restrictScalars_adjoin_eq_sup`), and its henselization over `k` is in its henselization over `ι B`. -/
theorem descentByPerturbation_of_t5Perturb (h : T5Perturb.DescentByPerturbation.{u}) :
    T5Assembly.DescentByPerturbation.{u} p := by
  intro _ k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW _ hV hFF B η hηN _ hle hdist hM
  set ι := IsScalarTower.toAlgHom k F Ω
  set F' : IntermediateField k Ω := ι.fieldRange
  set B' : IntermediateField k Ω := B.map ι
  let e : F ≃ₐ[k] F' := AlgEquiv.ofInjectiveField ι
  have hmem : ∀ x : F, e x ∈ W.comap (algebraMap F' Ω) ↔ x ∈ V := fun x => by
    rw [← hW]
    exact Iff.rfl
  -- `ι F` is a function field over `k`
  have hFF' : IsFunctionField k F' := by
    classical
    obtain ⟨S, hS⟩ := hFF
    refine ⟨S.image e, eq_top_iff.2 fun y _ => ?_⟩
    have hy : e.symm y ∈ adjoin k (S : Set F) := by
      rw [hS]
      exact IntermediateField.mem_top
    have hy' : y ∈ (adjoin k (S : Set F)).map (e : F →ₐ[k] F') :=
      (IntermediateField.mem_map (f := (e : F →ₐ[k] F')) _).2 ⟨_, hy, e.apply_symm_apply y⟩
    rw [IntermediateField.adjoin_map] at hy'
    simpa [Finset.coe_image] using hy'
  -- the valuation ring of `ι F` has dimension one
  have hrank : ringKrullDim (W.comap (algebraMap F' Ω)) = 1 := by
    let φ : V ≃+* W.comap (algebraMap F' Ω) :=
      { toFun := fun x => ⟨e x, (hmem x).2 x.2⟩
        invFun := fun y => ⟨e.symm y, by rw [← hmem, AlgEquiv.apply_symm_apply]; exact y.2⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
        map_mul' := fun x y => Subtype.ext (map_mul e (x : F) (y : F))
        map_add' := fun x y => Subtype.ext (map_add e (x : F) (y : F)) }
    rw [← ringKrullDim_eq_of_ringEquiv φ, hV]
  -- `Ω` is algebraic over `ι F`
  have halg : Algebra.IsAlgebraic F' Ω :=
    Algebra.IsAlgebraic.ringHom_of_comp_eq (e.toRingEquiv : F →+* F') (RingHom.id Ω)
      (e.toRingEquiv : F →+* F').injective (fun z => ⟨z, rfl⟩) (RingHom.ext fun _ => rfl)
  have hBF : B' ≤ F' := fun z hz => by
    obtain ⟨b, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
    exact AlgHom.mem_fieldRange.2 ⟨b, rfl⟩
  -- the field `ι B ⊔ k(η)` is the field `(ι B)(η)`
  have hsup : (B'⟮η⟯).restrictScalars k = B' ⊔ adjoin k {η} :=
    IntermediateField.restrictScalars_adjoin_eq_sup k B' {η}
  have hmem2 : ∀ z : Ω, z ∈ B'⟮η⟯ ↔ z ∈ B' ⊔ adjoin k {η} := fun z => by
    rw [← hsup]
    exact Iff.rfl
  -- `F ⊆ (ι B)(η)^h`
  have hFL : ∀ x ∈ F', x ∈ henselization W.valuation B'⟮η⟯ := by
    have hH := isHenselizationIn_henselization W.valuation B'⟮η⟯
    have hle' : henselization W.valuation (B' ⊔ adjoin k {η}) ≤
        (henselization W.valuation B'⟮η⟯).restrictScalars k := by
      refine (isHenselizationIn_henselization W.valuation (B' ⊔ adjoin k {η})).le_of_isHenselianIn
        ((henselization W.valuation B'⟮η⟯).restrictScalars k) hH.isHenselianIn ?_
      intro z hz
      exact hH.le ((hmem2 z).2 hz)
    exact fun x hx => hle' (hle hx)
  -- the property M of `(ι B)(η)`
  let e₂ : ↥(B' ⊔ adjoin k {η}) ≃ₐ[k] ↥(B'⟮η⟯) :=
    { toFun := fun x => ⟨x, (hmem2 x).2 x.2⟩
      invFun := fun x => ⟨x, (hmem2 x).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hM' : HasPropertyM k (W.comap (algebraMap B'⟮η⟯ Ω)) :=
    T5Perturb.hasPropertyM_of_algEquiv (V := W.comap (algebraMap ↥(B' ⊔ adjoin k {η}) Ω)) e₂
      (fun _ => Iff.rfl) hM
  have hMF := h k Ω W F' B' hFF' hrank halg hBF η hηN hFL hdist hM'
  refine T5Perturb.hasPropertyM_of_algEquiv (V := W.comap (algebraMap F' Ω)) e.symm
    (fun y => ?_) hMF
  rw [← hmem, AlgEquiv.apply_symm_apply]

/-- **Theorem P from the separability** (box E7 of the plan). The named statement `Singularity.T5Perturb.PerturbationSeparable` (Step 2 of the proof of Lemma P4) gives `Singularity.T5Assembly.DescentByPerturbation p`. -/
theorem descentByPerturbation_of_perturbationSeparable (h : T5Perturb.PerturbationSeparable.{u}) :
    T5Assembly.DescentByPerturbation.{u} p :=
  descentByPerturbation_of_t5Perturb (T5Perturb.descentByPerturbation_of_perturbationSeparable h)

end Descent

/-! ### The reduced hypotheses -/

section Hypotheses

/-- **The open hypotheses of the descent.** Theorem 3.47.2, the exchange of the levels, the separability of Step 2 of the proof of Lemma P4, and Corollaries P' and P''. Target T9 and Proposition 3.45.10 are not in this list, because they are proved. -/
structure T5DescentOpenHypotheses (p : ℕ) : Prop where
  /-- Volume 9, Theorem 3.47.2, part 3, a named statement of Target T4 (box D1). -/
  rational : T4Assembly.RationalFieldM.{u} p
  /-- Lemma 3.57.3 for cell 1 (box C1). -/
  exchangeOfLevels : T5Assembly.ExchangeOfLevels.{u} p
  /-- Step 2 of the proof of Lemma P4. It gives Theorem P. -/
  separable : T5Perturb.PerturbationSeparable.{u}
  /-- Corollaries P' and P''. -/
  exchangeBase : T5Assembly.ExchangeBasePropertyM.{u} p

/-- **The open hypotheses of Target T5 at this level.** The open hypotheses of the descent, the approximate Frobenius grading (HR3c) and the purely inseparable step (HR5).

The structure had the fields `SecondLevelExchange p`, `AlgebraicTypeTermination p` and `HenselianSkeleton p`. The first two are false (handbook Theorem 9.71.8), and the third is true with no content, so the structure has them no more. Their live forms come later in the import order. The bundle with the live forms is `Singularity.T5FrobeniusGrading.T5OpenHypotheses`. -/
structure T5OpenHypotheses (p : ℕ) : Prop extends T5DescentOpenHypotheses.{u} p where
  /-- HR3c. -/
  grading : T5Assembly.ApproximateFrobeniusGrading.{u} p
  /-- HR5. -/
  inseparable : T5Assembly.PurelyInseparableSecondLevel.{u} p

variable {p : ℕ}

/-- **The hypotheses of the transcendental case from Theorem 3.47.2.** Target T9 is proved (`Singularity.T9Assembly.propertyMPseudoLimitStep_holds`), so Theorem 3.47.2 gives `Singularity.T5Assembly.T5TranscendentalHypotheses p`. -/
theorem t5TranscendentalHypotheses_of_rationalFieldM (h : T4Assembly.RationalFieldM.{u} p) :
    T5Assembly.T5TranscendentalHypotheses.{u} p :=
  ⟨T9Assembly.propertyMPseudoLimitStep_holds, h⟩

/-- **The hypotheses of the descent from the open hypotheses.** Target T9 and Proposition 3.45.10 are proved, and `T5Perturb.PerturbationSeparable` gives Theorem P (`descentByPerturbation_of_perturbationSeparable`). -/
theorem T5DescentOpenHypotheses.toT5DescentHypotheses (h : T5DescentOpenHypotheses.{u} p) :
    T5Assembly.T5DescentHypotheses.{u} p where
  toT5TranscendentalHypotheses := t5TranscendentalHypotheses_of_rationalFieldM h.rational
  exchangeOfLevels := h.exchangeOfLevels
  transcendentalStep := T4CompletionPrinciple.purelyTranscendentalStep_holds p
  descent := descentByPerturbation_of_perturbationSeparable h.separable
  exchangeBase := h.exchangeBase

/-- **The hypotheses of Target T5 from the open hypotheses.** -/
theorem T5OpenHypotheses.toT5Hypotheses (h : T5OpenHypotheses.{u} p) :
    T5Assembly.T5Hypotheses.{u} p where
  toT5DescentHypotheses := h.toT5DescentOpenHypotheses.toT5DescentHypotheses
  grading := h.grading
  inseparable := h.inseparable

end Hypotheses

/-! ### The main theorems with the reduced hypotheses -/

section Main

variable {p : ℕ}

/-- **The case `λ₁ = ∞`** (cell 1 of the plan, Proposition 9.2.1 of Part 9 of the handbook). The same as `Singularity.T5Assembly.hasPropertyM_of_not_hasFiniteDistance`, with no hypothesis for Proposition 3.45.10, because it is proved. -/
theorem hasPropertyM_of_not_hasFiniteDistance (hR1 : T5Assembly.ExchangeOfLevels.{u} p)
    (hrat : T4Assembly.RationalFieldM.{u} p) (hp : p.Prime) {k F : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] {V : ValuationSubring F}
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) : HasPropertyM k V :=
  T5Assembly.hasPropertyM_of_not_hasFiniteDistance hR1 hrat
    (T4CompletionPrinciple.purelyTranscendentalStep_holds p) hp hk hV hd hlam

/-- **The case of transcendental type** (box A2 of the plan in a conditional form, Volume 9, Corollary 3.59.11). Target T9 is proved, so Theorem 3.47.2 alone gives `Singularity.PropertyMSecondLevelTranscendental p`. This is not a proof of the case of transcendental type: Theorem 3.47.2 is not proved. -/
theorem propertyMSecondLevelTranscendental_of_rationalFieldM
    (h : T4Assembly.RationalFieldM.{u} p) : PropertyMSecondLevelTranscendental.{u} p :=
  T5Assembly.propertyMSecondLevelTranscendental_of_hypotheses
    (t5TranscendentalHypotheses_of_rationalFieldM h)

/-- **An exchange pair gives the property M** (the end of Section 3.5 of the plan). The same as `Singularity.T5Assembly.hasPropertyM_of_isExchangePair`, from the open hypotheses of the descent. -/
theorem hasPropertyM_of_isExchangePair (h : T5DescentOpenHypotheses.{u} p) (hp : p.Prime)
    {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    {V : ValuationSubring F} {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) {u : F} {v : Ω}
    (hpair : T5Assembly.IsExchangePair k W x u v) : HasPropertyM k V :=
  T5Assembly.hasPropertyM_of_isExchangePair h.toT5DescentHypotheses hp hW hk hV hd hlam hpair

/-- **The case of algebraic type** (box A3 of the plan in a conditional form). The open hypotheses of the descent and the second level exchange give `Singularity.PropertyMSecondLevelAlgebraic p`. This is not a proof of the case of algebraic type: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `SecondLevelExchange p` fails at `τ = 1`. The live form is `Singularity.T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`. -/
theorem propertyMSecondLevelAlgebraic_of_hypotheses (h : T5DescentOpenHypotheses.{u} p)
    (hE : T5Assembly.SecondLevelExchange.{u} p) : PropertyMSecondLevelAlgebraic.{u} p :=
  T5Assembly.propertyMSecondLevelAlgebraic_of_hypotheses h.toT5DescentHypotheses hE

/-- **The statement of Part T5-R from the open hypotheses** (box A1 of the plan). The hypotheses `T5OpenHypotheses p` and the second level exchange give `Singularity.PropertyMSecondLevel p`. This is not a proof of Part T5-R: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `SecondLevelExchange p` fails at `τ = 1`. The live form is `Singularity.T5FrobeniusGrading.propertyMSecondLevel_of_hypotheses`. -/
theorem propertyMSecondLevel_of_hypotheses (h : T5OpenHypotheses.{u} p)
    (hE : T5Assembly.SecondLevelExchange.{u} p) : PropertyMSecondLevel.{u} p :=
  T5Assembly.propertyMSecondLevel_of_hypotheses h.toT5Hypotheses hE

/-- **The class where the first exchange stops** (box G7 of the plan in a conditional form). The same as `Singularity.T5Assembly.hasPropertyM_of_oneStepCase`, from the open hypotheses of the descent. This is not a proof of box G7: the hypotheses are not proved. -/
theorem hasPropertyM_of_oneStepCase (h : T5DescentOpenHypotheses.{u} p)
    (hO : T5Assembly.SecondLevelExchangeOneStep.{u} p) (hp : p.Prime) {k F Ω : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) {η : Ω}
    (hη : T5Assembly.IsOneStepCase k W x t₁ t₂ η) : HasPropertyM k V :=
  T5Assembly.hasPropertyM_of_oneStepCase h.toT5DescentHypotheses hO hp hW hk hV hd ha hη

/-- **The statement T5-HR from the open hypotheses** (box A4 of the plan). The hypotheses `T5OpenHypotheses p`, the termination of the algebraic type and the skeleton give `Singularity.T5Assembly.HenselianRationalSecondLevel p`. This is not a proof of T5-HR: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `AlgebraicTypeTermination p` fails at `τ = 1`. The live form is `Singularity.T5FrobeniusGrading.henselianRationalSecondLevel_of_hypotheses`. -/
theorem henselianRationalSecondLevel_of_hypotheses (h : T5OpenHypotheses.{u} p)
    (hT : T5Assembly.AlgebraicTypeTermination.{u} p) (hS : T5Assembly.HenselianSkeleton.{u} p) :
    T5Assembly.HenselianRationalSecondLevel.{u} p :=
  T5Assembly.henselianRationalSecondLevel_of_hypotheses h.toT5Hypotheses hT hS

end Main

end T5AssemblyDischarged

end Singularity
