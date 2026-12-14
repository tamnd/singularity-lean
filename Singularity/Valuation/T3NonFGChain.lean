/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3BasicFacts
import Singularity.Valuation.T3StepFiniteGeneration

/-!
# The rationality of the fields of the chain of index `p` steps

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It proves link L11 of the note A11 (Theorem A11.1) in full: the induction along the chain of Proposition R4.8 with Part I of Theorem A11.1. It states Part I as a proposition and proves that Part I and the case of a finitely generated value group give (UP_m).

## Main results

* `Singularity.NonFGStepDownStatement`: Part I of Theorem A11.1 of the research notes for subfields of one field `Ω`. Let `E ⊆ L` be subfields over `k` with `L^p ⊆ E` and `[L : E] = p`. If `L` is a rational complete field of rational rank `m` in the analytic regime and its value group is not finitely generated, then `E` is a rational complete field of rational rank `m`. This is a definition of a proposition. It is not proved here.
* `Singularity.NonFGStepDownProblem`: the statement `NonFGStepDownStatement` for each prime `p`, each algebraically closed field `k` of characteristic `p` and each valued field `Ω` over `k`. This is the goal of box D12.
* `Singularity.T3NonFGChain.isRationalCompleteField_of_chain`: link L11. Let `F` be a rational complete field of rational rank `m` in the analytic regime whose value group is not finitely generated, and let `E` be a field over `k` with `F^p ⊆ E ⊆ F`. If Part I holds for `F`, then `E` is a rational complete field of rational rank `m`.
* `Singularity.T3NonFGChain.isGoodElement_of_not_fg`: with the same hypotheses, each `s ∈ F` that is not a `p`-th power is good.
* `Singularity.T3NonFGChain.stepByPthRootStatement_of_not_fg`: Part I for `F` and a value group that is not finitely generated give (UP_m) for `F`.
* `Singularity.T3NonFGChain.module_finite_of_fg_valueGroup`: the bridge between the two forms of a finitely generated value group. If the subgroup `v(F^×)` of `ℝ≥0^×` is finitely generated, then the value group of the valuation ring of `v` is a finite module over `ℤ`.
* `Singularity.T3NonFGChain.stepByPthRootProblem_of_nonFGStepDownProblem`: Part I in all cases gives `StepByPthRootProblem p m`, that is (UP_m).

## The proof

Let `F = E_0 ⊋ E_1 ⊋ ... ⊋ E_r = E` be the chain of `Singularity.T3IndexChain.exists_chain_of_isAnalyticRegime`, with `[E_{s-1} : E_s] = p` and `E_{s-1}^p ⊆ E_s`. Each `E_s` contains `E`, so it contains the image of `k`, and it is a field over `k`. By Lemma 6.2.1 each `E_s` is in the analytic regime. Each `E_s` contains `F^p`, so the value group of `E_s` is not finitely generated (the sandwich `Singularity.T3IndexChain.not_fg_valueGroup_comap`). Part I for `E_{s-1}` and `E_s` gives that `E_s` is rational complete of rational rank `m`, and induction on `s` gives this for `E`.

For a good element, let `E = F^p(s)`. The field `k` is perfect, so the image of `k` is in `F^p ⊆ E`. The rational coordinate system of `E` maps into `F` and gives a rational coordinate system of `F^p(s)` for `v` (`Singularity.T3StepCriterion.isRationalCoordinateSystem_map_iff`).

For the bridge, the valuation `v` and the valuation of its valuation ring are equivalent (`Valuation.isEquiv_valuation_valuationSubring`), so their value groups are isomorphic (`Valuation.IsEquiv.orderMonoidIso`). The valuation of the valuation ring is surjective, so its value group is the full group of units.

## The scope

* Part I of Theorem A11.1 (`Singularity.NonFGStepDownProblem`) is not proved here. Its proof is the content of box D12: links L1 to L9 of A11. This file proves only that Part I gives (UP_m).
* The field `G = F^{1/p}` of link L10 (box D10) is not used. In this formalization a good element is defined with the subfield `F^p(s)` of `F`, so Part I is applied with `G = F` and `E = F^p(s)`.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Chapter 6, Section 6.11 (the statement (UP)), Lemma 6.2.1 and Remark 6.9.17, and Chapter 7, Section 7.4 (Definition 7.4.8, Definition 6.11.7 in Chapter 6).
* The research notes on Target T3, R4 (Proposition R4.8) and A11 (Theorem A11.1, Part I and link L11).
-/

open scoped NNReal

open Module Singularity.T3CompletionDegree

universe u

namespace Singularity

section Statement

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

variable (k) in
/-- **Part I of Theorem A11.1 for one field.** The research notes on Target T3, A11, Theorem A11.1, Part I, for subfields of `Ω` over `k` with the restrictions of `v`. Let `E ≤ L` with `x ^ p ∈ E` for each `x ∈ L` and `[L : E] = p`. If `L` is a rational complete field of rational rank `m` in the analytic regime and the value group of `L` is not finitely generated, then `E` is a rational complete field of rational rank `m`. This is a definition of a proposition. It is not proved here. -/
def NonFGStepDownStatement (v : Valuation Ω ℝ≥0) (p m : ℕ) : Prop :=
  ∀ L E : IntermediateField k Ω, E ≤ L → (∀ x ∈ L, x ^ p ∈ E) → E.relfinrank L = p →
    IsRationalCompleteField k (v.comap (algebraMap L Ω)) m → IsAnalyticRegime L p m →
    ¬ ((v.comap (algebraMap L Ω) : Valuation L ℝ≥0) : L →*₀ ℝ≥0).valueGroup.FG →
    IsRationalCompleteField k (v.comap (algebraMap E Ω)) m

end Statement

/-- **Part I of Theorem A11.1.** The research notes on Target T3, A11, Theorem A11.1, Part I: for each prime `p`, each algebraically closed field `k` of characteristic `p` and each field `Ω` over `k` with a valuation `v` with values in `ℝ≥0`, the statement `NonFGStepDownStatement k v p m` holds. This is the goal of box D12 of the plan for (UP_m) when the value group is not finitely generated. This is a definition of a proposition. It is not proved here. -/
def NonFGStepDownProblem (p m : ℕ) : Prop :=
  p.Prime → ∀ (k Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [Algebra k Ω]
    (v : Valuation Ω ℝ≥0), NonFGStepDownStatement k v p m

namespace T3NonFGChain

section Chain

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **The fields of the chain are rational.** The research notes on Target T3, A11, link L11. Let `F` be a rational complete field of rational rank `m` in the analytic regime whose value group is not finitely generated, and let `E` be a field over `k` with `F^p ⊆ E ⊆ F`. If Part I of Theorem A11.1 holds for the subfields of `F`, then `E` is a rational complete field of rational rank `m`. The proof is induction along the chain of Proposition R4.8. -/
theorem isRationalCompleteField_of_chain {v : Valuation F ℝ≥0} {m : ℕ}
    (hPI : NonFGStepDownStatement k v p m) (hRC : IsRationalCompleteField k v m)
    (hG : IsAnalyticRegime F p m) (hv : ¬ (v : F →*₀ ℝ≥0).valueGroup.FG)
    (E : IntermediateField k F) (hE : pthPowers F p ≤ E.toSubfield) :
    IsRationalCompleteField k (v.comap (algebraMap E F)) m := by
  obtain ⟨r, K, hK0, hKr, -, -, hK, hstep⟩ :=
    T3IndexChain.exists_chain_of_isAnalyticRegime hG E.toSubfield hE
  have hmem : ∀ s ≤ r, ∀ c : k, algebraMap k F c ∈ K s := fun s hs c =>
    (hK s hs).1 (E.algebraMap_mem c)
  suffices H : ∀ s ≤ r, ∀ L : IntermediateField k F, L.toSubfield = K s →
      IsRationalCompleteField k (v.comap (algebraMap L F)) m from
    H r le_rfl E hKr.symm
  intro s
  induction s with
  | zero =>
    intro _ L hL
    have hL' : L = ⊤ := by
      apply IntermediateField.toSubfield_injective
      rw [hL, hK0, IntermediateField.top_toSubfield]
    subst hL'
    refine T3RationalDense.isRationalCompleteField_of_algEquiv
      (IntermediateField.topEquiv (F := k) (E := F)).symm one_pos (fun x => ?_) hRC
    simp
  | succ s ih =>
    intro hs L' hL'
    have hs' : s < r := hs
    obtain ⟨hle, hdeg, hpow⟩ := hstep s hs'
    let L := (K s).toIntermediateField (hmem s hs'.le)
    have hLK : L.toSubfield = K s := rfl
    refine hPI L L' ?_ ?_ ?_ (ih hs'.le L hLK) ?_ ?_
    · intro x hx
      have hx' : x ∈ L'.toSubfield := hx
      rw [hL'] at hx'
      exact hle hx'
    · intro x hx
      change x ^ p ∈ L'.toSubfield
      rw [hL']
      exact hpow x hx
    · change L'.toSubfield.relfinrank L.toSubfield = p
      rw [hL', hLK]
      exact hdeg
    · exact (hK s hs'.le).2
    · exact T3IndexChain.not_fg_valueGroup_comap hp.out.ne_zero v hv (K s)
        (fun x => (hK s hs'.le).1 (hE (pow_mem_pthPowers p x)))

omit [CharP F p] in
/-- **The image of `k` is in `F^p(s)`.** If `k` is algebraically closed, then each element of `k` is a `p`-th power, so its image is in `F^p ⊆ F^p(s)`. -/
theorem algebraMap_mem_pthPowerAdjoin [IsAlgClosed k] (s : F) (c : k) :
    algebraMap k F c ∈ pthPowerAdjoin p s := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  rw [← hd, map_pow]
  exact pthPowers_le_pthPowerAdjoin p s (pow_mem_pthPowers p _)

/-- **Part I gives good elements.** The research notes on Target T3, A11, Theorem A11.1, the step from Part I to (UP_m). Let `F` be a rational complete field of rational rank `m` in the analytic regime whose value group is not finitely generated. If Part I holds for the subfields of `F`, then each `s ∈ F` that is not a `p`-th power is good. -/
theorem isGoodElement_of_not_fg [IsAlgClosed k] {v : Valuation F ℝ≥0} {m : ℕ}
    (hPI : NonFGStepDownStatement k v p m) (hRC : IsRationalCompleteField k v m)
    (hG : IsAnalyticRegime F p m) (hv : ¬ (v : F →*₀ ℝ≥0).valueGroup.FG) (s : F)
    (hs : ∀ b : F, b ^ p ≠ s) : IsGoodElement k v p m s := by
  let E : IntermediateField k F :=
    (pthPowerAdjoin p s).toIntermediateField (algebraMap_mem_pthPowerAdjoin s)
  have hRCE := isRationalCompleteField_of_chain hPI hRC hG hv E
    (pthPowers_le_pthPowerAdjoin p s)
  obtain ⟨-, -, -, -, ζ, hζ, -⟩ := hRCE
  refine ⟨hs, algebraMap E F ∘ ζ, ?_⟩
  have h := (T3StepCriterion.isRationalCoordinateSystem_map_iff (algebraMap E F) (RingHom.id k)
    Function.surjective_id (fun c => rfl) one_ne_zero (w := v.comap (algebraMap E F)) (v := v)
    (fun u => by simp) ⊤ ζ).mpr hζ
  have hmap : (⊤ : Subfield E).map (algebraMap E F) = pthPowerAdjoin p s := by
    ext x
    simp only [Subfield.mem_map, Subfield.mem_top, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rwa [hmap] at h

end Chain

section Bridge

variable {F : Type*} [Field F]

/-- **The bridge between two forms of a finitely generated value group.** If the subgroup `v(F^×)` of `ℝ≥0^×` is finitely generated, then the value group of the valuation ring of `v` is a finite module over `ℤ` in additive notation. -/
theorem module_finite_of_fg_valueGroup (v : Valuation F ℝ≥0)
    (hfg : (v : F →*₀ ℝ≥0).valueGroup.FG) :
    Module.Finite ℤ (Additive v.valuationSubring.ValueGroupˣ) := by
  set w := v.valuationSubring.valuation
  have e1 : (MonoidWithZeroHom.valueGroup (v : F →*₀ ℝ≥0)) ≃*
      (MonoidWithZeroHom.valueGroup (w : F →*₀ v.valuationSubring.ValueGroup)) :=
    WithZero.unitsWithZeroEquiv.symm.trans ((Units.mapEquiv
      (v.isEquiv_valuation_valuationSubring.orderMonoidIso).toMulEquiv).trans
        WithZero.unitsWithZeroEquiv)
  have htop : MonoidWithZeroHom.valueGroup (w : F →*₀ v.valuationSubring.ValueGroup) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    exact MonoidWithZeroHom.mem_valueGroup _ (v.valuationSubring.valuation_surjective b.1)
  have e : (MonoidWithZeroHom.valueGroup (v : F →*₀ ℝ≥0)) ≃* v.valuationSubring.ValueGroupˣ :=
    e1.trans ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
  have h1 : Group.FG (MonoidWithZeroHom.valueGroup (v : F →*₀ ℝ≥0)) :=
    (Group.fg_iff_subgroup_fg _).mpr hfg
  have h2 : Group.FG v.valuationSubring.ValueGroupˣ :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  exact Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp h2)

end Bridge

section Problem

variable {p : ℕ} {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]

/-- **Part I gives (UP_m) for one field.** If the value group of `v` is not finitely generated and Part I of Theorem A11.1 holds for the subfields of `F`, then (UP_m) holds for `(F, v)`. -/
theorem stepByPthRootStatement_of_not_fg [Fact p.Prime] {v : Valuation F ℝ≥0} {m : ℕ}
    (hPI : NonFGStepDownStatement k v p m) (hv : ¬ (v : F →*₀ ℝ≥0).valueGroup.FG) :
    StepByPthRootStatement k p v m := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  intro hRC hG s hs
  exact isGoodElement_of_not_fg hPI hRC hG hv s hs

/-- **Part I gives (UP_m).** The research notes on Target T3, A11, Theorem A11.1, with Proposition 6.12.1, part 2, of Volume 9 of the handbook for a finitely generated value group (`Singularity.T3StepFiniteGeneration.stepByPthRootStatement_of_finite`). If Part I of Theorem A11.1 holds, then `StepByPthRootProblem p m` holds. -/
theorem stepByPthRootProblem_of_nonFGStepDownProblem {m : ℕ}
    (h : NonFGStepDownProblem.{u} p m) : StepByPthRootProblem.{u} p m := by
  intro hp k F _ _ _ _ _ v
  have : Fact p.Prime := ⟨hp⟩
  by_cases hfg : (v : F →*₀ ℝ≥0).valueGroup.FG
  · exact T3StepFiniteGeneration.stepByPthRootStatement_of_finite
      (module_finite_of_fg_valueGroup v hfg)
  · exact stepByPthRootStatement_of_not_fg (h hp k F v) hfg

end Problem

end T3NonFGChain

end Singularity
