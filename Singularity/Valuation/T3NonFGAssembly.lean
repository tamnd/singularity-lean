/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CoordinateStep
import Singularity.Valuation.T3LimitStepRF
import Singularity.Valuation.T3NonFGLineInput
import Singularity.Valuation.T3StepFunctionField

/-!
# (UP_m) when the value group is not finitely generated

This file is part of the Lean work on Target T3 (milestone S11, issue #673). It is the last step of box D12 of the plan for (UP_m) when the value group is not finitely generated. It proves Part I of Theorem A11.1 of the note A11 (`Singularity.NonFGStepDownAbsProblem`) with the one named hypothesis `Singularity.T3RationalMProof.LimitStepFactsRF`, the input of Lemma 7.5.21 in Setting RF. `Singularity.T3RankOneDefectless.limitStepFactsRF_holds` proves it (#1013). With the finitely generated case (Proposition 6.12.1, part 2, `Singularity.T3StepFiniteGeneration.stepByPthRootStatement_of_finite`) this gives (UP_m), the statement `Singularity.StepByPthRootProblem p m`, for each `m`.

## Main results

* `T3NonFGAssembly.map_stepFieldOver_eq`: the image in `G` of the step field `E_0 = k K_0^p(w_i : i ≠ j)` of `K_0 = k(ζ)` is `k(ζ^p, w_i : i ≠ j)`.
* `T3NonFGAssembly.nonFGStepDownAbsStatement_holds`: Part I of Theorem A11.1 for one valued field `G`.
* `T3NonFGAssembly.nonFGStepDownAbsProblem_holds`: Part I of Theorem A11.1 for each valued field.
* `T3NonFGAssembly.stepByPthRootProblem_of_limitStepFactsRF`: (UP_m) from `LimitStepFactsRF m`.
* `T3NonFGAssembly.stepByPthRootProblem_holds`: (UP_m) for each `p` and `m` from `LimitStepFactsRF` for each `m`.
* `T3NonFGAssembly.stepByPthRootProblem_of_abhyankarDefectless`: (UP_m) for each `p` and `m` from the quoted input `AbhyankarDefectless` ([Kuh10, Theorem 1.1]).

## The proof

Let `G` be a rational complete field of rational rank `m` in the analytic regime with a value group that is not finitely generated, and let `E` be an intermediate field with `G^p ⊆ E` and `[G : E] = p`.

1. Link L1 (`T3NonFGLineInput.exists_polynomial_line_of_nonFGStepDownAbs`) gives a rational coordinate system `ζ`, a `p`-basis `w` of `G` and an index `j` with `w_i ∈ k[ζ]` for `i ≠ j`, and a field `E' = G^p(w_i : i ≠ j)`. The field `E'` is the closure of `k(ζ^p, w_i : i ≠ j)`, and `E` is rational complete if and only if `E'` is.
2. Let `K_0 = k(ζ)` with the valuation subring `V` of the restriction of `v`, and let `W` be a valuation subring of an algebraic closure `Ω` of `K_0` over `V` (`Singularity.ValuationSubring.exists_comap_eq`). Links L2 to L9 (`T3CoordinateStep.hasRationalHenselianSubfield_stepFieldOver`) give HR for the step field `E_0` of `K_0`. This step uses `LimitStepFactsRF m`.
3. The image of `E_0` in `G` is `k(ζ^p, w_i : i ≠ j)` (`map_stepFieldOver_eq`), so its closure is `E'` (`T3StepTransport.closureField_eq_of_toSubfield_eq`). Theorem 7.4.9, part 1 (`T3StepFunctionField.isRationalCompleteField_closureField_of_hasRationalHenselianSubfield`) gives that `E'` is a rational complete field of rational rank `m`. Then step 1 gives the same for `E`.

`T3NonFGAbsolute.stepByPthRootProblem_of_nonFGStepDownAbsProblem` takes Part I to (UP_m). It uses the finitely generated case when the value group is finitely generated.

## The scope

* The one named hypothesis is `LimitStepFactsRF`, the named hypothesis of Lemma 7.5.21 (Lemma 3.46.13 of Chapter 3) in Setting RF, which issue #673 allows. `T3LimitStepRF.limitStepFactsRF_of_defectless` proves it from the quoted input `AbhyankarDefectless`, and `T3RankOneDefectless.limitStepFactsRF_holds` proves it with no named hypothesis (#1013). `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.11 (the statement (UP)), Section 7.4 (Theorem 7.4.9, part 1, and Lemma 7.4.10), Section 7.5 (Lemma 7.5.21) and Section 6.7 (Theorem 6.7.4); Proposition 6.12.1, part 2.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010), Theorem 1.1.
* The research notes on Target T3: A11 (Theorem A11.1, Part I, links L1 to L9) and D12-assembly-plan.md.
-/

open scoped NNReal

open IntermediateField Module

universe u

namespace Singularity

namespace T3NonFGAssembly

open T3RationalComplete T3StepCriterion T3PolynomialLine T3StepFieldOver T3CoordinateStep
  T3NonFGLineInput T3RationalMProof T3StepCompletion T3MinorDerivation

/-! ### The image of the step field -/

section Image

variable {p m : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [Field G] [Algebra k G] [CharP k p]
  [PerfectRing k p] [CharP G p] {ζ w : Fin (m + 1) → G} {j : Fin (m + 1)}
  [DecidableEq (adjoin k (Set.range ζ))]

/-- **The image of the step field.** Let `k` be perfect, let `K_0 = k(ζ)` and let `w_i ∈ k[ζ]` for `i ≠ j`. The image in `G` of the step field `E_0 = k K_0^p(w_i : i ≠ j)` of `K_0` is the field `k(ζ^p, w_i : i ≠ j)` of link L1. -/
theorem map_stepFieldOver_eq (hwζ : ∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ)) :
    (stepFieldOver k p (stepCoord hwζ)).map (adjoin k (Set.range ζ)).val =
      adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' {j}ᶜ) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    let T : Subfield (adjoin k (Set.range ζ)) :=
      (adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' {j}ᶜ)).toSubfield.comap
        ((adjoin k (Set.range ζ)).val : adjoin k (Set.range ζ) →+* G)
    have hTmem : ∀ y : adjoin k (Set.range ζ),
        y ∈ T ↔ (y : G) ∈ adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' {j}ᶜ) :=
      fun _ => Iff.rfl
    have hpow : ∀ b : adjoin k (Set.range ζ),
        (b : G) ^ p ∈ adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' {j}ᶜ) := fun b =>
      adjoin.mono k _ _ Set.subset_union_left
        (T3StepFiniteGeneration.pow_mem_adjoin_pow ζ b.2)
    have hP : (Singularity.Algebra.pSubring (K := adjoin k (Set.range ζ)) k p :
        Set (adjoin k (Set.range ζ))) ⊆ T := by
      intro y hy
      refine (Subring.closure_le (t := T.toSubring)).mpr ?_ hy
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact (hTmem _).2 (IntermediateField.algebraMap_mem _ a)
      · exact (hTmem (b ^ p)).2 (by rw [IntermediateField.coe_pow]; exact hpow b)
    have hT : (stepField k p (stepCoord hwζ)).toSubfield ≤ T := by
      rw [stepField, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | hy)
      · exact hP a.2
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact (hTmem (stepCoord hwζ i)).2
          (subset_adjoin k _ (Or.inr ⟨j.succAbove i, Fin.succAbove_ne j i, rfl⟩))
    exact hT ((mem_stepFieldOver _).1 hx)
  · rw [adjoin_le_iff]
    rintro _ (⟨l, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨coord k ζ l ^ p, pow_mem_stepFieldOver _ _, rfl⟩
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (Set.mem_compl_singleton_iff.mp hi)
      exact ⟨stepCoord hwζ i', mem_stepFieldOver_of_mem _ i', rfl⟩

end Image

/-! ### Part I of Theorem A11.1 -/

section PartOne

variable {p m : ℕ}

/-- **Part I of Theorem A11.1 for one valued field** (the research notes on Target T3, A11, Theorem A11.1, Part I). Let `k` be an algebraically closed field of characteristic `p` and let `G` be a valued field over `k`. Let `E` be an intermediate field with `G^p ⊆ E` and `[G : E] = p`. If `G` is a rational complete field of rational rank `m` in the analytic regime and the value group of `G` is not finitely generated, then `E` is a rational complete field of rational rank `m`. The one named hypothesis is `LimitStepFactsRF m`. -/
theorem nonFGStepDownAbsStatement_holds (hLS : LimitStepFactsRF.{u} m) (hp : p.Prime)
    {k G : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field G] [Algebra k G]
    [Valued G ℝ≥0] : NonFGStepDownAbsStatement k G p m := by
  classical
  intro E hE hfin hRC hdeg hnfg
  have : Fact p.Prime := ⟨hp⟩
  have := charP_of_algebra (k := k) G p
  obtain ⟨ζ, hζ, -, -, ξ', -, j, -, w, hw, -, hwζ, E', hE'mem, hE'sub, σ, -, hrat, -⟩ :=
    exists_polynomial_line_of_nonFGStepDownAbs hp E hE hfin hRC hdeg
  set K := adjoin k (Set.range ζ)
  set F := stepFieldOver k p (stepCoord hwζ)
  set V := ((Valued.v : Valuation G ℝ≥0).comap (algebraMap K G)).valuationSubring
  have hVK : ((Valued.v : Valuation G ℝ≥0).comap (algebraMap K G)).IsEquiv V.valuation :=
    Valuation.isEquiv_valuation_valuationSubring _
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hHR := hasRationalHenselianSubfield_stepFieldOver hLS hRC hζ hnfg hw hwζ hVK hW
  have hsub : E'.toSubfield =
      approxSubfield (Valued.v : Valuation G ℝ≥0) (F.map K.val).toSubfield := by
    rw [map_stepFieldOver_eq hwζ]
    exact hE'sub
  have hcl : closureField (Valued.v : Valuation G ℝ≥0) (F.map K.val) = E' :=
    T3StepTransport.closureField_eq_of_toSubfield_eq hRC.2.1 hsub
  have hpowE : ∀ x : G, x ^ p ∈ closureField (Valued.v : Valuation G ℝ≥0) (F.map K.val) := by
    intro x
    rw [hcl]
    exact (hE'mem _).2 (IntermediateField.algebraMap_mem _
      (⟨x ^ p, pow_mem_pthPowers p x⟩ : pthPowers G p))
  have hclRat := T3StepFunctionField.isRationalCompleteField_closureField_of_hasRationalHenselianSubfield
    hRC hRC.2.2.1 hdeg hζ.2.1 F (pow_mem_stepFieldOver _) hpowE hVK hW hHR
  exact (hrat m).2 (T3StepTransport.isRationalCompleteField_of_toSubfield_eq hRC.2.1 hsub hclRat)

/-- **Part I of Theorem A11.1 for each valued field.** The one named hypothesis is `LimitStepFactsRF m`. -/
theorem nonFGStepDownAbsProblem_holds (hLS : LimitStepFactsRF.{u} m) (p : ℕ) :
    NonFGStepDownAbsProblem.{u} p m := by
  intro hp k G _ _ _ _ _ _
  exact nonFGStepDownAbsStatement_holds hLS hp

/-- **(UP_m) from `LimitStepFactsRF m`** (Volume 9, Section 6.11 of the handbook, the statement (UP)). For a value group that is not finitely generated the proof uses Part I of Theorem A11.1 (`nonFGStepDownAbsProblem_holds`), and for a finitely generated value group it uses Proposition 6.12.1, part 2. -/
theorem stepByPthRootProblem_of_limitStepFactsRF (hLS : LimitStepFactsRF.{u} m) (p : ℕ) :
    StepByPthRootProblem.{u} p m :=
  T3NonFGAbsolute.stepByPthRootProblem_of_nonFGStepDownAbsProblem (nonFGStepDownAbsProblem_holds hLS p)

/-- **(UP_m) for each `m`** (Volume 9, Section 6.11 of the handbook, the statement (UP)). If `LimitStepFactsRF m` holds for each `m`, then `StepByPthRootProblem p m` holds for each `p` and `m`. -/
theorem stepByPthRootProblem_holds (hLS : ∀ m, LimitStepFactsRF.{u} m) (p m : ℕ) :
    StepByPthRootProblem.{u} p m :=
  stepByPthRootProblem_of_limitStepFactsRF (hLS m) p

/-- **(UP_m) from the theorem of Kuhlmann** (Volume 9, Section 6.11 of the handbook, the statement (UP)). The quoted input `AbhyankarDefectless` ([Kuh10, Theorem 1.1]) gives `LimitStepFactsRF m` for each `m` (`T3LimitStepRF.limitStepFactsRF_of_defectless`), so it gives `StepByPthRootProblem p m` for each `p` and `m`. -/
theorem stepByPthRootProblem_of_abhyankarDefectless (hA : T3QuotedInputs.AbhyankarDefectless.{u}) (p m : ℕ) :
    StepByPthRootProblem.{u} p m :=
  stepByPthRootProblem_holds (fun _ => T3LimitStepRF.limitStepFactsRF_of_defectless hA) p m

end PartOne

end T3NonFGAssembly

end Singularity
