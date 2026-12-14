/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3NonFGAbsolute
import Singularity.Valuation.T3PolynomialLineTransport

/-!
# Link L1 from the data of Part I of Theorem A11.1

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It gives link L1 of the note A11 (the polynomial line) from the data of `Singularity.NonFGStepDownAbsStatement`. Link L1 in the form `T3PolynomialLineTransport.exists_polynomial_line_of_finrank_eq` asks that the field `G` is complete (`CompleteSpace`), that the valuation is not trivial and that a `p`-basis `ξ` is given (`IsPBasisFamily`). The data of `NonFGStepDownAbsStatement` give a rational complete field of rational rank `m` in the analytic regime. This file proves the bridges and states link L1 for these data.

## Main definitions

* `T3NonFGLineInput.IsPolynomialLine k p ζ E`: the output of link L1 for a field `E` with `G^p ⊆ E` and `[G : E] = p` and the family `ζ`. There are a `p`-basis `ξ'` and an index `j` with `E = G^p(ξ'_i : i ≠ j)`, and a `p`-basis `w` with `w_j = ξ'_j` and `w_i ∈ k[ζ]` for `i ≠ j`. The field `E' = G^p(w_i : i ≠ j)` is the closure of `k(ζ^p, w_i : i ≠ j)`, and an isomorphism `E → E'` over `k` keeps the values, the rationality and the set `𝒜`.

## Main results

* `T3NonFGLineInput.charP_of_algebra`: the field `G` has the characteristic of `k`.
* `T3NonFGLineInput.isNontrivial_of_isRationalCompleteField`: the valuation of a rational complete field is not trivial.
* `T3NonFGLineInput.completeSpace_of_isSequentiallyComplete`: sequential completeness gives `CompleteSpace` when the valuation is not trivial.
* `T3NonFGLineInput.completeSpace_of_isRationalCompleteField`: a rational complete field is complete.
* `T3NonFGLineInput.isPBasisFamily_of_isAnalyticRegime`: in the analytic regime a rational coordinate system of a rational complete field is a `p`-basis.
* `T3NonFGLineInput.exists_isPBasisFamily`: a rational complete field in the analytic regime has a rational coordinate system that is a `p`-basis.
* `T3NonFGLineInput.isPolynomialLine_of_isRationalCoordinateSystem`: link L1 for a given rational coordinate system `ζ`.
* `T3NonFGLineInput.exists_polynomial_line_of_nonFGStepDownAbs`: link L1 from the data of `NonFGStepDownAbsStatement`.

## The proof

The field `k` is a field, so the map `k → G` is injective, and `G` has characteristic `p`. The definition of `IsRationalCompleteField` contains an element `x` with `v x ≠ 0` and `v x ≠ 1`, so the valuation is not trivial. Then the valuation has rank one, and sequential completeness gives completeness (`T3RationalDense.completeSpace_of_isSequentiallyComplete`). A rational coordinate system `ζ` generates a dense subfield `k(ζ)`, and `[G : G^p] = p ^ (m + 1)`, so `ζ` is a `p`-basis (Lemma 7.4.10, part 1, `IsRationalCoordinateSystem.isPBasisFamily`). With these instances, `T3PolynomialLine.exists_polynomial_line_of_isRationalCoordinateSystem_of_finrank_eq` gives link L1.

## The scope

* Link L1 does not use that the value group is not finitely generated. So `exists_polynomial_line_of_nonFGStepDownAbs` does not take this hypothesis.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.4: Definition 7.4.8 (Definition 6.11.7) and Lemma 7.4.10, part 1 (Lemma 6.11.9, part 1).
* The research notes on Target T3: A7 (Theorem A7.5, Corollary A7.6 and Corollary A7.7), A11 (Theorem A11.1, Part I, and link L1) and D12-assembly-plan.md.
-/

open scoped NNReal

open Module

namespace Singularity

namespace T3NonFGLineInput

open T3RationalComplete T3StepCriterion T3PolynomialLine

section Bridges

variable {k G : Type*} [Field k] [Field G] [Algebra k G] [Valued G ℝ≥0] {p m : ℕ}

omit [Valued G ℝ≥0] in
variable (G p) in
/-- **The characteristic of `G`.** A field `G` over a field `k` of characteristic `p` has characteristic `p`. -/
theorem charP_of_algebra [CharP k p] : CharP G p :=
  charP_of_injective_algebraMap (algebraMap k G).injective p

/-- **A rational complete field has a valuation that is not trivial.** -/
theorem isNontrivial_of_isRationalCompleteField
    (hRC : IsRationalCompleteField k (Valued.v : Valuation G ℝ≥0) m) :
    (Valued.v : Valuation G ℝ≥0).IsNontrivial :=
  ⟨hRC.2.1⟩

/-- **Sequential completeness gives completeness.** If the valuation of `G` is not trivial and each Cauchy sequence for the valuation has a limit, then `G` is complete for the uniform structure of the valuation. -/
theorem completeSpace_of_isSequentiallyComplete
    (hnt : (Valued.v : Valuation G ℝ≥0).IsNontrivial)
    (h : IsSequentiallyComplete (Valued.v : Valuation G ℝ≥0)) : CompleteSpace G := by
  have := hnt
  exact T3RationalDense.completeSpace_of_isSequentiallyComplete h

/-- **A rational complete field is complete.** -/
theorem completeSpace_of_isRationalCompleteField
    (hRC : IsRationalCompleteField k (Valued.v : Valuation G ℝ≥0) m) : CompleteSpace G :=
  completeSpace_of_isSequentiallyComplete (isNontrivial_of_isRationalCompleteField hRC) hRC.2.2.1

/-- **A rational coordinate system is a `p`-basis in the analytic regime.** Volume 9, Lemma 7.4.10, part 1, of the handbook (Lemma 6.11.9, part 1), for the data of `NonFGStepDownAbsStatement`. Let `k` be a perfect field of characteristic `p` and let `G` be a rational complete field of rational rank `m` over `k` with `[G : G^p] = p ^ (m + 1)`. Then each rational coordinate system of `G` is a `p`-basis of `G`. -/
theorem isPBasisFamily_of_isAnalyticRegime [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hRC : IsRationalCompleteField k (Valued.v : Valuation G ℝ≥0) m)
    (hdeg : IsAnalyticRegime G p m) {ζ : Fin (m + 1) → G}
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation G ℝ≥0) ⊤ ζ) :
    IsPBasisFamily p ζ := by
  have := charP_of_algebra (k := k) G p
  have := isNontrivial_of_isRationalCompleteField hRC
  have := completeSpace_of_isRationalCompleteField hRC
  exact hζ.isPBasisFamily k hdeg

/-- **A rational coordinate system that is a `p`-basis.** Let `k` be a perfect field of characteristic `p` and let `G` be a rational complete field of rational rank `m` over `k` in the analytic regime. Then `G` has a rational coordinate system `ζ` with the condition on the values of `IsRationalCompleteField`, and `ζ` is a `p`-basis of `G`. -/
theorem exists_isPBasisFamily [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hRC : IsRationalCompleteField k (Valued.v : Valuation G ℝ≥0) m)
    (hdeg : IsAnalyticRegime G p m) :
    ∃ ζ : Fin (m + 1) → G, IsRationalCoordinateSystem k (Valued.v : Valuation G ℝ≥0) ⊤ ζ ∧
      (∀ x : G, x ≠ 0 → ∃ n : ℕ, 0 < n ∧
        ∃ a : Fin m → ℤ, Valued.v x ^ n = ∏ i, Valued.v (ζ i.succ) ^ a i) ∧
      IsPBasisFamily p ζ := by
  obtain ⟨ζ, hζ, htor⟩ := hRC.2.2.2.2
  exact ⟨ζ, hζ, htor, isPBasisFamily_of_isAnalyticRegime hRC hdeg hζ⟩

end Bridges

section Line

variable {k G : Type*} [Field k] [Field G] [Algebra k G] [Valued G ℝ≥0] {p : ℕ}

variable (k p) in
/-- **The output of link L1.** Link L1 of the note A11 (Theorem A7.5, Step 1, Corollary A7.6, part 1, and Corollary A7.7 of the note A7) for a field `E` and a family `ζ`. There are a `p`-basis `ξ'` of `G` and an index `j` with `E = G^p(ξ'_i : i ≠ j)`. There is a `p`-basis `w` with `w_j = ξ'_j` and `w_i ∈ k[ζ]` for `i ≠ j`. The field `E' = G^p(w_i : i ≠ j)` is the closure of `k(ζ^p, w_i : i ≠ j)`. An isomorphism `σ : E → E'` over `k` keeps the values, and with it `E` is rational complete if and only if `E'` is, and `c ∈ 𝒜(E)` if and only if `σ c ∈ 𝒜(E')`. -/
def IsPolynomialLine {m : ℕ} (ζ : Fin (m + 1) → G) (E : IntermediateField k G) : Prop :=
  ∃ ξ' : Fin (m + 1) → G, IsPBasisFamily p ξ' ∧ ∃ j : Fin (m + 1),
    (∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers G p) (ξ' '' {j}ᶜ)) ∧
    ∃ w : Fin (m + 1) → G, IsPBasisFamily p w ∧ w j = ξ' j ∧
      (∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ)) ∧
      ∃ E' : IntermediateField k G,
        (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers G p) (w '' {j}ᶜ)) ∧
        E'.toSubfield = approxSubfield (Valued.v : Valuation G ℝ≥0)
          (IntermediateField.adjoin k
            (Set.range (fun l => ζ l ^ p) ∪ w '' {j}ᶜ)).toSubfield ∧
        ∃ σ : E ≃ₐ[k] E', (∀ y : E, Valued.v ((σ y : E') : G) = Valued.v (y : G)) ∧
          (∀ n : ℕ,
            IsRationalCompleteField k ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E G)) n ↔
              IsRationalCompleteField k
                ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E' G)) n) ∧
          ∀ (n : ℕ) (c : E),
            IsDescentElement k ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E G)) p n c ↔
              IsDescentElement k ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E' G)) p n
                (σ c)

variable {m : ℕ}

/-- **Link L1 for a rational coordinate system.** Let `k` be a perfect field of characteristic `p`, let `G` be a rational complete field of rational rank `m` over `k` in the analytic regime, and let `ζ` be a rational coordinate system of `G`. Let `E` be an intermediate field of `G` over `k` with `G^p ⊆ E` and `[G : E] = p`. Then `ζ` is a `p`-basis of `G`, and the output of link L1 holds for `ζ` and `E`. -/
theorem isPolynomialLine_of_isRationalCoordinateSystem [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (hRC : IsRationalCompleteField k (Valued.v : Valuation G ℝ≥0) m)
    (hdeg : IsAnalyticRegime G p m) {ζ : Fin (m + 1) → G}
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation G ℝ≥0) ⊤ ζ)
    (E : IntermediateField k G) (hE : ∀ x : G, x ^ p ∈ E) (hfin : finrank E G = p) :
    IsPBasisFamily p ζ ∧ IsPolynomialLine k p ζ E := by
  have := charP_of_algebra (k := k) G p
  have := isNontrivial_of_isRationalCompleteField hRC
  have := completeSpace_of_isRationalCompleteField hRC
  exact ⟨hζ.isPBasisFamily k hdeg,
    exists_polynomial_line_of_isRationalCoordinateSystem_of_finrank_eq k hζ hdeg E hE hfin⟩

/-- **Link L1 from the data of Part I of Theorem A11.1.** The data of `NonFGStepDownAbsStatement` without the condition on the value group: a prime `p`, an algebraically closed field `k` of characteristic `p`, a rational complete field `G` of rational rank `m` over `k` in the analytic regime, and an intermediate field `E` of `G` over `k` with `G^p ⊆ E` and `[G : E] = p`. Then `G` has a rational coordinate system `ζ` with the condition on the values of `IsRationalCompleteField`, `ζ` is a `p`-basis of `G`, and the output of link L1 holds for `ζ` and `E`. -/
theorem exists_polynomial_line_of_nonFGStepDownAbs [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (E : IntermediateField k G) (hE : ∀ x : G, x ^ p ∈ E) (hfin : finrank E G = p)
    (hRC : IsRationalCompleteField k (Valued.v : Valuation G ℝ≥0) m)
    (hdeg : IsAnalyticRegime G p m) :
    ∃ ζ : Fin (m + 1) → G, IsRationalCoordinateSystem k (Valued.v : Valuation G ℝ≥0) ⊤ ζ ∧
      (∀ x : G, x ≠ 0 → ∃ n : ℕ, 0 < n ∧
        ∃ a : Fin m → ℤ, Valued.v x ^ n = ∏ i, Valued.v (ζ i.succ) ^ a i) ∧
      IsPBasisFamily p ζ ∧ IsPolynomialLine k p ζ E := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ, hζ, htor⟩ := hRC.2.2.2.2
  obtain ⟨hpb, hline⟩ := isPolynomialLine_of_isRationalCoordinateSystem hRC hdeg hζ E hE hfin
  exact ⟨ζ, hζ, htor, hpb, hline⟩

end Line

end T3NonFGLineInput

end Singularity
