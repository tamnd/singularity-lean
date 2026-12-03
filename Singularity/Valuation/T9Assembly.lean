/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Steps
import Singularity.Valuation.T9TaylorBound
import Singularity.Valuation.PolynomialState

/-!
# The assembly of the proof of Target T9

This file is part of the Lean work on Target T9 (milestone S13, issue #677). It is Level 0 of the plan and box A1 of the proof tree. It proves Target T9 (`Singularity.PropertyMPseudoLimitStep`, Volume 9, Theorem 3.58.7 of the handbook) from two named hypotheses. The hypotheses are definitions of type `Prop`, not axioms. Then it proves the two hypotheses from results of other files, and so it proves Target T9.

* `Singularity.T9Assembly.TaylorBound` is the Taylor bound of transcendental type (Volume 9, Lemma 3.58.6). Let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, and let `Z` be a finite set of nonzero polynomials over `E`. Then there are indices `ρ < σ` such that, with `c₀ = c σ`, `μ = c σ - c ρ` and `t' = (t - c₀) / μ`: `μ ≠ 0`, `v(t') < 1`, `t'` is transcendental over `E`, `E(t') = E(t)`, and for each `g ∈ Z` the Taylor formula `g(t) = Σ_i g^[i](c₀) μ^i t'^i` holds, `g(c₀) ≠ 0`, `v(g(c₀)) = v(g(t))`, and `v(g^[i](c₀) μ^i) < v(g(c₀))` for each `i ≥ 1` with `g^[i] ≠ 0`. These are boxes C1 to C3.
* `Singularity.T9Assembly.PolynomialStateExists` is the polynomial state (Volume 9, Lemma 3.45.17 for `s = 1`). Let `F = E(t')` with `t'` transcendental over `E` and `v(t') < 1`, and let `(R, D)` be a state of `E` for the restriction of the valuation. Then there is a state `(R', D')` of `F` such that `R` maps into `R'`, `t' ∈ R'`, and each element of `D` maps to an element of `D'`. In the handbook `R' = R[t']_{(m, t')}`. These are boxes D1 to D4.

## Main results

* `Singularity.T9Assembly.hasPropertyM_of_hypotheses`: `TaylorBound` and `PolynomialStateExists` give the step for each `F = E(t)`, with no condition that `F` is a function field or that the valuation has rank one.
* `Singularity.T9Assembly.propertyMPseudoLimitStep_of_hypotheses`: `TaylorBound` and `PolynomialStateExists` give `Singularity.PropertyMPseudoLimitStep`.
* `Singularity.T9Assembly.taylorBound_holds`: `TaylorBound` holds. This is `Singularity.T9TaylorBound.exists_taylorBound`.
* `Singularity.T9Assembly.polynomialStateExists_holds`: `PolynomialStateExists` holds. This is `Singularity.PolynomialState.exists_isState_polynomial`, with `D' = D ∪ {t'}`.
* `Singularity.T9Assembly.hasPropertyM_of_isPseudoLimit`: the general form of the step, with no hypothesis.
* `Singularity.T9Assembly.propertyMPseudoLimitStep_holds`: Target T9 holds.

## The proof

This is the proof of Theorem 3.58.7 of the handbook, Steps 1 to 5.

* By `Singularity.T2Transfer.hasPropertyM_of_forall_finset` (rules (U) and (C)), it is enough to find, for each finite set `S` of nonzero elements of `F`, a state of `F` in which each element of `S` is a monomial and `S` is totally ordered by divisibility. This contains the inclusion `A₀ ⊆ R'` of Step 5 and the existence of a state (box E7, the case `S = ∅`).
* Since `F = E(t)`, each `s ∈ S` is `a_s(t) / b_s(t)` with `a_s, b_s ∈ E[X]` (`IntermediateField.mem_adjoin_simple_iff`). Since `s ≠ 0`, both polynomials are not zero. Let `Z` be the set of the `a_s`, the `b_s` and the products `a_s b_{s'}`.
* Step 1. `TaylorBound` for `Z` gives `c₀`, `μ` and `t'`. The property M of `E` gives a state of `E`, and then a later state `(R, D)` in which the elements of `Σ_E` (`Singularity.T9Steps.taylorCoeffs`) are monomials and `Σ_E` is totally ordered by divisibility.
* Step 2. `PolynomialStateExists` for `t'` and `(R, D)` gives the state `(R', D')` of `F`.
* Step 3. `Singularity.T9Steps.div_mem_of_taylor` and `Singularity.T9Steps.inv_div_mem_of_taylor`: each `g(t)` with `g ∈ Z` is `g(c₀)` times a unit of `R'`.
* Steps 4 and 5. `Singularity.T9Steps.isMonomial_and_isTotallyOrdered`.

## What is not proved

* The file does not prove the other claims of Theorem 3.58.7. The claim that `E(t)|E` is immediate is in `T9Immediate.lean`, the comparison with the henselization is in `T9Henselization.lean`, the form for a subfield is in `T9Subfield.lean`, and Corollary 3.58.14 is in `T9Tower.lean`.

## References

* The handbook, Volume 9, Section 3.58 (Lemma 3.58.6 and Theorem 3.58.7) and Section 3.45 (Definition 3.45.2, Proposition 3.45.10 and Lemma 3.45.17).
-/

open Polynomial

namespace Singularity

namespace T9Assembly

universe u

/-- **The Taylor bound of transcendental type** (Volume 9, Lemma 3.58.6 of the handbook). Let `E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. Let `Z` be a finite set of nonzero polynomials over `E`. Then there are indices `ρ < σ` with the following properties. Put `c₀ = c σ`, `μ = c σ - c ρ` and `t' = (t - c₀) / μ`. Then `μ ≠ 0`, `v(t') < 1`, `t'` is transcendental over `E`, and `E(t') = E(t)`. For each `g ∈ Z`, with `g^[i]` the `i`-th Hasse derivative:

* the Taylor formula `g(t) = Σ_{i ≤ deg g} g^[i](c₀) μ^i t'^i` holds;
* `g(c₀) ≠ 0` and `v(g(c₀)) = v(g(t))`;
* `v(g^[i](c₀) μ^i) < v(g(c₀))` for each `i ≥ 1` with `g^[i] ≠ 0`.

The valuation is multiplicative, so `v(t') < 1` is `ν(t') > 0` in additive notation. This is a named hypothesis, not an axiom. -/
def TaylorBound : Prop :=
  ∀ (E F : Type u) [Field E] [Field F] [Algebra E F] (W : ValuationSubring F) (t : F)
    (c : ℕ → E), IsPseudoCauchySeq W (fun n => algebraMap E F (c n)) →
      IsPseudoLimit W (fun n => algebraMap E F (c n)) t → IsTranscendentalType W c →
      ∀ Z : Finset E[X], (∀ g ∈ Z, g ≠ 0) →
        ∃ ρ σ : ℕ, ρ < σ ∧ ∃ (c₀ μ : E) (t' : F), c₀ = c σ ∧ μ = c σ - c ρ ∧
          t' = (t - algebraMap E F c₀) / algebraMap E F μ ∧ μ ≠ 0 ∧ W.valuation t' < 1 ∧
          Transcendental E t' ∧ IntermediateField.adjoin E {t'} = IntermediateField.adjoin E {t} ∧
          ∀ g ∈ Z,
            aeval t g = ∑ i ∈ Finset.range (g.natDegree + 1),
              algebraMap E F ((hasseDeriv i g).eval c₀ * μ ^ i) * t' ^ i ∧
            g.eval c₀ ≠ 0 ∧ W.valuation (algebraMap E F (g.eval c₀)) = W.valuation (aeval t g) ∧
            ∀ i : ℕ, 1 ≤ i → hasseDeriv i g ≠ 0 →
              W.valuation (algebraMap E F ((hasseDeriv i g).eval c₀ * μ ^ i)) <
                W.valuation (algebraMap E F (g.eval c₀))

/-- **The polynomial state** (Volume 9, Lemma 3.45.17 of the handbook for `s = 1`). Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t' ∈ F` be transcendental over `E` with `F = E(t')` and `v(t') < 1`. Let `(R, D)` be a state of `E` for the valuation subring `W.comap (algebraMap E F)`. Then there is a state `(R', D')` of `F` for `W` such that `R` maps into `R'`, `t' ∈ R'`, and each element of `D` maps to an element of `D'`.

In the handbook `R' = R[t']_{(m, t')}`, where `m` is the maximal ideal of `R`. The proof in `Singularity.PolynomialState.exists_isState_polynomial` takes `D' = D ∪ {t'}`. Rule (D) (units of `R` map to units of `R'`) and the units `1 + t' r` with `r ∈ R'` follow from rule (U), so they are not part of the statement. This is a named hypothesis, not an axiom. -/
def PolynomialStateExists : Prop :=
  ∀ (k E F : Type u) [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
    [IsScalarTower k E F] (W : ValuationSubring F) (t' : F),
    IntermediateField.adjoin E {t'} = ⊤ → Transcendental E t' → W.valuation t' < 1 →
      ∀ (R : Subalgebra k E) (D : Finset R), IsState (W.comap (algebraMap E F)) R D →
        ∃ (R' : Subalgebra k F) (D' : Finset R'), IsState W R' D' ∧
          (∀ a ∈ R, algebraMap E F a ∈ R') ∧ t' ∈ R' ∧
          ∀ x ∈ D, ∃ y ∈ D', (y : F) = algebraMap E F x

/-- **The step from the two named hypotheses, in the general form.** Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` with `F = E(t)` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. If `E` has the property M for the restriction of `W`, then `F` has the property M. The proof uses the Taylor bound (`TaylorBound`, Lemma 3.58.6) and the polynomial state (`PolynomialStateExists`, Lemma 3.45.17 for `s = 1`). It does not use that `F` is a function field, that `W` has rank one, or that `W` contains the image of `k`. -/
theorem hasPropertyM_of_hypotheses (h₁ : TaylorBound.{u}) (h₂ : PolynomialStateExists.{u})
    {k E F : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
    [IsScalarTower k E F] (W : ValuationSubring F) (t : F) (c : ℕ → E)
    (hadj : IntermediateField.adjoin E {t} = ⊤)
    (hcs : IsPseudoCauchySeq W (fun n => algebraMap E F (c n)))
    (hlim : IsPseudoLimit W (fun n => algebraMap E F (c n)) t) (htt : IsTranscendentalType W c)
    (hM : HasPropertyM k (W.comap (algebraMap E F))) : HasPropertyM k W := by
  classical
  refine T2Transfer.hasPropertyM_of_forall_finset fun S hS => ?_
  -- Each element of `F = E(t)` is a quotient of two polynomials in `t`.
  have hrep : ∀ s : F, ∃ r q : E[X], s = aeval t r / aeval t q := fun s =>
    (IntermediateField.mem_adjoin_simple_iff E s).mp (by rw [hadj]; exact IntermediateField.mem_top)
  choose num den hnd using hrep
  have hnum0 : ∀ s ∈ S, num s ≠ 0 := by
    intro s hs h0
    apply hS s hs
    rw [hnd s, h0, map_zero, zero_div]
  have hden0 : ∀ s ∈ S, den s ≠ 0 := by
    intro s hs h0
    apply hS s hs
    rw [hnd s, h0, map_zero, div_zero]
  set Z : Finset E[X] := S.image num ∪ S.image den ∪
    (S ×ˢ S).image (fun p => num p.1 * den p.2) with hZ
  have hnumZ : ∀ s ∈ S, num s ∈ Z := fun s hs => by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
  have hdenZ : ∀ s ∈ S, den s ∈ Z := fun s hs => by
    rw [hZ]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
  have hprodZ : ∀ s ∈ S, ∀ s' ∈ S, num s * den s' ∈ Z := fun s hs s' hs' => by
    rw [hZ]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, s'), Finset.mk_mem_product hs hs', rfl⟩)
  have hZ0 : ∀ g ∈ Z, g ≠ 0 := by
    intro g hg
    rw [hZ, Finset.mem_union, Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      exact hnum0 s hs
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hg
      exact hden0 s hs
    · obtain ⟨⟨s, s'⟩, hp, rfl⟩ := Finset.mem_image.mp hg
      rw [Finset.mem_product] at hp
      exact mul_ne_zero (hnum0 s hp.1) (hden0 s' hp.2)
  -- Step 1: the Taylor bound and one use of the property M of `E`.
  obtain ⟨ρ, σ, -, c₀, μ, t', -, -, -, -, hv, htr, hadj', hg⟩ := h₁ E F W t c hcs hlim htt Z hZ0
  obtain ⟨A₀, D₀, h₀⟩ := hM.exists_isState
  obtain ⟨R, D, ⟨hE, -, -⟩, hmonoE, hordE⟩ :=
    hM.2 A₀ D₀ h₀ (T9Steps.taylorCoeffs Z c₀ μ) fun x hx => T9Steps.ne_zero_of_mem_taylorCoeffs hx
  -- Step 2: the polynomial state.
  obtain ⟨R', D', hF, hR, ht', hD⟩ :=
    h₂ k E F W t' (by rw [hadj', hadj]) htr hv R D hE
  -- Step 3: each `g(t)` is `g(c₀)` times a unit of `R'`.
  have hU : T9Steps.IsUnitFactor R' t Z c₀ := by
    intro g hgZ
    obtain ⟨hexp, ha, hval, hlt⟩ := hg g hgZ
    have hle : ∀ i ∈ Finset.range (g.natDegree + 1), (hasseDeriv i g).eval c₀ * μ ^ i ≠ 0 →
        W.valuation (algebraMap E F ((hasseDeriv i g).eval c₀ * μ ^ i)) ≤
          W.valuation (algebraMap E F (g.eval c₀)) := by
      intro i _ hb
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact le_of_eq (by simp)
      · refine (hlt i hi fun h0 => hb ?_).le
        rw [h0, eval_zero, zero_mul]
    have hmem := T9Steps.div_mem_of_taylor hE hR ht' hordE hgZ hexp ha hle
    have hgt : aeval t g ≠ 0 := by
      intro h0
      rw [h0, map_zero, Valuation.zero_iff, map_eq_zero] at hval
      exact ha hval
    exact ⟨ha, hgt, hmem, T9Steps.inv_div_mem_of_taylor hF ha hmem hval⟩
  -- Steps 4 and 5.
  have hmono : ∀ g ∈ Z, IsMonomial R D (g.eval c₀) := fun g hgZ =>
    hmonoE _ (T9Steps.eval_mem_taylorCoeffs hgZ (hg g hgZ).2.1)
  have hcomp : ∀ g ∈ Z, ∀ g' ∈ Z,
      DividesIn R (g.eval c₀) (g'.eval c₀) ∨ DividesIn R (g'.eval c₀) (g.eval c₀) :=
    fun g hgZ g' hg'Z => hordE _ (T9Steps.eval_mem_taylorCoeffs hgZ (hg g hgZ).2.1) _
      (T9Steps.eval_mem_taylorCoeffs hg'Z (hg g' hg'Z).2.1)
  obtain ⟨hmonoS, hordS⟩ := T9Steps.isMonomial_and_isTotallyOrdered hF hR hD hU hmono hcomp
    num den (fun s _ => hnd s) hnumZ hdenZ hprodZ
  exact ⟨R', D', hF, hmonoS, hordS⟩

/-- **Target T9 from the two named hypotheses** (Volume 9, Theorem 3.58.7 of the handbook). The Taylor bound (`TaylorBound`, Lemma 3.58.6) and the polynomial state (`PolynomialStateExists`, Lemma 3.45.17 for `s = 1`) give `Singularity.PropertyMPseudoLimitStep`. This is `hasPropertyM_of_hypotheses`. -/
theorem propertyMPseudoLimitStep_of_hypotheses (h₁ : TaylorBound.{u})
    (h₂ : PolynomialStateExists.{u}) : PropertyMPseudoLimitStep.{u} := by
  intro k E F _ _ _ _ _ _ _ _ W _ _ t c hadj hcs hlim htt hM
  exact hasPropertyM_of_hypotheses h₁ h₂ W t c hadj hcs hlim htt hM

/-! ### The two hypotheses hold -/

/-- **The Taylor bound holds** (Volume 9, Lemma 3.58.6 of the handbook). This is `Singularity.T9TaylorBound.exists_taylorBound` for the indices `ρ₀ < ρ₀ + 1`. -/
theorem taylorBound_holds : TaylorBound.{u} := by
  intro E F _ _ _ W t c hcs hlim htt Z hZ
  obtain ⟨ρ₀, hρ₀⟩ := T9TaylorBound.exists_taylorBound
    (T9Kaplansky.isTranscendentalPseudoLimit_iff.mpr ⟨hcs, hlim, htt⟩) Z hZ
  have h := hρ₀ ρ₀ (ρ₀ + 1) le_rfl (Nat.lt_succ_self ρ₀)
  exact ⟨ρ₀, ρ₀ + 1, Nat.lt_succ_self ρ₀, c (ρ₀ + 1), c (ρ₀ + 1) - c ρ₀,
    (t - algebraMap E F (c (ρ₀ + 1))) / algebraMap E F (c (ρ₀ + 1) - c ρ₀), rfl, rfl, rfl,
    h.ne_zero, h.valuation_lt_one, h.transcendental, h.adjoin_eq, fun g hg =>
      ⟨h.aeval_eq_sum g, h.eval_ne_zero g hg, h.valuation_eval_eq g hg,
        fun i hi _ => h.valuation_term_lt g hg i hi⟩⟩

/-- **The polynomial state exists** (Volume 9, Lemma 3.45.17 of the handbook for `s = 1`). This is `Singularity.PolynomialState.exists_isState_polynomial`, with `D' = D ∪ {t'}`. -/
theorem polynomialStateExists_holds : PolynomialStateExists.{u} := by
  intro k E F _ _ _ _ _ _ _ W t' hadj htr hv R D hR
  classical
  have hgen : ∀ z : F, ∃ p q : E[X], z = aeval t' p / aeval t' q := fun z =>
    (IntermediateField.mem_adjoin_simple_iff E z).mp (by rw [hadj]; exact IntermediateField.mem_top)
  obtain ⟨R', ι, htR, hι, hF⟩ := PolynomialState.exists_isState_polynomial htr hgen hv hR
  refine ⟨R', _, hF, fun a ha => ?_, htR, fun x hx =>
    ⟨ι x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem ι hx), hι x⟩⟩
  rw [← hι ⟨a, ha⟩]
  exact (ι ⟨a, ha⟩).2

/-- **The step of transcendental type, in the general form** (Volume 9, Theorem 3.58.7 of the handbook). Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` with `F = E(t)` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. If `E` has the property M for the restriction of `W`, then `F` has the property M. Here `F` need not be a function field, and `W` need not have rank one. -/
theorem hasPropertyM_of_isPseudoLimit {k E F : Type u} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] (W : ValuationSubring F)
    (t : F) (c : ℕ → E) (hadj : IntermediateField.adjoin E {t} = ⊤)
    (hcs : IsPseudoCauchySeq W (fun n => algebraMap E F (c n)))
    (hlim : IsPseudoLimit W (fun n => algebraMap E F (c n)) t) (htt : IsTranscendentalType W c)
    (hM : HasPropertyM k (W.comap (algebraMap E F))) : HasPropertyM k W :=
  hasPropertyM_of_hypotheses taylorBound_holds polynomialStateExists_holds W t c hadj hcs hlim htt
    hM

/-- **Target T9** (Volume 9, Theorem 3.58.7 of the handbook). `Singularity.PropertyMPseudoLimitStep` holds. -/
theorem propertyMPseudoLimitStep_holds : PropertyMPseudoLimitStep.{u} :=
  propertyMPseudoLimitStep_of_hypotheses taylorBound_holds polynomialStateExists_holds

end T9Assembly

end Singularity
