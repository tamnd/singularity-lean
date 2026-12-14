/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3OneVariableBound
import Singularity.Valuation.T3QuotedInputs
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# The bound from the distances

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It joins Theorem 7.2.15 of Volume 9 of the handbook (Theorem 6.8.12), the claim that each `Λ_i` is finite, to the hypothesis `T3QuotedInputs.IsAnalyticBound` of the perturbation step of Theorem 7.4.19 (Theorem 6.9.9). For this it proves Lemma 3.52.10 (the bound from the distances), with Lemma 3.52.8 (weights) and Lemma 3.52.9 (one variable at a time), on the field `E = k(ζ)`.

## Main results

* `Singularity.T3DistanceBound.hasse`: the Hasse derivative `∂^[α]` of a polynomial in several variables, and `Singularity.T3DistanceBound.coeff_aeval_shift`: the coefficient of `Z ^ α` in `P(s + Z)` is `(∂^[α] P)(s)`.
* `Singularity.T3DistanceBound.valuation_aeval_hasse_mul_le`: Lemma 3.52.9, applied once for each variable, for the polynomials in `ζ`. If `ε_j ≤ v (ζ_j - a)` for each `j` and each `a` in the algebraic closure `K̃_j` of `K_j = k(ζ_l : l ≠ j)`, then `v ((∂^[α] P)(ζ)) * Π_j ε_j ^ α_j ≤ v (P(ζ))`.
* `Singularity.T3DistanceBound.IsWeighted.mul` and `Singularity.T3DistanceBound.IsWeighted.inv`: Lemma 3.52.8, parts 1 and 2, for power series over a valued field.
* `Singularity.T3DistanceBound.taylor`: the Taylor map `T : k(ζ) → k(ζ)[[Z]]` with `T(ζ_i) = ζ_i + Z_i`, for an algebraically independent family `ζ`.
* `Singularity.T3DistanceBound.isAnalyticBound_of_distance`: Lemma 3.52.10. Under the same hypothesis on the `ε_j`, each family `c` with `v (c_i) ≤ ε_i` is an analytic bound for `ζ` in the sense of `T3QuotedInputs.IsAnalyticBound`, for each valuation ring `W` of `Ω` whose valuation is equivalent to `v`.
* `Singularity.T3DistanceBound.exists_isAnalyticBound`: Theorem 7.2.15 and Lemma 3.52.10 together. In the setting of `T3AnalyticBound.exists_pos_le_valuation_sub`, with `[F̂ : F̂^p] = p ^ (m + 1)` and `ζ` algebraically independent over `k`, there are nonzero `c_i` that are an analytic bound for `ζ`, for the valuation ring of `Ω`.

## The proof

For a polynomial `P` over `k`, the coefficient of `Z ^ α` in `P(ζ + Z)` is `(∂^[α] P)(ζ)` (`coeff_aeval_shift`). We have `∂^[α + l e_j] = ∂^[l e_j] ∘ ∂^[α]` when `α_j = 0`. The value `(∂^[l e_j] Q)(ζ)` is the `l`-th Hasse derivative at `ζ_j` of the polynomial `R` in one variable that we get from `Q` when we put `ζ_i` for each variable `i ≠ j`. The coefficients of `R` lie in `K̃_j`. So Lemma 3.52.9 for polynomials (`T3OneVariableBound.valuation_hasseDeriv_eval_mul_le_of_coeff_mem`) gives `v ((∂^[l e_j] Q)(ζ)) * ε_j ^ l ≤ v (Q(ζ))`. An induction on `α` gives the bound for `∂^[α]`. This is the proof of Lemma 3.52.10 in the handbook, read on the polynomials.

The family `ζ` is algebraically independent, so `E = k(ζ)` is the field of fractions of `k[ζ]`. The map `P ↦ P(ζ + Z)` sends each nonzero polynomial to a power series with the constant term `P(ζ) ≠ 0`, which is a unit. So it extends to the Taylor map `T` on `E`. A power series `S` is weighted if `v (s_α) * Π_j ε_j ^ α_j ≤ v (s_0)` for each `α`. Products of weighted series are weighted, and the inverse of a weighted series with `s_0 ≠ 0` is weighted (Lemma 3.52.8). Each element of `E` is a quotient of two polynomials in `ζ`, so `T(g)` is weighted for each `g ∈ E`. This is the bound `ν(∂^[α](g)) ≥ ν(g) - Σ_j α_j Λ_j` on `E`.

The two settings are joined as follows. Theorem 7.2.15 lives in the setting of `Valued Ω ℝ≥0`, and `IsAnalyticBound` takes a valuation ring `W`. The bound is proved for a valuation `v` with values in `ℝ≥0`, and it moves to each `W` whose valuation is equivalent to `v`, for example the valuation ring of `v` itself (`Valuation.isEquiv_valuation_valuationSubring`). The real numbers `Λ_i` become values `v (c_i) ≤ ε_i` of elements of `Ω`. Such elements exist, because the valuation of `Ω` is not trivial.

## The scope

* `IsAnalyticBound` checks the bound on `E = k(ζ)`. By Lemma 3.52.4 this is enough, and the bound on the henselization is not proved here.
* The family `ζ` is algebraically independent over `k` by a hypothesis. In the handbook `ζ` is a transcendence basis of `F^h` over `k`.
* The step from the analytic bound to HR(`E_n`) is `T3PerturbStep.hrWith_of_perturbation`. It also needs Proposition 7.4.18 and the perturbation of generators (Theorem 3.52.6), which are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 3.52: Definition 3.52.3 and Lemmas 3.52.4, 3.52.8, 3.52.9 and 3.52.10.
* The handbook, Volume 9, Section 7.2: Theorem 7.2.15.
* The handbook, Volume 9, Section 7.4: Theorem 7.4.19.
* The handbook, Volume 9, Sections 6.8 and 6.9: Theorems 6.8.12 and 6.9.9.
-/

open scoped NNReal

open MvPolynomial IntermediateField Singularity.T3AxSenTate Singularity.T3ClosurePDegree
  Singularity.T3CompletionDegree

namespace Singularity

namespace T3DistanceBound

section Hasse

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]

/-- **The Hasse derivative in several variables.** The additive map `∂^[α]` on the polynomials in the variables `σ`, with `∂^[α](Z ^ β) = (β choose α) Z ^ (β - α)`, where `(β choose α) = Π_i (β_i choose α_i)`. If `α ≤ β` fails, then `(β choose α) = 0`. -/
noncomputable def hasse (α : σ →₀ ℕ) : MvPolynomial σ R →+ MvPolynomial σ R :=
  (Finsupp.liftAddHom fun β =>
    (monomial (β - α) : R →ₗ[R] MvPolynomial σ R).toAddMonoidHom.comp
      (AddMonoidHom.mulRight ((∏ i, (β i).choose (α i) : ℕ) : R))).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := R) (M := σ →₀ ℕ)).toAddMonoidHom

omit [DecidableEq σ] in
theorem hasse_monomial (α β : σ →₀ ℕ) (c : R) :
    hasse α (monomial β c) = monomial (β - α) (c * ((∏ i, (β i).choose (α i) : ℕ) : R)) := by
  show Finsupp.liftAddHom _ (Finsupp.single β c) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

/-- **The Hasse derivative of order `0` is the identity.** -/
theorem hasse_zero (P : MvPolynomial σ R) : hasse 0 P = P := by
  induction P using MvPolynomial.induction_on' with
  | monomial β c => simp [hasse_monomial]
  | add p q hp hq => rw [map_add, hp, hq]

omit [Fintype σ] [DecidableEq σ] in
/-- **Two monomials with the same coefficient.** If the coefficient is not `0`, then the exponents are equal. -/
theorem monomial_eq_monomial_of {β γ : σ →₀ ℕ} {c : R} (h : c ≠ 0 → β = γ) :
    monomial β c = monomial γ c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [h hc]

/-- **The Hasse derivative of `P * Z_i`.** We have `∂^[α](P Z_i) = ∂^[α](P) Z_i + ∂^[α - e_i](P)`, where the last term is `0` when `α_i = 0`. -/
theorem hasse_mul_X (α : σ →₀ ℕ) (i : σ) (P : MvPolynomial σ R) :
    hasse α (P * X i) = hasse α P * X i +
      if α i = 0 then 0 else hasse (α - Finsupp.single i 1) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial β c =>
    simp only [X, monomial_mul_monomial, mul_one, hasse_monomial]
    split_ifs with h
    · rw [add_zero]
      have hexp : β + Finsupp.single i 1 - α = β - α + Finsupp.single i 1 := by
        ext j
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with hj <;> subst_vars <;> omega
      have hP : (∏ j, ((β + Finsupp.single i 1 : σ →₀ ℕ) j).choose (α j)) =
          ∏ j, (β j).choose (α j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj
          simp [h]
        · simp [Ne.symm hj]
      rw [hexp, hP]
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_one_of_ne_zero h
      have hprod : (∏ j, ((β + Finsupp.single i 1 : σ →₀ ℕ) j).choose (α j)) =
          (∏ j, (β j).choose (α j)) +
            ∏ j, (β j).choose ((α - Finsupp.single i 1 : σ →₀ ℕ) j) := by
        rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
          Fintype.prod_eq_mul_prod_compl i]
        have h1 : ∏ j ∈ ({i}ᶜ : Finset σ),
            ((β + Finsupp.single i 1 : σ →₀ ℕ) j).choose (α j) =
            ∏ j ∈ ({i}ᶜ : Finset σ), (β j).choose (α j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_compl, Finset.mem_singleton] at hj
          simp [Ne.symm hj]
        have h2 : ∏ j ∈ ({i}ᶜ : Finset σ),
            (β j).choose ((α - Finsupp.single i 1 : σ →₀ ℕ) j) =
            ∏ j ∈ ({i}ᶜ : Finset σ), (β j).choose (α j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_compl, Finset.mem_singleton] at hj
          simp [Ne.symm hj]
        rw [h1, h2, ← add_mul]
        congr 1
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_tsub,
          Pi.sub_apply, ha, Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ', add_comm]
      rw [hprod, Nat.cast_add, mul_add, map_add (monomial (β + Finsupp.single i 1 - α))]
      congr 1
      · refine monomial_eq_monomial_of fun hne => ?_
        have hle : α i ≤ β i := by
          by_contra hlt
          apply hne
          rw [Fintype.prod_eq_mul_prod_compl i, Nat.choose_eq_zero_of_lt (by omega)]
          simp
        ext j
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with hj <;> subst_vars <;> omega
      · refine monomial_eq_monomial_of fun _ => ?_
        ext j
        simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_apply]
        split_ifs with hj <;> subst_vars <;> omega
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add, add_mul]
    split_ifs
    · simp only [add_zero]
    · rw [map_add]
      abel

/-- **The Hasse derivatives in different variables compose.** If `α_j = 0`, then `∂^[l e_j + α] = ∂^[l e_j] ∘ ∂^[α]`. -/
theorem hasse_single_add {α : σ →₀ ℕ} {j : σ} (hj : α j = 0) (l : ℕ) (P : MvPolynomial σ R) :
    hasse (Finsupp.single j l + α) P = hasse (Finsupp.single j l) (hasse α P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [hasse_monomial, hasse_monomial, hasse_monomial, tsub_tsub, add_comm α, mul_assoc,
      ← Nat.cast_mul, ← Finset.prod_mul_distrib]
    congr 3
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = j
    · subst hi
      simp [hj]
    · simp [Ne.symm hi]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]

/-- **The Taylor coefficients.** Let `S` be an algebra over `R`, and let `s ∈ S ^ σ`. The coefficient of `Z ^ α` in `P(s + Z)` is `(∂^[α] P)(s)`. -/
theorem coeff_aeval_shift {S : Type*} [CommSemiring S] [Algebra R S] (s : σ → S)
    (P : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (aeval (fun i => C (s i) + X i) P : MvPolynomial σ S).coeff α = aeval s (hasse α P) := by
  induction P using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C, C_apply, hasse_monomial]
    by_cases hα : α = 0
    · subst hα
      simp
    · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra h
        exact hα (Finsupp.ext fun i => not_not.1 fun hne => h ⟨i, hne⟩)
      rw [ite_eq_right (Ne.symm hα), Finset.prod_eq_zero (Finset.mem_univ i)
        (Nat.choose_eq_zero_of_lt (by simp; omega))]
      simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have e1 : (aeval (fun i => C (s i) + X i) (p * X i) : MvPolynomial σ S) =
        C (s i) * aeval (fun i => C (s i) + X i) p + aeval (fun i => C (s i) + X i) p * X i := by
      rw [map_mul, aeval_X, mul_add, mul_comm _ (C (s i))]
    rw [e1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_mul_X',
      hasse_mul_X, map_add, map_mul (aeval s), aeval_X, hp, mul_comm (s i)]
    by_cases h : α i = 0
    · rw [ite_eq_right (by simpa using h), ite_eq_left h, map_zero, add_zero]
    · rw [ite_eq_left (by simpa using h), ite_eq_right h, hp]

end Hasse

section OneVariable

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

omit [IsAlgClosed Ω] in
/-- **The field `K̃_j` contains `k` and the `ζ_i` with `i ≠ j`.** -/
theorem mem_algClosure_genField {k : Subfield Ω} {m : ℕ} (z : Fin m → Ω) {x : Ω}
    (hx : x ∈ genField k z) : x ∈ algClosure (genField k z) :=
  mem_algebraicClosure_iff'.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : genField k z)))

/-- **One variable at a time, for polynomials in `ζ`** (Volume 9, Lemma 3.52.9 of the handbook, for the elements of `k[ζ]`). Let `ε ≤ v (ζ_j - a)` for each `a` in the algebraic closure `K̃_j` of `K_j = k(ζ_l : l ≠ j)` in `Ω`. Then `v ((∂^[l e_j] P)(ζ)) * ε ^ l ≤ v (P(ζ))` for each polynomial `P` over `k` and each `l`. -/
theorem valuation_aeval_hasse_single_mul_le {k : Subfield Ω} {m : ℕ} (ζ : Fin (m + 1) → Ω)
    (j : Fin (m + 1)) {ε : ℝ≥0}
    (hε : ∀ a ∈ algClosure (genField k fun l : Fin m => ζ (j.succAbove l)), ε ≤ w (ζ j - a))
    (P : MvPolynomial (Fin (m + 1)) k) (l : ℕ) :
    w (aeval ζ (hasse (Finsupp.single j l) P)) * ε ^ l ≤ w (aeval ζ P) := by
  classical
  set K := algClosure (genField k fun l : Fin m => ζ (j.succAbove l)) with hK
  set u : Fin (m + 1) → Polynomial Ω := Function.update (fun i => Polynomial.C (ζ i)) j
    Polynomial.X with hu
  set R : Polynomial Ω := aeval u P with hR
  -- `R(ζ_j) = P(ζ)`.
  have hR0 : ∀ Q : MvPolynomial (Fin (m + 1)) k, (aeval u Q).eval (ζ j) = aeval ζ Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X, aeval_X, hu]
      by_cases hi : i = j
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
  -- The Hasse derivative of `R` at `ζ_j`.
  have hRd : ∀ Q : MvPolynomial (Fin (m + 1)) k,
      (Polynomial.hasseDeriv l (aeval u Q)).eval (ζ j) =
        aeval ζ (hasse (Finsupp.single j l) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | monomial β c =>
      have hprod : aeval u (monomial β c) = Polynomial.monomial (β j)
          (algebraMap k Ω c * ∏ i ∈ ({j}ᶜ : Finset (Fin (m + 1))), ζ i ^ β i) := by
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fintype.prod_eq_mul_prod_compl j, Polynomial.algebraMap_apply]
        have : ∏ i ∈ ({j}ᶜ : Finset (Fin (m + 1))), u i ^ β i =
            Polynomial.C (∏ i ∈ ({j}ᶜ : Finset (Fin (m + 1))), ζ i ^ β i) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_compl, Finset.mem_singleton] at hi
          rw [hu, Function.update_of_ne hi, map_pow]
        rw [this, hu, Function.update_self, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
        ring
      have hch : (∏ i, (β i).choose (Finsupp.single j l i)) = (β j).choose l := by
        rw [Fintype.prod_eq_single j]
        · simp
        · intro i hi
          simp [Ne.symm hi]
      have hrest : ∏ i ∈ ({j}ᶜ : Finset (Fin (m + 1))), ζ i ^ (β - Finsupp.single j l) i =
          ∏ i ∈ ({j}ᶜ : Finset (Fin (m + 1))), ζ i ^ β i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_compl, Finset.mem_singleton] at hi
        simp [Ne.symm hi]
      rw [hprod, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, hasse_monomial, hch,
        aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fintype.prod_eq_mul_prod_compl j, hrest, map_mul, map_natCast]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      ring
    | add p q hp hq =>
      rw [map_add, map_add, Polynomial.eval_add, hp, hq, map_add, map_add]
  -- The coefficients of `R` lie in `K̃_j`.
  have hkK : ∀ a : k, algebraMap k Ω a ∈ K := fun a =>
    mem_algClosure_genField _ (Subfield.subset_closure (Or.inl a.2))
  have hζK : ∀ i, i ≠ j → ζ i ∈ K := by
    intro i hi
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hi
    exact mem_algClosure_genField _ (Subfield.subset_closure (Or.inr ⟨l', rfl⟩))
  have hlift : ∀ Q : MvPolynomial (Fin (m + 1)) k, aeval u Q ∈ Polynomial.lifts K.subtype := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, Polynomial.algebraMap_apply]
      exact Polynomial.C_mem_lifts K.subtype ⟨_, hkK a⟩
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      refine mul_mem hp ?_
      by_cases hi : i = j
      · subst hi
        rw [hu, Function.update_self]
        exact Polynomial.X_mem_lifts _
      · rw [hu, Function.update_of_ne hi]
        exact Polynomial.C_mem_lifts K.subtype ⟨_, hζK i hi⟩
  have hcoeff : ∀ n, R.coeff n ∈ K := by
    intro n
    obtain ⟨x, hx⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 (hlift P) n
    rw [hR, ← hx]
    exact x.2
  have key := T3OneVariableBound.valuation_hasseDeriv_eval_mul_le_of_coeff_mem (w := w)
    (fun x hx => T3AnalyticBound.mem_algClosure_of_isIntegral hx) hε hcoeff l
  rwa [hR, hRd, hR0] at key

/-- **The bound for the polynomials in `ζ`** (Volume 9, Lemma 3.52.10 of the handbook, for the elements of `k[ζ]`, from Lemma 3.52.9 applied once for each variable). Let `ε_j ≤ v (ζ_j - a)` for each `j` and each `a` in the algebraic closure `K̃_j` of `K_j = k(ζ_l : l ≠ j)` in `Ω`. Then `v ((∂^[α] P)(ζ)) * Π_j ε_j ^ α_j ≤ v (P(ζ))` for each polynomial `P` over `k` and each `α`. In additive notation, `ν(∂^[α](g)) ≥ ν(g) - Σ_j α_j Λ_j` for `g ∈ k[ζ]`. -/
theorem valuation_aeval_hasse_mul_le {k : Subfield Ω} {m : ℕ} (ζ : Fin (m + 1) → Ω)
    {ε : Fin (m + 1) → ℝ≥0}
    (hε : ∀ j, ∀ a ∈ algClosure (genField k fun l : Fin m => ζ (j.succAbove l)),
      ε j ≤ w (ζ j - a))
    (α : Fin (m + 1) →₀ ℕ) (P : MvPolynomial (Fin (m + 1)) k) :
    w (aeval ζ (hasse α P)) * ∏ i, ε i ^ α i ≤ w (aeval ζ P) := by
  induction α using Finsupp.induction generalizing P with
  | zero => simp [hasse_zero]
  | single_add j l α hj hl ih =>
    rw [Finsupp.notMem_support_iff] at hj
    rw [hasse_single_add hj]
    have hp : ∏ i, ε i ^ (Finsupp.single j l + α) i = ε j ^ l * ∏ i, ε i ^ α i := by
      simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_eq_single j fun i hi => by simp [Ne.symm hi]]
      simp
    rw [hp, ← mul_assoc]
    calc w (aeval ζ (hasse (Finsupp.single j l) (hasse α P))) * ε j ^ l * ∏ i, ε i ^ α i
        ≤ w (aeval ζ (hasse α P)) * ∏ i, ε i ^ α i :=
          mul_le_mul_of_nonneg_right
            (valuation_aeval_hasse_single_mul_le w ζ j (hε j) _ l) zero_le
      _ ≤ w (aeval ζ P) := ih P

end OneVariable

section Weighted

variable {σ K : Type*} [Fintype σ] [Field K] (μ : Valuation K ℝ≥0) (ε : σ → ℝ≥0)

/-- **A weighted power series.** The power series `S` is weighted for the valuation `μ` and the weights `ε` if `μ (s_α) * Π_i ε_i ^ α_i ≤ μ (s_0)` for each `α`. In the additive notation of Lemma 3.52.8 of the handbook, this is `‖S‖ ≥ μ(s_0)` for the weights `Λ_i` that correspond to `ε_i`. -/
def IsWeighted (S : MvPowerSeries σ K) : Prop :=
  ∀ α : σ →₀ ℕ, μ (MvPowerSeries.coeff α S) * ∏ i, ε i ^ α i ≤ μ (MvPowerSeries.constantCoeff S)

variable {μ ε}

omit [Fintype σ] in
theorem prod_pow_add [Fintype σ] (β γ : σ →₀ ℕ) :
    ∏ i, ε i ^ (β + γ) i = (∏ i, ε i ^ β i) * ∏ i, ε i ^ γ i := by
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- **Products of weighted series** (Volume 9, Lemma 3.52.8, part 1, of the handbook). -/
theorem IsWeighted.mul {S S' : MvPowerSeries σ K} (h : IsWeighted μ ε S)
    (h' : IsWeighted μ ε S') : IsWeighted μ ε (S * S') := by
  classical
  intro α
  rw [MvPowerSeries.coeff_mul, map_mul MvPowerSeries.constantCoeff, map_mul μ]
  rcases eq_or_ne (∏ i, ε i ^ α i) 0 with h0 | h0
  · rw [h0, mul_zero]
    exact zero_le
  rw [← le_div_iff₀ (pos_iff_ne_zero.2 h0)]
  refine Valuation.map_sum_le _ fun x hx => ?_
  have hx' : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [le_div_iff₀ (pos_iff_ne_zero.2 h0), map_mul, ← hx', prod_pow_add, mul_mul_mul_comm]
  exact mul_le_mul' (h x.1) (h' x.2)

/-- **The inverse of a weighted series** (Volume 9, Lemma 3.52.8, part 2, of the handbook). If `S` is weighted and `s_0 ≠ 0`, then `S⁻¹` is weighted. -/
theorem IsWeighted.inv {S : MvPowerSeries σ K} (h : IsWeighted μ ε S)
    (h0 : MvPowerSeries.constantCoeff S ≠ 0) : IsWeighted μ ε S⁻¹ := by
  classical
  intro α
  rw [MvPowerSeries.constantCoeff_inv, map_inv₀]
  have hμ0 : μ (MvPowerSeries.constantCoeff S) ≠ 0 := (Valuation.ne_zero_iff μ).2 h0
  induction α using WellFoundedLT.induction
  rename_i α ih
  rw [MvPowerSeries.coeff_inv]
  split_ifs with hα
  · subst hα
    simp
  rw [map_mul, Valuation.map_neg, map_inv₀, mul_assoc]
  refine mul_le_of_le_one_right zero_le ?_
  rcases eq_or_ne (∏ i, ε i ^ α i) 0 with hw | hw
  · rw [hw, mul_zero]
    exact zero_le
  rw [← le_div_iff₀ (pos_iff_ne_zero.2 hw)]
  refine Valuation.map_sum_le _ fun x hx => ?_
  have hx' : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  split_ifs with hlt
  · rw [le_div_iff₀ (pos_iff_ne_zero.2 hw), map_mul, ← hx', prod_pow_add, mul_mul_mul_comm,
      ← mul_inv_cancel₀ hμ0]
    exact mul_le_mul' (h x.1) (ih x.2 hlt)
  · rw [map_zero]
    exact zero_le

end Weighted

section Taylor

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (k) in
omit [Fintype σ] [DecidableEq σ] in
/-- **The generators of `E = k(ζ)`.** The element `ζ_i` as an element of `E`. -/
def gen (ζ : σ → Ω) (i : σ) : adjoin k (Set.range ζ) :=
  ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩

omit [Fintype σ] [DecidableEq σ] in
theorem coe_aeval_gen (ζ : σ → Ω) (P : MvPolynomial σ k) :
    ((aeval (gen k ζ) P : adjoin k (Set.range ζ)) : Ω) = aeval ζ P :=
  MvPolynomial.comp_aeval_apply (gen k ζ) (adjoin k (Set.range ζ)).val P

/-- **The Taylor map on polynomials.** The map `P ↦ P(ζ + Z)` from the polynomials over `k` to the power series over `E = k(ζ)`. -/
noncomputable def taylorPoly (ζ : σ → Ω) :
    MvPolynomial σ k →ₐ[k] MvPowerSeries σ (adjoin k (Set.range ζ)) :=
  ((MvPolynomial.coeToMvPowerSeries.algHom (adjoin k (Set.range ζ))).restrictScalars k).comp
    (aeval fun i => C (gen k ζ i) + X i)

theorem coeff_taylorPoly (ζ : σ → Ω) (P : MvPolynomial σ k) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (taylorPoly ζ P) = aeval (gen k ζ) (hasse α P) := by
  rw [← coeff_aeval_shift]
  rfl

theorem constantCoeff_taylorPoly (ζ : σ → Ω) (P : MvPolynomial σ k) :
    MvPowerSeries.constantCoeff (taylorPoly ζ P) = aeval (gen k ζ) P := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorPoly, hasse_zero]

variable {ζ : σ → Ω} (hζ : AlgebraicIndependent k ζ)

include hζ in
theorem isUnit_taylorPoly (y : nonZeroDivisors (MvPolynomial σ k)) :
    IsUnit (taylorPoly ζ (y : MvPolynomial σ k)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorPoly]
  refine Ne.isUnit fun h0 => nonZeroDivisors.coe_ne_zero y ?_
  have h1 : aeval ζ (y : MvPolynomial σ k) = 0 := by
    rw [← coe_aeval_gen, h0, ZeroMemClass.coe_zero]
  exact (algebraicIndependent_iff_injective_aeval.1 hζ) (h1.trans (map_zero _).symm)

/-- **The Taylor map** (Volume 9, Section 3.52 of the handbook). Let `ζ` be algebraically independent over `k`, and let `E = k(ζ)`. The homomorphism of `k`-algebras `T : E → E[[Z]]` with `T(ζ_i) = ζ_i + Z_i`. Its coefficients are the Hasse derivatives of `E`. -/
noncomputable def taylor : adjoin k (Set.range ζ) →ₐ[k] MvPowerSeries σ (adjoin k (Set.range ζ)) :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial σ k))
    (S := FractionRing (MvPolynomial σ k)) (f := taylorPoly ζ) (isUnit_taylorPoly hζ)).comp
    hζ.reprField

omit [Fintype σ] [DecidableEq σ] in
theorem reprField_aeval (P : MvPolynomial σ k) :
    hζ.reprField (aeval (gen k ζ) P) = algebraMap _ (FractionRing (MvPolynomial σ k)) P := by
  have : hζ.aevalEquivField (algebraMap _ _ P) = aeval (gen k ζ) P :=
    Subtype.ext (by rw [hζ.aevalEquivField_algebraMap_apply_coe, coe_aeval_gen])
  rw [← this]
  exact hζ.aevalEquivField.symm_apply_apply _

theorem taylor_aeval (P : MvPolynomial σ k) :
    taylor hζ (aeval (gen k ζ) P) = taylorPoly ζ P := by
  rw [taylor, AlgHom.comp_apply, reprField_aeval, IsLocalization.liftAlgHom_apply,
    IsLocalization.lift_eq]
  rfl

theorem taylor_gen (i : σ) : taylor hζ (gen k ζ i) = MvPowerSeries.C (gen k ζ i) + MvPowerSeries.X i := by
  have h := taylor_aeval hζ (X i)
  rw [aeval_X] at h
  rw [h]
  simp [taylorPoly]

/-- **The Taylor map of a quotient.** Each `g ∈ E` is `a(ζ) / b(ζ)` for polynomials `a` and `b ≠ 0`, and then `T(g) = T(a(ζ)) T(b(ζ))⁻¹`. -/
theorem exists_taylor_eq (g : adjoin k (Set.range ζ)) :
    ∃ a b : MvPolynomial σ k, aeval ζ b ≠ 0 ∧ (g : Ω) = aeval ζ a / aeval ζ b ∧
      taylor hζ g = taylorPoly ζ a * (taylorPoly ζ b)⁻¹ := by
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k)
    (hζ.reprField g)
  have hb0 : aeval (gen k ζ) b ≠ 0 := by
    intro h0
    have : aeval ζ b = 0 := by rw [← coe_aeval_gen, h0, ZeroMemClass.coe_zero]
    exact nonZeroDivisors.ne_zero hb
      ((algebraicIndependent_iff_injective_aeval.1 hζ) (this.trans (map_zero _).symm))
  have hg : g = aeval (gen k ζ) a / aeval (gen k ζ) b := by
    have : g = hζ.aevalEquivField (hζ.reprField g) := (hζ.aevalEquivField.apply_symm_apply g).symm
    rw [this, ← hx, map_div₀]
    congr 1 <;> exact Subtype.ext (by rw [hζ.aevalEquivField_algebraMap_apply_coe, coe_aeval_gen])
  refine ⟨a, b, by rwa [← coe_aeval_gen, Ne, ZeroMemClass.coe_eq_zero], ?_, ?_⟩
  · rw [hg, IntermediateField.coe_div, coe_aeval_gen, coe_aeval_gen]
  · have hc : MvPowerSeries.constantCoeff (taylorPoly ζ b) ≠ 0 := by
      rwa [constantCoeff_taylorPoly]
    have hmul : taylor hζ g * taylorPoly ζ b = taylorPoly ζ a := by
      rw [hg, ← taylor_aeval hζ b, ← map_mul, div_mul_cancel₀ _ hb0, taylor_aeval]
    rw [← hmul, mul_assoc, MvPowerSeries.mul_inv_cancel _ hc, mul_one]

theorem constantCoeff_taylor (g : adjoin k (Set.range ζ)) :
    MvPowerSeries.constantCoeff (taylor hζ g) = g := by
  obtain ⟨a, b, hb, hg, hT⟩ := exists_taylor_eq hζ g
  rw [hT, map_mul, MvPowerSeries.constantCoeff_inv, constantCoeff_taylorPoly,
    constantCoeff_taylorPoly]
  apply Subtype.ext
  rw [hg, IntermediateField.coe_mul, IntermediateField.coe_inv, coe_aeval_gen, coe_aeval_gen,
    div_eq_mul_inv]

end Taylor

section Bound

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

/-- **The bound from the distances** (Volume 9, Lemma 3.52.10 of the handbook, on `E = k(ζ)`, with Lemmas 3.52.8 and 3.52.9). Let `ζ` be algebraically independent over a subfield `k` of the algebraically closed field `Ω`, and let `v` be a valuation of `Ω` with values in `ℝ≥0`. Let `ε_j ≤ v (ζ_j - a)` for each `j` and each `a` in the algebraic closure `K̃_j` of `K_j = k(ζ_l : l ≠ j)`. Let `W` be a valuation ring of `Ω` whose valuation is equivalent to `v`, and let `v (c_i) ≤ ε_i` for each `i`. Then the values of `c` are an analytic bound for `ζ`. In additive notation, `Λ_j = sup_{a ∈ K̃_j} ν(ζ_j - a) ≤ ν(c_j)`, and `(ν(c_0), ..., ν(c_m))` is a bound. -/
theorem isAnalyticBound_of_distance {k : Subfield Ω} {m : ℕ} {ζ : Fin (m + 1) → Ω}
    (hζ : AlgebraicIndependent k ζ) {ε : Fin (m + 1) → ℝ≥0}
    (hε : ∀ j, ∀ a ∈ algClosure (genField k fun l : Fin m => ζ (j.succAbove l)),
      ε j ≤ w (ζ j - a))
    (W : ValuationSubring Ω) (hW : w.IsEquiv W.valuation) {c : Fin (m + 1) → Ω}
    (hc : ∀ i, w (c i) ≤ ε i) : T3QuotedInputs.IsAnalyticBound k W ζ c := by
  classical
  set μ : Valuation (adjoin k (Set.range ζ)) ℝ≥0 := w.comap (adjoin k (Set.range ζ)).val.toRingHom
  have hpoly : ∀ P : MvPolynomial (Fin (m + 1)) k, IsWeighted μ ε (taylorPoly ζ P) := by
    intro P α
    rw [coeff_taylorPoly, constantCoeff_taylorPoly]
    show w ((aeval (gen k ζ) (hasse α P) : adjoin k (Set.range ζ)) : Ω) * _ ≤
      w ((aeval (gen k ζ) P : adjoin k (Set.range ζ)) : Ω)
    rw [coe_aeval_gen, coe_aeval_gen]
    exact valuation_aeval_hasse_mul_le w ζ hε α P
  refine ⟨taylor hζ, fun i => taylor_gen hζ i, fun g α => ?_⟩
  obtain ⟨a, b, hb, -, hT⟩ := exists_taylor_eq hζ g
  have hb0 : MvPowerSeries.constantCoeff (taylorPoly ζ b) ≠ 0 := by
    rw [constantCoeff_taylorPoly]
    intro h0
    exact hb (by rw [← coe_aeval_gen, h0, ZeroMemClass.coe_zero])
  have hw : IsWeighted μ ε (taylor hζ g) := by
    rw [hT]
    exact (hpoly a).mul ((hpoly b).inv hb0)
  have h1 := hw α
  rw [constantCoeff_taylor] at h1
  change w ((MvPowerSeries.coeff α (taylor hζ g) : adjoin k (Set.range ζ)) : Ω) *
    ∏ i, ε i ^ α i ≤ w (g : Ω) at h1
  have h2 : w (((MvPowerSeries.coeff α (taylor hζ g) : adjoin k (Set.range ζ)) : Ω) *
      ∏ i, c i ^ α i) ≤ w (g : Ω) := by
    rw [map_mul, map_prod]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun i _ => ?_) zero_le) h1
    rw [map_pow]
    exact pow_le_pow_left₀ zero_le (hc i) _
  have h3 := (hW _ _).1 h2
  simpa only [map_mul, map_prod, map_pow] using h3

end Bound

section Theorem7215

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [hv : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **Small values.** For each `ε > 0` there is `c ≠ 0` in `Ω` with `v (c) ≤ ε`, since the valuation is not trivial. -/
theorem exists_ne_zero_valuation_le {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c : Ω, c ≠ 0 ∧ Valued.v c ≤ ε := by
  obtain ⟨x, hx0, hx1⟩ := hv.exists_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hx1
  exact ⟨x ^ n, pow_ne_zero _ hx0, by rw [map_pow]; exact hn.le⟩

variable [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **Theorem 7.2.15 gives an analytic bound** (Volume 9, Theorem 7.2.15 of the handbook, which is Theorem 6.8.12, with Lemma 3.52.10). Let `Ω` be an algebraically closed complete valued field of characteristic `p` with values in `ℝ≥0` and a valuation that is not trivial. Let `k ≤ F` be subfields with `k` perfect and a valuation of `F` that is not trivial, and let `ζ = (ζ_0, ..., ζ_m)` be a family in the closure `F̂` of `F`, algebraically independent over `k`, such that `F` is algebraic over `k(ζ)`. Assume `[F̂ : F̂^p] = p ^ (m + 1)`. Let `W` be a valuation ring of `Ω` whose valuation is equivalent to the valuation of `Ω`. Then there are nonzero `c_0, ..., c_m ∈ Ω` whose values are an analytic bound for `ζ`, in the sense of `T3QuotedInputs.IsAnalyticBound`. This is the hypothesis on `c` of `T3PerturbStep.hrWith_of_perturbation`. -/
theorem exists_isAnalyticBound {k F : Subfield Ω} (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {m : ℕ}
    (ζ : Fin (m + 1) → Ω) (hζ : AlgebraicIndependent k ζ) (hkF : k ≤ F)
    (hζF : ∀ j, ζ j ∈ F.topologicalClosure) (hFζ : F ≤ algClosure (genField k ζ))
    (hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hd : pDegree F.topologicalClosure p = p ^ (m + 1)) (W : ValuationSubring Ω)
    (hW : (Valued.v : Valuation Ω ℝ≥0).IsEquiv W.valuation) :
    ∃ c : Fin (m + 1) → Ω, (∀ i, c i ≠ 0) ∧ T3QuotedInputs.IsAnalyticBound k W ζ c := by
  choose ε hε0 hε using fun i =>
    T3AnalyticBound.exists_pos_le_valuation_sub hk ζ hkF hζF hFζ hFv hd i
  choose c hc0 hc using fun i => exists_ne_zero_valuation_le (Ω := Ω) (hε0 i)
  exact ⟨c, hc0, isAnalyticBound_of_distance Valued.v hζ hε W hW hc⟩

/-- **Theorem 7.2.15 gives an analytic bound for the valuation ring of `Ω`.** The case of `exists_isAnalyticBound` where `W` is the valuation ring of the valuation of `Ω`. -/
theorem exists_isAnalyticBound_valuationSubring {k F : Subfield Ω}
    (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {m : ℕ} (ζ : Fin (m + 1) → Ω)
    (hζ : AlgebraicIndependent k ζ) (hkF : k ≤ F) (hζF : ∀ j, ζ j ∈ F.topologicalClosure)
    (hFζ : F ≤ algClosure (genField k ζ)) (hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hd : pDegree F.topologicalClosure p = p ^ (m + 1)) :
    ∃ c : Fin (m + 1) → Ω, (∀ i, c i ≠ 0) ∧
      T3QuotedInputs.IsAnalyticBound k (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c :=
  exists_isAnalyticBound hk ζ hζ hkF hζF hFζ hFv hd _
    (Valuation.isEquiv_valuation_valuationSubring _)

end Theorem7215

end T3DistanceBound

end Singularity
