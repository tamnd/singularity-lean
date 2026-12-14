/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3AnalyticBound

/-!
# The bound for one variable at a time, for polynomials

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree, on the completion and its `p`-degree. It proves Lemma 3.52.9 of Volume 9 of the handbook (one variable at a time) for the elements of `K_i[ζ_i]`, and it joins it to Theorem 7.2.15 (Theorem 6.8.12), the claim that each `Λ_i` is finite.

Let `Ω` be an algebraically closed field with a valuation `w` with values in `ℝ≥0`. In the multiplicative notation of the repository, the bound `ν(∂^[l](g)) ≥ ν(g) - l Λ` of the handbook is `w (∂^[l] g) * ε ^ l ≤ w g`, where `ε` corresponds to `Λ`. For a polynomial `f` in one variable, the Hasse derivative of order `l` is `Polynomial.hasseDeriv l f`.

## Main results

* `Singularity.T3OneVariableBound.valuation_coeff_taylor_mul_le`: let `f` be a polynomial over `Ω`, let `ζ ∈ Ω` and let `ε ≥ 0` with `ε ≤ w (ζ - a)` for each root `a` of `f`. Then the coefficients of `f (X + ζ)` satisfy `w (coeff l) * ε ^ l ≤ w (f ζ)`.
* `Singularity.T3OneVariableBound.valuation_hasseDeriv_eval_mul_le`: Lemma 3.52.9 for polynomials. With the same hypotheses, `w ((∂^[l] f) ζ) * ε ^ l ≤ w (f ζ)` for each `l`.
* `Singularity.T3OneVariableBound.valuation_hasseDeriv_eval_mul_le_of_coeff_mem`: the same bound when the coefficients of `f` lie in a subfield `K̃` of `Ω` that contains each element of `Ω` that is algebraic over it, and `ε ≤ w (ζ - a)` for each `a ∈ K̃`.
* `Singularity.T3OneVariableBound.exists_pos_valuation_hasseDeriv_eval_mul_le`: Theorem 7.2.15 and Lemma 3.52.9 for polynomials together. If `[F̂ : F̂^p] = p ^ (m + 1)`, then for each `i` there is `ε > 0` such that `v ((∂^[l] f) ζ_i) * ε ^ l ≤ v (f ζ_i)` for each `l` and each polynomial `f` with coefficients in the algebraic closure `K̃_i` of `K_i = k(ζ_j : j ≠ i)` in `Ω`.

## The proof

Let `B` be the set of the polynomials `h` with `w (h_l) * ε ^ l ≤ w (h_0)` for each `l`. This is the condition `‖h‖ ≥ μ(h_0)` of Lemma 3.52.8 for the weight `Λ`. The set `B` contains the constants, and it contains `X + C b` when `ε ≤ w b`. The set `B` is closed under products: the coefficient of `X ^ l` in a product is a sum of products `h_j h'_(l - j)`, and the valuation of a sum is at most the maximum of the valuations of its terms. Factor `f = c ∏ (X - a)` over the roots `a` of `f` in `Ω`. Then `f (X + ζ) = c ∏ (X + (ζ - a))`, and each factor is in `B`. So `f (X + ζ)` is in `B`. Its coefficient of `X ^ l` is `(∂^[l] f) ζ`, and its constant term is `f ζ` (`Polynomial.taylor_coeff`). This is the claim. For the last two results, each root of a polynomial with coefficients in `K̃` is algebraic over `K̃`, so it lies in `K̃`.

## The scope

* The handbook proves Lemma 3.52.9 for each element `g` of `E = k(ζ)`, by Lemma 3.52.8, part 3, on quotients. This file proves it for the elements of `K_i[ζ_i]` and, more generally, for the polynomials in `ζ_i` with coefficients in `K̃_i`. The extension to quotients, Lemma 3.52.10 (the bound `Λ` for all the variables together) and Theorem 3.52.6 are not proved.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 3.52: Lemmas 3.52.8 and 3.52.9.
* The handbook, Volume 9, Section 7.2: Theorem 7.2.15.
* The handbook, Volume 9, Section 6.8: Theorem 6.8.12.
-/

open scoped NNReal Polynomial

open Polynomial Singularity.T3CompletionDegree Singularity.T3AxSenTate Singularity.T3ClosurePDegree

namespace Singularity

namespace T3OneVariableBound

section Weighted

variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) (ε : ℝ≥0)

/-- **The weighted condition.** A polynomial `h` satisfies `IsWeightedBounded w ε h` if `w (h_l) * ε ^ l ≤ w (h_0)` for each `l`. In the additive notation of Lemma 3.52.8 of the handbook, this is `‖h‖ ≥ μ(h_0)` for the weight `Λ` that corresponds to `ε`. -/
def IsWeightedBounded (h : Polynomial Ω) : Prop :=
  ∀ l : ℕ, w (h.coeff l) * ε ^ l ≤ w (h.coeff 0)

variable {w ε}

/-- **The constants satisfy the weighted condition.** -/
theorem isWeightedBounded_C (c : Ω) : IsWeightedBounded w ε (C c) := by
  intro l
  rcases l with _ | l
  · simp
  · simp [coeff_C]

/-- **A linear factor satisfies the weighted condition.** If `ε ≤ w b`, then `X + C b` satisfies the weighted condition. -/
theorem isWeightedBounded_X_add_C {b : Ω} (hb : ε ≤ w b) : IsWeightedBounded w ε (X + C b) := by
  intro l
  rcases l with _ | _ | l
  · simp
  · simpa [coeff_X, coeff_C] using hb
  · simp [coeff_X, coeff_C]

/-- **The weighted condition is closed under products.** Volume 9, Lemma 3.52.8, part 1, of the handbook, in the form that Lemma 3.52.9 uses. If `h` and `h'` satisfy the weighted condition, then so does `h * h'`. -/
theorem IsWeightedBounded.mul {h h' : Polynomial Ω} (hh : IsWeightedBounded w ε h)
    (hh' : IsWeightedBounded w ε h') : IsWeightedBounded w ε (h * h') := by
  intro l
  rw [mul_coeff_zero, map_mul, coeff_mul]
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases l with _ | l
    · simp only [pow_zero, mul_one]
      refine Valuation.map_sum_le _ fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨hx1, hx2⟩ : x.1 = 0 ∧ x.2 = 0 := by omega
      rw [map_mul, hx1, hx2]
    · simp
  have hpos : 0 < ε ^ l := pow_pos (pos_iff_ne_zero.2 hε) l
  rw [← le_div_iff₀ hpos]
  refine Valuation.map_sum_le _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ hpos, map_mul, ← hx, pow_add, mul_mul_mul_comm]
  exact mul_le_mul' (hh x.1) (hh' x.2)

/-- **A finite product satisfies the weighted condition.** -/
theorem isWeightedBounded_multiset_prod {s : Multiset (Polynomial Ω)}
    (hs : ∀ h ∈ s, IsWeightedBounded w ε h) : IsWeightedBounded w ε s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using isWeightedBounded_C (w := w) (ε := ε) (1 : Ω)
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul
      (ih fun h hh => hs h (Multiset.mem_cons_of_mem hh))

variable [IsAlgClosed Ω]

/-- **The Taylor coefficients at `ζ`.** Let `f` be a polynomial over the algebraically closed field `Ω`, let `ζ ∈ Ω`, and let `ε ≤ w (ζ - a)` for each root `a` of `f`. Then the polynomial `f (X + ζ)` satisfies the weighted condition: `w (coeff l) * ε ^ l ≤ w (f ζ)` for each `l`. -/
theorem isWeightedBounded_taylor {f : Polynomial Ω} {ζ : Ω} (hε : ∀ a ∈ f.roots, ε ≤ w (ζ - a)) :
    IsWeightedBounded w ε (taylor ζ f) := by
  have key : ∀ s : Multiset Ω, (∀ a ∈ s, ε ≤ w (ζ - a)) →
      IsWeightedBounded w ε (taylor ζ (s.map fun a => X - C a).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.map_zero, Multiset.prod_zero, taylor_one]
      exact isWeightedBounded_C 1
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, taylor_mul]
      have hX : taylor ζ (X - C a) = X + C (ζ - a) := by
        rw [map_sub, taylor_X, taylor_C, C_sub]
        ring
      rw [hX]
      exact (isWeightedBounded_X_add_C (hs a (Multiset.mem_cons_self a s))).mul
        (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f))
  rw [← hf, taylor_mul, taylor_C]
  exact (isWeightedBounded_C _).mul (key _ hε)

/-- **The coefficients of `f (X + ζ)`.** Under the hypotheses of `isWeightedBounded_taylor`, `w (coeff l) * ε ^ l ≤ w (f ζ)` for each coefficient of `f (X + ζ)`. -/
theorem valuation_coeff_taylor_mul_le {f : Polynomial Ω} {ζ : Ω} (hε : ∀ a ∈ f.roots, ε ≤ w (ζ - a))
    (l : ℕ) : w ((taylor ζ f).coeff l) * ε ^ l ≤ w (f.eval ζ) := by
  rw [← taylor_coeff_zero]
  exact isWeightedBounded_taylor hε l

/-- **One variable at a time, for polynomials.** Volume 9, Lemma 3.52.9 of the handbook, for the polynomials in `ζ_i`. Let `f` be a polynomial over the algebraically closed field `Ω`, let `ζ ∈ Ω`, and let `ε ≤ w (ζ - a)` for each root `a` of `f`. Then the Hasse derivatives of `f` satisfy `w ((∂^[l] f) ζ) * ε ^ l ≤ w (f ζ)` for each `l`. In additive notation, `ν(∂^[l] f (ζ)) ≥ ν(f(ζ)) - l Λ`. -/
theorem valuation_hasseDeriv_eval_mul_le {f : Polynomial Ω} {ζ : Ω} (hε : ∀ a ∈ f.roots, ε ≤ w (ζ - a))
    (l : ℕ) : w ((hasseDeriv l f).eval ζ) * ε ^ l ≤ w (f.eval ζ) := by
  rw [← taylor_coeff]
  exact valuation_coeff_taylor_mul_le hε l

/-- **One variable at a time, for coefficients in an algebraically closed subfield.** Volume 9, Lemma 3.52.9 of the handbook, for the polynomials in `ζ_i` over `K̃_i`. Let `K` be a subfield of `Ω` that contains each element of `Ω` that is integral over `K`, let `ζ ∈ Ω`, and let `ε ≤ w (ζ - a)` for each `a ∈ K`. If the coefficients of `f` lie in `K`, then `w ((∂^[l] f) ζ) * ε ^ l ≤ w (f ζ)` for each `l`. -/
theorem valuation_hasseDeriv_eval_mul_le_of_coeff_mem {K : Subfield Ω}
    (hK : ∀ x : Ω, IsIntegral K x → x ∈ K) {ζ : Ω} (hε : ∀ a ∈ K, ε ≤ w (ζ - a)) {f : Polynomial Ω}
    (hf : ∀ j, f.coeff j ∈ K) (l : ℕ) : w ((hasseDeriv l f).eval ζ) * ε ^ l ≤ w (f.eval ζ) := by
  refine valuation_hasseDeriv_eval_mul_le (fun a ha => hε a (hK a ?_)) l
  have hf0 : f ≠ 0 := ne_zero_of_mem_roots ha
  have hl : f ∈ lifts (algebraMap K Ω) :=
    (lifts_iff_coeff_lifts f).2 fun j => ⟨⟨f.coeff j, hf j⟩, rfl⟩
  obtain ⟨g, hg⟩ := (mem_lifts f).1 hl
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [← hg, Polynomial.map_zero])
  refine IsAlgebraic.isIntegral ⟨g, hg0, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  change eval a (g.map (algebraMap K Ω)) = 0
  rw [hg]
  exact (mem_roots hf0).1 ha

end Weighted

section Bound

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **The bound in one variable from the finiteness of `Λ_i`.** Volume 9, Theorem 7.2.15 (Theorem 6.8.12) and Lemma 3.52.9 of the handbook, for the polynomials in `ζ_i`. Let `k`, `F` and `ζ = (ζ_0, ..., ζ_m)` be as in `T3AnalyticBound.exists_pos_le_valuation_sub`, with `[F̂ : F̂^p] = p ^ (m + 1)`. Then for each `i` there is `ε > 0` such that `v ((∂^[l] f) ζ_i) * ε ^ l ≤ v (f ζ_i)` for each `l` and each polynomial `f` with coefficients in the algebraic closure `K̃_i` of `K_i = k(ζ_j : j ≠ i)` in `Ω`. In additive notation, `ν(∂^[l e_i] g) ≥ ν(g) - l Λ_i` for each `g ∈ K̃_i[ζ_i]`. -/
theorem exists_pos_valuation_hasseDeriv_eval_mul_le {k F : Subfield Ω}
    (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {m : ℕ} (ζ : Fin (m + 1) → Ω) (hkF : k ≤ F)
    (hζF : ∀ j, ζ j ∈ F.topologicalClosure) (hFζ : F ≤ algClosure (genField k ζ))
    (hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hd : pDegree F.topologicalClosure p = p ^ (m + 1)) (i : Fin (m + 1)) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : Polynomial Ω,
      (∀ j, f.coeff j ∈ algClosure (genField k fun j : Fin m => ζ (i.succAbove j))) →
      ∀ l : ℕ, Valued.v ((hasseDeriv l f).eval (ζ i)) * ε ^ l ≤ Valued.v (f.eval (ζ i)) := by
  obtain ⟨ε, hε, h⟩ :=
    T3AnalyticBound.exists_pos_le_valuation_sub hk ζ hkF hζF hFζ hFv hd i
  exact ⟨ε, hε, fun f hf l => valuation_hasseDeriv_eval_mul_le_of_coeff_mem
    (fun x hx => T3AnalyticBound.mem_algClosure_of_isIntegral hx) h hf l⟩

end Bound

end T3OneVariableBound

end Singularity
