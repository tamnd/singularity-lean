/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.Moh.Bound
import Singularity.Invariant.LogJacobianNonincrease

/-!
# Moh's bound in every dimension (G10.8)

This file states Moh's bound `d' ≤ d + p ^ (e - 1)` for one point blowup in every dimension `n` and over every field of characteristic `p`, and it proves it. The proof is `Singularity.residualOrderAlong_pointChart_le` in `Singularity/Threefold/Moh/Bound.lean`, which holds for any finite or infinite set of variables. This file gives it the form of a target of the tree, with parameters `p` and `n`.

* Target: G10.8 (Moh's bound).
* Handbook: Volume 7, Theorem 1.4.1; Volume 10, Chapter 10.
* Status: proved.
* Source: the target tree, Section 11 (G10.8); note 07, items V3 and V4; tracking issue #1241.

## Main definitions

* `MohBoundInDim p n`: Moh's bound for the polynomials in `n` variables over each field of characteristic `p`.
* `MohBoundNotDvdInDim p n`: the residual order does not go up when `p ^ e` does not divide the order of `F`.

## Main results

* `mohBoundInDim_holds`: `MohBoundInDim p n` holds for each prime `p` and each `n`.
* `mohBoundNotDvdInDim_holds`: `MohBoundNotDvdInDim p n` holds for each prime `p` and each `n`.
* `moh_bound_of_mohBoundInDim`: `MohBoundInDim` for each prime `p` and each `n` gives the statement `Singularity.moh_bound` of `Singularity/Invariant/Residual.lean`.
* `residualOrderAlong_pointChart_le_add_one_of_logJacobian`: the case `e = 1`, `d' ≤ d + 1`, by the log-Jacobian route of G10.2 (note 03, Theorem 3.12), a second proof that does not use the diagonal operators of the main proof.

## Notes

The target tree (note 20, Section 11) and notes 03 and 07 say that `Singularity.moh_bound` is stated in Lean and not proved. This is out of date: `Singularity.moh_bound_holds` proves it. The statement here is stronger than `Singularity.moh_bound`. It does not ask for an algebraically closed field, for `e ≥ 1`, or for `ord F' ≥ p ^ e`. For `e = 0` the bound says `d' ≤ d + 1`. The residual orders are measured in the given coordinates.

## References

* [Moh87] T. T. Moh, *On a stability theorem for local uniformization in characteristic p*, 1987.
* [Hau08] H. Hauser, *Wild singularities and kangaroo points for the resolution in positive characteristic*, 2008.
-/

open MvPolynomial

universe u

namespace Singularity.General.G10Invariants

/-- **Moh's bound in dimension `n`** (G10.8; Volume 7, Theorem 1.4.1 of the handbook). Let `k` be a field of characteristic `p`, let `q = p ^ e`, and let `F` be a polynomial in `n` variables that is clean for `q` (no monomial of `F` has all exponents divisible by `q`) with `ord F ≥ q`. Let the `x_j`-chart of the point blowup with translations `t` send `F` to `x_j ^ q F'`. Then the residual order of `F'` along the transformed divisor is at most the residual order of `F` along `Δ` plus `p ^ (e - 1)`. -/
def MohBoundInDim (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [DecidableEq k] (e : ℕ) (Δ : Finset (Fin n)) (j : Fin n)
    (t : Fin n → k) (F F' : MvPolynomial (Fin n) k),
    IsClean (p ^ e) F → ((p ^ e : ℕ) : ℕ∞) ≤ ord F → pointChart j t F = X j ^ p ^ e * F' →
      residualOrderAlong (blowupDivisor Δ j t) (p ^ e) F' ≤
        residualOrderAlong Δ (p ^ e) F + ((p ^ (e - 1) : ℕ) : ℕ∞)

/-- **The residual order does not go up off the multiples of `q`.** With the data of `MohBoundInDim`, if `q = p ^ e` does not divide `ord F`, then the residual order of `F'` along the transformed divisor is at most the residual order of `F` along `Δ`. -/
def MohBoundNotDvdInDim (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [DecidableEq k] (e m : ℕ) (Δ : Finset (Fin n)) (j : Fin n)
    (t : Fin n → k) (F F' : MvPolynomial (Fin n) k),
    IsClean (p ^ e) F → ((p ^ e : ℕ) : ℕ∞) ≤ ord F → ord F = m → ¬ p ^ e ∣ m →
      pointChart j t F = X j ^ p ^ e * F' →
        residualOrderAlong (blowupDivisor Δ j t) (p ^ e) F' ≤ residualOrderAlong Δ (p ^ e) F

/-- Moh's bound holds in each dimension `n` for each prime `p`. -/
theorem mohBoundInDim_holds {p : ℕ} (hp : p.Prime) (n : ℕ) : MohBoundInDim.{u} p n := by
  have := Fact.mk hp
  intro k _ _ _ e Δ j t F F' hF hord hπ
  exact residualOrderAlong_pointChart_le p Δ j t hF hord hπ

/-- The residual order does not go up when `p ^ e` does not divide `ord F`, in each dimension `n` for each prime `p`. -/
theorem mohBoundNotDvdInDim_holds {p : ℕ} (hp : p.Prime) (n : ℕ) :
    MohBoundNotDvdInDim.{u} p n := by
  have := Fact.mk hp
  intro k _ _ _ e m Δ j t F F' hF hord hm hdvd hπ
  exact residualOrderAlong_pointChart_le_of_not_dvd p Δ j t hF hord hm hdvd hπ

/-- `MohBoundInDim` for each prime `p` and each `n` gives `Singularity.moh_bound`. -/
theorem moh_bound_of_mohBoundInDim (h : ∀ p n : ℕ, p.Prime → MohBoundInDim.{0} p n) :
    moh_bound := by
  intro k _ _ _ p hp _ e n Δ j t F F' _ hF hord hπ _
  exact h p n hp.out k e Δ j t F F' hF hord hπ

/-- **The case `e = 1` by the log-Jacobian route** (G10.2 and G10.8; note 03, Theorem 3.12 and Corollaries 3.14 and 3.15). For `q = p`, the residual order goes up by at most one. The proof uses the log-Jacobian order `ρ`: `d' ≤ ρ' + 1 ≤ ρ + 1 ≤ d + 1` (`Singularity.residualOrderAlong_pointChart_le_add_one`). -/
theorem residualOrderAlong_pointChart_le_add_one_of_logJacobian {p n : ℕ} {k : Type u} [Field k]
    [CharP k p] [DecidableEq k] (Δ : Finset (Fin n)) (j : Fin n) (t : Fin n → k)
    {F F' : MvPolynomial (Fin n) k} (hF : IsClean p F) (hord : (p : ℕ∞) ≤ ord F)
    (hπ : pointChart j t F = X j ^ p * F') :
    residualOrderAlong (blowupDivisor Δ j t) p F' ≤ residualOrderAlong Δ p F + 1 := by
  by_cases hF0 : F = 0
  · rw [hF0, residualOrderAlong_zero, top_add]
    exact le_top
  exact residualOrderAlong_pointChart_le_add_one p hF0 hF hord hπ

end Singularity.General.G10Invariants
