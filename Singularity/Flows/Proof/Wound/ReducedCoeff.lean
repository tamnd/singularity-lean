/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Fibre
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Reduced coefficients of an iterative flow

This file proves Lemma R of the plan for Statement F (issue #1434), in the general form for any iterative flow.

Let `M` be a commutative ring of characteristic `p` and `ψ : M → M⟦X⟧` a ring map, with coefficients `ψ_a`.
The flow is iterative when `ψ_a(ψ_b(x)) = C(a + b, a) ψ_(a+b)(x)` for all `a`, `b` and `x`.
For `G ∈ M` and `N, m ≥ 0` the reduced coefficient is `Q_m = ∑_(k ≤ N) (ψ_(p^k m) G)^(p^(N - k))` (`Singularity.Model.reducedFlowCoeff`).

For an iterative flow and `m` prime to `p`, the coefficient of index `p^N (m - 1)` of `ψ(Q_1)` is `m Q_m` (`Singularity.Model.coeff_reducedFlowCoeff_one_of_iterative`).
The proof takes the `p^(N - k)`-th power out of the coefficient by the Frobenius, applies the iteration law, and evaluates `C(p^k m, p^k (m - 1)) = m` modulo `p` by the theorem of Lucas.
No condition on the constant term of `ψ` is needed.

If moreover `M` is a field with a valuation `v` such that `v(ψ_a(x)) ≤ v(x)` for all `a` and `x`, then `v(Q_m) ≤ v(Q_1)` (`Singularity.Model.valuation_reducedFlowCoeff_le_of_iterative`), since `v(m) = 1` on the prime field.
The line flows of `Singularity.Model.LineFlow` are such flows of the base field, with the valuation restricted along the inclusion, which gives `Singularity.Model.LineFlow.valuation_reducedFlowCoeff_le`.

## Main results

* `Singularity.Model.reducedFlowCoeff`: the reduced coefficient `Q_m`.
* `Singularity.Model.coeff_reducedFlowCoeff_one_of_iterative`: the identity `ψ_(p^N (m - 1))(Q_1) = m Q_m`.
* `Singularity.Model.valuation_reducedFlowCoeff_le_of_iterative`: the bound `v(Q_m) ≤ v(Q_1)`.
* `Singularity.Model.LineFlow.valuation_reducedFlowCoeff_le`: the bound for a line flow.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Model

section General

variable {M : Type*} (p : ℕ)

/-- The reduced coefficient `Q_m = ∑_(k ≤ N) (ψ_(p^k m) G)^(p^(N - k))` of `G` for a ring map
`ψ : M → M⟦X⟧`. -/
noncomputable def reducedFlowCoeff [CommRing M] (ψ : M →+* PowerSeries M) (G : M) (N m : ℕ) :
    M :=
  ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff (p ^ k * m) (ψ G) ^ p ^ (N - k)

/-- Lucas: `C(p^k m, p^k (m - 1)) = m` in characteristic `p`, for `m ≠ 0`. -/
private theorem natCast_choose_pow_mul [CommRing M] [Fact p.Prime] [CharP M p] (k : ℕ) {m : ℕ}
    (hm : m ≠ 0) : (((p ^ k * m).choose (p ^ k * (m - 1)) : ℕ) : M) = m := by
  rw [CharP.natCast_eq_natCast' M p
    (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := k) (a := m) (b := m - 1)),
    ← Nat.choose_symm (Nat.sub_le m 1), Nat.sub_sub_self (Nat.one_le_iff_ne_zero.mpr hm),
    Nat.choose_one_right]

/-- An integer prime to `p` has absolute value `1` in a valued field of characteristic `p`. -/
private theorem valuation_natCast_eq_one [Field M] [Fact p.Prime] [CharP M p]
    (v : Valuation M ℝ≥0) {m : ℕ} (hm : ¬ p ∣ m) : v (m : M) = 1 := by
  have h0 : (m : M) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff M p]
  have hf : (m : M) ^ p = m := by
    have := map_natCast (frobenius M p) m
    rwa [frobenius_def] at this
  have h1 : (m : M) ^ (p - 1) = 1 := by
    refine mul_right_cancel₀ h0 ?_
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, hf, one_mul]
  have h2 : v (m : M) ^ (p - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).1 h2

/-- **Lemma R, the identity.** For an iterative ring map `ψ : M → M⟦X⟧` of a ring of
characteristic `p` and `m` prime to `p`, the coefficient of index `p^N (m - 1)` of `ψ(Q_1)` is
`m Q_m`. -/
theorem coeff_reducedFlowCoeff_one_of_iterative [CommRing M] [Fact p.Prime] [CharP M p]
    {ψ : M →+* PowerSeries M}
    (hit : ∀ x a b, PowerSeries.coeff a (ψ (PowerSeries.coeff b (ψ x))) =
      ((a + b).choose a : M) * PowerSeries.coeff (a + b) (ψ x))
    (G : M) (N m : ℕ) (hm : ¬ p ∣ m) :
    PowerSeries.coeff (p ^ N * (m - 1)) (ψ (reducedFlowCoeff p ψ G N 1)) =
      (m : M) * reducedFlowCoeff p ψ G N m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  simp only [reducedFlowCoeff, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have he : p ^ N * (m - 1) = p ^ (N - k) * (p ^ k * (m - 1)) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  have hs : p ^ k * (m - 1) + p ^ k = p ^ k * m := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hf : (m : M) ^ p ^ (N - k) = m := by
    have := map_natCast (iterateFrobenius M p (N - k)) m
    rwa [iterateFrobenius_def] at this
  rw [map_pow, he, Arc.coeff_pow_char_pow_mul p, mul_one, hit, hs, natCast_choose_pow_mul p k hm0,
    mul_pow, hf]

/-- **Lemma R, the bound.** For an iterative ring map `ψ : M → M⟦X⟧` of a valued field of
characteristic `p` with `v(ψ_a(x)) ≤ v(x)`, and `m` prime to `p`, the reduced coefficients satisfy
`v(Q_m) ≤ v(Q_1)`. -/
theorem valuation_reducedFlowCoeff_le_of_iterative [Field M] [Fact p.Prime] [CharP M p]
    (v : Valuation M ℝ≥0) {ψ : M →+* PowerSeries M}
    (hle : ∀ x a, v (PowerSeries.coeff a (ψ x)) ≤ v x)
    (hit : ∀ x a b, PowerSeries.coeff a (ψ (PowerSeries.coeff b (ψ x))) =
      ((a + b).choose a : M) * PowerSeries.coeff (a + b) (ψ x))
    (G : M) (N m : ℕ) (hm : ¬ p ∣ m) :
    v (reducedFlowCoeff p ψ G N m) ≤ v (reducedFlowCoeff p ψ G N 1) := by
  have h := hle (reducedFlowCoeff p ψ G N 1) (p ^ N * (m - 1))
  rwa [coeff_reducedFlowCoeff_one_of_iterative p hit G N m hm, map_mul,
    valuation_natCast_eq_one p v hm, one_mul] at h

end General

section LineFlow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

/-- **Lemma R for a line flow.** For a line flow `L` of level data `Y`, an element `G` of the base
field and `m` prime to `p`, the reduced coefficients of `G` along `L` satisfy `|Q_m| ≤ |Q_1|`. -/
theorem LineFlow.valuation_reducedFlowCoeff_le [Fact p.Prime] {hj : j + 1 ≤ n}
    {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y) (G : Y.T.K') (N m : ℕ)
    (hm : ¬ p ∣ m) :
    w ((reducedFlowCoeff p L.ψ G N m : Y.T.K') : P) ≤
      w ((reducedFlowCoeff p L.ψ G N 1 : Y.T.K') : P) := by
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  exact valuation_reducedFlowCoeff_le_of_iterative p (w.comap Y.T.K'.subtype)
    (fun x a => L.valuation_coeff_ψ_le x a) L.iterate G N m hm

end LineFlow

end Model

end Singularity
