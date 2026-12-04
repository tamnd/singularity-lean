/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2ChainCharts
import Singularity.Valuation.T2MonomialTransform
import Singularity.Valuation.T3Assembly

/-!
# The charts of a chain without monomial data modulo `p` (boxes B2.1 and B2.4 of Target T3)

This file is part of the Lean work on Target T3 (milestone S11, issue #673), items B2.1 and B2.4 of box B2: the property M of `E = k(x, t)` in case (a) of Theorem 3.47.2 of Volume 9 (Theorem 7.5.30). It states the chain structures of Target T2 in a form without the condition `Singularity.T2Assembly.IsMonomialData p`, which is false in the wild case, and it proves the reductions of Target T2 in this form. Item B2.4 proves the step of the charts from Lemma 5.13.7, so the three structures hold, and each chain gives the property M with no named hypothesis.

## The problem

Target T2 states the chain of a valuation (Setting C of Section 5.13, `Singularity.T2ChainM.IsKeyChain`) and the named hypotheses `Singularity.T2ChainM.ChainStates`, `Singularity.T2ChainM.ChainCharts` and `Singularity.T2ChainCharts.ChartStep` with the premise `IsMonomialData p V g x` and `CharP k p`. This premise asks that the values `g_i` of `x_i` are independent modulo `p`: `∑ c_i g_i ∈ pΓ` gives `p ∣ c_i`. In the wild case of Target T3 the value group can be `p`-divisible, and then this is false. But the charts need less: the values of `x` must be linearly independent over `ℤ`. This is `IsMonomialData 0 V g x`, with the number `0` in place of the characteristic of `k`.

## Main definitions

* `Singularity.T3RFChain.ChainStates`: the states of a chain (Theorem 5.13.11, part 1), with `IsMonomialData 0` and no condition on the characteristic.
* `Singularity.T3RFChain.ChainCharts`: the charts of a chain (Theorem 5.13.10 without the condition (C3)), in the same form.
* `Singularity.T3RFChain.ChartStep`: the step from level `n` to level `n + 1` of the full charts, in the same form.

The structure `Singularity.T2ChainM.IsKeyChain` itself has no condition modulo `p`, so this file uses it as it is. In case (a) of Setting RF an infinite admissible sequence in `L_0[y]` (Definition 7.5.15, Lemma 7.5.20; Definition 3.46.7, Lemma 3.46.12) is such a chain with `w = y`.

## Main results

* `Singularity.T3RFChain.isMonomialData_zero_iff`: `IsMonomialData 0 V g x` holds if and only if the values of `x` are `g` and they are free (`Singularity.T1DescentAssembly.HasFreeValues`).
* `Singularity.T3RFChain.exists_isMonomialData_zero`: free values of nonzero elements give monomial data for `0`.
* `Singularity.T3RFChain.isMonomialData_zero_of`: monomial data for `p = 0` or `p ≥ 2` give monomial data for `0`.
* `Singularity.T3RFChain.chainCharts_of_chartStep`: `ChartStep` gives `ChainCharts`.
* `Singularity.T3RFChain.chainStates_of_chainCharts`: `ChainCharts` gives `ChainStates`.
* `Singularity.T3RFChain.hasPropertyM_of_chainStates`: `ChainStates` gives the property M and local uniformization of `k(x, w)` for each chain.
* `Singularity.T3RFChain.chartStep_holds`, `Singularity.T3RFChain.chainCharts_holds`, `Singularity.T3RFChain.chainStates_holds`: the three structures hold (item B2.4), from Lemma 5.13.7 (`Singularity.T2MonomialTransform.monomialTransform`).
* `Singularity.T3RFChain.hasPropertyM_of_isKeyChain`, `Singularity.T3RFChain.hasPropertyM_of_isKeyChain_of_free`: each chain with free values gives the property M and local uniformization of `k(x, w)`, with no named hypothesis.
* `Singularity.T3RFChain.t2ChartStep_of_chartStep`, `Singularity.T3RFChain.t2ChainCharts_of_chainCharts`, `Singularity.T3RFChain.t2ChainStates_of_chainStates`: the forms of this file give the forms of Target T2 for each `p`.

## The proof

1. **The level 0** (Theorem 5.13.10, the level 0). The proof of `Singularity.T2ChainCharts.hasRegularCharts_zero` uses the monomial data only through the values `v(x_i) = g_i` and the linear independence of the `g_i` over `ℤ`. The lemma `Singularity.T2ChainCharts.hasRegularCharts_zero_of` states it for each number `p` that is `0` or at least 2, with no `CharP k p`. Here `p = 0`.
2. **The induction** (Theorem 5.13.10, part 1). The level 0 and `ChartStep` give the full charts at each level. The step from level `n` to level `n + 1` is Lemma 5.13.7 (item B2.4).
3. **The states** (Theorem 5.13.11, part 1). The proof of `Singularity.T2ChainM.chainStates_of_chainCharts` uses no condition on the values of `x`. The lemma `Singularity.T2ChainM.exists_state_of_charts` states it for one chain.
4. **The property M** (Lemma 5.9.3 and Lemma 3.45.6; Lemma 7.5.3). The states give M(`k(x, w)`) by `Singularity.T2Transfer.hasPropertyM_of_forall_finset`, and M gives local uniformization by `Singularity.hasLocalUniformization_of_hasPropertyM`.

## Comparison with the handbook

Theorem 3.47.2 (Theorem 7.5.30 in case (a)) gets M(`E`) from the toric chart of Proposition 3.47.5 (Proposition 7.5.27) and Proposition 3.47.7 (Proposition 7.5.29). The charts of Section 5.13 (Definition 5.13.9) have the same use: each `f ∈ Z` is a unit times a monomial in the parameters, and the order of the values becomes divisibility. They need only the chain properties (P1) to (P3) of Setting C, and an infinite admissible sequence in `L_0[y]` has them. So this file follows Section 5.13.

## The scope of the result

* `ChartStep` is proved in this file (`chartStep_holds`): the step is `Singularity.T2ChartStep.hasRegularCharts_succ` with Lemma 5.13.7, which is `Singularity.T2MonomialTransform.monomialTransform`. Neither uses a condition on the characteristic.
* The chain in case (a) (Propositions 7.5.19 and 7.5.22 and Lemma 7.5.20; Proposition 3.46.11, Theorem 3.46.15 and Lemma 3.46.12) is not built in this file.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5 (Definition 7.5.9, Lemma 7.5.3, Proposition 7.5.27, Proposition 7.5.29 and Theorem 7.5.30). These restate Definition 3.46.1, Lemma 3.45.6, Proposition 3.47.5, Proposition 3.47.7 and Theorem 3.47.2 of Sections 3.45 to 3.47.
* The handbook, Volume 9, Section 5.13 (Setting C, Definition 5.13.9, Theorem 5.13.10 and Theorem 5.13.11) and Lemma 5.9.3.
-/

open Polynomial IntermediateField

namespace Singularity

open T2Assembly T2Transfer T2ChainM T2ChainCharts T1DescentAssembly

namespace T3RFChain

universe u

/-! ### Monomial data for the number 0 -/

section Free

variable {K : Type*} [Field K] {V : ValuationSubring K} {r : ℕ}

/-- **Monomial data for 0 are free values.** The condition `IsMonomialData 0 V g x` holds if and only if the value of each `x_i` is `g_i` and the values of `x` are free: a Laurent monomial `x^a` of value 1 has `a = 0`. -/
theorem isMonomialData_zero_iff {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} :
    IsMonomialData 0 V g x ↔
      (∀ i, V.valuation (x i) = ((Additive.toMul (g i) : V.ValueGroupˣ) : V.ValueGroup)) ∧
        HasFreeValues V x := by
  refine ⟨fun hM => ⟨hM.valuation_eq, eq_zero_of_valuation_eq_one (Or.inl rfl) hM⟩,
    fun ⟨hv, hfree⟩ => ⟨fun c h hc i => ?_, hv⟩⟩
  have hsum : ∑ i, c i • g i = 0 := by rw [hc, zero_smul]
  have hval : V.valuation (laurentMonomial x c) = 1 := by
    rw [valuation_laurentMonomial_of hv c]
    have hprod : ∏ i, Additive.toMul (g i) ^ c i = 1 := by
      have h := congrArg Additive.toMul hsum
      rw [toMul_sum, toMul_zero] at h
      simpa only [toMul_zsmul] using h
    rw [hprod, Units.val_one]
  rw [hfree c hval]
  exact dvd_refl 0

/-- **Free values give monomial data for 0.** Let `x_1, ..., x_r` be nonzero with free values. Then there are values `g` with `IsMonomialData 0 V g x`. -/
theorem exists_isMonomialData_zero {x : Fin r → K} (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) : ∃ g : Fin r → Additive V.ValueGroupˣ, IsMonomialData 0 V g x := by
  refine ⟨fun i => Additive.ofMul (Units.mk0 (V.valuation (x i))
    ((Valuation.ne_zero_iff _).2 (hx i))), isMonomialData_zero_iff.2 ⟨fun i => ?_, hfree⟩⟩
  rw [toMul_ofMul, Units.val_mk0]

/-- **Monomial data for `p` give monomial data for 0.** If `p` is `0` or at least 2, then the values of `x` in `IsMonomialData p V g x` are linearly independent over `ℤ`. -/
theorem isMonomialData_zero_of {p : ℕ} (hp : p = 0 ∨ 2 ≤ p) {g : Fin r → Additive V.ValueGroupˣ}
    {x : Fin r → K} (hM : IsMonomialData p V g x) : IsMonomialData 0 V g x :=
  isMonomialData_zero_iff.2 ⟨hM.valuation_eq, eq_zero_of_valuation_eq_one hp hM⟩

end Free

/-! ### The chain structures without monomial data modulo `p` -/

section Hypotheses

/-- **The states of a chain, without monomial data modulo `p`** (Volume 9, Theorem 5.13.11, part 1, as in Theorem 7.5.30 and Theorem 3.47.2, part 3). Let `k` be algebraically closed and the residue field of `V` be `k`. Let the values `g` of `x_1, ..., x_r` be linearly independent over `ℤ` (`IsMonomialData 0`), let `w, x_1, ..., x_r` be algebraically independent over `k`, and let `Q` be a chain in Setting C for `E' = k(x, w)`. Then for each finite set `S` of nonzero elements of `E'` there is a state `(A, D)` of `E'` for the restriction of `V`, such that each element of `S` is a monomial of `(A, D)` and `S` is totally ordered by divisibility in `A`. There is no condition on the characteristic of `k`. -/
def ChainStates (r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
    ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K) (w : K)
      (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ), IsMonomialData 0 V g x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) → IsKeyChain k V g x w Q γ →
      ∀ S : Finset (adjoin k (insert w (Set.range x))), (∀ s ∈ S, s ≠ 0) →
        ∃ (A : Subalgebra k (adjoin k (insert w (Set.range x)))) (D : Finset A),
          IsState (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) A D ∧
            (∀ s ∈ S, IsMonomial A D s) ∧ IsTotallyOrderedByDivisibility A S

/-- **The charts at each level, without monomial data modulo `p`** (Volume 9, Theorem 5.13.10, part 1, without (C3); the role of Proposition 7.5.29 and Proposition 3.47.7). In the setting of `ChainStates`, let `n ≥ 0`, let `Z` be a finite set of nonzero polynomials in `L_0[y]` of degree less than the degree of `Q_n`, and let `S` be a finite set of elements of `Γ_n` of value at most 1. Then there is a chart of level `n` for `(Z, S)`. -/
def ChainCharts (r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
    ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K) (w : K)
      (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ), IsMonomialData 0 V g x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) → IsKeyChain k V g x w Q γ →
      ∀ (n : ℕ) (Z : Finset K[X]) (S : Finset V.ValueGroupˣ),
        (∀ f ∈ Z, f ≠ 0 ∧ (∀ i, f.coeff i ∈ laurentRing k x) ∧ f.natDegree < (Q n).natDegree) →
        (∀ s ∈ S, s ∈ chainLevel V g γ n ∧ (s : V.ValueGroup) ≤ 1) →
        ∃ (A : Subalgebra k (adjoin k (insert w (Set.range x)))) (z : Fin r → A)
          (ζ : Fin r → V.ValueGroupˣ),
          IsChart V (adjoin k (insert w (Set.range x))) w (chainLevel V g γ n) Z S A z ζ

/-- **The step of the charts, without monomial data modulo `p`** (Volume 9, Theorem 5.13.10, the step from `n` to `n + 1` in the proof, steps (a) to (g)). In the setting of `ChainStates`, if the full charts of level `n` exist, then the full charts of level `n + 1` exist. -/
def ChartStep (r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
    ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K) (w : K)
      (Q : ℕ → K[X]) (γ : ℕ → V.ValueGroupˣ), IsMonomialData 0 V g x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) → IsKeyChain k V g x w Q γ →
      ∀ n, HasFullCharts k V g x w Q γ n → HasFullCharts k V g x w Q γ (n + 1)

end Hypotheses

/-! ### The reductions -/

section Reductions

/-- **The charts from the step, without monomial data modulo `p`** (Volume 9, Theorem 5.13.10, part 1, by induction on the level). The level 0 (`Singularity.T2ChainCharts.hasRegularCharts_zero_of` with `p = 0`) and `ChartStep` give the full charts at each level, and so `ChainCharts`. -/
theorem chainCharts_of_chartStep {r : ℕ} (h : ChartStep.{u} r) : ChainCharts.{u} r := by
  intro k K _ _ _ _ V _ _ hres g x w Q γ hM hind hQ n Z S hZ hS
  have hall : ∀ n, HasFullCharts k V g x w Q γ n := by
    intro n
    induction n with
    | zero => exact (hasRegularCharts_zero_of (Or.inl rfl) hM hind hQ).hasFullCharts
    | succ n ih => exact h k K V hres g x w Q γ hM hind hQ n ih
  obtain ⟨A, z, ζ, t, hc⟩ := hall n Z S hZ hS
  exact ⟨A, z, ζ, hc.chart⟩

/-- **The states from the charts, without monomial data modulo `p`** (Volume 9, Theorem 5.13.11, part 1). `ChainCharts` gives `ChainStates`, by `Singularity.T2ChainM.exists_state_of_charts`. -/
theorem chainStates_of_chainCharts {r : ℕ} (h : ChainCharts.{u} r) : ChainStates.{u} r := by
  intro k K _ _ _ _ V _ _ hres g x w Q γ hM hind hQ
  exact exists_state_of_charts hQ (h k K V hres g x w Q γ hM hind hQ)

/-- **The property M from the states** (Volume 9, Theorem 5.13.11, part 3, with Lemma 5.9.3 and Lemma 3.45.6; the last step of Theorem 7.5.30 and of Theorem 3.47.2, parts 3 and 4). If `ChainStates` holds, then for each chain `Q` in Setting C, with `IsMonomialData 0` and `w, x` algebraically independent over `k`, the field `k(x, w)` has the property M and local uniformization for the restriction of `V`. -/
theorem hasPropertyM_of_chainStates {r : ℕ} (h : ChainStates.{u} r) {k K : Type u} [Field k]
    [IsAlgClosed k] [Field K] [Algebra k K] {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {w : K} {Q : ℕ → K[X]}
    {γ : ℕ → V.ValueGroupˣ} (hM : IsMonomialData 0 V g x)
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x))
    (hQ : IsKeyChain k V g x w Q γ) :
    HasPropertyM k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) ∧
      HasLocalUniformization k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) := by
  have hPM := hasPropertyM_of_forall_finset (h k K V hres g x w Q γ hM hind hQ)
  exact ⟨hPM, hasLocalUniformization_of_hasPropertyM hPM⟩

end Reductions

/-! ### The forms of Target T2 -/

section T2

/-- **The step of this file gives the step of Target T2.** For each `p`, `ChartStep r` gives `Singularity.T2ChainCharts.ChartStep p r`: the characteristic `p` of `k` is `0` or a prime, so monomial data for `p` are monomial data for `0` (`isMonomialData_zero_of`). -/
theorem t2ChartStep_of_chartStep {p r : ℕ} (h : ChartStep.{u} r) : T2ChainCharts.ChartStep.{u} p r := by
  intro k K _ _ _ _ _ V _ _ hdata g x w Q γ hM hind hQ
  exact h k K V hdata.residue_surjective g x w Q γ
    (isMonomialData_zero_of ((CharP.char_is_prime_or_zero k p).symm.imp_right Nat.Prime.two_le)
      hM) hind hQ

/-- **The charts of this file give the charts of Target T2.** For each `p`, `ChainCharts r` gives `Singularity.T2ChainM.ChainCharts p r`. -/
theorem t2ChainCharts_of_chainCharts {p r : ℕ} (h : ChainCharts.{u} r) :
    T2ChainM.ChainCharts.{u} p r := by
  intro k K _ _ _ _ _ V _ _ hdata g x w Q γ hM hind hQ
  exact h k K V hdata.residue_surjective g x w Q γ
    (isMonomialData_zero_of ((CharP.char_is_prime_or_zero k p).symm.imp_right Nat.Prime.two_le)
      hM) hind hQ

/-- **The states of this file give the states of Target T2.** For each `p`, `ChainStates r` gives `Singularity.T2ChainM.ChainStates p r`. -/
theorem t2ChainStates_of_chainStates {p r : ℕ} (h : ChainStates.{u} r) :
    T2ChainM.ChainStates.{u} p r := by
  intro k K _ _ _ _ _ V _ _ hdata g x w Q γ hM hind hQ
  exact h k K V hdata.residue_surjective g x w Q γ
    (isMonomialData_zero_of ((CharP.char_is_prime_or_zero k p).symm.imp_right Nat.Prime.two_le)
      hM) hind hQ

end T2

/-! ### The step from Lemma 5.13.7 (box B2.4) -/

section Step

/-- **The step of the charts holds, without monomial data modulo `p`** (Volume 9, Theorem 5.13.10, the step from `n` to `n + 1`, with Lemma 5.13.7). Lemma 5.13.7 is `Singularity.T2MonomialTransform.monomialTransform` (`Singularity.T2ChartStep.MonomialTransform`). The proof builds the regular charts at each level: the level 0 is `Singularity.T2ChainCharts.hasRegularCharts_zero_of` with `p = 0`, and the step is `Singularity.T2ChartStep.hasRegularCharts_succ`. Neither uses a condition on the characteristic. -/
theorem chartStep_holds {r : ℕ} : ChartStep.{u} r := by
  intro k K _ _ _ _ V _ _ hres g x w Q γ hM hind hQ n _
  have hall : ∀ n, HasRegularCharts k V g x w Q γ n := by
    intro n
    induction n with
    | zero => exact hasRegularCharts_zero_of (Or.inl rfl) hM hind hQ
    | succ n ih =>
      exact T2ChartStep.hasRegularCharts_succ T2MonomialTransform.monomialTransform hres hQ n ih
  exact (hall (n + 1)).hasFullCharts

/-- **The charts hold, without monomial data modulo `p`** (Volume 9, Theorem 5.13.10, part 1, without (C3)). -/
theorem chainCharts_holds {r : ℕ} : ChainCharts.{u} r :=
  chainCharts_of_chartStep chartStep_holds

/-- **The states hold, without monomial data modulo `p`** (Volume 9, Theorem 5.13.11, part 1). -/
theorem chainStates_holds {r : ℕ} : ChainStates.{u} r :=
  chainStates_of_chainCharts chainCharts_holds

/-- **The property M from a chain** (Volume 9, Theorem 5.13.11, part 3, the last step of Theorem 7.5.30 in case (a) and of Theorem 3.47.2, part 3). Let `k` be algebraically closed of any characteristic, and let the residue field of `V` be `k`. Let the values `g` of `x_1, ..., x_r` be linearly independent over `ℤ`, let `w, x_1, ..., x_r` be algebraically independent over `k`, and let `Q` be a chain in Setting C for `k(x, w)`. Then `k(x, w)` has the property M and local uniformization for the restriction of `V`. There is no named hypothesis. -/
theorem hasPropertyM_of_isKeyChain {r : ℕ} {k K : Type u} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {w : K} {Q : ℕ → K[X]}
    {γ : ℕ → V.ValueGroupˣ} (hM : IsMonomialData 0 V g x)
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x))
    (hQ : IsKeyChain k V g x w Q γ) :
    HasPropertyM k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) ∧
      HasLocalUniformization k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) :=
  hasPropertyM_of_chainStates chainStates_holds hres hM hind hQ

/-- **The property M from a chain, with free values** (Volume 9, Theorem 7.5.30 in case (a), Theorem 3.47.2, part 3). The form of `hasPropertyM_of_isKeyChain` with the values `v(x_i) = g_i` and free values (`Singularity.T1DescentAssembly.HasFreeValues`) in place of `IsMonomialData 0`. -/
theorem hasPropertyM_of_isKeyChain_of_free {r : ℕ} {k K : Type u} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {w : K} {Q : ℕ → K[X]}
    {γ : ℕ → V.ValueGroupˣ}
    (hv : ∀ i, V.valuation (x i) = ((Additive.toMul (g i) : V.ValueGroupˣ) : V.ValueGroup))
    (hfree : HasFreeValues V x)
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x))
    (hQ : IsKeyChain k V g x w Q γ) :
    HasPropertyM k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) ∧
      HasLocalUniformization k (V.comap (algebraMap (adjoin k (insert w (Set.range x))) K)) :=
  hasPropertyM_of_isKeyChain hres (isMonomialData_zero_iff.2 ⟨hv, hfree⟩) hind hQ

end Step

end T3RFChain

end Singularity
