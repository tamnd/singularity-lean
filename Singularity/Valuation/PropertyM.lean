/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.LocalUniformization
import Singularity.Valuation.ToricStepRegular
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The property M and the statement of Target T9

This file defines the states of a valued function field and the property M (Volume 9, Definition 3.47.1 of the handbook, the same as Definitions 3.45.2 and 3.45.3). It also states Target T9 of the milestone HR3 as a definition of type `Prop` (Volume 9, Theorem 3.58.7 of the handbook).

Let `F` be a field that is finitely generated over `k`, and let `ν` be a valuation of `F` that is trivial on `k`. A state of `F` is a pair `(A, D)`. Here `A` is a regular local ring, essentially of finite type over `k`, with fraction field `F` and dominated by `ν`, and `D` is a part of a regular system of parameters of `A`. A monomial of `(A, D)` is a unit of `A` times a product of powers of the elements of `D` with exponents in `ℤ`. A later state of `(A, D)` is a state `(A', D')` with `A ⊆ A'` such that each element of `D` is a monomial of `(A', D')`. The field `F` has the property M if it has a state, and if for each state `(A, D)` and each finite set `Σ` of nonzero elements of `F` there is a later state `(A', D')` such that each element of `Σ` is a monomial of `(A', D')` and `Σ` is totally ordered by divisibility in `A'`.

Target T9: let `(F, ν)` be a valued function field over `k` of rank one, let `E` be a field with `k ⊆ E ⊆ F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence in `E` of transcendental type. If `E` has the property M, then `E(t)` has the property M.

The property M is a definition. Target T9 is a `Prop`. It is proved in the handbook (Volume 9, Theorem 3.58.7), and in Lean as `Singularity.T9Assembly.propertyMPseudoLimitStep_holds` in `Singularity/Valuation/T9Assembly.lean`. It is not an axiom, and no theorem of the library assumes it. Nothing in this file proves local uniformization.

## Main definitions

* `Singularity.IsState`: the pair `(A, D)` is a state of `K` for the valuation subring `V`.
* `Singularity.IsMonomial`: the element `s` of `K` is a monomial of `(A, D)`.
* `Singularity.IsLaterState`: the state `(A', D')` is a later state of `(A, D)`.
* `Singularity.DividesIn`: `s'` divides `s` in `A`, that is `s / s' ∈ A`.
* `Singularity.IsTotallyOrderedByDivisibility`: a finite set is totally ordered by divisibility in `A`.
* `Singularity.HasPropertyM`: the field `K` has the property M for the valuation subring `V`.
* `Singularity.IsPseudoCauchySeq`: a pseudo Cauchy sequence indexed by `ℕ`.
* `Singularity.IsPseudoLimit`: a limit of a pseudo Cauchy sequence.
* `Singularity.IsTranscendentalType`: a pseudo Cauchy sequence of transcendental type.
* `Singularity.PropertyMPseudoLimitStep`: the statement of Target T9.

## Main results

* `Singularity.isMonomial_of_isUnit` and `Singularity.isMonomial_one`: each unit of `A`, and in particular `1`, is a monomial of `(A, D)`.
* `Singularity.dividesIn_refl`: each nonzero element divides itself in `A`.
* `Singularity.isTotallyOrderedByDivisibility_singleton`: a set with one nonzero element is totally ordered by divisibility.
* `Singularity.HasPropertyM.exists_isState`: if `K` has the property M, then `K` has a state.
* `Singularity.IsPseudoCauchySeq.strictAnti`: for a pseudo Cauchy sequence `c`, the values `v(c (n + 1) - c n)` decrease strictly in multiplicative notation.
* `Singularity.IsPseudoLimit.strictAnti`: for a limit `t` of a pseudo Cauchy sequence `c`, the values `v(t - c n)` decrease strictly in multiplicative notation.

## The choices

A valuation of `K` is a valuation subring `V` of `K`, as in `Singularity/Statements/LocalUniformization.lean`. The definitions do not ask for a structure `Algebra k V`, as in `Singularity.HasLocalUniformization`. Each state gives a `k`-subalgebra `A` of `K` with `A ⊆ V`, so the property M implies that `V` contains `k`, that is, `V` is trivial on `k`.

The ring `A` of a state is a `k`-subalgebra of `K`. Mathlib has no instance `IsLocalRing A` for a subalgebra, so `Singularity.IsState` starts with `∃ _ : IsRegularLocalRing A`. The class `IsRegularLocalRing` of Mathlib gives the instance `IsLocalRing A`, and the later conditions use it. This is the form of `Singularity.localUniformization_inseparable`, where `∃ (_ : Field L)` gives an instance. The ring `A` is essentially of finite type over `k` (`Algebra.EssFiniteType k A`), and `K` is its fraction field (`IsFractionRing A K`).

The ring `A` is dominated by `V` if `A ⊆ V` and the maximal ideal of `A` is in the maximal ideal of `V`. The definition asks `(a : K) ∈ V` for each `a ∈ A`, and `v(a) < 1` for each `a ∈ A` that is not a unit of `A`. In a local ring the elements that are not units are the elements of the maximal ideal, so this is domination. The valuations are multiplicative, so `v(a) < 1` means `ν(a) > 0` in additive notation.

The set `D` is a `Finset` of elements of `A`, as in the handbook, where `D = {x_1, ..., x_r}` is a set. The condition "part of a regular system of parameters" is `Singularity.IsPartOfRegularSystemOfParameters` of `Singularity/Valuation/ToricStepRegular.lean`: there is a finite set `s`, disjoint from `D`, such that `D ∪ s` is a regular system of parameters (`Singularity.IsRegularSystemOfParameters`, a set of `dim A` elements that generates the maximal ideal). A monomial of `(A, D)` is an element `u ∏_{x ∈ D} x ^ (a x)` of `K` with `u` a unit of `A` and `a : A → ℤ`. Only the values of `a` on `D` matter. The powers are powers in the field `K` with exponents in `ℤ`.

In the property M, the set `Σ` is a `Finset` of `K` whose elements are not zero. The name `Σ` is a keyword of Lean, so the code uses `S`.

A pseudo Cauchy sequence of the handbook is indexed by a well ordered set without a last element. Here the index set is `ℕ`. The valuations are multiplicative, so the condition `ν(c_σ - c_ρ) < ν(c_τ - c_σ)` for `ρ < σ < τ` is `v(c τ - c σ) < v(c σ - c ρ)`. The element `t` is a limit if `v(t - c ρ) = v(c σ - c ρ)` for `ρ < σ`. The sequence is of transcendental type if for each polynomial `f` over `E` the value `v(f(c n))` is constant from some index on. The sequence takes values in `E`, and its values are compared in `F` by the map `algebraMap E F`.

Target T9 takes a field `E` with `[Algebra k E]`, a field `F` with `[Algebra E F]` and `[Algebra k F]` with `IsScalarTower k E F`, a valuation subring `W` of `F` that contains the image of `k`, and `t ∈ F` with `IntermediateField.adjoin E {t} = ⊤`. So `F = E(t)`. The valuation of `E` is `W.comap (algebraMap E F)`. The hypothesis `IsFunctionField k F` says that `F` is finitely generated over `k`, and `ringKrullDim W = 1` says that `W` has rank one. The hypothesis is `HasPropertyM k (W.comap (algebraMap E F))` and the conclusion is `HasPropertyM k W`.

The handbook takes a field `E(t)` inside a valued function field `F` of rank one. The Lean statement takes `F = E(t)`. The handbook form follows from the Lean form, applied to the subfield `E(t)` with the restriction of the valuation, if the restriction satisfies the hypotheses. A subextension of a finitely generated field extension is finitely generated. The restriction to `E(t)` of a valuation of rank one has rank at most one, and it is not trivial, because the values `v(c (n + 1) - c n)` decrease strictly. These facts are standard, but this file does not prove them. The Lean statement takes only pseudo Cauchy sequences indexed by `ℕ`, so it is a special case of the handbook statement. The handbook statement implies the Lean statement, because `ℕ` is a well ordered set without a last element.

## What is not proved

* Target T9 (`Singularity.PropertyMPseudoLimitStep`) is a statement, and this file does not prove it. It is proved in the handbook (Volume 9, Theorem 3.58.7), and in Lean as `Singularity.T9Assembly.propertyMPseudoLimitStep_holds`.
* The file does not prove that the property M gives local uniformization (Volume 9, Lemma 3.45.6 of the handbook). This is `Singularity.hasLocalUniformization_of_hasPropertyM` in `Singularity/Valuation/PropertyMLocalUniformization.lean`.
* The file does not prove that the Lean form of Target T9 implies the handbook form for a subfield `E(t)` of `F`, and it does not prove that a pseudo Cauchy sequence of rank one has a cofinal subsequence indexed by `ℕ`.
* The file does not prove that a field has the property M.

## References

* Volume 9, Sections 3.45, 3.47 and 3.58 of the handbook (states, the property M, and the step for a limit of a pseudo Cauchy sequence of transcendental type).
* [Kap42] I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942).
-/

universe u

namespace Singularity

section States

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **A state.** The pair `(A, D)` is a state of `K` for the valuation subring `V`: the `k`-subalgebra `A` of `K` is a regular local ring, essentially of finite type over `k`, with fraction field `K` and dominated by `V`, and the finite set `D` is a part of a regular system of parameters of `A`. Domination means that `A ⊆ V` and that each element of `A` that is not a unit of `A` has value less than 1. -/
def IsState (V : ValuationSubring K) (A : Subalgebra k K) (D : Finset A) : Prop :=
  ∃ _ : IsRegularLocalRing A, Algebra.EssFiniteType k A ∧ IsFractionRing A K ∧
    (∀ a : A, (a : K) ∈ V) ∧ (∀ a : A, ¬ IsUnit a → V.valuation (a : K) < 1) ∧
    IsPartOfRegularSystemOfParameters D

/-- **A monomial.** The element `s` of `K` is a monomial of `(A, D)`: there are a unit `u` of `A` and exponents `a x ∈ ℤ` with `s = u ∏_{x ∈ D} x ^ (a x)`. The powers are taken in the field `K`. -/
def IsMonomial (A : Subalgebra k K) (D : Finset A) (s : K) : Prop :=
  ∃ u : A, IsUnit u ∧ ∃ a : A → ℤ, s = (u : K) * ∏ x ∈ D, (x : K) ^ a x

/-- **A later state.** The pair `(A', D')` is a later state of `(A, D)` for the valuation subring `V`: `(A', D')` is a state, `A ⊆ A'`, and each element of `D` is a monomial of `(A', D')`. -/
def IsLaterState (V : ValuationSubring K) (A : Subalgebra k K) (D : Finset A)
    (A' : Subalgebra k K) (D' : Finset A') : Prop :=
  IsState V A' D' ∧ A ≤ A' ∧ ∀ x ∈ D, IsMonomial A' D' (x : K)

/-- **Divisibility in a subalgebra.** The element `s'` divides `s` in `A`: `s / s' ∈ A`. -/
def DividesIn (A : Subalgebra k K) (s' s : K) : Prop :=
  s / s' ∈ A

/-- **A set totally ordered by divisibility.** For each two elements `s` and `s'` of `S`, one of them divides the other in `A`. -/
def IsTotallyOrderedByDivisibility (A : Subalgebra k K) (S : Finset K) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, DividesIn A s s' ∨ DividesIn A s' s

variable (k) in
/-- **The property M** (Volume 9, Definition 3.47.1 of the handbook). The field `K` has a state for `V`, and for each state `(A, D)` and each finite set `S` of nonzero elements of `K` there is a later state `(A', D')` such that each element of `S` is a monomial of `(A', D')` and `S` is totally ordered by divisibility in `A'`. -/
def HasPropertyM (V : ValuationSubring K) : Prop :=
  (∃ (A : Subalgebra k K) (D : Finset A), IsState V A D) ∧
    ∀ (A : Subalgebra k K) (D : Finset A), IsState V A D → ∀ S : Finset K,
      (∀ s ∈ S, s ≠ 0) → ∃ (A' : Subalgebra k K) (D' : Finset A'),
        IsLaterState V A D A' D' ∧ (∀ s ∈ S, IsMonomial A' D' s) ∧
          IsTotallyOrderedByDivisibility A' S

/-- **A unit is a monomial.** Each unit `u` of `A` is a monomial of `(A, D)`, with all exponents 0. -/
theorem isMonomial_of_isUnit {A : Subalgebra k K} (D : Finset A) {u : A} (hu : IsUnit u) :
    IsMonomial A D (u : K) :=
  ⟨u, hu, fun _ => 0, by simp⟩

/-- **The element 1 is a monomial.** The element 1 of `K` is a monomial of `(A, D)`. -/
theorem isMonomial_one (A : Subalgebra k K) (D : Finset A) : IsMonomial A D 1 :=
  ⟨1, isUnit_one, fun _ => 0, by simp⟩

/-- **Divisibility is reflexive.** Each nonzero element `s` of `K` divides itself in `A`, because `s / s = 1 ∈ A`. -/
theorem dividesIn_refl (A : Subalgebra k K) {s : K} (hs : s ≠ 0) : DividesIn A s s := by
  show s / s ∈ A
  rw [div_self hs]
  exact one_mem A

/-- **A set with one element is totally ordered.** A set `{s}` with `s ≠ 0` is totally ordered by divisibility in `A`. -/
theorem isTotallyOrderedByDivisibility_singleton (A : Subalgebra k K) {s : K} (hs : s ≠ 0) :
    IsTotallyOrderedByDivisibility A {s} := by
  intro x hx y hy
  rw [Finset.mem_singleton] at hx hy
  rw [hx, hy]
  exact Or.inl (dividesIn_refl A hs)

/-- **The property M gives a state.** If `K` has the property M for `V`, then `K` has a state for `V`. This is the first part of the definition. -/
theorem HasPropertyM.exists_isState {V : ValuationSubring K} (h : HasPropertyM k V) :
    ∃ (A : Subalgebra k K) (D : Finset A), IsState V A D :=
  h.1

end States

section PseudoCauchy

variable {K : Type*} [Field K]

/-- **A pseudo Cauchy sequence indexed by `ℕ`.** For `ρ < σ < τ`, the value `v(c τ - c σ)` is less than `v(c σ - c ρ)`. In additive notation this is `ν(c_σ - c_ρ) < ν(c_τ - c_σ)`. -/
def IsPseudoCauchySeq (V : ValuationSubring K) (c : ℕ → K) : Prop :=
  ∀ ρ σ τ : ℕ, ρ < σ → σ < τ → V.valuation (c τ - c σ) < V.valuation (c σ - c ρ)

/-- **A limit of a pseudo Cauchy sequence.** The element `t` of `K` is a limit of the sequence `c`: `v(t - c ρ) = v(c σ - c ρ)` for `ρ < σ`. -/
def IsPseudoLimit (V : ValuationSubring K) (c : ℕ → K) (t : K) : Prop :=
  ∀ ρ σ : ℕ, ρ < σ → V.valuation (t - c ρ) = V.valuation (c σ - c ρ)

/-- **A sequence of transcendental type.** The sequence `c` in `E` is of transcendental type for the valuation subring `W` of `F`: for each polynomial `f` over `E`, the value `v(f(c n))` is constant from some index `N` on. The values are taken in `F`. -/
def IsTranscendentalType {E F : Type*} [Field E] [Field F] [Algebra E F]
    (W : ValuationSubring F) (c : ℕ → E) : Prop :=
  ∀ f : Polynomial E, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    W.valuation (algebraMap E F (f.eval (c n))) = W.valuation (algebraMap E F (f.eval (c N)))

/-- **The differences decrease.** For a pseudo Cauchy sequence `c`, the values `v(c (n + 1) - c n)` decrease strictly. In additive notation they increase strictly. -/
theorem IsPseudoCauchySeq.strictAnti {V : ValuationSubring K} {c : ℕ → K}
    (h : IsPseudoCauchySeq V c) : StrictAnti (fun n => V.valuation (c (n + 1) - c n)) :=
  strictAnti_nat_of_succ_lt fun n => by
    show V.valuation (c (n + 1 + 1) - c (n + 1)) < V.valuation (c (n + 1) - c n)
    exact h n (n + 1) (n + 1 + 1) (Nat.lt_add_one n) (Nat.lt_add_one (n + 1))

/-- **The distances to a limit decrease.** For a limit `t` of a pseudo Cauchy sequence `c`, the values `v(t - c n)` decrease strictly. In additive notation they increase strictly. -/
theorem IsPseudoLimit.strictAnti {V : ValuationSubring K} {c : ℕ → K} {t : K}
    (ht : IsPseudoLimit V c t) (hc : IsPseudoCauchySeq V c) :
    StrictAnti (fun n => V.valuation (t - c n)) :=
  strictAnti_nat_of_succ_lt fun n => by
    show V.valuation (t - c (n + 1)) < V.valuation (t - c n)
    rw [ht n (n + 1) (Nat.lt_add_one n), ht (n + 1) (n + 1 + 1) (Nat.lt_add_one (n + 1))]
    exact hc n (n + 1) (n + 1 + 1) (Nat.lt_add_one n) (Nat.lt_add_one (n + 1))

end PseudoCauchy

section Statement

/-- **The statement of Target T9 of the milestone HR3** (Volume 9, Theorem 3.58.7 of the handbook). Let `k ⊆ E ⊆ F` be fields, let `F` be finitely generated over `k`, and let `W` be a valuation subring of `F` of rank one that contains `k`. Let `t ∈ F` with `F = E(t)`, and let `t` be a limit of a pseudo Cauchy sequence `c` in `E`, indexed by `ℕ`, of transcendental type. If `E` has the property M for the restriction of `W`, then `F` has the property M for `W`.

This is a definition of a proposition, not an axiom. It is proved in the handbook, and in Lean as `Singularity.T9Assembly.propertyMPseudoLimitStep_holds`. The docstring of the file explains why the index set is `ℕ` and why `F = E(t)`. -/
def PropertyMPseudoLimitStep : Prop :=
  ∀ (k E F : Type u) [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
    [IsScalarTower k E F], IsFunctionField k F → ∀ W : ValuationSubring F,
      (∀ a : k, algebraMap k F a ∈ W) → ringKrullDim W = 1 →
        ∀ (t : F) (c : ℕ → E), IntermediateField.adjoin E {t} = ⊤ →
          IsPseudoCauchySeq W (fun n => algebraMap E F (c n)) →
          IsPseudoLimit W (fun n => algebraMap E F (c n)) t →
          IsTranscendentalType W c →
          HasPropertyM k (W.comap (algebraMap E F)) → HasPropertyM k W

end Statement

end Singularity
