/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7RadicalStepM
import Singularity.Valuation.T3RankOneDefectless
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Algebra.CharP.Lemmas

/-!
# The unobstructed step of case D (Target T7)

This module is part of the Lean work on Target T7 of the milestone S14 (issue #685, Level 7, box B7, case D of the step). It formalizes the part of Volume 9, Section 11.29 of the handbook ("The step of case D with a good ring below") that has no obstruction. The module `Singularity.Valuation.T7RadicalStepM` reduces the form M of Target T7 to case D (`Singularity.PropertyMPthRootStepDefect`). This module reduces case D further, to the obstructed steps of Problem 11.29.17.

The setting is the setting of `Singularity.PropertyMPthRootStep`: `k` is an algebraically closed field of characteristic `p`, `K` is a function field over `k` of transcendence degree `r + 1`, and `V` is a valuation of `K/k` of rank 1 with residue field `k` and rational rank `r`. The step is `L = K[z]` with `z ^ p = a`, and `W` is the valuation subring of `L` over `V`.

## Main definitions

* `Singularity.T7UnobstructedStep.MemPthAdjoin p a g`: the element `g` lies in the field `K ^ p (a)`, that is `g = ∑_{i < p} c_i ^ p a ^ i` with `c_i ∈ K`. Since `a ^ p ∈ K ^ p`, this set is the field `K ^ p (a)` of the handbook.
* `Singularity.T7UnobstructedStep.IsTypeM`: an element of type M on a good ring (Definition 11.29.2, part 2). It is `u x ^ b` with a unit `u` and `b ∉ p ℤ ^ m`.
* `Singularity.T7UnobstructedStep.IsTypeT`: an element of type T on a good ring (Definition 11.29.2, part 3), in the form used in the proof of Lemma 11.29.5, part 3. The ring `A` has a structure of a good ring in which `g` is one of the parameters.
* `Singularity.T7UnobstructedStep.IsUnobstructedStep`: the step is unobstructed (Definition 11.29.2, part 4). There is a good ring of `K` and an element `g ∈ K ^ p (a) \ K ^ p` of type M or of type T on it.
* `Singularity.PropertyMObstructedStep`: the form M of Target T7 for the obstructed steps of case D. This is Problem 11.29.17 in the form M. It is a named statement, not an axiom. It is solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields, and for each `p` it is proved in Lean as `Singularity.T7OpenProblems.propertyMObstructedStep_holds`.

## Main results

* `Singularity.T7UnobstructedStep.adjoin_eq_top_of_pow_eq`, `Singularity.T7UnobstructedStep.exists_pow_eq_of_memPthAdjoin`, `Singularity.T7UnobstructedStep.memPthAdjoin_of_pow_eq` and `Singularity.T7UnobstructedStep.exists_pow_eq_adjoin_eq_top_iff`: **Lemma 11.29.1**, statements 1 and 2 are equivalent. For `g ∈ K`, the element `g` is not a `p`-th power and has a `p`-th root `η` with `K[η] = L` if and only if `g ∈ K ^ p (a) \ K ^ p`. So the step depends only on the field `K ^ p (a)`.
* `Singularity.T7UnobstructedStep.exists_isGoodRing_of_pow_eq_param`: **Lemma 11.29.5, parts 2 and 3**, the chart of type T. Let `A` be a good ring of `K` with parameters `(x, t)`, and let `η ^ ℓ = t` with `ℓ > 0` and `L = K[η]`. Then `L` has a good ring with the parameters `(x, η)` that contains `A`.
* `Singularity.T7UnobstructedStep.hasPropertyM_of_isUnobstructedStep`: **Theorem 11.29.6** in the form M. If the step is unobstructed, then `L` has the property M. There is no hypothesis on the case of the step and no hypothesis that `K` has the property M.
* `Singularity.T7UnobstructedStep.propertyMPthRootStepDefect_of_obstructed`, `Singularity.T7UnobstructedStep.propertyMPthRootStep_of_obstructed` and `Singularity.T7UnobstructedStep.propertyMPthRootStep_iff_obstructed`: the form M of Target T7 holds if and only if `PropertyMObstructedStep` holds. So the form M of Target T7 comes down to the obstructed steps of case D.

## The proof

Lemma 11.29.1. If `g = ∑_{i < p} c_i ^ p a ^ i`, then `η = ∑_{i < p} c_i z ^ i` has `η ^ p = g`, because the Frobenius map is additive. Conversely each `η ∈ L` is `∑_{i < p} c_i z ^ i`, so `η ^ p ∈ K ^ p (a)`. If `g` is not a `p`-th power, then `X ^ p - g` is irreducible, so `K(η)` has the degree `p` over `K`, as `L = K(z)`. So `K(η) = L`.

Theorem 11.29.6. Let `g` be the generator of the step that the definition gives, and let `η ^ p = g` with `K[η] = L` (Lemma 11.29.1). If `g` is of type M on `A`, then the chart of Lemma 11.29.4 (`Singularity.T7RamifiedStep.exists_isGoodRing_of_pow_eq` with `ℓ = p`) gives a good ring of `L`. If `g` is a parameter `x'_i` of a good structure on `A`, then `g` is of type M with `b = e_i`. If `g` is the parameter `t'`, then the chart of type T gives a good ring of `L`. Proposition 3.50.7 (`Singularity.PropertyMOfGoodRing`) gives the property M of `L`. It holds with no hypothesis: `Singularity.T7GoodRing.propertyMOfGoodRing` with `Singularity.T3RankOneDefectless.rationalM_holds`.

The chart of type T. The ring `A'` is the localization of the `k`-algebra generated by the generators of `A` and `η` at the elements of value 1 (`Singularity.T2MonomialTransform.locSubalgebra`). Each generator is a constant modulo the ideal `(x, η)`, because `t = η ^ ℓ`. So `(x, η)` is the maximal ideal, and the residue field is `k`. The dimension formula (`Singularity.T2MonomialTransform.exists_isTranscendenceBasis_ringKrullDim`) gives `dim A' = m + 1`. So `A'` is regular with the regular system of parameters `(x, η)`. The handbook proves that `A' = A[η] ≅ A[Y]/(Y ^ p - t)`. The Lean proof does not need this.

## What is not proved

* Lemma 11.29.1, statement 3 (the line `K · da` in the module of differentials), and the last claim of Lemma 11.29.1 (the Frobenius map `L → K ^ p (a)`) are not in Lean.
* The definition of type T in the handbook asks for a regular system of parameters `(g, y_2, ..., y_{m+1})` whose values span a `ℚ`-vector space of dimension `m`. The proof of Lemma 11.29.5, part 3, chooses `m` of these elements with linearly independent values as `x'` and the remaining element as `t'`. The Lean definition `IsTypeT` is this good structure. The equivalence of the two forms is not in Lean.
* Lemma 11.29.5, part 1 (an element of `m_A \ m_A ^ 2` is not a `p`-th power), and the fact that an element of type M is not a `p`-th power, are not in Lean. The Lean definition of an unobstructed step asks that the generator `g` is not a `p`-th power, as Definition 11.29.2, part 4, does.
* Lemma 11.29.3 (the lattice), Theorem 11.29.8 (the fibration), Corollary 11.29.9, Proposition 11.29.10 (the descent) and the examples of Section 11.29 are not in Lean.
* This module does not prove the obstructed steps of case D (`Singularity.PropertyMObstructedStep`, Problem 11.29.17). They are proved in `Singularity.Valuation.T7OpenProblems` (`Singularity.T7OpenProblems.propertyMObstructedStep_holds`), by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields: each field of the class has the property M.

## References

* The handbook, Volume 9, Section 11.29 (Lemma 11.29.1, Definition 11.29.2, Lemmas 11.29.4 and 11.29.5, Theorem 11.29.6 and Problem 11.29.17), Section 11.33 (Theorem 11.33.3) and Section 3.50 (Proposition 3.50.7 and Lemma 3.50.10).
-/

open IsLocalRing Polynomial IntermediateField

universe u

namespace Singularity

namespace T7UnobstructedStep

open T2MonomialTransform T2ChartStep T7RamifiedStep

/-! ### The step depends only on a line -/

section Line

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The field `K ^ p (a)`** (Volume 9, Lemma 11.29.1 of the handbook). The element `g` is `∑_{i < p} c_i ^ p a ^ i` with `c_i ∈ K`. In characteristic `p` we have `a ^ p ∈ K ^ p`, so this set is the field `K ^ p (a)`. -/
def MemPthAdjoin (p : ℕ) (a g : K) : Prop :=
  ∃ c : ℕ → K, g = ∑ i ∈ Finset.range p, c i ^ p * a ^ i

/-- The element `a` lies in `K ^ p (a)`. -/
theorem memPthAdjoin_self {p : ℕ} (hp : 1 < p) (a : K) : MemPthAdjoin p a a := by
  refine ⟨fun i => if i = 1 then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    simp [hi, zero_pow (by omega : p ≠ 0)]
  · intro h
    exact absurd (Finset.mem_range.mpr hp) h

/-- **A `p`-th root of a non `p`-th power has the degree `p`.** If `g` is not a `p`-th power in `K` and `η ^ p = g` with `p` prime, then `[K(η) : K] = p`. The polynomial `X ^ p - g` is irreducible. -/
theorem finrank_adjoin_simple_eq {p : ℕ} (hp : p.Prime) {g : K} (hg : ∀ b : K, b ^ p ≠ g) {η : L}
    (hη : η ^ p = algebraMap K L g) : Module.finrank K K⟮η⟯ = p := by
  have hirr := X_pow_sub_C_irreducible_of_prime hp hg
  have hmon : (X ^ p - C g : K[X]).Monic := monic_X_pow_sub_C g hp.ne_zero
  have hroot : aeval η (X ^ p - C g : K[X]) = 0 := by simp [hη]
  have hint : IsIntegral K η := ⟨_, hmon, by rw [← aeval_def]; exact hroot⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon,
    natDegree_X_pow_sub_C]

/-- A `p`-th root of an element of `K` is integral over `K`. -/
theorem isIntegral_of_pow_eq {p : ℕ} (hp : p ≠ 0) {g : K} {η : L}
    (hη : η ^ p = algebraMap K L g) : IsIntegral K η := by
  refine ⟨X ^ p - C g, monic_X_pow_sub_C g hp, ?_⟩
  rw [← aeval_def]
  simp [hη]

/-- **Lemma 11.29.1, statement 2 gives statement 1, the degree.** Let `L = K[z]` with `z ^ p = a`, where `p` is prime and `a` is not a `p`-th power. Let `g ∈ K` not be a `p`-th power, and let `η ∈ L` with `η ^ p = g`. Then `L = K[η]`. Both `K(η)` and `L = K(z)` have the degree `p` over `K`. -/
theorem adjoin_eq_top_of_pow_eq {p : ℕ} (hp : p.Prime) {a : K} (ha : ∀ b : K, b ^ p ≠ a) {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) {g : K}
    (hg : ∀ b : K, b ^ p ≠ g) {η : L} (hη : η ^ p = algebraMap K L g) :
    Algebra.adjoin K {η} = ⊤ := by
  have hzint := isIntegral_of_pow_eq hp.ne_zero hz
  have hηint := isIntegral_of_pow_eq hp.ne_zero hη
  have hztop : K⟮z⟯ = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hzint.isAlgebraic).mpr hL
  have : FiniteDimensional K K⟮z⟯ := IntermediateField.adjoin.finiteDimensional hzint
  have heq : K⟮η⟯ = K⟮z⟯ := IntermediateField.eq_of_le_of_finrank_eq (hztop ▸ le_top)
    (by rw [finrank_adjoin_simple_eq hp hg hη, finrank_adjoin_simple_eq hp ha hz])
  rw [← IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hηint.isAlgebraic, heq, hztop]

/-- **Lemma 11.29.1, statement 2 gives a `p`-th root.** Let `z ^ p = a` in characteristic `p`, and let `g = ∑_{i < p} c_i ^ p a ^ i`. Then `η = ∑_{i < p} c_i z ^ i` has `η ^ p = g`, because the Frobenius map is additive. -/
theorem exists_pow_eq_of_memPthAdjoin {p : ℕ} [ExpChar L p] {a g : K} {z : L}
    (hz : z ^ p = algebraMap K L a) (hg : MemPthAdjoin p a g) :
    ∃ η : L, η ^ p = algebraMap K L g := by
  obtain ⟨c, rfl⟩ := hg
  refine ⟨∑ i ∈ Finset.range p, algebraMap K L (c i) * z ^ i, ?_⟩
  rw [sum_pow_char, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm i p, pow_mul, hz, map_mul, map_pow, map_pow]

/-- **Lemma 11.29.1, statement 1 gives statement 2.** Let `L = K[z]` with `z ^ p = a` in characteristic `p`. If `η ∈ L` has `η ^ p = g` with `g ∈ K`, then `g ∈ K ^ p (a)`. Write `η = ∑_{i < p} c_i z ^ i`. Then `g = η ^ p = ∑_{i < p} c_i ^ p a ^ i`. -/
theorem memPthAdjoin_of_pow_eq {p : ℕ} [ExpChar L p] (hp : p ≠ 0) {a : K} {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) {g : K} {η : L}
    (hη : η ^ p = algebraMap K L g) : MemPthAdjoin p a g := by
  obtain ⟨c, hc⟩ := T7RadicalStepM.exists_eq_sum_pow hp hz hL η
  refine ⟨c, (algebraMap K L).injective ?_⟩
  rw [← hη, hc, sum_pow_char, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm i p, pow_mul, hz, map_mul, map_pow, map_pow]

/-- **The step depends only on a line** (Volume 9, Lemma 11.29.1 of the handbook, statements 1 and 2). Let `L = K[z]` with `z ^ p = a` in characteristic `p`, where `p` is prime and `a` is not a `p`-th power. For `g ∈ K` the following are equivalent. 1. `g` is not a `p`-th power, and `g` has a `p`-th root `η ∈ L` with `K[η] = L`. 2. `g ∈ K ^ p (a) \ K ^ p`. -/
theorem exists_pow_eq_adjoin_eq_top_iff {p : ℕ} [ExpChar L p] (hp : p.Prime) {a : K}
    (ha : ∀ b : K, b ^ p ≠ a) {z : L} (hz : z ^ p = algebraMap K L a)
    (hL : Algebra.adjoin K {z} = ⊤) (g : K) :
    ((∀ b : K, b ^ p ≠ g) ∧ ∃ η : L, η ^ p = algebraMap K L g ∧ Algebra.adjoin K {η} = ⊤) ↔
      (MemPthAdjoin p a g ∧ ∀ b : K, b ^ p ≠ g) := by
  constructor
  · rintro ⟨hg, η, hη, -⟩
    exact ⟨memPthAdjoin_of_pow_eq hp.ne_zero hz hL hη, hg⟩
  · rintro ⟨hga, hg⟩
    obtain ⟨η, hη⟩ := exists_pow_eq_of_memPthAdjoin hz hga
    exact ⟨hg, η, hη, adjoin_eq_top_of_pow_eq hp ha hz hL hg hη⟩

end Line

/-! ### The two types and the unobstructed step -/

section Types

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **An element of type M** (Volume 9, Definition 11.29.2 of the handbook, part 2). Let `A` be a good ring with parameters `(x, t)`. The element `g` is `u x ^ b` with a unit `u` of `A` and `b ∈ ℤ ^ m \ p ℤ ^ m`. -/
def IsTypeM (p : ℕ) (A : Subalgebra k K) {m : ℕ} (x : Fin m → A) (g : K) : Prop :=
  ∃ u : A, IsUnit u ∧ ∃ b : Fin m → ℤ, (¬ ∀ i, (p : ℤ) ∣ b i) ∧
    g = (u : K) * laurentMonomial (fun i => (x i : K)) b

/-- **An element of type T** (Volume 9, Definition 11.29.2 of the handbook, part 3, in the form of the proof of Lemma 11.29.5, part 3). The ring `A` is a good ring with some parameters `(x', t')` for `V`, and `g` is one of the parameters. The handbook asks for a regular system of parameters `(g, y_2, ..., y_{m+1})` of `A` whose values span a `ℚ`-vector space of dimension `m`. Then `m` of these elements have linearly independent values, and they are the elements `x'`. -/
def IsTypeT (V : ValuationSubring K) (A : Subalgebra k K) (m : ℕ) (g : K) : Prop :=
  ∃ (x' : Fin m → A) (t' : A), IsGoodRing V A x' t' ∧ (g = (t' : K) ∨ ∃ i, g = (x' i : K))

variable (k) in
/-- **The unobstructed step** (Volume 9, Definition 11.29.2 of the handbook, part 4). The step `K(a ^ {1/p}) / K` is unobstructed if there is a good ring `A` of `K` with parameters `(x, t)` and a generator `g ∈ K ^ p (a) \ K ^ p` of the step that is of type M or of type T on `A`. Otherwise it is obstructed. -/
def IsUnobstructedStep (p m : ℕ) (V : ValuationSubring K) (a : K) : Prop :=
  ∃ (A : Subalgebra k K) (x : Fin m → A) (t : A), IsGoodRing V A x t ∧
    ∃ g : K, MemPthAdjoin p a g ∧ (∀ b : K, b ^ p ≠ g) ∧ (IsTypeM p A x g ∨ IsTypeT V A m g)

/-- A parameter `x_i` of a good ring is of type M, with the exponent `e_i`. -/
theorem isTypeM_param {p : ℕ} (hp : 1 < p) (A : Subalgebra k K) {m : ℕ} (x : Fin m → A)
    (i : Fin m) : IsTypeM p A x (x i : K) := by
  classical
  refine ⟨1, isUnit_one, Pi.single i 1, fun h => ?_, ?_⟩
  · have h1 := h i
    rw [Pi.single_eq_same] at h1
    have h2 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h1
    omega
  · rw [laurentMonomial_single, OneMemClass.coe_one, one_mul]

end Types

/-! ### The chart of type T -/

section ChartT

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **The chart of type T** (Volume 9, Lemma 11.29.5 of the handbook, parts 2 and 3). Let `A` be a good ring of `K` with parameters `(x, t)`, let `ℓ > 0`, and let `η ∈ L` with `η ^ ℓ = t` and `L = K[η]`. Let `W` be a valuation subring of `L` over `V`, and let `trdeg_k L = m + 1`. Then `L` has a good ring `A'` for `W` with the parameters `(x, η)`, and `A ⊆ A'`. -/
theorem exists_isGoodRing_of_pow_eq_param {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hres : Function.Surjective (algebraMap k (ResidueField V)))
    {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) {m : ℕ}
    (htr : Algebra.trdeg k L = (m + 1 : ℕ)) {A : Subalgebra k K} {x : Fin m → A} {t : A}
    (hA : IsGoodRing V A x t) {ℓ : ℕ} (hℓ : 0 < ℓ) {η : L} (hη : η ^ ℓ = algebraMap K L t)
    (hL : Algebra.adjoin K {η} = ⊤) :
    ∃ (A' : Subalgebra k L) (x' : Fin m → A') (t' : A'), IsGoodRing W A' x' t' ∧
      (t' : L) = η ∧ (∀ y ∈ A, algebraMap K L y ∈ A') ∧
      ∀ i, (x' i : L) = algebraMap K L (x i : K) := by
  have hst := hA.isState
  have hx0 : ∀ i, (x i : K) ≠ 0 := hA.coe_ne_zero
  obtain ⟨hreg, hess, hfr, hmem, hdom, -, -, hrsp, hind⟩ := hA
  have := hreg
  have := hess
  have := hfr
  -- The values in `A`.
  have hxmax : ∀ i, x i ∈ maximalIdeal A := fun i => hrsp.mem_maximalIdeal
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have htmax : t ∈ maximalIdeal A := hrsp.mem_maximalIdeal (Finset.mem_insert_self _ _)
  have hvx : ∀ i, V.valuation (x i : K) < 1 := fun i => hdom _ ((mem_maximalIdeal _).mp (hxmax i))
  have hvt : V.valuation (t : K) < 1 := hdom _ ((mem_maximalIdeal _).mp htmax)
  have hvk : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k K c) = 1 := by
    intro c hc
    have h1 : IsUnit (algebraMap k A c) := (isUnit_iff_ne_zero.mpr hc).map (algebraMap k A)
    have h2 := hst.valuation_eq_one_of_isUnit h1
    rwa [Subalgebra.coe_algebraMap] at h2
  have hresA : ∀ y : A, ∃ c : k, ¬ IsUnit (y - algebraMap k A c) := by
    intro y
    obtain ⟨c, hc⟩ := T2ChartStep.exists_valuation_sub_lt_one hres (hmem y)
    refine ⟨c, fun h => ?_⟩
    have h1 := hst.valuation_eq_one_of_isUnit h
    rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap] at h1
    rw [h1] at hc
    exact lt_irrefl _ hc
  -- The images in `L`.
  set X : Fin m → L := fun i => algebraMap K L (x i : K) with hX_def
  have hindX : ∀ a' : Fin m → ℤ, W.valuation (laurentMonomial X a') = 1 → a' = 0 := by
    intro a' h
    apply hind a'
    rw [hX_def, ← map_laurentMonomial, valuation_map_eq_one_iff hW] at h
    exact h
  have hvη : W.valuation η < 1 := by
    have h1 : W.valuation η ^ ℓ < 1 := by
      rw [← map_pow, hη]
      exact (valuation_map_lt_one_iff hW _).mpr hvt
    by_contra h
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp h)))
  have hηW : η ∈ W := (W.valuation_le_one_iff η).mp hvη.le
  -- The ring `R₀` and the ring `A'`.
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k A).mp hess
  set G : Finset L := insert η (σ.image (fun y : A => algebraMap K L (y : K))) with hG
  set R0 : Subalgebra k L := Algebra.adjoin k (G : Set L) with hR0
  have hmemW : ∀ y : A, algebraMap K L (y : K) ∈ W := by
    intro y
    rw [← ValuationSubring.mem_comap, hW]
    exact hmem y
  have hGW : ∀ g ∈ G, g ∈ W := by
    intro g hg
    rcases Finset.mem_insert.mp hg with hg | hg
    · rw [hg]
      exact hηW
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hg
      exact hmemW y
  have hR0W : ∀ y ∈ R0, y ∈ W := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem g hg => exact hGW g (Finset.mem_coe.mp hg)
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k K L]
      exact hmemW (algebraMap k A c)
    | add y y' _ _ hy hy' => exact W.add_mem _ _ hy hy'
    | mul y y' _ _ hy hy' => exact W.mul_mem _ _ hy hy'
  set A' : Subalgebra k L := locSubalgebra W R0 with hA'
  have hA'loc : IsLocalRing A' := isLocalRing_locSubalgebra hR0W
  have hR0A' : R0 ≤ A' := le_locSubalgebra W R0
  have hGR0 : ∀ g ∈ G, g ∈ R0 := fun g hg => Algebra.subset_adjoin (Finset.mem_coe.mpr hg)
  have hηR0 : η ∈ R0 := hGR0 _ (Finset.mem_insert_self _ _)
  have hunit : ∀ y : A', IsUnit y ↔ W.valuation (y : L) = 1 := isUnit_iff_valuation_eq_one hR0W
  have hAL : ∀ y ∈ A, algebraMap K L y ∈ A' := by
    intro y hy
    obtain ⟨s, hs, hsu, hys⟩ := hσ ⟨y, hy⟩
    have hmapσ : ∀ w ∈ Algebra.adjoin k (σ : Set A), algebraMap K L (w : K) ∈ R0 := by
      intro w hw
      have hle : (Algebra.adjoin k (σ : Set A)).map
          ((IsScalarTower.toAlgHom k K L).comp A.val) ≤ R0 := by
        rw [AlgHom.map_adjoin]
        apply Algebra.adjoin_mono
        rintro _ ⟨w', hw', rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw')))
      exact hle ⟨w, hw, rfl⟩
    have hvs : W.valuation (algebraMap K L (s : K)) = 1 :=
      (valuation_map_eq_one_iff hW _).mpr (hst.valuation_eq_one_of_isUnit hsu)
    refine ⟨algebraMap K L ((⟨y, hy⟩ * s : A) : K), hmapσ _ hys, algebraMap K L (s : K),
      hmapσ _ hs, hvs, ?_⟩
    rw [Subalgebra.coe_mul, map_mul,
      mul_div_cancel_right₀ _ (ne_zero_of_valuation_eq_one W hvs)]
  -- The map `A → A'`.
  let φ : A →ₐ[k] A' :=
    ((IsScalarTower.toAlgHom k K L).comp A.val).codRestrict A' fun y => hAL _ y.2
  have hφ : ∀ y : A, (φ y : L) = algebraMap K L (y : K) := fun y => rfl
  -- The parameters `ζ` of `A'`.
  let ζ : Option (Fin m) → A' := fun o => o.elim ⟨η, hR0A' hηR0⟩ (fun l => φ (x l))
  set J : Ideal A' := Ideal.span (Set.range ζ) with hJ
  have hmaxJ : ∀ y : A, y ∈ maximalIdeal A → φ y ∈ J := by
    intro y hy
    rw [← hrsp.1] at hy
    have hle : (Ideal.span ((insert t (Finset.univ.image x) : Finset A) : Set A)).map φ ≤ J := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨d, hd, rfl⟩
      rw [Finset.mem_coe, Finset.mem_insert] at hd
      rcases hd with hd | hd
      · have heq : φ d = ζ none ^ ℓ := by
          apply Subtype.ext
          rw [hφ, SubmonoidClass.coe_pow, hd]
          exact hη.symm
        rw [heq]
        exact J.pow_mem_of_mem (Ideal.subset_span ⟨none, rfl⟩) ℓ hℓ
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
        exact Ideal.subset_span ⟨some i, rfl⟩
    exact hle (Ideal.mem_map_of_mem _ hy)
  -- Each element of `R₀` is a constant modulo `J`.
  have hkey : ∀ y (hy : y ∈ R0), ∃ c' : k, (⟨y, hR0A' hy⟩ : A') - algebraMap k A' c' ∈ J := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem g hg =>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hg) with hg' | hg'
      · subst hg'
        refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        exact Ideal.subset_span ⟨none, rfl⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hg'
        obtain ⟨c', hc'⟩ := hresA w
        refine ⟨c', ?_⟩
        have h1 := hmaxJ _ ((mem_maximalIdeal _).mpr hc')
        convert h1 using 1
        rw [map_sub, AlgHom.commutes]
        rfl
    | algebraMap c' =>
      refine ⟨c', ?_⟩
      convert J.zero_mem using 1
      exact sub_eq_zero.mpr (Subtype.ext (by simp))
    | add y y' hy hy' ihy ihy' =>
      obtain ⟨c1, h1⟩ := ihy
      obtain ⟨c2, h2⟩ := ihy'
      refine ⟨c1 + c2, ?_⟩
      convert J.add_mem h1 h2 using 1
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_algebraMap, map_add]
      ring
    | mul y y' hy hy' ihy ihy' =>
      obtain ⟨c1, h1⟩ := ihy
      obtain ⟨c2, h2⟩ := ihy'
      refine ⟨c1 * c2, ?_⟩
      convert J.add_mem (J.mul_mem_right ⟨y', hR0A' hy'⟩ h1)
        (J.mul_mem_left (algebraMap k A' c1) h2) using 1
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
        Subalgebra.coe_algebraMap, map_mul]
      ring
  -- The ideal `J` is the maximal ideal of `A'`.
  have hvkL : ∀ c' : k, c' ≠ 0 → W.valuation (algebraMap k L c') = 1 := by
    intro c' hc'
    rw [IsScalarTower.algebraMap_apply k K L, valuation_map_eq_one_iff hW]
    exact hvk c' hc'
  have hζmax : ∀ o, ζ o ∈ maximalIdeal A' := by
    intro o
    rw [mem_maximalIdeal, mem_nonunits_iff, hunit]
    cases o with
    | none => exact ne_of_lt hvη
    | some l => exact ne_of_lt ((valuation_map_lt_one_iff hW _).mpr (hvx l))
  have hJle : J ≤ maximalIdeal A' := by
    rw [hJ, Ideal.span_le]
    rintro _ ⟨o, rfl⟩
    exact hζmax o
  have hvlt : ∀ y : A', y ∈ maximalIdeal A' → W.valuation (y : L) < 1 := by
    intro y hy
    rw [mem_maximalIdeal, mem_nonunits_iff, hunit] at hy
    exact lt_of_le_of_ne (valuation_le_one_of_locSubalgebra hR0W y) hy
  have hJmax : J = maximalIdeal A' := by
    refine le_antisymm hJle fun y hy => ?_
    obtain ⟨a1, ha1, a2, ha2, hva2, hya⟩ := y.2
    obtain ⟨c', hc'⟩ := hkey a1 ha1
    have ha20 : a2 ≠ 0 := ne_zero_of_valuation_eq_one W hva2
    have ha2u : IsUnit (⟨a2, hR0A' ha2⟩ : A') := (hunit _).mpr hva2
    have hya2 : y * ⟨a2, hR0A' ha2⟩ = ⟨a1, hR0A' ha1⟩ := by
      apply Subtype.ext
      change (y : L) * a2 = a1
      rw [hya, div_mul_cancel₀ _ ha20]
    have hc'0 : c' = 0 := by
      by_contra hne
      have h1 : W.valuation a1 < 1 := by
        have h2 : a1 = (y : L) * a2 := by rw [hya, div_mul_cancel₀ _ ha20]
        rw [h2, map_mul, hva2, mul_one]
        exact hvlt y hy
      have h2 : W.valuation (a1 - algebraMap k L c') < 1 := hvlt _ (hJle hc')
      have h3 := hvkL c' hne
      have h4 : algebraMap k L c' = a1 - (a1 - algebraMap k L c') := by ring
      rw [h4] at h3
      have h5 := lt_of_le_of_lt (Valuation.map_sub W.valuation _ _) (max_lt h1 h2)
      rw [h3] at h5
      exact lt_irrefl _ h5
    rw [hc'0, map_zero, sub_zero, ← hya2] at hc'
    exact (Ideal.mul_unit_mem_iff_mem _ ha2u).mp hc'
  -- The residue field of `A'` is `k`.
  have hresL : ∀ y : A', ∃ c' : k, ¬ IsUnit (y - algebraMap k A' c') := by
    intro y
    obtain ⟨a1, ha1, a2, ha2, hva2, hya⟩ := y.2
    obtain ⟨ca, hca⟩ := hkey a1 ha1
    obtain ⟨cb, hcb⟩ := hkey a2 ha2
    have ha20 : a2 ≠ 0 := ne_zero_of_valuation_eq_one W hva2
    have ha2u : IsUnit (⟨a2, hR0A' ha2⟩ : A') := (hunit _).mpr hva2
    have hcb0 : cb ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, hJmax] at hcb
      exact (mem_maximalIdeal _).mp hcb ha2u
    refine ⟨ca * cb⁻¹, fun hy => ?_⟩
    have hmemJ : (y - algebraMap k A' (ca * cb⁻¹)) * ⟨a2, hR0A' ha2⟩ ∈ J := by
      have heq : (y - algebraMap k A' (ca * cb⁻¹)) * ⟨a2, hR0A' ha2⟩ =
          ((⟨a1, hR0A' ha1⟩ : A') - algebraMap k A' ca) -
            algebraMap k A' (ca * cb⁻¹) * ((⟨a2, hR0A' ha2⟩ : A') - algebraMap k A' cb) := by
        have hcbL : algebraMap k L cb ≠ 0 := (_root_.map_ne_zero _).mpr hcb0
        apply Subtype.ext
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul,
          map_inv₀]
        rw [hya]
        field_simp
        ring
      rw [heq]
      exact J.sub_mem hca (J.mul_mem_left _ hcb)
    rw [hJmax] at hmemJ
    exact (mem_maximalIdeal _).mp hmemJ (hy.mul ha2u)
  have hessL : Algebra.EssFiniteType k A' := essFiniteType_locSubalgebra (V := W) G
  have : IsNoetherianRing A' := isNoetherianRing_of_essFiniteType k A'
  -- The fraction field of `A'` is `L`.
  have hfrL : IsFractionRing A' L := by
    set F0 : Subfield L := Subfield.closure (A' : Set L) with hF0
    have hA'F : ∀ y ∈ A', y ∈ F0 := fun y hy => Subfield.subset_closure hy
    have hKF : ∀ y : K, algebraMap K L y ∈ F0 := by
      intro y
      obtain ⟨a1, a2, -, h⟩ := IsFractionRing.div_surjective (A := A) y
      rw [← h, map_div₀]
      exact F0.div_mem (hA'F _ (hAL _ a1.2)) (hA'F _ (hAL _ a2.2))
    have hηF : η ∈ F0 := hA'F _ (hR0A' hηR0)
    have hall : ∀ y : L, y ∈ F0 := by
      intro y
      have hy : y ∈ Algebra.adjoin K {η} := by rw [hL]; exact Algebra.mem_top
      induction hy using Algebra.adjoin_induction with
      | mem w hw => rw [Set.mem_singleton_iff.mp hw]; exact hηF
      | algebraMap c' => exact hKF c'
      | add w w' _ _ hw hw' => exact F0.add_mem hw hw'
      | mul w w' _ _ hw hw' => exact F0.mul_mem hw hw'
    have : FaithfulSMul A' L :=
      (faithfulSMul_iff_algebraMap_injective A' L).mpr Subtype.val_injective
    refine IsFractionRing.of_field A' L fun y => ?_
    obtain ⟨a1, ha1, a2, ha2, h⟩ := Subfield.mem_closure_iff.mp (hall y)
    have hcl : Subring.closure (A' : Set L) ≤ A'.toSubring := Subring.closure_le.mpr subset_rfl
    exact ⟨⟨a1, hcl ha1⟩, ⟨a2, hcl ha2⟩, h.symm⟩
  -- The dimension and the regularity of `A'`.
  have hdimL : ringKrullDim A' = (m + 1 : ℕ) := by
    obtain ⟨s, xs, hxs, hs⟩ := exists_isTranscendenceBasis_ringKrullDim A' hresL
    have h := hxs.lift_cardinalMk_eq_trdeg
    rw [htr] at h
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_inj] at h
    rw [hs, h]
  have hspanL : Ideal.span ((Finset.univ.image ζ : Finset A') : Set A') = maximalIdeal A' := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hJmax
  have hcardle : (Finset.univ.image ζ).card ≤ m + 1 := by
    refine Finset.card_image_le.trans ?_
    simp
  obtain ⟨-, hcardL⟩ := isPart_of_span_eq hdimL hspanL hcardle
  have hζinj : Function.Injective ζ := by
    have h1 : (Finset.univ.image ζ).card = (Finset.univ : Finset (Option (Fin m))).card := by
      rw [hcardL, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have h2 := Finset.card_image_iff.mp h1
    rw [Finset.coe_univ] at h2
    exact Set.injOn_univ.mp h2
  have hregL : IsRegularLocalRing A' := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A' ?_
    rw [hdimL, ← hspanL]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite
      (R := A') (Finset.univ.image ζ).finite_toSet
    rw [Set.ncard_coe_finset] at h1
    exact_mod_cast h1.trans hcardle
  have hins : insert (ζ none) (Finset.univ.image fun l => ζ (some l)) = Finset.univ.image ζ := by
    ext y
    rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨l, -, rfl⟩)
      · exact ⟨none, Finset.mem_univ _, rfl⟩
      · exact ⟨some l, Finset.mem_univ _, rfl⟩
    · rintro ⟨o, -, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some l => exact Or.inr ⟨l, Finset.mem_univ _, rfl⟩
  refine ⟨A', fun l => ζ (some l), ζ none, ⟨hregL, hessL, hfrL,
    fun y => mem_of_mem_locSubalgebra hR0W y.2,
    fun y hy => lt_of_le_of_ne (valuation_le_one_of_locSubalgebra hR0W y)
      (fun h => hy ((hunit y).mpr h)), hζinj.comp (Option.some_injective _), ?_, ?_,
    fun b' hb' => hindX b' hb'⟩, rfl, hAL, fun i => rfl⟩
  · rintro ⟨l, hl⟩
    exact Option.some_ne_none l (hζinj hl)
  · rw [hins]
    exact ⟨hspanL, by rw [hcardL, hdimL]⟩

end ChartT

/-! ### The criterion -/

/-- **The criterion in the form M** (Volume 9, Theorem 11.29.6 of the handbook, with Proposition 3.50.7). Let `L = K[z]` with `z ^ p = a` in the setting of `Singularity.PropertyMPthRootStep`, and let `W` be the valuation subring of `L` over `V`. If the step is unobstructed, then `L` has a good ring, so `L` has the property M. Lemma 11.29.1 gives a `p`-th root `η` of the generator `g` with `K[η] = L`. The chart of type M (`Singularity.T7RamifiedStep.exists_isGoodRing_of_pow_eq`) or the chart of type T (`exists_isGoodRing_of_pow_eq_param`) gives a good ring of `L`. Proposition 3.50.7 (`Singularity.T7GoodRing.propertyMOfGoodRing` with `Singularity.T3RankOneDefectless.rationalM_holds`) gives the property M. The theorem has no hypothesis on the case of the step, and it does not ask that `K` has the property M. -/
theorem hasPropertyM_of_isUnobstructedStep {p r : ℕ} [hp : Fact p.Prime] {k K : Type u}
    [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = (r + 1 : ℕ)) {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] (hV : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hr : rationalRank V = r)
    {a : K} (ha : ∀ b : K, b ^ p ≠ a) (hU : IsUnobstructedStep k p r V a) {L : Type u} [Field L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] {z : L} (hz : z ^ p = algebraMap K L a)
    (hL : Algebra.adjoin K {z} = ⊤) {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) :
    HasPropertyM k W := by
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have : FiniteDimensional K L :=
    T7ClassClosure.finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  have hq := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL
  have hkW : ∀ c : k, algebraMap k L c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, ← ValuationSubring.mem_comap, hW,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  let : Algebra k W := ((algebraMap k L).codRestrict W hkW).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htrL : Algebra.trdeg k L = (r + 1 : ℕ) :=
    (trdeg_eq_of_finiteDimensional (K := K)).trans htr
  obtain ⟨A, x, t, hA, g, hga, hg, htype⟩ := hU
  obtain ⟨η, hη⟩ := exists_pow_eq_of_memPthAdjoin hz hga
  have hηL := adjoin_eq_top_of_pow_eq hp.out ha hz hL hg hη
  -- The chart of type M.
  have hM : ∀ {x : Fin r → A} {t : A}, IsGoodRing V A x t → IsTypeM p A x g →
      ∃ (A' : Subalgebra k L) (x' : Fin r → A') (t' : A'), IsGoodRing W A' x' t' := by
    rintro x t hA ⟨u, hu, b, hb, hgb⟩
    obtain ⟨A', x', t', hA', -⟩ :=
      exists_isGoodRing_of_pow_eq hres hW htrL hA hp.out hu hb (by rw [← hgb]; exact hη) hηL
    exact ⟨A', x', t', hA'⟩
  have hS : ∃ (A' : Subalgebra k L) (x' : Fin r → A') (t' : A'), IsGoodRing W A' x' t' := by
    rcases htype with htM | ⟨x', t', hA', hgt | ⟨i, hgi⟩⟩
    · exact hM hA htM
    · obtain ⟨A', x'', t'', hA'', -⟩ :=
        exists_isGoodRing_of_pow_eq_param hres hW htrL hA' hp.out.pos (by rw [← hgt]; exact hη)
          hηL
      exact ⟨A', x'', t'', hA''⟩
    · exact hM hA' (by rw [hgi]; exact isTypeM_param hp.out.one_lt A x' i)
  obtain ⟨A', x', t', hA'⟩ := hS
  exact T7GoodRing.propertyMOfGoodRing p r T3RankOneDefectless.rationalM_holds k L
    (T7ClassClosure.isFunctionField_of_finiteDimensional hK) htrL W
    ((T7ClassClosure.ringKrullDim_eq_of_pow_mem hq hW).trans hV)
    (T7ClassClosure.surjective_algebraMap_residueField_of_pow_mem hq hW hres)
    ((T7ClassClosure.rationalRank_eq_of_pow_mem hq hW).trans hr) A' x' t' hA'

/-- **A good ring gives the property M, with no hypothesis** (Volume 9, Proposition 3.50.7 of the handbook, statement 2 gives statement 1). For a prime `p`, the implication `Singularity.PropertyMOfGoodRing p m` holds: in the Setting, a field with a good ring has the property M. It is `Singularity.T7GoodRing.propertyMOfGoodRing` with `Singularity.T3RankOneDefectless.rationalM_holds`. It asserts the property M for no field: a field without a good ring gets nothing from it. -/
theorem propertyMOfGoodRing_holds (p m : ℕ) [Fact p.Prime] : PropertyMOfGoodRing.{u} p m :=
  T7GoodRing.propertyMOfGoodRing p m T3RankOneDefectless.rationalM_holds

end T7UnobstructedStep

section Statements

/-- **The obstructed step of case D in the form M** (Volume 9, Problem 11.29.17 of the handbook, in the form M). This is the statement `Singularity.PropertyMPthRootStepDefect` for the steps that are obstructed in the sense of Definition 11.29.2 (`Singularity.T7UnobstructedStep.IsUnobstructedStep`). The handbook states the problem for a wild field with `r = 3` and `d(L) = 4`. This statement asks it for each `r`. This is a definition of a proposition, not an axiom. It is solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields: each field of the class has the property M (`Singularity.PropertyMWildCorankOne` and `Singularity.PropertyMTameCorankOne`), so `L` has the property M for `W`. For each `p` it is proved in Lean as `Singularity.T7OpenProblems.propertyMObstructedStep_holds`. -/
def PropertyMObstructedStep (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r → HasPropertyM k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ¬ HasBestPthPowerApproximation p V a →
              ¬ T7UnobstructedStep.IsUnobstructedStep k p r V a →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

end Statements

namespace T7UnobstructedStep

/-- **Case D from the obstructed steps** (Volume 9, Theorem 11.29.6 and Problem 11.29.17 of the handbook). The named statement `Singularity.PropertyMObstructedStep p r` gives `Singularity.PropertyMPthRootStepDefect p r`. An unobstructed step keeps the property M by `hasPropertyM_of_isUnobstructedStep`. -/
theorem propertyMPthRootStepDefect_of_obstructed (p r : ℕ) [Fact p.Prime]
    (h : PropertyMObstructedStep.{u} p r) : PropertyMPthRootStepDefect.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hM a ha hD L _ _ _ _ z hz hL W hW
  by_cases hU : IsUnobstructedStep k p r V a
  · exact hasPropertyM_of_isUnobstructedStep hK htr hV hres hr ha hU hz hL hW
  · exact h k K hK htr V hV hres hr hM a ha hD hU L z hz hL W hW

/-- **The form M of Target T7 from the obstructed steps.** The named statement `Singularity.PropertyMObstructedStep p r` gives the form M of Target T7, `Singularity.PropertyMPthRootStep p r`. Case R is `Singularity.T7RadicalStepM.propertyMPthRootStep_iff_defect`. -/
theorem propertyMPthRootStep_of_obstructed (p r : ℕ) [Fact p.Prime]
    (h : PropertyMObstructedStep.{u} p r) : PropertyMPthRootStep.{u} p r :=
  (T7RadicalStepM.propertyMPthRootStep_iff_defect p r).mpr
    (propertyMPthRootStepDefect_of_obstructed p r h)

/-- **The form M of Target T7 comes down to the obstructed step** (Volume 9, Theorem 11.8.7, Theorem 11.29.6 and Problem 11.29.17 of the handbook). For each prime `p`, the form M of Target T7 holds if and only if the obstructed steps of case D keep the property M. It needs no named input. -/
theorem propertyMPthRootStep_iff_obstructed (p r : ℕ) [Fact p.Prime] :
    PropertyMPthRootStep.{u} p r ↔ PropertyMObstructedStep.{u} p r := by
  refine ⟨fun h => ?_, propertyMPthRootStep_of_obstructed p r⟩
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hM a ha _ _ L _ _ _ _ z hz hL W hW
  exact h k K hK htr V hV hres hr hM a ha L z hz hL W hW

end T7UnobstructedStep

end Singularity
