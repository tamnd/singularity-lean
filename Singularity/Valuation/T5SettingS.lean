/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Perturb
import Singularity.Valuation.TranscendenceDefectTwo

/-!
# Setting S and the breadth of the pseudo Cauchy sequence

This file is Level 7 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678), box G1. It states Setting S of the step of algebraic type (Volume 9, Definition 3.59.1 of the handbook) as a structure, and it proves Lemma 3.59.2: the breadth of the pseudo Cauchy sequence (pCs) is the distance of `t` from `E`, and it is finite.

All fields are intermediate fields of a field `Ω` with a valuation subring `W`. The values are in multiplicative notation, so a larger additive value is a smaller multiplicative value. A pCs is indexed by `ℕ`. The breadth `δ` of a pCs `(c n)` with the limit `t` is the supremum of the additive values `ν(t - c n)`. In multiplicative notation, `δ < ∞` means that there is `y ≠ 0` with `v y ≤ v(t - c n)` for each `n`.

1. **Values that are eventually constant.** A polynomial `f` has an eventually constant value along a sequence `a` if the value `v(f(a n))` is constant from some index on (`IsEventuallyConstValue`). A pCs of transcendental type gives an eventually constant value to each polynomial (`IsTranscendentalType.isEventuallyConstValue`).
2. **Limits of a pCs** (Lemma 3.59.2, part 3). Let `t` be a limit of the pCs `c`. If `v(t - b) ≤ v(t - c n)` for each `n`, then `b` is a limit (`isPseudoLimit_of_le`). If `v(b - c n) = v(t - c n)` from some index on, then `b` is a limit (`isPseudoLimit_of_eventually_eq`). If `b` is not a limit, then `v(c n - b)` is eventually the constant `v(t - b)` (`eventually_valuation_sub_eq_of_not_isPseudoLimit`).
3. **Setting S** (Definition 3.59.1). The structure `SettingS` collects the data of the step of algebraic type that the proofs use: the field `E`, the element `t` transcendental over `E` with `E(t)/E` immediate, a pCs `c` in `E` with the limit `t` and no limit in `E`, and a monic polynomial `g` over `E` of least degree whose value along `c` is not eventually constant. The structure `FullSettingS` adds the residue field `K`, the property M of `E` and the function fields. Setting S gives a pCs of algebraic type (`SettingS.not_isTranscendentalType`).
4. **The breadth** (Lemma 3.59.2, parts 1 and 2). For each `b ∈ E` there is `n` with `v(t - c n) < v(t - b)` (`SettingS.exists_lt`). The breadth is finite (`SettingS.exists_bound`). The proof is the Taylor formula at `t`: if the breadth is infinite, then the value of `g` along `c` is eventually `v(g(t))`. So the distance of `t` from `E` is finite (`SettingS.hasFiniteDistance`), and a bound for the breadth is the same as a bound for the distance (`SettingS.bound_iff`).

## Main results

* `SettingS` and `FullSettingS`: Setting S (Definition 3.59.1).
* `isPseudoLimit_of_le`, `isPseudoLimit_of_eventually_eq` and `eventually_valuation_sub_eq_of_not_isPseudoLimit`: Lemma 3.59.2, part 3, and the limits of a pCs.
* `SettingS.exists_lt`, `SettingS.exists_bound`, `SettingS.hasFiniteDistance` and `SettingS.bound_iff`: Lemma 3.59.2, parts 1 and 2 (box G1).

## What is not proved

* The handbook indexes a pCs by a totally ordered set `Λ` with no largest element. This file takes `Λ = ℕ`, as `Singularity.IsPseudoCauchySeq` does.
* The handbook defines the breadth as an element of `ℝ ∪ {∞}`. This file states the results with bounds and does not define the supremum.
* The dichotomy of Kaplansky (Lemma 3.59.3) is not proved here. The proofs of Proposition 3.59.4 in `Singularity/Valuation/T5SettingSRoot.lean` use the roots of the polynomials in place of it.

## References

* The handbook, Volume 9, Definition 3.59.1 (Setting S) and Lemma 3.59.2 (the breadth).
* The handbook, Volume 9, Definitions 3.58.1 and 3.58.2 (pseudo Cauchy sequences and the type).
* The plan of Target T5 (issue #678): the box G1.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5SettingS

/-! ### Values that are eventually constant -/

section EventuallyConst

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- **An eventually constant value.** The value `v(f(a n))` of the polynomial `f` along the sequence `a` is constant from some index `N` on. -/
def IsEventuallyConstValue {R : Type*} [CommRing R] [Algebra R Ω] (a : ℕ → Ω) (f : R[X]) :
    Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → W.valuation (aeval (a n) f) = W.valuation (aeval (a N) f)

/-- **An eventually constant value with a filter.** The value of `f` along `a` is eventually constant if and only if there is a value `κ` with `v(f(a n)) = κ` for all large `n`. -/
theorem isEventuallyConstValue_iff {R : Type*} [CommRing R] [Algebra R Ω] (a : ℕ → Ω)
    (f : R[X]) :
    IsEventuallyConstValue W a f ↔
      ∃ κ, ∀ᶠ n in Filter.atTop, W.valuation (aeval (a n) f) = κ := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨_, Filter.eventually_atTop.2 ⟨N, hN⟩⟩
  · rintro ⟨κ, h⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    exact ⟨N, fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩

/-- **A pCs of transcendental type gives eventually constant values.** Let `c` be a sequence in the subfield `E` of `Ω`. If `c` is of transcendental type (`Singularity.IsTranscendentalType`), then each polynomial over `E` has an eventually constant value along `c`. -/
theorem IsTranscendentalType.isEventuallyConstValue {K : Type*} [Field K] [Algebra K Ω]
    {E : IntermediateField K Ω} {c : ℕ → E} (h : IsTranscendentalType W c) (f : E[X]) :
    IsEventuallyConstValue W (fun n => (c n : Ω)) f := by
  obtain ⟨N, hN⟩ := h f
  have key : ∀ m, aeval (c m : Ω) f = algebraMap E Ω (f.eval (c m)) := fun m =>
    aeval_algebraMap_apply_eq_algebraMap_eval (c m) f
  refine ⟨N, fun n hn => ?_⟩
  rw [key, key]
  exact hN n hn

end EventuallyConst

/-! ### Limits of a pseudo Cauchy sequence (Lemma 3.59.2, part 3) -/

section Limits

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω) {c : ℕ → Ω} {t : Ω}

/-- **A point near to a limit is a limit.** Let `t` be a limit of the pCs `c`, and let `v(t - b) ≤ v(t - c n)` for each `n`. Then `b` is a limit of `c`. Indeed `v(b - t) ≤ v(t - c (n + 1)) < v(t - c n)`, so `v(b - c n) = v(t - c n)`. -/
theorem isPseudoLimit_of_le (hc : IsPseudoCauchySeq W c) (ht : IsPseudoLimit W c t) {b : Ω}
    (h : ∀ n, W.valuation (t - b) ≤ W.valuation (t - c n)) : IsPseudoLimit W c b := by
  intro ρ σ hρσ
  have hlt : W.valuation (b - t) < W.valuation (t - c ρ) := by
    rw [Valuation.map_sub_swap]
    exact (h (ρ + 1)).trans_lt (ht.strictAnti hc (Nat.lt_add_one ρ))
  rw [← ht ρ σ hρσ, show b - c ρ = (b - t) + (t - c ρ) by ring]
  exact W.valuation.map_add_eq_of_lt_right hlt

/-- **A point that is not a limit** (Volume 9, Lemma 3.59.2, part 1, of the handbook, in a general form). Let `t` be a limit of the pCs `c`, and let `b` be no limit of `c`. Then there is `n` with `v(t - c n) < v(t - b)`. -/
theorem exists_lt_of_not_isPseudoLimit (hc : IsPseudoCauchySeq W c) (ht : IsPseudoLimit W c t)
    {b : Ω} (hb : ¬ IsPseudoLimit W c b) : ∃ n, W.valuation (t - c n) < W.valuation (t - b) := by
  by_contra h
  push Not at h
  exact hb (isPseudoLimit_of_le W hc ht h)

/-- **The criterion for a limit** (Volume 9, Lemma 3.59.2, part 3, of the handbook). Let `t` be a limit of the pCs `c`, and let `v(b - c n) = v(t - c n)` for each `n ≥ N`. Then `b` is a limit of `c`. For `ρ < τ` with `τ ≥ N`, the two terms of `b - c ρ = (b - c τ) + (c τ - c ρ)` have the values `v(t - c τ) < v(t - c ρ)`. -/
theorem isPseudoLimit_of_eventually_eq (hc : IsPseudoCauchySeq W c) (ht : IsPseudoLimit W c t)
    {b : Ω} {N : ℕ} (h : ∀ n, N ≤ n → W.valuation (b - c n) = W.valuation (t - c n)) :
    IsPseudoLimit W c b := by
  intro ρ σ hρσ
  have hτ : ρ < max N (ρ + 1) := lt_of_lt_of_le (Nat.lt_add_one ρ) (le_max_right _ _)
  have h1 : W.valuation (b - c (max N (ρ + 1))) < W.valuation (c (max N (ρ + 1)) - c ρ) := by
    rw [h _ (le_max_left _ _), ht _ (max N (ρ + 1) + 1) (Nat.lt_add_one _)]
    exact hc ρ _ _ hτ (Nat.lt_add_one _)
  rw [← ht ρ σ hρσ, ht ρ _ hτ,
    show b - c ρ = (b - c (max N (ρ + 1))) + (c (max N (ρ + 1)) - c ρ) by ring]
  exact W.valuation.map_add_eq_of_lt_right h1

/-- **Two limits have the same distances.** If `b` and `t` are limits of `c`, then `v(b - c n) = v(t - c n)` for each `n`. Both values are `v(c (n + 1) - c n)`. -/
theorem IsPseudoLimit.valuation_sub_eq {b : Ω} (hb : IsPseudoLimit W c b)
    (ht : IsPseudoLimit W c t) (n : ℕ) : W.valuation (b - c n) = W.valuation (t - c n) := by
  rw [hb n (n + 1) (Nat.lt_add_one n), ht n (n + 1) (Nat.lt_add_one n)]

/-- **Two limits are near.** If `b` and `t` are limits of the pCs `c`, then `v(t - b) < v(t - c n)` for each `n`. In additive notation, `ν(t - b)` is at least the breadth. -/
theorem IsPseudoLimit.valuation_sub_lt (hc : IsPseudoCauchySeq W c) {b : Ω}
    (hb : IsPseudoLimit W c b) (ht : IsPseudoLimit W c t) (n : ℕ) :
    W.valuation (t - b) < W.valuation (t - c n) := by
  refine lt_of_le_of_lt ?_ (ht.strictAnti hc (Nat.lt_add_one n))
  rw [show t - b = (t - c (n + 1)) - (b - c (n + 1)) by ring]
  exact W.valuation.map_sub_le le_rfl (IsPseudoLimit.valuation_sub_eq W hb ht (n + 1)).le

/-- **The distance to a point that is not a limit is eventually constant.** Let `t` be a limit of the pCs `c`, and let `b` be no limit of `c`. Then there is `N` such that for `n ≥ N` we have `v(c n - b) = v(t - b)` and `v(t - c n) < v(t - b)`. -/
theorem eventually_valuation_sub_eq_of_not_isPseudoLimit (hc : IsPseudoCauchySeq W c)
    (ht : IsPseudoLimit W c t) {b : Ω} (hb : ¬ IsPseudoLimit W c b) :
    ∃ N, ∀ n, N ≤ n → W.valuation (c n - b) = W.valuation (t - b) ∧
      W.valuation (t - c n) < W.valuation (t - b) := by
  obtain ⟨N, hN⟩ := exists_lt_of_not_isPseudoLimit W hc ht hb
  refine ⟨N, fun n hn => ?_⟩
  have hlt : W.valuation (t - c n) < W.valuation (t - b) :=
    ((ht.strictAnti hc).antitone hn).trans_lt hN
  refine ⟨?_, hlt⟩
  rw [show c n - b = (c n - t) + (t - b) by ring]
  refine W.valuation.map_add_eq_of_lt_right ?_
  rwa [Valuation.map_sub_swap]

end Limits

/-! ### Setting S (Definition 3.59.1) -/

section Setting

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (W : ValuationSubring Ω)

/-- **Setting S** (Volume 9, Definition 3.59.1 of the handbook, parts 2 to 4). The data of the step of algebraic type that the proofs use.

* The value group is archimedean (rank one): for `v(e) < 1` and `y ≠ 0` there is `n` with `v(e) ^ n < v(y)`.
* The element `t` is transcendental over `E`, and `E(t)/E` is immediate.
* The sequence `c` lies in `E`, it is a pCs, `t` is a limit of it, and it has no limit in `E`.
* The polynomial `g` over `E` is monic, its value along `c` is not eventually constant, and each monic polynomial over `E` of smaller degree has an eventually constant value along `c`.

So `g` has the least degree `d` of a monic polynomial whose value along `c` is not eventually constant, and the pCs is of algebraic type (`SettingS.not_isTranscendentalType`). The other parts of Definition 3.59.1 are in `FullSettingS`. -/
structure SettingS (E : IntermediateField K Ω) (t : Ω) (c : ℕ → Ω) (g : E[X]) : Prop where
  /-- The value group is archimedean. -/
  arch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y
  /-- The element `t` is transcendental over `E`. -/
  transcendental : Transcendental E t
  /-- The extension `E(t)/E` is immediate. -/
  immediate : IsImmediateOver W E ((adjoin E {t}).restrictScalars K)
  /-- The sequence lies in `E`. -/
  mem : ∀ n, c n ∈ E
  /-- The sequence is a pCs. -/
  isPseudoCauchy : IsPseudoCauchySeq W c
  /-- The element `t` is a limit. -/
  isPseudoLimit : IsPseudoLimit W c t
  /-- The pCs has no limit in `E`. -/
  noLimit : ∀ b ∈ E, ¬ IsPseudoLimit W c b
  /-- The polynomial `g` is monic. -/
  monic : g.Monic
  /-- The value of `g` along `c` is not eventually constant. -/
  not_eventuallyConst : ¬ IsEventuallyConstValue W c g
  /-- Each monic polynomial of smaller degree has an eventually constant value. -/
  minimal : ∀ f : E[X], f.Monic → f.natDegree < g.natDegree → IsEventuallyConstValue W c f

/-- **Setting S with all its parts** (Volume 9, Definition 3.59.1 of the handbook). The data of `SettingS`, and part 1 of the definition: `K` is algebraically closed, `E` and `E(t)` are function fields over `K`, the residue field of `E` is `K`, and `E` has the property M. The proofs of Lemma 3.59.2 and Proposition 3.59.4 use only `SettingS`. -/
structure FullSettingS (E : IntermediateField K Ω) (t : Ω) (c : ℕ → Ω) (g : E[X]) : Prop
    extends SettingS W E t c g where
  /-- The field `K` is algebraically closed. -/
  isAlgClosed : IsAlgClosed K
  /-- The field `E` is a function field over `K`. -/
  functionField : IsFunctionField K E
  /-- The field `E(t)` is a function field over `K`. -/
  functionField_adjoin : IsFunctionField K ((adjoin E {t}).restrictScalars K)
  /-- The residue field of `E` is `K`. -/
  residue : ∀ z ∈ E, W.valuation z = 1 → ∃ a : K, W.valuation (z - algebraMap K Ω a) < 1
  /-- The field `E` has the property M. -/
  propertyM : HasPropertyM K (W.comap (algebraMap E Ω))

end Setting

/-! ### The breadth (Lemma 3.59.2, parts 1 and 2) -/

namespace SettingS

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω}
  {E : IntermediateField K Ω} {t : Ω} {c : ℕ → Ω} {g : E[X]}

/-- **The pCs is of algebraic type.** In Setting S, the pCs `c` in `E` is not of transcendental type. The value of `g` along it is not eventually constant. -/
theorem not_isTranscendentalType (S : SettingS W E t c g) :
    ¬ IsTranscendentalType W (fun n => (⟨c n, S.mem n⟩ : E)) := fun h =>
  S.not_eventuallyConst (IsTranscendentalType.isEventuallyConstValue W h g)

/-- **The element `t` is not in `E`.** In Setting S, `t - b ≠ 0` for each `b ∈ E`, because `t` is transcendental over `E`. -/
theorem sub_ne_zero_of_mem (S : SettingS W E t c g) {b : Ω} (hb : b ∈ E) : t - b ≠ 0 := by
  intro h
  apply S.transcendental
  rw [sub_eq_zero.1 h]
  exact isAlgebraic_algebraMap (⟨b, hb⟩ : E)

/-- **The value of `g` at `t` is not zero.** In Setting S, `g(t) ≠ 0`, because `g` is monic and `t` is transcendental over `E`. -/
theorem aeval_ne_zero (S : SettingS W E t c g) : aeval t g ≠ 0 := fun h =>
  S.transcendental ⟨g, S.monic.ne_zero, h⟩

/-- **The distances to the pCs are cofinal** (Volume 9, Lemma 3.59.2, part 1, of the handbook). In Setting S, for each `b ∈ E` there is `n` with `v(t - c n) < v(t - b)`. Otherwise `b` is a limit of `c` in `E` (`isPseudoLimit_of_le`). -/
theorem exists_lt (S : SettingS W E t c g) {b : Ω} (hb : b ∈ E) :
    ∃ n, W.valuation (t - c n) < W.valuation (t - b) :=
  exists_lt_of_not_isPseudoLimit W S.isPseudoCauchy S.isPseudoLimit (S.noLimit b hb)

/-- **The breadth is finite** (Volume 9, Lemma 3.59.2, part 2, of the handbook). In Setting S there is `y ≠ 0` with `v y ≤ v(t - c n)` for each `n`. Otherwise, by the Taylor formula `g(c n) = g(t) + ∑ g^[l](t) (c n - t) ^ l` with `l ≥ 1`, each term with `l ≥ 1` has a value less than `v(g(t)) ≠ 0` for all large `n`. Then `v(g(c n)) = v(g(t))` for all large `n`, and this contradicts Setting S. -/
theorem exists_bound (S : SettingS W E t c g) :
    ∃ y : Ω, y ≠ 0 ∧ ∀ n, W.valuation y ≤ W.valuation (t - c n) := by
  classical
  by_contra hcon
  push Not at hcon
  have hev : ∀ y : Ω, y ≠ 0 → ∀ᶠ n in Filter.atTop, W.valuation (c n - t) < W.valuation y := by
    intro y hy
    obtain ⟨N, hN⟩ := hcon y hy
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    rw [Valuation.map_sub_swap]
    exact ((S.isPseudoLimit.strictAnti S.isPseudoCauchy).antitone hn).trans_lt hN
  have hgt := S.aeval_ne_zero
  have hterm : ∀ l ∈ Finset.range g.natDegree, ∀ᶠ n in Filter.atTop,
      W.valuation (aeval t (hasseDeriv (l + 1) g) * (c n - t) ^ (l + 1)) <
        W.valuation (aeval t g) := by
    intro l _
    by_cases hD : aeval t (hasseDeriv (l + 1) g) = 0
    · refine Filter.Eventually.of_forall fun n => ?_
      rw [hD, zero_mul, map_zero]
      exact zero_lt_iff.2 (W.valuation.ne_zero_iff.2 hgt)
    · filter_upwards [hev _ (div_ne_zero hgt hD), hev 1 one_ne_zero] with n hn h1
      rw [map_one] at h1
      calc W.valuation (aeval t (hasseDeriv (l + 1) g) * (c n - t) ^ (l + 1))
          = W.valuation (aeval t (hasseDeriv (l + 1) g)) *
              (W.valuation (c n - t) ^ l * W.valuation (c n - t)) := by
            rw [map_mul, map_pow, pow_succ]
        _ ≤ W.valuation (aeval t (hasseDeriv (l + 1) g)) * W.valuation (c n - t) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' (pow_le_one' h1.le l))
        _ < W.valuation (aeval t (hasseDeriv (l + 1) g)) *
              W.valuation (aeval t g / aeval t (hasseDeriv (l + 1) g)) :=
            mul_lt_mul_of_pos_left hn (zero_lt_iff.2 (W.valuation.ne_zero_iff.2 hD))
        _ = W.valuation (aeval t g) := by
            rw [← map_mul, mul_div_cancel₀ _ hD]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all_finset _).2 hterm)
  have heq : ∀ n, N ≤ n → W.valuation (aeval (c n) g) = W.valuation (aeval t g) := by
    intro n hn
    have hsum := T5Perturb.aeval_add_eq_sum_hasseDeriv g t (c n - t)
    rw [show t + (c n - t) = c n by ring, Finset.sum_range_succ', hasseDeriv_zero',
      pow_zero, mul_one] at hsum
    rw [hsum]
    exact W.valuation.map_add_eq_of_lt_right (W.valuation.map_sum_lt
      (W.valuation.ne_zero_iff.2 hgt) (hN n hn))
  exact S.not_eventuallyConst ⟨N, fun n hn => (heq n hn).trans (heq N le_rfl).symm⟩

/-- **The distance is finite.** In Setting S, the distance of `t` from `E` is finite (`Singularity.HasFiniteDistance`). A bound `y` for the breadth (`exists_bound`) is a bound for the distance, by `exists_lt`. -/
theorem hasFiniteDistance (S : SettingS W E t c g) : HasFiniteDistance W E t := by
  obtain ⟨y, hy0, hy⟩ := S.exists_bound
  refine ⟨y, hy0, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := S.exists_lt hb
  exact (hy n).trans hn.le

/-- **The breadth is the distance** (Volume 9, Lemma 3.59.2, part 1, of the handbook). In Setting S, an element `y` satisfies `v y ≤ v(t - c n)` for each `n` if and only if it satisfies `v y ≤ v(t - b)` for each `b ∈ E`. So the breadth `δ` is the distance `sup ν(t - E)`. -/
theorem bound_iff (S : SettingS W E t c g) (y : Ω) :
    (∀ n, W.valuation y ≤ W.valuation (t - c n)) ↔ ∀ b ∈ E, W.valuation y ≤ W.valuation (t - b) := by
  constructor
  · intro hy b hb
    obtain ⟨n, hn⟩ := S.exists_lt hb
    exact (hy n).trans hn.le
  · intro hy n
    exact hy _ (S.mem n)

end SettingS

end T5SettingS

end Singularity
