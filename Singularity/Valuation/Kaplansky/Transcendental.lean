/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Singularity.Valuation.Kaplansky.Taylor

/-!
# Theorem 2 of Kaplansky: the transcendental type

Let `a` be a pseudo Cauchy sequence of transcendental type in a valued field `(K, v)`. This file proves Theorem 2 of [Kap42]: the field of rational functions `K(X)` has a valuation `w` that extends `v`, with `X` a pseudo limit of `a`, and `(K(X), w)` is an immediate extension of `(K, v)`. The value of a polynomial `f` is the eventual value of `v (f (a n))`. The extension is unique: each pseudo limit `x` of `a` in an extension `(L, u)` of `(K, v)` is transcendental over `K`, and `f(X) ↦ f(x)` is a valued embedding of `K(X)` into `L`.

## Main definitions

* `Singularity.Kaplansky.polyValuation ht`: the valuation `f ↦ eventual value of v (f (a n))` of `K[X]`.
* `Singularity.Kaplansky.ratFuncValuation ha ht`: its extension to the field of rational functions `RatFunc K`.

## Main results

* `Singularity.Kaplansky.extends_ratFuncValuation`, `Singularity.Kaplansky.isPseudoLimit_ratFuncValuation_X`, `Singularity.Kaplansky.isImmediate_ratFuncValuation`: the valuation extends `v`, the variable `X` is a pseudo limit of `a`, and the extension is immediate.
* `Singularity.Kaplansky.exists_immediate_transcendental`: **Theorem 2 of [Kap42].** The three facts together.
* `Singularity.Kaplansky.valuation_aeval_eq_ratFuncValuation`: the uniqueness. For a pseudo limit `x` in an extension `(L, u)`, `u (f(x)) = w (f)` for each polynomial `f`.
* `Singularity.Kaplansky.transcendental_of_isPseudoLimit`: such a pseudo limit `x` is transcendental over `K`.
* `Singularity.Kaplansky.exists_algHom_ratFunc`: the valued embedding `K(X) → L` with `X ↦ x`.
* `Singularity.Kaplansky.valuation_div_sub_div_lt`: an approximation of a quotient by a quotient. It reduces the immediacy of `K(X)` to that of `K[X]`.

## The proof

The value of each polynomial is eventually constant, so the eventual value is multiplicative and satisfies the ultrametric inequality. It is `0` only for `f = 0`, because `a` is injective. So it is a valuation of `K[X]` with support `0`, and it extends to `K(X)` (`Valuation.extendToLocalization`). For the immediacy, let `f ≠ 0`. Lemma 8 of [Kap42] (`IsPseudoCauchy.eventually_evalVal_sub_lt`) gives `w (f - f (a n)) < w (f)` for `n` large. A quotient `f / g` is approximated by `f (a n) / g (a n)`. The uniqueness is `IsPseudoCauchy.valuation_aeval_eq_evalVal`.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Theorem 2.
* The handbook, Volume 9, Lemma 3.58.3, part 3 (the valued embedding `f(t) ↦ f(t')` for two pseudo limits of transcendental type).
-/

open Filter Polynomial

namespace Singularity.Kaplansky

section Div

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (u : Valuation L Γ₀)

theorem lt_of_mul_lt_mul_right_of_ne_zero {x y k : Γ₀} (h : x * k < y * k) : x < y := by
  by_contra h'
  push Not at h'
  have : y * k ≤ x * k := by gcongr
  exact absurd h (not_lt.2 this)

/-- If `u (y - c) < u y`, then `u c = u y`. -/
theorem valuation_eq_of_sub_lt {y c : L} (h : u (y - c) < u y) : u c = u y := by
  have : c = y + -(y - c) := by ring
  rw [this, u.map_add_eq_of_lt_left (by rwa [u.map_neg])]

/-- **An approximation of a quotient.** If `u (P - p) < u P` and `u (Q - q) < u Q`, then `u (P / Q - p / q) < u (P / Q)`. -/
theorem valuation_div_sub_div_lt {P Q p q : L} (hP : u (P - p) < u P) (hQ : u (Q - q) < u Q) :
    u (P / Q - p / q) < u (P / Q) := by
  have hp := valuation_eq_of_sub_lt u hP
  have hq := valuation_eq_of_sub_lt u hQ
  have hP0 : u P ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hP)
  have hQ0 : u Q ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hQ)
  have hQ' : Q ≠ 0 := fun h => hQ0 (by rw [h, u.map_zero])
  have hq' : q ≠ 0 := fun h => hQ0 (by rw [← hq, h, u.map_zero])
  have heq : P / Q - p / q = ((P - p) * q + -(p * (Q - q))) / (Q * q) := by
    field_simp
    ring
  have hnum : u ((P - p) * q + -(p * (Q - q))) < u P * u Q := by
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul, hq]
      exact mul_lt_mul_of_pos_right hP (zero_lt_iff.2 hQ0)
    · rw [u.map_neg, map_mul, hp]
      exact mul_lt_mul_of_ne_zero_left hP0 hQ
  have hden : u (Q * q) ≠ 0 := by rw [map_mul, hq]; exact mul_ne_zero hQ0 hQ0
  apply lt_of_mul_lt_mul_right_of_ne_zero (k := u (Q * q))
  rw [heq, ← map_mul, div_mul_cancel₀ _ (by rwa [ne_eq, map_eq_zero] at hden), ← map_mul,
    div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hQ', map_mul, hq]
  exact hnum

end Div

variable {ι K Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : ι → K}

/-- **The valuation of `K[X]` given by a pseudo Cauchy sequence of transcendental type.** The value of `f` is the eventual value of `v (f (a n))`. -/
noncomputable def polyValuation (ht : IsTranscendentalType v a) : Valuation K[X] Γ₀ where
  toFun f := evalVal v a f
  map_zero' := by simpa using evalVal_C (v := v) (a := a) 0
  map_one' := by simpa using evalVal_C (v := v) (a := a) 1
  map_mul' f g := evalVal_mul (ht f) (ht g)
  map_add_le_max' f g := evalVal_add_le (ht f) (ht g) (ht (f + g))

omit [SuccOrder ι] [NoMaxOrder ι] in
theorem polyValuation_apply (ht : IsTranscendentalType v a) (f : K[X]) :
    polyValuation ht f = evalVal v a f :=
  rfl

/-- The valuation of `K[X]` has support `0`, because `a` is injective. -/
theorem le_supp_primeCompl_polyValuation (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) :
    nonZeroDivisors K[X] ≤ (polyValuation ht).supp.primeCompl := by
  intro f hf
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, polyValuation_apply,
    ha.evalVal_eq_zero_iff (ht f)]
  exact nonZeroDivisors.ne_zero hf

/-- **The valuation of `K(X)` given by a pseudo Cauchy sequence of transcendental type** (Theorem 2 of [Kap42]). -/
noncomputable def ratFuncValuation (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) :
    Valuation (RatFunc K) Γ₀ :=
  (polyValuation ht).extendToLocalization (le_supp_primeCompl_polyValuation ha ht) (RatFunc K)

theorem ratFuncValuation_algebraMap (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a)
    (f : K[X]) : ratFuncValuation ha ht (algebraMap K[X] (RatFunc K) f) = evalVal v a f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

theorem algebraMap_ratFunc_eq (c : K) :
    algebraMap K (RatFunc K) c = algebraMap K[X] (RatFunc K) (C c) := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]

/-- The valuation of `K(X)` extends `v`. -/
theorem extends_ratFuncValuation (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) :
    Extends v (ratFuncValuation ha ht) := fun c => by
  rw [algebraMap_ratFunc_eq, ratFuncValuation_algebraMap, evalVal_C]

/-- The variable `X` is a pseudo limit of `a` in `K(X)`. -/
theorem isPseudoLimit_ratFuncValuation_X (ha : IsPseudoCauchy v a)
    (ht : IsTranscendentalType v a) :
    IsPseudoLimit (ratFuncValuation ha ht) (fun n => algebraMap K (RatFunc K) (a n)) RatFunc.X := by
  rw [ha.isPseudoLimit_map_iff (extends_ratFuncValuation ha ht)]
  intro n
  rw [algebraMap_ratFunc_eq, ← RatFunc.algebraMap_X, ← map_sub, ratFuncValuation_algebraMap,
    ha.evalVal_X_sub_C]

/-- The extension `K(X)` of `K` is immediate. -/
theorem isImmediate_ratFuncValuation (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) :
    IsImmediate v (ratFuncValuation ha ht) := by
  refine ⟨extends_ratFuncValuation ha ht, fun y hy => ?_⟩
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective K[X] y
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hy
  have hH : ∀ h : K[X], HasseConst v a h := fun h j _ => ht _
  have hF := ha.eventually_evalVal_sub_lt (hH f) (ht f) ((ha.evalVal_eq_zero_iff (ht f)).not.2 hf0)
  have hG := ha.eventually_evalVal_sub_lt (hH g) (ht g) ((ha.evalVal_eq_zero_iff (ht g)).not.2 hg0)
  obtain ⟨n, hFn, hGn⟩ := (hF.and hG).exists
  refine ⟨f.eval (a n) / g.eval (a n), ?_⟩
  rw [map_div₀, algebraMap_ratFunc_eq, algebraMap_ratFunc_eq]
  apply valuation_div_sub_div_lt
  · rw [← map_sub, ratFuncValuation_algebraMap, ratFuncValuation_algebraMap]
    exact hFn.2
  · rw [← map_sub, ratFuncValuation_algebraMap, ratFuncValuation_algebraMap]
    exact hGn.2

/-- **Theorem 2 of [Kap42].** Let `a` be a pseudo Cauchy sequence of transcendental type. Then `K(X)` has a valuation `w` such that `(K(X), w)` is an immediate extension of `(K, v)`, the variable `X` is a pseudo limit of `a`, and the value of each polynomial `f` is the eventual value of `v (f (a n))`. Such a sequence has no pseudo limit in `K` (`IsPseudoCauchy.not_isPseudoLimit_of_isTranscendentalType`). -/
theorem exists_immediate_transcendental (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) :
    ∃ w : Valuation (RatFunc K) Γ₀, IsImmediate v w ∧
      IsPseudoLimit w (fun n => algebraMap K (RatFunc K) (a n)) RatFunc.X ∧
      ∀ f : K[X], w (algebraMap K[X] (RatFunc K) f) = evalVal v a f :=
  ⟨ratFuncValuation ha ht, isImmediate_ratFuncValuation ha ht,
    isPseudoLimit_ratFuncValuation_X ha ht, ratFuncValuation_algebraMap ha ht⟩

section Uniqueness

variable {L : Type*} [Field L] [Algebra K L] {u : Valuation L Γ₀}

/-- **The uniqueness in Theorem 2 of [Kap42].** Let `(L, u)` extend `(K, v)`, and let `x ∈ L` be a pseudo limit of a pseudo Cauchy sequence `a` of transcendental type. Then `u (f(x))` is the eventual value of `v (f (a n))` for each `f ∈ K[X]`. -/
theorem valuation_aeval_eq_evalVal_of_isTranscendentalType (hu : Extends v u)
    (ha : IsPseudoCauchy v a) (ht : IsTranscendentalType v a) {x : L}
    (hx : IsPseudoLimit u (fun n => algebraMap K L (a n)) x) (f : K[X]) :
    u (aeval x f) = evalVal v a f :=
  ha.valuation_aeval_eq_evalVal hu hx (fun _ _ => ht _) (ht f)

theorem valuation_aeval_eq_ratFuncValuation (hu : Extends v u) (ha : IsPseudoCauchy v a)
    (ht : IsTranscendentalType v a) {x : L}
    (hx : IsPseudoLimit u (fun n => algebraMap K L (a n)) x) (f : K[X]) :
    u (aeval x f) = ratFuncValuation ha ht (algebraMap K[X] (RatFunc K) f) := by
  rw [ratFuncValuation_algebraMap, valuation_aeval_eq_evalVal_of_isTranscendentalType hu ha ht hx]

/-- A pseudo limit of a pseudo Cauchy sequence of transcendental type is transcendental. -/
theorem transcendental_of_isPseudoLimit (hu : Extends v u) (ha : IsPseudoCauchy v a)
    (ht : IsTranscendentalType v a) {x : L}
    (hx : IsPseudoLimit u (fun n => algebraMap K L (a n)) x) : Transcendental K x := by
  rintro ⟨f, hf0, hf⟩
  have := valuation_aeval_eq_evalVal_of_isTranscendentalType hu ha ht hx f
  rw [hf, u.map_zero, eq_comm, ha.evalVal_eq_zero_iff (ht f)] at this
  exact hf0 this

/-- **The valued embedding of Theorem 2 of [Kap42].** Let `(L, u)` extend `(K, v)`, and let `x ∈ L` be a pseudo limit of a pseudo Cauchy sequence `a` of transcendental type. Then there is a `K`-algebra map `φ : K(X) → L` with `φ X = x` that keeps the values: `u (φ y) = w y` for the valuation `w` of Theorem 2. -/
theorem exists_algHom_ratFunc (hu : Extends v u) (ha : IsPseudoCauchy v a)
    (ht : IsTranscendentalType v a) {x : L}
    (hx : IsPseudoLimit u (fun n => algebraMap K L (a n)) x) :
    ∃ φ : RatFunc K →ₐ[K] L, φ RatFunc.X = x ∧ ∀ y, u (φ y) = ratFuncValuation ha ht y := by
  have hval := valuation_aeval_eq_ratFuncValuation hu ha ht hx
  have hφ : nonZeroDivisors K[X] ≤ (nonZeroDivisors L).comap (aeval x : K[X] →ₐ[K] L) := by
    intro f hf
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    have := hval f
    rw [show (aeval x) f = 0 from h0, u.map_zero, ratFuncValuation_algebraMap, eq_comm,
      ha.evalVal_eq_zero_iff (ht f)] at this
    exact nonZeroDivisors.ne_zero hf this
  refine ⟨RatFunc.liftAlgHom (aeval x) hφ, ?_, fun y => ?_⟩
  · have : RatFunc.X = algebraMap K[X] (RatFunc K) X / algebraMap K[X] (RatFunc K) 1 := by
      rw [map_one, div_one, RatFunc.algebraMap_X]
    rw [this, RatFunc.liftAlgHom_apply_div, aeval_X, map_one, div_one]
  · obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective K[X] y
    rw [RatFunc.liftAlgHom_apply_div, map_div₀, map_div₀, hval, hval]

end Uniqueness

end Singularity.Kaplansky
