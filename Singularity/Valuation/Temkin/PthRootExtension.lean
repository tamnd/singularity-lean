/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Temkin.PthRootRamified

/-!
# The extension of a valuation to a `p`-th root

Let `K` be a field of characteristic `p` with a valuation `v`, let `L` be a field extension of `K`, and let `θ ∈ L` with `θ ^ p = f ∈ K`. This file proves the parts of Lemma 4.6.1, Lemma 4.6.4 and Corollary 4.6.7 of Volume 5, Chapter 4, Section 4.6 of the handbook that are pure valuation theory. Each element `y` of `K[θ]` has `y ^ p ∈ K`. So two valuations of `L = K[θ]` that extend `v` are equal, the values of `K[θ]` are `p`-th roots of values of `v`, and the residue field of `K[θ]` is the residue field of `K` when the residue field of `K` is perfect.

The valuations are multiplicative, as in the other files of the repository. A large additive value is a small multiplicative value. The hypothesis that the residue field of `v` is perfect is the hypothesis `hres` of `Singularity/Valuation/Temkin/PthPowerApproximation.lean`: for each `u ∈ K` with `v u ≤ 1` there is `r ∈ K` with `v r ≤ 1` and `v (u - r ^ p) < 1`. The hypothesis `hw` says that `w` extends `v`.

## Main results

* `Singularity.exists_pow_eq_algebraMap_of_mem_adjoin`: each `y ∈ K[θ]` has `c ∈ K` with `y ^ p = c`. This is the last claim of Lemma 4.6.1, part 1.
* `Singularity.valuation_eq_of_pow_eq_algebraMap`: two valuations of `L` that extend `v` have the same value at each `y` with `y ^ p ∈ K`.
* `Singularity.valuation_eq_of_mem_adjoin` and `Singularity.valuation_eq_of_adjoin_eq_top`: two valuations that extend `v` agree on `K[θ]`, and they are equal if `L = K[θ]`. This is the uniqueness in Lemma 4.6.1, part 2.
* `Singularity.exists_valuation_pow_eq_of_mem_adjoin`: each `y ∈ K[θ]` has `c ∈ K` with `w(y) ^ p = v(c)`. So the values of `w` on `K[θ]` lie in `(1/p)Γ` in additive notation (Lemma 4.6.1, part 2, and Lemma 4.6.4, part 2).
* `Singularity.exists_valuation_sub_lt_one_of_pow_eq` and `Singularity.exists_valuation_sub_lt_one_of_mem_adjoin`: if the residue field of `v` is perfect, each `y ∈ K[θ]` with `w(y) ≤ 1` has `r ∈ K` with `v(r) ≤ 1` and `w(y - r) < 1`. So the residue field does not grow (Lemma 4.6.4, part 1). No hypothesis on a best approximation is needed.
* `Singularity.relIndex_valueGroup_eq_one_of_not_exists`: if `Γ₀` is archimedean, `L = K[θ]` and `A(f) = {v(f - h^p)}` has no largest element in additive notation, then the value group of `v` has index `1` in the value group of `w` on `K[θ]`.
* `Singularity.relIndex_valueGroup_eq_one_or_eq`: if `Γ₀` is archimedean, `L = K[θ]`, the residue field is perfect and `f` is not a `p`-th power, then the index `e(L/K)` is `1` or `p` (Lemma 4.6.4, part 2).
* `Singularity.relIndex_valueGroup_eq_iff_exists`: under the same hypotheses, the index is `p` if and only if `A(f)` has a largest element. Together with the residue statement this is Corollary 4.6.7, part 1.

## The proof

Write `y = ∑_{i < p} a_i θ^i` (`exists_sum_sub_algebraMap_pow_eq_of_mem_adjoin`). In characteristic `p` the Frobenius map is additive, so `y ^ p = ∑_{i < p} a_i ^ p f ^ i ∈ K` (`sum_pow_char`). If `w₁` and `w₂` extend `v` and `y ^ p = c`, then `w₁(y) ^ p = v(c) = w₂(y) ^ p`, and the map `x ↦ x ^ p` is injective on a linearly ordered group with zero (`pow_left_injective`). For the residue field, `w(y) ≤ 1` gives `v(c) ≤ 1`, so `hres` gives `r` with `v(c - r ^ p) < 1`. Since `(y - r) ^ p = c - r ^ p`, we get `w(y - r) ^ p < 1` and `w(y - r) < 1`. For the index, the case with a largest element is `relIndex_valueGroup_eq_of_isLeast`. In the other case `w` and `v` have the same values (`range_eq_of_not_exists`), so the value group of `w` on `K[θ]` lies in the value group of `v` (`Subgroup.relIndex_eq_one`).

## What is not proved

* The existence of the extension `w(y) = v(y^p)/p` of Lemma 4.6.1, part 2, is not proved. The multiplicative group `Γ₀` need not contain the `p`-th roots of its elements, so the formula does not define a valuation with values in `Γ₀`. All statements take an extension `w` as a hypothesis.
* The index statements use the value group of the restriction of `w` to the subalgebra `K[θ]`, as in `relIndex_valueGroup_eq_of_isLeast`, and they assume `L = K[θ]` and that `Γ₀` is archimedean. The residue statement is in an elementary form; the file does not construct the map of residue fields.
* Corollary 4.6.7, part 2, the defect `p` over a henselian field, is not proved. The defect of Volume 3 is not defined in Lean.
* Local uniformization and resolution of singularities in positive characteristic and dimension 4 or more are open, and this file does not prove them.

## References

* Volume 5, Chapter 4 of the handbook, Section 4.6, Lemma 4.6.1, Lemma 4.6.4 and Corollary 4.6.7.
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
-/

open Finset

namespace Singularity

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) (w : Valuation L Γ₀) {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Lemma 4.6.1, part 1, the last claim** (Volume 5, Chapter 4 of the handbook). If `θ ^ p = f ∈ K`, then each `y ∈ K[θ]` has `y ^ p ∈ K`. -/
theorem exists_pow_eq_algebraMap_of_mem_adjoin {f : K} {θ : L} (hθ : θ ^ p = algebraMap K L f)
    {y : L} (hy : y ∈ Algebra.adjoin K {θ}) : ∃ c : K, y ^ p = algebraMap K L c := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a, rfl⟩ := exists_sum_sub_algebraMap_pow_eq_of_mem_adjoin hθ 0 hy
  refine ⟨∑ i ∈ range p, a i ^ p * f ^ i, ?_⟩
  rw [sum_pow_char, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zero, sub_zero, mul_pow, ← pow_mul, mul_comm i p, pow_mul, hθ, map_mul, map_pow, map_pow]

omit [CharP K p] in
/-- Two valuations `w₁` and `w₂` of `L` that extend `v` have the same value at each `y ∈ L` with `y ^ p ∈ K`. In additive notation both values are `v(y^p)/p`. -/
theorem valuation_eq_of_pow_eq_algebraMap {w₁ w₂ : Valuation L Γ₀}
    (hw₁ : ∀ x : K, w₁ (algebraMap K L x) = v x) (hw₂ : ∀ x : K, w₂ (algebraMap K L x) = v x)
    {y : L} {c : K} (hc : y ^ p = algebraMap K L c) : w₁ y = w₂ y := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : w₁ y ^ p = w₂ y ^ p := by
    rw [← map_pow, ← map_pow, hc, hw₁, hw₂]
  exact pow_left_injective hp h

/-- Two valuations `w₁` and `w₂` of `L` that extend `v` agree on `K[θ]`, if `θ ^ p = f ∈ K`. -/
theorem valuation_eq_of_mem_adjoin {w₁ w₂ : Valuation L Γ₀}
    (hw₁ : ∀ x : K, w₁ (algebraMap K L x) = v x) (hw₂ : ∀ x : K, w₂ (algebraMap K L x) = v x)
    {f : K} {θ : L} (hθ : θ ^ p = algebraMap K L f) {y : L} (hy : y ∈ Algebra.adjoin K {θ}) :
    w₁ y = w₂ y := by
  obtain ⟨c, hc⟩ := exists_pow_eq_algebraMap_of_mem_adjoin hθ hy
  exact valuation_eq_of_pow_eq_algebraMap v hw₁ hw₂ hc

/-- **Lemma 4.6.1, part 2, the uniqueness** (Volume 5, Chapter 4 of the handbook). If `θ ^ p = f ∈ K` and `L = K[θ]`, then `v` has at most one extension to `L`: two valuations of `L` that extend `v` are equal. -/
theorem valuation_eq_of_adjoin_eq_top {w₁ w₂ : Valuation L Γ₀}
    (hw₁ : ∀ x : K, w₁ (algebraMap K L x) = v x) (hw₂ : ∀ x : K, w₂ (algebraMap K L x) = v x)
    {f : K} {θ : L} (hθ : θ ^ p = algebraMap K L f) (hL : Algebra.adjoin K {θ} = ⊤) :
    w₁ = w₂ :=
  Valuation.ext fun y =>
    valuation_eq_of_mem_adjoin (y := y) v hw₁ hw₂ hθ (hL ▸ Algebra.mem_top)

/-- **The values of `K[θ]` are `p`-th roots of values of `v`** (Volume 5, Chapter 4, Lemma 4.6.1, part 2, and Lemma 4.6.4, part 2, of the handbook). If `w` extends `v` and `θ ^ p = f ∈ K`, each `y ∈ K[θ]` has `c ∈ K` with `w(y) ^ p = v(c)`. In additive notation, `w(y) ∈ (1/p)Γ`. -/
theorem exists_valuation_pow_eq_of_mem_adjoin (hw : ∀ x : K, w (algebraMap K L x) = v x)
    {f : K} {θ : L} (hθ : θ ^ p = algebraMap K L f) {y : L} (hy : y ∈ Algebra.adjoin K {θ}) :
    ∃ c : K, w y ^ p = v c := by
  obtain ⟨c, hc⟩ := exists_pow_eq_algebraMap_of_mem_adjoin hθ hy
  exact ⟨c, by rw [← map_pow, hc, hw]⟩

/-- **The residue field does not grow**, for one element (Volume 5, Chapter 4, Lemma 4.6.4, part 1, of the handbook). Assume that the residue field of `v` is perfect, in the form `hres`, and that `w` extends `v`. If `y ^ p ∈ K` and `w(y) ≤ 1`, then there is `r ∈ K` with `v(r) ≤ 1` and `w(y - r) < 1`. So the residue of `y` is the residue of an element of `K`. -/
theorem exists_valuation_sub_lt_one_of_pow_eq
    (hres : ∀ u : K, v u ≤ 1 → ∃ r : K, v r ≤ 1 ∧ v (u - r ^ p) < 1)
    (hw : ∀ x : K, w (algebraMap K L x) = v x) {y : L} {c : K} (hc : y ^ p = algebraMap K L c)
    (hy1 : w y ≤ 1) : ∃ r : K, v r ≤ 1 ∧ w (y - algebraMap K L r) < 1 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hc1 : v c ≤ 1 := by
    have h1 := pow_le_pow_left' hy1 p
    rwa [one_pow, ← map_pow, hc, hw] at h1
  obtain ⟨r, hr1, hr⟩ := hres c hc1
  refine ⟨r, hr1, lt_of_not_ge fun hge => hr.not_ge ?_⟩
  have h2 := pow_le_pow_left' hge p
  rwa [one_pow, ← map_pow, sub_pow_char, hc, ← map_pow, ← map_sub, hw] at h2

/-- **Lemma 4.6.4, part 1: the residue field does not grow** (Volume 5, Chapter 4 of the handbook). Assume that the residue field of `v` is perfect, in the form `hres`, that `w` extends `v`, and that `θ ^ p = f ∈ K`. Then each `y ∈ K[θ]` with `w(y) ≤ 1` has `r ∈ K` with `v(r) ≤ 1` and `w(y - r) < 1`. This holds in both cases of the dichotomy of Theorem 4.6.6. -/
theorem exists_valuation_sub_lt_one_of_mem_adjoin
    (hres : ∀ u : K, v u ≤ 1 → ∃ r : K, v r ≤ 1 ∧ v (u - r ^ p) < 1)
    (hw : ∀ x : K, w (algebraMap K L x) = v x) {f : K} {θ : L} (hθ : θ ^ p = algebraMap K L f)
    {y : L} (hy : y ∈ Algebra.adjoin K {θ}) (hy1 : w y ≤ 1) :
    ∃ r : K, v r ≤ 1 ∧ w (y - algebraMap K L r) < 1 := by
  obtain ⟨c, hc⟩ := exists_pow_eq_algebraMap_of_mem_adjoin hθ hy
  exact exists_valuation_sub_lt_one_of_pow_eq v w hres hw hc hy1

/-- **The index is `1` if there is no best approximation** (Volume 5, Chapter 4, Theorem 4.6.6, part 2, and Corollary 4.6.7, part 1, of the handbook). Let `Γ₀` be archimedean, let `w` extend `v`, let `θ ^ p = f` and `L = K[θ]`, and assume that `A(f)` has no largest element in additive notation. Then the value group of `v` has index `1` in the value group of the restriction of `w` to `K[θ]`. -/
theorem relIndex_valueGroup_eq_one_of_not_exists [MulArchimedean Γ₀]
    (hw : ∀ x : K, w (algebraMap K L x) = v x) {f : K} {θ : L}
    (hθ : θ ^ p = algebraMap K L f) (hL : Algebra.adjoin K {θ} = ⊤)
    (hno : ¬ ∃ h : K, ∀ h' : K, v (f - h ^ p) ≤ v (f - h' ^ p)) :
    (MonoidWithZeroHom.valueGroup (v : K →*₀ Γ₀)).relIndex
      (MonoidWithZeroHom.valueGroup
        (w.comap (algebraMap (Algebra.adjoin K {θ}) L) : Algebra.adjoin K {θ} →*₀ Γ₀)) = 1 := by
  have hr := range_eq_of_not_exists w v hw hθ hL hno
  rw [Subgroup.relIndex_eq_one]
  intro g hg
  rw [MonoidWithZeroHom.mem_valueGroup_iff_of_comm] at hg ⊢
  obtain ⟨a, ha, x, hx⟩ := hg
  simp only [Valuation.coe_toMonoidWithZeroHom, Valuation.comap_apply] at ha hx
  have hain : w (algebraMap (Algebra.adjoin K {θ}) L a) ∈ Set.range v := by
    rw [← hr]
    exact Set.mem_range_self _
  have hxin : w (algebraMap (Algebra.adjoin K {θ}) L x) ∈ Set.range v := by
    rw [← hr]
    exact Set.mem_range_self _
  obtain ⟨a', ha'⟩ := hain
  obtain ⟨x', hx'⟩ := hxin
  refine ⟨a', ?_, x', ?_⟩
  · simpa only [Valuation.coe_toMonoidWithZeroHom, ha'] using ha
  · simpa only [Valuation.coe_toMonoidWithZeroHom, ha', hx'] using hx

/-- **Lemma 4.6.4, part 2: the index `e(L/K)` is `1` or `p`** (Volume 5, Chapter 4 of the handbook). Let `Γ₀` be archimedean, let the residue field of `v` be perfect, let `w` extend `v`, let `θ ^ p = f` with `f` not a `p`-th power in `K`, and let `L = K[θ]`. Then the value group of `v` has index `1` or `p` in the value group of the restriction of `w` to `K[θ]`. -/
theorem relIndex_valueGroup_eq_one_or_eq [MulArchimedean Γ₀]
    (hres : ∀ u : K, v u ≤ 1 → ∃ r : K, v r ≤ 1 ∧ v (u - r ^ p) < 1)
    (hw : ∀ x : K, w (algebraMap K L x) = v x) {f : K} {θ : L}
    (hθ : θ ^ p = algebraMap K L f) (hL : Algebra.adjoin K {θ} = ⊤) (hf : ∀ b : K, b ^ p ≠ f) :
    (MonoidWithZeroHom.valueGroup (v : K →*₀ Γ₀)).relIndex
        (MonoidWithZeroHom.valueGroup
          (w.comap (algebraMap (Algebra.adjoin K {θ}) L) : Algebra.adjoin K {θ} →*₀ Γ₀)) = 1 ∨
      (MonoidWithZeroHom.valueGroup (v : K →*₀ Γ₀)).relIndex
        (MonoidWithZeroHom.valueGroup
          (w.comap (algebraMap (Algebra.adjoin K {θ}) L) : Algebra.adjoin K {θ} →*₀ Γ₀)) = p := by
  by_cases hmax : ∃ h : K, ∀ h' : K, v (f - h ^ p) ≤ v (f - h' ^ p)
  · obtain ⟨h, hh⟩ := hmax
    exact Or.inr (relIndex_valueGroup_eq_of_isLeast v w hres hw hθ hh fun he => hf h he.symm)
  · exact Or.inl (relIndex_valueGroup_eq_one_of_not_exists v w hw hθ hL hmax)

/-- **Corollary 4.6.7, part 1** (Volume 5, Chapter 4 of the handbook), for the value group. Under the hypotheses of `relIndex_valueGroup_eq_one_or_eq`, the index `e(L/K)` is `p` if and only if `A(f) = {v(f - h^p)}` has a largest element in additive notation, that is, if and only if `δ(f)` is a maximum. In the other case the index is `1`, and by `exists_valuation_sub_lt_one_of_mem_adjoin` the residue field does not grow, so the extension is immediate. -/
theorem relIndex_valueGroup_eq_iff_exists [MulArchimedean Γ₀]
    (hres : ∀ u : K, v u ≤ 1 → ∃ r : K, v r ≤ 1 ∧ v (u - r ^ p) < 1)
    (hw : ∀ x : K, w (algebraMap K L x) = v x) {f : K} {θ : L}
    (hθ : θ ^ p = algebraMap K L f) (hL : Algebra.adjoin K {θ} = ⊤) (hf : ∀ b : K, b ^ p ≠ f) :
    (MonoidWithZeroHom.valueGroup (v : K →*₀ Γ₀)).relIndex
        (MonoidWithZeroHom.valueGroup
          (w.comap (algebraMap (Algebra.adjoin K {θ}) L) : Algebra.adjoin K {θ} →*₀ Γ₀)) = p ↔
      ∃ h : K, ∀ h' : K, v (f - h ^ p) ≤ v (f - h' ^ p) := by
  constructor
  · intro hidx
    by_contra hno
    rw [relIndex_valueGroup_eq_one_of_not_exists v w hw hθ hL hno] at hidx
    exact (Fact.out : p.Prime).one_lt.ne hidx
  · rintro ⟨h, hh⟩
    exact relIndex_valueGroup_eq_of_isLeast v w hres hw hθ hh fun he => hf h he.symm

end Singularity
