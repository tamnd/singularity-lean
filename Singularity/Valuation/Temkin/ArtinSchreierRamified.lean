/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Singularity.Valuation.ArtinSchreierValue
import Singularity.Valuation.ValueCosets

/-!
# The best representative and the ramified Artin-Schreier step

Let `v` be a valuation, let `p` be a prime and write `℘(θ) = θ^p - θ`. This file computes the value of `℘(θ)` from the value of `θ`, and the value of `f - ℘(c)` for a best representative `f`. Then it proves the ramified step: if `θ^p - θ = f` with `f ∈ K`, `v(f) > 1` and `v(f)` is not the `p`-th power of a value of `K`, then `v(θ)` is not a value of `K`, and the prime case of `Singularity.Valuation.ValueCosets` applies to `θ`. This is a part of the Artin-Schreier step of the handbook (Volume 5, Chapter 4, Section 4.7).

The valuations are multiplicative, as in the other files of the repository. So a value `> 1` here is a negative additive value. The statement `v(℘(θ)) = v(θ)^p` is the additive statement `v(℘(θ)) = p v(θ)`, and the largest multiplicative value is the least additive value.

Some statements of this kind are already in the repository, and this file reuses them.

* `Singularity.valuation_pow_sub_self_of_one_lt` (in `Singularity.Valuation.ArtinSchreierValue`): if `v(θ) > 1` and `p ≥ 2`, then `v(θ^p - θ) = v(θ)^p`.
* `Singularity.valuation_pow_sub_self_le_one` (in `Singularity.Valuation.ArtinSchreierValue`): if `v(θ) ≤ 1`, then `v(θ^p - θ) ≤ 1`.
* `Singularity.valuation_pow_sub_self_of_lt_one` (in `Singularity.Valuation.ArtinSchreierDistance`): if `v(θ) < 1` and `p ≥ 2`, then `v(θ^p - θ) = v(θ)`.
* `Singularity.algebraMap_sub_pow_sub_self` and `Singularity.valuation_sub_pow_sub_self_eq_pow` (in `Singularity.Valuation.ArtinSchreierDistance`): the translation formula and the value of `a - ℘(c)` for an element `θ` of an extension with `℘(θ) = a`.

## Main results

* `Singularity.one_lt_valuation_pow_sub_self_iff`: for `p ≥ 2`, `v(θ^p - θ) > 1` if and only if `v(θ) > 1`.
* `Singularity.sub_pow_sub_self_eq`: in characteristic `p`, `℘(θ - c) = ℘(θ) - ℘(c)`.
* `Singularity.valuation_pow_sub_self_sub_eq_pow`: in characteristic `p`, if `v(θ - c) > 1`, then `v(℘(θ) - ℘(c)) = v(θ - c)^p`.
* `Singularity.valuation_ne_valuation_pow_sub_self`: if `v(f) > 1` and `v(f)` is not the `p`-th power of a value, then `v(f) ≠ v(℘(c))` for each `c`.
* `Singularity.valuation_sub_pow_sub_self_eq_max` and `Singularity.valuation_le_valuation_sub_pow_sub_self`: the best representative. Under the same hypotheses, `v(f - ℘(c)) = max(v(f), v(℘(c)))`, so `v(f) ≤ v(f - ℘(c))` for each `c`.
* `Singularity.valuation_pow_eq_of_artinSchreier`, `Singularity.ne_zero_of_artinSchreier` and `Singularity.valuation_ne_of_artinSchreier`: let `θ ∈ L` with `θ^p - θ = f`, `f ∈ K` and `v(f) > 1`. Then `v(θ)^p = v(f)` and `θ ≠ 0`. If also `v(f)` is not the `p`-th power of a value of `K`, then `v(θ)` is not a value of `K`.
* `Singularity.valuation_pow_ne_of_artinSchreier`, `Singularity.linearIndependent_pow_of_artinSchreier`, `Singularity.le_finrank_of_artinSchreier`, `Singularity.exists_eq_sum_smul_pow_of_artinSchreier` and `Singularity.valuation_sum_smul_pow_eq_sup'_of_artinSchreier`: the ramified step. For a prime `p`, `v(θ)^i` is not a value of `K` for `0 < i < p`. So `1, θ, ..., θ^(p-1)` are linearly independent over `K`, `p ≤ [L : K]` if `L` is finite dimensional over `K`, these powers span `L` if `[L : K] = p`, and `v(∑ a_i θ^i)` is the largest of the values `v(a_i) v(θ)^i`.

## The proof

If `v(θ) > 1`, then `v(θ^p) = v(θ)^p > v(θ)`, so `v(θ^p - θ) = v(θ)^p > 1`. If `v(θ) ≤ 1`, then `v(θ^p - θ) ≤ 1`. This gives the equivalence. In characteristic `p` the map `x ↦ x^p` is additive (`sub_pow_char`), and this gives the translation formula. For the best representative, let `v(f) = v(℘(c))`. If `v(c) ≤ 1`, then `v(℘(c)) ≤ 1 < v(f)`. If `v(c) > 1`, then `v(℘(c)) = v(c)^p`, and this is not `v(f)` by hypothesis. So the two values are different, and the value of the difference is the maximum (`Valuation.map_add_of_distinct_val`). For the ramified step, `v(θ^p - θ) = v(f) > 1` gives `v(θ) > 1` and `v(θ)^p = v(f)`. If `v(θ) = v(c)` with `c ∈ K`, then `v(f) = v(c)^p`, and this contradicts the hypothesis. So `θ` satisfies the hypotheses of the prime case of `Singularity.Valuation.ValueCosets` with `b = f`: `v(θ)` is not a value of `K` and `v(θ)^p` is a value of `K`.

The statements on the value of `℘(θ)`, on the best representative and on the ramified step do not use the characteristic. They need only `p ≥ 2`, or that `p` is prime for the ramified step. Only the translation formula uses the characteristic `p`.

## What is not proved

* The module has no statement on the defect. It has no statement on the immediate case, that is the case where `v(f - ℘(c))` is the `p`-th power of a value for each representative `f - ℘(c)`.
* The module does not prove that a best representative exists. The hypothesis that `v(f)` is not the `p`-th power of a value is a named hypothesis (`hfc`).
* The valuation of the ramified step is a valuation on `L`. The module does not use `Valuation.HasExtension`, and the values of `K` are the values of the elements `algebraMap K L c`. The module does not prove that `[L : K] = p` or that `X^p - X - f` is irreducible.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This module does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 5, Chapter 4, Section 4.7 (the Artin-Schreier step).
* The handbook, Volume 3, Lemma 2.1.2 (the independence lemma).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 3.2.
-/

namespace Singularity

section Value

variable {K Γ₀ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- For `p ≥ 2`, the value of `θ^p - θ` is larger than `1` if and only if the value of `θ` is larger than `1`. In the additive notation, `v(℘(θ)) < 0` if and only if `v(θ) < 0`. -/
theorem one_lt_valuation_pow_sub_self_iff {p : ℕ} (hp : 2 ≤ p) {θ : K} :
    1 < v (θ ^ p - θ) ↔ 1 < v θ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hle
    exact not_le.2 h (valuation_pow_sub_self_le_one v (not_lt.1 hle))
  · rw [valuation_pow_sub_self_of_one_lt v hp h]
    exact h.trans (lt_self_pow₀ h (by omega))

/-- Let `p ≥ 2`, let `v(f) > 1` and let `v(f)` be no `p`-th power of a value. Then `v(f) ≠ v(c^p - c)` for each `c`. -/
theorem valuation_ne_valuation_pow_sub_self {p : ℕ} (hp : 2 ≤ p) {f : K} (hf : 1 < v f)
    (hfc : ∀ c : K, v f ≠ v c ^ p) (c : K) : v f ≠ v (c ^ p - c) := by
  intro h
  rcases le_or_gt (v c) 1 with hc | hc
  · exact not_le.2 hf (h.trans_le (valuation_pow_sub_self_le_one v hc))
  · exact hfc c (h.trans (valuation_pow_sub_self_of_one_lt v hp hc))

/-- **The best representative.** Let `p ≥ 2`, let `v(f) > 1` and let `v(f)` be no `p`-th power of a value. Then `v(f - (c^p - c))` is the maximum of `v(f)` and `v(c^p - c)` for each `c`. -/
theorem valuation_sub_pow_sub_self_eq_max {p : ℕ} (hp : 2 ≤ p) {f : K} (hf : 1 < v f)
    (hfc : ∀ c : K, v f ≠ v c ^ p) (c : K) :
    v (f - (c ^ p - c)) = max (v f) (v (c ^ p - c)) := by
  have h := v.map_add_of_distinct_val (x := f) (y := -(c ^ p - c))
    (by rw [Valuation.map_neg]; exact valuation_ne_valuation_pow_sub_self v hp hf hfc c)
  rwa [Valuation.map_neg, ← sub_eq_add_neg] at h

/-- Let `p ≥ 2`, let `v(f) > 1` and let `v(f)` be no `p`-th power of a value. Then `v(f) ≤ v(f - (c^p - c))` for each `c`. So no representative `f - ℘(c)` has a smaller value than `f`. -/
theorem valuation_le_valuation_sub_pow_sub_self {p : ℕ} (hp : 2 ≤ p) {f : K} (hf : 1 < v f)
    (hfc : ∀ c : K, v f ≠ v c ^ p) (c : K) : v f ≤ v (f - (c ^ p - c)) := by
  rw [valuation_sub_pow_sub_self_eq_max v hp hf hfc c]
  exact le_max_left _ _

end Value

section Translation

variable {K Γ₀ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- In characteristic `p`, the Artin-Schreier operator is additive: `(θ - c)^p - (θ - c) = (θ^p - θ) - (c^p - c)`. -/
theorem sub_pow_sub_self_eq (θ c : K) :
    (θ - c) ^ p - (θ - c) = θ ^ p - θ - (c ^ p - c) := by
  rw [sub_pow_char]
  ring

/-- In characteristic `p`, if `v(θ - c) > 1`, then `v((θ^p - θ) - (c^p - c)) = v(θ - c)^p`. -/
theorem valuation_pow_sub_self_sub_eq_pow {θ c : K} (h : 1 < v (θ - c)) :
    v (θ ^ p - θ - (c ^ p - c)) = v (θ - c) ^ p := by
  rw [← sub_pow_sub_self_eq, valuation_pow_sub_self_of_one_lt v (Fact.out : p.Prime).two_le h]

end Translation

section Ramified

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {p : ℕ} {θ : L} {f : K}

/-- Let `p ≥ 2` and let `θ^p - θ = f` with `f ∈ K` and `v(f) > 1`. Then `v(θ)^p = v(f)`. -/
theorem valuation_pow_eq_of_artinSchreier (hp : 2 ≤ p) (hθ : θ ^ p - θ = algebraMap K L f)
    (hf : 1 < v (algebraMap K L f)) : v θ ^ p = v (algebraMap K L f) := by
  rw [← hθ] at hf ⊢
  exact valuation_pow_eq_of_one_lt_valuation_pow_sub_self v hp hf

/-- Let `p ≥ 2` and let `θ^p - θ = f` with `f ∈ K` and `v(f) > 1`. Then `θ ≠ 0`. -/
theorem ne_zero_of_artinSchreier (hp : 2 ≤ p) (hθ : θ ^ p - θ = algebraMap K L f)
    (hf : 1 < v (algebraMap K L f)) : θ ≠ 0 := by
  have h1 : 1 < v θ := (one_lt_valuation_pow_sub_self_iff v hp).1 (by rw [hθ]; exact hf)
  exact (Valuation.ne_zero_iff v).1 (ne_of_gt (zero_lt_one.trans h1))

/-- Let `p ≥ 2`, let `θ^p - θ = f` with `f ∈ K` and `v(f) > 1`, and let `v(f)` be no `p`-th power of a value of `K`. Then `v(θ)` is no value of an element of `K`. -/
theorem valuation_ne_of_artinSchreier (hp : 2 ≤ p) (hθ : θ ^ p - θ = algebraMap K L f)
    (hf : 1 < v (algebraMap K L f))
    (hfc : ∀ c : K, v (algebraMap K L f) ≠ v (algebraMap K L c) ^ p) (c : K) :
    v θ ≠ v (algebraMap K L c) := by
  intro h
  apply hfc c
  rw [← valuation_pow_eq_of_artinSchreier hp hθ hf, h]

/-- Let `p` be a prime, let `θ^p - θ = f` with `f ∈ K` and `v(f) > 1`, and let `v(f)` be no `p`-th power of a value of `K`. Then `v(θ)^i` is no value of an element of `K` for `0 < i < p`. -/
theorem valuation_pow_ne_of_artinSchreier (hp : p.Prime) (hθ : θ ^ p - θ = algebraMap K L f)
    (hf : 1 < v (algebraMap K L f))
    (hfc : ∀ c : K, v (algebraMap K L f) ≠ v (algebraMap K L c) ^ p) {i : ℕ} (hi0 : 0 < i)
    (hip : i < p) (c : K) : v θ ^ i ≠ v (algebraMap K L c) :=
  valuation_pow_ne_of_prime (ne_zero_of_artinSchreier hp.two_le hθ hf) hp
    (valuation_ne_of_artinSchreier hp.two_le hθ hf hfc)
    ⟨f, valuation_pow_eq_of_artinSchreier hp.two_le hθ hf⟩ hi0 hip c

/-- **The ramified step.** Let `p` be a prime, let `θ^p - θ = f` with `f ∈ K` and `v(f) > 1`, and let `v(f)` be no `p`-th power of a value of `K`. Then `1, θ, ..., θ^(p-1)` are linearly independent over `K`. -/
theorem linearIndependent_pow_of_artinSchreier (hp : p.Prime)
    (hθ : θ ^ p - θ = algebraMap K L f) (hf : 1 < v (algebraMap K L f))
    (hfc : ∀ c : K, v (algebraMap K L f) ≠ v (algebraMap K L c) ^ p) :
    LinearIndependent K fun i : Fin p => θ ^ (i : ℕ) :=
  linearIndependent_pow_of_valuation (ne_zero_of_artinSchreier hp.two_le hθ hf)
    fun _ hi0 hip => valuation_pow_ne_of_artinSchreier hp hθ hf hfc hi0 hip

/-- Under the hypotheses of `linearIndependent_pow_of_artinSchreier`, if `L` is finite dimensional over `K`, then `p ≤ [L : K]`. -/
theorem le_finrank_of_artinSchreier [FiniteDimensional K L] (hp : p.Prime)
    (hθ : θ ^ p - θ = algebraMap K L f) (hf : 1 < v (algebraMap K L f))
    (hfc : ∀ c : K, v (algebraMap K L f) ≠ v (algebraMap K L c) ^ p) :
    p ≤ Module.finrank K L :=
  le_finrank_of_valuation_pow (ne_zero_of_artinSchreier hp.two_le hθ hf)
    fun _ hi0 hip => valuation_pow_ne_of_artinSchreier hp hθ hf hfc hi0 hip

/-- Under the hypotheses of `linearIndependent_pow_of_artinSchreier`, if `[L : K] = p`, then each element of `L` is a combination `∑ i, a i • θ ^ i` with `a : Fin p → K`. -/
theorem exists_eq_sum_smul_pow_of_artinSchreier [FiniteDimensional K L] (hp : p.Prime)
    (hdeg : Module.finrank K L = p) (hθ : θ ^ p - θ = algebraMap K L f)
    (hf : 1 < v (algebraMap K L f))
    (hfc : ∀ c : K, v (algebraMap K L f) ≠ v (algebraMap K L c) ^ p) (z : L) :
    ∃ a : Fin p → K, ∑ i, a i • θ ^ (i : ℕ) = z :=
  exists_eq_sum_smul_pow_of_prime (ne_zero_of_artinSchreier hp.two_le hθ hf) hp hdeg
    (valuation_ne_of_artinSchreier hp.two_le hθ hf hfc)
    ⟨f, valuation_pow_eq_of_artinSchreier hp.two_le hθ hf⟩ z

/-- **The value formula of the ramified step.** Under the hypotheses of `linearIndependent_pow_of_artinSchreier`, the value of `∑ i, a i • θ ^ i` with `a : Fin p → K` is the largest of the values `v (a i) * v θ ^ i`. -/
theorem valuation_sum_smul_pow_eq_sup'_of_artinSchreier (hp : p.Prime)
    (hθ : θ ^ p - θ = algebraMap K L f) (hf : 1 < v (algebraMap K L f))
    (hfc : ∀ c : K, v (algebraMap K L f) ≠ v (algebraMap K L c) ^ p) (a : Fin p → K) :
    v (∑ i, a i • θ ^ (i : ℕ)) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hp.pos⟩⟩)
        fun i => v (algebraMap K L (a i)) * v θ ^ (i : ℕ) :=
  valuation_sum_smul_pow_eq_sup'_of_prime (ne_zero_of_artinSchreier hp.two_le hθ hf) hp
    (valuation_ne_of_artinSchreier hp.two_le hθ hf hfc)
    ⟨f, valuation_pow_eq_of_artinSchreier hp.two_le hθ hf⟩ a

end Ramified

end Singularity
