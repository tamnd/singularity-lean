/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PropertyM
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval

/-!
# M along value-transcendental adjunctions, and the padding of `F_ex`, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes parts of Section 9.84 of the handbook (Volume 9), "M along value-transcendental adjunctions and the padding of `F_ex`".

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## Main results

* `IsValueTranscendental`: an element `y ≠ 0` is value-transcendental over `K` if no positive power of `v(y)` is the value of a nonzero element of `K`. This is the case `r = 1` of the hypothesis of Theorem 9.84.1.
* `eq_of_valuation_mul_pow_eq` and `exists_valuation_aeval_eq`: the algebraic core of Lemma 6.16.1 for one variable. The terms `f_c y^c` with `f_c ≠ 0` have pairwise different values, and the value of `P(y)` is the largest value of a term (the least additive value).
* `transcendental`: a value-transcendental element is transcendental (Theorem 9.84.1, part 1).
* `exists_valuation_eq_of_mem_adjoin` and `eq_of_valuation_mul_zpow_eq`: the value group of `K(y)` is `Γ_K ⊕ ℤ ν(y)` (Theorem 9.84.1, part 1). Each value of `K(y)^×` is `v(a) v(y)^n` with `a ∈ K^×` and `n ∈ ℤ`, and `n` is unique.
* `isValueTranscendental_of_pow_mem`: the value-transcendence of Proposition 9.84.6, part 2. If a power of each value of `K^×` lies in a set `H` and no positive power of `v(y)` lies in `H`, then `y` is value-transcendental over `K`.
* `hasPropertyM_of_padding` and `not_hasPropertyM_core`: Proposition 9.84.6, part 2. M of the core gives M of the padding. These rest on the named statement `ValueTranscendentalAscent` (Theorem 9.84.1, part 2).
* `isValueTranscendental_of_coordinate` and `hasPropertyM_of_kernelCase`: Corollary 9.84.7, part 4, with a coordinate `λ` that vanishes on the values of `E'_i` and has `λ(ν(y'_i)) = 1`.
* `not_strictMono_mem_zmultiples` and `not_choiceD`: Proposition 9.84.8, part 1, and Corollary 9.84.7, part 1. A cyclic subgroup of `ℝ` contains no strictly increasing sequence in `(0, ζ)`. So the choice (d) of Setting 9.71.6 does not exist for `Γ = ℤγ₁`, and the kernel case does not occur for `m = 2`. This is also the last step of the proof of Proposition 9.79.23, part 1.
* `not_choiceF` and `not_choiceF_of_large`: Proposition 9.84.8, part 1, and Exercise 3 of Section 9.84. The interval `(κ, κ + ζ/q)` with `κ = ζ/(q - 1)` contains no element of `ℤγ₁` if `2ζ/(q - 1) ≤ |γ₁|`, for example if `q > 1 + 2ζ/|γ₁|`.

## What is not proved

* Theorem 9.84.1, part 2, is the named statement `ValueTranscendentalAscent` here. It is proved in `Singularity.Valuation.T5ValueAscent` (`Singularity.T5ValueAscent.valueTranscendentalAscent`), with one chart and without Proposition 11.31.4. The same file has the forms of `hasPropertyM_of_padding`, `not_hasPropertyM_core` and `hasPropertyM_of_kernelCase` without this hypothesis. Theorem 9.84.1, part 2, for a family of `r` elements is proved in `Singularity.Valuation.T5ValueAscentFamily` (`Singularity.T5ValueAscentFamily.hasPropertyM_of_isValueTranscendentalFamily`).
* Theorem 9.84.1, part 3, Corollary 9.84.3, Proposition 9.84.4 and Proposition 9.84.9.
* Proposition 9.84.6, part 1, and Corollary 9.84.7, parts 2, 3 and 5. They are statements on the choices of Setting 9.71.6, which is not in Lean.

## References

* The handbook, Volume 9, Section 9.84 (Theorem 9.84.1, Propositions 9.84.6 and 9.84.8, Corollary 9.84.7), Section 9.79 (Proposition 9.79.23), Lemma 6.16.1 and Proposition 11.31.4.
-/

open Polynomial

namespace Singularity

namespace T5MAscent

universe u

/-! ### Value-transcendental elements -/

section Core

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀)

variable (K) in
/-- **A value-transcendental element** (Volume 9, Section 9.84 of the handbook, the hypothesis of Theorem 9.84.1 for one element). The element `y` is not zero, and no positive power of `v(y)` is the value of a nonzero element of `K`. In additive notation, `n ν(y) ∉ Γ_K` for each `n ≥ 1`. -/
def IsValueTranscendental (y : L) : Prop :=
  y ≠ 0 ∧ ∀ n : ℕ, 0 < n → ∀ a : K, a ≠ 0 → v (algebraMap K L a) ≠ v y ^ n

variable {v} {y : L}

/-- The value of a value-transcendental element is not zero. -/
theorem IsValueTranscendental.valuation_ne_zero (hy : IsValueTranscendental K v y) : v y ≠ 0 :=
  (Valuation.ne_zero_iff v).2 hy.1

/-- The value of a nonzero element of `K` is not zero. -/
theorem valuation_algebraMap_ne_zero {a : K} (ha : a ≠ 0) : v (algebraMap K L a) ≠ 0 :=
  (Valuation.ne_zero_iff v).2 ((map_ne_zero (algebraMap K L)).2 ha)

/-- **The terms have different values** (Volume 9, Lemma 6.16.1, part 1, of the handbook, for one variable). If `a, b ≠ 0` and `v(a y^i) = v(b y^j)`, then `i = j`. -/
theorem eq_of_valuation_mul_pow_eq (hy : IsValueTranscendental K v y) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) {i j : ℕ} (h : v (algebraMap K L a * y ^ i) = v (algebraMap K L b * y ^ j)) :
    i = j := by
  have key : ∀ {a b : K} {i j : ℕ}, a ≠ 0 → b ≠ 0 → i < j →
      v (algebraMap K L a * y ^ i) ≠ v (algebraMap K L b * y ^ j) := by
    intro a b i j ha hb hij h
    have hb' : v (algebraMap K L b) ≠ 0 := valuation_algebraMap_ne_zero hb
    have hyi : v y ^ i ≠ 0 := pow_ne_zero _ hy.valuation_ne_zero
    apply hy.2 (j - i) (Nat.sub_pos_of_lt hij) (a / b) (div_ne_zero ha hb)
    rw [map_mul, map_mul, map_pow, map_pow] at h
    have hj : v y ^ j = v y ^ (j - i) * v y ^ i := by rw [← pow_add, Nat.sub_add_cancel hij.le]
    rw [hj, ← mul_assoc] at h
    have h2 := mul_right_cancel₀ hyi h
    rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key ha hb hij)
  · exact hij
  · exact absurd h.symm (key hb ha hij)

/-- **The value of a polynomial in `y`** (Volume 9, Lemma 6.16.1, part 4, of the handbook, for one variable, and Step 4 of the proof of Theorem 9.84.1). Let `P ≠ 0`. Exactly one term `f_j y^j` of `P(y)` has the largest value, and `v(P(y))` is this value. -/
theorem exists_valuation_aeval_eq (hy : IsValueTranscendental K v y) {P : K[X]} (hP : P ≠ 0) :
    ∃ j ∈ P.support, v (aeval y P) = v (algebraMap K L (P.coeff j) * y ^ j) ∧
      ∀ i ∈ P.support, i ≠ j →
        v (algebraMap K L (P.coeff i) * y ^ i) < v (algebraMap K L (P.coeff j) * y ^ j) := by
  classical
  set g : ℕ → L := fun i => algebraMap K L (P.coeff i) * y ^ i with hg
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image P.support (fun i => v (g i))
    (Polynomial.support_nonempty.2 hP)
  have hlt : ∀ i ∈ P.support, i ≠ j → v (g i) < v (g j) := fun i hi hij =>
    lt_of_le_of_ne (hmax i hi) fun h => hij (eq_of_valuation_mul_pow_eq hy
      (Polynomial.mem_support_iff.1 hi) (Polynomial.mem_support_iff.1 hj) h)
  refine ⟨j, hj, ?_, hlt⟩
  have hsum : aeval y P = ∑ i ∈ P.support, g i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  exact Valuation.map_sum_eq_of_lt v hj fun i hi =>
    hlt i (Finset.mem_sdiff.1 hi).1 fun h => (Finset.mem_sdiff.1 hi).2 (Finset.mem_singleton.2 h)

/-- **`v(P(y)) ≠ 0` for `P ≠ 0`.** -/
theorem valuation_aeval_ne_zero (hy : IsValueTranscendental K v y) {P : K[X]} (hP : P ≠ 0) :
    v (aeval y P) ≠ 0 := by
  obtain ⟨j, hj, h, -⟩ := exists_valuation_aeval_eq hy hP
  rw [h, map_mul, map_pow]
  exact mul_ne_zero (valuation_algebraMap_ne_zero (Polynomial.mem_support_iff.1 hj))
    (pow_ne_zero _ hy.valuation_ne_zero)

/-- **A value-transcendental element is transcendental** (Volume 9, Theorem 9.84.1, part 1, of the handbook, for one element). -/
theorem transcendental (hy : IsValueTranscendental K v y) : Transcendental K y := by
  rintro ⟨P, hP, h0⟩
  exact valuation_aeval_ne_zero hy hP (by rw [h0, map_zero])

/-- **The value of `P(y)` is in `Γ_K ⊕ ℤ ν(y)`.** For `P ≠ 0` there are `a ∈ K^×` and `j ∈ ℕ` with `v(P(y)) = v(a) v(y)^j`. -/
theorem exists_valuation_aeval_eq_mul_pow (hy : IsValueTranscendental K v y) {P : K[X]}
    (hP : P ≠ 0) : ∃ a : K, a ≠ 0 ∧ ∃ j : ℕ, v (aeval y P) = v (algebraMap K L a) * v y ^ j := by
  obtain ⟨j, hj, h, -⟩ := exists_valuation_aeval_eq hy hP
  exact ⟨P.coeff j, Polynomial.mem_support_iff.1 hj, j, by rw [h, map_mul, map_pow]⟩

/-- **The value group of `K(y)` is `Γ_K + ℤ ν(y)`** (Volume 9, Theorem 9.84.1, part 1, of the handbook, for one element). Each nonzero `z ∈ K(y)` has the value `v(a) v(y)^n` with `a ∈ K^×` and `n ∈ ℤ`. -/
theorem exists_valuation_eq_of_mem_adjoin (hy : IsValueTranscendental K v y) {z : L}
    (hz : z ∈ IntermediateField.adjoin K {y}) (hz0 : z ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∃ n : ℤ, v z = v (algebraMap K L a) * v y ^ n := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K z).1 hz
  have hP : P ≠ 0 := by
    rintro rfl
    exact hz0 (by rw [map_zero, zero_div])
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hz0 (by rw [map_zero, div_zero])
  obtain ⟨a, ha, i, hi⟩ := exists_valuation_aeval_eq_mul_pow hy hP
  obtain ⟨b, hb, j, hj⟩ := exists_valuation_aeval_eq_mul_pow hy hQ
  refine ⟨a / b, div_ne_zero ha hb, (i : ℤ) - j, ?_⟩
  rw [map_div₀, hi, hj, map_div₀, map_div₀, zpow_sub₀ hy.valuation_ne_zero, zpow_natCast,
    zpow_natCast, mul_div_mul_comm]

/-- **The sum `Γ_K ⊕ ℤ ν(y)` is direct** (Volume 9, Theorem 9.84.1, part 1, of the handbook, for one element). If `a, b ≠ 0` and `v(a) v(y)^n = v(b) v(y)^{n'}`, then `n = n'`. -/
theorem eq_of_valuation_mul_zpow_eq (hy : IsValueTranscendental K v y) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) {n n' : ℤ} (h : v (algebraMap K L a) * v y ^ n = v (algebraMap K L b) * v y ^ n') :
    n = n' := by
  have key : ∀ {a b : K} {n n' : ℤ}, a ≠ 0 → b ≠ 0 → n < n' →
      v (algebraMap K L a) * v y ^ n ≠ v (algebraMap K L b) * v y ^ n' := by
    intro a b n n' ha hb hnn h
    have hy0 : v y ≠ 0 := hy.valuation_ne_zero
    have hb' : v (algebraMap K L b) ≠ 0 := valuation_algebraMap_ne_zero hb
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n' = n + d := ⟨(n' - n).toNat, by omega⟩
    have hd0 : 0 < d := by omega
    apply hy.2 d hd0 (a / b) (div_ne_zero ha hb)
    rw [hd, zpow_add₀ hy0, zpow_natCast, mul_comm (v y ^ n), ← mul_assoc] at h
    have h2 := mul_right_cancel₀ (zpow_ne_zero n hy0) h
    rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']
  rcases lt_trichotomy n n' with hnn | hnn | hnn
  · exact absurd h (key ha hb hnn)
  · exact hnn
  · exact absurd h.symm (key hb ha hnn)

/-- **A test for value-transcendence** (Volume 9, Proposition 9.84.6, part 2, of the handbook). Let `y ≠ 0`. Let a positive power of each value of `K^×` lie in a set `H`, and let no positive power of `v(y)` lie in `H`. Then `y` is value-transcendental over `K`. In the handbook, `H` is `ℚΓ₀`, and no positive multiple of `c · δ` lies in it because a basis of `Γ` is linearly independent over `ℚ`. -/
theorem isValueTranscendental_of_pow_mem (H : Set Γ₀) (hy0 : y ≠ 0)
    (hK : ∀ a : K, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ v (algebraMap K L a) ^ N ∈ H)
    (hyH : ∀ n : ℕ, 0 < n → v y ^ n ∉ H) : IsValueTranscendental K v y := by
  refine ⟨hy0, fun n hn a ha h => ?_⟩
  obtain ⟨N, hN, hmem⟩ := hK a ha
  rw [h, ← pow_mul] at hmem
  exact hyH (n * N) (Nat.mul_pos hn hN) hmem

/-- **A test for value-transcendence by a coordinate** (Volume 9, Corollary 9.84.7, part 4, of the handbook). Let `λ` vanish on the values of `K^×`, and let `λ(v(y)^n) = n`. Then `y` is value-transcendental over `K`. In the handbook, `λ` is the `i`-th coordinate in the basis `ν(y')`, `K = E'_i` and `y = y'_i`. -/
theorem isValueTranscendental_of_coordinate (lam : Γ₀ → ℤ) (hy0 : y ≠ 0)
    (hK : ∀ a : K, a ≠ 0 → lam (v (algebraMap K L a)) = 0)
    (hlam : ∀ n : ℕ, lam (v y ^ n) = n) : IsValueTranscendental K v y := by
  refine ⟨hy0, fun n hn a ha h => ?_⟩
  have h1 := hK a ha
  rw [h, hlam] at h1
  omega

end Core

/-! ### Theorem 9.84.1, part 2, and the padding -/

section Padding

/-- **M goes up along a value-transcendental adjunction** (Volume 9, Theorem 9.84.1, part 2, of the handbook, for one element). Let `k` be algebraically closed, and let `(F, V)` be a valued function field over `k` of rank 1 with the residue field `k`. Let `K ⊆ F` be a subfield over `k` with a nontrivial valuation, and let `F = K(y)` with `y` value-transcendental over `K`. If M(`K`) holds, then M(`F`) holds.

This is a definition of a proposition, not an axiom. The handbook proves it from Proposition 11.31.4 (M and MG), Lemma 3.45.17, Lemma 6.16.1 and Lemma 11.31.2 (the sign chart of a good ring). It is proved in Lean as `Singularity.T5ValueAscent.valueTranscendentalAscent`, with one chart. The algebraic part of Lemma 6.16.1 and of Step 4 is proved in this file (`exists_valuation_aeval_eq`). The case of a family `y` of `r` elements follows by induction on `r`. -/
def ValueTranscendentalAscent : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (V : ValuationSubring F),
    (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
    (∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) →
    (⊤ : IntermediateField k F).FG →
    ∀ (K : IntermediateField k F) (y : F),
      (∃ a : K, a ≠ 0 ∧ V.valuation (algebraMap K F a) < 1) →
      IsValueTranscendental K V.valuation y → IntermediateField.adjoin K {y} = ⊤ →
      HasPropertyM k (V.comap (algebraMap K F)) → HasPropertyM k V

variable {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **M of the core gives M of the padding** (Volume 9, Proposition 9.84.6, part 2, of the handbook). Let `F = F₀(y)`, let a positive power of each value of `F₀^×` lie in a set `H`, and let no positive power of `v(y)` lie in `H`. Then `y` is value-transcendental over `F₀` (`isValueTranscendental_of_pow_mem`), and M(`F₀`) gives M(`F`). This rests on `ValueTranscendentalAscent`. -/
theorem hasPropertyM_of_padding (hA : ValueTranscendentalAscent.{u})
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) {F₀ : IntermediateField k F} {y : F}
    (hnt : ∃ a : F₀, a ≠ 0 ∧ V.valuation (algebraMap F₀ F a) < 1) (H : Set V.ValueGroup)
    (hy0 : y ≠ 0)
    (hH : ∀ a : F₀, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ V.valuation (algebraMap F₀ F a) ^ N ∈ H)
    (hyH : ∀ n : ℕ, 0 < n → V.valuation y ^ n ∉ H) (htop : IntermediateField.adjoin F₀ {y} = ⊤)
    (hM : HasPropertyM k (V.comap (algebraMap F₀ F))) : HasPropertyM k V :=
  hA k F V hk hV hres hfg F₀ y hnt (isValueTranscendental_of_pow_mem H hy0 hH hyH) htop hM

/-- **If M fails for the padding, then M fails for the core** (Volume 9, Proposition 9.84.6, part 2, of the handbook, the second form). This rests on `ValueTranscendentalAscent`. -/
theorem not_hasPropertyM_core (hA : ValueTranscendentalAscent.{u})
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) {F₀ : IntermediateField k F} {y : F}
    (hnt : ∃ a : F₀, a ≠ 0 ∧ V.valuation (algebraMap F₀ F a) < 1) (H : Set V.ValueGroup)
    (hy0 : y ≠ 0)
    (hH : ∀ a : F₀, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ V.valuation (algebraMap F₀ F a) ^ N ∈ H)
    (hyH : ∀ n : ℕ, 0 < n → V.valuation y ^ n ∉ H) (htop : IntermediateField.adjoin F₀ {y} = ⊤)
    (hnot : ¬ HasPropertyM k V) : ¬ HasPropertyM k (V.comap (algebraMap F₀ F)) := fun hM =>
  hnot (hasPropertyM_of_padding hA hk hV hres hfg hnt H hy0 hH hyH htop hM)

/-- **The kernel case is a padding** (Volume 9, Corollary 9.84.7, part 4, of the handbook). Let `F = E'_i(y'_i)`, let the coordinate `λ` vanish on the values of `E'_i`, and let `λ(ν(y'_i)^n) = n`. Then M(`E'_i`) gives M(`F`). This rests on `ValueTranscendentalAscent`. -/
theorem hasPropertyM_of_kernelCase (hA : ValueTranscendentalAscent.{u})
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) {E : IntermediateField k F} {y : F}
    (hnt : ∃ a : E, a ≠ 0 ∧ V.valuation (algebraMap E F a) < 1) (lam : V.ValueGroup → ℤ)
    (hy0 : y ≠ 0) (hE : ∀ a : E, a ≠ 0 → lam (V.valuation (algebraMap E F a)) = 0)
    (hlam : ∀ n : ℕ, lam (V.valuation y ^ n) = n) (htop : IntermediateField.adjoin E {y} = ⊤)
    (hM : HasPropertyM k (V.comap (algebraMap E F))) : HasPropertyM k V :=
  hA k F V hk hV hres hfg E y hnt (isValueTranscendental_of_coordinate lam hy0 hE hlam) htop hM

end Padding

/-! ### Proposition 9.84.8, part 1: no base case below `m = 2` -/

section Discrete

/-- **A cyclic subgroup of `ℝ` has no strictly increasing sequence in `(0, ζ)`** (Volume 9, Proposition 9.84.8, part 1, Corollary 9.84.7, part 1, and the last step of the proof of Proposition 9.79.23, part 1, of the handbook). The group `ℤγ` meets `(0, ζ)` in finitely many points. -/
theorem not_strictMono_mem_zmultiples {γ ζ : ℝ} {ε : ℕ → ℝ} (hε : StrictMono ε)
    (hmem : ∀ j, ε j ∈ AddSubgroup.zmultiples γ) (hpos : ∀ j, 0 < ε j) (hlt : ∀ j, ε j < ζ) :
    False := by
  choose n hn using fun j => AddSubgroup.mem_zmultiples_iff.1 (hmem j)
  have hγ : γ ≠ 0 := by
    intro h
    have h0 := hpos 0
    rw [← hn 0, h, smul_zero] at h0
    exact lt_irrefl _ h0
  have hinj : Function.Injective n := fun i j hij => hε.injective (by rw [← hn i, ← hn j, hij])
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ζ / |γ| < B := exists_nat_gt _
  rw [div_lt_iff₀ (abs_pos.2 hγ)] at hB
  have hbd : ∀ j, n j ∈ Set.Icc (-(B : ℤ)) B := by
    intro j
    have h1 : |(n j : ℝ)| * |γ| < B * |γ| := by
      rw [← abs_mul, ← zsmul_eq_mul, hn j, abs_of_pos (hpos j)]
      exact (hlt j).trans hB
    have h2 : |(n j : ℝ)| < B := lt_of_mul_lt_mul_right h1 (abs_nonneg γ)
    have h3 : |n j| < (B : ℤ) := by exact_mod_cast h2
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    exact ⟨h4.le, h5.le⟩
  exact Set.infinite_of_injective_forall_mem hinj hbd (Set.finite_Icc _ _)

/-- **The choice (d) does not exist for `Γ = ℤγ₁`** (Volume 9, Proposition 9.84.8, part 1, of the handbook). Let `ε_j = Q_j g_j` with `Q_j ∈ ℤ` and `g_j ∈ ℤγ`. Then `ε` is not a strictly increasing sequence in `(0, ζ)`. -/
theorem not_choiceD {γ ζ : ℝ} {ε : ℕ → ℝ} (Q : ℕ → ℤ)
    (hmem : ∀ j, ∃ g ∈ AddSubgroup.zmultiples γ, ε j = Q j * g) (hε : StrictMono ε)
    (hpos : ∀ j, 0 < ε j) (hlt : ∀ j, ε j < ζ) : False := by
  refine not_strictMono_mem_zmultiples (γ := γ) hε (fun j => ?_) hpos hlt
  obtain ⟨g, hg, h⟩ := hmem j
  rw [h, ← zsmul_eq_mul]
  exact AddSubgroup.zsmul_mem _ hg _

/-- **The choice (f) fails for a large `q`** (Volume 9, Proposition 9.84.8, part 1, of the handbook). Let `ζ > 0`, `q > 1` and `2ζ/(q - 1) ≤ |γ|`, and put `κ = ζ/(q - 1)`. Then the interval `(κ, κ + ζ/q)` contains no element of `ℤγ`. -/
theorem not_choiceF {γ ζ q θ : ℝ} (hζ : 0 < ζ) (hq : 1 < q) (hbig : 2 * ζ / (q - 1) ≤ |γ|)
    (hθ : θ ∈ AddSubgroup.zmultiples γ) (h1 : ζ / (q - 1) < θ) (h2 : θ < ζ / (q - 1) + ζ / q) :
    False := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hθ
  rw [zsmul_eq_mul] at h1 h2
  have hκ : 0 < ζ / (q - 1) := div_pos hζ (by linarith)
  have hpos : 0 < (n : ℝ) * γ := hκ.trans h1
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hpos
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have habs : |γ| ≤ (n : ℝ) * γ := by
    rw [← abs_of_pos hpos, abs_mul]
    nlinarith [abs_nonneg γ]
  have hqq : ζ / q < ζ / (q - 1) := div_lt_div_of_pos_left hζ (by linarith) (by linarith)
  have h2ζ : 2 * ζ / (q - 1) = ζ / (q - 1) + ζ / (q - 1) := by ring
  linarith

/-- **The choice (f) fails for `q > 1 + 2ζ/|γ|`** (Volume 9, Exercise 3 of Section 9.84 of the handbook). Let `γ ≠ 0`, `ζ > 0` and `q > 1 + 2ζ/|γ|`. Then the interval `(κ, κ + ζ/q)` with `κ = ζ/(q - 1)` contains no element of `ℤγ`. -/
theorem not_choiceF_of_large {γ ζ q θ : ℝ} (hγ : γ ≠ 0) (hζ : 0 < ζ) (hq : 1 + 2 * ζ / |γ| < q)
    (hθ : θ ∈ AddSubgroup.zmultiples γ) (h1 : ζ / (q - 1) < θ) (h2 : θ < ζ / (q - 1) + ζ / q) :
    False := by
  have hγ' : 0 < |γ| := abs_pos.2 hγ
  have hpos : 0 < 2 * ζ / |γ| := div_pos (by linarith) hγ'
  have hq1 : 0 < q - 1 := by linarith
  refine not_choiceF hζ (by linarith) ?_ hθ h1 h2
  rw [div_le_iff₀ hq1]
  have h3 : 2 * ζ / |γ| < q - 1 := by linarith
  rw [div_lt_iff₀ hγ'] at h3
  linarith

end Discrete

end T5MAscent

end Singularity
