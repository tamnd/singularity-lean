/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7FreeRank
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Abhyankar subfields of codimension one: the rank argument (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes the value group part of Section 11.54 of Volume 9 of the handbook, "Abhyankar subfields and the tie line": the lattice step of Lemma 11.54.1, Theorem 11.54.2, parts 1 and 2, and Exercise 3. The values are real numbers, as in the rest of the T7 work, and the valuation is an `AddValuation E (WithTop ℝ)`.

## Main results

* `linearIndependent_of_span_eq`, `exists_pos_basis`, `values_basis_of_monomial`: Lemma 11.54.1, the lattice step. A basis of `Γ_K ≅ ℤ ^ n` can be made positive, and `n` elements with the same span as a basis are a basis.
* `valueGroup`: the value group `Γ_K` of the restriction of `v` to a field `K` with `K → E`, as a subgroup of `ℝ`.
* `exists_val_sum_eq`, `exists_val_aeval`, `val_mem_of_adjoin_eq_top`, `eq_of_add_mul_eq`, `not_pDivisible_of_adjoin_eq_top`: Exercise 3. If `E = K(y)` and `ν(y)` is not in `ℚ Γ_K`, then `Γ_E = Γ_K ⊕ ℤ ν(y)`, and `Γ_E` is not `p`-divisible.
* `mem_span_of_pDivisible`, `finrank_eq_of_codim_one`, `theorem2_part1`: Theorem 11.54.2, part 1. If `Γ_E` is `p`-divisible, then `ν(y) ∈ ℚ Γ_K`, and `rr Γ_K = m`.
* `exists_nsmul_mem_of_mem_span`, `infinite_quotient_of_pDivisible`, `theorem2_part2`: Theorem 11.54.2, part 2. `ℚ Γ_K = ℚ Γ_E`, and `Γ_E / Γ_K` is an infinite torsion group.

## What is not proved

The existence of the regular local ring of Lemma 11.54.1 ([KK05, Theorem 1.1], or Proposition 13.7.4 of the handbook) is not in Lean. Only its value group step is proved here: the positive basis, and the fact that the values of the parameters are a basis.

Theorem 11.54.2 uses the Abhyankar inequality (Volume 3, Theorem 2.1.5), Volume 3, Corollary 2.2.4 (`Γ_K ≅ ℤ ^ m` for an Abhyankar valuation), and the Setting (`rr Γ_E = m`). They enter here as explicit hypotheses: `finrank ℚ (ℚ Γ_K) ≤ m`, a `ℤ`-basis of `Γ_K` indexed by `Fin m`, and `finrank ℚ (ℚ Γ_E) = m`. The transcendence degrees and the residue fields of the handbook proof are not used. Our proof of part 1 is a small variant of the handbook proof: Exercise 3 shows that `p`-divisibility forces `ν(y) ∈ ℚ Γ_K`, and then `ℚ Γ_K ⊇ Q' ⊕ ℚ ν(y)` has the dimension `m`.

## References

* Volume 9 of the handbook, Section 11.54, "Abhyankar subfields and the tie line".
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic.
-/

open Module Submodule Polynomial

namespace Singularity

namespace T7AbhyankarSubfield

/-! ### Lemma 11.54.1: the lattice step -/

section Lattice

/-- **Lemma 11.54.1, `n` generators of `ℤ ^ n`** (Volume 9 of the handbook). Let `e` be `n` reals that are linearly independent over `ℤ`, and let `a` be `n` reals with the same `ℤ`-span. Then `a` is linearly independent over `ℤ`. So `n` generators of `Γ_K ≅ ℤ ^ n` are a basis. -/
theorem linearIndependent_of_span_eq {n : ℕ} {e a : Fin n → ℝ} (he : LinearIndependent ℤ e)
    (h : span ℤ (Set.range a) = span ℤ (Set.range e)) : LinearIndependent ℤ a := by
  have heQ : LinearIndependent ℚ e := (LinearIndependent.iff_fractionRing ℤ ℚ).1 he
  have hQ : span ℚ (Set.range a) = span ℚ (Set.range e) := by
    rw [← Submodule.span_span_of_tower ℤ (Set.range a), h, Submodule.span_span_of_tower]
  have haQ : LinearIndependent ℚ a := by
    rw [linearIndependent_iff_card_eq_finrank_span] at heQ ⊢
    rw [Set.finrank, hQ]
    exact heQ
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).2 haQ

/-- **Lemma 11.54.1, a positive basis** (Volume 9 of the handbook). Let `e₀, ..., e_n` be a basis of a subgroup of `ℝ` over `ℤ`. Replace `e₀` by `|e₀| > 0`, and `e_i` by `e_i + N |e₀|` for `i ≥ 1` and a large integer `N`. This gives a basis of the same group whose elements are positive. -/
theorem exists_pos_basis {n : ℕ} (e : Fin (n + 1) → ℝ) (he : LinearIndependent ℤ e) :
    ∃ e' : Fin (n + 1) → ℝ, (∀ i, 0 < e' i) ∧ LinearIndependent ℤ e' ∧
      span ℤ (Set.range e') = span ℤ (Set.range e) := by
  have h0 : e 0 ≠ 0 := he.ne_zero 0
  have hapos : 0 < |e 0| := abs_pos.2 h0
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ i, |e i|) / |e 0|)
  have hNa : ∑ i, |e i| < N * |e 0| := (div_lt_iff₀ hapos).1 hN
  set e' : Fin (n + 1) → ℝ := fun i => if i = 0 then |e 0| else e i + N * |e 0| with he'
  have ha_mem : ∀ (S : Submodule ℤ ℝ), e 0 ∈ S → |e 0| ∈ S := by
    intro S hS
    rcases abs_choice (e 0) with h | h <;> rw [h]
    · exact hS
    · exact S.neg_mem hS
  have hpos : ∀ i, 0 < e' i := by
    intro i
    by_cases hi : i = 0
    · simp only [he', hi, if_true]
      exact hapos
    · simp only [he', hi, if_false]
      have h1 : |e i| ≤ ∑ j, |e j| :=
        Finset.single_le_sum (f := fun j => |e j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 : -|e i| ≤ e i := neg_abs_le _
      linarith
  have hNmem : ∀ (S : Submodule ℤ ℝ), |e 0| ∈ S → (N : ℝ) * |e 0| ∈ S := by
    intro S hS
    rw [← nsmul_eq_mul]
    exact S.toAddSubmonoid.nsmul_mem hS N
  have hspan : span ℤ (Set.range e') = span ℤ (Set.range e) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h0m : e 0 ∈ span ℤ (Set.range e) := subset_span ⟨0, rfl⟩
      by_cases hi : i = 0
      · simp only [he', hi, if_true]
        exact ha_mem _ h0m
      · simp only [he', hi, if_false]
        exact add_mem (subset_span ⟨i, rfl⟩) (hNmem _ (ha_mem _ h0m))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have ha' : |e 0| ∈ span ℤ (Set.range e') := subset_span ⟨0, by simp [he']⟩
      by_cases hi : i = 0
      · subst hi
        rcases abs_choice (e 0) with h | h
        · rw [← h]; exact ha'
        · have : e 0 = -|e 0| := by rw [h, neg_neg]
          rw [this]; exact neg_mem ha'
      · have hi' : e i = e' i - N * |e 0| := by simp only [he', hi, if_false]; ring
        rw [hi']
        exact sub_mem (subset_span ⟨i, rfl⟩) (hNmem _ ha')
  exact ⟨e', hpos, linearIndependent_of_span_eq he hspan, hspan⟩

/-- **Lemma 11.54.1, the values of the parameters** (Volume 9 of the handbook). Let the values `e = (ν(x_1), ..., ν(x_n))` be a basis of `Γ_K`, and let `a = (ν(a_1), ..., ν(a_n))` be the values of a regular system of parameters such that each `x_i` is a unit times a monomial in `a`. Then each `e_i` lies in the span of `a`, and each `a_j` lies in `Γ_K`. So the values `a` are a basis of `Γ_K`. The regular system of parameters itself comes from [KK05, Theorem 1.1], which is not in Lean. -/
theorem values_basis_of_monomial {n : ℕ} {e a : Fin n → ℝ} (he : LinearIndependent ℤ e)
    (hae : ∀ j, a j ∈ span ℤ (Set.range e)) (hea : ∀ i, e i ∈ span ℤ (Set.range a)) :
    LinearIndependent ℤ a ∧ span ℤ (Set.range a) = span ℤ (Set.range e) := by
  have h : span ℤ (Set.range a) = span ℤ (Set.range e) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hae j
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hea i
  exact ⟨linearIndependent_of_span_eq he h, h⟩

end Lattice

/-! ### Values in `WithTop ℝ` -/

section Coe

variable {E : Type*} [Field E] (v : AddValuation E (WithTop ℝ))

/-- A nonzero element has a real value. -/
theorem exists_coe_of_ne_zero {x : E} (hx : x ≠ 0) : ∃ a : ℝ, v x = a :=
  WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx) |>.imp fun _ h => h.symm

/-- An element with a real value is not zero. -/
theorem ne_zero_of_coe {x : E} {a : ℝ} (hx : v x = a) : x ≠ 0 := fun h0 =>
  WithTop.top_ne_coe (by rw [← hx, h0, AddValuation.map_zero])

/-- The value of a power. -/
theorem val_pow_of_coe {x : E} {a : ℝ} (hx : v x = a) (n : ℕ) :
    v (x ^ n) = ((n * a : ℝ) : WithTop ℝ) := by
  rw [AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- The value of an inverse. -/
theorem val_inv_of_coe {x : E} {a : ℝ} (hx : v x = a) : v x⁻¹ = ((-a : ℝ) : WithTop ℝ) := by
  have hx0 := ne_zero_of_coe v hx
  obtain ⟨b, hb⟩ := exists_coe_of_ne_zero v (inv_ne_zero hx0)
  have h : v (x⁻¹ * x) = v x⁻¹ + v x := v.map_mul _ _
  rw [inv_mul_cancel₀ hx0, AddValuation.map_one, hb, hx, ← WithTop.coe_add] at h
  have hba : b + a = 0 := by exact_mod_cast h.symm
  rw [hb, show b = -a by linarith]

end Coe

/-! ### Value groups in `ℝ` -/

section ValueGroup

variable {E : Type*} [Field E] (v : AddValuation E (WithTop ℝ))


variable (K : Type*) [Field K] [Algebra K E]

/-- The value group `Γ_K` of the restriction of `v` to `K`: the values `ν(c)` of the nonzero elements `c ∈ K`, as a subgroup of `ℝ`. With `K = E` this is `Γ_E`. -/
noncomputable def valueGroup : AddSubgroup ℝ where
  carrier := {t | ∃ c : K, c ≠ 0 ∧ v (algebraMap K E c) = t}
  add_mem' := by
    rintro _ _ ⟨a, ha, hva⟩ ⟨b, hb, hvb⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [map_mul, AddValuation.map_mul, hva, hvb, WithTop.coe_add]
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, hva⟩
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    rw [map_inv₀]
    exact val_inv_of_coe v hva

variable {v K}

/-- The members of `Γ_K`. -/
theorem mem_valueGroup {t : ℝ} : t ∈ valueGroup v K ↔ ∃ c : K, c ≠ 0 ∧ v (algebraMap K E c) = t :=
  Iff.rfl

/-- The value of a nonzero element of `K` lies in `Γ_K`. -/
theorem val_mem_valueGroup {c : K} (hc : c ≠ 0) :
    ∃ a ∈ valueGroup v K, v (algebraMap K E c) = (a : WithTop ℝ) := by
  obtain ⟨a, ha⟩ := exists_coe_of_ne_zero v ((map_ne_zero (algebraMap K E)).2 hc)
  exact ⟨a, ⟨c, hc, ha⟩, ha⟩

/-- `Γ_K ⊆ Γ_E`. -/
theorem valueGroup_le : valueGroup v K ≤ valueGroup v E := by
  rintro _ ⟨c, hc, hv⟩
  exact ⟨algebraMap K E c, (map_ne_zero _).2 hc, by simpa using hv⟩

end ValueGroup

/-! ### Exercise 3: a value outside `ℚ Γ_K` -/

section Exercise3

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {v : AddValuation E (WithTop ℝ)}


/-- **Exercise 3, the terms** (Volume 9 of the handbook). Let `A ⊆ ℝ` be a subgroup and let `δ ∈ ℝ` with `j δ ∉ A` for each integer `j ≠ 0`. Let the term `f i` have a value `a_i + i δ` with `a_i ∈ A`. Then these values are pairwise distinct, and the value of a nonempty sum of terms is the value of one of them. -/
theorem exists_val_sum_eq (A : AddSubgroup ℝ) {δ : ℝ} (hδ : ∀ j : ℤ, j ≠ 0 → (j : ℝ) * δ ∉ A)
    (f : ℕ → E) (s : Finset ℕ) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, ∃ a ∈ A, v (f i) = ((a + i * δ : ℝ) : WithTop ℝ)) :
    ∃ i ∈ s, v (∑ j ∈ s, f j) = v (f i) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j s hj ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨j, by simp, by simp⟩
    obtain ⟨i, hi, hv⟩ := ih hs' (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hj]
    obtain ⟨a, ha, hva⟩ := hf j (Finset.mem_insert_self _ _)
    obtain ⟨b, hb, hvb⟩ := hf i (Finset.mem_insert_of_mem hi)
    have hne : v (f j) ≠ v (∑ x ∈ s, f x) := by
      rw [hv, hva, hvb]
      intro h
      have h' : a + j * δ = b + i * δ := WithTop.coe_injective h
      have hij : ((j : ℤ) - i) ≠ 0 := by
        intro h0
        have : j = i := by omega
        exact hj (this ▸ hi)
      apply hδ _ hij
      have : (((j : ℤ) - i : ℤ) : ℝ) * δ = b - a := by push_cast; linarith
      rw [this]
      exact A.sub_mem hb ha
    rw [AddValuation.map_add_of_distinct_val v hne]
    rcases min_choice (v (f j)) (v (∑ x ∈ s, f x)) with h | h
    · exact ⟨j, Finset.mem_insert_self _ _, h⟩
    · exact ⟨i, Finset.mem_insert_of_mem hi, h.trans hv⟩

/-- **Exercise 3, the polynomials** (Volume 9 of the handbook). Let the values of the nonzero elements of `K` lie in `A`, let `ν(y) = δ`, and let `j δ ∉ A` for each integer `j ≠ 0`. For a nonzero `P ∈ K[X]` the value of `P(y)` is `a + i δ` with `a ∈ A` and `i ∈ ℕ`. In particular `P(y) ≠ 0`, so `y` is transcendental over `K`. -/
theorem exists_val_aeval (A : AddSubgroup ℝ)
    (hA : ∀ c : K, c ≠ 0 → ∃ a ∈ A, v (algebraMap K E c) = (a : WithTop ℝ))
    {y : E} {δ : ℝ} (hy : v y = δ) (hδ : ∀ j : ℤ, j ≠ 0 → (j : ℝ) * δ ∉ A)
    {P : K[X]} (hP : P ≠ 0) :
    ∃ a ∈ A, ∃ i : ℕ, v (aeval y P) = ((a + i * δ : ℝ) : WithTop ℝ) := by
  have hsum : aeval y P = ∑ i ∈ P.support, algebraMap K E (P.coeff i) * y ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hterm : ∀ i ∈ P.support,
      ∃ a ∈ A, v (algebraMap K E (P.coeff i) * y ^ i) = ((a + i * δ : ℝ) : WithTop ℝ) := by
    intro i hi
    obtain ⟨a, ha, hva⟩ := hA _ (mem_support_iff.1 hi)
    refine ⟨a, ha, ?_⟩
    rw [AddValuation.map_mul, hva, val_pow_of_coe v hy i, ← WithTop.coe_add]
  obtain ⟨i, hi, hv⟩ := exists_val_sum_eq A hδ (fun i => algebraMap K E (P.coeff i) * y ^ i)
    P.support (support_nonempty.2 hP) hterm
  obtain ⟨a, ha, hva⟩ := hterm i hi
  exact ⟨a, ha, i, by rw [hsum, hv, hva]⟩

/-- **Exercise 3, the values of `E`** (Volume 9 of the handbook). Let `E = K(y)`, let the values of the nonzero elements of `K` lie in `A`, let `ν(y) = δ`, and let `j δ ∉ A` for each integer `j ≠ 0`. Then each nonzero `x ∈ E` has a value `a + j δ` with `a ∈ A` and `j ∈ ℤ`. So `Γ_E ⊆ A + ℤ δ`. -/
theorem val_mem_of_adjoin_eq_top (A : AddSubgroup ℝ)
    (hA : ∀ c : K, c ≠ 0 → ∃ a ∈ A, v (algebraMap K E c) = (a : WithTop ℝ))
    {y : E} {δ : ℝ} (hy : v y = δ) (hδ : ∀ j : ℤ, j ≠ 0 → (j : ℝ) * δ ∉ A)
    (hgen : IntermediateField.adjoin K {y} = ⊤) {x : E} (hx : x ≠ 0) :
    ∃ a ∈ A, ∃ j : ℤ, v x = ((a + j * δ : ℝ) : WithTop ℝ) := by
  have hmem : x ∈ IntermediateField.adjoin K {y} := by rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := IntermediateField.mem_adjoin_simple_iff.1 hmem
  have hs0 : aeval y s ≠ 0 := by
    intro h; rw [h, div_zero] at hrs; exact hx hrs
  have hr0 : aeval y r ≠ 0 := by
    intro h; rw [h, zero_div] at hrs; exact hx hrs
  have hs : s ≠ 0 := by rintro rfl; exact hs0 (map_zero _)
  have hr : r ≠ 0 := by rintro rfl; exact hr0 (map_zero _)
  obtain ⟨a, ha, i, hva⟩ := exists_val_aeval A hA hy hδ hr
  obtain ⟨b, hb, i', hvb⟩ := exists_val_aeval A hA hy hδ hs
  obtain ⟨t, ht⟩ := exists_coe_of_ne_zero v hx
  have hmul : x * aeval y s = aeval y r := by rw [hrs, div_mul_cancel₀ _ hs0]
  have h := congrArg v hmul
  rw [AddValuation.map_mul, ht, hva, hvb, ← WithTop.coe_add] at h
  have h' : t + (b + i' * δ) = a + i * δ := WithTop.coe_injective h
  refine ⟨a - b, A.sub_mem ha hb, (i : ℤ) - i', ?_⟩
  rw [ht]
  congr 1
  push_cast
  linarith

/-- **Exercise 3, the sum is direct** (Volume 9 of the handbook). If `j δ ∉ A` for each integer `j ≠ 0`, then `a + j δ = a' + j' δ` with `a, a' ∈ A` gives `j = j'` and `a = a'`. So `A + ℤ δ = A ⊕ ℤ δ`. -/
theorem eq_of_add_mul_eq (A : AddSubgroup ℝ) {δ : ℝ} (hδ : ∀ j : ℤ, j ≠ 0 → (j : ℝ) * δ ∉ A)
    {a a' : ℝ} (ha : a ∈ A) (ha' : a' ∈ A) {j j' : ℤ} (h : a + j * δ = a' + j' * δ) :
    j = j' ∧ a = a' := by
  by_cases hj : j - j' = 0
  · have hjj : j = j' := by omega
    subst hjj
    exact ⟨rfl, by linarith⟩
  · exfalso
    apply hδ _ hj
    have : (((j - j' : ℤ)) : ℝ) * δ = a' - a := by push_cast; linarith
    rw [this]
    exact A.sub_mem ha' ha

/-- **Exercise 3, no `p`-divisibility** (Volume 9 of the handbook). Let `E = K(y)`, let the values of the nonzero elements of `K` lie in `A`, let `ν(y) = δ`, and let `j δ ∉ A` for each integer `j ≠ 0`. Then for `p ≥ 2` no element `x ∈ E` has `p ν(x) = ν(y)`. So `Γ_E` is not `p`-divisible. -/
theorem not_pDivisible_of_adjoin_eq_top (A : AddSubgroup ℝ)
    (hA : ∀ c : K, c ≠ 0 → ∃ a ∈ A, v (algebraMap K E c) = (a : WithTop ℝ))
    {y : E} {δ : ℝ} (hy : v y = δ) (hδ : ∀ j : ℤ, j ≠ 0 → (j : ℝ) * δ ∉ A)
    (hgen : IntermediateField.adjoin K {y} = ⊤) {p : ℕ} (hp : 2 ≤ p) :
    ¬ ∃ x : E, ∃ t : ℝ, v x = t ∧ (p : ℝ) * t = δ := by
  rintro ⟨x, t, hx, hpt⟩
  have hx0 : x ≠ 0 := ne_zero_of_coe v hx
  obtain ⟨a, ha, j, hva⟩ := val_mem_of_adjoin_eq_top A hA hy hδ hgen hx0
  have ht : t = a + j * δ := WithTop.coe_injective (hx.symm.trans hva)
  have h1 : (1 : ℤ) - p * j ≠ 0 := by
    intro h
    have h' : (p : ℤ) * j = 1 := by omega
    have := Int.eq_one_of_mul_eq_one_right (by positivity) h'
    omega
  apply hδ _ h1
  have : (((1 : ℤ) - p * j : ℤ) : ℝ) * δ = (p : ℤ) • a := by
    rw [zsmul_eq_mul]; push_cast; rw [ht] at hpt; linarith
  rw [this]
  exact A.zsmul_mem ha _

end Exercise3

/-! ### Theorem 11.54.2, part 1: the rational rank -/

section Part1

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {v : AddValuation E (WithTop ℝ)}

/-- A real `δ` with `j δ ∈ A` for an integer `j ≠ 0` lies in `ℚ A`. -/
theorem mem_span_of_zsmul_mem (A : AddSubgroup ℝ) {δ : ℝ} {j : ℤ} (hj : j ≠ 0)
    (h : (j : ℝ) * δ ∈ A) : δ ∈ span ℚ (A : Set ℝ) := by
  have h1 : (j : ℝ) * δ ∈ span ℚ (A : Set ℝ) := subset_span h
  have h2 := smul_mem (span ℚ (A : Set ℝ)) ((j : ℚ)⁻¹) h1
  have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.2 hj
  have : ((j : ℚ)⁻¹ • ((j : ℝ) * δ)) = δ := by
    rw [Rat.smul_def]; push_cast; field_simp
  rwa [this] at h2

/-- **Theorem 11.54.2, part 1, the key step** (Volume 9 of the handbook). Let `E = K(y)` with `ν(y) = δ`. If some `x ∈ E` has `p ν(x) = δ` for a `p ≥ 2`, in particular if `Γ_E` is `p`-divisible, then `δ ∈ ℚ Γ_K`. This is Exercise 3 read backwards. -/
theorem mem_span_of_pDivisible {y : E} {δ : ℝ} (hy : v y = δ)
    (hgen : IntermediateField.adjoin K {y} = ⊤) {p : ℕ} (hp : 2 ≤ p)
    (hdiv : ∃ x : E, ∃ t : ℝ, v x = t ∧ (p : ℝ) * t = δ) :
    δ ∈ span ℚ (valueGroup v K : Set ℝ) := by
  by_contra h
  refine not_pDivisible_of_adjoin_eq_top (valueGroup v K) (fun c hc => val_mem_valueGroup hc) hy
    ?_ hgen hp hdiv
  intro j hj hjδ
  exact h (mem_span_of_zsmul_mem _ hj hjδ)

/-- **Theorem 11.54.2, part 1, the dimension count** (Volume 9 of the handbook). Let `S` be a finite dimensional space over `ℚ` with `dim S ≤ m`, let `Q' ≤ S` have the dimension `m - 1`, and let `δ ∈ S` with `δ ∉ Q'`. Then `dim S = m`, because `Q' ⊕ ℚ δ ≤ S`. -/
theorem finrank_eq_of_codim_one (S : Submodule ℚ ℝ) [FiniteDimensional ℚ S] {Q' : Submodule ℚ ℝ}
    (hQ'S : Q' ≤ S) {m : ℕ} (hQ' : finrank ℚ Q' + 1 = m) {δ : ℝ} (hδ : δ ∉ Q') (hδS : δ ∈ S)
    (hS : finrank ℚ S ≤ m) : finrank ℚ S = m := by
  have hδ0 : δ ≠ 0 := by rintro rfl; exact hδ Q'.zero_mem
  haveI : FiniteDimensional ℚ Q' := Submodule.finiteDimensional_of_le hQ'S
  have hinf : Q' ⊓ span ℚ {δ} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxQ, hxδ⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hxδ
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hδ
      have := Q'.smul_mem c⁻¹ hxQ
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q' (span ℚ {δ})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hδ0] at hsum
  have hle : Q' ⊔ span ℚ {δ} ≤ S := sup_le hQ'S ((span_singleton_le_iff_mem _ _).2 hδS)
  have hmono : finrank ℚ ↥(Q' ⊔ span ℚ {δ}) ≤ finrank ℚ S :=
    Submodule.finrank_mono hle
  omega

/-- **Theorem 11.54.2, part 1** (Volume 9 of the handbook). Let `E = K(y)` with `ν(y) = δ`, let some `x ∈ E` have `p ν(x) = δ` with `p ≥ 2` (this holds if `Γ_E` is `p`-divisible), and let `Q' ⊆ ℚ Γ_K` be a subspace of dimension `m - 1` with `δ ∉ Q'`. Assume the Abhyankar inequality `rr Γ_K ≤ m` (Volume 3, Theorem 2.1.5), given here as the hypothesis `hAbh`. Then `rr Γ_K = m`, and `δ ∈ ℚ Γ_K`. -/
theorem theorem2_part1 {y : E} {δ : ℝ} (hy : v y = δ) (hgen : IntermediateField.adjoin K {y} = ⊤)
    {p : ℕ} (hp : 2 ≤ p) (hdiv : ∃ x : E, ∃ t : ℝ, v x = t ∧ (p : ℝ) * t = δ)
    {Q' : Submodule ℚ ℝ} (hQ'K : Q' ≤ span ℚ (valueGroup v K : Set ℝ)) {m : ℕ}
    (hQ' : finrank ℚ Q' + 1 = m) (hδ : δ ∉ Q')
    [FiniteDimensional ℚ (span ℚ (valueGroup v K : Set ℝ))]
    (hAbh : finrank ℚ (span ℚ (valueGroup v K : Set ℝ)) ≤ m) :
    finrank ℚ (span ℚ (valueGroup v K : Set ℝ)) = m ∧ δ ∈ span ℚ (valueGroup v K : Set ℝ) := by
  have hδK := mem_span_of_pDivisible hy hgen hp hdiv
  exact ⟨finrank_eq_of_codim_one _ hQ'K hQ' hδ hδK hAbh, hδK⟩

end Part1

/-! ### Theorem 11.54.2, part 2: an infinite torsion quotient -/

section Part2

/-- **Theorem 11.54.2, part 2, torsion** (Volume 9 of the handbook). If `x ∈ ℚ A` for a subgroup `A ⊆ ℝ`, then `n x ∈ A` for some integer `n ≥ 1`. -/
theorem exists_nsmul_mem_of_mem_span (A : AddSubgroup ℝ) {x : ℝ} (hx : x ∈ span ℚ (A : Set ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * x ∈ A := by
  have hnat : ∀ (k : ℕ) {a : ℝ}, a ∈ A → (k : ℝ) * a ∈ A := by
    intro k a ha
    rw [← nsmul_eq_mul]
    exact A.nsmul_mem ha k
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨1, one_pos, by simpa using h⟩
  | zero => exact ⟨1, one_pos, by simpa using A.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨n', hn', hny⟩ := hy
    refine ⟨n * n', Nat.mul_pos hn hn', ?_⟩
    have : ((n * n' : ℕ) : ℝ) * (x + y) = (n' : ℝ) * ((n : ℝ) * x) + (n : ℝ) * ((n' : ℝ) * y) := by
      push_cast; ring
    rw [this]
    exact A.add_mem (hnat _ hnx) (hnat _ hny)
  | smul q x _ hx =>
    obtain ⟨n, hn, hnx⟩ := hx
    refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, ?_⟩
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    have : ((q.den * n : ℕ) : ℝ) * (q • x) = (q.num : ℤ) • ((n : ℝ) * x) := by
      rw [Rat.smul_def, zsmul_eq_mul, Rat.cast_def]
      push_cast
      field_simp
    rw [this]
    exact A.zsmul_mem hnx _

/-- **Theorem 11.54.2, part 2, the quotient is infinite** (Volume 9 of the handbook). Let `A ≤ B ≤ ℝ`, let `A` have a basis over `ℤ` with `m ≥ 1` elements (Volume 3, Corollary 2.2.4, given as the hypothesis `bA`), and let `B` be `p`-divisible with `p ≥ 2`. Then `B / A` is infinite. If it were finite of order `N`, then `N B ⊆ A`, and the coordinate of `N a₀` at a basis element `a₀` would be divisible by each power of `p`. -/
theorem infinite_quotient_of_pDivisible (A B : AddSubgroup ℝ) (hAB : A ≤ B) {m : ℕ} (hm : 1 ≤ m)
    (bA : Basis (Fin m) ℤ A) {p : ℕ} (hp : 2 ≤ p) (hdiv : T7FreeRank.IsDivisibleBy B p) :
    Infinite (B ⧸ A.addSubgroupOf B) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  set H := A.addSubgroupOf B
  have hN : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  set N := H.index
  have hNmem : ∀ x : B, (N : ℝ) * (x : ℝ) ∈ A := by
    intro x
    have h := AddSubgroup.nsmul_index_mem H x
    rw [AddSubgroup.mem_addSubgroupOf] at h
    simpa [nsmul_eq_mul] using h
  have hiter : ∀ k : ℕ, ∀ x : B, ∃ y : B, ((p ^ k : ℕ) : ℤ) • y = x := by
    intro k
    induction k with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := hdiv y
      refine ⟨z, ?_⟩
      rw [← hy, ← hz, smul_smul]
      congr 1
      push_cast
      ring
  set i₀ : Fin m := ⟨0, hm⟩
  set a₀ : A := bA i₀
  set x₀ : B := ⟨a₀, hAB a₀.2⟩
  have hdvd : ∀ k : ℕ, ((p ^ k : ℕ) : ℤ) ∣ (N : ℤ) := by
    intro k
    obtain ⟨y, hy⟩ := hiter k x₀
    set z : A := ⟨(N : ℝ) * (y : ℝ), hNmem y⟩
    have hz : (N : ℤ) • a₀ = ((p ^ k : ℕ) : ℤ) • z := by
      apply Subtype.ext
      have hy' : ((p ^ k : ℕ) : ℝ) * (y : ℝ) = (a₀ : ℝ) := by
        have := congrArg (fun w : B => (w : ℝ)) hy
        simpa [zsmul_eq_mul, x₀] using this
      simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, z]
      rw [← hy']
      push_cast
      ring
    have hc := congrArg (fun w => bA.repr w i₀) hz
    simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, a₀, Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at hc
    exact ⟨_, hc⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have h1 := hdvd N
  rw [Int.natCast_dvd_natCast] at h1
  have h2 := Nat.le_of_dvd hNpos h1
  have h3 : N < p ^ N := Nat.lt_pow_self (by omega)
  omega

/-- **Theorem 11.54.2, part 2** (Volume 9 of the handbook). Let `A = Γ_K ≤ B = Γ_E` be subgroups of `ℝ` with `rr A = rr B = m ≥ 1` (part 1 and the Setting), let `A` have a basis over `ℤ` with `m` elements (Volume 3, Corollary 2.2.4, a hypothesis), and let `B` be `p`-divisible with `p ≥ 2`. Then `ℚ A = ℚ B`, each element of `B` has a multiple `n x ∈ A` with `n ≥ 1`, and `B / A` is infinite. -/
theorem theorem2_part2 (A B : AddSubgroup ℝ) (hAB : A ≤ B) {m : ℕ} (hm : 1 ≤ m)
    [FiniteDimensional ℚ (span ℚ (B : Set ℝ))] (hB : finrank ℚ (span ℚ (B : Set ℝ)) = m)
    (hA : finrank ℚ (span ℚ (A : Set ℝ)) = m) (bA : Basis (Fin m) ℤ A) {p : ℕ} (hp : 2 ≤ p)
    (hdiv : T7FreeRank.IsDivisibleBy B p) :
    span ℚ (A : Set ℝ) = span ℚ (B : Set ℝ) ∧ (∀ x ∈ B, ∃ n : ℕ, 0 < n ∧ (n : ℝ) * x ∈ A) ∧
      Infinite (B ⧸ A.addSubgroupOf B) := by
  have hspan : span ℚ (A : Set ℝ) = span ℚ (B : Set ℝ) :=
    Submodule.eq_of_le_of_finrank_eq (span_mono hAB) (by rw [hA, hB])
  refine ⟨hspan, fun x hx => ?_, infinite_quotient_of_pDivisible A B hAB hm bA hp hdiv⟩
  exact exists_nsmul_mem_of_mem_span A (hspan ▸ subset_span hx)

end Part2

/-! ### Theorem 11.54.2, parts 1 and 2, for valuations -/

section Theorem2

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {v : AddValuation E (WithTop ℝ)}

/-- **Theorem 11.54.2, parts 1 and 2** (Volume 9 of the handbook). Let `E = K(y)` with `ν(y) = δ`, let `Γ_E` be `p`-divisible with `p ≥ 2`, and let `Q' ⊆ ℚ Γ_K` be a subspace of dimension `m - 1 ≥ 0` with `δ ∉ Q'`. The inputs of the handbook that are not in Lean enter as hypotheses: the Abhyankar inequality `rr Γ_K ≤ m` (`hAbh`), the Setting `rr Γ_E = m` (`hE`), and a basis of `Γ_K` over `ℤ` with `m` elements (`bK`, Volume 3, Corollary 2.2.4). Then `rr Γ_K = m`, `ℚ Γ_K = ℚ Γ_E`, `ν(y) ∈ ℚ Γ_K`, and `Γ_E / Γ_K` is an infinite torsion group. -/
theorem abhyankar_subfield_codim_one {y : E} {δ : ℝ} (hy : v y = δ)
    (hgen : IntermediateField.adjoin K {y} = ⊤) {p : ℕ} (hp : 2 ≤ p)
    (hdiv : T7FreeRank.IsDivisibleBy (valueGroup v E) p)
    {Q' : Submodule ℚ ℝ} (hQ'K : Q' ≤ span ℚ (valueGroup v K : Set ℝ)) {m : ℕ} (hm : 1 ≤ m)
    (hQ' : finrank ℚ Q' + 1 = m) (hδ : δ ∉ Q')
    [FiniteDimensional ℚ (span ℚ (valueGroup v K : Set ℝ))]
    (hAbh : finrank ℚ (span ℚ (valueGroup v K : Set ℝ)) ≤ m)
    [FiniteDimensional ℚ (span ℚ (valueGroup v E : Set ℝ))]
    (hE : finrank ℚ (span ℚ (valueGroup v E : Set ℝ)) = m) (bK : Basis (Fin m) ℤ (valueGroup v K)) :
    finrank ℚ (span ℚ (valueGroup v K : Set ℝ)) = m ∧ δ ∈ span ℚ (valueGroup v K : Set ℝ) ∧
      span ℚ (valueGroup v K : Set ℝ) = span ℚ (valueGroup v E : Set ℝ) ∧
      (∀ x ∈ valueGroup v E, ∃ n : ℕ, 0 < n ∧ (n : ℝ) * x ∈ valueGroup v K) ∧
      Infinite (valueGroup v E ⧸ (valueGroup v K).addSubgroupOf (valueGroup v E)) := by
  have hy0 : y ≠ 0 := ne_zero_of_coe v hy
  have hδE : δ ∈ valueGroup v E := ⟨y, hy0, by simpa using hy⟩
  obtain ⟨⟨x, hxE⟩, hx⟩ := hdiv ⟨δ, hδE⟩
  obtain ⟨c, hc, hvc⟩ := hxE
  have hpx : (p : ℝ) * x = δ := by
    have := congrArg Subtype.val hx
    simpa [zsmul_eq_mul] using this
  have hdiv' : ∃ x : E, ∃ t : ℝ, v x = t ∧ (p : ℝ) * t = δ := ⟨c, x, by simpa using hvc, hpx⟩
  obtain ⟨h1, h2⟩ := theorem2_part1 hy hgen hp hdiv' hQ'K hQ' hδ hAbh
  obtain ⟨h3, h4, h5⟩ := theorem2_part2 _ _ valueGroup_le hm hE h1 bK hp hdiv
  exact ⟨h1, h2, h3, h4, h5⟩

end Theorem2

end T7AbhyankarSubfield

end Singularity
