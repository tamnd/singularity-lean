/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Rulings.Hermitian
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The least terms of the generators `U + Φ^p V` (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes the bookkeeping of the least values in the subsection "The least terms of the generators `U + Φ^p V`" of Section 11.61 of Volume 9 of the handbook: Theorem 11.61.6, Corollary 11.61.7, Example 11.61.8 and Exercise 5.

## Main results

* `weight`, `tieLine`, `sub_mem_tieLine`, `smul_mem_tieLine_iff` (Theorem 11.61.6, part 1): the tie line `ℓ = {n ∈ ℤ^2 : n₁ γ₂ + n₂ γ₃ ∈ Q₁}` for a `ℚ`-subspace `Q₁`. Two exponents `s, s'` with `ν(a_s) + s·γ = ν(a_{s'}) + s'·γ` and `ν(a_s), ν(a_{s'}) ∈ Q₁` differ by a vector of `ℓ`, and `m n ∈ ℓ ↔ n ∈ ℓ` for `m ≠ 0`.
* `prepValue`, `leastSet`, `prepValue_none`, `leastSet_subset` (Theorem 11.61.6, part 2): with the values `V(pM) = p ν(h) + ν(u^{κ_G}) + w(pM)` and `V(pM + ps) = p ν(h) + ν(u^{κ_V}) + w(pM) + p ν(a_s z^s)` of the proof, the set `T` of the exponents of least value lies in `{pM} ∪ (pM + p S_min)`, and `V(pM) = V(pM + ps) + δ - p μ` for `s ∈ S_min`.
* `leastSet_subsingleton` (Theorem 11.61.6, part 3): if `S_min = {s*}` and `s* ∉ ℓ` or `p μ ≠ δ`, then `T` has at most one element. The input from Theorem 11.53.5, part 1, is a hypothesis.
* `dvd_of_not_forall_dvd`, `frobenius_sum_zpow`, `derivation_bPhi` (Theorem 11.61.6, parts 1 and 4): `p ∣ n` when `p ∣ n r₀ᵢ` for all `i` and `r₀` is not in `p ℤ^m`, the identity `(∑ eᵢ x^{mᵢ})^p = ∑ eᵢ^p x^{p mᵢ}` that gives `P = Q^p`, and `D(U + Φ^p V) = D U + Φ^p D V`.
* `b5_value_lt`, `phi2_pow`, `not_mem_span_of_fst_ne_zero`, `not_mem_span_of_snd_ne_zero`, `b5_lines` (Corollary 11.61.7): for `γ₂ > γ₃` the exponent `(0, p)` of `Φ₂ = x₃(x₂^(p - 1) + x₃^(p - 1))` has the least value `μ = p γ₃`, `Φ₂^p = x₃^p x₂^(p(p - 1)) + x₃^(p^2)`, and `(0, p)` does not lie on the lines `ℚ(p - 1, 1)` and `ℚ(1, -1)`.
* `gamma_ne_of_linearIndependent`, `b3_least`, `b3_lines` (Example 11.61.8) and `exercise5` (Exercise 5).

## What is not proved

Theorem 11.53.5 is not in Lean. So the module does not prove that the step for `U + Φ^p V` is unobstructed or that a good ring exists. Part 1 of Theorem 11.53.5 (the difference of two elements of `T` lies in `ℤ r_z ⊆ ℓ`) is a hypothesis of `leastSet_subsingleton`, and the values `V(e)` of the exponents are given by the formula of the proof, as the function `prepValue`. The standard preparations, the parameters `u`, the modules `J_{D_F}(g) = u^{κ_g} R_F` from Lemma 11.53.4, the residues `ω_G`, `ω_V` and the leading vector `Λ(f)` are not in Lean. Problem 11.61.9 is open.
-/

namespace Singularity

namespace T7Rulings

/-! ### Theorem 11.61.6, part 1: the tie line -/

section TieLine

variable {Γ : Type*} [AddCommGroup Γ]

/-- The **weight** `n ↦ n₁ γ₂ + n₂ γ₃` of an exponent `n ∈ ℤ^2`. The value of `z^n = x₂^{n₁} x₃^{n₂}` is `weight γ₂ γ₃ n`. -/
def weight (γ₂ γ₃ : Γ) : ℤ × ℤ →+ Γ :=
  (zmultiplesHom Γ γ₂).comp (AddMonoidHom.fst ℤ ℤ) + (zmultiplesHom Γ γ₃).comp (AddMonoidHom.snd ℤ ℤ)

/-- The formula `weight γ₂ γ₃ n = n₁ γ₂ + n₂ γ₃`. -/
theorem weight_apply (γ₂ γ₃ : Γ) (n : ℤ × ℤ) : weight γ₂ γ₃ n = n.1 • γ₂ + n.2 • γ₃ := rfl

/-- The **tie line** `ℓ = {n ∈ ℤ^2 : n₁ γ₂ + n₂ γ₃ ∈ Q₁}` of the setting of Section 11.53, for the `ℚ`-subspace `Q₁` of the value group. -/
def tieLine [Module ℚ Γ] (Q : Submodule ℚ Γ) (γ₂ γ₃ : Γ) : AddSubgroup (ℤ × ℤ) :=
  Q.toAddSubgroup.comap (weight γ₂ γ₃)

/-- An exponent `n` is on the tie line if and only if `n₁ γ₂ + n₂ γ₃ ∈ Q₁`. -/
theorem mem_tieLine [Module ℚ Γ] {Q : Submodule ℚ Γ} {γ₂ γ₃ : Γ} {n : ℤ × ℤ} :
    n ∈ tieLine Q γ₂ γ₃ ↔ n.1 • γ₂ + n.2 • γ₃ ∈ Q :=
  Iff.rfl

/-- **Theorem 11.61.6, part 1, the ties.** If `ν(a_s) + w(s) = ν(a_{s'}) + w(s')` and `ν(a_s), ν(a_{s'}) ∈ Q₁`, then `s - s' ∈ ℓ`. So two elements of `S_min` differ by a vector of `ℓ`. -/
theorem sub_mem_tieLine [Module ℚ Γ] {Q : Submodule ℚ Γ} {γ₂ γ₃ a a' : Γ} (ha : a ∈ Q) (ha' : a' ∈ Q)
    {s s' : ℤ × ℤ} (h : a + weight γ₂ γ₃ s = a' + weight γ₂ γ₃ s') :
    s - s' ∈ tieLine Q γ₂ γ₃ := by
  show weight γ₂ γ₃ (s - s') ∈ Q
  have : weight γ₂ γ₃ (s - s') = a' - a := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm]
    exact h
  rw [this]
  exact Q.sub_mem ha' ha

/-- **The tie line is saturated.** For `m ≠ 0`, `m n ∈ ℓ` if and only if `n ∈ ℓ`. -/
theorem smul_mem_tieLine_iff [Module ℚ Γ] {Q : Submodule ℚ Γ} {γ₂ γ₃ : Γ} {m : ℤ} (hm : m ≠ 0) {n : ℤ × ℤ} :
    m • n ∈ tieLine Q γ₂ γ₃ ↔ n ∈ tieLine Q γ₂ γ₃ := by
  show weight γ₂ γ₃ (m • n) ∈ Q ↔ weight γ₂ γ₃ n ∈ Q
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Submodule.smul_mem_iff Q (Int.cast_ne_zero.mpr hm)]

end TieLine

/-! ### Theorem 11.61.6, parts 2 and 3: the set `T` -/

section LeastSet

variable {Γ : Type*} [AddCommGroup Γ] {ι : Type*}

/-- The **values of the exponents** of a standard preparation `f = h^p z^{pM} b_Φ`, as in the proof of Theorem 11.61.6, part 2. The exponent `none` is `pM`, of value `base + κ_G`, and the exponent `some s` is `pM + ps`, of value `base + κ_V + p c_s`. Here `base = p ν(h) + w(pM)`, `κ_G = ν(u^{κ_G})`, `κ_V = ν(u^{κ_V})` and `c_s = ν(a_s z^s)`. -/
def prepValue (p : ℕ) (base κG κV : Γ) (c : ι → Γ) : Option ι → Γ
  | none => base + κG
  | some s => base + κV + p • c s

/-- The **set of the elements of least value** of `X` for the value `V`: the set `T` of Theorem 11.53.5. -/
def leastSet [LinearOrder Γ] {α : Type*} (V : α → Γ) (X : Set α) : Set α :=
  {e | e ∈ X ∧ ∀ e' ∈ X, V e ≤ V e'}

/-- **Theorem 11.61.6, part 2, the value of `pM`.** For `s ∈ S_min`, `V(pM) = V(pM + ps) + δ - p μ` with `δ = κ_G - κ_V`. -/
theorem prepValue_none (p : ℕ) (base κG κV : Γ) (c : ι → Γ) {s : ι} {μ : Γ} (hs : c s = μ) :
    prepValue p base κG κV c none = prepValue p base κG κV c (some s) + (κG - κV) - p • μ := by
  simp only [prepValue, hs]
  abel

/-- **Theorem 11.61.6, part 2, the set `T`.** Let `μ` be the least value of the `c_s` on `S'`, taken at `s₀`. Then each element of `T` is `pM` or `pM + ps` with `s ∈ S_min`, that is `c_s = μ`. -/
theorem leastSet_subset [LinearOrder Γ] [IsOrderedAddMonoid Γ] {p : ℕ} (hp : p ≠ 0) {base κG κV : Γ} {c : ι → Γ} {S' : Set ι} {μ : Γ}
    (hμ : ∀ s ∈ S', μ ≤ c s) {s₀ : ι} (hs₀ : s₀ ∈ S') (hc₀ : c s₀ = μ) {e : Option ι}
    (he : e ∈ leastSet (prepValue p base κG κV c) (insert none (some '' S'))) :
    e = none ∨ ∃ s ∈ S', c s = μ ∧ e = some s := by
  rcases e with _ | s
  · exact Or.inl rfl
  · right
    obtain ⟨hX, hmin⟩ := he
    have hs : s ∈ S' := by
      rcases hX with h | ⟨t, ht, hts⟩
      · exact absurd h (Option.some_ne_none s)
      · rwa [← Option.some.inj hts]
    have h0 : base + κV + p • c s ≤ base + κV + p • c s₀ := hmin (some s₀) (Or.inr ⟨s₀, hs₀, rfl⟩)
    have h1 : p • c s ≤ p • μ := by
      rw [← hc₀]
      exact le_of_add_le_add_left h0
    exact ⟨s, hs, le_antisymm ((nsmul_right_strictMono hp).le_iff_le.mp h1) (hμ s hs), rfl⟩

/-- **Theorem 11.61.6, part 3, the bookkeeping.** Let `S_min = {s₀}`, so `c_s = μ` only for `s = s₀`. The hypothesis `h11535` is Theorem 11.53.5, part 1: if `pM` and `pM + p s₀` both lie in `T`, then their difference `p s₀` lies in `ℓ`. If `s₀ ∉ ℓ` or `p μ ≠ δ = κ_G - κ_V`, then `T` has at most one element. -/
theorem leastSet_subsingleton [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ] {p : ℕ} (hp : p ≠ 0) {base κG κV : Γ}
    {c : ℤ × ℤ → Γ} {S' : Set (ℤ × ℤ)} {μ : Γ} (hμ : ∀ s ∈ S', μ ≤ c s) {s₀ : ℤ × ℤ}
    (hs₀ : s₀ ∈ S') (hc₀ : c s₀ = μ) (huniq : ∀ s ∈ S', c s = μ → s = s₀)
    {Q : Submodule ℚ Γ} {γ₂ γ₃ : Γ}
    (h11535 : none ∈ leastSet (prepValue p base κG κV c) (insert none (some '' S')) →
      some s₀ ∈ leastSet (prepValue p base κG κV c) (insert none (some '' S')) →
      (p : ℤ) • s₀ ∈ tieLine Q γ₂ γ₃)
    (hcase : s₀ ∉ tieLine Q γ₂ γ₃ ∨ p • μ ≠ κG - κV) :
    (leastSet (prepValue p base κG κV c) (insert none (some '' S'))).Subsingleton := by
  set T := leastSet (prepValue p base κG κV c) (insert none (some '' S'))
  have hT : ∀ e ∈ T, e = none ∨ e = some s₀ := fun e he => by
    rcases leastSet_subset hp hμ hs₀ hc₀ he with h | ⟨s, hs, hcs, rfl⟩
    · exact Or.inl h
    · exact Or.inr (by rw [huniq s hs hcs])
  have both : none ∈ T → some s₀ ∈ T → False := by
    intro h0 h1
    have v1 : base + κG ≤ base + κV + p • c s₀ := h0.2 _ h1.1
    have v2 : base + κV + p • c s₀ ≤ base + κG := h1.2 _ h0.1
    have heq : base + (p • c s₀ + κV) = base + κG := by
      rw [le_antisymm v1 v2]
      abel
    rcases hcase with h | h
    · exact h ((smul_mem_tieLine_iff (by exact_mod_cast hp)).mp (h11535 h0 h1))
    · exact h (by rw [← hc₀]; exact eq_sub_of_add_eq (add_left_cancel heq))
  intro e he e' he'
  rcases hT e he with rfl | rfl <;> rcases hT e' he' with rfl | rfl
  · rfl
  · exact (both he he').elim
  · exact (both he' he).elim
  · rfl

end LeastSet

/-! ### Theorem 11.61.6, parts 1 and 4: the algebra -/

section PartFour

/-- **Theorem 11.61.6, part 4, the divisibility.** Let `r₀ ∈ ℤ^m` not lie in `p ℤ^m`, as a primitive vector. If `p ∣ n r₀ᵢ` for each `i`, then `p ∣ n`. With `c_e - c_{e'} = (n_e - n_{e'}) r₀ ∈ p ℤ^4` this gives `p ∣ n_e - n_{e'}`. -/
theorem dvd_of_not_forall_dvd {p : ℕ} (hp : p.Prime) {ι : Type*} {r₀ : ι → ℤ}
    (hr : ¬ ∀ i, (p : ℤ) ∣ r₀ i) {n : ℤ} (h : ∀ i, (p : ℤ) ∣ n * r₀ i) : (p : ℤ) ∣ n := by
  by_contra hn
  exact hr fun i => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (h i)).resolve_left hn

/-- **Theorem 11.61.6, part 4, the Frobenius identity.** In characteristic `p`, `(∑ eᵢ x^{mᵢ})^p = ∑ eᵢ^p x^{p mᵢ}` for a Laurent polynomial. So `P(X) = ∑ ε̄_s^p X^{n_e}` with `p ∣ n_e` is `Q^p` for `Q = ∑ ε̄_s X^{n_e/p}`. -/
theorem frobenius_sum_zpow {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*}
    (s : Finset ι) (e : ι → K) (m : ι → ℤ) (x : K) :
    (∑ i ∈ s, e i * x ^ m i) ^ p = ∑ i ∈ s, e i ^ p * x ^ ((p : ℤ) * m i) := by
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_comm (p : ℤ), zpow_mul, zpow_natCast]

/-- **Theorem 11.61.6, part 1, the form `d b_Φ`.** For each derivation `D` in characteristic `p`, `D(U + Φ^p V) = D U + Φ^p D V`. -/
theorem derivation_bPhi {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ}
    [CharP A p] (D : Derivation R A A) (U V Φ : A) :
    D (U + Φ ^ p * V) = D U + Φ ^ p * D V := by
  rw [map_add, D.leibniz, derivation_pow_char, smul_zero, add_zero, smul_eq_mul]

end PartFour

/-! ### Corollary 11.61.7 and Example 11.61.8 -/

section Examples

/-- **Corollary 11.61.7, part 1, the values.** If `γ₃ < γ₂` and `p ≥ 2`, then the term `x₃^p` of `Φ₂ = x₃ x₂^(p - 1) + x₃^p` has a smaller value than `x₂^(p - 1) x₃`: `p γ₃ < (p - 1) γ₂ + γ₃`. So `S_min = {(0, p)}` and `μ = p γ₃`. -/
theorem b5_value_lt {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {γ₂ γ₃ : Γ} (h : γ₃ < γ₂) {p : ℕ} (hp : 2 ≤ p) : p • γ₃ < (p - 1) • γ₂ + 1 • γ₃ := by
  have : p • γ₃ = (p - 1) • γ₃ + 1 • γ₃ := by rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
  rw [this]
  exact add_lt_add_left (nsmul_lt_nsmul_right (by omega) h) _

/-- **The support of `Φ₂^p`.** In characteristic `p`, `(x₃ (x₂^(p - 1) + x₃^(p - 1)))^p = x₃^p x₂^(p (p - 1)) + x₃^(p^2)`. -/
theorem phi2_pow {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p] (x₂ x₃ : A) :
    (x₃ * (x₂ ^ (p - 1) + x₃ ^ (p - 1))) ^ p = x₃ ^ p * x₂ ^ (p * (p - 1)) + x₃ ^ (p ^ 2) := by
  have hp1 := hp.out.one_le
  have e : p + (p - 1) * p = p ^ 2 := by
    zify [hp1]
    ring
  rw [mul_pow, add_pow_char, ← pow_mul, ← pow_mul, mul_add, mul_comm (p - 1) p, ← pow_add,
    mul_comm p (p - 1), e]

/-- **A point `(0, q)` off a line.** If `d₁ ≠ 0` and `q ≠ 0`, then `(0, q) ∉ ℚ d`. -/
theorem not_mem_span_of_fst_ne_zero {d : ℚ × ℚ} (hd : d.1 ≠ 0) {q : ℚ} (hq : q ≠ 0) :
    ((0 : ℚ), q) ∉ Submodule.span ℚ {d} := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have h1 : a * d.1 = 0 := congrArg Prod.fst ha
  have h2 : a * d.2 = q := congrArg Prod.snd ha
  rcases mul_eq_zero.mp h1 with h | h
  · rw [h, zero_mul] at h2
    exact hq h2.symm
  · exact hd h

/-- **A point `(q, 0)` off a line.** If `d₂ ≠ 0` and `q ≠ 0`, then `(q, 0) ∉ ℚ d`. -/
theorem not_mem_span_of_snd_ne_zero {d : ℚ × ℚ} (hd : d.2 ≠ 0) {q : ℚ} (hq : q ≠ 0) :
    (q, (0 : ℚ)) ∉ Submodule.span ℚ {d} := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have h1 : a * d.1 = q := congrArg Prod.fst ha
  have h2 : a * d.2 = 0 := congrArg Prod.snd ha
  rcases mul_eq_zero.mp h2 with h | h
  · rw [h, zero_mul] at h1
    exact hq h1.symm
  · exact hd h

/-- **Corollary 11.61.7, part 2, the lines.** For `p ≥ 2`, the vector `(0, p)` does not lie on `ℚ(p - 1, 1)` or on `ℚ(1, -1)`, and it lies on `ℚ(0, 1)`. -/
theorem b5_lines {p : ℕ} (hp : 2 ≤ p) :
    ((0 : ℚ), (p : ℚ)) ∉ Submodule.span ℚ {((p : ℚ) - 1, (1 : ℚ))} ∧
      ((0 : ℚ), (p : ℚ)) ∉ Submodule.span ℚ {((1 : ℚ), (-1 : ℚ))} ∧
      ((0 : ℚ), (p : ℚ)) ∈ Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} := by
  have hp' : (p : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    intro h
    rw [h] at this
    norm_num at this
  refine ⟨not_mem_span_of_fst_ne_zero ?_ hp', not_mem_span_of_fst_ne_zero one_ne_zero hp', ?_⟩
  · show (p : ℚ) - 1 ≠ 0
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    intro h
    linarith
  · rw [Submodule.mem_span_singleton]
    exact ⟨p, by simp⟩

/-- **Example 11.61.8, `γ₂ ≠ γ₃`.** If `γ₁, γ₂, γ₃` are linearly independent over `ℚ`, then `γ₂ ≠ γ₃`. -/
theorem gamma_ne_of_linearIndependent {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ] {γ₁ γ₂ γ₃ : Γ}
    (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) : γ₂ ≠ γ₃ := by
  intro heq
  exact h.injective.ne (show (1 : Fin 3) ≠ 2 by decide) (by simpa using heq)

/-- **Example 11.61.8, the least term of `b_3`.** For `b_3 = U + (x₂^3 + x₃^3)^p V`, the term `x₂^3` has the least value if `γ₂ < γ₃`, and `x₃^3` has the least value if `γ₃ < γ₂`. -/
theorem b3_least {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {γ₂ γ₃ : Γ} : (γ₂ < γ₃ → 3 • γ₂ < 3 • γ₃) ∧ (γ₃ < γ₂ → 3 • γ₃ < 3 • γ₂) :=
  ⟨nsmul_lt_nsmul_right (by norm_num), nsmul_lt_nsmul_right (by norm_num)⟩

/-- **Example 11.61.8, the lines.** `(3, 0)` lies on a line `ℚ d` with `d₂ ≠ 0` for no such `d`, and `(0, 3)` lies on no line `ℚ d` with `d₁ ≠ 0`. So `(3, 0) ∈ ℓ` only for `ℓ = ℚ(1, 0)`, and `(0, 3) ∈ ℓ` only for `ℓ = ℚ(0, 1)`. -/
theorem b3_lines {d : ℚ × ℚ} :
    (d.2 ≠ 0 → ((3 : ℚ), (0 : ℚ)) ∉ Submodule.span ℚ {d}) ∧
      (d.1 ≠ 0 → ((0 : ℚ), (3 : ℚ)) ∉ Submodule.span ℚ {d}) :=
  ⟨fun hd => not_mem_span_of_snd_ne_zero hd (by norm_num),
    fun hd => not_mem_span_of_fst_ne_zero hd (by norm_num)⟩

/-- **Exercise 5 of Section 11.61.** On `ℓ = ℚ(1, -1)` the points `p(3, 0)` and `p(0, 3)` of the support of `b_3` differ by `3p (1, -1) ∈ ℓ`. This does not matter: for `γ₂ < γ₃` the set `S_min = {(3, 0)}` has one element, and `(3, 0) ∉ ℓ`, so Theorem 11.61.6, part 3, applies. -/
theorem exercise5 (p : ℕ) :
    ((p : ℚ) * 3, (0 : ℚ)) - ((0 : ℚ), (p : ℚ) * 3) ∈ Submodule.span ℚ {((1 : ℚ), (-1 : ℚ))} ∧
      ((3 : ℚ), (0 : ℚ)) ∉ Submodule.span ℚ {((1 : ℚ), (-1 : ℚ))} := by
  refine ⟨?_, not_mem_span_of_snd_ne_zero (by norm_num) (by norm_num)⟩
  rw [Submodule.mem_span_singleton]
  exact ⟨(p : ℚ) * 3, by ext <;> simp⟩

end Examples

end T7Rulings

end Singularity
