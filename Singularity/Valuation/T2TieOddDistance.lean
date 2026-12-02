/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2SupportSequence
import Singularity.Valuation.T2TieObstruction

/-!
# The distance of the odd part over the union base

This file is part of the Lean work on Target T2 (milestone HR2.1, issue #580). It proves the named hypothesis `Singularity.TieOddDistance` of `Singularity/Valuation/T2TieObstruction.lean` over the union base `B = h(k(x^G))` of Target T2. This is the paragraph "The reduction of `w`" of Volume 9, Theorem 5.7.9, Step 2, of the handbook, with Lemma 5.3.2, part 2. With `Singularity.tieOddPartObstruction_of_oddDistance` it gives Step 2 of Theorem 5.7.9 (`Singularity.TieOddPartObstruction`) over the union base, so item K5 of the kernel of T2 needs one named hypothesis less.

The proof uses no Hahn field, no embedding `ι` of Proposition 5.7.4 and no map `R` of Lemma 5.3.2. It uses the finite sums `∑ d_u x^u` of monomials with coefficients in `k` and their density in `B` (`Singularity.T2SupportSequence.exists_valuation_sub_lt_of_mem_unionBase`). It follows the direct proof of the odd part obstruction of Target T1 in the research notes, with the exponents in `G` in place of the Laurent exponents in `ℤ^n`.

## Main definitions

* `IsOdd k φ p O`: the element `O` is a finite sum `∑ d_u x^u` such that no exponent `u` is a `p`-th power in `G`. In additive notation, the support of `O` does not meet `pG`.

## Main results

* `valuation_ne_pow_of_isOdd`: the value of a nonzero odd sum is not the `p`-th power of a value of `B`.
* `exists_reduction`: the reduction of a finite sum. For each finite sum `P` there is an odd sum `F` such that for each `r > 1` some `E ∈ B` has `w(P - ℘(E) - F) < r`. This replaces the map `R` of Lemma 5.3.2, parts 2 and 5.
* `exists_pow_add_isOdd`: each finite sum is `t ^ p + O` with `t ∈ B` and `O` odd.
* `tieOddDistance_of_dense`: `TieOddDistance B w p θ` for each `θ ∈ Ω`, when the value group is archimedean, the nonzero elements of `k` have the value `1`, distinct monomials have distinct values and each element of `k` has a `p`-th root.
* `tieOddDistance_unionBase`: `TieOddDistance B w p θ` in the setting `IsT2Setting`, `IsMonomialMap` of `Singularity/Valuation/T2Assembly.lean`, with `k` algebraically closed.
* `tieOddPartObstruction_unionBase`: `TieOddPartObstruction B N w p θ` in the same setting, from best approximation over `B`, the roots of `X ^ p - X - a` and the residues in `B`.

## The proof

Write `w` for the valuation, `℘(X) = X ^ p - X`, `γ(b) = w(κ) w(θ - b) ^ p` and `c_b = κ (b ^ p - b - A)`, so `g* - c_b = κ (θ - b) ^ p - κ (θ - b)`. The hypotheses are `γ(b) > 1` for each `b ∈ B`, the infimum of `γ` is `1`, `w(κ) < 1`, and `w(κ)` is not a `p`-th power of a value of `B`. Assume that for each `r > 1` some `e ∈ B` has `w(g* - ℘(e)) < r`.

1. **The key step.** Let `γ(b) < r`, let `O` be odd and let `w(c_b - ℘(E) - O) < r`. Then `w(O) < r`. Indeed `℘(E - e) + O` has a value smaller than `r`, and the value of `℘(E - e)` is at most `1` or is a `p`-th power of a value of `B`, so it differs from `w(O)`.
2. **The leading monomial of `κ`.** Some `κ₀ = c₀ x^m` has `w(κ - κ₀) < w(κ)`, and `m` is not a `p`-th power.
3. **The point `b₁`.** Choose `b₁ ∈ B` with `w(κ - κ₀) w(θ - b₁) ^ p < 1` and `w(κ) w(θ - b₁) < 1`. Choose a finite sum `P₁` near `c_{b₁}` and its odd reduction `F`.
4. **The odd part is near `-κ₀ (θ - b₁) ^ p`.** For `b` nearer to `θ` and a finite sum `Q` near `d = b - b₁`, the sum `F + κ₀ Q ^ p` is odd, and `c_b - ℘(E) - (F + κ₀ Q ^ p)` is small. The key step gives `w(F + κ₀ (θ - b₁) ^ p) < r` for each `r > 1`.
5. **The contradiction.** Split `-κ₀⁻¹ F = t ^ p + G_o` with `G_o` odd. Then `w(κ) w((θ - b₁ - t) ^ p - G_o) ≤ 1`. The distance of `θ` is not attained, so `w(θ - b₁ - t)` is a value of `B`, and the two terms have distinct values. So `γ(b₁ + t) ≤ 1`, which is false.

## Remarks on the handbook

* The handbook proves Step 2 through the Hahn embedding of Proposition 5.7.4 and the map `R` of Lemma 5.3.2. The proof here needs neither. It also needs no hypothesis on the value group of `B(θ)` and no best approximation: the conclusion holds for each `θ ∈ Ω` that satisfies the cut hypotheses.
* The handbook takes `κ = c x^{-μ}` with `c ∈ k`. Here `κ` is any element of `B`, and the error `κ - κ₀` is made small by the choice of `b₁`.
* The handbook needs the condition on the orders in `G_0/Γ_0` for the map `R` (Lemma 5.2.2, part 5, and the example `G_0 = ℤ[1/p]` after Lemma 5.3.2). The statement `exists_reduction` holds for each commutative group `G`: a monomial with an infinitely `p`-divisible exponent reduces to a value as near to `1` as we like, and the odd sum `F` does not depend on this precision.
* The proof uses the rank one of the valuation only through the archimedean property, for the density of the finite sums in `B` and for the infinitely `p`-divisible exponents.

## What is not proved

* Step 0 of Theorem 5.7.9 (the tame base change to `G_λ`) is not in Lean. The theorems here hold for each union base `unionBase k W φ`, so they hold over the base after the change if it is given as a union base.
* The hypotheses `hroot`, `hbest` (K1) and `hres` of `Singularity.tieOddPartObstruction_of_oddDistance` are not proved here for the union base.
* Target T2 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 5.7 (Theorem 5.7.9, Step 2, and Proposition 5.7.4), Section 5.3 (Lemma 5.3.2) and Section 5.2 (Lemma 5.2.2).
-/

open IntermediateField

namespace Singularity

namespace T2TieOddDistance

open T2Assembly T2SupportSequence T2SupportSequence.MonomialSum

/-! ### Odd sums -/

section Odd

variable {Ω : Type*} [Field Ω] (k : Type*) [Field k] [Algebra k Ω] {G : Type*} [CommGroup G]
  (φ : G →* Ωˣ) (p : ℕ)

/-- **An odd sum** (Volume 9, Section 5.3 of the handbook, the word odd). The element `O` is a finite sum `∑ d_u x^u` with `d_u ∈ k`, and no exponent `u` with `d_u ≠ 0` is a `p`-th power in `G`. In additive notation, the support of `O` does not meet `pG`. -/
def IsOdd (O : Ω) : Prop :=
  ∃ d : G →₀ k, eval φ d = O ∧ ∀ u ∈ d.support, ∀ v : G, u ≠ v ^ p

variable {k φ p}

theorem eval_zero : eval φ (0 : G →₀ k) = 0 := by
  simp [eval]

theorem eval_add (d₁ d₂ : G →₀ k) : eval φ (d₁ + d₂) = eval φ d₁ + eval φ d₂ := by
  simp [eval]

theorem eval_single (u : G) (c : k) :
    eval φ (Finsupp.single u c) = algebraMap k Ω c * (φ u : Ω) := by
  simp [eval, Finsupp.linearCombination_single, Algebra.smul_def]

theorem eval_mem_adjoin (d : G →₀ k) :
    eval φ d ∈ Algebra.adjoin k (Set.range fun u => (φ u : Ω)) := by
  rw [eval_eq]
  exact Subalgebra.sum_mem _ fun u _ =>
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨u, rfl⟩)

theorem eval_mem_unionBase [IsAlgClosed Ω] {W : ValuationSubring Ω} (d : G →₀ k) :
    eval φ d ∈ unionBase k W φ := by
  rw [eval_eq]
  exact sum_mem fun u _ =>
    mul_mem (IntermediateField.algebraMap_mem _ _) (mem_unionBase (k := k) (W := W) φ u)

theorem isOdd_zero : IsOdd k φ p 0 :=
  ⟨0, eval_zero, fun u hu => by simp at hu⟩

theorem IsOdd.add {O₁ O₂ : Ω} (h₁ : IsOdd k φ p O₁) (h₂ : IsOdd k φ p O₂) :
    IsOdd k φ p (O₁ + O₂) := by
  classical
  obtain ⟨d₁, rfl, hd₁⟩ := h₁
  obtain ⟨d₂, rfl, hd₂⟩ := h₂
  refine ⟨d₁ + d₂, eval_add d₁ d₂, fun u hu => ?_⟩
  rcases Finset.mem_union.1 (Finsupp.support_add hu) with h | h
  · exact hd₁ u h
  · exact hd₂ u h

/-- A monomial `c x^v` is odd if `v` is not a `p`-th power. -/
theorem isOdd_monomial (c : k) {v : G} (hv : ∀ v' : G, v ≠ v' ^ p) :
    IsOdd k φ p (algebraMap k Ω c * (φ v : Ω)) := by
  classical
  refine ⟨Finsupp.single v c, eval_single v c, fun u hu => ?_⟩
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hu)]
  exact hv

variable [Fact p.Prime] [CharP Ω p]

/-- **The odd product** (Volume 9, Theorem 5.7.9, Step 2, of the handbook: the support of `κ ξ ^ p` lies in `-μ + pG`). If `m` is not a `p`-th power, then `c₀ x^m Q ^ p` is odd for each finite sum `Q`. -/
theorem isOdd_mul_pow {m : G} (hm : ∀ v : G, m ≠ v ^ p) (c₀ : k) (d : G →₀ k) :
    IsOdd k φ p (algebraMap k Ω c₀ * (φ m : Ω) * eval φ d ^ p) := by
  have hp : p.Prime := Fact.out
  induction d using Finsupp.induction with
  | zero => simpa [eval_zero, zero_pow hp.ne_zero] using (isOdd_zero : IsOdd k φ p (0 : Ω))
  | single_add u c f _ _ ih =>
    rw [eval_add, eval_single, add_pow_char, mul_add]
    refine IsOdd.add ?_ ih
    have h : algebraMap k Ω c₀ * (φ m : Ω) * (algebraMap k Ω c * (φ u : Ω)) ^ p =
        algebraMap k Ω (c₀ * c ^ p) * (φ (m * u ^ p) : Ω) := by
      rw [mul_pow, map_mul, map_pow, map_mul φ, map_pow φ, Units.val_mul,
        Units.val_pow_eq_pow_val]
      ring
    rw [h]
    refine isOdd_monomial _ fun v hv => hm (v * u⁻¹) ?_
    rw [mul_pow, inv_pow, ← hv, mul_inv_cancel_right]

end Odd

/-! ### The values of the union base -/

section Values

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {G : Type*} [CommGroup G] {φ : G →* Ωˣ}

/-- **The leading monomial** of a nonzero element `κ` of the union base. Some `c₀ x^m` with `c₀ ≠ 0` has the value of `κ`, and `w(κ - c₀ x^m) < w(κ)`. -/
theorem exists_monomial_valuation_sub_lt
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {κ : Ω}
    (hκ : κ ∈ unionBase k W φ) (hκ0 : κ ≠ 0) :
    ∃ (c₀ : k) (m : G), c₀ ≠ 0 ∧ W.valuation (φ m : Ω) = W.valuation κ ∧
      W.valuation (κ - algebraMap k Ω c₀ * (φ m : Ω)) < W.valuation κ := by
  obtain ⟨z, hz, hlt⟩ := exists_valuation_sub_lt_of_mem_unionBase harch hk hinj hκ hκ0
  have hzκ : W.valuation z = W.valuation κ :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  obtain ⟨d, rfl⟩ := exists_eq_eval φ hz
  have hd : d ≠ 0 := by
    rintro rfl
    rw [eval_zero, map_zero] at hzκ
    exact hκ0 ((W.valuation.zero_iff).1 hzκ.symm)
  obtain ⟨u₀, hu₀, -, hval, hlt'⟩ := exists_dominant φ hk hinj hd
  refine ⟨d u₀, u₀, Finsupp.mem_support_iff.1 hu₀, hval.symm.trans hzκ, ?_⟩
  have h : κ - algebraMap k Ω (d u₀) * (φ u₀ : Ω) =
      (κ - eval φ d) + (eval φ d - algebraMap k Ω (d u₀) * (φ u₀ : Ω)) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hlt (hlt'.trans_eq (hval.symm.trans hzκ))

/-- **The value of an odd sum** (Volume 9, Lemma 5.3.2, part 2, of the handbook, the value of `R(w)` is not in `pG`). The value of a nonzero odd sum is not the `p`-th power of a value of the union base. -/
theorem valuation_ne_pow_of_isOdd {p : ℕ} [Fact p.Prime]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {O : Ω} (hO : IsOdd k φ p O)
    (hO0 : O ≠ 0) {c : Ω} (hc : c ∈ unionBase k W φ) : W.valuation O ≠ W.valuation c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨d, rfl, hodd⟩ := hO
  have hd : d ≠ 0 := by
    rintro rfl
    exact hO0 eval_zero
  obtain ⟨u₀, hu₀, -, hval, -⟩ := exists_dominant φ hk hinj hd
  intro h
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, zero_pow hp.ne_zero, hval] at h
    exact (W.valuation.ne_zero_iff).2 (Units.ne_zero _) h
  obtain ⟨-, u, -, hu, -⟩ := exists_monomial_valuation_sub_lt harch hk hinj hc hc0
  apply hodd u₀ hu₀ u
  apply hinj
  change W.valuation (φ u₀ : Ω) = W.valuation (φ (u ^ p) : Ω)
  rw [← hval, h, ← hu, map_pow φ, Units.val_pow_eq_pow_val, map_pow]

end Values

/-! ### The reduction of a finite sum -/

section Reduction

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {G : Type*} [CommGroup G] {φ : G →* Ωˣ} {p : ℕ} [Fact p.Prime]
  [CharP Ω p]

/-- **The Artin-Schreier chain** (Volume 9, Lemma 5.3.2, part 5, of the handbook, the telescoping sum). Let each element of `k` have a `p`-th root. For `c ∈ k`, `v ∈ G` and `j ≥ 0` there are `E ∈ B` and `c' ∈ k` with `c x^{v^{p^j}} = ℘(E) + c' x^v`. -/
theorem exists_chain (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c) (j : ℕ) :
    ∀ (c : k) (v : G), ∃ E ∈ unionBase k W φ, ∃ c' : k,
      algebraMap k Ω c * (φ (v ^ (p ^ j)) : Ω) = E ^ p - E + algebraMap k Ω c' * (φ v : Ω) := by
  have hp : p.Prime := Fact.out
  induction j with
  | zero =>
    intro c v
    exact ⟨0, zero_mem _, c, by rw [pow_zero, pow_one, zero_pow hp.ne_zero, sub_zero, zero_add]⟩
  | succ j ih =>
    intro c v
    obtain ⟨E, hE, c'', h⟩ := ih c (v ^ p)
    obtain ⟨c', rfl⟩ := hroot c''
    refine ⟨E + algebraMap k Ω c' * (φ v : Ω),
      add_mem hE (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_unionBase φ v)), c', ?_⟩
    rw [pow_succ', pow_mul, h, add_pow_char, mul_pow, map_pow φ, Units.val_pow_eq_pow_val,
      map_pow]
    ring

omit [IsAlgClosed Ω] in
/-- The archimedean property in the form used here: each value is smaller than a power of each value `r > 1`. -/
theorem exists_lt_pow
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (a r : W.ValueGroup) (hr : 1 < r) : ∃ n : ℕ, a < r ^ n := by
  obtain ⟨y, rfl⟩ := W.valuation_surjective a
  obtain ⟨ρ, rfl⟩ := W.valuation_surjective r
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero, pow_zero]; exact zero_lt_one⟩
  have hρ0 : 0 < W.valuation ρ := zero_lt_one.trans hr
  have hy0 : 0 < W.valuation y := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 hy)
  obtain ⟨n, hn⟩ := harch ρ⁻¹ y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hr)
    (inv_ne_zero hy)
  refine ⟨n, ?_⟩
  rw [map_inv₀, map_inv₀, inv_pow, inv_lt_inv₀ (pow_pos hρ0 n) hy0] at hn
  exact hn

/-- **The reduction of a monomial.** For `c ∈ k` and `u ∈ G` there is an odd sum `F` such that for each `r > 1` some `E ∈ B` has `w(c x^u - ℘(E) - F) < r`. If `u` is not infinitely `p`-divisible, write `u = v^{p^j}` with `v` not a `p`-th power, and `F = c' x^v`. If it is, take `F = 0`, and reduce `c x^u` to `c' x^v` with `v^{p^j} = u` and `j` large. -/
theorem exists_reduction_monomial
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c) (u : G) (c : k) :
    ∃ F : Ω, IsOdd k φ p F ∧ ∀ r : W.ValueGroup, 1 < r → ∃ E ∈ unionBase k W φ,
      W.valuation (algebraMap k Ω c * (φ u : Ω) - (E ^ p - E) - F) < r := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hD : ∀ j : ℕ, ∃ v : G, u = v ^ (p ^ j)
  · refine ⟨0, isOdd_zero, fun r hr => ?_⟩
    obtain ⟨n, hn⟩ := exists_lt_pow harch (W.valuation (φ u : Ω)) r hr
    obtain ⟨v, hv⟩ := hD n
    obtain ⟨E, hE, c', hc'⟩ := exists_chain (W := W) (φ := φ) hroot n c v
    refine ⟨E, hE, ?_⟩
    rw [hv, hc', show E ^ p - E + algebraMap k Ω c' * (φ v : Ω) - (E ^ p - E) - 0 =
      algebraMap k Ω c' * (φ v : Ω) by ring]
    have hvlt : W.valuation (φ v : Ω) < r := by
      by_contra hge
      push Not at hge
      have h1 : r ^ (p ^ n) ≤ W.valuation (φ v : Ω) ^ (p ^ n) := pow_le_pow_left₀ zero_le hge _
      have h2 : W.valuation (φ v : Ω) ^ (p ^ n) = W.valuation (φ u : Ω) := by
        rw [hv, map_pow φ, Units.val_pow_eq_pow_val, map_pow]
      have h3 : r ^ n ≤ r ^ (p ^ n) :=
        pow_le_pow_right₀ hr.le (Nat.lt_pow_self hp.one_lt).le
      exact lt_irrefl _ (hn.trans_le (h3.trans (h1.trans h2.le)))
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hvlt
    by_cases hc' : c' = 0
    · rw [hc', map_zero, map_zero]
      exact zero_le
    · exact (hk c' hc').le
  · push Not at hD
    have hj := Nat.find_spec hD
    have hj0 : Nat.find hD ≠ 0 := by
      intro h
      rw [h] at hj
      exact hj u (by rw [pow_zero, pow_one])
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hmin := Nat.find_min hD (show i < Nat.find hD by omega)
    push Not at hmin
    obtain ⟨v, hv⟩ := hmin
    have hvodd : ∀ v' : G, v ≠ v' ^ p := fun v' h =>
      hj v' (by rw [hi, hv, h, ← pow_mul, pow_succ'])
    obtain ⟨E, hE, c', hc'⟩ := exists_chain (W := W) (φ := φ) hroot i c v
    refine ⟨algebraMap k Ω c' * (φ v : Ω), isOdd_monomial c' hvodd, fun r hr => ⟨E, hE, ?_⟩⟩
    rw [hv, hc', show E ^ p - E + algebraMap k Ω c' * (φ v : Ω) - (E ^ p - E) -
      algebraMap k Ω c' * (φ v : Ω) = 0 by ring, map_zero]
    exact zero_lt_one.trans hr

/-- **The reduction of a finite sum** (Volume 9, Lemma 5.3.2, parts 2 and 5, of the handbook, in the form that the proof needs). For each finite sum `P` there is an odd sum `F` such that for each `r > 1` some `E ∈ B` has `w(P - ℘(E) - F) < r`. -/
theorem exists_reduction
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c) (d : G →₀ k) :
    ∃ F : Ω, IsOdd k φ p F ∧ ∀ r : W.ValueGroup, 1 < r → ∃ E ∈ unionBase k W φ,
      W.valuation (eval φ d - (E ^ p - E) - F) < r := by
  have hp : p.Prime := Fact.out
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨0, isOdd_zero, fun r hr => ⟨0, zero_mem _, ?_⟩⟩
    rw [eval_zero, zero_pow hp.ne_zero, sub_zero, sub_zero, sub_zero, map_zero]
    exact zero_lt_one.trans hr
  | single_add u c f _ _ ih =>
    obtain ⟨F₂, hF₂, h₂⟩ := ih
    obtain ⟨F₁, hF₁, h₁⟩ := exists_reduction_monomial (φ := φ) harch hk hroot u c
    refine ⟨F₁ + F₂, hF₁.add hF₂, fun r hr => ?_⟩
    obtain ⟨E₁, hE₁, hlt₁⟩ := h₁ r hr
    obtain ⟨E₂, hE₂, hlt₂⟩ := h₂ r hr
    refine ⟨E₁ + E₂, add_mem hE₁ hE₂, ?_⟩
    have h : eval φ (Finsupp.single u c + f) - ((E₁ + E₂) ^ p - (E₁ + E₂)) - (F₁ + F₂) =
        (algebraMap k Ω c * (φ u : Ω) - (E₁ ^ p - E₁) - F₁) +
          (eval φ f - (E₂ ^ p - E₂) - F₂) := by
      rw [eval_add, eval_single, add_pow_char]
      ring
    rw [h]
    exact Valuation.map_add_lt _ hlt₁ hlt₂

/-- **The `p`-th power part** (Volume 9, Lemma 5.3.1 of the handbook, for finite sums). Let each element of `k` have a `p`-th root. Each finite sum is `t ^ p + O` with `t ∈ B` and `O` odd. -/
theorem exists_pow_add_isOdd (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c) (d : G →₀ k) :
    ∃ t ∈ unionBase k W φ, ∃ O : Ω, IsOdd k φ p O ∧ eval φ d = t ^ p + O := by
  classical
  have hp : p.Prime := Fact.out
  induction d using Finsupp.induction with
  | zero => exact ⟨0, zero_mem _, 0, isOdd_zero, by rw [eval_zero, zero_pow hp.ne_zero, add_zero]⟩
  | single_add u c f _ _ ih =>
    obtain ⟨t₂, ht₂, O₂, hO₂, h₂⟩ := ih
    obtain ⟨t₁, ht₁, O₁, hO₁, h₁⟩ : ∃ t ∈ unionBase k W φ, ∃ O : Ω, IsOdd k φ p O ∧
        algebraMap k Ω c * (φ u : Ω) = t ^ p + O := by
      by_cases h : ∃ v : G, u = v ^ p
      · obtain ⟨v, rfl⟩ := h
        obtain ⟨c', rfl⟩ := hroot c
        refine ⟨algebraMap k Ω c' * (φ v : Ω),
          mul_mem (IntermediateField.algebraMap_mem _ _) (mem_unionBase φ v), 0, isOdd_zero, ?_⟩
        rw [add_zero, mul_pow, map_pow φ, Units.val_pow_eq_pow_val, map_pow]
      · push Not at h
        exact ⟨0, zero_mem _, _, isOdd_monomial c h, by rw [zero_pow hp.ne_zero, zero_add]⟩
    refine ⟨t₁ + t₂, add_mem ht₁ ht₂, O₁ + O₂, hO₁.add hO₂, ?_⟩
    rw [eval_add, eval_single, h₁, h₂, add_pow_char]
    ring

end Reduction

/-! ### The distance of the odd part -/

section Distance

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {G : Type*} [CommGroup G] {φ : G →* Ωˣ} {p : ℕ} [Fact p.Prime]
  [CharP Ω p]

/-- If `x < 1`, then some `r > 1` has `x s < 1` for each `s < r`. -/
theorem exists_one_lt_forall_mul_lt_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {x c : Γ₀} (hx : x < 1) (hc : 1 < c) : ∃ r : Γ₀, 1 < r ∧ ∀ s, s < r → x * s < 1 := by
  by_cases hx0 : x = 0
  · exact ⟨c, hc, fun s _ => by rw [hx0, zero_mul]; exact zero_lt_one⟩
  have hxpos : 0 < x := zero_lt_iff.2 hx0
  refine ⟨x⁻¹, (one_lt_inv₀ hxpos).2 hx, fun s hs => ?_⟩
  calc x * s < x * x⁻¹ := mul_lt_mul_of_pos_left hs hxpos
    _ = 1 := mul_inv_cancel₀ hx0

/-- **The distance of the odd part over the union base, in `Ω`.** This is `TieOddDistance` with the elements of the union base `B` written as elements of `Ω`. Let `κ, A ∈ B` with `w(κ) < 1` and `w(κ)` not a `p`-th power of a value of `B`. Let `γ(b) = w(κ) w(θ - b) ^ p > 1` for each `b ∈ B`, and let the infimum of `γ` be `1`. Then some `R > 1` has `R ≤ w(κ (θ ^ p - θ - A) - ℘(e))` for each `e ∈ B`. The proof is in the module documentation. -/
theorem exists_one_lt_le_valuation
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω))
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c) (θ : Ω) {κ A : Ω} (hκ : κ ∈ unionBase k W φ)
    (hA : A ∈ unionBase k W φ) (hκ1 : W.valuation κ < 1)
    (hκp : ∀ c ∈ unionBase k W φ, W.valuation κ ≠ W.valuation c ^ p)
    (hcut1 : ∀ b ∈ unionBase k W φ, 1 < W.valuation κ * W.valuation (θ - b) ^ p)
    (hcut2 : ∀ r : W.ValueGroup, 1 < r →
      ∃ b ∈ unionBase k W φ, W.valuation κ * W.valuation (θ - b) ^ p < r) :
    ∃ R : W.ValueGroup, 1 < R ∧ ∀ e ∈ unionBase k W φ,
      R ≤ W.valuation (κ * (θ ^ p - θ - A) - (e ^ p - e)) := by
  have hp : p.Prime := Fact.out
  set B := unionBase k W φ with hBdef
  set a := W.valuation κ with hadef
  by_contra hcon
  push Not at hcon
  -- basic facts on `γ`
  have ha0 : 0 < a := by
    obtain ⟨b, hb, -⟩ := hcut2 _ (hcut1 0 (zero_mem _))
    have h := hcut1 b hb
    exact zero_lt_iff.2 fun h0 => by rw [h0, zero_mul] at h; exact not_lt.2 zero_le h
  have hfar : ∀ b ∈ B, 1 < W.valuation (θ - b) := by
    intro b hb
    by_contra hle
    have h1 : W.valuation (θ - b) ^ p ≤ 1 := pow_le_one₀ zero_le (not_lt.1 hle)
    have h2 : a * W.valuation (θ - b) ^ p ≤ a := mul_le_of_le_one_right' h1
    exact absurd ((hcut1 b hb).trans_le h2) (not_lt.2 hκ1.le)
  have hmono : ∀ b ∈ B, ∀ b' : Ω, a * W.valuation (θ - b) ^ p < a * W.valuation (θ - b') ^ p →
      W.valuation (θ - b) < W.valuation (θ - b') := by
    intro b _ b' h
    by_contra hle
    exact absurd h (not_lt.2 (mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 hle) p) a))
  -- Step 1: the key step
  have key : ∀ r : W.ValueGroup, 1 < r → ∀ b ∈ B, a * W.valuation (θ - b) ^ p < r →
      ∀ E ∈ B, ∀ O : Ω, IsOdd k φ p O →
      W.valuation (κ * (b ^ p - b - A) - (E ^ p - E) - O) < r → W.valuation O < r := by
    intro r hr b hb hγ E hE O hO hdec
    obtain ⟨e, he, hlt⟩ := hcon r hr
    have hgc : W.valuation (κ * (θ ^ p - θ - A) - κ * (b ^ p - b - A)) < r := by
      have h : κ * (θ ^ p - θ - A) - κ * (b ^ p - b - A) = κ * (θ - b) ^ p - κ * (θ - b) := by
        rw [sub_pow_char]
        ring
      have h1 : W.valuation (κ * (θ - b)) ≤ a * W.valuation (θ - b) ^ p := by
        rw [map_mul]
        exact mul_le_mul_right (le_self_pow₀ (hfar b hb).le hp.ne_zero) a
      rw [h]
      refine Valuation.map_sub_lt _ ?_ (h1.trans_lt hγ)
      rwa [map_mul, map_pow]
    have hsum : (E - e) ^ p - (E - e) + O = (κ * (θ ^ p - θ - A) - (e ^ p - e)) -
        (κ * (θ ^ p - θ - A) - κ * (b ^ p - b - A)) - (κ * (b ^ p - b - A) - (E ^ p - E) - O) := by
      rw [sub_pow_char]
      ring
    have hlt' : W.valuation ((E - e) ^ p - (E - e) + O) < r := by
      rw [hsum]
      exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ hlt hgc) hdec
    by_cases hO0 : O = 0
    · rw [hO0, map_zero]
      exact zero_lt_one.trans hr
    by_cases hy1 : W.valuation (E - e) ≤ 1
    · have hwp : W.valuation ((E - e) ^ p - (E - e)) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hy1) hy1)
      have h : O = ((E - e) ^ p - (E - e) + O) - ((E - e) ^ p - (E - e)) := by ring
      rw [h]
      exact Valuation.map_sub_lt _ hlt' (hwp.trans_lt hr)
    · push Not at hy1
      have hwp : W.valuation ((E - e) ^ p - (E - e)) = W.valuation (E - e) ^ p := by
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow]
        exact lt_self_pow₀ hy1 hp.one_lt
      have hne : W.valuation ((E - e) ^ p - (E - e)) ≠ W.valuation O := by
        rw [hwp]
        exact (valuation_ne_pow_of_isOdd harch hk hinj hO hO0 (sub_mem hE he)).symm
      rw [Valuation.map_add_of_distinct_val _ hne] at hlt'
      exact (le_max_right _ _).trans_lt hlt'
  -- Step 2: the leading monomial of `κ`
  have hκ0 : κ ≠ 0 := fun h => by rw [hadef, h, map_zero] at ha0; exact lt_irrefl _ ha0
  obtain ⟨c₀, m, hc₀, hmval, hκκ₀⟩ := exists_monomial_valuation_sub_lt harch hk hinj hκ hκ0
  set κ₀ := algebraMap k Ω c₀ * (φ m : Ω) with hκ₀def
  have hκ₀val : W.valuation κ₀ = a := by rw [hκ₀def, map_mul, hk c₀ hc₀, one_mul, hmval]
  have hmodd : ∀ v : G, m ≠ v ^ p := fun v hv => hκp _ (mem_unionBase φ v) (by
    rw [hadef, ← hmval, hv, map_pow φ, Units.val_pow_eq_pow_val, map_pow])
  -- Step 3: the point `b₁`
  have hx : W.valuation (κ - κ₀) * a⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ ha0, one_mul]
    exact hκκ₀
  have hap : a ^ (p - 1) < 1 := pow_lt_one₀ zero_le hκ1 (by have := hp.two_le; omega)
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_one_lt_forall_mul_lt_one hx (hcut1 0 (zero_mem _))
  obtain ⟨r₂, hr₂, hr₂'⟩ := exists_one_lt_forall_mul_lt_one hap (hcut1 0 (zero_mem _))
  obtain ⟨b₁, hb₁, hγ₁⟩ := hcut2 (min r₁ r₂) (lt_min hr₁ hr₂)
  have hb₁a : W.valuation (κ - κ₀) * W.valuation (θ - b₁) ^ p < 1 := by
    have h := hr₁' _ (hγ₁.trans_le (min_le_left _ _))
    calc W.valuation (κ - κ₀) * W.valuation (θ - b₁) ^ p
        = W.valuation (κ - κ₀) * a⁻¹ * (a * W.valuation (θ - b₁) ^ p) := by
          rw [mul_assoc, inv_mul_cancel_left₀ ha0.ne']
      _ < 1 := h
  have hb₁b : a * W.valuation (θ - b₁) < 1 := by
    have h := hr₂' _ (hγ₁.trans_le (min_le_right _ _))
    have h' : (a * W.valuation (θ - b₁)) ^ p < 1 := by
      have hpp : p = (p - 1) + 1 := by have := hp.two_le; omega
      calc (a * W.valuation (θ - b₁)) ^ p = a ^ (p - 1) * (a * W.valuation (θ - b₁) ^ p) := by
            rw [mul_pow, ← mul_assoc, ← pow_succ, ← hpp]
        _ < 1 := h
    by_contra hge
    exact absurd h' (not_lt.2 (one_le_pow₀ (not_lt.1 hge)))
  -- the approximation `P₁` of `c_{b₁}` and its reduction `F`
  set C₁ := κ * (b₁ ^ p - b₁ - A) with hC₁def
  have hC₁ : C₁ ∈ B := mul_mem hκ (sub_mem (sub_mem (pow_mem hb₁ p) hb₁) hA)
  obtain ⟨P₁, hP₁, hCP⟩ := exists_valuation_sub_lt_of_mem_unionBase harch hk hinj hC₁ one_ne_zero
  rw [map_one] at hCP
  obtain ⟨d₁, rfl⟩ := exists_eq_eval φ hP₁
  obtain ⟨F, hF, hFred⟩ := exists_reduction (W := W) (φ := φ) harch hk hroot d₁
  -- Step 4: the odd part is near `-κ₀ (θ - b₁) ^ p`
  have step4 : ∀ r : W.ValueGroup, 1 < r → W.valuation (F + κ₀ * (θ - b₁) ^ p) < r := by
    intro r hr
    obtain ⟨b, hb, hγb⟩ := hcut2 (min r (a * W.valuation (θ - b₁) ^ p))
      (lt_min hr (hcut1 b₁ hb₁))
    have hγr : a * W.valuation (θ - b) ^ p < r := hγb.trans_le (min_le_left _ _)
    have hcloser : W.valuation (θ - b) < W.valuation (θ - b₁) :=
      hmono b hb b₁ (hγb.trans_le (min_le_right _ _))
    have hd : W.valuation (b - b₁) ≤ W.valuation (θ - b₁) := by
      rw [show b - b₁ = (θ - b₁) - (θ - b) by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl hcloser.le)
    have hθb0 : θ - b ≠ 0 := fun h => by
      have := hfar b hb
      rw [h, map_zero] at this
      exact not_lt.2 zero_le this
    obtain ⟨Q, hQ, hdQ⟩ :=
      exists_valuation_sub_lt_of_mem_unionBase harch hk hinj (sub_mem hb hb₁) hθb0
    obtain ⟨dQ, rfl⟩ := exists_eq_eval φ hQ
    obtain ⟨E, hE, hEred⟩ := hFred r hr
    have hO : IsOdd k φ p (F + κ₀ * eval φ dQ ^ p) := hF.add (isOdd_mul_pow hmodd c₀ dQ)
    have hdec : W.valuation (κ * (b ^ p - b - A) - (E ^ p - E) - (F + κ₀ * eval φ dQ ^ p)) < r := by
      have heq : κ * (b ^ p - b - A) - (E ^ p - E) - (F + κ₀ * eval φ dQ ^ p) =
          (C₁ - eval φ d₁) + κ₀ * (b - b₁ - eval φ dQ) ^ p + (κ - κ₀) * (b - b₁) ^ p -
            κ * (b - b₁) + (eval φ d₁ - (E ^ p - E) - F) := by
        simp only [sub_pow_char, hC₁def]
        ring
      have t1 : W.valuation (C₁ - eval φ d₁) < r := hCP.trans hr
      have t2 : W.valuation (κ₀ * (b - b₁ - eval φ dQ) ^ p) < r := by
        rw [map_mul, map_pow, hκ₀val]
        exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hdQ zero_le hp.ne_zero) ha0).trans hγr
      have t3 : W.valuation ((κ - κ₀) * (b - b₁) ^ p) < r := by
        rw [map_mul, map_pow]
        exact (lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hd p) _) hb₁a).trans hr
      have t4 : W.valuation (κ * (b - b₁)) < r := by
        rw [map_mul]
        exact (lt_of_le_of_lt (mul_le_mul_right hd a) hb₁b).trans hr
      rw [heq]
      exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _
        (Valuation.map_add_lt _ t1 t2) t3) t4) hEred
    have hwO := key r hr b hb hγr E hE _ hO hdec
    have heq2 : F + κ₀ * (θ - b₁) ^ p =
        (F + κ₀ * eval φ dQ ^ p) + κ₀ * ((θ - b) + (b - b₁ - eval φ dQ)) ^ p := by
      rw [show (θ - b) + (b - b₁ - eval φ dQ) = (θ - b₁) - eval φ dQ by ring]
      simp only [sub_pow_char]
      ring
    rw [heq2]
    refine Valuation.map_add_lt _ hwO ?_
    have hle : W.valuation ((θ - b) + (b - b₁ - eval φ dQ)) ≤ W.valuation (θ - b) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl hdQ.le)
    rw [map_mul, map_pow, hκ₀val]
    exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hle p) a) hγr
  -- Step 5: the contradiction
  have h5 : W.valuation (F + κ₀ * (θ - b₁) ^ p) ≤ 1 :=
    not_lt.1 fun h => lt_irrefl _ (step4 _ h)
  have hκ₀0 : κ₀ ≠ 0 := fun h => by rw [h, map_zero] at hκ₀val; exact ha0.ne' hκ₀val.symm
  obtain ⟨dF, hdF, -⟩ := hF
  have hκ₀inv : κ₀⁻¹ = algebraMap k Ω c₀⁻¹ * (φ m⁻¹ : Ω) := by
    rw [hκ₀def, mul_inv, map_inv₀, map_inv, Units.val_inv_eq_inv_val]
  have hGm : -(κ₀⁻¹ * F) ∈ Algebra.adjoin k (Set.range fun u => (φ u : Ω)) := by
    rw [hκ₀inv, ← hdF]
    exact neg_mem (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨m⁻¹, rfl⟩)) (eval_mem_adjoin dF))
  obtain ⟨dG, hdG⟩ := exists_eq_eval φ hGm
  obtain ⟨t, ht, Go, hGo, hsplit⟩ := exists_pow_add_isOdd (W := W) hroot dG
  have hb' : b₁ + t ∈ B := add_mem hb₁ ht
  have heq : κ₀ * ((θ - (b₁ + t)) ^ p - Go) = F + κ₀ * (θ - b₁) ^ p := by
    have hGo' : Go = -(κ₀⁻¹ * F) - t ^ p := by rw [← hdG, hsplit]; ring
    rw [hGo', show θ - (b₁ + t) = (θ - b₁) - t by ring]
    simp only [sub_pow_char]
    linear_combination F * mul_inv_cancel₀ hκ₀0
  obtain ⟨b'', hb'', hγ''⟩ := hcut2 _ (hcut1 _ hb')
  have hclose := hmono b'' hb'' _ hγ''
  have hval' : W.valuation (b'' - (b₁ + t)) = W.valuation (θ - (b₁ + t)) := by
    rw [show b'' - (b₁ + t) = (θ - (b₁ + t)) - (θ - b'') by ring]
    exact Valuation.map_sub_eq_of_lt_left _ hclose
  have hge : W.valuation (θ - (b₁ + t)) ^ p ≤ W.valuation ((θ - (b₁ + t)) ^ p - Go) := by
    by_cases hGo0 : Go = 0
    · rw [hGo0, sub_zero, map_pow]
    have hne : W.valuation ((θ - (b₁ + t)) ^ p) ≠ W.valuation (-Go) := by
      rw [map_pow, Valuation.map_neg, ← hval']
      exact (valuation_ne_pow_of_isOdd harch hk hinj hGo hGo0 (sub_mem hb'' hb')).symm
    rw [show (θ - (b₁ + t)) ^ p - Go = (θ - (b₁ + t)) ^ p + -Go from sub_eq_add_neg _ _,
      Valuation.map_add_of_distinct_val _ hne, map_pow]
    exact le_max_left _ _
  have hle : a * W.valuation (θ - (b₁ + t)) ^ p ≤ 1 := by
    calc a * W.valuation (θ - (b₁ + t)) ^ p
        ≤ a * W.valuation ((θ - (b₁ + t)) ^ p - Go) := mul_le_mul_right hge a
      _ = W.valuation (F + κ₀ * (θ - b₁) ^ p) := by rw [← heq, map_mul, hκ₀val]
      _ ≤ 1 := h5
  exact absurd (hcut1 _ hb') (not_lt.2 hle)

/-- **The distance of the odd part over the union base** (Volume 9, Theorem 5.7.9, Step 2, "The reduction of `w`", of the handbook, with Lemma 5.3.2, part 2). Let the value group be archimedean, let the nonzero elements of `k` have the value `1`, let distinct monomials have distinct values, and let each element of `k` have a `p`-th root. Then `TieOddDistance B w p θ` holds for the union base `B = unionBase k W φ` and each `θ ∈ Ω`. The proof uses no Hahn field. -/
theorem tieOddDistance_of_dense
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω))
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c) (θ : Ω) :
    TieOddDistance (unionBase k W φ) W.valuation p θ := by
  intro κ A hκ1 hκp hcut1 hcut2
  obtain ⟨R, hR1, hR⟩ := exists_one_lt_le_valuation harch hk hinj hroot θ κ.2 A.2 hκ1
    (fun c hc => hκp ⟨c, hc⟩) (fun b hb => hcut1 ⟨b, hb⟩)
    (fun r hr => by
      obtain ⟨b, hb⟩ := hcut2 r hr
      exact ⟨b, b.2, hb⟩)
  exact ⟨R, hR1, fun e => by simpa using hR e e.2⟩

end Distance

/-! ### The setting of Target T2 -/

section Setting

variable {r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Ω]
  [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K}
  [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **The distance of the odd part in the setting of Target T2** (Volume 9, Theorem 5.7.9, Step 2, "The reduction of `w`", of the handbook). In the setting `IsT2Setting` with the monomials `φ` of `IsMonomialMap` and an algebraically closed `k`, the named hypothesis `TieOddDistance` holds over the union base `B = unionBase k W φ`, for each `θ ∈ Ω`. -/
theorem tieOddDistance_unionBase (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) (θ : Ω) :
    TieOddDistance (unionBase k W φ) W.valuation p θ := by
  have hp : p.Prime := Fact.out
  refine tieOddDistance_of_dense (fun _ _ he hy =>
      exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy)
    (fun _ hc => valuation_algebraMap_eq_one hS hc) (injective_valuation_monomial hS hφ)
    (fun c => IsAlgClosed.exists_pow_nat_eq c hp.pos) θ

/-- **Step 2 of Theorem 5.7.9 over the union base of Target T2** (Volume 9, Theorem 5.7.9, Step 2, of the handbook). In the setting of `tieOddDistance_unionBase`, let `N` be a field between the union base `B` and `Ω`. Let each element of `Ω` algebraic over `B` have a best approximation in `B`, let `Ω` contain the roots of `X ^ p - X - a` for `a ∈ B`, and let each element of `Ω` of value `1` have a residue in `B`. Then `TieOddPartObstruction B N w p θ` holds. This joins `tieOddDistance_unionBase` and `Singularity.tieOddPartObstruction_of_oddDistance`. -/
theorem tieOddPartObstruction_unionBase (hS : IsT2Setting r k K Ω V W)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) {N : Type*} [Field N] [Algebra (unionBase k W φ) N]
    [Algebra N Ω] [IsScalarTower (unionBase k W φ) N Ω] {θ : Ω}
    (hroot : ∀ a : unionBase k W φ, ∃ α : Ω, α ^ p - α = algebraMap (unionBase k W φ) Ω a)
    (hbest : ∀ α : Ω, IsAlgebraic (unionBase k W φ) α → ∃ b₀ : unionBase k W φ,
      ∀ b : unionBase k W φ, W.valuation (α - algebraMap (unionBase k W φ) Ω b₀) ≤
        W.valuation (α - algebraMap (unionBase k W φ) Ω b))
    (hres : ∀ y : Ω, W.valuation y = 1 →
      ∃ d : unionBase k W φ, W.valuation (y - algebraMap (unionBase k W φ) Ω d) < 1) :
    TieOddPartObstruction (unionBase k W φ) N W.valuation p θ :=
  tieOddPartObstruction_of_oddDistance (N := N) W.valuation hroot hbest hres
    (tieOddDistance_unionBase hS hφ θ)

end Setting

end T2TieOddDistance

end Singularity
