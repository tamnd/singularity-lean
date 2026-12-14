/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalTaylor

/-!
# The basis of `K` over `K^(p^r)` and the linearity of the Hasse derivatives

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It proves Lemma 7.4.3, part 1, of Volume 9 of the handbook (Lemma 6.11.3, part 1), and the claim of Lemma 7.4.3, part 4 (Lemma 6.11.3, part 4), that `∂^[α]` is linear over `K^(p^r)` when `α < p ^ r`.

Let `K` be a field of characteristic `p` with a finite `p`-basis `ζ`, indexed by a finite type `ι`. The field `K^(p^r)` is `pthPowers K (p ^ r)`, the subfield that the `p ^ r`-th powers generate. Each of its elements is a `p ^ r`-th power (`exists_pow_eq_of_mem_pthPowers_pow`).

## Main definitions

* `Singularity.T3RationalTaylor.powMon p ζ r δ`: the monomial `ζ ^ δ` for exponents `δ : ι → Fin (p ^ r)`, that is, `δ < p ^ r`.
* `Singularity.T3RationalTaylor.digitEquiv r`: the bijection `(γ, β) ↦ β + p * γ` from pairs of exponents `γ < p ^ r` and `β < p` to the exponents `δ < p ^ (r + 1)`.
* `Singularity.T3RationalTaylor.basisPowMon hζ r`: the basis `(ζ ^ δ)_{δ < p ^ r}` of `K` over `K^(p^r)`.
* `Singularity.T3RationalTaylor.hasseLinearMap hζ α hα`: the Hasse derivative `∂^[α]` as a map that is linear over `K^(p^r)`, for `α < p ^ r`.

## Main results

* `Singularity.T3RationalTaylor.exists_expansion_pow` and `Singularity.T3RationalTaylor.eq_zero_of_sum_powMon_eq_zero`: each `g ∈ K` is a sum `∑ δ, c δ ^ (p ^ r) * ζ ^ δ` over the exponents `δ < p ^ r`, and the coefficients are unique.
* `Singularity.T3RationalTaylor.linearIndependent_powMon`, `Singularity.T3RationalTaylor.mem_span_powMon` and `Singularity.T3RationalTaylor.basisPowMon`: Lemma 7.4.3, part 1. The monomials `ζ ^ δ` with `δ < p ^ r` are a basis of `K` over `K^(p^r)`.
* `Singularity.T3RationalTaylor.finrank_pthPowers_pow`: `[K : K^(p^r)] = (p ^ r) ^ |ι|`.
* `Singularity.T3RationalTaylor.hasse_pow_pow_eq_zero`: `∂^[α] (b ^ (p ^ r)) = 0` for `α ≠ 0` with `α < p ^ r`.
* `Singularity.T3RationalTaylor.hasse_pow_pow_mul` and `Singularity.T3RationalTaylor.hasse_smul_of_lt`: Lemma 7.4.3, part 4, the linearity over `K^(p^r)`. If `α < p ^ r` and `a ∈ K^(p^r)`, then `∂^[α] (a * g) = a * ∂^[α] g`.

## The proof

Part 1 is the induction on `r` of the handbook, with the tower in the other order. For `r + 1`, write `g = ∑ β, a_β ^ p * ζ ^ β` along the `p`-basis, with `β < p`, and expand each `a_β` along the basis of level `r`: `a_β = ∑ γ, d_{β γ} ^ (p ^ r) * ζ ^ γ` with `γ < p ^ r`. In characteristic `p` the `p`-th power of a sum is the sum of the `p`-th powers. So `g = ∑ β, ∑ γ, d_{β γ} ^ (p ^ (r + 1)) * ζ ^ (β + p * γ)` (`sum_powMon_succ`). Division by `p` with remainder, in each coordinate, shows that `β + p * γ` runs through each exponent `δ < p ^ (r + 1)` exactly once (`digitEquiv`). The same identity gives the uniqueness: if the sum is `0`, then each inner sum is `0` by the uniqueness of the expansion along the `p`-basis, and each `d_{β γ}` is `0` by the uniqueness at level `r`.

For the linearity, the Taylor map `T` is a ring homomorphism, so `T (b ^ (p ^ r)) = T b ^ (p ^ r)`. By induction on `r`, the coefficient of `Z ^ α` in it is `0` if `α ≠ 0` and `α < p ^ r`: if some `α i` is not divisible by `p`, the coefficient of a `p`-th power is `0`, and else `α = p * α''` and the coefficient is the `p`-th power of the coefficient of `Z ^ α''` in `T b ^ (p ^ (r - 1))`. The product formula `∂^[α] (a * g) = ∑ β + γ = α, ∂^[β] a * ∂^[γ] g` then has only the term `β = 0`.

## The scope

* Lemma 7.4.3, part 2 (the truncated maps `T_r`), is not proved. The file `Archive/Singularity/Valuation/T3RationalTaylor.lean` builds `T` with no truncation and proves its uniqueness (`eq_taylor`).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.3, parts 1 and 4.
* The handbook, Volume 9, Section 6.11: Lemma 6.11.3, parts 1 and 4.
-/

open MvPowerSeries Finset Module

namespace Singularity

namespace T3RationalTaylor

open T3RationalComplete

/-! ### The field `K^(p^r)` -/

section Powers

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **The elements of `K^(p^r)`.** In characteristic `p`, an element of the subfield `K^(p^r)` that the `p ^ r`-th powers generate is a `p ^ r`-th power. -/
theorem exists_pow_eq_of_mem_pthPowers_pow (r : ℕ) {x : K} (hx : x ∈ pthPowers K (p ^ r)) :
    ∃ b : K, b ^ p ^ r = x := by
  have : ExpChar K p := ExpChar.prime hp.out
  have hle : pthPowers K (p ^ r) ≤ (iterateFrobenius K p r).fieldRange := by
    unfold pthPowers
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨b, iterateFrobenius_def p r b⟩
  obtain ⟨b, hb⟩ := hle hx
  exact ⟨b, by rw [← iterateFrobenius_def, hb]⟩

end Powers

/-! ### The digits of an exponent -/

section Digits

variable {ι : Type*} {p : ℕ}

/-- **The digit map on one coordinate.** The bijection `(c, b) ↦ b + p * c` from `Fin (p ^ r) × Fin p` to `Fin (p ^ (r + 1))`. -/
def digit (r : ℕ) : Fin (p ^ r) × Fin p ≃ Fin (p ^ (r + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ p r).symm)

theorem coe_digit (r : ℕ) (x : Fin (p ^ r) × Fin p) :
    (digit r x : ℕ) = x.2 + p * x.1 :=
  rfl

variable (ι) in
/-- **The digits of an exponent.** The bijection `(γ, β) ↦ β + p * γ` from pairs of exponents `γ < p ^ r` and `β < p` to the exponents `δ < p ^ (r + 1)`. -/
def digitEquiv (r : ℕ) : (ι → Fin (p ^ r)) × (ι → Fin p) ≃ (ι → Fin (p ^ (r + 1))) where
  toFun x i := digit r (x.1 i, x.2 i)
  invFun δ := (fun i => ((digit r).symm (δ i)).1, fun i => ((digit r).symm (δ i)).2)
  left_inv x := by
    ext i
    · simp
    · simp
  right_inv δ := by
    funext i
    simp

theorem coe_digitEquiv (r : ℕ) (x : (ι → Fin (p ^ r)) × (ι → Fin p)) (i : ι) :
    (digitEquiv ι r x i : ℕ) = x.2 i + p * x.1 i :=
  rfl

end Digits

/-! ### The monomials with exponents less than `p ^ r` -/

section Monomials

variable {K : Type*} [Field K] {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {ζ : ι → K}

omit [DecidableEq ι] in
variable (p ζ) in
/-- **A monomial with exponents less than `p ^ r`.** The monomial `ζ ^ δ` for `δ : ι → Fin (p ^ r)`. -/
def powMon (r : ℕ) (δ : ι → Fin (p ^ r)) : K :=
  mon ζ fun i => (δ i : ℕ)

omit [DecidableEq ι] in
theorem powMon_digitEquiv (r : ℕ) (γ : ι → Fin (p ^ r)) (β : ι → Fin p) :
    powMon p ζ (r + 1) (digitEquiv ι r (γ, β)) = powMon p ζ r γ ^ p * pmon p ζ β := by
  simp only [powMon, pmon, pexp, mon, coe_digitEquiv, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  ring

/-- **The expansion at level `r + 1`.** For each family `c` of coefficients indexed by the exponents `δ < p ^ (r + 1)`, `∑ δ, c δ ^ (p ^ (r + 1)) * ζ ^ δ = ∑ β, (∑ γ, c (β + p * γ) ^ (p ^ r) * ζ ^ γ) ^ p * ζ ^ β`, where `β < p` and `γ < p ^ r`. -/
theorem sum_powMon_succ [Fact p.Prime] [CharP K p] (r : ℕ)
    (c : (ι → Fin (p ^ (r + 1))) → K) :
    ∑ δ, c δ ^ p ^ (r + 1) * powMon p ζ (r + 1) δ =
      ∑ β : ι → Fin p,
        (∑ γ, c (digitEquiv ι r (γ, β)) ^ p ^ r * powMon p ζ r γ) ^ p * pmon p ζ β := by
  rw [← (digitEquiv ι r).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_pow_char, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [powMon_digitEquiv, mul_pow, ← pow_mul, ← pow_succ, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The only exponent `δ < p ^ 0 = 1` is `0`. -/
theorem eq_zero_of_lt_pow_zero (δ : ι → Fin (p ^ 0)) : δ = fun _ => ⟨0, by simp⟩ := by
  funext i
  refine Fin.ext ?_
  have h : (δ i : ℕ) < 1 := by simpa using (δ i).2
  show (δ i : ℕ) = 0
  omega

theorem sum_powMon_zero (c : (ι → Fin (p ^ 0)) → K) :
    ∑ δ, c δ ^ p ^ 0 * powMon p ζ 0 δ = c fun _ => ⟨0, by simp⟩ := by
  rw [Fintype.sum_eq_single (fun _ => ⟨0, by simp⟩) fun δ hδ => absurd (eq_zero_of_lt_pow_zero δ) hδ]
  simp [powMon, mon]

end Monomials

/-! ### Lemma 7.4.3, part 1 -/

section Basis

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

include hζ

/-- **The expansion along the basis of level `r`.** Volume 9, Lemma 7.4.3, part 1, of the handbook (Lemma 6.11.3, part 1), the spanning. Each `g ∈ K` is a sum `∑ δ, c δ ^ (p ^ r) * ζ ^ δ` over the exponents `δ < p ^ r`. -/
theorem exists_expansion_pow (r : ℕ) (g : K) :
    ∃ c : (ι → Fin (p ^ r)) → K, g = ∑ δ, c δ ^ p ^ r * powMon p ζ r δ := by
  induction r generalizing g with
  | zero =>
    refine ⟨fun _ => g, ?_⟩
    rw [sum_powMon_zero]
  | succ r ih =>
    choose d hd using fun β : ι → Fin p => ih (hζ.coeff g β)
    refine ⟨fun δ => d ((digitEquiv ι r).symm δ).2 ((digitEquiv ι r).symm δ).1, ?_⟩
    rw [sum_powMon_succ]
    simp only [Equiv.symm_apply_apply]
    conv_lhs => rw [hζ.coeff_spec g]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← hd β]

/-- **The expansion is unique.** Volume 9, Lemma 7.4.3, part 1, of the handbook (Lemma 6.11.3, part 1), the linear independence. If `∑ δ, c δ ^ (p ^ r) * ζ ^ δ = 0` over the exponents `δ < p ^ r`, then `c = 0`. -/
theorem eq_zero_of_sum_powMon_eq_zero (r : ℕ) :
    ∀ c : (ι → Fin (p ^ r)) → K, ∑ δ, c δ ^ p ^ r * powMon p ζ r δ = 0 → c = 0 := by
  induction r with
  | zero =>
    intro c h
    rw [sum_powMon_zero] at h
    funext δ
    rw [eq_zero_of_lt_pow_zero δ]
    exact h
  | succ r ih =>
    intro c h
    rw [sum_powMon_succ] at h
    have h0 : (fun β => ∑ γ, c (digitEquiv ι r (γ, β)) ^ p ^ r * powMon p ζ r γ) = 0 := by
      refine hζ.eq_of_sum_eq ?_
      rw [h]
      simp [zero_pow hp.out.ne_zero]
    funext δ
    obtain ⟨⟨γ, β⟩, rfl⟩ := (digitEquiv ι r).surjective δ
    exact congrFun (ih (fun γ => c (digitEquiv ι r (γ, β))) (congrFun h0 β)) γ

/-- **The monomials are linearly independent over `K^(p^r)`.** Volume 9, Lemma 7.4.3, part 1, of the handbook (Lemma 6.11.3, part 1). -/
theorem linearIndependent_powMon (r : ℕ) :
    LinearIndependent (pthPowers K (p ^ r)) (powMon p ζ r) := by
  refine Fintype.linearIndependent_iff.mpr fun n hn δ => ?_
  choose b hb using fun δ => exists_pow_eq_of_mem_pthPowers_pow r (n δ).2
  have hsum : ∑ δ, b δ ^ p ^ r * powMon p ζ r δ = 0 := by
    rw [← hn]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hb δ]
    rfl
  have hb0 := eq_zero_of_sum_powMon_eq_zero hζ r b hsum
  have h2 : (n δ : K) = 0 := by
    rw [← hb δ, hb0, Pi.zero_apply, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  exact Subtype.ext h2

/-- **The monomials span `K` over `K^(p^r)`.** Volume 9, Lemma 7.4.3, part 1, of the handbook (Lemma 6.11.3, part 1). -/
theorem mem_span_powMon (r : ℕ) (g : K) :
    g ∈ Submodule.span (pthPowers K (p ^ r)) (Set.range (powMon p ζ r)) := by
  obtain ⟨c, hc⟩ := exists_expansion_pow hζ r g
  rw [hc]
  refine Submodule.sum_mem _ fun δ _ => ?_
  have h := Submodule.smul_mem (Submodule.span (pthPowers K (p ^ r)) (Set.range (powMon p ζ r)))
    (⟨c δ ^ p ^ r, pow_mem_pthPowers (p ^ r) (c δ)⟩ : pthPowers K (p ^ r))
    (Submodule.subset_span ⟨δ, rfl⟩)
  exact h

/-- **Lemma 7.4.3, part 1.** Volume 9, Lemma 7.4.3, part 1, of the handbook (Lemma 6.11.3, part 1). For each `r`, the monomials `ζ ^ δ` with `δ < p ^ r` are a basis of `K` over `K^(p^r)`. -/
noncomputable def basisPowMon (r : ℕ) : Basis (ι → Fin (p ^ r)) (pthPowers K (p ^ r)) K :=
  Basis.mk (linearIndependent_powMon hζ r) fun g _ => mem_span_powMon hζ r g

theorem basisPowMon_apply (r : ℕ) (δ : ι → Fin (p ^ r)) : basisPowMon hζ r δ = powMon p ζ r δ :=
  Basis.mk_apply _ _ δ

/-- **The degree of `K` over `K^(p^r)`.** `[K : K^(p^r)] = (p ^ r) ^ |ι|`. -/
theorem finrank_pthPowers_pow (r : ℕ) :
    finrank (pthPowers K (p ^ r)) K = (p ^ r) ^ Fintype.card ι := by
  rw [finrank_eq_card_basis (basisPowMon hζ r), Fintype.card_fun, Fintype.card_fin]

end Basis

/-! ### The linearity of the Hasse derivatives over `K^(p^r)` -/

section Linear

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

/-- **The Hasse derivatives of a `p ^ r`-th power.** Volume 9, Lemma 7.4.3, parts 4 and 5, of the handbook. If `α ≠ 0` and `α < p ^ r`, then `∂^[α] (b ^ (p ^ r)) = 0`. -/
theorem hasse_pow_pow_eq_zero (r : ℕ) :
    ∀ (b : K) (α : ι →₀ ℕ), α ≠ 0 → (∀ i, α i < p ^ r) → hasse hζ α (b ^ p ^ r) = 0 := by
  induction r with
  | zero =>
    intro b α hα hlt
    refine absurd (Finsupp.ext fun i => ?_) hα
    have h := hlt i
    rw [pow_zero] at h
    rw [Finsupp.coe_zero, Pi.zero_apply]
    omega
  | succ r ih =>
    intro b α hα hlt
    have hb : b ^ p ^ (r + 1) = (b ^ p ^ r) ^ p := by rw [pow_succ, pow_mul]
    rw [hb]
    by_cases hdvd : ∀ i, p ∣ α i
    · have hα' : α = p • fdiv p α := by
        ext i
        rw [Finsupp.smul_apply, smul_eq_mul, coe_fdiv, divP, Nat.mul_div_cancel' (hdvd i)]
      rw [hα', hasse_pow_smul]
      refine (pow_eq_zero_iff hp.out.ne_zero).mpr (ih _ _ ?_ fun i => ?_)
      · intro h
        apply hα
        rw [hα', h, smul_zero]
      · rw [coe_fdiv, divP, Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]
        exact hlt i
    · push Not at hdvd
      obtain ⟨i, hi⟩ := hdvd
      rw [← coeff_taylor, taylor_pow, coeff_pow_char_of_not_dvd _ hi]

/-- **The Hasse derivatives are linear over `K^(p^r)`.** Volume 9, Lemma 7.4.3, part 4, of the handbook (Lemma 6.11.3, part 4). If `α < p ^ r`, then `∂^[α] (b ^ (p ^ r) * g) = b ^ (p ^ r) * ∂^[α] g`. -/
theorem hasse_pow_pow_mul {r : ℕ} {α : ι →₀ ℕ} (hα : ∀ i, α i < p ^ r) (b g : K) :
    hasse hζ α (b ^ p ^ r * g) = b ^ p ^ r * hasse hζ α g := by
  rw [hasse_mul, Finset.sum_eq_single (0, α)]
  · rw [hasse_zero]
  · rintro ⟨β, γ⟩ hβγ hne
    rw [Finset.mem_antidiagonal] at hβγ
    have hβ0 : β ≠ 0 := by
      rintro rfl
      apply hne
      refine Prod.ext rfl ?_
      simpa using hβγ
    have hle : ∀ i, β i < p ^ r := fun i => by
      have h : β i ≤ α i := by
        rw [← hβγ, Finsupp.add_apply]
        exact Nat.le_add_right _ _
      exact h.trans_lt (hα i)
    rw [hasse_pow_pow_eq_zero hζ r b β hβ0 hle, zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add α)) h

/-- **The Hasse derivatives are linear over `K^(p^r)`.** Volume 9, Lemma 7.4.3, part 4, of the handbook (Lemma 6.11.3, part 4). If `α < p ^ r` and `a ∈ K^(p^r)`, then `∂^[α] (a * g) = a * ∂^[α] g`. -/
theorem hasse_smul_of_lt {r : ℕ} {α : ι →₀ ℕ} (hα : ∀ i, α i < p ^ r)
    (a : pthPowers K (p ^ r)) (g : K) : hasse hζ α (a • g) = a • hasse hζ α g := by
  obtain ⟨b, hb⟩ := exists_pow_eq_of_mem_pthPowers_pow r a.2
  show hasse hζ α ((a : K) * g) = (a : K) * hasse hζ α g
  rw [← hb]
  exact hasse_pow_pow_mul hζ hα b g

/-- **The Hasse derivative as a linear map.** Volume 9, Lemma 7.4.3, part 4, of the handbook (Lemma 6.11.3, part 4). For `α < p ^ r`, the map `∂^[α]` is linear over `K^(p^r)`. -/
noncomputable def hasseLinearMap {r : ℕ} (α : ι →₀ ℕ) (hα : ∀ i, α i < p ^ r) :
    K →ₗ[pthPowers K (p ^ r)] K where
  toFun := hasse hζ α
  map_add' := hasse_add hζ α
  map_smul' a g := hasse_smul_of_lt hζ hα a g

theorem hasseLinearMap_apply {r : ℕ} (α : ι →₀ ℕ) (hα : ∀ i, α i < p ^ r) (g : K) :
    hasseLinearMap hζ α hα g = hasse hζ α g :=
  rfl

end Linear

end T3RationalTaylor

end Singularity
