/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# A maximum modulus point for quotients of series

This file is part b1 of step F26-11 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.TaylorDataHenselApproximation`. Let `F` be a field with an absolute value `v`, let `φ, ψ` be series in finitely many variables over `F` with bounded coefficients, and let `μ` be a polynomial of degree `D` over `F` with integral coefficients. If the series `Θ = ∑_i μ_i φ^i ψ^(D-i)` has all coefficients at most `N₀` and some coefficient of `ψ` has `D`-th power above `N₀`, then `μ` has a value of absolute value less than `1` at a point of `F`, namely at a quotient `φ_T(c)/ψ_T(c)` of truncations of `φ` and `ψ` at a point `c` of a small polydisc. This is the step that turns `|Θ| < |ψ|^D` for sup norms into a value of `μ` close to `0`.

## Main results

* `Singularity.Polydisc.exists_le_valuation_eval`: a polynomial attains its weighted Gauss norm at a point `ρ γ` with `γ` in a set of units at pairwise distance `1`.
* `Singularity.Polydisc.exists_valuation_eval_lt_one`: the value of `μ` close to `0`.

## The proof

For the maximum modulus point, divide the polynomial `Q` by a coefficient of largest weighted absolute value. The reduction modulo the maximal ideal of the valuation ring is then a nonzero polynomial over the residue field, and the residues of the given set are infinite, so it is nonzero at a point of residues. A point `γ` with these residues gives `|Q(ρ γ)|` equal to the weighted Gauss norm.

For the value of `μ`, write `m₁` for the absolute value of the coefficient of `ψ` at `I₀`, of degree `d₀`. Choose a radius `r < 1` with `N₀ < (m₁ r^d₀)^D`, a point `ρ` with `|ρ| = r`, and a truncation degree `T₀ > d₀` with `B^D r^T₀ < (m₁ r^d₀)^D`, where `B` bounds the coefficients of `φ` and `ψ`. Let `φ_T, ψ_T` be the truncations of total degree below `T₀` and `Θ_T = ∑_i μ_i φ_T^i ψ_T^(D-i)`. Below degree `T₀` the coefficients of `Θ_T` and `Θ` agree, since the series with no coefficients below degree `T₀` form an ideal. Above, they are at most `B^D`. So at a maximum modulus point `c = ρ γ` of `ψ_T`, `|Θ_T(c)| < (m₁ r^d₀)^D ≤ |ψ_T(c)|^D`, and `μ(φ_T(c)/ψ_T(c)) ψ_T(c)^D = Θ_T(c)`.
-/

open NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {F : Type*} [Field F] {v : Valuation F ℝ≥0} {σ : Type*}

section Coeff

/-- The series with no coefficients of total degree below `n`. -/
def lowIdeal (σ F : Type*) [Field F] (n : ℕ) : Ideal (MvPowerSeries σ F) where
  carrier := {f | ∀ I : σ →₀ ℕ, I.degree < n → MvPowerSeries.coeff I f = 0}
  add_mem' {f g} hf hg I hI := by simp [hf I hI, hg I hI]
  zero_mem' I _ := by simp
  smul_mem' c f hf I hI := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have : x.2.degree ≤ I.degree := by
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf x.2 (lt_of_le_of_lt this hI), mul_zero]

/-- A series and its truncation below total degree `n` agree modulo `lowIdeal σ F n`. -/
theorem truncTotal_sub_mem_lowIdeal [Finite σ] (n : ℕ) (f : MvPowerSeries σ F) :
    ((MvPowerSeries.truncTotal n f : MvPolynomial σ F) : MvPowerSeries σ F) - f ∈
      lowIdeal σ F n := by
  intro I hI
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hI, sub_self]

/-- Coefficient bound for products of polynomials. -/
theorem valuation_mvPolynomial_coeff_mul_le {f g : MvPolynomial σ F} {a b : ℝ≥0}
    (hf : ∀ I, v (f.coeff I) ≤ a) (hg : ∀ I, v (g.coeff I) ≤ b) (I : σ →₀ ℕ) :
    v ((f * g).coeff I) ≤ a * b := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Valuation.map_sum_le _ fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hf _) (hg _)

/-- Coefficient bound for powers of polynomials. -/
theorem valuation_mvPolynomial_coeff_pow_le {f : MvPolynomial σ F} {a : ℝ≥0}
    (hf : ∀ I, v (f.coeff I) ≤ a) (m : ℕ) (I : σ →₀ ℕ) : v ((f ^ m).coeff I) ≤ a ^ m := by
  classical
  induction m generalizing I with
  | zero =>
    rw [pow_zero, pow_zero, MvPolynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mvPolynomial_coeff_mul_le ih hf I

end Coeff

section Eval

variable [Fintype σ]

/-- If every weighted coefficient of `Q` is below `K`, then so is the value of `Q` at a point of
the polydisc of radius `r`. -/
theorem valuation_eval_lt (Q : MvPolynomial σ F) {c : σ → F} {r K : ℝ≥0}
    (hc : ∀ i, v (c i) ≤ r) (hK : K ≠ 0) (hQ : ∀ I, v (Q.coeff I) * r ^ I.degree < K) :
    v (MvPolynomial.eval c Q) < K := by
  rw [MvPolynomial.eval_eq']
  refine Valuation.map_sum_lt _ hK fun I _ => lt_of_le_of_lt ?_ (hQ I)
  rw [map_mul, map_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun i _ => ?_) zero_le
  rw [map_pow]
  exact pow_le_pow_left' (hc i) _

/-- A polynomial over `F` attains its Gauss norm of radius `|ρ|` at a point `ρ γ`, for `γ` in a
given infinite set of elements of absolute value at most `1` at pairwise distance `1`. -/
theorem exists_le_valuation_eval {T : Set F} (hT : T.Infinite) (hT1 : ∀ s ∈ T, v s ≤ 1)
    (hT2 : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → v (s - s') = 1) (Q : MvPolynomial σ F) {ρ : F}
    (hρ : ρ ≠ 0) : ∃ γ : σ → F, (∀ i, γ i ∈ T) ∧
      ∀ I, v (Q.coeff I) * v ρ ^ I.degree ≤ v (MvPolynomial.eval (fun i => ρ * γ i) Q) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hT.nonempty
  rcases eq_or_ne Q 0 with rfl | hQ
  · exact ⟨fun _ => s₀, fun _ => hs₀, fun I => by simp⟩
  set g : (σ →₀ ℕ) → ℝ≥0 := fun I => v (Q.coeff I) * v ρ ^ I.degree with hg
  obtain ⟨d, hd, hdmax⟩ := Q.support.exists_max_image g
    (Finset.nonempty_iff_ne_empty.2 (MvPolynomial.support_eq_empty.not.2 hQ))
  set a : F := Q.coeff d * ρ ^ d.degree with ha
  have ha0 : a ≠ 0 := mul_ne_zero (MvPolynomial.mem_support_iff.1 hd) (pow_ne_zero _ hρ)
  have hva : v a = g d := by rw [ha, map_mul, map_pow]
  have hga : ∀ I, g I ≤ v a := by
    intro I
    by_cases hI : I ∈ Q.support
    · rw [hva]; exact hdmax I hI
    · show v (Q.coeff I) * _ ≤ _
      rw [MvPolynomial.notMem_support_iff.1 hI]; simp
  set c : (σ →₀ ℕ) → F := fun I => Q.coeff I * ρ ^ I.degree / a with hc
  have hc1 : ∀ I, c I ∈ v.valuationSubring := by
    intro I
    rw [Valuation.mem_valuationSubring_iff, hc, map_div₀, map_mul, map_pow]
    exact div_le_one_of_le₀ (hga I) (zero_le)
  set R := v.valuationSubring
  let res := IsLocalRing.residue R
  set S : Set R := {x | (x : F) ∈ T} with hS
  have hSinf : S.Infinite := by
    refine Set.Infinite.of_image Subtype.val (hT.mono fun x hx => ?_)
    exact ⟨⟨x, (Valuation.mem_valuationSubring_iff v x).2 (hT1 x hx)⟩, hx, rfl⟩
  have hinj : Set.InjOn res S := by
    intro x hx y hy hxy
    by_contra hne
    have hm : x - y ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact hxy
    rw [Valuation.mem_maximalIdeal_iff] at hm
    have h1 := hT2 x hx y hy fun h => hne (Subtype.ext h)
    exact absurd h1 (ne_of_lt (by simpa using hm))
  set Qb : MvPolynomial σ (IsLocalRing.ResidueField R) :=
    ∑ I ∈ Q.support, MvPolynomial.monomial I (res ⟨c I, hc1 I⟩) with hQb
  have hcd : (⟨c d, hc1 d⟩ : R) = 1 := Subtype.ext (by simp [hc, ← ha, div_self ha0])
  have hQb0 : Qb ≠ 0 := by
    intro h0
    have := congrArg (fun P : MvPolynomial σ _ => P.coeff d) h0
    simp only [hQb, MvPolynomial.coeff_sum] at this
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hd, ite_true,
      AddMonoidAlgebra.coeff_zero, hcd, map_one] at this
    exact one_ne_zero this
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.univ.pi fun _ : σ => res '' S, MvPolynomial.eval x Qb ≠ 0 := by
    by_contra h
    push Not at h
    exact hQb0 (MvPolynomial.funext_set (fun _ => res '' S) (fun _ => hSinf.image hinj)
      fun x hx => by rw [h x hx, map_zero])
  choose γ' hγ'S hγ' using fun i => hx i (Set.mem_univ i)
  refine ⟨fun i => (γ' i : F), fun i => hγ'S i, fun I => ?_⟩
  set z : R := ∑ J ∈ Q.support, ⟨c J, hc1 J⟩ * ∏ i, γ' i ^ J i with hz
  have hev : MvPolynomial.eval (fun i => ρ * (γ' i : F)) Q = a * z := by
    show _ = a * R.subtype z
    rw [MvPolynomial.eval_eq', hz, map_sum R.subtype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [map_mul, map_prod, map_pow, ValuationSubring.subtype_apply, hc, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
    field_simp
  have hzres : res z = MvPolynomial.eval x Qb := by
    rw [hz, hQb, map_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul,
      map_prod]
    simp only [map_pow, hγ']
  have hz1 : 1 ≤ v (z : F) := by
    by_contra hlt
    push Not at hlt
    have hm : z ∈ IsLocalRing.maximalIdeal R := (Valuation.mem_maximalIdeal_iff _ v).2 hlt
    rw [← IsLocalRing.residue_eq_zero_iff] at hm
    exact hx0 (hzres ▸ hm)
  calc v (Q.coeff I) * v ρ ^ I.degree = g I := rfl
    _ ≤ v a := hga I
    _ = v a * 1 := (mul_one _).symm
    _ ≤ v a * v (z : F) := mul_le_mul_of_nonneg_left hz1 zero_le
    _ = v (MvPolynomial.eval (fun i => ρ * (γ' i : F)) Q) := by rw [hev]; exact (map_mul v a z).symm

end Eval

section Main

variable [Fintype σ]

/-- `μ(a/b) b^D = ∑_i μ_i a^i b^(D-i)` for `D` the degree of `μ`, when `b^D ≠ 0`. -/
theorem eval_div_mul_pow (μ : Polynomial F) {a b : F} (hb : b ^ μ.natDegree ≠ 0) :
    μ.eval (a / b) * b ^ μ.natDegree =
      ∑ i ∈ Finset.range (μ.natDegree + 1), μ.coeff i * a ^ i * b ^ (μ.natDegree - i) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · have hD : μ.natDegree = 0 := by
      by_contra h
      exact hb (zero_pow h)
    rw [Polynomial.eval_eq_sum_range, hD]
    simp
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ μ.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← Nat.add_sub_cancel' hi', pow_add, Nat.add_sub_cancel_left, div_pow]
  field_simp

/-- **The value of `μ` close to `0`.** Let `φ, ψ` be series in finitely many variables over `F`
with coefficients at most `B`, and `μ` a polynomial of degree `D` with coefficients at most `1`.
If the series `∑_i μ_i φ^i ψ^(D-i)` has coefficients at most `N₀` and `N₀ < |ψ_{I₀}|^D` for some
`I₀`, then `|μ(w)| < 1` for some `w ∈ F`. Here `F` has an infinite set of elements of absolute value
at most `1` at pairwise distance `1`, and elements of every absolute value in `(0, 1)`. -/
theorem exists_valuation_eval_lt_one {T : Set F} (hT : T.Infinite) (hT1 : ∀ s ∈ T, v s ≤ 1)
    (hT2 : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → v (s - s') = 1)
    (hρ : ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ ρ : F, v ρ = r)
    {φ ψ : MvPowerSeries σ F} {B : ℝ≥0} (hφ : ∀ I, v (MvPowerSeries.coeff I φ) ≤ B)
    (hψ : ∀ I, v (MvPowerSeries.coeff I ψ) ≤ B) {μ : Polynomial F}
    (hμ : ∀ i, v (μ.coeff i) ≤ 1) {N₀ : ℝ≥0}
    (hΘ : ∀ I, v (MvPowerSeries.coeff I (∑ i ∈ Finset.range (μ.natDegree + 1),
      MvPowerSeries.C (μ.coeff i) * φ ^ i * ψ ^ (μ.natDegree - i))) ≤ N₀)
    {I₀ : σ →₀ ℕ} (hI₀ : N₀ < v (MvPowerSeries.coeff I₀ ψ) ^ μ.natDegree) :
    ∃ w : F, v (μ.eval w) < 1 := by
  classical
  set D := μ.natDegree with hD
  set m₁ := v (MvPowerSeries.coeff I₀ ψ) with hm₁
  set d₀ := I₀.degree with hd₀
  have hM : 0 < m₁ ^ D := lt_of_le_of_lt (zero_le) hI₀
  -- the radius `r`
  obtain ⟨a, ha, ha1⟩ := exists_between ((div_lt_one hM).2 hI₀)
  have ha0 : 0 < a := lt_of_le_of_lt (zero_le) ha
  set r : ℝ≥0 := a ^ (1 / ((d₀ * D + 1 : ℕ) : ℝ)) with hr
  have hr0 : 0 < r := NNReal.rpow_pos ha0
  have hr1 : r < 1 := NNReal.rpow_lt_one ha1 (by positivity)
  have hra : r ^ (d₀ * D + 1) = a := by
    rw [hr, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, one_div_mul_cancel (by positivity),
      NNReal.rpow_one]
  set Λ : ℝ≥0 := (m₁ * r ^ d₀) ^ D with hΛ
  have hNΛ : N₀ < Λ := by
    have h1 : a ≤ r ^ (d₀ * D) := hra ▸ pow_le_pow_of_le_one (zero_le) hr1.le (Nat.le_succ _)
    calc N₀ < a * m₁ ^ D := (div_lt_iff₀ hM).1 ha
      _ ≤ r ^ (d₀ * D) * m₁ ^ D := mul_le_mul_of_nonneg_right h1 zero_le
      _ = Λ := by rw [hΛ, mul_pow, ← pow_mul, mul_comm]
  have hΛ0 : 0 < Λ := lt_of_le_of_lt (zero_le) hNΛ
  obtain ⟨ρ, hvρ⟩ := hρ r hr0 hr1
  have hρ0 : ρ ≠ 0 := fun h => hr0.ne' (by rw [← hvρ, h, map_zero])
  -- the truncation degree `T₀`
  set B' := max B 1 with hB'
  have hB'0 : 0 < B' ^ D := pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _
  obtain ⟨n, hn⟩ := _root_.exists_pow_lt_of_lt_one (div_pos hΛ0 hB'0) hr1
  set T₀ := n + d₀ + 1 with hT₀
  have hdT : d₀ < T₀ := by omega
  set φT := MvPowerSeries.truncTotal T₀ φ
  set ψT := MvPowerSeries.truncTotal T₀ ψ
  set ΘT : MvPolynomial σ F := ∑ i ∈ Finset.range (D + 1),
    MvPolynomial.C (μ.coeff i) * φT ^ i * ψT ^ (D - i) with hΘT
  have hφT : ∀ I, v (φT.coeff I) ≤ B' := by
    intro I
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs
    · exact le_trans (hφ I) (le_max_left _ _)
    · simp
  have hψT : ∀ I, v (ψT.coeff I) ≤ B' := by
    intro I
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs
    · exact le_trans (hψ I) (le_max_left _ _)
    · simp
  have hΘTB : ∀ I, v (ΘT.coeff I) ≤ B' ^ D := by
    intro I
    rw [hΘT, MvPolynomial.coeff_sum]
    refine Valuation.map_sum_le _ fun i hi => ?_
    have hi' : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hC : ∀ J, v ((MvPolynomial.C (μ.coeff i) : MvPolynomial σ F).coeff J) ≤ 1 := by
      intro J
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hμ i
      · simp
    have := valuation_mvPolynomial_coeff_mul_le
      (valuation_mvPolynomial_coeff_mul_le hC (valuation_mvPolynomial_coeff_pow_le hφT i))
      (valuation_mvPolynomial_coeff_pow_le hψT (D - i)) I
    rwa [one_mul, ← pow_add, Nat.add_sub_cancel' hi'] at this
  have hΘTlow : ∀ I, I.degree < T₀ → ΘT.coeff I =
      MvPowerSeries.coeff I (∑ i ∈ Finset.range (D + 1),
        MvPowerSeries.C (μ.coeff i) * φ ^ i * ψ ^ (D - i)) := by
    intro I hI
    have hmem : ((ΘT : MvPolynomial σ F) : MvPowerSeries σ F) -
        ∑ i ∈ Finset.range (D + 1), MvPowerSeries.C (μ.coeff i) * φ ^ i * ψ ^ (D - i) ∈
        lowIdeal σ F T₀ := by
      rw [← Ideal.Quotient.eq]
      have e1 := Ideal.Quotient.eq.2 (truncTotal_sub_mem_lowIdeal T₀ φ)
      have e2 := Ideal.Quotient.eq.2 (truncTotal_sub_mem_lowIdeal T₀ ψ)
      have hcoe : ((ΘT : MvPolynomial σ F) : MvPowerSeries σ F) =
          ∑ i ∈ Finset.range (D + 1), MvPowerSeries.C (μ.coeff i) *
            (φT : MvPowerSeries σ F) ^ i * (ψT : MvPowerSeries σ F) ^ (D - i) := by
        rw [hΘT]
        refine (map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := F)) _ _).trans ?_
        simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_mul,
          MvPolynomial.coe_pow, MvPolynomial.coe_C]
      rw [hcoe]
      simp only [map_sum, map_mul, map_pow]
      rw [e1, e2]
    have := hmem I hI
    rwa [map_sub, sub_eq_zero, MvPolynomial.coeff_coe] at this
  -- the maximum modulus point
  obtain ⟨γ, hγT, hγ⟩ := exists_le_valuation_eval hT hT1 hT2 ψT hρ0
  set c : σ → F := fun i => ρ * γ i with hc
  have hcr : ∀ i, v (c i) ≤ r := fun i => by
    rw [hc, map_mul, hvρ]
    exact mul_le_of_le_one_right (zero_le) (hT1 _ (hγT i))
  have hψc : m₁ * r ^ d₀ ≤ v (MvPolynomial.eval c ψT) := by
    have := hγ I₀
    rwa [MvPowerSeries.coeff_truncTotal _ hdT, hvρ] at this
  have hΘc : v (MvPolynomial.eval c ΘT) < Λ := by
    refine valuation_eval_lt ΘT hcr hΛ0.ne' fun I => ?_
    by_cases hI : I.degree < T₀
    · rw [hΘTlow I hI]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le) (pow_le_one₀ (zero_le) hr1.le))
        (lt_of_le_of_lt (hΘ I) hNΛ)
    · push Not at hI
      calc v (ΘT.coeff I) * r ^ I.degree ≤ B' ^ D * r ^ n :=
            mul_le_mul' (hΘTB I) (pow_le_pow_of_le_one (zero_le) hr1.le (by omega))
        _ < Λ := by
          rw [mul_comm]
          exact (lt_div_iff₀ hB'0).1 hn
  -- the value of `μ`
  set b := MvPolynomial.eval c ψT with hb
  have hbD : Λ ≤ v (b ^ D) := by
    rw [map_pow]
    exact pow_le_pow_left' hψc D
  have hbD0 : b ^ D ≠ 0 := fun h => hΛ0.ne' (le_antisymm (by simpa [h] using hbD) (zero_le))
  refine ⟨MvPolynomial.eval c φT / b, ?_⟩
  have key := eval_div_mul_pow μ (a := MvPolynomial.eval c φT) hbD0
  have hΘe : MvPolynomial.eval c ΘT =
      ∑ i ∈ Finset.range (D + 1), μ.coeff i * MvPolynomial.eval c φT ^ i * b ^ (D - i) := by
    simp [hΘT, hb, map_sum]
  rw [← hΘe] at key
  have hlt : v (μ.eval (MvPolynomial.eval c φT / b)) * v (b ^ D) < v (b ^ D) := by
    rw [← map_mul, key]
    exact lt_of_lt_of_le hΘc hbD
  exact (mul_lt_iff_lt_one_left (lt_of_lt_of_le hΛ0 hbD)).1 hlt

end Main

end Polydisc

end Singularity
