/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassIdeal
import Singularity.Control.LogMonomialClosure
import Mathlib.RingTheory.Binomial

/-!
# Scaled translations of a homogeneous chart and monomial valuations

This file proves the Gauss step of part (A) of item PC.4s.3c of issue #1432 (comments 7613808255
and 7629060048): a scaled translation `θ_λ` of a homogeneous chart moves the ideals of a monomial
valuation `w = v_ℓ` to the ideals of the monomial valuation with the weight of `T` rescaled. In
other words, `sup_k w(coeff_k θ_λ f)` is the monomial valuation `v_ℓ'` of `f`.

## The setting

As in `Singularity.Frames.WallChart`, `D` is a graded subring of `F[t, t⁻¹]`, `y` is a prime of `D`
and `R = D_y`. A homogeneous chart `Ch` at `y` has monomials `e^a = κ_a t^{deg a}`. The base field
`𝕜` of `R` is as in `Singularity.LogChart.level_mul`.

A scaled translation (`IsScaledTranslation c Θ`) is a ring map `Θ : R → R⟦X⟧` with
`Θ(κ t^n) = κ t^n (1 + λ X)^n`, where `λ = c / t`. Its coefficients are
`coeff_k Θ(κ t^n) = binom(n, k) c^k κ t^{n - k}`, and these are fractions of `D`. This is the
substitution `t ↦ t + c X`.

Let `ℓ` be a positive form on the monoid of the chart and `m ≥ 0`. The exact level of `λ` is
`m`: `v_ℓ(c^k κ t^{d - k}) + k m = v_ℓ(κ t^d)` for every nonzero fraction `κ t^d`. The rescaled
form is `ℓ' = ℓ - m deg` (`HomChart.shiftForm`). It is only nonnegative on the monoid.

## Main results

* `Singularity.WallQuotient.coeff_mem_formIdeal_of_mem`: if `q ∈ J_ℓ'(t)`, then every coefficient
  of `Θ q` lies in `J_ℓ(t)`.
* `Singularity.WallQuotient.mem_formIdeal_of_forall_coeff_mem`: if every coefficient of `Θ q` lies
  in `J_ℓ(t)`, then `q ∈ J_ℓ'(t)`.

## The proof

When `m > 0`, every nonzero fraction `κ t^d` has `d ≥ 0` (`deg_nonneg_of_isFrac`). Otherwise
`binom(d, k)` is nonzero in `F` for infinitely many `k`, by the Vandermonde identity for
`binom(d + |d|, k)`. For those `k`, the level of `c^k κ t^{d - k}` is `v_ℓ(κ t^d) - k m`, which is
negative for large `k`.

For the first statement, it is enough to treat a monomial `e^a` with `ℓ'(a) ≥ t`. Its coefficient
`binom(deg a, k) c^k κ_a t^{deg a - k}` has level `ℓ(a) - k m`, and `binom(deg a, k) = 0` unless
`k ≤ deg a`. So the level is at least `ℓ(a) - m deg a = ℓ'(a) ≥ t`.

For the second statement, write `q = ∑_n κ_n t^n / s` over the homogeneous components of its
numerator. The case `m = 0` is the coefficient `k = 0`. For `m > 0`, induct on the top degree
`K ≥ 0`. The coefficient of `X^K` in `Θ q` is `c^K κ_K t^0`, since `binom(n, K) = 0` for
`0 ≤ n < K`. So the level of `κ_K t^K` is at least `t + K m`. Expanding `κ_K t^K` over the
monomials `e^a` with `ℓ(a) ≥ t + K m` gives `κ_K t^K ∈ J_ℓ'(t)`, because the cofactors have
degrees `K - deg a ≥ 0`. By the first statement, the coefficients of `Θ(κ_K t^K)` lie in `J_ℓ(t)`,
so the lower part of `q` satisfies the hypothesis, and the induction goes on.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial

namespace Singularity.WallQuotient

universe u

section Binomial

/-- For `n < 0`, the binomial coefficients `binom(n, k)` are nonzero in `F` for arbitrarily large
`k`. -/
theorem exists_choose_ne_zero_of_neg {F : Type*} [Field F] {n : ℤ} (hn : n < 0) (K : ℕ) :
    ∃ k, K ≤ k ∧ ((Ring.choose n k : ℤ) : F) ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨N, hN⟩ := Int.exists_eq_neg_ofNat hn.le
  have hnN : n + (N : ℤ) = 0 := by omega
  have hP0 : ((Ring.choose n 0 : ℤ) : F) ≠ 0 := by simp
  have hi0 := Nat.findGreatest_spec (P := fun i ↦ ((Ring.choose n i : ℤ) : F) ≠ 0)
    (Nat.zero_le K) hP0
  set i0 := Nat.findGreatest (fun i ↦ ((Ring.choose n i : ℤ) : F) ≠ 0) K
  have hgt : ∀ i, i0 < i → ((Ring.choose n i : ℤ) : F) = 0 := by
    intro i hi
    by_cases hiK : i ≤ K
    · by_contra hne
      exact Nat.findGreatest_is_greatest hi hiK hne
    · exact h i (by omega)
  have hV := Ring.add_choose_eq (r := n) (s := (N : ℤ)) (i0 + N) (Commute.all _ _)
  rw [hnN, Ring.choose_zero_pos ℤ (by omega)] at hV
  have hV' := congrArg (fun z : ℤ ↦ (z : F)) hV
  simp only [Int.cast_zero, Int.cast_sum, Int.cast_mul] at hV'
  rw [Finset.sum_eq_single (i0, N)] at hV'
  · dsimp only at hV'
    rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one, mul_one] at hV'
    exact hi0 hV'.symm
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    dsimp only at hij ⊢
    rcases lt_trichotomy i i0 with hlt | heq | hgt'
    · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · subst heq
      have hj : j = N := by omega
      subst hj
      exact (hne rfl).elim
    · rw [hgt i hgt', zero_mul]
  · intro hmem
    exact (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

end Binomial

variable {F : Type u} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

omit [y.IsPrime] in
theorem C_intCast_mul_T_zero_mem (b : ℤ) : C (b : F) * T 0 ∈ D := by
  rw [T_zero, mul_one, map_intCast]
  exact intCast_mem D b

section Cancel

variable (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 (Localization.AtPrime y)]
include 𝕜

/-- An integer that is nonzero in `F` lies outside `y`, when `D_y` contains a field. -/
theorem intCast_notMem {b : ℤ} (hb : (b : F) ≠ 0) : (b : D) ∉ y := by
  intro hmem
  have h1 : algebraMap D (Localization.AtPrime y) (b : D) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime y) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y) y _).mpr hmem
  rw [map_intCast] at h1
  have hR : (b : Localization.AtPrime y) ≠ 0 := by
    intro h0
    have hD : (b : D) = 0 := IsLocalization.injective (Localization.AtPrime y)
      y.primeCompl_le_nonZeroDivisors (by rw [map_intCast, h0, map_zero])
    have h2 : (C (b : F) * T 0 : F[T;T⁻¹]) = 0 := by
      rw [T_zero, mul_one, map_intCast]
      simpa using congrArg Subtype.val hD
    have := congrArg (fun f : F[T;T⁻¹] ↦ f.coeff 0) h2
    simp only [coeff_C_mul_T] at this
    exact hb (this.trans (by simp))
  have hk : (b : 𝕜) ≠ 0 := fun h0 ↦
    hR (by rw [← map_intCast (algebraMap 𝕜 (Localization.AtPrime y)), h0, map_zero])
  have hu : IsUnit (b : Localization.AtPrime y) := by
    rw [← map_intCast (algebraMap 𝕜 (Localization.AtPrime y))]
    exact hk.isUnit.map _
  exact (IsLocalRing.mem_maximalIdeal _).mp h1 hu

/-- A factor `b` that is nonzero in `F` cancels from a fraction. -/
theorem IsFrac.of_intCast_mul {b : ℤ} (hb : (b : F) ≠ 0) {κ : F} {e : ℤ}
    (h : IsFrac D y ((b : F) * κ) e) : IsFrac D y κ e := by
  obtain ⟨s, hs, c, e', hsc, hn⟩ := h
  refine ⟨s * (b : D), fun hm ↦ (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hs
    (intCast_notMem 𝕜 hb), c * b, e', ?_, ?_⟩
  · rw [MulMemClass.coe_mul, hsc, SubringClass.coe_intCast, ← map_intCast (C : F →+* F[T;T⁻¹]),
      map_mul]
    ring
  · rwa [mul_assoc]

end Cancel

/-- `Θ` is a scaled translation of `D_y` with constant `c`: `Θ(κ t^n) = κ t^n (1 + λ X)^n` with
`λ = c / t`, that is, the substitution `t ↦ t + c X`. The coefficients
`binom(n, k) c^k κ t^{n - k}` are fractions of `D`. -/
def IsScaledTranslation (c : F)
    (Θ : Localization.AtPrime y →+* PowerSeries (Localization.AtPrime y)) : Prop :=
  ∀ κ (n : ℤ), IsFrac D y κ n → ∀ k : ℕ,
    IsFrac D y ((Ring.choose n k : ℤ) * c ^ k * κ) (n - k) ∧
      PowerSeries.coeff k (Θ (frac D y κ n)) = frac D y ((Ring.choose n k : ℤ) * c ^ k * κ) (n - k)

namespace HomChart

variable {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π)

/-- The rescaled form `ℓ' = ℓ - m deg`. -/
def shiftForm (ℓ : Fin Ch.chart.rank → ℤ) (m : ℕ) : Fin Ch.chart.rank → ℤ :=
  fun i ↦ ℓ i - m * Ch.deg (Pi.single i 1)

theorem shiftForm_dotProduct (ℓ : Fin Ch.chart.rank → ℤ) (m : ℕ) (a : Fin Ch.chart.rank → ℤ) :
    Ch.shiftForm ℓ m ⬝ᵥ a = ℓ ⬝ᵥ a - m * Ch.deg a := by
  have hdeg : Ch.deg a = ∑ i, a i * Ch.deg (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (Pi.single i (a i) : Fin Ch.chart.rank → ℤ) = a i • Pi.single i 1 by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj], map_zsmul, smul_eq_mul]
  rw [hdeg, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [shiftForm]
  ring

end HomChart

variable {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π)
  (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 (Localization.AtPrime y)]
  {ℓ : Fin Ch.chart.rank → ℤ} {m : ℕ} {c : F}
  {Θ : Localization.AtPrime y →+* PowerSeries (Localization.AtPrime y)}

include 𝕜

/-- When `m > 0`, every nonzero fraction `κ t^d` has `d ≥ 0`. -/
theorem deg_nonneg_of_isFrac (hΘ : IsScaledTranslation c Θ)
    (hcl : ∀ (κ : F) (d : ℤ) (k : ℕ), κ ≠ 0 → IsFrac D y κ d → IsFrac D y (c ^ k * κ) (d - k) →
      Ch.chart.level ℓ (frac D y (c ^ k * κ) (d - k)) + k * m = Ch.chart.level ℓ (frac D y κ d))
    (hm : 0 < m) {κ : F} {d : ℤ} (hκ : κ ≠ 0) (h : IsFrac D y κ d) : 0 ≤ d := by
  by_contra hd
  obtain ⟨k, hk, hb⟩ := exists_choose_ne_zero_of_neg (F := F) (not_le.mp hd)
    ((Ch.chart.level ℓ (frac D y κ d)).toNat + 1)
  have h1 := (hΘ κ d h k).1
  rw [mul_assoc] at h1
  have h3 := hcl κ d k hκ h (IsFrac.of_intCast_mul 𝕜 hb h1)
  have h4 := LogChart.level_nonneg (C := Ch.chart) (ℓ := ℓ) (frac D y (c ^ k * κ) (d - k))
  have h5 := Int.self_le_toNat (Ch.chart.level ℓ (frac D y κ d))
  have hkm : (k : ℤ) ≤ k * m := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have : ((Ch.chart.level ℓ (frac D y κ d)).toNat : ℤ) + 1 ≤ k := by exact_mod_cast hk
  linarith

/-- A fraction `κ t^j` of level at least `t + j m` lies in `J_ℓ'(t)`. -/
theorem frac_mem_shiftForm (hD : IsGraded D) (hΘ : IsScaledTranslation c Θ)
    (hcl : ∀ (κ : F) (d : ℤ) (k : ℕ), κ ≠ 0 → IsFrac D y κ d → IsFrac D y (c ^ k * κ) (d - k) →
      Ch.chart.level ℓ (frac D y (c ^ k * κ) (d - k)) + k * m = Ch.chart.level ℓ (frac D y κ d))
    (hm : 0 < m) {κ : F} {j t : ℤ} (h : IsFrac D y κ j)
    (hx : frac D y κ j ∈ Ch.chart.formIdeal ℓ (t + j * m)) :
    frac D y κ j ∈ Ch.chart.formIdeal (Ch.shiftForm ℓ m) t := by
  classical
  have hspan : Ch.chart.formIdeal ℓ (t + j * m) = Ideal.span (Set.range
      fun i : Ch.chart.formSet ℓ (t + j * m) ↦ frac D y (Ch.coef i) (Ch.deg i)) := by
    unfold LogChart.formIdeal LogChart.monoIdeal
    rw [Set.image_eq_range]
    simp only [Ch.mono_eq]
  rw [hspan] at hx
  obtain ⟨S, μ, hμ, hκ⟩ := exists_expansion hD
    (fun i : Ch.chart.formSet ℓ (t + j * m) ↦ Ch.coef i) (fun i ↦ Ch.deg i)
    (fun i ↦ Ch.isFrac_coef i) h hx
  have hterm : ∀ i : Ch.chart.formSet ℓ (t + j * m), IsFrac D y (Ch.coef i * μ i) j :=
    fun i ↦ ((Ch.isFrac_coef i).mul (hμ i)).of_eq rfl (by ring)
  rw [hκ, frac_sum S hterm]
  refine sum_mem fun i _ ↦ ?_
  rw [frac_mul_of_eq (Ch.isFrac_coef i) (hμ i) (by ring), ← Ch.mono_eq]
  by_cases h0 : μ i = 0
  · rw [h0, frac_zero, mul_zero]
    exact zero_mem _
  have hd := deg_nonneg_of_isFrac Ch 𝕜 hΘ hcl hm h0 (hμ i)
  refine Ideal.mul_mem_right _ _ (LogChart.mono_mem_formIdeal ?_)
  have hi : t + j * m ≤ ℓ ⬝ᵥ (((i : Ch.chart.monoid)) : Fin Ch.chart.rank → ℤ) := i.2
  rw [HomChart.shiftForm_dotProduct]
  have : (0 : ℤ) ≤ m := by positivity
  nlinarith

variable [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing D]

/-- The coefficients of `Θ(e^a)` for a monomial with `ℓ'(a) ≥ t` lie in `J_ℓ(t)`. -/
theorem coeff_mono_mem_formIdeal (hℓ : ∀ a ∈ Ch.chart.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a)
    (hΘ : IsScaledTranslation c Θ)
    (hcl : ∀ (κ : F) (d : ℤ) (k : ℕ), κ ≠ 0 → IsFrac D y κ d → IsFrac D y (c ^ k * κ) (d - k) →
      Ch.chart.level ℓ (frac D y (c ^ k * κ) (d - k)) + k * m = Ch.chart.level ℓ (frac D y κ d))
    {t : ℤ} (a : Ch.chart.monoid)
    (ha : t ≤ Ch.shiftForm ℓ m ⬝ᵥ (a : Fin Ch.chart.rank → ℤ)) (k : ℕ) :
    PowerSeries.coeff k (Θ (Ch.chart.mono a)) ∈ Ch.chart.formIdeal ℓ t := by
  have hκ : Ch.coef a ≠ 0 := fun h0 ↦
    LogChart.mono_ne_zero (C := Ch.chart) a (by rw [Ch.mono_eq, h0, frac_zero])
  obtain ⟨hf, he⟩ := hΘ _ _ (Ch.isFrac_coef a) k
  rw [Ch.mono_eq, he]
  by_cases hb : ((Ring.choose (Ch.deg a) k : ℤ) : F) = 0
  · rw [hb, zero_mul, zero_mul, frac_zero]
    exact zero_mem _
  rw [mul_assoc] at hf ⊢
  have hz := IsFrac.of_intCast_mul 𝕜 hb hf
  rw [frac_mul_of_eq (isFrac_of_mem (C_intCast_mul_T_zero_mem _)) hz (zero_add _)]
  refine Ideal.mul_mem_left _ _ ?_
  by_cases hz0 : frac D y (c ^ k * Ch.coef a) (Ch.deg a - k) = 0
  · rw [hz0]
    exact zero_mem _
  have hlev := hcl _ _ k hκ (Ch.isFrac_coef a) hz
  rw [← Ch.mono_eq, LogChart.level_mono 𝕜 hℓ a] at hlev
  have hdeg : (k : ℤ) * m ≤ m * Ch.deg a := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    have h0 := deg_nonneg_of_isFrac Ch 𝕜 hΘ hcl hm hκ (Ch.isFrac_coef a)
    have hk : (k : ℤ) ≤ Ch.deg a := by
      by_contra hlt
      apply hb
      obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hN, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have : (0 : ℤ) ≤ m := by positivity
    nlinarith
  refine LogChart.formIdeal_anti ?_ (LogChart.level_spec hℓ 𝕜 hz0).1
  rw [HomChart.shiftForm_dotProduct] at ha
  linarith

/-- **The easy direction.** If `q ∈ J_ℓ'(t)`, then every coefficient of `Θ q` lies in `J_ℓ(t)`. -/
theorem coeff_mem_formIdeal_of_mem (hℓ : ∀ a ∈ Ch.chart.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a)
    (hΘ : IsScaledTranslation c Θ)
    (hcl : ∀ (κ : F) (d : ℤ) (k : ℕ), κ ≠ 0 → IsFrac D y κ d → IsFrac D y (c ^ k * κ) (d - k) →
      Ch.chart.level ℓ (frac D y (c ^ k * κ) (d - k)) + k * m = Ch.chart.level ℓ (frac D y κ d))
    {q : Localization.AtPrime y} {t : ℤ} (hq : q ∈ Ch.chart.formIdeal (Ch.shiftForm ℓ m) t) :
    ∀ k : ℕ, PowerSeries.coeff k (Θ q) ∈ Ch.chart.formIdeal ℓ t := by
  unfold LogChart.formIdeal LogChart.monoIdeal Ideal.span at hq
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact coeff_mono_mem_formIdeal Ch 𝕜 hℓ hΘ hcl a ha
  | zero =>
    intro k
    rw [map_zero, map_zero]
    exact zero_mem _
  | add x z _ _ hx hz =>
    intro k
    rw [map_add, map_add]
    exact add_mem (hx k) (hz k)
  | smul r x _ hx =>
    intro k
    rw [smul_eq_mul, map_mul, PowerSeries.coeff_mul]
    exact sum_mem fun p _ ↦ Ideal.mul_mem_left _ _ (hx p.2)

omit [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] in
/-- The top step: if `c^K κ t^0` lies in `J_ℓ(t)`, then `κ t^K` lies in `J_ℓ'(t)`. -/
theorem frac_mem_shiftForm_of_top (hD : IsGraded D)
    (hℓ : ∀ a ∈ Ch.chart.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) (hΘ : IsScaledTranslation c Θ)
    (hcl : ∀ (κ : F) (d : ℤ) (k : ℕ), κ ≠ 0 → IsFrac D y κ d → IsFrac D y (c ^ k * κ) (d - k) →
      Ch.chart.level ℓ (frac D y (c ^ k * κ) (d - k)) + k * m = Ch.chart.level ℓ (frac D y κ d))
    (hm : 0 < m) {κ : F} {K : ℕ} {t : ℤ} (hκ : κ ≠ 0) (h : IsFrac D y κ K)
    (hz' : IsFrac D y (c ^ K * κ) (K - K))
    (hz : frac D y (c ^ K * κ) (K - K) ∈ Ch.chart.formIdeal ℓ t) :
    frac D y κ K ∈ Ch.chart.formIdeal (Ch.shiftForm ℓ m) t := by
  have hlev := hcl κ K K hκ h hz'
  have hx0 : frac D y κ K ≠ 0 := fun h0 ↦
    hκ (frac_injective h (isFrac_zero _) (by rw [h0, frac_zero]))
  by_cases hz0 : frac D y (c ^ K * κ) (K - K) = 0
  · exfalso
    have hc : c ^ K * κ = 0 := frac_injective hz' (isFrac_zero _) (by rw [hz0, frac_zero])
    have hcK : c ^ K = 0 := (mul_eq_zero.mp hc).resolve_right hκ
    have hc0 : c = 0 := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · rw [hK, pow_zero] at hcK
        exact absurd hcK one_ne_zero
      · exact (pow_eq_zero_iff hK.ne').mp hcK
    have e1 := hcl κ K 1 hκ h (by rw [hc0, pow_one, zero_mul]; exact isFrac_zero _)
    have e2 := hcl κ K 2 hκ h (by rw [hc0, zero_pow two_ne_zero, zero_mul]; exact isFrac_zero _)
    rw [hc0, pow_one, zero_mul, frac_zero] at e1
    rw [hc0, zero_pow two_ne_zero, zero_mul, frac_zero] at e2
    push_cast at e1 e2
    omega
  have h1 := LogChart.le_level hℓ 𝕜 hz0 hz
  refine frac_mem_shiftForm Ch 𝕜 hD hΘ hcl hm h
    (LogChart.formIdeal_anti ?_ (LogChart.level_spec hℓ 𝕜 hx0).1)
  linarith

/-- The Gauss direction for a sum of fractions `∑_n κ_n t^n`. -/
theorem sum_mem_formIdeal_of_forall_coeff_mem (hD : IsGraded D)
    (hℓ : ∀ a ∈ Ch.chart.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) (hΘ : IsScaledTranslation c Θ)
    (hcl : ∀ (κ : F) (d : ℤ) (k : ℕ), κ ≠ 0 → IsFrac D y κ d → IsFrac D y (c ^ k * κ) (d - k) →
      Ch.chart.level ℓ (frac D y (c ^ k * κ) (d - k)) + k * m = Ch.chart.level ℓ (frac D y κ d))
    {t : ℤ} (s : Finset ℤ) (κ : ℤ → F) (hs : ∀ n ∈ s, IsFrac D y (κ n) n)
    (h : ∀ k : ℕ, PowerSeries.coeff k (Θ (∑ n ∈ s, frac D y (κ n) n)) ∈ Ch.chart.formIdeal ℓ t) :
    ∑ n ∈ s, frac D y (κ n) n ∈ Ch.chart.formIdeal (Ch.shiftForm ℓ m) t := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hℓ' : Ch.shiftForm ℓ 0 = ℓ := by
      ext i
      simp [HomChart.shiftForm]
    rw [hℓ']
    convert h 0 using 1
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [(hΘ _ _ (hs n hn) 0).2, Ring.choose_zero_right, Int.cast_one, pow_zero, one_mul, one_mul,
      Nat.cast_zero, sub_zero]
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert N s hlt ih =>
    have hN : N ∉ s := fun hN ↦ lt_irrefl N (hlt N hN)
    rw [Finset.forall_mem_insert] at hs
    rw [Finset.sum_insert hN] at h ⊢
    by_cases hκN : κ N = 0
    · rw [hκN, frac_zero, zero_add] at h ⊢
      exact ih hs.2 h
    have hN0 := deg_nonneg_of_isFrac Ch 𝕜 hΘ hcl hm hκN hs.1
    obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hN0
    have hlow : ∀ n ∈ s, PowerSeries.coeff K (Θ (frac D y (κ n) n)) = 0 := by
      intro n hn
      rw [(hΘ _ _ (hs.2 n hn) K).2]
      by_cases h0 : κ n = 0
      · rw [h0, mul_zero, frac_zero]
      have hn0 := deg_nonneg_of_isFrac Ch 𝕜 hΘ hcl hm h0 (hs.2 n hn)
      obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hn0
      have := hlt _ hn
      rw [Ring.choose_natCast (R := ℤ), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        Int.cast_zero,
        zero_mul, zero_mul, frac_zero]
    have htop := hΘ _ _ hs.1 K
    rw [Ring.choose_natCast (R := ℤ), Nat.choose_self, Nat.cast_one, Int.cast_one, one_mul] at htop
    have hz : frac D y (c ^ K * κ K) (K - K) ∈ Ch.chart.formIdeal ℓ t := by
      have := h K
      rw [map_add, map_add, map_sum, map_sum, Finset.sum_eq_zero hlow, add_zero, htop.2] at this
      exact this
    have hx := frac_mem_shiftForm_of_top Ch 𝕜 hD hℓ hΘ hcl hm hκN hs.1 htop.1 hz
    refine add_mem hx (ih hs.2 fun k ↦ ?_)
    have h1 := coeff_mem_formIdeal_of_mem Ch 𝕜 hℓ hΘ hcl hx k
    have h2 := h k
    rw [map_add, map_add] at h2
    simpa using sub_mem h2 h1

/-- **The Gauss direction.** If every coefficient of `Θ q` lies in `J_ℓ(t)`, then
`q ∈ J_ℓ'(t)`. -/
theorem mem_formIdeal_of_forall_coeff_mem (hD : IsGraded D)
    (hℓ : ∀ a ∈ Ch.chart.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) (hΘ : IsScaledTranslation c Θ)
    (hcl : ∀ (κ : F) (d : ℤ) (k : ℕ), κ ≠ 0 → IsFrac D y κ d → IsFrac D y (c ^ k * κ) (d - k) →
      Ch.chart.level ℓ (frac D y (c ^ k * κ) (d - k)) + k * m = Ch.chart.level ℓ (frac D y κ d))
    {q : Localization.AtPrime y} {t : ℤ}
    (h : ∀ k : ℕ, PowerSeries.coeff k (Θ q) ∈ Ch.chart.formIdeal ℓ t) :
    q ∈ Ch.chart.formIdeal (Ch.shiftForm ℓ m) t := by
  obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl q
  dsimp only
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  refine Ideal.mul_mem_right _ _ ?_
  have hcoef : ∀ k : ℕ, PowerSeries.coeff k (Θ (algebraMap D (Localization.AtPrime y) d)) ∈
      Ch.chart.formIdeal ℓ t := by
    intro k
    rw [← IsLocalization.mk'_spec (Localization.AtPrime y) d s, map_mul, PowerSeries.coeff_mul]
    exact sum_mem fun p _ ↦ Ideal.mul_mem_right _ _ (h p.1)
  have hd : algebraMap D (Localization.AtPrime y) d =
      ∑ n ∈ (d : F[T;T⁻¹]).coeff.support, frac D y ((d : F[T;T⁻¹]).coeff n) n := by
    have : d = ∑ n ∈ (d : F[T;T⁻¹]).coeff.support, (⟨_, hD d d.2 n⟩ : D) :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_components _).symm)
    conv_lhs => rw [this]
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ (frac_of_mem _).symm
  rw [hd] at hcoef ⊢
  exact sum_mem_formIdeal_of_forall_coeff_mem Ch 𝕜 hD hℓ hΘ hcl (d : F[T;T⁻¹]).coeff.support
    (fun n ↦ (d : F[T;T⁻¹]).coeff n) (fun n _ ↦ isFrac_of_mem (hD d d.2 n)) hcoef

end Singularity.WallQuotient
