/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.SncLogRegular
import Singularity.Surface.Blowup.IdealChart
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Proposition 6.3.7: the charts of the blowup of a stratum

Proposition 6.3.7 of Volume 10 of the handbook, the chart algebra of its proof. Let `R` be a regular local ring with regular system of parameters `z_1, ..., z_d`, and blow up the stratum `(z_1, ..., z_s)`. The chart for `z_1` is `B = R[z_2/z_1, ..., z_s/z_1] ⊆ R_{z_1}` (`Singularity.idealChart`), with `T_j = z_j/z_1`.

* Step 1 of the proof says that `B` is the expected ring `R[T_2, ..., T_s]/(z_1 T_j - z_j)`. Here it is proved for `s = 2`, that is, for a stratum of codimension two, and for any ring `A` and elements `a, b` such that `a` is a nonzerodivisor and `b` is a nonzerodivisor modulo `a`: the map `A[X] → A_a`, `X ↦ b/a`, has image the chart `A[b/a]` and kernel `(aX - b)`.
* Part 3 and Step 3 rest on the identity `∏ z_j^{e_j} = z_1^{e_1 + ⋯ + e_s} ∏_{j ≤ s} T_j^{e_j} ∏_{j > s} z_j^{e_j}` in the chart (`Singularity.algebraMap_prod_pow_eq_idealChart`). So a monomial in the `z_j` is a monomial in `z_1`, the `T_j` and the `z_j` with `j > s`, and `z_1 ⋯ z_r = z_1^s T_2 ⋯ T_s z_{s+1} ⋯ z_r`.

Part 1 in its local form, that `R/(z_1, ..., z_s)` is a regular local ring of dimension `d - s`, is `Singularity.Algebra.isRegularLocalRing_quotient_span_range`.

## The proof of Step 1 for `s = 2`

Let `L = (aX - b)`. As in Proposition 6.1.5, each `F` satisfies `a^d F ≡ c` modulo `L` with `a^d F(b/a) = c` in `A_a` (`Singularity.exists_pow_mul_sub_C_mem_span_C_mul_X_sub_C`). If `F(b/a) = 0`, then `a^M c = 0`, so `a^N F ∈ L` for some `N`. The book shows that `a` is a nonzerodivisor on `A[X]/L` by localizing and permuting a regular sequence. For one variable there is a direct argument (`Singularity.mem_span_C_mul_X_sub_C_of_C_mul_mem`): if `aF = (aX - b)G`, then comparing coefficients gives `b G_n ∈ (a)`, so `G = aH`, and cancelling `a` gives `F = (aX - b)H`.

## What is not proved

* Step 1 for `s ≥ 3`. The book localizes `R[T]` at a prime and permutes the regular sequence `z_1, z_1 T_2 - z_2, ..., z_1 T_s - z_s`.
* Step 2, that `B` is regular. It needs that the localizations of a polynomial ring over a regular local ring are regular, which is not in Mathlib or the library.
* The scheme statements of parts 1 to 3, which need flat base change of blowups (Theorem 6.1.3) to pass from the stalk to the scheme.
* Part 4, which the book cites from [Gow05].

## Main results

* `Singularity.stratumChartMap`: the map `A[X] → A_a`, `X ↦ b/a`.
* `Singularity.range_stratumChartMap`: its image is the chart `A[(a, b)/a]`.
* `Singularity.ker_stratumChartMap`: Step 1 for `s = 2`, its kernel is `(aX - b)`.
* `Singularity.ker_stratumChartMap_of_span_eq_maximalIdeal`: the same for two members of a regular system of parameters.
* `Singularity.algebraMap_prod_pow_eq_idealChart`: the monomial identity of part 3 and Step 3.
-/

open Polynomial Ideal

namespace Singularity

section OneStep

variable {A : Type*} [CommRing A] {a b : A}

/-- Let `a` be a nonzerodivisor and `b` a nonzerodivisor modulo `a`. Then `a` is a nonzerodivisor on `A[X]/(aX - b)`: if `aF ∈ (aX - b)`, then `F ∈ (aX - b)`. -/
theorem mem_span_C_mul_X_sub_C_of_C_mul_mem (ha : a ∈ nonZeroDivisors A)
    (hb : ∀ x, b * x ∈ span {a} → x ∈ span {a}) {F : A[X]}
    (hF : C a * F ∈ span {C a * X - C b}) : F ∈ span {C a * X - C b} := by
  obtain ⟨G, hG⟩ := mem_span_singleton'.1 hF
  have hGa : G ∈ Ideal.map C (span {a}) := by
    refine mem_map_C_iff.2 fun n => hb _ ?_
    have h := congrArg (coeff · n) hG
    have h' : G * (C a * X - C b) = C a * (G * X) - C b * G := by ring
    simp only [h', coeff_sub, coeff_C_mul] at h
    exact mem_span_singleton'.2 ⟨(G * X).coeff n - F.coeff n, by linear_combination h⟩
  rw [map_span, Set.image_singleton, mem_span_singleton'] at hGa
  obtain ⟨H, rfl⟩ := hGa
  refine mem_span_singleton'.2 ⟨H, ?_⟩
  have hCa : C a ∈ nonZeroDivisors A[X] := by
    refine mem_nonZeroDivisors_iff_right.2 fun p hp => Polynomial.ext fun n => ?_
    have h := congrArg (coeff · n) hp
    simp only [coeff_mul_C, coeff_zero] at h
    exact mem_nonZeroDivisors_iff_right.1 ha _ h
  refine (mul_cancel_left_mem_nonZeroDivisors hCa).1 ?_
  rw [← hG]
  ring

/-- If `a^N F ∈ (aX - b)`, then `F ∈ (aX - b)`, under the hypotheses of `Singularity.mem_span_C_mul_X_sub_C_of_C_mul_mem`. -/
theorem mem_span_C_mul_X_sub_C_of_pow_mul_mem (ha : a ∈ nonZeroDivisors A)
    (hb : ∀ x, b * x ∈ span {a} → x ∈ span {a}) {N : ℕ} {F : A[X]}
    (hF : C a ^ N * F ∈ span {C a * X - C b}) : F ∈ span {C a * X - C b} := by
  induction N generalizing F with
  | zero => simpa using hF
  | succ N ih =>
    rw [pow_succ', mul_assoc] at hF
    exact ih (mem_span_C_mul_X_sub_C_of_C_mul_mem ha hb hF)

variable (a b)

/-- The map `A[X] → A_a` with `X ↦ b/a`. Its image is the chart `A[b/a]` of the blowup along `(a, b)`. -/
noncomputable def stratumChartMap : A[X] →ₐ[A] Localization.Away a :=
  aeval (algebraMap A (Localization.Away a) b * IsLocalization.Away.invSelf a)

variable {a b}

/-- The image of `A[X] → A_a`, `X ↦ b/a`, is the chart `A[(a, b)/a]`. -/
theorem range_stratumChartMap : (stratumChartMap a b).range = idealChart (span {a, b}) a := by
  rw [stratumChartMap, ← Algebra.adjoin_singleton_eq_range_aeval]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ rfl
    exact div_mem_idealChart (subset_span (Set.mem_insert_of_mem _ rfl))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, t, rfl⟩ := mem_span_pair.1 hx
    have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away a) a
    have hx : algebraMap A (Localization.Away a) (r * a + t * b) *
        IsLocalization.Away.invSelf a = algebraMap A _ r +
          algebraMap A _ t * (algebraMap A _ b * IsLocalization.Away.invSelf a) := by
      rw [map_add, map_mul, map_mul]
      linear_combination algebraMap A (Localization.Away a) r * hu
    dsimp only
    rw [hx]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ r) (Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ t) (Algebra.subset_adjoin rfl))

/-- For each `F` there are `d` and `c ∈ A` with `a^d F ≡ c` modulo `(aX - b)` and `a^d F(b/a) = c` in `A_a`. -/
theorem exists_pow_mul_sub_C_mem_span_C_mul_X_sub_C (F : A[X]) :
    ∃ (d : ℕ) (c : A), C a ^ d * F - C c ∈ span {C a * X - C b} ∧
      algebraMap A (Localization.Away a) a ^ d * stratumChartMap a b F = algebraMap A _ c := by
  have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away a) a
  induction F using Polynomial.induction_on with
  | C c => exact ⟨0, c, by simp, by simp [stratumChartMap]⟩
  | add p q hp hq =>
    obtain ⟨d, c, hpL, hpc⟩ := hp
    obtain ⟨e, c', hqL, hqc⟩ := hq
    refine ⟨d + e, a ^ e * c + a ^ d * c', ?_, ?_⟩
    · have h : C a ^ (d + e) * (p + q) - C (a ^ e * c + a ^ d * c') =
          C a ^ e * (C a ^ d * p - C c) + C a ^ d * (C a ^ e * q - C c') := by
        simp only [map_add, map_mul, map_pow]
        ring
      rw [h]
      exact add_mem (mul_mem_left _ _ hpL) (mul_mem_left _ _ hqL)
    · rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hpc, ← hqc]
      ring
  | monomial n c hp =>
    obtain ⟨d, c', hpL, hpc⟩ := hp
    refine ⟨d + 1, c' * b, ?_, ?_⟩
    · have h : C a ^ (d + 1) * (C c * X ^ (n + 1)) - C (c' * b) =
          (C a ^ d * (C c * X ^ n) - C c') * (C a * X) + C c' * (C a * X - C b) := by
        simp only [map_mul]
        ring
      rw [h]
      exact add_mem (mul_mem_right _ _ hpL) (mul_mem_left _ _ (mem_span_singleton_self _))
    · have hX : stratumChartMap a b (C c * X ^ (n + 1)) = stratumChartMap a b (C c * X ^ n) *
          (algebraMap A (Localization.Away a) b * IsLocalization.Away.invSelf a) := by
        rw [pow_succ, ← mul_assoc, map_mul, stratumChartMap, aeval_X]
      rw [hX, map_mul (algebraMap A _) c' b, ← hpc]
      linear_combination (algebraMap A (Localization.Away a) a ^ d *
        stratumChartMap a b (C c * X ^ n) * algebraMap A (Localization.Away a) b) * hu

/-- **Step 1 of the proof of Proposition 6.3.7 of Volume 10, for `s = 2`.** Let `a` be a nonzerodivisor and `b` a nonzerodivisor modulo `a`. The kernel of `A[X] → A[b/a] ⊆ A_a`, `X ↦ b/a`, is `(aX - b)`, so the chart is `A[X]/(aX - b)`. -/
theorem ker_stratumChartMap (ha : a ∈ nonZeroDivisors A)
    (hb : ∀ x, b * x ∈ span {a} → x ∈ span {a}) :
    RingHom.ker (stratumChartMap a b) = span {C a * X - C b} := by
  refine le_antisymm (fun F hF => ?_) (span_le.2 ?_)
  · obtain ⟨d, c, hL, hc⟩ := exists_pow_mul_sub_C_mem_span_C_mul_X_sub_C (b := b) F
    rw [RingHom.mem_ker.1 hF, mul_zero, eq_comm,
      IsLocalization.map_eq_zero_iff (Submonoid.powers a)] at hc
    obtain ⟨⟨_, M, rfl⟩, hM⟩ := hc
    have hN : C a ^ (M + d) * F ∈ span {C a * X - C b} := by
      have h : C a ^ (M + d) * F = C a ^ M * (C a ^ d * F - C c) + C (a ^ M * c) := by
        simp only [map_mul, map_pow]
        ring
      rw [h, show a ^ M * c = 0 from hM, map_zero, add_zero]
      exact mul_mem_left _ _ hL
    exact mem_span_C_mul_X_sub_C_of_pow_mul_mem ha hb hN
  · rintro _ rfl
    have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away a) a
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, stratumChartMap, aeval_X,
      aeval_C, aeval_C]
    linear_combination algebraMap A (Localization.Away a) b * hu

end OneStep

/-- **Step 1 of the proof of Proposition 6.3.7 of Volume 10, for `s = 2`**, for two members `z_i, z_j` of a regular system of parameters: the chart `R[z_j/z_i]` of the blowup of `(z_i, z_j)` is `R[X]/(z_i X - z_j)`. Here `R/(z_i)` is regular, hence a domain, and `z_j ∉ (z_i)`. -/
theorem ker_stratumChartMap_of_span_eq_maximalIdeal {R ι : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Fintype ι] {g : ι → R}
    (hg : span (Set.range g) = IsLocalRing.maximalIdeal R)
    (hd : ringKrullDim R = Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    RingHom.ker (stratumChartMap (g i) (g j)) = span {C (g i) * X - C (g j)} := by
  have := isRegularLocalRing_of_span_eq_maximalIdeal hg hd
  have := Algebra.isDomain_of_isRegularLocalRing R
  have hi := prime_of_span_eq_maximalIdeal hg hd i
  have hsub : span {g i} ≤ span (Set.range fun k : {k // k ≠ j} => g k) :=
    span_le.2 (Set.singleton_subset_iff.2 (subset_span ⟨⟨i, hij⟩, rfl⟩))
  have hji : g j ∉ span {g i} := fun h =>
    notMem_span_ne_of_span_eq_maximalIdeal hg hd j (hsub h)
  refine ker_stratumChartMap (mem_nonZeroDivisors_of_ne_zero hi.ne_zero) fun x hx => ?_
  rw [mem_span_singleton] at hx hji ⊢
  exact (hi.dvd_or_dvd hx).resolve_left hji

/-- **The monomial identity of Proposition 6.3.7 of Volume 10** (part 3 and Step 3 of the proof). In `R_f`, with `T_j = g_j/f`, a monomial `∏ g_j^{e_j}` is `f^{∑_{j ∈ S} e_j} ∏_{j ∈ S} T_j^{e_j} ∏_{j ∉ S} g_j^{e_j}`. For `f = z_1` and `S` the indices of the stratum, the `T_j` lie in the chart `R[I/z_1]` (`Singularity.div_mem_idealChart`), so a monomial in the `z_j` is a monomial in `z_1`, the `T_j` and the `z_j` with `j ∉ S`. -/
theorem algebraMap_prod_pow_eq_idealChart {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : R) (g : ι → R) (S : Finset ι) (e : ι → ℕ) :
    algebraMap R (Localization.Away f) (∏ j, g j ^ e j) =
      algebraMap R _ f ^ (∑ j ∈ S, e j) *
        (∏ j ∈ S, (algebraMap R _ (g j) * IsLocalization.Away.invSelf f) ^ e j) *
          ∏ j ∈ Sᶜ, algebraMap R _ (g j) ^ e j := by
  have hu := IsLocalization.Away.mul_invSelf (S := Localization.Away f) f
  have hS : ∏ j ∈ S, algebraMap R (Localization.Away f) (g j) ^ e j =
      algebraMap R _ f ^ (∑ j ∈ S, e j) *
        ∏ j ∈ S, (algebraMap R _ (g j) * IsLocalization.Away.invSelf f) ^ e j := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_pow]
    congr 1
    linear_combination -algebraMap R (Localization.Away f) (g j) * hu
  rw [map_prod, ← Finset.prod_mul_prod_compl S, ← hS]
  simp only [map_pow]

end Singularity
