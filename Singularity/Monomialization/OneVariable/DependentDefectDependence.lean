/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.DependentDefectGenerator

/-!
# A dependent Artin-Schreier defect extension, step 5

Example 16.1.5 of Volume 10 of the handbook, step 5. Let `E_0`, `H = k((u^{ℤ[1/p]}))`, `s`, `λ = u^{1/(p - 1)}`, `F = E_0^h(λ)` and `ϑ = s/λ` be as in `OneVariable/DependentDefectGenerator.lean`. Then `F(ϑ)/F` is a dependent Artin-Schreier defect extension (`isDependentDefect_kuhlmannTheta`): `dist(ϑ, F) ≥ |λ|^{-1} > 1`.

The book writes `f ∈ F` as `f_0 + f_1λ + ⋯ + f_{p-2}λ^{p-2}` with `f_i ∈ E_0^h`, and notes that the terms of `s - f = (s - f_0) - ∑_{i ≥ 1} f_iλ^i` have values in distinct classes modulo `ℤ[1/p]`. Here this becomes a projection: let `P` keep the terms of a series whose exponents lie in `ℤ[1/p]` (`restrictSupport`). Then

* `|P(x)| ≤ |x|` (`absVal_restrictSupport_le`);
* `P(cx) = cP(x)` for `c ∈ H` (`restrictSupport_mul_of_support_subset`);
* `P(λ^i)` is `λ^i ∈ E_0` if `p - 1` divides `i`, and `0` otherwise, since `i/(p - 1) ∈ ℤ[1/p]` only if `p - 1` divides `i` (`dvd_of_natCast_div_mem_zInvP`).

So `P` maps `F = E_0^h[λ]` into `E_0^h` (`restrictSupport_mem_of_mem_kuhlmannF`), and `P(s) = s`. For `f ∈ F`, `P(s - f) = s - P(f)` with `P(f) ∈ E_0^h`, so `|s - f| ≥ |s - P(f)| > 1` by step 2 (`one_lt_absVal_kuhlmannS_sub_of_mem_kuhlmannF`). Hence `|ϑ - c| = |s - cλ|/|λ| > |λ|^{-1}` for `c ∈ F`.

## Main definitions

* `restrictSupport G x`: the part of a series `x` with exponents in the subgroup `G` of `ℝ`.

## Main results

* `one_lt_absVal_kuhlmannS_sub_of_mem_kuhlmannF`: `|s - f| > 1` for every `f ∈ F`.
* `absVal_kuhlmannLambda_inv_le_distance` and `one_lt_distance_kuhlmannTheta`: `dist(ϑ, F) ≥ |λ|^{-1} > 1`.
* `isDependentDefect_kuhlmannTheta`: Example 16.1.5, step 5: `F(ϑ)/F` is a dependent Artin-Schreier defect extension.

## Choices

As in step 4, `Ω` is algebraically closed, which fact 4 of Example 16.1.2 (`kuhlmannBaseDefect`) needs. The book's sum over `i ≤ p - 2` needs `[F : E_0^h] = p - 1`; the projection works for any polynomial in `λ`, so only `F = E_0^h[λ]` is used.

## What is not proved

The equality `dist(ϑ, F) = |λ|^{-1}`, that is `sup ν(ϑ - F) = -1/(p - 1)`; only the bound `dist(ϑ, F) ≥ |λ|^{-1}` is proved, which gives dependence.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

section Restrict

variable {κ : Type u} [Field κ]

/-- The part of a series `x` with exponents in the subgroup `G` of `ℝ`. -/
noncomputable def restrictSupport (G : AddSubgroup ℝ) : HahnSeries ℝ κ →+ HahnSeries ℝ κ where
  toFun x := ⟨(G : Set ℝ).indicator x.coeff,
    x.isPWO_support.mono fun _ hg => (Set.indicator_apply_ne_zero.1 hg).2⟩
  map_zero' := HahnSeries.ext (funext fun _ => by simp)
  map_add' x y := by
    ext g
    change (G : Set ℝ).indicator (x + y).coeff g =
      (G : Set ℝ).indicator x.coeff g + (G : Set ℝ).indicator y.coeff g
    classical
    simp only [Set.indicator_apply, HahnSeries.coeff_add]
    split_ifs <;> simp

variable {G : AddSubgroup ℝ} {x y c : HahnSeries ℝ κ}

theorem coeff_restrictSupport (g : ℝ) :
    (restrictSupport G x).coeff g = (G : Set ℝ).indicator x.coeff g :=
  rfl

/-- The support of `P(x)` lies in `G`. -/
theorem support_restrictSupport_subset : (restrictSupport G x).support ⊆ G := fun g hg => by
  by_contra h
  exact hg (by rw [coeff_restrictSupport, Set.indicator_of_notMem h])

/-- `P(x) = x` if the support of `x` lies in `G`. -/
theorem restrictSupport_of_support_subset (h : x.support ⊆ G) : restrictSupport G x = x :=
  HahnSeries.ext (Set.indicator_eq_self.2 h)

/-- `P(x) = 0` if the support of `x` misses `G`. -/
theorem restrictSupport_eq_zero (h : ∀ g ∈ x.support, g ∉ G) : restrictSupport G x = 0 :=
  HahnSeries.ext (funext fun g => by
    rw [coeff_restrictSupport, HahnSeries.coeff_zero]
    exact Set.indicator_apply_eq_zero.2 fun hg => by
      by_contra hne
      exact h g hne hg)

/-- `ν(x) ≤ ν(P(x))` when `P(x) ≠ 0`. -/
theorem order_le_order_restrictSupport (h : restrictSupport G x ≠ 0) :
    x.order ≤ (restrictSupport G x).order := by
  have h0 : (restrictSupport G x).coeff (restrictSupport G x).order ≠ 0 :=
    fun h' => h (coeff_order_eq_zero.1 h')
  refine order_le_of_coeff_ne_zero fun hx => h0 ?_
  rw [coeff_restrictSupport, Set.indicator_apply_eq_zero]
  exact fun _ => hx

/-- `|P(x)| ≤ |x|`. -/
theorem absVal_restrictSupport_le : absVal (restrictSupport G x) ≤ absVal x := by
  by_cases h : restrictSupport G x = 0
  · rw [h, map_zero]
    exact zero_le
  have hx : x ≠ 0 := fun hx => h (by rw [hx, map_zero])
  rw [absVal_of_ne_zero h, absVal_of_ne_zero hx]
  exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (neg_le_neg
    (order_le_order_restrictSupport h)))

/-- `P(cx) = cP(x)` if the support of `c` lies in `G`. -/
theorem restrictSupport_mul_of_support_subset (hc : c.support ⊆ G) :
    restrictSupport G (c * y) = c * restrictSupport G y := by
  have h1 : restrictSupport G (c * restrictSupport G y) = c * restrictSupport G y := by
    refine restrictSupport_of_support_subset fun g hg => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_mul_subset hg)
    exact add_mem (hc ha) (support_restrictSupport_subset hb)
  have h2 : restrictSupport G (c * (y - restrictSupport G y)) = 0 := by
    refine restrictSupport_eq_zero fun g hg hgG => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_mul_subset hg)
    have hbG : b ∈ G := by simpa using sub_mem hgG (hc ha)
    refine hb ?_
    rw [HahnSeries.coeff_sub, coeff_restrictSupport, Set.indicator_of_mem hbG, sub_self]
  have h3 : y = restrictSupport G y + (y - restrictSupport G y) := by abel
  rw [h3, mul_add, map_add, h1, h2, add_zero, map_add, map_sub,
    restrictSupport_of_support_subset (support_restrictSupport_subset (x := y)), sub_self,
    add_zero]

end Restrict

section ZInvP

variable {p : ℕ} [hp : Fact p.Prime]

/-- Every `x ∈ ℤ[1/p]` has an integer multiple `x p^m`. -/
theorem exists_mul_pow_eq_intCast {x : ℝ} (hx : x ∈ zInvP p) :
    ∃ m : ℕ, ∃ a : ℤ, x * (p : ℝ) ^ m = a := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    have : ((p : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
    exact ⟨m, 1, by rw [inv_mul_cancel₀ this, Int.cast_one]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, a, ha⟩ := hx
    obtain ⟨n, b, hb⟩ := hy
    refine ⟨m + n, a * p ^ n + b * p ^ m, ?_⟩
    push_cast
    rw [← ha, ← hb]
    ring
  | neg x _ hx =>
    obtain ⟨m, a, ha⟩ := hx
    exact ⟨m, -a, by rw [Int.cast_neg, ← ha, neg_mul]⟩

/-- `i/(p - 1) ∈ ℤ[1/p]` only if `p - 1` divides `i`, since `p - 1` is prime to `p`. -/
theorem dvd_of_natCast_div_mem_zInvP {i : ℕ} (h : (i : ℝ) * ((p : ℝ) - 1)⁻¹ ∈ zInvP p) :
    p - 1 ∣ i := by
  obtain ⟨m, a, ha⟩ := exists_mul_pow_eq_intCast h
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.out.one_lt.ne')
  have hcast : (((p - 1 : ℕ) : ℤ) : ℝ) = (p : ℝ) - 1 := by
    rw [Int.cast_natCast, Nat.cast_sub hp.out.one_le, Nat.cast_one]
  have hZ : (i : ℤ) * (p : ℤ) ^ m = a * ((p - 1 : ℕ) : ℤ) := by
    have : (i : ℝ) * (p : ℝ) ^ m = a * ((p : ℝ) - 1) := by
      rw [← ha]
      field_simp
    exact_mod_cast (by rw [hcast]; exact this :
      ((i : ℤ) : ℝ) * ((p : ℤ) : ℝ) ^ m = (a : ℝ) * (((p - 1 : ℕ) : ℤ) : ℝ))
  have hcop : IsCoprime ((p - 1 : ℕ) : ℤ) ((p : ℤ) ^ m) := by
    refine IsCoprime.pow_right ⟨-1, 1, ?_⟩
    rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
    ring
  have hd : ((p - 1 : ℕ) : ℤ) ∣ (i : ℤ) :=
    hcop.dvd_of_dvd_mul_right ⟨a, by rw [hZ, mul_comm]⟩
  exact Int.natCast_dvd_natCast.1 hd

end ZInvP

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

omit hp [CharP k p] [PerfectRing k p] in
/-- The support of an element of `H` lies in `ℤ[1/p]`. -/
theorem support_subset_zInvP_of_mem_hahnField {x : HahnSeries ℝ κ}
    (hx : x ∈ hahnField k κ (zInvP p)) : x.support ⊆ zInvP p := fun _ hg =>
  (mem_hahnField_iff.1 hx _ hg).1

/-- `P(λ^i) ∈ E_0`: it is `λ^i = u^{i/(p - 1)}` if `p - 1` divides `i`, and `0` otherwise. -/
theorem restrictSupport_kuhlmannLambda_pow_mem (i : ℕ) :
    restrictSupport (zInvP p) (kuhlmannLambda κ p ^ i) ∈ kuhlmannBase k κ p := by
  have hpow : kuhlmannLambda κ p ^ i = single ((i : ℝ) * ((p : ℝ) - 1)⁻¹) 1 := by
    rw [← zpow_natCast, kuhlmannLambda_zpow, Int.cast_natCast]
  by_cases h : (i : ℝ) * ((p : ℝ) - 1)⁻¹ ∈ zInvP p
  · have hsub : (kuhlmannLambda κ p ^ i).support ⊆ zInvP p := by
      rw [hpow]
      exact support_single_subset.trans (Set.singleton_subset_iff.2 h)
    obtain ⟨m, rfl⟩ := dvd_of_natCast_div_mem_zInvP h
    rw [restrictSupport_of_support_subset hsub, pow_mul, kuhlmannLambda_pow_sub_one]
    exact pow_mem single_one_mem_kuhlmannBase m
  · rw [restrictSupport_eq_zero fun g hg => by
      rw [hpow] at hg
      rwa [Set.mem_singleton_iff.1 (support_single_subset hg)]]
    exact zero_mem _

/-- **The projection maps `F` into `E_0^h`.** For `Ω` algebraically closed and `f ∈ F = E_0^h[λ]`, `P(f) ∈ E_0^h`: `P` is `E_0^h`-linear since `E_0^h ⊆ H`, and `P(λ^i) ∈ E_0`. -/
theorem restrictSupport_mem_of_mem_kuhlmannF [IsAlgClosed (HahnSeries ℝ κ)]
    {f : HahnSeries ℝ κ} (hf : f ∈ kuhlmannF k κ p) :
    restrictSupport (zInvP p) f ∈ henselizationIn (kuhlmannBase k κ p) := by
  have hf' := (IntermediateField.mem_restrictScalars k).1 hf
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      isIntegral_kuhlmannLambda.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hf'
  obtain ⟨q, rfl⟩ := hf'
  change restrictSupport (zInvP p) (aeval (kuhlmannLambda κ p) q) ∈ _
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  change restrictSupport (zInvP p) (((q.coeff i : henselizationIn (kuhlmannBase k κ p)) :
    HahnSeries ℝ κ) * kuhlmannLambda κ p ^ i) ∈ _
  rw [restrictSupport_mul_of_support_subset
    (support_subset_zInvP_of_mem_hahnField (henselizationIn_kuhlmannBase_le_hahnField
      (q.coeff i).2))]
  exact mul_mem (q.coeff i).2 (le_henselizationIn _ (restrictSupport_kuhlmannLambda_pow_mem i))

/-- **Example 16.1.5, step 5.** For `Ω` algebraically closed, `|s - f| > 1` for every `f ∈ F`: `P(s - f) = s - P(f)` with `P(f) ∈ E_0^h`, so `|s - f| ≥ |s - P(f)| > 1` by step 2. -/
theorem one_lt_absVal_kuhlmannS_sub_of_mem_kuhlmannF [IsAlgClosed (HahnSeries ℝ κ)]
    {f : HahnSeries ℝ κ} (hf : f ∈ kuhlmannF k κ p) :
    1 < absVal (kuhlmannS κ p - f) := by
  have hs : restrictSupport (zInvP p) (kuhlmannS κ p) = kuhlmannS κ p :=
    restrictSupport_of_support_subset (support_subset_zInvP_of_mem_hahnField (k := k)
      (mem_hahnField_zInvP_iff.2 kuhlmannS_mem_kuhlmannH))
  refine (one_lt_absVal_kuhlmannS_sub (k := k) _
    (restrictSupport_mem_of_mem_kuhlmannF hf)).trans_le ?_
  rw [← hs, ← map_sub, hs]
  exact absVal_restrictSupport_le

/-- `|λ|^{-1} > 1`. -/
theorem one_lt_absVal_kuhlmannLambda_inv :
    1 < absVal (kuhlmannLambda κ p)⁻¹ := by
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp.out.one_lt)
  rw [kuhlmannLambda, HahnSeries.inv_single, inv_one]
  have h := absVal_single_one_lt_of_lt (κ := κ) (neg_neg_of_pos (inv_pos.2 hp1))
  rwa [single_zero_one, map_one] at h

/-- **Example 16.1.5, step 5.** For `Ω` algebraically closed, `dist(ϑ, F) ≥ |λ|^{-1}`: for `c ∈ F`, `|ϑ - c| = |s - cλ| |λ|^{-1}` and `|s - cλ| > 1`. -/
theorem absVal_kuhlmannLambda_inv_le_distance [IsAlgClosed (HahnSeries ℝ κ)] :
    absVal (kuhlmannLambda κ p)⁻¹ ≤ distance (kuhlmannF k κ p) (kuhlmannTheta κ p) := by
  refine le_ciInf fun c => ?_
  have hl : kuhlmannLambda κ p ≠ 0 := kuhlmannLambda_ne_zero
  have hc : (c : HahnSeries ℝ κ) * kuhlmannLambda κ p ∈ kuhlmannF k κ p :=
    mul_mem c.2 kuhlmannLambda_mem_kuhlmannF
  have heq : kuhlmannTheta κ p - c =
      (kuhlmannS κ p - c * kuhlmannLambda κ p) * (kuhlmannLambda κ p)⁻¹ := by
    rw [sub_mul, mul_assoc, mul_inv_cancel₀ hl, mul_one, kuhlmannTheta]
  rw [heq, map_mul]
  exact le_mul_of_one_le_left zero_le
    (one_lt_absVal_kuhlmannS_sub_of_mem_kuhlmannF hc).le

/-- **Example 16.1.5, step 5, dependence.** For `Ω` algebraically closed, `dist(ϑ, F) > 1`, that is `sup ν(ϑ - F) < 0`. -/
theorem one_lt_distance_kuhlmannTheta [IsAlgClosed (HahnSeries ℝ κ)] :
    1 < distance (kuhlmannF k κ p) (kuhlmannTheta κ p) :=
  one_lt_absVal_kuhlmannLambda_inv.trans_le (absVal_kuhlmannLambda_inv_le_distance (k := k))

/-- **Example 16.1.5.** Let `Ω` be algebraically closed. Then `F(ϑ)/F` is a dependent Artin-Schreier defect extension, for `F = E_0^h(λ)` and `ϑ = s/λ`. -/
theorem isDependentDefect_kuhlmannTheta [IsAlgClosed (HahnSeries ℝ κ)] [CharP κ p] :
    IsDependentDefect p (kuhlmannF k κ p) (kuhlmannTheta κ p) :=
  ⟨isArtinSchreierDefect_kuhlmannTheta, one_lt_distance_kuhlmannTheta⟩

end Singularity.Monomialization
