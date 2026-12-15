/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.GaussField.Reexpand

/-!
# Almost orthonormal `p`-bases from the weighted sup norm

Let `Ω` be an ultrametric normed field of characteristic `p`, `0 < r ≤ 1`, and `ψ` a ring map from
the bounded series in `n` variables over `Ω` to an ultrametric normed field `H` with
`‖ψ f‖ = |f|_r = sup_t ‖a_t‖ r^|t|`, such that every element of `H` times the image of some `d`
with `ψ d ≠ 0` is an image. If every element of `Ω` is a `p`-th power, then for constants `a_s`
with `‖a_s‖ ≤ 1` the images of `a_s + X_s` form an almost orthonormal `p`-basis of `H` with
constant `r^(-n p)`. This is the abstract half of the weighted Gauss field of the power-series
layer of Statement F (issue #1434).

## Main results

* `Singularity.GaussField.pow_degree_mul_norm_pow_le`: `r^|K| ‖b_K‖^p ≤ ‖∑_J b_J^p u^J‖` for the
  images `u_s` of the variables.
* `Singularity.GaussField.exists_eq_sum_pow_mul_prod`: the `u^J` span `H` over `p`-th powers.
* `Singularity.GaussField.isAlmostOrthonormalPBasis_boundedC_add_boundedX`: the almost orthonormal
  `p`-basis.

## Proof

For the lower bound, all `b_J` get one denominator `δ`. Then `ψ(δ)^p ∑_J b_J^p u^J` is the image of
`S = ∑_J X^J G_J^p`, whose coefficient at `K + p e` is `(coeff e G_K)^p`. Since `G_K^p` has
coefficients only at multiples of `p`, `r^|K| |G_K^p|_r ≤ |S|_r`, and the Gauss lemma gives
`|G_K^p|_r = |G_K|_r^p`.

Every element is a quotient `ψ g / ψ d = ψ(g d^(p-1)) / ψ(d)^p`, and `g d^(p-1)` is a sum
`∑_J X^J f_J^p` since `Ω` is perfect, so the `u^J` span over `p`-th powers. With `a_s = b_s^p`
and `β_s = ψ(b_s)`, the element `z_s = ψ(a_s + X_s)` is `u_s + β_s^p`, and `u_s = z_s + (-β_s)^p`.
The two re-expansions give the spanning and, with the lower bound, `‖a_J‖^p ≤ r^(-n p) ‖x‖`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.GaussField

open Polydisc Wound

section Abstract

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {n : ℕ} {r : ℝ} {H : Type*} [NormedField H] [IsUltrametricDist H]
  (ψ : boundedSeries Ω (Fin n) →+* H)

/-- The image of `X^J` is `∏_s ψ(X_s)^(J_s)`. -/
theorem map_digitMonomial (J : Fin n → Fin p) :
    ψ (digitMonomial J) = ∏ s, ψ (boundedX s) ^ (J s : ℕ) := by
  simp only [digitMonomial, map_prod, map_pow]

/-- **Common denominators.** If every element of `H` times the image of some `d` with `ψ d ≠ 0`
is an image, a finite family has one such `δ` for all its members. -/
theorem exists_common_denominator
    (hden : ∀ x : H, ∃ d g : boundedSeries Ω (Fin n), ψ d ≠ 0 ∧ ψ d * x = ψ g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → H) :
    ∃ δ : boundedSeries Ω (Fin n), ψ δ ≠ 0 ∧ ∀ i, ∃ g, ψ δ * b i = ψ g := by
  choose d g hd hg using fun i => hden (b i)
  refine ⟨∏ i, d i, ?_, fun i => ⟨g i * ∏ j ∈ Finset.univ.erase i, d j, ?_⟩⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hd i
  · rw [map_mul, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hg i]
    ring

/-- **The lower bound.** If `‖ψ f‖ = |f|_r` and every element of `H` has a denominator in the
image, then `r^|K| ‖b_K‖^p ≤ ‖∑_J b_J^p ψ(X)^J‖` for every family `b` and digit vector `K`. -/
theorem pow_degree_mul_norm_pow_le [CharP H p] (hr : 0 < r) (hr1 : r ≤ 1)
    (hψ : ∀ f, ‖ψ f‖ = weightedSupNorm r (f : MvPowerSeries (Fin n) Ω))
    (hden : ∀ x : H, ∃ d g : boundedSeries Ω (Fin n), ψ d ≠ 0 ∧ ψ d * x = ψ g)
    (b : (Fin n → Fin p) → H) (K : Fin n → Fin p) :
    r ^ (digitExponent K).degree * ‖b K‖ ^ p ≤
      ‖∑ J, b J ^ p * ∏ s, ψ (boundedX s) ^ (J s : ℕ)‖ := by
  classical
  obtain ⟨δ, hδ, hG⟩ := exists_common_denominator ψ hden b
  choose G hG using hG
  set S : boundedSeries Ω (Fin n) := ∑ J, digitMonomial J * G J ^ p with hS
  have hψS : ψ S = ψ δ ^ p * ∑ J, b J ^ p * ∏ s, ψ (boundedX s) ^ (J s : ℕ) := by
    rw [hS, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, ← hG J, map_digitMonomial]; ring
  have hcoeffS : ∀ e, coeff (digitExponent K + p • e) (S : MvPowerSeries (Fin n) Ω) =
      coeff e (G K : MvPowerSeries (Fin n) Ω) ^ p := by
    intro e; rw [hS]
    push_cast; simp only [coe_digitMonomial, map_sum, coeff_monomial_mul_pow, one_mul]
    simp
  have hSb : IsGaussBounded (normSeminorm Ω) (fun _ => r) (S : MvPowerSeries (Fin n) Ω) :=
    (isBoundedSeries_val S).isGaussBounded_const hr.le hr1
  have hGb : IsGaussBounded (normSeminorm Ω) (fun _ => r) (G K : MvPowerSeries (Fin n) Ω) :=
    (isBoundedSeries_val (G K)).isGaussBounded_const hr.le hr1
  have hrK : 0 < r ^ (digitExponent K).degree := pow_pos hr _
  have hpow : weightedSupNorm r ((G K : MvPowerSeries (Fin n) Ω) ^ p) ≤
      weightedSupNorm r (S : MvPowerSeries (Fin n) Ω) / r ^ (digitExponent K).degree := by
    refine weightedSupNorm_le (div_nonneg (weightedSupNorm_nonneg _ _) hrK.le) fun t => ?_
    by_cases ht : ∀ m, p ∣ t m
    · have htp : t = p • highPart p t := by
        ext m; simp [highPart, Nat.mul_div_cancel' (ht m)]
      rw [htp, coeff_smul_pow, le_div_iff₀ hrK, ← hcoeffS]
      calc ‖coeff (digitExponent K + p • highPart p t) (S : MvPowerSeries (Fin n) Ω)‖ *
              r ^ (p • highPart p t).degree * r ^ (digitExponent K).degree
          = ‖coeff (digitExponent K + p • highPart p t) (S : MvPowerSeries (Fin n) Ω)‖ *
              r ^ (digitExponent K + p • highPart p t).degree := by
            rw [map_add Finsupp.degree, pow_add]; ring
        _ ≤ _ := norm_coeff_mul_pow_le_weightedSupNorm hSb _
    · push_neg at ht; obtain ⟨m, hm⟩ := ht
      rw [coeff_pow_eq_zero_of_not_dvd _ hm, norm_zero, zero_mul]
      exact div_nonneg (weightedSupNorm_nonneg _ _) hrK.le
  have hnorm : weightedSupNorm r (G K : MvPowerSeries (Fin n) Ω) = ‖ψ δ‖ * ‖b K‖ := by
    rw [← hψ, ← hG K, norm_mul]
  have hSnorm : weightedSupNorm r (S : MvPowerSeries (Fin n) Ω) =
      ‖ψ δ‖ ^ p * ‖∑ J, b J ^ p * ∏ s, ψ (boundedX s) ^ (J s : ℕ)‖ := by
    rw [← hψ, hψS, norm_mul, norm_pow]
  rw [weightedSupNorm_pow hr hGb p, hnorm, hSnorm, mul_pow, le_div_iff₀ hrK] at hpow
  have hδp : 0 < ‖ψ δ‖ ^ p := pow_pos (norm_pos_iff.2 hδ) p
  refine le_of_mul_le_mul_left ?_ hδp
  calc ‖ψ δ‖ ^ p * (r ^ (digitExponent K).degree * ‖b K‖ ^ p)
      = ‖ψ δ‖ ^ p * ‖b K‖ ^ p * r ^ (digitExponent K).degree := by ring
    _ ≤ _ := hpow

/-- Over a field in which every element is a `p`-th power, the empty family is an orthonormal
`p`-basis. -/
theorem isOrthonormalPBasis_empty (hroot : ∀ c : Ω, ∃ y, y ^ p = c) :
    IsOrthonormalPBasis p (NormedField.valuation (K := Ω)) (Fin.elim0 : Fin 0 → Ω) := by
  haveI : ExpChar Ω p := ExpChar.prime hp.out
  refine (PBasis.isOrthonormalPBasis_iff hp.out.one_lt).2
    ⟨fun s => s.elim0, fun x => ?_, fun a J => ?_⟩
  · obtain ⟨y, hy⟩ := hroot x
    exact ⟨fun _ => y, by
      rw [Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin p), Fin.prod_univ_zero, mul_one, hy]⟩
  · rw [Fintype.sum_subsingleton _ J, Fin.prod_univ_zero, mul_one, norm_pow]

/-- **Spanning by `p`-th powers.** If every element of `Ω` is a `p`-th power and every element of
`H` has a denominator in the image, every `x ∈ H` is `∑_J c_J^p ψ(X)^J`. -/
theorem exists_eq_sum_pow_mul_prod [CharP H p] (hroot : ∀ c : Ω, ∃ y, y ^ p = c)
    (hden : ∀ x : H, ∃ d g : boundedSeries Ω (Fin n), ψ d ≠ 0 ∧ ψ d * x = ψ g) (x : H) :
    ∃ c : (Fin n → Fin p) → H, x = ∑ J, c J ^ p * ∏ s, ψ (boundedX s) ^ (J s : ℕ) := by
  obtain ⟨d, g, hd, hg⟩ := hden x
  obtain ⟨f, hfb, hF⟩ := exists_eq_pPowerSum (isOrthonormalPBasis_empty hroot)
    ((g * d ^ (p - 1) : boundedSeries Ω (Fin n)) : MvPowerSeries (Fin n) Ω) (isBoundedSeries_val _)
  let I₀ : Fin 0 → Fin p := Fin.elim0
  let F : (Fin n → Fin p) → boundedSeries Ω (Fin n) := fun J => ⟨f I₀ J, hfb I₀ J⟩
  have hsum : g * d ^ (p - 1) = ∑ J, digitMonomial J * F J ^ p := by
    apply Subtype.ext; rw [hF, pPowerSum, Fintype.sum_subsingleton _ I₀]
    push_cast; refine Finset.sum_congr rfl fun J _ => ?_
    rw [coe_digitMonomial, Fin.prod_univ_zero]
  refine ⟨fun J => ψ (F J) / ψ d, ?_⟩
  have hdp : ψ d ^ p ≠ 0 := pow_ne_zero _ hd
  have hx : x * ψ d ^ p = ψ (g * d ^ (p - 1)) := by
    rw [map_mul, map_pow, ← hg]
    calc x * ψ d ^ p = x * (ψ d * ψ d ^ (p - 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
      _ = ψ d * x * ψ d ^ (p - 1) := by ring
  rw [← mul_div_cancel_right₀ x hdp, hx, hsum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, map_pow, map_digitMonomial, div_pow]; ring

/-- **The almost orthonormal `p`-basis.** Let `0 < r ≤ 1`, let every element of `Ω` be a `p`-th
power, let `ψ` map the bounded series to `H` with `‖ψ f‖ = |f|_r`, and let every element of `H`
have a denominator in the image. For constants `a_s` with `‖a_s‖ ≤ 1` the images of `a_s + X_s`
form an almost orthonormal `p`-basis of `H` with constant `r^(-n p)`. -/
theorem isAlmostOrthonormalPBasis_boundedC_add_boundedX [CharP H p] (hr : 0 < r) (hr1 : r ≤ 1)
    (hroot : ∀ c : Ω, ∃ y, y ^ p = c)
    (hψ : ∀ f, ‖ψ f‖ = weightedSupNorm r (f : MvPowerSeries (Fin n) Ω))
    (hden : ∀ x : H, ∃ d g : boundedSeries Ω (Fin n), ψ d ≠ 0 ∧ ψ d * x = ψ g)
    (a : Fin n → Ω) (ha : ∀ s, ‖a s‖ ≤ 1) :
    IsAlmostOrthonormalPBasis (NormedField.valuation (K := H)) p
      (fun s => ψ (boundedC (a s) + boundedX s))
      (NNReal.mk (r⁻¹ ^ (n * p)) (pow_pos (inv_pos.2 hr) _).le) := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  choose b hb using fun s => hroot (a s)
  obtain ⟨β, hβdef⟩ : ∃ β : Fin n → H, ∀ s, β s = ψ (boundedC (b s)) := ⟨_, fun _ => rfl⟩
  have hz : ∀ s, ψ (boundedC (a s) + boundedX s) = ψ (boundedX s) + β s ^ p := by
    intro s; rw [hβdef, ← hb s, ← boundedC_pow, map_add, map_pow, add_comm]
  have hβ : ∀ s, ‖β s‖ ≤ 1 := by
    intro s
    have h2 : ‖b s‖ ^ p ≤ 1 := by
      rw [← norm_pow, hb s]; exact ha s
    rw [hβdef, hψ, coe_boundedC, weightedSupNorm_C hr]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h2
  have hfam : (fun s => ψ (boundedC (a s) + boundedX s)) = fun s => ψ (boundedX s) + β s ^ p :=
    funext hz
  rw [hfam, PBasis.isAlmostOrthonormalPBasis_iff]
  refine ⟨fun s => ?_, fun x => ?_, fun c J => ?_⟩
  · rw [← hz s, hψ]
    have hC := (isBoundedSeries_C (a s) : IsBoundedSeries (C (a s) : MvPowerSeries (Fin n) Ω))
      |>.isGaussBounded_const hr.le hr1
    have hX := (isBoundedSeries_X s : IsBoundedSeries (X s : MvPowerSeries (Fin n) Ω))
      |>.isGaussBounded_const hr.le hr1
    calc weightedSupNorm r
          ((boundedC (a s) + boundedX s : boundedSeries Ω (Fin n)) : MvPowerSeries (Fin n) Ω)
        = weightedSupNorm r (C (a s) + X s : MvPowerSeries (Fin n) Ω) := rfl
      _ ≤ max (weightedSupNorm r (C (a s) : MvPowerSeries (Fin n) Ω))
            (weightedSupNorm r (X s : MvPowerSeries (Fin n) Ω)) :=
          weightedSupNorm_add_le hr hC hX
      _ ≤ 1 := by
          rw [weightedSupNorm_C hr, weightedSupNorm_X hr]; exact max_le (ha s) hr1
  · obtain ⟨c, hc⟩ := exists_eq_sum_pow_mul_prod ψ hroot hden x
    have key : ∑ I, c I ^ p * ∏ s, ((ψ (boundedX s) + β s ^ p) + (-β s) ^ p) ^ (I s : ℕ) =
        ∑ K, (∑ I, binomialShift (fun s => -β s) I K * c I) ^ p *
          ∏ s, (ψ (boundedX s) + β s ^ p) ^ (K s : ℕ) :=
      sum_pow_mul_prod_add_pow _ _ c
    refine ⟨fun K => ∑ I, binomialShift (fun s => -β s) I K * c I, ?_⟩
    rw [hc, ← key]
    refine Finset.sum_congr rfl fun K _ => ?_
    congr 1; refine Finset.prod_congr rfl fun s _ => ?_
    rw [neg_pow, neg_one_pow_char H p]; ring
  · rw [sum_pow_mul_prod_add_pow]
    obtain ⟨K, hK⟩ := exists_norm_le_norm_sum_binomialShift hβ c
    have hlow := pow_degree_mul_norm_pow_le ψ hr hr1 hψ hden
      (fun K => ∑ I, binomialShift β I K * c I) K
    have hdeg : (digitExponent K).degree ≤ n * p := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ s, digitExponent K s ≤ ∑ _s : Fin n, p :=
            Finset.sum_le_sum fun s _ => by
              rw [digitExponent_apply]; exact (K s).2.le
        _ = n * p := by simp
    have hrinv : r⁻¹ ^ (digitExponent K).degree ≤ r⁻¹ ^ (n * p) :=
      pow_le_pow_right₀ ((one_le_inv₀ hr).2 hr1) hdeg
    have hbK : ‖∑ I, binomialShift β I K * c I‖ ^ p ≤
        r⁻¹ ^ (digitExponent K).degree *
          ‖∑ K, (∑ I, binomialShift β I K * c I) ^ p * ∏ s, ψ (boundedX s) ^ (K s : ℕ)‖ := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hr _), mul_comm]; exact hlow
    rw [NNReal.coe_mk]
    calc ‖c J‖ ^ p ≤ ‖∑ I, binomialShift β I K * c I‖ ^ p :=
          pow_le_pow_left₀ (norm_nonneg _) (hK J) p
      _ ≤ _ := hbK
      _ ≤ _ := mul_le_mul_of_nonneg_right hrinv (norm_nonneg _)

end Abstract

end Singularity.GaussField
