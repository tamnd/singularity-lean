/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussSeriesNorm
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Criterion B: the exact radius from a visible rescaled ball

This file is item PC.7c of Statement P (P4 for `G(A)`, Proposition 11.4.1 of Volume 10 of the handbook), the local algebra of Criterion B. Let `R → S` be an injective map of domains with `R` integrally closed, and let `S` carry the stalk data of a normalized blowup along an ideal `J = (z_i)` of `R`: some `z_j` divides every `z_i` in `S`, `S` is birational over `R`, and every element of `S` is `e / u` with `u` a unit and `e`, `u` integral over `R[z_i / z_j]`. Let `τ` be a Taylor map of `R` and `ψ` a ring map `S → S⟦X⟧` with constant term the identity that is `τ` rescaled by `v ∈ S`: `ψ(g)_d = v^|d| τ(g)_d` for `g ∈ R`.

* `GaussSeries.term_le_of_mul_eq`: if `G F = H`, every term of `G` at radius `r` is at most `|G_0| > 0` and every term of `H` is at most `c`, then every term of `F` is at most `c / |G_0|`.
* `CriterionB.exists_pow_mul_eq_algebraMap`: an element of `S` integral over `R[z_i / z_j]` lies in `R` after multiplying by a power of `z_j`.
* `CriterionB.term_le_one_of_stalkData`: if `ψ` has terms at most `1` at radius `r` on `R` and at most `|z_j|` on the `z_i`, then it has terms at most `1` on all of `S`.
* `CriterionB.ballSup_le_iff`: if `ψ` moves `S` visibly, then for `r ∈ [0, 1]` every Taylor coefficient of degree `d` of an element of `J` has `|τ(g)_d| r^|d| ≤ |z_j|` if and only if `r ≤ |v|`.

Visibility (`CriterionB.MovesVisibly`) asks for a coefficient of positive degree that is a unit, or a unit times a boundary factor `m`, an element some power of a boundary section `ϖ` of `R` falls into.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Polynomial

namespace Singularity

namespace GaussSeries

variable {σ R : Type*} [CommRing R] {v : MulRingSeminorm R} (hna : IsNonarchimedean (v : R → ℝ))
include hna

/-- Division of series with a dominant constant term. If `G F = H`, every term `v(G_d) r^|d|` is at most `v(G_0) > 0` and every term of `H` is at most `c`, then every term of `F` is at most `c / v(G_0)`. The nonarchimedean hypothesis is needed: for the usual absolute value on `ℚ`, `r = 1`, `G = 1 + X` and `F = (1 - X)^3`, the product `1 - 2X + 2X^3 - X^4` has terms at most `2` while `F` has the term `3`. -/
theorem term_le_of_mul_eq {r c : ℝ} (hr : 0 ≤ r) {F G H : MvPowerSeries σ R} (hGFH : G * F = H)
    (h0 : 0 < v (coeff 0 G)) (hG : ∀ d, v (coeff d G) * r ^ d.degree ≤ v (coeff 0 G))
    (hH : ∀ d, v (coeff d H) * r ^ d.degree ≤ c) (d : σ →₀ ℕ) :
    v (coeff d F) * r ^ d.degree ≤ c / v (coeff 0 G) := by
  classical
  set g := v (coeff 0 G)
  have hc : 0 ≤ c := (term_nonneg v hr H 0).trans (hH 0)
  suffices ∀ n, ∀ d : σ →₀ ℕ, d.degree = n → g * (v (coeff d F) * r ^ d.degree) ≤ c by
    rw [le_div_iff₀ h0, mul_comm]
    exact this _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hd
  have hmem : ((0 : σ →₀ ℕ), d) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.2 (zero_add d)
  have hcoeff : coeff d H = coeff 0 G * coeff d F +
      ∑ p ∈ (Finset.antidiagonal d).erase (0, d), coeff p.1 G * coeff p.2 F := by
    rw [← hGFH, MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hsum : v (∑ p ∈ (Finset.antidiagonal d).erase (0, d), coeff p.1 G * coeff p.2 F) *
      r ^ d.degree ≤ c := by
    refine map_sum_mul_le hna _ _ (pow_nonneg hr _) hc fun p hp => ?_
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.mem_antidiagonal] at hp
    have h1 : p.1 ≠ 0 := by
      rintro h1
      apply hne
      rw [h1, zero_add] at hp
      exact Prod.ext h1 hp
    have hdeg : d.degree = p.1.degree + p.2.degree := by rw [← hp, map_add]
    have hlt : p.2.degree < n := by
      have : 0 < p.1.degree := Nat.pos_of_ne_zero fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      omega
    have hF : v (coeff p.2 F) * r ^ p.2.degree ≤ c / g := by
      rw [le_div_iff₀ h0, mul_comm]
      exact ih _ hlt _ rfl
    calc v (coeff p.1 G * coeff p.2 F) * r ^ d.degree =
          (v (coeff p.1 G) * r ^ p.1.degree) * (v (coeff p.2 F) * r ^ p.2.degree) := by
            rw [map_mul, hdeg, pow_add]; ring
      _ ≤ g * (c / g) := mul_le_mul (hG _) hF (term_nonneg v hr F _) h0.le
      _ = c := by field_simp
  have heq : coeff 0 G * coeff d F = coeff d H +
      -∑ p ∈ (Finset.antidiagonal d).erase (0, d), coeff p.1 G * coeff p.2 F := by
    rw [hcoeff]; ring
  calc g * (v (coeff d F) * r ^ d.degree) = v (coeff 0 G * coeff d F) * r ^ d.degree := by
        rw [map_mul]; ring
    _ ≤ max (v (coeff d H)) (v (∑ p ∈ (Finset.antidiagonal d).erase (0, d),
          coeff p.1 G * coeff p.2 F)) * r ^ d.degree := by
        rw [heq]
        exact mul_le_mul_of_nonneg_right ((hna _ _).trans_eq (by rw [map_neg_eq_map]))
          (pow_nonneg hr _)
    _ ≤ c := by
        rw [max_mul_of_nonneg _ _ (pow_nonneg hr _)]
        exact max_le (hH d) hsum

end GaussSeries

namespace CriterionB

section StalkData

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} (z : ι → R)

/-- The stalk data of `S` over `R` for the generators `z` of an ideal, the output of `IsNormalizedBlowup.exists_stalk_data`: `z j` divides every `z i` in `S`, `S` is birational over `R`, and every element of `S` is `e / u` with `u` a unit and `e`, `u` integral over `R[w]`, where `w i = z i / z j`. -/
structure StalkData where
  /-- The index of the generator that divides the others in `S`. -/
  j : ι
  /-- The quotients `z i / z j`. -/
  w : ι → S
  mul_w : ∀ i, algebraMap R S (z j) * w i = algebraMap R S (z i)
  birational : ∀ s : S, ∃ a b : R, b ≠ 0 ∧ algebraMap R S b * s = algebraMap R S a
  exists_frac : ∀ s : S, ∃ e u : S, IsUnit u ∧ s * u = e ∧
    IsIntegral (Algebra.adjoin R (Set.range w)) e ∧ IsIntegral (Algebra.adjoin R (Set.range w)) u

end StalkData

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} {z : ι → R}

/-- An element of `R[z_i / z_j]` lies in `R` after multiplying by any large enough power of `z_j`. -/
theorem exists_pow_mul_eq_of_mem_adjoin (D : StalkData R S z) {c : S}
    (hc : c ∈ Algebra.adjoin R (Set.range D.w)) :
    ∃ M : ℕ, ∀ N, M ≤ N → ∃ a : R, algebraMap R S (z D.j) ^ N * c = algebraMap R S a := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun N hN => ⟨z D.j ^ (N - 1) * z i, ?_⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Nat.add_sub_cancel_left, map_mul, map_pow, ← D.mul_w i, pow_add, pow_one]
    ring
  | algebraMap a =>
    exact ⟨0, fun N _ => ⟨z D.j ^ N * a, by rw [map_mul, map_pow]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨M₁, h₁⟩ := hx
    obtain ⟨M₂, h₂⟩ := hy
    refine ⟨max M₁ M₂, fun N hN => ?_⟩
    obtain ⟨a, ha⟩ := h₁ N (le_of_max_le_left hN)
    obtain ⟨b, hb⟩ := h₂ N (le_of_max_le_right hN)
    exact ⟨a + b, by rw [mul_add, ha, hb, map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M₁, h₁⟩ := hx
    obtain ⟨M₂, h₂⟩ := hy
    refine ⟨M₁ + M₂, fun N hN => ?_⟩
    obtain ⟨a, ha⟩ := h₁ M₁ le_rfl
    obtain ⟨b, hb⟩ := h₂ (N - M₁) (by omega)
    have hpow : algebraMap R S (z D.j) ^ N =
        algebraMap R S (z D.j) ^ M₁ * algebraMap R S (z D.j) ^ (N - M₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    refine ⟨a * b, ?_⟩
    rw [map_mul, ← ha, ← hb, hpow]
    ring

/-- An element of `S` that is integral over `R` and a fraction of `R` lies in `R`, when `R` is integrally closed. -/
theorem exists_eq_algebraMap_of_isIntegral [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S)) {x : S} (hx : IsIntegral R x) {a b : R}
    (hb : b ≠ 0) (hab : algebraMap R S b * x = algebraMap R S a) :
    ∃ c : R, x = algebraMap R S c := by
  obtain ⟨p, hpm, hp⟩ := hx
  let K := FractionRing R
  have h1 : eval₂ (algebraMap R S) (algebraMap R S a) (p.scaleRoots b) = 0 := by
    rw [← hab]
    exact scaleRoots_eval₂_eq_zero _ hp
  rw [eval₂_at_apply] at h1
  have h2 : (p.scaleRoots b).eval a = 0 := hinj (h1.trans (map_zero _).symm)
  have hbK : algebraMap R K b ≠ 0 := fun h =>
    hb (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  set y : K := algebraMap R K a / algebraMap R K b
  have hy : algebraMap R K b * y = algebraMap R K a := mul_div_cancel₀ _ hbK
  have h3 : algebraMap R K b ^ p.natDegree * eval₂ (algebraMap R K) y p = 0 := by
    rw [← scaleRoots_eval₂_mul, hy, eval₂_at_apply, h2, map_zero]
  have h4 : eval₂ (algebraMap R K) y p = 0 :=
    (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hbK)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := R) (K := K) ⟨p, hpm, h4⟩
  have hbc : b * c = a := IsFractionRing.injective R K (by rw [map_mul, hc, hy])
  refine ⟨c, mul_left_cancel₀ (fun h => hb (hinj (h.trans (map_zero _).symm))) ?_⟩
  rw [hab, ← map_mul, hbc]

/-- **The normality step.** An element of `S` integral over `R[z_i / z_j]` lies in `R` after multiplying by a power of `z_j`. -/
theorem exists_pow_mul_eq_algebraMap [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S)) (D : StalkData R S z) {e : S}
    (he : IsIntegral (Algebra.adjoin R (Set.range D.w)) e) :
    ∃ (M : ℕ) (a : R), algebraMap R S (z D.j) ^ M * e = algebraMap R S a := by
  classical
  set A := Algebra.adjoin R (Set.range D.w)
  obtain ⟨p, hpm, hp⟩ := he
  have hcoef : ∀ i, ∃ M : ℕ, ∀ N, M ≤ N → ∃ a : R,
      algebraMap R S (z D.j) ^ N * (p.coeff i : S) = algebraMap R S a :=
    fun i => exists_pow_mul_eq_of_mem_adjoin D (p.coeff i).2
  choose Mf hMf using hcoef
  set M := ∑ i ∈ Finset.range p.natDegree, Mf i
  have hMi : ∀ i < p.natDegree, Mf i ≤ M := fun i hi =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  obtain ⟨s, hs⟩ : ∃ s : A, (s : S) = algebraMap R S (z D.j) ^ M :=
    ⟨algebraMap R A (z D.j) ^ M, by rw [Subalgebra.coe_pow, Subalgebra.coe_algebraMap]⟩
  have hq : (p.scaleRoots s).Monic := (monic_scaleRoots_iff s).2 hpm
  have hlift : p.scaleRoots s ∈ Polynomial.lifts (algebraMap R A) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨a, ha⟩ := hMf i (M * (p.natDegree - i))
        ((hMi i hi).trans (Nat.le_mul_of_pos_right _ (by omega)))
      refine ⟨a, Subtype.ext ?_⟩
      rw [Subalgebra.coe_algebraMap, ← ha, Subalgebra.coe_mul, Subalgebra.coe_pow, hs, ← pow_mul,
        mul_comm]
    · exact ⟨1, by rw [map_one, hpm.coeff_natDegree, tsub_self, pow_zero, one_mul]⟩
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt hi, zero_mul]⟩
  obtain ⟨q, hqmap, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift hq
  have hint : IsIntegral R (algebraMap R S (z D.j) ^ M * e) := by
    refine ⟨q, hqm, ?_⟩
    rw [← hs, IsScalarTower.algebraMap_eq R A S, ← eval₂_map, hqmap]
    exact scaleRoots_eval₂_eq_zero _ hp
  obtain ⟨a, b, hb, hab⟩ := D.birational (algebraMap R S (z D.j) ^ M * e)
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isIntegral hinj hint hb hab
  exact ⟨M, c, hc⟩

/-- A seminorm at most `1` takes the value `1` at a unit. -/
theorem seminorm_isUnit {w : MulRingSeminorm S} (hw1 : ∀ s, w s ≤ 1) {u : S} (hu : IsUnit u) :
    w u = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h : w u * w ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have h0 := apply_nonneg w (u : S)
  have h1 := hw1 ↑u⁻¹
  exact le_antisymm (hw1 _) (by nlinarith)

/-- **Uniqueness on stalk data.** Two seminorms at most `1` on `S` that agree on `R` and are positive at `z j` are equal. Positivity at `z j` is needed: for `R` the local ring of the plane at the origin, `z = (x, y)` and `S` the local ring of the blowup at `(x, y / x)`, the seminorms `c ^ ord_t (f mod x)` with `t = y / x` and `c = 1/2` or `c = 1/3` both kill `x` and `y`, so they agree on `R`, but they differ at `t`. -/
theorem seminorm_eq_of_stalkData [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S)) (D : StalkData R S z) {v₁ v₂ : MulRingSeminorm S}
    (h₁ : ∀ s, v₁ s ≤ 1) (h₂ : ∀ s, v₂ s ≤ 1)
    (hR : ∀ a, v₁ (algebraMap R S a) = v₂ (algebraMap R S a))
    (hz : 0 < v₁ (algebraMap R S (z D.j))) : v₁ = v₂ := by
  ext s
  obtain ⟨e, u, hu, hsu, he, -⟩ := D.exists_frac s
  obtain ⟨M, a, ha⟩ := exists_pow_mul_eq_algebraMap hinj D he
  have hs₁ : v₁ s = v₁ e := by rw [← hsu, map_mul, seminorm_isUnit h₁ hu, mul_one]
  have hs₂ : v₂ s = v₂ e := by rw [← hsu, map_mul, seminorm_isUnit h₂ hu, mul_one]
  have hk : v₁ (algebraMap R S (z D.j)) ^ M * v₁ e = v₁ (algebraMap R S (z D.j)) ^ M * v₂ e := by
    have e₁ := congrArg v₁ ha
    have e₂ := congrArg v₂ ha
    rw [map_mul, map_pow] at e₁ e₂
    rw [e₁, hR, ← e₂, ← hR]
  rw [hs₁, hs₂]
  exact mul_left_cancel₀ (pow_pos hz M).ne' hk

section Ball

variable {σ : Type*} [Finite σ] {w : MulRingSeminorm S} (hna : IsNonarchimedean (w : S → ℝ))
  (hw1 : ∀ s, w s ≤ 1) {ψ : S →+* MvPowerSeries σ S} (hψ0 : ∀ f, constantCoeff (ψ f) = f)

include hna hψ0 in
/-- The elements whose rescaled terms at radius `r` are at most `1` include `R[z_i / z_j]` and everything integral over it. -/
theorem term_le_one_of_isIntegral [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S)) (D : StalkData R S z) {r : ℝ} (hr : 0 < r)
    (hz : 0 < w (algebraMap R S (z D.j)))
    (hR : ∀ g d, w (coeff d (ψ (algebraMap R S g))) * r ^ d.degree ≤ 1)
    (hJ : ∀ i d, w (coeff d (ψ (algebraMap R S (z i)))) * r ^ d.degree ≤
      w (algebraMap R S (z D.j)))
    {e : S} (he : IsIntegral (Algebra.adjoin R (Set.range D.w)) e) (d : σ →₀ ℕ) :
    w (coeff d (ψ e)) * r ^ d.degree ≤ 1 := by
  classical
  set A := Algebra.adjoin R (Set.range D.w)
  set zj := algebraMap R S (z D.j)
  have h0z : w (coeff 0 (ψ zj)) = w zj := by rw [coeff_zero_eq_constantCoeff_apply, hψ0]
  -- the elements of `R[w]`
  have hA : ∀ c ∈ A, ∀ d, w (coeff d (ψ c)) * r ^ d.degree ≤ 1 := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro d
      have h := GaussSeries.term_le_of_mul_eq hna hr.le (F := ψ (D.w i))
        (by rw [← map_mul, D.mul_w]) (h0z ▸ hz) (fun d => h0z ▸ hJ D.j d) (hJ i) d
      rwa [h0z, div_self hz.ne'] at h
    | algebraMap a => exact hR a
    | add x y _ _ hx hy =>
      intro d
      rw [map_add, map_add]
      exact (mul_le_mul_of_nonneg_right (hna _ _) (pow_nonneg hr.le _)).trans
        (by rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _)]; exact max_le (hx d) (hy d))
    | mul x y _ _ hx hy =>
      intro d
      rw [map_mul]
      simpa using GaussSeries.term_mul_le hna hr.le hx hy d
  -- finite norm, from the normality step
  obtain ⟨M, a, ha⟩ := exists_pow_mul_eq_algebraMap hinj D he
  have hzN : HasGaussNorm w (fun _ => r) (ψ zj) := GaussSeries.hasGaussNorm_of_le w (hJ D.j)
  have hzle : gaussNorm w (fun _ => r) (ψ zj) ≤ w zj :=
    GaussSeries.gaussNorm_le w (apply_nonneg w _) (hJ D.j)
  have h0M : w (coeff 0 (ψ zj ^ M)) = w zj ^ M := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hψ0, map_pow]
  have hF : HasGaussNorm w (fun _ => r) (ψ e) := by
    refine GaussSeries.hasGaussNorm_of_le w (a := 1 / w zj ^ M) fun d => ?_
    have h := GaussSeries.term_le_of_mul_eq hna hr.le (F := ψ e) (G := ψ zj ^ M)
      (by rw [← map_pow, ← map_mul, ha]) (h0M ▸ pow_pos hz M)
      (fun d => h0M ▸ (GaussSeries.term_pow_le hna hr.le hzN M d).trans
        (pow_le_pow_left₀ (GaussSeries.gaussNorm_nonneg' w r _) hzle M)) (hR a) d
    rwa [h0M] at h
  -- the monic equation
  obtain ⟨p, hpm, hp⟩ := he
  have hn : 0 < p.natDegree := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [hpm.natDegree_eq_zero.1 h, eval₂_one] at hp
    exact one_ne_zero hp
  have heq : ψ e ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
      ψ (algebraMap A S (p.coeff i)) * ψ e ^ i = 0 := by
    rw [hpm.as_sum] at hp
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C] at hp
    have h := congrArg ψ hp
    rw [map_add, map_sum, map_zero, map_pow] at h
    simpa only [map_mul, map_pow] using h
  have hle := GaussSeries.gaussNorm_le_one_of_isIntegral hna hr hF hn
    (fun i => ψ (algebraMap A S (p.coeff i)))
    (fun i _ => ⟨GaussSeries.hasGaussNorm_of_le w (hA _ (p.coeff i).2),
      GaussSeries.gaussNorm_le w zero_le_one (hA _ (p.coeff i).2)⟩) heq
  exact (GaussSeries.term_le_gaussNorm w hF d).trans hle

include hna hw1 hψ0 in
/-- **Lemma 14.8, local form.** If the rescaled terms `w(ψ(g)_d) r^|d|` are at most `1` for `g ∈ R` and at most `w(z_j)` for the generators `z_i`, they are at most `1` for every element of `S`. -/
theorem term_le_one_of_stalkData [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S)) (D : StalkData R S z) {r : ℝ} (hr : 0 < r)
    (hz : 0 < w (algebraMap R S (z D.j)))
    (hR : ∀ g d, w (coeff d (ψ (algebraMap R S g))) * r ^ d.degree ≤ 1)
    (hJ : ∀ i d, w (coeff d (ψ (algebraMap R S (z i)))) * r ^ d.degree ≤
      w (algebraMap R S (z D.j)))
    (f : S) (d : σ →₀ ℕ) : w (coeff d (ψ f)) * r ^ d.degree ≤ 1 := by
  obtain ⟨e, u, hu, hfu, he, hu'⟩ := D.exists_frac f
  have h0u : w (coeff 0 (ψ u)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, hψ0, seminorm_isUnit hw1 hu]
  have h := GaussSeries.term_le_of_mul_eq hna hr.le (F := ψ f) (G := ψ u)
    (by rw [← map_mul, mul_comm, hfu]) (h0u ▸ zero_lt_one)
    (fun d => h0u ▸ term_le_one_of_isIntegral hna hψ0 hinj D hr hz hR hJ hu' d)
    (term_le_one_of_isIntegral hna hψ0 hinj D hr hz hR hJ he) d
  rwa [h0u, div_one] at h

end Ball

section Visible

variable {σ : Type*}

/-- The elements `f` of `S` whose rescaled coefficients `ψ(f)_d` all lie in `f S`. They form a submonoid that contains the units. -/
def coeffSelf (ψ : S →+* MvPowerSeries σ S) : Submonoid S where
  carrier := {f | ∀ d, coeff d (ψ f) ∈ Ideal.span {f}}
  one_mem' d := by rw [Ideal.span_singleton_one]; trivial
  mul_mem' {f g} hf hg d := by
    classical
    rw [map_mul, MvPowerSeries.coeff_mul]
    refine Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hf p.1)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hg p.2)
    rw [← ha, ← hb, show a * f * (b * g) = (a * b) * (f * g) by ring]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem mem_coeffSelf {ψ : S →+* MvPowerSeries σ S} {f : S} :
    f ∈ coeffSelf ψ ↔ ∀ d, coeff d (ψ f) ∈ Ideal.span {f} :=
  Iff.rfl

theorem isUnit_mem_coeffSelf (ψ : S →+* MvPowerSeries σ S) {u : S} (hu : IsUnit u) :
    u ∈ coeffSelf ψ := fun d => by
  rw [Ideal.span_singleton_eq_top.2 hu]
  trivial

/-- `ψ` moves `S` visibly relative to the set `B` of boundary factors: some rescaled coefficient of positive degree is a unit, or is a unit times an element of `B`. This is the shape of clause (3c) of Statement C, `IsSolution.visible`, with the rescaling already in `ψ`. -/
def MovesVisibly (ψ : S →+* MvPowerSeries σ S) (B : Set S) : Prop :=
  ∃ d : σ →₀ ℕ, d ≠ 0 ∧ ((∃ f, IsUnit (coeff d (ψ f))) ∨
    ∃ m ∈ B, ∃ c, IsUnit c ∧ coeff d (ψ m) = c * m)

/-- At a centred point, an element of value `1` is a unit. -/
theorem isUnit_of_seminorm_eq_one [IsLocalRing S] {w₀ : MulRingSeminorm S}
    (hm : ∀ s ∈ IsLocalRing.maximalIdeal S, w₀ s < 1) {c : S} (hc : w₀ c = 1) : IsUnit c := by
  by_contra h
  exact (hm c ((IsLocalRing.mem_maximalIdeal c).2 h)).ne hc

end Visible

section Criterion

variable {σ : Type*} [Finite σ] {w : MulRingSeminorm S} (hna : IsNonarchimedean (w : S → ℝ))
  (hw1 : ∀ s, w s ≤ 1) {ψ : S →+* MvPowerSeries σ S} (hψ0 : ∀ f, constantCoeff (ψ f) = f)
  {τ : R →+* MvPowerSeries σ R} {v : S}

include hna hw1 hψ0 in
/-- **Criterion B (Lemma 14.10), local form.** Let `ψ` be `τ` rescaled by `v`, let the coefficients of `ψ(z_j)` lie in `z_j S`, and let `ϖ ∈ R` be a boundary section, with the Taylor coefficients of `ϖ` in `ϖ R` and `w(ϖ) > 0`. If `ψ` moves `S` visibly relative to the elements some power of `ϖ` falls into, then for `r ∈ [0, 1]` every Taylor coefficient of degree `d` of an element `g` of `J = (z_i)` has `w(τ(g)_d) r^|d| ≤ w(z_j)` if and only if `r ≤ w(v)`. -/
theorem ballSup_le_iff [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S)) [Fintype ι] (D : StalkData R S z)
    (hψ : ∀ g d, coeff d (ψ (algebraMap R S g)) = v ^ d.degree * algebraMap R S (coeff d (τ g)))
    (hs : algebraMap R S (z D.j) ∈ coeffSelf ψ) (hz : 0 < w (algebraMap R S (z D.j)))
    {ϖ : R} (hϖτ : ∀ d, coeff d (τ ϖ) ∈ Ideal.span {ϖ}) (hϖ : 0 < w (algebraMap R S ϖ))
    (hvis : MovesVisibly ψ {m | ∃ (n : ℕ) (a : S), algebraMap R S ϖ ^ n = a * m})
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (∀ g ∈ Ideal.span (Set.range z), ∀ d : σ →₀ ℕ,
        w (algebraMap R S (coeff d (τ g))) * r ^ d.degree ≤ w (algebraMap R S (z D.j))) ↔
      r ≤ w v := by
  classical
  set zj := algebraMap R S (z D.j)
  constructor
  · intro hB
    by_contra hlt
    rw [not_le] at hlt
    -- the radius `r' > 1` with `w(v) r' ≤ r`
    obtain ⟨r', h1r', hvr'⟩ : ∃ r' : ℝ, 1 < r' ∧ w v * r' ≤ r := by
      rcases (apply_nonneg w v).eq_or_lt with hv0 | hv0
      · exact ⟨2, one_lt_two, by rw [← hv0, zero_mul]; exact hr.1⟩
      · exact ⟨r / w v, (one_lt_div hv0).2 hlt, (mul_div_cancel₀ _ hv0.ne').le⟩
    have hr' : 0 < r' := zero_lt_one.trans h1r'
    have hkey : ∀ g d, w (coeff d (ψ (algebraMap R S g))) * r' ^ d.degree ≤
        w (algebraMap R S (coeff d (τ g))) * r ^ d.degree := fun g d => by
      rw [hψ, map_mul, map_pow, mul_comm (w v ^ _), mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (apply_nonneg w v) hr'.le)
        hvr' _) (apply_nonneg w _)
    have hR : ∀ g d, w (coeff d (ψ (algebraMap R S g))) * r' ^ d.degree ≤ 1 := fun g d =>
      (hkey g d).trans ((mul_le_mul (hw1 _) (pow_le_one₀ hr.1 hr.2) (pow_nonneg hr.1 _)
        zero_le_one).trans_eq (one_mul 1))
    have hJ : ∀ i d, w (coeff d (ψ (algebraMap R S (z i)))) * r' ^ d.degree ≤ w zj := fun i d =>
      (hkey _ d).trans (hB _ (Ideal.subset_span ⟨i, rfl⟩) d)
    have hall := term_le_one_of_stalkData hna hw1 hψ0 hinj D hr' hz hR hJ
    obtain ⟨d, hd, hv⟩ := hvis
    have hdeg : d.degree ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff _).1 h)
    have hpow : 1 < r' ^ d.degree := one_lt_pow₀ h1r' hdeg
    rcases hv with ⟨f, hf⟩ | ⟨m, ⟨n, a, ha⟩, c, hc, hcm⟩
    · have h := hall f d
      rw [seminorm_isUnit hw1 hf, one_mul] at h
      exact absurd h (not_le.2 hpow)
    · have hN : ∀ f, HasGaussNorm w (fun _ => r') (ψ f) := fun f =>
        GaussSeries.hasGaussNorm_of_le w (hall f)
      have hϖN : gaussNorm w (fun _ => r') (ψ (algebraMap R S ϖ)) ≤ w (algebraMap R S ϖ) := by
        refine GaussSeries.gaussNorm_le w (apply_nonneg w _) fun d => (hkey ϖ d).trans ?_
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (hϖτ d)
        rw [← ht, map_mul, map_mul]
        calc w (algebraMap R S t) * w (algebraMap R S ϖ) * r ^ d.degree ≤
              1 * w (algebraMap R S ϖ) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hw1 _) (apply_nonneg w _))
                (pow_le_one₀ hr.1 hr.2) (pow_nonneg hr.1 _) (by positivity)
          _ = w (algebraMap R S ϖ) := by ring
      have hpowN : gaussNorm w (fun _ => r') (ψ (algebraMap R S ϖ ^ n)) ≤ w (algebraMap R S ϖ) ^ n := by
        rw [map_pow, GaussSeries.gaussNorm_pow hna hr' (hN _)]
        exact pow_le_pow_left₀ (GaussSeries.gaussNorm_nonneg' w r' _) hϖN n
      have hmul : gaussNorm w (fun _ => r') (ψ (algebraMap R S ϖ ^ n)) = gaussNorm w (fun _ => r') (ψ a) * gaussNorm w (fun _ => r') (ψ m) := by
        rw [ha, map_mul, GaussSeries.gaussNorm_mul hna hr' (hN a) (hN m)]
      have ha0 : w a ≤ gaussNorm w (fun _ => r') (ψ a) := by
        simpa [coeff_zero_eq_constantCoeff_apply, hψ0] using
          GaussSeries.term_le_gaussNorm w (hN a) 0
      have hm0 : w m * r' ^ d.degree ≤ gaussNorm w (fun _ => r') (ψ m) := by
        have h := GaussSeries.term_le_gaussNorm w (hN m) d
        rwa [hcm, map_mul, seminorm_isUnit hw1 hc, one_mul] at h
      have hϖn : w (algebraMap R S ϖ) ^ n = w a * w m := by rw [← map_pow, ha, map_mul]
      have hpos : 0 < w (algebraMap R S ϖ) ^ n := pow_pos hϖ n
      have h1 : w a * w m * r' ^ d.degree ≤ w (algebraMap R S ϖ) ^ n :=
        calc w a * w m * r' ^ d.degree = w a * (w m * r' ^ d.degree) := by ring
          _ ≤ gaussNorm w (fun _ => r') (ψ a) * gaussNorm w (fun _ => r') (ψ m) := mul_le_mul ha0 hm0 (by positivity)
              (GaussSeries.gaussNorm_nonneg' w r' _)
          _ ≤ _ := hmul ▸ hpowN
      rw [← hϖn] at h1
      nlinarith
  · intro hrv g hg d
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hg
    have hdiv : algebraMap R S (∑ i, c i * z i) = zj * ∑ i, algebraMap R S (c i) * D.w i := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← D.mul_w i]
      ring
    have hmem : coeff d (ψ (algebraMap R S (∑ i, c i * z i))) ∈ Ideal.span {zj} := by
      rw [hdiv, map_mul, MvPowerSeries.coeff_mul]
      exact Submodule.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (hs p.1)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hmem
    have hv : w v ^ d.degree * w (algebraMap R S (coeff d (τ (∑ i, c i * z i)))) ≤ w zj := by
      rw [← map_pow, ← map_mul, ← hψ, ← hb, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg w _) (hw1 _)
    calc w (algebraMap R S (coeff d (τ (∑ i, c i * z i)))) * r ^ d.degree ≤
          w (algebraMap R S (coeff d (τ (∑ i, c i * z i)))) * w v ^ d.degree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hrv _) (apply_nonneg w _)
      _ ≤ w zj := by rw [mul_comm]; exact hv

end Criterion

end CriterionB

end Singularity
