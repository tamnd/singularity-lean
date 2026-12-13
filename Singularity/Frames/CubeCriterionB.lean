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

end CriterionB

end Singularity
