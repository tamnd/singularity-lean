/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdjoinRoot
import Singularity.Flows.HasseSchmidt
import Singularity.Valuation.ArtinSchreier

/-!
# Hasse-Schmidt maps through Artin-Schreier extensions

This file proves Proposition 18.5.4 of Volume 10. Let `θ` be a Hasse-Schmidt map of a field `K` of characteristic `p`, let `h ∈ K` and let `L = K[Z]/(Z^p - Z - h)`, with `z` the class of `Z`. Put `δ = θ(h) - h`, an element of `t L⟦t⟧`. Then the series `Λ = -∑_{j ≥ 0} δ^{p^j}` converges `t`-adically and satisfies `Λ^p - Λ = δ`, and `θ` has exactly one extension to a Hasse-Schmidt map `Θ` of `L`, given by `Θ(z) = z + Λ`. For `λ ∈ L`, `Θ(z) = z + λ t` exactly when `θ(h) = h - λ t + λ^p t^p`.

The book asks `Z^p - Z - h` to be irreducible, so that `L` is the field `K(z)`. The proof does not use it: `Z^p - Z - h` has degree `p`, so `K` embeds in `L` and `L` has characteristic `p`. The polynomial is `Singularity.artinSchreierPoly` of Volume 3.

The coefficient of `t^n` in `Λ` is `-∑_{j ≤ n} [t^n] δ^{p^j}` (`Singularity.artinSchreierCorrection`), since `δ^{p^j}` lies in `t^{p^j} L⟦t⟧` and `n < p^j` for `j > n`. So `Λ` agrees with the partial sum `-∑_{j < N} δ^{p^j}` modulo `t^N`, and `Λ^p - Λ - δ` is divisible by every `t^N`. Uniqueness: an element `μ` of `t L⟦t⟧` with `μ^p = μ` is `μ^{p^j}` for every `j`, so it is `0`.

## Main definitions

* `Singularity.artinSchreierCorrection p δ`: the series `Λ = -∑_{j ≥ 0} δ^{p^j}`.
* `Singularity.HasseSchmidtMap.artinSchreierExtend θ p h`: the extension `Θ` of `θ` to `L` with `Θ(z) = z + Λ`.

## Main results

* `Singularity.X_pow_dvd_artinSchreierCorrection_add`: `Λ ≡ -∑_{j < N} δ^{p^j}` modulo `t^N`.
* `Singularity.artinSchreierCorrection_pow_sub`: `Λ^p - Λ = δ`.
* `Singularity.HasseSchmidtMap.hasseSchmidt_extend_artinSchreier`: Proposition 18.5.4, `θ` has exactly one extension to a Hasse-Schmidt map of `L`.
* `Singularity.HasseSchmidtMap.artinSchreierExtend_root_eq_iff`: Proposition 18.5.4, `Θ(z) = z + λ t` exactly when `θ(h) = h - λ t + λ^p t^p`.
-/

open PowerSeries

noncomputable section

namespace Singularity

section Correction

variable {R : Type*} [CommRing R] {p : ℕ}

variable (p) in
/-- The series `Λ = -∑_{j ≥ 0} δ^{p^j}` of Proposition 18.5.4, for `δ ∈ t R⟦t⟧`. Its coefficient of `t^n` is `-∑_{j ≤ n} [t^n] δ^{p^j}`; the terms with `j > n` vanish because `δ^{p^j} ∈ t^{p^j} R⟦t⟧`. -/
def artinSchreierCorrection (δ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => -∑ j ∈ Finset.range (n + 1), coeff n (δ ^ p ^ j)

/-- If `t` divides `δ`, then the coefficient of `t^n` in `δ^{p^j}` is `0` for `n < p^j`. -/
theorem coeff_pow_pow_eq_zero {δ : R⟦X⟧} (hδ : X ∣ δ) {n j : ℕ} (h : n < p ^ j) :
    coeff n (δ ^ p ^ j) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd hδ _) n h

/-- The series `Λ` is the `t`-adic limit of the partial sums `-∑_{j < N} δ^{p^j}`: `Λ + ∑_{j < N} δ^{p^j}` is divisible by `t^N`. -/
theorem X_pow_dvd_artinSchreierCorrection_add [hp : Fact p.Prime] {δ : R⟦X⟧} (hδ : X ∣ δ)
    (N : ℕ) : X ^ N ∣ artinSchreierCorrection p δ + ∑ j ∈ Finset.range N, δ ^ p ^ j := by
  refine X_pow_dvd_iff.2 fun n hn => ?_
  have hsub : ∑ j ∈ Finset.range (n + 1), coeff n (δ ^ p ^ j) =
      ∑ j ∈ Finset.range N, coeff n (δ ^ p ^ j) := by
    refine Finset.sum_subset (Finset.range_subset_range.2 hn) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    have := Nat.lt_pow_self (n := j) hp.out.one_lt
    exact coeff_pow_pow_eq_zero hδ (by omega)
  rw [map_add, artinSchreierCorrection, coeff_mk, map_sum, ← hsub, neg_add_cancel]

/-- If `t` divides `δ`, then `t` divides `Λ`. -/
theorem X_dvd_artinSchreierCorrection [Fact p.Prime] {δ : R⟦X⟧} (hδ : X ∣ δ) :
    X ∣ artinSchreierCorrection p δ := by
  have h := X_pow_dvd_artinSchreierCorrection_add (p := p) hδ 1
  rw [pow_one, Finset.sum_range_one, pow_zero, pow_one] at h
  exact (dvd_add_left hδ).1 h

/-- Proposition 18.5.4: the series `Λ = -∑_{j ≥ 0} δ^{p^j}` satisfies `Λ^p - Λ = δ`. -/
theorem artinSchreierCorrection_pow_sub [hp : Fact p.Prime] [CharP R p] {δ : R⟦X⟧}
    (hδ : X ∣ δ) : artinSchreierCorrection p δ ^ p - artinSchreierCorrection p δ = δ := by
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom C_injective p
  have hdvd : ∀ N, X ^ N ∣ artinSchreierCorrection p δ ^ p - artinSchreierCorrection p δ - δ := by
    intro N
    have hT : (∑ j ∈ Finset.range N, δ ^ p ^ j) ^ p + δ =
        ∑ j ∈ Finset.range N, δ ^ p ^ j + δ ^ p ^ N := by
      have h1 := Finset.sum_range_succ (fun j => δ ^ p ^ j) N
      have h2 := Finset.sum_range_succ' (fun j => δ ^ p ^ j) N
      simp only [pow_zero, pow_one] at h2
      rw [← h1, h2, sum_pow_char]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_succ]
    have hX := X_pow_dvd_artinSchreierCorrection_add (p := p) hδ N
    have heq : artinSchreierCorrection p δ ^ p - artinSchreierCorrection p δ - δ =
        (artinSchreierCorrection p δ + ∑ j ∈ Finset.range N, δ ^ p ^ j) ^ p -
          (artinSchreierCorrection p δ + ∑ j ∈ Finset.range N, δ ^ p ^ j) - δ ^ p ^ N := by
      rw [add_pow_char]
      linear_combination -hT
    rw [heq]
    refine dvd_sub (dvd_sub (hX.trans (dvd_pow_self _ hp.out.ne_zero)) hX) ?_
    exact (pow_dvd_pow X (Nat.lt_pow_self hp.out.one_lt).le).trans (pow_dvd_pow_of_dvd hδ _)
  rw [← sub_eq_zero]
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.1 (hdvd (n + 1)) n (Nat.lt_succ_self n)

/-- An element `μ` of `t R⟦t⟧` with `μ^p = μ` is `0`, since `μ = μ^{p^j}` lies in `t^{p^j} R⟦t⟧` for every `j`. -/
theorem eq_zero_of_pow_eq_self [hp : Fact p.Prime] {μ : R⟦X⟧} (hμ : X ∣ μ) (h : μ ^ p = μ) :
    μ = 0 := by
  have hpow : ∀ j, μ ^ p ^ j = μ := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_one]
    | succ j ih => rw [pow_succ, pow_mul, ih, h]
  ext n
  rw [map_zero, ← hpow n]
  exact coeff_pow_pow_eq_zero hμ (Nat.lt_pow_self hp.out.one_lt)

/-- The equation `Λ^p - Λ = δ` has at most one solution in `t R⟦t⟧`. -/
theorem eq_of_pow_sub_eq [Fact p.Prime] [CharP R p] {Λ Λ' : R⟦X⟧} (hΛ : X ∣ Λ) (hΛ' : X ∣ Λ')
    (h : Λ' ^ p - Λ' = Λ ^ p - Λ) : Λ' = Λ := by
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom C_injective p
  rw [← sub_eq_zero]
  refine eq_zero_of_pow_eq_self (p := p) (dvd_sub hΛ' hΛ) ?_
  rw [sub_pow_char]
  linear_combination h

end Correction

/-- A Hasse-Schmidt map moves every `h` by an element of `t K⟦t⟧`, so `t` divides the image of `θ(h) - h` in `S⟦t⟧`. -/
theorem HasseSchmidtMap.X_dvd_map_sub {K S : Type*} [CommRing K] [CommRing S]
    (θ : HasseSchmidtMap K) (h : K) (f : K →+* S) : X ∣ PowerSeries.map f (θ.toRingHom h - C h) := by
  have hX : X ∣ θ.toRingHom h - C h :=
    X_dvd_iff.2 (by rw [map_sub, θ.constantCoeff_apply', constantCoeff_C, sub_self])
  simpa only [PowerSeries.map_X] using map_dvd (PowerSeries.map f) hX

/-- In `L = K[Z]/(Z^p - Z - h)` the class `z` of `Z` satisfies `z^p - z - h = 0`. -/
theorem root_pow_sub_root_artinSchreierPoly {K : Type*} [CommRing K] (p : ℕ) (h : K) :
    AdjoinRoot.root (artinSchreierPoly p h) ^ p - AdjoinRoot.root (artinSchreierPoly p h) -
      AdjoinRoot.of (artinSchreierPoly p h) h = 0 := by
  have hz := AdjoinRoot.eval₂_root (artinSchreierPoly p h)
  rwa [Polynomial.eval₂_eq_eval_map, map_artinSchreierPoly, eval_artinSchreierPoly] at hz

section Extension

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The ring `L = K[Z]/(Z^p - Z - h)` has characteristic `p`, since `Z^p - Z - h` has degree `p` and so `K` embeds in `L`. -/
instance charP_adjoinRoot_artinSchreierPoly (h : K) :
    CharP (AdjoinRoot (artinSchreierPoly p h)) p := by
  have hinj : Function.Injective (algebraMap K (AdjoinRoot (artinSchreierPoly p h))) := by
    rw [AdjoinRoot.algebraMap_eq]
    refine AdjoinRoot.of.injective_of_degree_ne_zero ?_
    rw [Polynomial.degree_eq_natDegree (artinSchreierPoly_monic p h).ne_zero,
      artinSchreierPoly_natDegree]
    exact_mod_cast hp.out.ne_zero
  exact charP_of_injective_algebraMap hinj p

variable (θ : HasseSchmidtMap K) (h : K)

/-- In `L⟦t⟧`, `(z + μ)^p - (z + μ) - θ(h) = μ^p - μ - δ` with `δ = θ(h) - h`, because `z^p - z = h`. -/
theorem HasseSchmidtMap.artinSchreier_eval (μ : (AdjoinRoot (artinSchreierPoly p h))⟦X⟧) :
    (C (AdjoinRoot.root (artinSchreierPoly p h)) + μ) ^ p -
        (C (AdjoinRoot.root (artinSchreierPoly p h)) + μ) -
        PowerSeries.map (AdjoinRoot.of (artinSchreierPoly p h)) (θ.toRingHom h) =
      μ ^ p - μ - PowerSeries.map (AdjoinRoot.of (artinSchreierPoly p h)) (θ.toRingHom h - C h) := by
  have : CharP (AdjoinRoot (artinSchreierPoly p h))⟦X⟧ p :=
    charP_of_injective_ringHom C_injective p
  have hz : (C (AdjoinRoot.root (artinSchreierPoly p h)) :
      (AdjoinRoot (artinSchreierPoly p h))⟦X⟧) ^ p =
      C (AdjoinRoot.root (artinSchreierPoly p h)) + C (AdjoinRoot.of (artinSchreierPoly p h) h) := by
    rw [← map_pow, ← map_add]
    congr 1
    linear_combination root_pow_sub_root_artinSchreierPoly p h
  rw [add_pow_char, map_sub, PowerSeries.map_C]
  linear_combination hz

/-- The element `z + Λ` of `L⟦t⟧` is a root of `Z^p - Z - θ(h)`. -/
theorem HasseSchmidtMap.eval₂_artinSchreierPoly :
    (artinSchreierPoly p h).eval₂
        ((PowerSeries.map (AdjoinRoot.of (artinSchreierPoly p h))).comp θ.toRingHom)
        (C (AdjoinRoot.root (artinSchreierPoly p h)) + artinSchreierCorrection p
          (PowerSeries.map (AdjoinRoot.of (artinSchreierPoly p h)) (θ.toRingHom h - C h))) = 0 := by
  rw [Polynomial.eval₂_eq_eval_map, map_artinSchreierPoly, eval_artinSchreierPoly,
    RingHom.comp_apply, θ.artinSchreier_eval p h,
    artinSchreierCorrection_pow_sub (p := p) (θ.X_dvd_map_sub h _), sub_self]

/-- The ring map `L → L⟦t⟧` of Proposition 18.5.4: it is `θ` on `K` and sends `z` to `z + Λ`, with `Λ = -∑_{j ≥ 0} δ^{p^j}` and `δ = θ(h) - h`. -/
def HasseSchmidtMap.artinSchreierLift :
    AdjoinRoot (artinSchreierPoly p h) →+* (AdjoinRoot (artinSchreierPoly p h))⟦X⟧ :=
  AdjoinRoot.lift ((PowerSeries.map (AdjoinRoot.of _)).comp θ.toRingHom)
    (C (AdjoinRoot.root _) +
      artinSchreierCorrection p (PowerSeries.map (AdjoinRoot.of _) (θ.toRingHom h - C h)))
    (θ.eval₂_artinSchreierPoly p h)

/-- Proposition 18.5.4, existence: the extension `Θ` of the Hasse-Schmidt map `θ` of `K` to `L = K[Z]/(Z^p - Z - h)`, with `Θ(z) = z + Λ`. -/
def HasseSchmidtMap.artinSchreierExtend : HasseSchmidtMap (AdjoinRoot (artinSchreierPoly p h)) where
  toRingHom := θ.artinSchreierLift p h
  constantCoeff_apply' g := by
    have hext : constantCoeff.comp (θ.artinSchreierLift p h) = RingHom.id _ := by
      refine AdjoinRoot.ringHom_ext (RingHom.ext fun a => ?_) ?_
      · rw [RingHom.comp_apply, RingHom.comp_apply, HasseSchmidtMap.artinSchreierLift,
          AdjoinRoot.lift_of, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply, θ.constantCoeff_apply',
          RingHom.comp_apply, RingHom.id_apply]
      · rw [RingHom.comp_apply, HasseSchmidtMap.artinSchreierLift, AdjoinRoot.lift_root, map_add,
          constantCoeff_C, X_dvd_iff.1 (X_dvd_artinSchreierCorrection (p := p) (θ.X_dvd_map_sub h _)),
          add_zero, RingHom.id_apply]
    exact RingHom.congr_fun hext g

/-- The extension `Θ` agrees with `θ` on `K`. -/
theorem HasseSchmidtMap.artinSchreierExtend_of (g : K) :
    (θ.artinSchreierExtend p h).toRingHom (AdjoinRoot.of _ g) =
      PowerSeries.map (AdjoinRoot.of _) (θ.toRingHom g) :=
  AdjoinRoot.lift_of (θ.eval₂_artinSchreierPoly p h)

/-- The extension `Θ` sends `z` to `z + Λ`. -/
theorem HasseSchmidtMap.artinSchreierExtend_root :
    (θ.artinSchreierExtend p h).toRingHom (AdjoinRoot.root _) = C (AdjoinRoot.root _) +
      artinSchreierCorrection p (PowerSeries.map (AdjoinRoot.of _) (θ.toRingHom h - C h)) :=
  AdjoinRoot.lift_root (θ.eval₂_artinSchreierPoly p h)

/-- Proposition 18.5.4, uniqueness: a Hasse-Schmidt map of `L` that agrees with `θ` on `K` is `Θ`. -/
theorem HasseSchmidtMap.toRingHom_eq_artinSchreierExtend
    (Θ' : HasseSchmidtMap (AdjoinRoot (artinSchreierPoly p h)))
    (hΘ' : ∀ g, Θ'.toRingHom (AdjoinRoot.of _ g) = PowerSeries.map (AdjoinRoot.of _) (θ.toRingHom g)) :
    Θ'.toRingHom = (θ.artinSchreierExtend p h).toRingHom := by
  have hδ := θ.X_dvd_map_sub h (AdjoinRoot.of (artinSchreierPoly p h))
  obtain ⟨μ, hμ⟩ : ∃ μ, Θ'.toRingHom (AdjoinRoot.root (artinSchreierPoly p h)) =
      C (AdjoinRoot.root (artinSchreierPoly p h)) + μ :=
    ⟨Θ'.toRingHom (AdjoinRoot.root _) - C (AdjoinRoot.root _), by ring⟩
  have hμX : X ∣ μ := by
    refine X_dvd_iff.2 ?_
    have h0 := congrArg constantCoeff hμ
    rw [Θ'.constantCoeff_apply', map_add, constantCoeff_C] at h0
    linear_combination -h0
  have hz := congrArg Θ'.toRingHom (root_pow_sub_root_artinSchreierPoly p h)
  rw [map_sub, map_sub, map_pow, map_zero, hΘ', hμ, θ.artinSchreier_eval p h] at hz
  have hμΛ := eq_of_pow_sub_eq (p := p) (X_dvd_artinSchreierCorrection hδ) hμX
    (by rw [artinSchreierCorrection_pow_sub (p := p) hδ]; linear_combination hz)
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun g => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, hΘ', artinSchreierExtend_of]
  · rw [hμ, hμΛ, artinSchreierExtend_root]

/-- Proposition 18.5.4: a Hasse-Schmidt map `θ` of `K` has exactly one extension to a Hasse-Schmidt map of `L = K[Z]/(Z^p - Z - h)`. -/
theorem HasseSchmidtMap.hasseSchmidt_extend_artinSchreier :
    ∃! Θ : HasseSchmidtMap (AdjoinRoot (artinSchreierPoly p h)),
      ∀ g, Θ.toRingHom (AdjoinRoot.of _ g) = PowerSeries.map (AdjoinRoot.of _) (θ.toRingHom g) := by
  refine ⟨θ.artinSchreierExtend p h, θ.artinSchreierExtend_of p h, fun Θ' hΘ' => ?_⟩
  obtain ⟨Θ'', h''⟩ := Θ'
  have e := θ.toRingHom_eq_artinSchreierExtend p h ⟨Θ'', h''⟩ hΘ'
  dsimp only at e
  subst e
  rfl

/-- Proposition 18.5.4: for `λ ∈ L`, `Θ(z) = z + λ t` exactly when `θ(h) = h - λ t + λ^p t^p`. -/
theorem HasseSchmidtMap.artinSchreierExtend_root_eq_iff (c : AdjoinRoot (artinSchreierPoly p h)) :
    (θ.artinSchreierExtend p h).toRingHom (AdjoinRoot.root _) = C (AdjoinRoot.root _) + C c * X ↔
      PowerSeries.map (AdjoinRoot.of _) (θ.toRingHom h) =
        C (AdjoinRoot.of _ h) - C c * X + C (c ^ p) * X ^ p := by
  have : CharP (AdjoinRoot (artinSchreierPoly p h))⟦X⟧ p :=
    charP_of_injective_ringHom C_injective p
  have hδ := θ.X_dvd_map_sub h (AdjoinRoot.of (artinSchreierPoly p h))
  have hc : (C c * X : (AdjoinRoot (artinSchreierPoly p h))⟦X⟧) ^ p = C (c ^ p) * X ^ p := by
    rw [mul_pow, map_pow]
  rw [artinSchreierExtend_root, add_right_inj]
  constructor
  · intro e
    have h1 := artinSchreierCorrection_pow_sub (p := p) hδ
    rw [e, hc, map_sub, PowerSeries.map_C] at h1
    linear_combination -h1
  · intro e
    refine eq_of_pow_sub_eq (p := p) (dvd_mul_left X (C c)) (X_dvd_artinSchreierCorrection hδ) ?_
    rw [artinSchreierCorrection_pow_sub (p := p) hδ, hc, map_sub, PowerSeries.map_C, e]
    ring

end Extension

end Singularity
