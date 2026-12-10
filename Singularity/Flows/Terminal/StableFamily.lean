/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Kaehler.Basic
import Singularity.Flows.GaussNorm
import Singularity.Flows.HasseSchmidt

/-!
# Convergent stable families and Weierstrass divisors

This file sets up the objects of the passage from Statement F to Statement T (Question 25.2.2 of Volume 10). Let `v` be a rank one valuation of a field `K`, written multiplicatively, `θ` a Hasse-Schmidt map of `K` and `ρ > 0` a radius. The flow `θ` is then studied on the disc of radius `ρ`: an element `g` is seen as the power series `θ(g) = Σ θ_m(g) T^m`, with its Gauss norm `‖θ(g)‖_ρ = sup_m |θ_m g| ρ^m`.

* An element `g ≠ 0` has index zero at `ρ` if the constant term dominates strictly: `|θ_m g| ρ^m < |g|` for `m > 0`. Such `g` has no zero on the flow disc, and is a unit of the analytic functions there.
* A convergent stable family at `ρ` on a `k`-subalgebra `A` of `K` is the analytic setting: `θ(g)` converges on the closed disc of radius `ρ` for `g ∈ A`, `A` is stable under every `θ_m` and contains the inverses of its elements of index zero, the radius `ρ` is irrational with respect to the values of `K`, `θ` is a coaction of the additive group up to a factor `c < 1` of the Gauss norm, and some element of `A` vanishes on the flow disc.
* A Weierstrass divisor is an element `W ∈ A` whose series has a single dominant term, of index `q > 0`, and by which every element of `A` can be divided up to an arbitrarily small remainder or a remainder of index zero.
* `A` has bounded dual derivations if it is essentially of finite type with fraction field `K`, and the coordinates of the universal derivation on a finite family of elements of `A` are bounded for the Gauss norm at `ρ`.

## Main definitions

* `Singularity.HasseSchmidtMap.flowNorm v θ ρ g`: the Gauss norm `‖θ(g)‖_ρ`, Mathlib's `PowerSeries.gaussNorm` of `θ(g)` for the real function `a ↦ v a`.
* `Singularity.HasseSchmidtMap.IsIndexZero v θ ρ g`: `g ≠ 0` and `|θ_m g| ρ^m < |g|` for `m > 0`.
* `Singularity.HasseSchmidtMap.IsConvergentStableFamily v θ ρ A c`: the analytic setting above, with constant `c`.
* `Singularity.HasseSchmidtMap.HasBoundedDualDerivations v θ ρ A`: bounded dual derivations on `A`.
* `Singularity.HasseSchmidtMap.IsWeierstrassDivisor v θ ρ A W`: `W` is a Weierstrass divisor in `A`.

## Main results

* `Singularity.HasseSchmidtMap.hasGaussNorm_of_tendsto`: a series whose terms at `ρ` tend to `0` has a finite Gauss norm.
* `Singularity.HasseSchmidtMap.le_flowNorm` and `Singularity.HasseSchmidtMap.valuation_le_flowNorm`: each term, in particular `|g|`, is at most the Gauss norm.
* `Singularity.HasseSchmidtMap.IsIndexZero.flowNorm_eq`: an element of index zero with a convergent series has Gauss norm `|g|`.
* `Singularity.HasseSchmidtMap.IsConvergentStableFamily.flowNorm_mul`: the Gauss norm is multiplicative on `A`.
-/

open PowerSeries Filter Topology NNReal

namespace Singularity.HasseSchmidtMap

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (θ : HasseSchmidtMap K) (ρ : ℝ≥0)

/-- The Gauss norm `‖θ(g)‖_ρ = sup_m |θ_m g| ρ^m` of the series of `g` under the flow `θ` at radius `ρ`. It is Mathlib's `PowerSeries.gaussNorm` for the function `a ↦ v a`, and so is `0` when the supremum is infinite. -/
noncomputable def flowNorm (g : K) : ℝ :=
  PowerSeries.gaussNorm (fun a => (v a : ℝ)) ρ (θ.toRingHom g)

/-- An element `g` has index zero at radius `ρ`: `g ≠ 0` and the constant term of its series dominates strictly, `|θ_m g| ρ^m < |g|` for `m > 0`. -/
def IsIndexZero (g : K) : Prop :=
  g ≠ 0 ∧ ∀ m : ℕ, 0 < m → v (θ.coeff m g) * ρ ^ m < v g

/-- A convergent stable family at radius `ρ` on the `k`-subalgebra `A`, with constant `c`.

* `0 < ρ` and `c < 1`.
* The radius is irrational for the values of `K`: `|a| ρ^i = |b| ρ^j` with `a ≠ 0` forces `i = j`.
* For `g ∈ A` the terms `|θ_m g| ρ^m` tend to `0`.
* `A` is stable under every `θ_m`, and contains the inverse of each of its elements of index zero.
* `θ` is a coaction of the additive group up to `c` times the Gauss norm: `|θ_m θ_l g - C(m + l, l) θ_{m+l} g| ρ^(m+l) ≤ c ‖θ(g)‖_ρ` for `g ∈ A`.
* Some non-zero element of `A` does not have index zero. -/
structure IsConvergentStableFamily {k : Type*} [Field k] [Algebra k K] (A : Subalgebra k K)
    (c : ℝ≥0) : Prop where
  pos : 0 < ρ
  lt_one : c < 1
  irrational : ∀ (a b : K) (i j : ℕ), a ≠ 0 → v a * ρ ^ i = v b * ρ ^ j → i = j
  tendsto : ∀ g ∈ A, Tendsto (fun m : ℕ => v (θ.coeff m g) * ρ ^ m) atTop (𝓝 0)
  coeff_mem : ∀ g ∈ A, ∀ m : ℕ, θ.coeff m g ∈ A
  inv_mem : ∀ g ∈ A, IsIndexZero v θ ρ g → g⁻¹ ∈ A
  almostIterative : ∀ g ∈ A, ∀ l m : ℕ,
    (v (θ.coeff m (θ.coeff l g) - ((m + l).choose l : K) * θ.coeff (m + l) g) * ρ ^ (m + l) : ℝ) ≤
      c * flowNorm v θ ρ g
  exists_not_isIndexZero : ∃ g ∈ A, g ≠ 0 ∧ ¬IsIndexZero v θ ρ g

/-- The `k`-subalgebra `A` has bounded dual derivations at radius `ρ`: it is essentially of finite type over `k`, every element of `K` is a quotient of two elements of `A`, and there are `τ_1, ..., τ_n ∈ A` and maps `d_j : A → A` with `dg = Σ_j d_j(g) dτ_j` in the Kähler differentials of `A` over `k`, and `‖θ(d_j g)‖_ρ ≤ C ‖θ(g)‖_ρ`. -/
def HasBoundedDualDerivations {k : Type*} [Field k] [Algebra k K] (A : Subalgebra k K) : Prop :=
  Algebra.EssFiniteType k A ∧ (∀ g : K, ∃ a ∈ A, ∃ b ∈ A, g = a / b) ∧
    ∃ (n : ℕ) (τ : Fin n → A) (d : Fin n → A → A) (C : ℝ),
      (∀ g : A, KaehlerDifferential.D k A g = ∑ j, d j g • KaehlerDifferential.D k A (τ j)) ∧
      ∀ (j : Fin n) (g : A), flowNorm v θ ρ (d j g : K) ≤ C * flowNorm v θ ρ (g : K)

/-- The element `W` is a Weierstrass divisor in `A` at radius `ρ`: `W ∈ A`, the series of `W` has a single dominant term, of some index `q > 0`, and every `g ∈ A` is divisible by `W` up to a small remainder or a remainder of index zero: for each `ε > 0` there is `x ∈ A` with `‖θ(Wx)‖_ρ ≤ ‖θ(g)‖_ρ` and either `‖θ(g - Wx)‖_ρ ≤ ε` or `g - Wx` of index zero. -/
def IsWeierstrassDivisor {k : Type*} [Field k] [Algebra k K] (A : Subalgebra k K) (W : K) :
    Prop :=
  W ∈ A ∧
    (∃ q : ℕ, 0 < q ∧ ∀ m : ℕ, m ≠ q → v (θ.coeff m W) * ρ ^ m < v (θ.coeff q W) * ρ ^ q) ∧
    ∀ g ∈ A, ∀ ε : ℝ, 0 < ε → ∃ x ∈ A, flowNorm v θ ρ (W * x) ≤ flowNorm v θ ρ g ∧
      (flowNorm v θ ρ (g - W * x) ≤ ε ∨ IsIndexZero v θ ρ (g - W * x))

variable {v θ ρ}

/-- A series whose terms at `ρ` tend to `0` has a finite Gauss norm. -/
theorem hasGaussNorm_of_tendsto {g : K}
    (h : Tendsto (fun m : ℕ => v (θ.coeff m g) * ρ ^ m) atTop (𝓝 0)) :
    HasGaussNorm (fun a => (v a : ℝ)) ρ (θ.toRingHom g) := by
  obtain ⟨B, hB⟩ := h.bddAbove_range
  refine ⟨B, ?_⟩
  rintro _ ⟨m, rfl⟩
  have := hB ⟨m, rfl⟩
  simp only [coeff_apply] at this
  exact_mod_cast this

/-- Each term `|θ_m g| ρ^m` of a series with finite Gauss norm is at most the Gauss norm. -/
theorem le_flowNorm {g : K} (h : HasGaussNorm (fun a => (v a : ℝ)) ρ (θ.toRingHom g)) (m : ℕ) :
    (v (θ.coeff m g) * ρ ^ m : ℝ) ≤ flowNorm v θ ρ g := by
  simpa [flowNorm] using PowerSeries.le_gaussNorm _ _ _ h m

/-- The absolute value `|g|` is at most the Gauss norm of a series with finite Gauss norm. -/
theorem valuation_le_flowNorm {g : K}
    (h : HasGaussNorm (fun a => (v a : ℝ)) ρ (θ.toRingHom g)) : (v g : ℝ) ≤ flowNorm v θ ρ g := by
  have := le_flowNorm h 0
  rwa [coeff_zero_apply, pow_zero, mul_one] at this

/-- An element of index zero with a series of finite Gauss norm has Gauss norm `|g|`. -/
theorem IsIndexZero.flowNorm_eq {g : K} (hg : IsIndexZero v θ ρ g)
    (h : HasGaussNorm (fun a => (v a : ℝ)) ρ (θ.toRingHom g)) : flowNorm v θ ρ g = v g := by
  refine le_antisymm ?_ (valuation_le_flowNorm h)
  rw [flowNorm, PowerSeries.gaussNorm_eq]
  refine ciSup_le fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · show ((v (θ.coeff 0 g) : ℝ)) * (ρ : ℝ) ^ 0 ≤ v g
    rw [coeff_zero_apply, pow_zero, mul_one]
  · have := hg.2 m hm
    simp only [coeff_apply] at this
    exact_mod_cast this.le

/-- For a convergent stable family, the Gauss norm at `ρ` is multiplicative on `A`. -/
theorem IsConvergentStableFamily.flowNorm_mul {k : Type*} [Field k] [Algebra k K]
    {A : Subalgebra k K} {c : ℝ≥0} (hθ : IsConvergentStableFamily v θ ρ A c) {g h : K}
    (hg : g ∈ A) (hh : h ∈ A) : flowNorm v θ ρ (g * h) = flowNorm v θ ρ g * flowNorm v θ ρ h := by
  rw [flowNorm, map_mul]
  exact Singularity.PowerSeries.gaussNorm_mul v (by exact_mod_cast hθ.pos)
    (hasGaussNorm_of_tendsto (hθ.tendsto g hg)) (hasGaussNorm_of_tendsto (hθ.tendsto h hh))

end Singularity.HasseSchmidtMap
