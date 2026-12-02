/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.LogJacobianCoordinates

/-!
# The bound on the largest residual order `d^max`

Let `k` be a field of characteristic `p`, and let `E = V(∏_{i ∈ Δ} x_i)`. Corollary 3.8 of
research note 03 takes the largest residual order `d^max` of `z^p + g` over the systems of
coordinates adapted to `E` and over the representatives of `g` modulo `p`-th powers. It says that
`ρ ≤ d^max ≤ ρ + 1`, with `ρ` the log-Jacobian order of `g`.

This file defines `d^max` for the changes of coordinates of `k[x]` that are adapted to `E` and fix
the origin (`IsAdaptedChange`): the `k`-algebra automorphisms `φ` of `k[x]` with
`φ(x_l) = c_l x_l` for each `l ∈ Δ`, such that `φ` and its inverse fix the origin. The images
`φ(x_j)` of the free coordinates `j ∉ Δ` are arbitrary. The representatives of `g` in the new
coordinates are the polynomials `φ(g) + h^p`. The set `adaptedResidualOrders Δ p g` holds their
residual orders, and `residualOrderMax Δ p g` is its supremum in `ℕ∞`.

For a clean `g ≠ 0` the file proves `ρ ≤ d^max ≤ ρ + 1`, and `d^max = ρ` or `d^max = ρ + 1`. Each
residual order in these coordinates is `ρ` or `ρ + 1`. The proof applies Corollary 3.8 in each
system of adapted coordinates (`logJacobianOrder_le_residualOrderAlong_of_adapted`,
`residualOrderAlong_le_logJacobianOrder_add_one_of_adapted`).

## Main definitions

* `IsAdaptedChange Δ φ`: `φ` is an adapted change of coordinates of `k[x]` that fixes the origin.
* `adaptedResidualOrders Δ p g`: the residual orders of `z^p + φ(g) + h^p`.
* `residualOrderMax Δ p g`: the largest of them, `d^max`.

## Main results

* `logJacobianOrder_le_of_mem_adaptedResidualOrders`,
  `le_logJacobianOrder_add_one_of_mem_adaptedResidualOrders`: each element `d` of the set has
  `ρ ≤ d ≤ ρ + 1`.
* `eq_or_eq_add_one_of_mem_adaptedResidualOrders`: each element is `ρ` or `ρ + 1`.
* `logJacobianOrder_le_residualOrderMax`, `residualOrderMax_le_logJacobianOrder_add_one`:
  Corollary 3.8 of research note 03, `ρ ≤ d^max ≤ ρ + 1`.
* `residualOrderMax_eq_or`: `d^max = ρ` or `d^max = ρ + 1`.

## What is not proved

The note takes all regular systems of parameters of `k[[x]]` adapted to `E`, with
`x'_l = u_l x_l` for units `u_l` of `k[[x]]`. A polynomial automorphism with `φ(x_l) = u_l x_l`
has `u_l` constant, so the changes with units `u_l` that are not constant are not in the set. The
set of this file is the set of the note restricted to the polynomial changes of coordinates.

## References

* Research note 03, Section 3.4: Corollary 3.8.
* Volume 7, Section 3.1 of the handbook.
-/

open MvPolynomial

namespace Singularity

section Max

variable {σ k : Type*} [Field k]

/-- **An adapted change of coordinates** of `k[x]` that fixes the origin: a `k`-algebra
automorphism `φ` with `φ(x_l) = c_l x_l` for each `l ∈ Δ`, such that `φ` and its inverse send each
`x_i` to a polynomial with constant term `0`. -/
def IsAdaptedChange (Δ : Finset σ) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  (∃ ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k, (∀ h, ψ (φ h) = h) ∧ (∀ h, φ (ψ h) = h) ∧
    ∀ i, constantCoeff (ψ (X i)) = 0) ∧
  (∀ l ∈ Δ, ∃ c : k, φ (X l) = C c * X l) ∧ ∀ i, constantCoeff (φ (X i)) = 0

/-- The identity is an adapted change of coordinates. -/
theorem isAdaptedChange_id (Δ : Finset σ) :
    IsAdaptedChange Δ (AlgHom.id k (MvPolynomial σ k)) :=
  ⟨⟨AlgHom.id k _, fun _ => rfl, fun _ => rfl, fun i => by simp⟩,
    fun l _ => ⟨1, by simp⟩, fun i => by simp⟩

/-- **The residual orders in the adapted coordinates**: the residual orders of `z^p + φ(g) + h^p`
along `Δ`, for the adapted changes of coordinates `φ` and the polynomials `h`. -/
def adaptedResidualOrders (Δ : Finset σ) (p : ℕ) (g : MvPolynomial σ k) : Set ℕ∞ :=
  {d | ∃ φ, IsAdaptedChange Δ φ ∧ ∃ h : MvPolynomial σ k, d = residualOrderAlong Δ p (φ g + h ^ p)}

/-- **The largest residual order** `d^max` of research note 03, Corollary 3.8, over the adapted
changes of coordinates of `k[x]` and the representatives of `g` modulo `p`-th powers. -/
noncomputable def residualOrderMax (Δ : Finset σ) (p : ℕ) (g : MvPolynomial σ k) : ℕ∞ :=
  sSup (adaptedResidualOrders Δ p g)

/-- The residual order of `z^p + g + h^p` is in the set. -/
theorem residualOrderAlong_add_pow_mem_adaptedResidualOrders (Δ : Finset σ) (p : ℕ)
    (g h : MvPolynomial σ k) : residualOrderAlong Δ p (g + h ^ p) ∈ adaptedResidualOrders Δ p g :=
  ⟨AlgHom.id k _, isAdaptedChange_id Δ, h, rfl⟩

/-- The set of the residual orders is not empty. -/
theorem adaptedResidualOrders_nonempty (Δ : Finset σ) (p : ℕ) (g : MvPolynomial σ k) :
    (adaptedResidualOrders Δ p g).Nonempty :=
  ⟨_, residualOrderAlong_add_pow_mem_adaptedResidualOrders Δ p g 0⟩

/-- For `p ≠ 0`, the residual order of `z^p + g` in the given coordinates is in the set. -/
theorem residualOrderAlong_mem_adaptedResidualOrders (Δ : Finset σ) {p : ℕ} (hp : p ≠ 0)
    (g : MvPolynomial σ k) : residualOrderAlong Δ p g ∈ adaptedResidualOrders Δ p g := by
  have h := residualOrderAlong_add_pow_mem_adaptedResidualOrders Δ p g 0
  rwa [zero_pow hp, add_zero] at h

/-- For `p ≠ 0`, the residual order in the given coordinates is at most `d^max`. -/
theorem residualOrderAlong_le_residualOrderMax (Δ : Finset σ) {p : ℕ} (hp : p ≠ 0)
    (g : MvPolynomial σ k) : residualOrderAlong Δ p g ≤ residualOrderMax Δ p g :=
  le_sSup (residualOrderAlong_mem_adaptedResidualOrders Δ hp g)

variable [DecidableEq σ] [Fintype σ] (p : ℕ) [CharP k p] {Δ : Finset σ} {g : MvPolynomial σ k}

/-- **Corollary 3.8 of research note 03 in each adapted system of coordinates, lower bound**: for
a clean `g ≠ 0`, each element `d` of the set has `ρ ≤ d`. -/
theorem logJacobianOrder_le_of_mem_adaptedResidualOrders (hg : g ≠ 0) (hc : IsClean p g) {d : ℕ∞}
    (hd : d ∈ adaptedResidualOrders Δ p g) : logJacobianOrder Δ g ≤ d := by
  obtain ⟨φ, ⟨⟨ψ, hψφ, hφψ, h0ψ⟩, hφ, h0φ⟩, h, rfl⟩ := hd
  exact logJacobianOrder_le_residualOrderAlong_of_adapted p hψφ hφ h0φ h0ψ hg hc
    (logJacobian_map_add_pow_eq p hψφ hφψ hφ g h)

/-- **Corollary 3.8 of research note 03 in each adapted system of coordinates, upper bound**: for
a clean `g ≠ 0`, each element `d` of the set has `d ≤ ρ + 1`. -/
theorem le_logJacobianOrder_add_one_of_mem_adaptedResidualOrders (hg : g ≠ 0) (hc : IsClean p g)
    {d : ℕ∞} (hd : d ∈ adaptedResidualOrders Δ p g) : d ≤ logJacobianOrder Δ g + 1 := by
  obtain ⟨φ, ⟨⟨ψ, hψφ, hφψ, h0ψ⟩, hφ, h0φ⟩, h, rfl⟩ := hd
  exact residualOrderAlong_le_logJacobianOrder_add_one_of_adapted p hψφ hφ h0φ h0ψ hg hc
    (logJacobian_map_add_pow_eq p hψφ hφψ hφ g h)

/-- For a clean `g ≠ 0`, `ρ` is finite. -/
theorem logJacobianOrder_ne_top (hg : g ≠ 0) (hc : IsClean p g) : logJacobianOrder Δ g ≠ ⊤ :=
  ne_top_of_le_ne_top (residualOrderAlong_ne_top p hg hc)
    (logJacobianOrder_le_residualOrderAlong p hc)

/-- For `a ≠ ⊤` in `ℕ∞`, an element `d` with `a ≤ d ≤ a + 1` is `a` or `a + 1`. -/
theorem eq_or_eq_add_one_of_le_of_le {a d : ℕ∞} (ha : a ≠ ⊤) (h1 : a ≤ d) (h2 : d ≤ a + 1) :
    d = a ∨ d = a + 1 := by
  rcases eq_or_lt_of_le h2 with h | h
  · exact Or.inr h
  · exact Or.inl (le_antisymm ((ENat.lt_add_one_iff ha).mp h) h1)

/-- **Corollary 3.8 of research note 03 in each adapted system of coordinates**: for a clean
`g ≠ 0`, each residual order in the adapted coordinates is `ρ` or `ρ + 1`. -/
theorem eq_or_eq_add_one_of_mem_adaptedResidualOrders (hg : g ≠ 0) (hc : IsClean p g) {d : ℕ∞}
    (hd : d ∈ adaptedResidualOrders Δ p g) :
    d = logJacobianOrder Δ g ∨ d = logJacobianOrder Δ g + 1 :=
  eq_or_eq_add_one_of_le_of_le (logJacobianOrder_ne_top p hg hc)
    (logJacobianOrder_le_of_mem_adaptedResidualOrders p hg hc hd)
    (le_logJacobianOrder_add_one_of_mem_adaptedResidualOrders p hg hc hd)

/-- **Corollary 3.8 of research note 03, lower bound** for the adapted coordinates of `k[x]`:
`ρ ≤ d^max` for a clean `g ≠ 0`. -/
theorem logJacobianOrder_le_residualOrderMax (hg : g ≠ 0) (hc : IsClean p g) :
    logJacobianOrder Δ g ≤ residualOrderMax Δ p g := by
  obtain ⟨d, hd⟩ := adaptedResidualOrders_nonempty Δ p g
  exact (logJacobianOrder_le_of_mem_adaptedResidualOrders p hg hc hd).trans (le_sSup hd)

/-- **Corollary 3.8 of research note 03, upper bound** for the adapted coordinates of `k[x]`:
`d^max ≤ ρ + 1` for a clean `g ≠ 0`. -/
theorem residualOrderMax_le_logJacobianOrder_add_one (hg : g ≠ 0) (hc : IsClean p g) :
    residualOrderMax Δ p g ≤ logJacobianOrder Δ g + 1 :=
  sSup_le fun _ hd => le_logJacobianOrder_add_one_of_mem_adaptedResidualOrders p hg hc hd

/-- **`d^max` is `ρ` or `ρ + 1`** for a clean `g ≠ 0` (research note 03, Corollary 3.8). -/
theorem residualOrderMax_eq_or (hg : g ≠ 0) (hc : IsClean p g) :
    residualOrderMax Δ p g = logJacobianOrder Δ g ∨
      residualOrderMax Δ p g = logJacobianOrder Δ g + 1 :=
  eq_or_eq_add_one_of_le_of_le (logJacobianOrder_ne_top p hg hc)
    (logJacobianOrder_le_residualOrderMax p hg hc)
    (residualOrderMax_le_logJacobianOrder_add_one p hg hc)

end Max

end Singularity
