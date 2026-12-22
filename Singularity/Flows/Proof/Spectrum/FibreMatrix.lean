/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.PowerBasis
import Singularity.Flows.Proof.Spectrum.Transitivity

/-!
# Multiplication matrices over the generator of a finite extension

This file is part of item F33 of the plan for the proof of Statement F (issue #1434). Let
`C → B → K` be fields with a power basis `1, θ, ..., θ^(n-1)` of `K` over `B`, and let `N'` be a
field over `C`. It studies the ring `K ⊗[C] N'` over its subring `B ⊗[C] N'`, reached through
`towerMap C B K N'`.

Every tensor is a combination `∑ k, a k * Θ^k` of the powers of `Θ = θ ⊗ 1` with coefficients
in `B ⊗[C] N'`, which gives a matrix `M y` of multiplication by `y`. If `φ_1, ..., φ_n` extend a
ring map `ψ` from `B ⊗[C] N'` to a field, with distinct values `ρ_j` at `Θ`, then `V (M y) = D V`
for the Vandermonde matrix `V` of the `ρ_j` and the diagonal `D` of the `φ_j y`. So after `ψ`
the characteristic polynomial of `M y` is `∏ j, (X - φ_j y)`.

## Main definitions

* `Singularity.Spectrum.tensorGen`: the tensor `θ ⊗ 1`.
* `Singularity.Spectrum.tensorMulMatrix`: the matrix of multiplication by a tensor.

## Main results

* `Singularity.Spectrum.exists_eq_sum_towerMap_mul_tensorGen_pow`: every tensor is a
  combination of the powers of `θ ⊗ 1` over `B ⊗[C] N'`.
* `Singularity.Spectrum.charpoly_tensorMulMatrix_map`: the characteristic polynomial of the
  multiplication matrix splits over distinct extensions of a ring map.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open TensorProduct Polynomial

universe u

namespace Singularity.Spectrum

variable {C B K N' : Type u} [Field C] [Field N'] [Field B] [Field K] [Algebra C N']
  [Algebra B K] [Algebra C B] [Algebra C K] [IsScalarTower C B K] {Ω : Type*} [Field Ω]

variable (C N') in
/-- The tensor `θ ⊗ 1` for the generator `θ` of a power basis. -/
abbrev tensorGen (pb : PowerBasis B K) : K ⊗[C] N' :=
  pb.gen ⊗ₜ 1

/-- **Expansion over the generator.** Every tensor in `K ⊗[C] N'` is a combination of the
powers of `θ ⊗ 1` with coefficients from `B ⊗[C] N'`. -/
theorem exists_eq_sum_towerMap_mul_tensorGen_pow (pb : PowerBasis B K) (t : K ⊗[C] N') :
    ∃ a : Fin pb.dim → B ⊗[C] N',
      t = ∑ k, towerMap C B K N' (a k) * tensorGen C N' pb ^ (k : ℕ) := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rcases h₁ with ⟨a₁, e₁⟩
    rcases h₂ with ⟨a₂, e₂⟩
    refine ⟨a₁ + a₂, ?_⟩
    simp only [e₁, e₂, ← Finset.sum_add_distrib, ← add_mul, ← map_add, Pi.add_apply]
  | tmul e n =>
    obtain ⟨p, hp, rfl⟩ := pb.exists_eq_aeval e
    refine ⟨fun k => p.coeff k ⊗ₜ n, ?_⟩
    rw [aeval_eq_sum_range' hp, TensorProduct.sum_tmul,
      ← Fin.sum_univ_eq_sum_range (fun k => (p.coeff k • pb.gen ^ k) ⊗ₜ[C] n)]
    refine Fintype.sum_congr _ _ fun k => ?_
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      ← Algebra.smul_def]

/-- **The multiplication matrix.** Column `i` holds chosen coefficients of `y (θ ⊗ 1)^i` over
the powers of `θ ⊗ 1`. -/
noncomputable def tensorMulMatrix (pb : PowerBasis B K) (y : K ⊗[C] N') :
    Matrix (Fin pb.dim) (Fin pb.dim) (B ⊗[C] N') :=
  Matrix.of fun k i =>
    (exists_eq_sum_towerMap_mul_tensorGen_pow pb (y * tensorGen C N' pb ^ (i : ℕ))).choose k

theorem mul_tensorGen_pow_eq_sum (pb : PowerBasis B K) (y : K ⊗[C] N') (i : Fin pb.dim) :
    y * tensorGen C N' pb ^ (i : ℕ) =
      ∑ k, towerMap C B K N' (tensorMulMatrix pb y k i) * tensorGen C N' pb ^ (k : ℕ) :=
  (exists_eq_sum_towerMap_mul_tensorGen_pow pb (y * tensorGen C N' pb ^ (i : ℕ))).choose_spec

/-- **The characteristic polynomial over the fibre.** Let `ψ` map `B ⊗[C] N'` to a field and let
`φ j` extend `ψ` to `K ⊗[C] N'`, with pairwise distinct values `ρ j` at `θ ⊗ 1`. Then the
characteristic polynomial of the multiplication matrix of `y`, after `ψ`, has the roots
`φ j y`. -/
theorem charpoly_tensorMulMatrix_map (pb : PowerBasis B K)
    (y : K ⊗[C] N') (ψ : B ⊗[C] N' →+* Ω) {ρ : Fin pb.dim → Ω} (hρ : Function.Injective ρ)
    (φ : Fin pb.dim → K ⊗[C] N' →+* Ω) (hφ : ∀ j r, φ j (towerMap C B K N' r) = ψ r)
    (hgen : ∀ j, φ j (tensorGen C N' pb) = ρ j) :
    (tensorMulMatrix pb y).charpoly.map ψ = ∏ j, (X - Polynomial.C (φ j y)) := by
  set V := Matrix.vandermonde ρ
  set D := Matrix.diagonal fun j => φ j y
  have hV : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hρ).isUnit
  have key : ∀ j i, ∑ k : Fin pb.dim, ρ j ^ (k : ℕ) * ψ (tensorMulMatrix pb y k i) =
      φ j y * ρ j ^ (i : ℕ) := by
    intro j i
    rw [← hgen, ← map_pow, ← map_mul, mul_tensorGen_pow_eq_sum, map_sum]
    refine Fintype.sum_congr _ _ fun k => ?_
    rw [map_mul, map_pow, hφ, hgen, mul_comm]
  have hVM : V * (tensorMulMatrix pb y).map ψ = D * V :=
    Matrix.ext fun j i => by
      simpa only [V, D, Matrix.mul_apply, Matrix.map_apply, Matrix.vandermonde_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] using key j i
  have hM : (tensorMulMatrix pb y).map ψ = V⁻¹ * D * V := by
    rw [Matrix.mul_assoc, ← hVM, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.one_mul]
  rw [← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.charpoly_diagonal]

end Singularity.Spectrum
