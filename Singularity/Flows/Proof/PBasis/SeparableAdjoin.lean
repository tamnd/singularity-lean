/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.PBasis.Orthonormal
import Singularity.Flows.Proof.Wound.SeparableClosureLift

/-!
# Orthonormal `p`-bases under separable extensions with orthogonal bases

This file is part of item F25 of the proof of Statement F (issue #1434). Let `H / F` be a separable
extension of fields of characteristic `p`, with absolute values that agree on `F`. Assume that `H`
has a finite basis `b` over `F` that is orthogonal, `|∑ e_l b_l| = max |e_l| |b_l|`, and whose
`p`-th powers are orthogonal too, `|∑ e_l b_l^p| = max |e_l| |b_l|^p`. Then every orthonormal
`p`-basis of `F` stays an orthonormal `p`-basis of `H`.

## Main results

* `Singularity.IsOrthonormalPBasis.map_of_basis`: the transfer of orthonormal `p`-bases.

## Proof

Write each coefficient `a_I ∈ H` in the basis, `a_I = ∑_l e_{I,l} b_l`. Since Frobenius is additive,
`∑_I a_I^p u^I = ∑_l c_l b_l^p` with `c_l = ∑_I e_{I,l}^p u^I ∈ F`. The orthogonality of the `b_l^p`
gives the value `max_l |c_l| |b_l|^p`, and the orthonormality of `u` gives
`|c_l| = max_I |e_{I,l}|^p`. Exchanging the two maxima and using the orthogonality of the `b_l` gives
`max_I |a_I|^p`. The `p`-basis property itself is `IsAbsolutePBasis.algebraMap_of_isSeparable`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity

/-- Exchange of two maxima under a `p`-th power:
`max_l (max_a x_{a,l}^p) c_l^p = max_a (max_l x_{a,l} c_l)^p`. -/
private theorem sup_sup_pow_mul_eq {α ι : Type*} [Fintype α] [Fintype ι] {p : ℕ} (hp : p ≠ 0)
    (x : α → ι → ℝ≥0) (c : ι → ℝ≥0) :
    (Finset.univ.sup fun l => (Finset.univ.sup fun a => x a l ^ p) * c l ^ p) =
      Finset.univ.sup fun a => (Finset.univ.sup fun l => x a l * c l) ^ p := by
  have h1 : ∀ l, (Finset.univ.sup fun a => x a l ^ p) * c l ^ p =
      Finset.univ.sup fun a => (x a l * c l) ^ p := fun l =>
    (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * c l ^ p)
      (fun _ _ h => by dsimp only; gcongr) (by simp)).trans
      (Finset.sup_congr rfl fun a _ => (mul_pow (x a l) (c l) p).symm)
  have h2 : ∀ a, (Finset.univ.sup fun l => x a l * c l) ^ p =
      Finset.univ.sup fun l => (x a l * c l) ^ p := fun a =>
    Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y ^ p) (fun _ _ h => by dsimp only; gcongr)
      (by simp [hp])
  simp only [h1, h2]
  exact Finset.sup_comm _ _ _

variable {F H : Type*} [Field F] [Field H] [Algebra F H] {p : ℕ} [CharP F p] [CharP H p]
  [Fact p.Prime]

/-- **Transfer of orthonormal `p`-bases** (item (iii.a) of F25). Let `H / F` be separable, with
absolute values `v_F` and `v_H` that agree on `F`, and let `b` be a finite basis of `H` over `F` such
that both `b` and `b^p` are orthogonal: `|∑ e_l b_l| = max |e_l| |b_l|` and
`|∑ e_l b_l^p| = max |e_l| |b_l|^p`. Then an orthonormal `p`-basis `u` of `F` is an orthonormal
`p`-basis of `H`. -/
theorem IsOrthonormalPBasis.map_of_basis [Algebra.IsSeparable F H] {vF : Valuation F ℝ≥0}
    {vH : Valuation H ℝ≥0} (hv : ∀ x, vH (algebraMap F H x) = vF x) {σ : Type*} [Fintype σ]
    [DecidableEq σ] {u : σ → F} (hu : IsOrthonormalPBasis p vF u) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F H)
    (hb : ∀ e : ι → F, vH (∑ l, algebraMap F H (e l) * b l) =
      Finset.univ.sup fun l => vF (e l) * vH (b l))
    (hbp : ∀ e : ι → F, vH (∑ l, algebraMap F H (e l) * b l ^ p) =
      Finset.univ.sup fun l => vF (e l) * vH (b l) ^ p) :
    IsOrthonormalPBasis p vH (algebraMap F H ∘ u) := by
  classical
  have hu1 : ∀ i, vH ((algebraMap F H ∘ u) i) = 1 := fun i => by
    rw [Function.comp_apply, hv]
    exact hu.2 i
  refine ⟨⟨IsAbsolutePBasis.algebraMap_of_isSeparable hu.1.1, fun a => ?_⟩, hu1⟩
  -- The coefficients `e_{α,l}` of `a_α` in the basis `b`.
  obtain ⟨e, ha⟩ : ∃ e : (σ → Fin p) → ι → F, ∀ α, a α = ∑ l, algebraMap F H (e α l) * b l :=
    ⟨fun α l => b.repr (a α) l, fun α => by
      conv_lhs => rw [← b.sum_repr (a α)]
      simp only [Algebra.smul_def]⟩
  have hmono : ∀ α : σ → Fin p, ∏ i, (algebraMap F H ∘ u) i ^ (α i : ℕ) =
      algebraMap F H (∏ i, u i ^ (α i : ℕ)) := fun α => by
    simp only [map_prod, map_pow, Function.comp_apply]
  -- Frobenius regroups the sum along the `b_l^p`.
  have hsum : ∑ α, a α ^ p * ∏ i, (algebraMap F H ∘ u) i ^ (α i : ℕ) =
      ∑ l, algebraMap F H (∑ α, e α l ^ p * ∏ i, u i ^ (α i : ℕ)) * b l ^ p := by
    simp only [hmono, ha, sum_pow_char, mul_pow, ← map_pow, Finset.sum_mul, map_sum, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [hsum, hbp]
  simp only [hu.valuation_sum, map_mul, map_pow, map_prod, hu1, one_pow, Finset.prod_const_one,
    mul_one, ha, hb]
  exact sup_sup_pow_mul_eq (Fact.out : p.Prime).ne_zero _ _

/-- The trivial case `H = F`, with the basis `(1)`. -/
example {v : Valuation F ℝ≥0} {σ : Type*} [Fintype σ] [DecidableEq σ] {u : σ → F}
    (hu : IsOrthonormalPBasis p v u) : IsOrthonormalPBasis p v (algebraMap F F ∘ u) :=
  hu.map_of_basis (fun _ => rfl) (Module.Basis.singleton Unit F) (fun _ => by simp)
    fun _ => by simp

end Singularity
