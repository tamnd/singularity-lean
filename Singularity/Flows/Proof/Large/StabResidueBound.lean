/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.StabReesFinite

/-!
# The residue degree bound

Let `A = κ[X_1, …, X_e]` with field of fractions `F`, and let `ℓ` be a finite extension of `F` spanned by
`b_1, …, b_n`. There are `Δ ≠ 0` in `A` and a constant `C` such that the following holds for every `m`. If `x` in `ℓ`
is a root of a monic `g` over `A` with `deg g_i ≤ (deg g - i) m` for all `i`, then `Δ x = ∑ a_i b_i` with `a_i` in `A`
of total degree at most `m + C` (`exists_residueDegreeBound`). This is row B-2b of route B of the stability step.

Let `S` be the Rees ring of the degree filtration and `w_1, …, w_r` the generators of the integral closure of `S` in
`ℓ[U]` from `exists_rees_generators`. The element `x U^m` is integral over `S` (`isIntegral_rees_of_weighted`), so
`x U^m = ∑ σ_k w_k` with `σ_k` in `S`. Take for `Δ` a common denominator of the `b`-coordinates of the coefficients of
the `w_k`, and for `C` the largest total degree of the resulting numerators. The coefficient of `U^m` gives
`x = ∑_k ∑_{j + l = m} σ_{k,j} w_{k,l}`, and `σ_{k,j}` has total degree at most `j` because `S` is graded.

## Source

The idea of bounding the residue degree through the integral closure of the Rees ring of the degree filtration follows
the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár
(https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.LargeField.Stab

variable {κ F ℓ : Type*} [Field κ] [Field F] [Field ℓ] {e : ℕ}
  [Algebra (MvPolynomial (Fin e) κ) F] [IsFractionRing (MvPolynomial (Fin e) κ) F] [Algebra F ℓ]
  [Algebra (MvPolynomial (Fin e) κ) ℓ] [IsScalarTower (MvPolynomial (Fin e) κ) F ℓ]

/-- **The residue degree bound (row B-2b).** Let `b` span `ℓ` over `F = Frac A`, `A = κ[X_1, …, X_e]`. There are
`Δ ≠ 0` and `C` such that each root `x` of a monic `g` over `A` with `deg g_i ≤ (deg g - i) m` has
`Δ x = ∑ a_i b_i` with `deg a_i ≤ m + C`. -/
theorem exists_residueDegreeBound {ι : Type*} [Fintype ι] (b : ι → ℓ)
    (hb : Submodule.span F (Set.range b) = ⊤) :
    ∃ Δ : MvPolynomial (Fin e) κ, Δ ≠ 0 ∧ ∃ C : ℕ, ∀ (m : ℕ) (x : ℓ) (g : (MvPolynomial (Fin e) κ)[X]), g.Monic →
      (∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) → aeval x g = 0 →
      ∃ a : ι → MvPolynomial (Fin e) κ, (∀ i, (a i).totalDegree ≤ m + C) ∧
        algebraMap _ ℓ Δ * x = ∑ i, algebraMap _ ℓ (a i) * b i := by
  classical
  have : Module.Finite F ℓ := ⟨hb ▸ Submodule.fg_span (Set.finite_range b)⟩
  obtain ⟨r, w, hw⟩ := exists_rees_generators (κ := κ) (F := F) (ℓ := ℓ) (e := e)
  set D := Finset.univ.sup fun k => (w k).natDegree
  have hrep : ∀ c : ℓ, ∃ f : ι → F, ∑ i, f i • b i = c := fun c =>
    (Submodule.mem_span_range_iff_exists_fun F).mp (hb ▸ Submodule.mem_top)
  choose f hf using hrep
  obtain ⟨⟨Δ, hΔ⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (MvPolynomial (Fin e) κ))
    (Finset.univ : Finset (Fin r × Fin (D + 1) × ι)) fun t => f ((w t.1).coeff t.2.1) t.2.2
  choose α hα using fun t => hint t (Finset.mem_univ t)
  let β : Fin r → ℕ → ι → MvPolynomial (Fin e) κ := fun k l i =>
    if h : l ≤ D then α (k, ⟨l, Nat.lt_succ_of_le h⟩, i) else 0
  let C := Finset.univ.sup fun t => (α t).totalDegree
  have hβC : ∀ k l i, (β k l i).totalDegree ≤ C := fun k l i => by
    by_cases h : l ≤ D
    · simp only [β, h, ↓reduceDIte]
      exact Finset.le_sup (f := fun t => (α t).totalDegree) (Finset.mem_univ _)
    · simp [β, h]
  have hβ : ∀ k l, algebraMap _ ℓ Δ * (w k).coeff l = ∑ i, algebraMap _ ℓ (β k l i) * b i := fun k l => by
    by_cases h : l ≤ D
    · conv_lhs => rw [← hf ((w k).coeff l)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hαi := hα (k, ⟨l, Nat.lt_succ_of_le h⟩, i)
      simp only [Algebra.smul_def] at hαi
      simp only [β, h, ↓reduceDIte, IsScalarTower.algebraMap_apply (MvPolynomial (Fin e) κ) F ℓ, hαi, Algebra.smul_def, map_mul]
      ring
    · have hl : (w k).natDegree < l :=
        lt_of_le_of_lt (Finset.le_sup (f := fun k => (w k).natDegree) (Finset.mem_univ k)) (by omega)
      simp [β, h, coeff_eq_zero_of_natDegree_lt hl]
  refine ⟨Δ, nonZeroDivisors.ne_zero hΔ, C, fun m x g hg hdeg hx => ?_⟩
  obtain ⟨σ, hσ⟩ := hw _ (isIntegral_rees_of_weighted (B := ℓ) hg hdeg hx)
  have hcoeff : x = ∑ k, ∑ p ∈ Finset.antidiagonal m,
      algebraMap _ ℓ ((reesMap κ e (σ k)).coeff p.1) * (w k).coeff p.2 := by
    have h0 := congrArg (Polynomial.coeff · m) hσ
    beta_reduce at h0
    rw [coeff_C_mul_X_pow, ite_eq_left rfl, finsetSum_coeff] at h0
    rw [h0]
    simp only [coeff_mul, coeff_map]
  refine ⟨fun i => ∑ k, ∑ p ∈ Finset.antidiagonal m, (reesMap κ e (σ k)).coeff p.1 * β k p.2 i, fun i => ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun p hp => ?_)
    have hp1 : p.1 ≤ m := by rw [Finset.mem_antidiagonal] at hp; omega
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_coeff_reesMap_le _ _).trans hp1) (hβC _ _ _))
  · calc algebraMap _ ℓ Δ * x = ∑ k, ∑ p ∈ Finset.antidiagonal m,
          algebraMap _ ℓ ((reesMap κ e (σ k)).coeff p.1) * (algebraMap _ ℓ Δ * (w k).coeff p.2) := by
          rw [hcoeff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ k, ∑ i, ∑ p ∈ Finset.antidiagonal m,
          algebraMap _ ℓ ((reesMap κ e (σ k)).coeff p.1) * algebraMap _ ℓ (β k p.2 i) * b i := by
          simp only [hβ, Finset.mul_sum, mul_assoc]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, algebraMap _ ℓ (∑ k, ∑ p ∈ Finset.antidiagonal m, (reesMap κ e (σ k)).coeff p.1 * β k p.2 i) *
          b i := by
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset ι))]
          simp only [map_sum, map_mul, Finset.sum_mul]

/-- A check of the binders, with `e = 0`, `ℓ = F` and the basis `1`. -/
example := exists_residueDegreeBound (κ := ℚ) (e := 0) (F := FractionRing (MvPolynomial (Fin 0) ℚ))
  (ℓ := FractionRing (MvPolynomial (Fin 0) ℚ)) (fun _ : Unit => 1) (by
    rw [Set.range_const, eq_top_iff]
    intro z _
    exact Submodule.mem_span_singleton.mpr ⟨z, by simp⟩)

end Singularity.LargeField.Stab
