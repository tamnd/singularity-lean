/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.AdmissibleSubst

/-!
# The Tate algebra and composition with restricted series

For the proof of Statement F (issue #1434), let `K` be an ultrametric normed field. The restricted
series `K⟨X⟩` (`Singularity.Polydisc.restrictedSeries`) contain the constants, so they form a
`K`-subalgebra of the power series. Over a complete `K`, composition `f ↦ f ∘ τ` with a family `τ`
of restricted series whose coefficients and constant terms have norm at most `1` maps `K⟨X⟩` to
itself and is a `K`-algebra map there, and evaluation at a point of the closed unit polydisc is a
`K`-algebra map `K⟨X⟩ → K`.

## Main definitions

* `Singularity.Tate.tateAlgebra`: the `K`-subalgebra `K⟨X⟩` of restricted series.
* `Singularity.Tate.compAlgHom`: composition with an admissible family of restricted series.
* `Singularity.Tate.evalAlgHom`: evaluation at a point of the closed unit polydisc.

## Main results

* `Singularity.Tate.exists_norm_coeff_sub_truncTotal_lt`: a restricted series is coefficientwise
  within `ε` of one of its truncations.
* `Singularity.Tate.isRestrictedSeries_comp`: `f ∘ τ` is restricted.
* `Singularity.Tate.comp_add_of_restricted`, `Singularity.Tate.comp_mul_of_restricted`: composition
  is additive and multiplicative on restricted series.
* `Singularity.Tate.norm_evalAlgHom_le`: `‖f(x)‖ ≤ |f|` on the closed unit polydisc.

## Proof

The terms `a_v (τ^v)_u` of a coefficient of `f ∘ τ` have norm at most `‖a_v‖`, which tends to `0`,
so they are summable and composition is additive. Write `f = P + (f - P)` with `P` a truncation
and `f - P` small: `P ∘ τ` is a polynomial in the restricted `τ_m`, and `(f - P) ∘ τ` is small by
the coefficient bound for composition, so `f ∘ τ` is restricted. With `P`, `Q` truncations within
`ε` of `f`, `g`, the defect `(f g) ∘ τ - (f ∘ τ)(g ∘ τ)` is the sum of the defects for
`(P, g - Q)` and `(f - P, g)`, each at most `max(|f|, |g|) ε`; so it vanishes.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology

noncomputable section

namespace Singularity.Tate

open Polydisc

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

section Algebra

variable (K) (σ : Type*)

/-- The **Tate algebra** `K⟨X⟩`: the restricted series, as a `K`-subalgebra of the power series. -/
def tateAlgebra : Subalgebra K (MvPowerSeries σ K) :=
  { (restrictedSeries K σ).toSubsemiring with
    algebraMap_mem' := fun a => by
      show IsRestrictedSeries _
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        ← MvPolynomial.coe_C]
      exact isGaussRestricted_coe _ }

variable {K σ}

/-- The elements of the Tate algebra are the restricted series. -/
theorem mem_tateAlgebra {f : MvPowerSeries σ K} : f ∈ tateAlgebra K σ ↔ IsRestrictedSeries f :=
  Iff.rfl

/-- A polynomial in restricted series is restricted. -/
theorem aeval_mem_tateAlgebra {ι : Type*} {τ : ι → MvPowerSeries σ K}
    (hτ : ∀ m, IsRestrictedSeries (τ m)) (p : MvPolynomial ι K) :
    MvPolynomial.aeval τ p ∈ tateAlgebra K σ := by
  have hp : MvPolynomial.aeval τ p ∈ (MvPolynomial.aeval τ).range := AlgHom.mem_range_self _ p
  rw [MvPolynomial.aeval_range] at hp
  exact Algebra.adjoin_le (Set.range_subset_iff.2 hτ) hp

omit [IsUltrametricDist K] in
/-- A restricted series is coefficientwise within `ε` of its truncation below some total degree. -/
theorem exists_norm_coeff_sub_truncTotal_lt [Finite σ] {f : MvPowerSeries σ K}
    (hf : IsRestrictedSeries f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ u, ‖coeff u (f - (truncTotal N f : MvPowerSeries σ K))‖ < ε := by
  obtain ⟨S, hS⟩ := (isRestrictedSeries_iff.1 hf ε hε).exists_finset_coe
  refine ⟨S.sup fun t => t.degree + 1, fun u => ?_⟩
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
  split_ifs with h
  · rwa [sub_self, norm_zero]
  · rw [sub_zero]
    refine lt_of_not_ge fun hu => h ?_
    have hmem : u ∈ S := by
      rw [← Finset.mem_coe, hS]
      exact hu
    exact Nat.lt_of_succ_le (Finset.le_sup (f := fun t => t.degree + 1) hmem)

end Algebra

section Comp

variable [CompleteSpace K] {j : ℕ} {τ : Fin j → MvPowerSeries (Fin j) K}
  {f g : MvPowerSeries (Fin j) K}

/-- For an admissible family of radius `1` and restricted `f`, the terms `a_v (τ^v)_u` of a
coefficient of `f ∘ τ` are summable. -/
theorem summable_coeff_comp_of_restricted (hτ : IsAdmissibleSubst 1 τ)
    (hf : IsRestrictedSeries f) (u : Fin j →₀ ℕ) :
    Summable fun v : Fin j →₀ ℕ => coeff v f * coeff u (v.prod fun i e => τ i ^ e) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have h0 := (tendsto_gaussTerm one_radius_pos hf).congr (gaussTerm_normSeminorm_one f)
  refine squeeze_zero_norm (fun v => ?_) h0
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simpa using hτ.isCoeffBoundedPow_prod zero_le_one le_rfl v u

/-- Composition with an admissible family of radius `1` is additive on restricted series. -/
theorem comp_add_of_restricted (hτ : IsAdmissibleSubst 1 τ) (hf : IsRestrictedSeries f)
    (hg : IsRestrictedSeries g) :
    comp NormedField.valuation τ (f + g) =
      comp NormedField.valuation τ f + comp NormedField.valuation τ g := by
  ext u
  simp_rw [map_add, coeff_comp_valuation, map_add, add_mul]
  exact (summable_coeff_comp_of_restricted hτ hf u).tsum_add
    (summable_coeff_comp_of_restricted hτ hg u)

/-- If `f` is coefficientwise within `ε` of the polynomial `P`, then `f ∘ τ = P ∘ τ + r` with `r`
coefficientwise at most `ε`. -/
theorem comp_eq_add_of_norm_coeff_sub_le (hτ : IsAdmissibleSubst 1 τ) (hf : IsRestrictedSeries f)
    (P : MvPolynomial (Fin j) K) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ u, ‖coeff u (f - (P : MvPowerSeries (Fin j) K))‖ ≤ ε) :
    comp NormedField.valuation τ f = MvPolynomial.aeval τ P +
      comp NormedField.valuation τ (f - (P : MvPowerSeries (Fin j) K)) ∧
    ∀ u, ‖coeff u (comp NormedField.valuation τ (f - (P : MvPowerSeries (Fin j) K)))‖ ≤ ε := by
  have hPR : IsRestrictedSeries (P : MvPowerSeries (Fin j) K) := isGaussRestricted_coe P
  refine ⟨?_, isCoeffBoundedPow_zero_iff.1 (isCoeffBoundedPow_comp hτ zero_le_one le_rfl hε
    (isCoeffBoundedPow_zero_iff.2 hP))⟩
  rw [← comp_coe_valuation, ← comp_add_of_restricted hτ hPR ((tateAlgebra K _).sub_mem hf hPR),
    add_sub_cancel]

/-- Composition of a restricted series with an admissible family of restricted series of radius `1`
is restricted. -/
theorem isRestrictedSeries_comp (hτ : IsAdmissibleSubst 1 τ) (hτR : ∀ m, IsRestrictedSeries (τ m))
    (hf : IsRestrictedSeries f) : IsRestrictedSeries (comp NormedField.valuation τ f) := by
  refine isRestrictedSeries_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_norm_coeff_sub_truncTotal_lt hf (half_pos hε)
  obtain ⟨hsplit, hsmall⟩ := comp_eq_add_of_norm_coeff_sub_le hτ hf _ (half_pos hε).le
    fun u => (hN u).le
  have hPR : IsRestrictedSeries (MvPolynomial.aeval τ (truncTotal N f)) :=
    aeval_mem_tateAlgebra hτR _
  refine (isRestrictedSeries_iff.1 hPR (ε / 2) (half_pos hε)).subset fun u hu => ?_
  by_contra hlt
  have hlt' : ‖coeff u (MvPolynomial.aeval τ (truncTotal N f))‖ < ε / 2 := lt_of_not_ge hlt
  have hu' : ε ≤ ‖coeff u (comp NormedField.valuation τ f)‖ := hu
  rw [hsplit, map_add] at hu'
  have hle := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt'.le (hsmall u))
  linarith [half_lt_self hε]

/-- Composition with an admissible family of radius `1` is multiplicative on restricted series. -/
theorem comp_mul_of_restricted (hτ : IsAdmissibleSubst 1 τ) (hf : IsRestrictedSeries f)
    (hg : IsRestrictedSeries g) :
    comp NormedField.valuation τ (f * g) =
      comp NormedField.valuation τ f * comp NormedField.valuation τ g := by
  set F := comp NormedField.valuation τ with hF
  have hfB := norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries hf)
  have hgB := norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries hg)
  -- the defect of the product rule is coefficientwise at most `B ε` for every `ε > 0`
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ u,
      ‖coeff u (F (f * g) - F f * F g)‖ ≤ max (supNorm f) (supNorm g) * ε := by
    intro ε hε u
    obtain ⟨N, hN⟩ := exists_norm_coeff_sub_truncTotal_lt hf hε
    obtain ⟨M, hM⟩ := exists_norm_coeff_sub_truncTotal_lt hg hε
    obtain ⟨P, hPp⟩ : ∃ P : MvPowerSeries (Fin j) K, P = truncTotal N f := ⟨_, rfl⟩
    obtain ⟨Q, hQq⟩ : ∃ Q : MvPowerSeries (Fin j) K, Q = truncTotal M g := ⟨_, rfl⟩
    rw [← hPp] at hN
    rw [← hQq] at hM
    have hPR : IsRestrictedSeries P := by
      rw [hPp]
      exact isGaussRestricted_coe _
    have hQR : IsRestrictedSeries Q := by
      rw [hQq]
      exact isGaussRestricted_coe _
    have hf₁ : IsRestrictedSeries (f - P) := (tateAlgebra K _).sub_mem hf hPR
    have hg₁ : IsRestrictedSeries (g - Q) := (tateAlgebra K _).sub_mem hg hQR
    have bP : IsCoeffBoundedPow 1 (supNorm f) 0 P := isCoeffBoundedPow_zero_iff.2 (by
      rw [hPp]
      exact norm_coeff_truncTotal_le (supNorm_nonneg f) hfB N)
    have t1 := isCoeffBoundedPow_comp_mul_sub hτ zero_le_one le_rfl (supNorm_nonneg f) hε.le bP
      (isCoeffBoundedPow_zero_iff.2 fun u => (hM u).le)
    have t2 := isCoeffBoundedPow_comp_mul_sub hτ zero_le_one le_rfl hε.le (supNorm_nonneg g)
      (isCoeffBoundedPow_zero_iff.2 fun u => (hN u).le) (isCoeffBoundedPow_zero_iff.2 hgB)
    -- the product rule holds for polynomials, where composition is `aeval`
    have hpq : F (P * Q) = F P * F Q := by
      rw [hPp, hQq, ← MvPolynomial.coe_mul, hF, comp_coe_valuation, comp_coe_valuation,
        comp_coe_valuation, map_mul]
    have h1 : F (f * g) = F (P * Q) + F (P * (g - Q)) + F ((f - P) * g) := by
      have hA := (tateAlgebra K _).mul_mem hPR hQR
      have hB := (tateAlgebra K _).mul_mem hPR hg₁
      rw [hF, ← comp_add_of_restricted hτ hA hB, ← comp_add_of_restricted hτ
        ((tateAlgebra K _).add_mem hA hB) ((tateAlgebra K _).mul_mem hf₁ hg)]
      congr 1
      ring
    have h3 : F f = F P + F (f - P) := by
      rw [hF, ← comp_add_of_restricted hτ hPR hf₁, add_sub_cancel]
    have h4 : F g = F Q + F (g - Q) := by
      rw [hF, ← comp_add_of_restricted hτ hQR hg₁, add_sub_cancel]
    have hD : F (f * g) - F f * F g = (F (P * (g - Q)) - F P * F (g - Q)) +
        (F ((f - P) * g) - F (f - P) * F g) := by
      linear_combination h1 + hpq - F g * h3 - F P * h4
    rw [hD]
    refine isCoeffBoundedPow_zero_iff.1 ((t1.mono_const zero_le_one ?_).add
      (t2.mono_const zero_le_one ?_)) u
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
  ext u
  rw [← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  have hlim : Tendsto (fun k : ℕ => max (supNorm f) (supNorm g) * (1 / ((k : ℝ) + 1))) atTop
      (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (max (supNorm f) (supNorm g))
  exact ge_of_tendsto' hlim fun k => hbound _ Nat.one_div_pos_of_nat u

/-- Composition with an admissible family of restricted series of radius `1`, as a `K`-algebra
endomorphism of the Tate algebra. -/
def compAlgHom (hτ : IsAdmissibleSubst 1 τ) (hτR : ∀ m, IsRestrictedSeries (τ m)) :
    tateAlgebra K (Fin j) →ₐ[K] tateAlgebra K (Fin j) where
  toFun f := ⟨comp NormedField.valuation τ f, isRestrictedSeries_comp hτ hτR f.2⟩
  map_one' := Subtype.ext (by simpa using comp_C_valuation τ (1 : K))
  map_mul' f g := Subtype.ext (comp_mul_of_restricted hτ f.2 g.2)
  map_zero' := Subtype.ext (by simpa using comp_C_valuation τ (0 : K))
  map_add' f g := Subtype.ext (comp_add_of_restricted hτ f.2 g.2)
  commutes' a := Subtype.ext (by simpa [MvPowerSeries.algebraMap_apply] using comp_C_valuation τ a)

end Comp

section Eval

variable [CompleteSpace K] {σ : Type*}

/-- Evaluation at a point of the closed unit polydisc, as a `K`-algebra map from the Tate
algebra. -/
def evalAlgHom (x : σ → K) (hx : ∀ i, ‖x i‖ ≤ 1) : tateAlgebra K σ →ₐ[K] K where
  toFun f := eval x f
  map_one' := eval_one x
  map_mul' f g := eval_mul one_radius_pos f.2 g.2 (mem_polydisc.2 hx)
  map_zero' := eval_zero x
  map_add' f g := eval_add one_radius_pos f.2 g.2 (mem_polydisc.2 hx)
  commutes' a := by simp [MvPowerSeries.algebraMap_apply]

/-- On the closed unit polydisc the value of an element of the Tate algebra has norm at most its
sup norm. -/
theorem norm_evalAlgHom_le (x : σ → K) (hx : ∀ i, ‖x i‖ ≤ 1) (f : tateAlgebra K σ) :
    ‖evalAlgHom x hx f‖ ≤ supNorm (f : MvPowerSeries σ K) :=
  norm_eval_le_supNorm hx (IsRestrictedSeries.isBoundedSeries f.2)

end Eval

end Singularity.Tate
