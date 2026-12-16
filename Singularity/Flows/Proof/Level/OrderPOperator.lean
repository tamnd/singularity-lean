/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange

/-!
# The difference operator of a unit polydisc automorphism

This file is step Q1 (first part) of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P`, and let `π ≠ 0` bound the displacement of `τ`. The difference operator `D f = (f ∘ τ - f) / π` (`Singularity.Polydisc.diffOp`) is linear on bounded series and keeps integral series integral.

## Main definitions

* `Singularity.Polydisc.boundedSubmodule`: the bounded series, as a `P`-submodule.
* `Singularity.Polydisc.compLin`: composition with an integral family, as a linear endomorphism of the bounded series.
* `Singularity.Polydisc.diffOp`: the difference operator `D f = (f ∘ τ - f) / π`.

## Main results

* `Singularity.Polydisc.comp_add` and `Singularity.Polydisc.comp_C_mul`: composition is linear on bounded series.
* `Singularity.Polydisc.valuation_coeff_finsuppProd_sub_le`: monomials in two integral families that differ by at most `c` differ by at most `c`.
* `Singularity.Polydisc.HasIntegralCoeffs.diffOp`: `D` keeps integral series integral when the displacement of `τ` is at most `|π|`.

## Proof

Linearity: composition is a valued sum, and valued sums are additive and commute with scalars.

Integrality: the coefficient of `f ∘ τ - f` at `u` is the sum of the terms `a_v (τ^v - X^v)_u`, and the monomials `τ^v` and `X^v` differ by coefficients of absolute value at most `|π|`, since `τ_m` and `X_m` do.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

section Linear

variable (w j) in
/-- The bounded series in `j` variables, as a `P`-submodule of the power series. -/
def boundedSubmodule : Submodule P (MvPowerSeries (Fin j) P) where
  carrier := {f | IsUnitBounded w f}
  add_mem' hf hg :=
    IsGaussBounded.add (isNonarchimedean_seminormOfValuation w) (fun _ => one_pos) hf hg
  zero_mem' := isUnitBounded_of_le (C := 0) fun u => by simp
  smul_mem' c f hf := by
    change IsUnitBounded w (c • f)
    rw [smul_eq_C_mul]
    exact IsGaussBounded.C_mul hf c

variable {δ : Fin j → MvPowerSeries (Fin j) P}

/-- Composition is additive on bounded series. -/
theorem comp_add (hsc : IsSphericallyComplete w) (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {f g : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) (hg : IsUnitBounded w g) :
    comp w δ (f + g) = comp w δ f + comp w δ g := by
  ext u
  rw [map_add]
  refine (hasValuedSum_coeff_comp hsc hδ hδ0 ((boundedSubmodule w j).add_mem hf hg) u).unique ?_
  exact ((hasValuedSum_coeff_comp hsc hδ hδ0 hf u).add
    (hasValuedSum_coeff_comp hsc hδ hδ0 hg u)).congr fun v => by rw [map_add, add_mul]

/-- Composition commutes with constant factors on bounded series. -/
theorem comp_C_mul (hsc : IsSphericallyComplete w) (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {f : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) (c : P) : comp w δ (C c * f) = C c * comp w δ f := by
  ext u
  rw [coeff_C_mul]
  refine (hasValuedSum_coeff_comp hsc hδ hδ0 (IsGaussBounded.C_mul hf c) u).unique ?_
  exact ((hasValuedSum_coeff_comp hsc hδ hδ0 hf u).mul_left c).congr fun v => by
    rw [coeff_C_mul, mul_assoc]

/-- Composition is subtractive on bounded series. -/
theorem comp_sub (hsc : IsSphericallyComplete w) (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {f g : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) (hg : IsUnitBounded w g) :
    comp w δ (f - g) = comp w δ f - comp w δ g := by
  rw [eq_sub_iff_add_eq, ← comp_add hsc hδ hδ0 ((boundedSubmodule w j).sub_mem hf hg) hg,
    sub_add_cancel]

/-- Composition fixes the constants. -/
theorem comp_C (hsc : IsSphericallyComplete w) (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) (c : P) : comp w δ (C c) = C c := by
  simpa [comp_one] using comp_C_mul hsc hδ hδ0 (hasIntegralCoeffs_one w).isUnitBounded c

/-- The composition of the variable `X m` with `δ` is `δ m`. -/
theorem comp_X_apply (δ : Fin j → MvPowerSeries (Fin j) P) (m : Fin j) :
    comp w δ (X m) = δ m := by
  classical
  ext u
  change valuedSum w _ = _
  have h := hasValuedSum_of_support_subset (w := w) (g := fun v : Fin j →₀ ℕ =>
    coeff v (X m : MvPowerSeries (Fin j) P) * coeff u (v.prod fun i e => δ i ^ e))
    {Finsupp.single m 1} fun v hv => by
      rw [Finset.mem_singleton] at hv
      simp [coeff_X, hv]
  rw [Finset.sum_singleton] at h
  simpa [coeff_X] using h.valuedSum_eq

variable (w) in
/-- Composition with the integral family `δ`, with constant terms in the open unit disc, as a
linear endomorphism of the bounded series. -/
def compLin (hsc : IsSphericallyComplete w) (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) : Module.End P (boundedSubmodule w j) where
  toFun f := ⟨comp w δ f, IsUnitBounded.comp hδ f.2⟩
  map_add' f g := Subtype.ext (comp_add hsc hδ hδ0 f.2 g.2)
  map_smul' c f := Subtype.ext (by
    change comp w δ (c • (f : MvPowerSeries (Fin j) P)) = c • comp w δ f
    rw [smul_eq_C_mul, smul_eq_C_mul]
    exact comp_C_mul hsc hδ hδ0 f.2 c)

end Linear

section Monomial

variable {σ σ' ι : Type*}

/-- If the integral series `F i` and `G i` differ by coefficients of absolute value at most `c`,
so do their products. -/
theorem valuation_coeff_prod_sub_prod_le (s : Finset ι) {F G : ι → MvPowerSeries σ P} {c : ℝ≥0}
    (hF : ∀ i ∈ s, HasIntegralCoeffs w (F i)) (hG : ∀ i ∈ s, HasIntegralCoeffs w (G i))
    (hFG : ∀ i ∈ s, ∀ u, w (coeff u (F i - G i)) ≤ c) :
    ∀ u, w (coeff u (∏ i ∈ s, F i - ∏ i ∈ s, G i)) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro u
    have hs : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have ha' := Finset.mem_insert_self a s
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : F a * ∏ i ∈ s, F i - G a * ∏ i ∈ s, G i =
        (F a - G a) * ∏ i ∈ s, F i + G a * (∏ i ∈ s, F i - ∏ i ∈ s, G i) := by ring
    rw [e, map_add]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · simpa using valuation_coeff_mul_le (hFG a ha')
        (HasIntegralCoeffs.prod s fun i hi => hF i (hs i hi)) u
    · simpa using valuation_coeff_mul_le (hG a ha') (ih (fun i hi => hF i (hs i hi))
        (fun i hi => hG i (hs i hi)) fun i hi => hFG i (hs i hi)) u

/-- If the integral families `F` and `G` differ by coefficients of absolute value at most `c`, so
do their monomials `F^v` and `G^v`. -/
theorem valuation_coeff_finsuppProd_sub_le {F G : σ → MvPowerSeries σ' P} {c : ℝ≥0}
    (hF : ∀ i, HasIntegralCoeffs w (F i)) (hG : ∀ i, HasIntegralCoeffs w (G i))
    (hFG : ∀ i u, w (coeff u (F i - G i)) ≤ c) (v : σ →₀ ℕ) :
    ∀ u, w (coeff u ((v.prod fun i e => F i ^ e) - v.prod fun i e => G i ^ e)) ≤ c := by
  have hpow : ∀ i n u, w (coeff u (F i ^ n - G i ^ n)) ≤ c := fun i n => by
    simpa using valuation_coeff_prod_sub_prod_le (Finset.range n) (fun _ _ => hF i)
      (fun _ _ => hG i) fun _ _ => hFG i
  exact valuation_coeff_prod_sub_prod_le v.support (fun i _ => (hF i).pow _)
    (fun i _ => (hG i).pow _) fun i _ => hpow i (v i)

end Monomial

section DiffOp

variable {τ : Fin j → MvPowerSeries (Fin j) P} {π : P}

variable (w) in
/-- The difference operator `D f = (f ∘ τ - f) / π` of the family `τ`. -/
def diffOp (τ : Fin j → MvPowerSeries (Fin j) P) (π : P) (f : MvPowerSeries (Fin j) P) :
    MvPowerSeries (Fin j) P :=
  C π⁻¹ * (comp w τ f - f)

/-- `π D f = f ∘ τ - f`. -/
theorem C_mul_diffOp (hπ : π ≠ 0) (f : MvPowerSeries (Fin j) P) :
    C π * diffOp w τ π f = comp w τ f - f := by
  rw [diffOp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ, map_one, one_mul]

/-- `f ∘ τ = f + π D f`. -/
theorem comp_eq_add_diffOp (hπ : π ≠ 0) (f : MvPowerSeries (Fin j) P) :
    comp w τ f = f + C π * diffOp w τ π f := by
  rw [C_mul_diffOp hπ, add_sub_cancel]

/-- The difference operator keeps bounded series bounded. -/
theorem IsUnitBounded.diffOp (hτ : IsUnitPolydiscAutomorphism w τ) (π : P)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    IsUnitBounded w (Polydisc.diffOp w τ π f) :=
  IsGaussBounded.C_mul ((boundedSubmodule w j).sub_mem (IsUnitBounded.comp hτ.1 hf) hf) _

/-- The difference operator is additive on bounded series. -/
theorem diffOp_add (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ)
    {f g : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) (hg : IsUnitBounded w g) :
    diffOp w τ π (f + g) = diffOp w τ π f + diffOp w τ π g := by
  simp only [diffOp, comp_add hsc hτ.1 hτ.2.1 hf hg]
  ring

/-- The difference operator is subtractive on bounded series. -/
theorem diffOp_sub (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ)
    {f g : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) (hg : IsUnitBounded w g) :
    diffOp w τ π (f - g) = diffOp w τ π f - diffOp w τ π g := by
  simp only [diffOp, comp_sub hsc hτ.1 hτ.2.1 hf hg]
  ring

/-- The difference operator commutes with constant factors on bounded series. -/
theorem diffOp_C_mul (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) (c : P) :
    diffOp w τ π (C c * f) = C c * diffOp w τ π f := by
  simp only [diffOp, comp_C_mul hsc hτ.1 hτ.2.1 hf]
  ring

/-- The difference operator kills the constants. -/
theorem diffOp_C (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ) (c : P) :
    diffOp w τ π (C c) = 0 := by
  rw [diffOp, comp_C hsc hτ.1 hτ.2.1, sub_self, mul_zero]

/-- The family `τ` and the variables differ by coefficients of absolute value at most the
displacement of `τ`. -/
theorem valuation_coeff_sub_X_le (hτ : IsUnitPolydiscAutomorphism w τ)
    (hdisp : displacementNorm w τ ≤ w π) (m : Fin j) (u : Fin j →₀ ℕ) :
    w (coeff u (τ m - X m)) ≤ w π := by
  have hb : IsUnitBounded w (τ m - X m) := isUnitBounded_of_le (C := 1) fun u => by
    rw [map_sub]
    exact (w.map_sub _ _).trans (max_le (hτ.1 m u) (hasIntegralCoeffs_X w m u))
  have h := (hb.valuation_coeff_le u).trans ((le_ciSup
    (Set.finite_range fun m => unitNorm w (τ m - X m)).bddAbove m).trans hdisp)
  exact_mod_cast h

/-- **Integrality.** If the displacement of `τ` is at most `|π|`, the difference operator keeps
integral series integral. -/
theorem HasIntegralCoeffs.diffOp (hsc : IsSphericallyComplete w)
    (hτ : IsUnitPolydiscAutomorphism w τ) (hπ : π ≠ 0) (hdisp : displacementNorm w τ ≤ w π)
    {f : MvPowerSeries (Fin j) P} (hf : HasIntegralCoeffs w f) :
    HasIntegralCoeffs w (Polydisc.diffOp w τ π f) := by
  intro u
  have hX0 : ∀ m, w (constantCoeff (X m : MvPowerSeries (Fin j) P)) < 1 := fun m => by
    simp [constantCoeff_X]
  have hX := hasValuedSum_coeff_comp hsc (fun m => hasIntegralCoeffs_X w m) hX0 hf.isUnitBounded u
  rw [comp_X] at hX
  have hs := (hasValuedSum_coeff_comp hsc hτ.1 hτ.2.1 hf.isUnitBounded u).sub hX
  have hle : w (coeff u (Polydisc.comp w τ f) - coeff u f) ≤ w π := hs.valuation_le fun v => by
    rw [← mul_sub, ← map_sub, map_mul]
    simpa using mul_le_mul (hf v) (valuation_coeff_finsuppProd_sub_le hτ.1
      (fun m => hasIntegralCoeffs_X w m) (valuation_coeff_sub_X_le hτ hdisp) v u) zero_le zero_le
  have hπ' : w π ≠ 0 := (Valuation.ne_zero_iff w).2 hπ
  rw [Polydisc.diffOp, coeff_C_mul, map_sub, map_mul, map_inv₀]
  calc (w π)⁻¹ * w (coeff u (Polydisc.comp w τ f) - coeff u f) ≤ (w π)⁻¹ * w π :=
        by gcongr
    _ = 1 := inv_mul_cancel₀ hπ'

/-- The iterates of the difference operator keep integral series integral. -/
theorem HasIntegralCoeffs.diffOp_iterate (hsc : IsSphericallyComplete w)
    (hτ : IsUnitPolydiscAutomorphism w τ) (hπ : π ≠ 0) (hdisp : displacementNorm w τ ≤ w π)
    {f : MvPowerSeries (Fin j) P} (hf : HasIntegralCoeffs w f) (k : ℕ) :
    HasIntegralCoeffs w ((Polydisc.diffOp w τ π)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.diffOp hsc hτ hπ hdisp

end DiffOp

end Polydisc

end Singularity
