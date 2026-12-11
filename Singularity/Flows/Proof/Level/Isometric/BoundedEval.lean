/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Embed
import Singularity.Flows.Proof.Level.Isometric.SupField

/-!
# Isometric evaluations of bounded series in a large valued field

This file is part F26-1e1 of step F26-1 of item F26 of the plan for Statement F (issue #1434), the
step `Singularity.Model.ExistsLevelTower` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3). The field `ξ` of a level tower is an isometric ring map
from the bounded series over `P` into a big extension `E`. This file builds such maps.

Let `(F₀, v₀)` be a valued field and `σ` a finite set of variables. The sup norm `|f|` on the
closed unit polydisc is multiplicative on the bounded series by the Gauss lemma, ultrametric, and
`0` only at `0`. So it is a valuation of the ring of bounded series, which is a domain, and it
extends to the fraction field `L`. There are at most `#F₀ ^ ℵ₀` series, since there are countably
many exponents, so `L` has at most `#F₀ ^ ℵ₀` elements.

Let `(Q, v)` be a large valued field over `k` and `τ : F₀ → Q` an isometric `k`-embedding. If
`#F₀ ^ ℵ₀` is less than the number of residues of `Q`, then `L` embeds isometrically into `Q`
over `F₀` (`Singularity.LargeField.exists_algHom_extends_of_lt`), and the embedding restricted to
the bounded series is an isometric ring map that agrees with `τ` on the constants.

## Main definitions

* `Singularity.Polydisc.unitNormVal`: the sup norm as a valuation of the bounded series.
* `Singularity.Polydisc.boundedFracVal`: its extension to the fraction field of the bounded series.

## Main results

* `Singularity.Polydisc.IsUnitBounded.unitNorm_mul`: the sup norm is multiplicative on bounded
  series in finitely many variables.
* `Singularity.Polydisc.cardinalMk_boundedFrac_le`: the fraction field of the bounded series has at
  most `#F₀ ^ ℵ₀` elements.
* `Singularity.LargeField.exists_isIsometricEval`: the isometric evaluation of bounded series in a
  large valued field, extending `τ` on the constants.
-/

open MvPowerSeries NNReal Cardinal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Norm

variable {F σ : Type*} [Field F] {vF : Valuation F ℝ≥0}

/-- **The Gauss lemma for the sup norm.** With finitely many variables, the sup norm on the closed
unit polydisc is multiplicative on bounded series. -/
theorem IsUnitBounded.unitNorm_mul [Finite σ] {f g : MvPowerSeries σ F} (hf : IsUnitBounded vF f)
    (hg : IsUnitBounded vF g) : unitNorm vF (f * g) = unitNorm vF f * unitNorm vF g :=
  gaussNorm_mul_of_isGaussBounded (isNonarchimedean_seminormOfValuation vF) (fun _ => one_pos) hf
    hg

/-- The sup norm is ultrametric on bounded series. -/
theorem IsUnitBounded.unitNorm_add_le {f g : MvPowerSeries σ F} (hf : IsUnitBounded vF f)
    (hg : IsUnitBounded vF g) : unitNorm vF (f + g) ≤ max (unitNorm vF f) (unitNorm vF g) :=
  gaussNorm_add_le_of_isGaussBounded (isNonarchimedean_seminormOfValuation vF) (fun _ => one_pos)
    hf hg

/-- A bounded series with sup norm `0` is `0`: each coefficient is at most the sup norm. -/
theorem IsUnitBounded.eq_zero_of_unitNorm_eq_zero {f : MvPowerSeries σ F}
    (hf : IsUnitBounded vF f) (h : unitNorm vF f = 0) : f = 0 := by
  ext t
  have ht := hf.coeff_le t
  rw [h] at ht
  rw [map_zero]
  exact (Valuation.zero_iff vF).1 (by exact_mod_cast le_antisymm ht (NNReal.coe_nonneg _))

end Norm

section Valuation

variable (σ : Type*) {F : Type*} [Field F] [Finite σ] (vF : Valuation F ℝ≥0)

/-- **The sup norm as a valuation.** With finitely many variables, the sup norm on the closed unit
polydisc is a valuation of the ring of bounded series. -/
def unitNormVal : Valuation (unitBounded σ vF) ℝ≥0 where
  toFun f := (unitNorm vF f.1).toNNReal
  map_zero' := by
    show (unitNorm vF (0 : MvPowerSeries σ F)).toNNReal = 0
    rw [show unitNorm vF (0 : MvPowerSeries σ F) = 0 from le_antisymm
      (unitNorm_le_of_forall le_rfl fun t => by simp) (unitNorm_nonneg _), Real.toNNReal_zero]
  map_one' := by
    show (unitNorm vF (1 : MvPowerSeries σ F)).toNNReal = 1
    rw [show unitNorm vF (1 : MvPowerSeries σ F) = 1 from gaussNorm_one fun _ => one_pos,
      Real.toNNReal_one]
  map_mul' f g := by
    show (unitNorm vF (f.1 * g.1)).toNNReal = _
    rw [IsUnitBounded.unitNorm_mul f.2 g.2, Real.toNNReal_mul (unitNorm_nonneg _)]
  map_add_le_max' f g := by
    show (unitNorm vF (f.1 + g.1)).toNNReal ≤
      max (unitNorm vF f.1).toNNReal (unitNorm vF g.1).toNNReal
    exact (Real.toNNReal_le_toNNReal (IsUnitBounded.unitNorm_add_le f.2 g.2)).trans_eq
      (Monotone.map_max fun _ _ h => Real.toNNReal_le_toNNReal h)

variable {σ vF}

@[simp]
theorem coe_unitNormVal (f : unitBounded σ vF) : (unitNormVal σ vF f : ℝ) = unitNorm vF f.1 :=
  Real.coe_toNNReal _ (unitNorm_nonneg _)

theorem unitNormVal_eq_zero_iff {f : unitBounded σ vF} : unitNormVal σ vF f = 0 ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (IsUnitBounded.eq_zero_of_unitNorm_eq_zero f.2 ?_), ?_⟩
  · rw [← coe_unitNormVal, h, NNReal.coe_zero]
  · rintro rfl
    exact map_zero _

instance : NoZeroDivisors (unitBounded σ vF) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    have h' := congrArg (unitNormVal σ vF) h
    rw [map_mul, map_zero, mul_eq_zero] at h'
    exact h'.imp unitNormVal_eq_zero_iff.1 unitNormVal_eq_zero_iff.1

instance : IsDomain (unitBounded σ vF) :=
  NoZeroDivisors.to_isDomain _

theorem nonZeroDivisors_le_primeCompl_unitNormVal :
    nonZeroDivisors (unitBounded σ vF) ≤ (unitNormVal σ vF).supp.primeCompl := fun f hf => by
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, unitNormVal_eq_zero_iff]
  exact nonZeroDivisors.ne_zero hf

variable (σ vF) in
/-- The sup norm extended to the fraction field of the bounded series. -/
def boundedFracVal : Valuation (FractionRing (unitBounded σ vF)) ℝ≥0 :=
  (unitNormVal σ vF).extendToLocalization nonZeroDivisors_le_primeCompl_unitNormVal _

/-- The extended sup norm of a bounded series is its sup norm. -/
theorem boundedFracVal_algebraMap (f : unitBounded σ vF) :
    boundedFracVal σ vF (algebraMap _ _ f) = unitNormVal σ vF f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

end Valuation

section Card

variable {σ : Type} {F : Type u} [Field F] [Finite σ] {vF : Valuation F ℝ≥0}

/-- There are at most `#F ^ ℵ₀` power series over `F` in finitely many variables. -/
theorem cardinalMk_mvPowerSeries_le : #(MvPowerSeries σ F) ≤ #F ^ ℵ₀ := by
  show #((σ →₀ ℕ) → F) ≤ _
  rw [mk_arrow, lift_uzero]
  exact power_le_power_left (mk_ne_zero F) (lift_le_aleph0.2
    ((mk_congr Finsupp.equivFunOnFinite).trans_le mk_le_aleph0))

/-- **The size of the fraction field of the bounded series.** It has at most `#F ^ ℵ₀` elements. -/
theorem cardinalMk_boundedFrac_le : #(FractionRing (unitBounded σ vF)) ≤ #F ^ ℵ₀ :=
  (IsLocalization.cardinalMk_le (nonZeroDivisors (unitBounded σ vF))).trans
    ((mk_le_of_injective Subtype.val_injective).trans cardinalMk_mvPowerSeries_le)

end Card

end Polydisc

namespace LargeField

open Polydisc

variable {Q k : Type u} [Field Q] [Field k] [Algebra k Q] {v : Valuation Q ℝ≥0}

/-- **Isometric evaluations of bounded series (F26-1e1).** Let `(Q, v)` be a large valued field over
`k` of characteristic `p`, `(F₀, v₀)` a valued field over `k` and `τ : F₀ → Q` an isometric
`k`-embedding. If `#F₀ ^ ℵ₀` is less than the number of residues of `Q`, then for every finite set
of variables `σ` there is an isometric ring map `ψ` from the bounded series over `F₀` in `σ` to `Q`
that sends each constant `c` to `τ c`. -/
theorem exists_isIsometricEval (h : IsLargeValuedField k v) (p : ℕ) [Fact p.Prime] [CharP k p]
    {F₀ : Type u} [Field F₀] [Algebra k F₀] (v₀ : Valuation F₀ ℝ≥0) (τ : F₀ →ₐ[k] Q)
    (hτ : ∀ c, v (τ c) = v₀ c) (σ : Type) [Finite σ]
    (hc : #F₀ ^ ℵ₀ < #(ResidueField v)) :
    ∃ ψ : {f : MvPowerSeries σ F₀ // IsUnitBounded v₀ f} → Q, IsIsometricEval v₀ v ψ ∧
      ∀ c f, f.1 = C c → ψ f = τ c := by
  set R := unitBounded σ v₀
  set L := FractionRing R
  let c₀ : F₀ →+* R := (C : F₀ →+* MvPowerSeries σ F₀).codRestrict R fun c => isUnitBounded_C c
  let _ : Algebra F₀ L := ((algebraMap R L).comp c₀).toAlgebra
  let _ : Algebra k L := ((algebraMap F₀ L).comp (algebraMap k F₀)).toAlgebra
  have : IsScalarTower k F₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hval : ∀ c : F₀, boundedFracVal σ v₀ (algebraMap F₀ L c) = v₀ c := fun c => by
    rw [show algebraMap F₀ L c = algebraMap R L (c₀ c) from rfl, boundedFracVal_algebraMap]
    ext
    rw [coe_unitNormVal]
    exact Hull.unitNorm_C v₀ c
  obtain ⟨g, hg, hgτ⟩ := exists_algHom_extends_of_lt h p (boundedFracVal σ v₀) τ
    (fun c => by rw [hτ, hval]) (cardinalMk_boundedFrac_le.trans_lt hc)
  refine ⟨fun f => g (algebraMap R L ⟨f.1, mem_gaussBounded.2 f.2⟩), ⟨fun f₁ f₂ f₃ h₃ => ?_, fun f₁ f₂ f₃ h₃ => ?_,
    fun f => ?_⟩, fun c f hf => ?_⟩
  · have : (⟨f₃.1, mem_gaussBounded.2 f₃.2⟩ : R) =
        ⟨f₁.1, mem_gaussBounded.2 f₁.2⟩ + ⟨f₂.1, mem_gaussBounded.2 f₂.2⟩ := Subtype.ext h₃
    simp only [this, map_add]
  · have : (⟨f₃.1, mem_gaussBounded.2 f₃.2⟩ : R) =
        ⟨f₁.1, mem_gaussBounded.2 f₁.2⟩ * ⟨f₂.1, mem_gaussBounded.2 f₂.2⟩ := Subtype.ext h₃
    simp only [this, map_mul]
  · rw [hg, boundedFracVal_algebraMap, coe_unitNormVal]
  · have : (⟨f.1, mem_gaussBounded.2 f.2⟩ : R) = c₀ c := Subtype.ext hf
    show g (algebraMap R L _) = τ c
    rw [this, ← hgτ c]
    rfl

end LargeField

end Singularity
