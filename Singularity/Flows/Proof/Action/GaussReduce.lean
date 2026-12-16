/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Transport
import Singularity.Flows.Proof.Large.Residue
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis

/-!
# The reduction of series with integral coefficients

This file is part 1a of step C3a of item F41 of the plan for Statement F (issue #1434). The residue
of a Gauss frame lives in power series over the residue field `κ` of the large field. This file
reduces series with integral coefficients to `κ`.

* Residue maps. A ring map of valued fields keeping absolute values induces a map `h̄` of residue
  fields (`Singularity.LargeField.resMap`) with `h̄(res x) = res(h x)`.
* Reduction. The reduction of a series takes the residues of its coefficients
  (`Singularity.LargeField.gaussReduce`). On series with integral coefficients it is additive and
  multiplicative, commutes with substitutions without constant terms and with isometries
  (`Singularity.LargeField.gaussReduce_subst`, `Singularity.LargeField.gaussReduce_map`). All of
  this comes from the series over the valuation ring.

## Main definitions

* `Singularity.LargeField.resMap`, `Singularity.LargeField.gaussReduce`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal IsLocalRing

noncomputable section

namespace Singularity

namespace LargeField

open Polydisc

section Map

variable {K K' : Type*} [Field K] [Field K'] {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}

/-- The map of residue fields of a ring map of valued fields keeping absolute values. -/
def resMap (φ : K →+* K') (hφ : ∀ x, v' (φ x) = v x) : ResidueField v →+* ResidueField v' :=
  haveI := isLocalHom_valuationSubringMap φ one_ne_zero fun x => by rw [hφ, pow_one]
  ResidueField.map (valuationSubringMap φ fun x => by rw [hφ, pow_one])

/-- The residue map takes the residue of `x` to the residue of `φ(x)`. -/
theorem resMap_res (φ : K →+* K') (hφ : ∀ x, v' (φ x) = v x) (x : K) :
    resMap φ hφ (res v x) = res v' (φ x) := by
  by_cases hx : v x ≤ 1
  · rw [res_of_le_one hx, res_of_le_one (by rwa [hφ])]
    rfl
  · have hx' : ¬ v' (φ x) ≤ 1 := by rwa [hφ]
    simp only [res, hx, hx', dite_false, map_zero]

/-- The absolute value of an element of a subfield is its restricted absolute value. -/
theorem valuation_subtype_apply (w : Valuation K ℝ≥0) (L : Subfield K) (x : L) :
    w (L.subtype x) = w.comap L.subtype x :=
  rfl

end Map

section Gauss

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {ι : Type*}

/-- The reduction of a series: the series of the residues of its coefficients. -/
def gaussReduce (f : MvPowerSeries ι P) : MvPowerSeries ι (ResidueField w) :=
  fun u => res w (coeff u f)

variable {w}

theorem coeff_gaussReduce (f : MvPowerSeries ι P) (u : ι →₀ ℕ) :
    coeff u (gaussReduce w f) = res w (coeff u f) :=
  rfl

theorem constantCoeff_gaussReduce (f : MvPowerSeries ι P) :
    constantCoeff (gaussReduce w f) = res w (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  rfl

/-- On series over the valuation ring, the reduction is the map of residues. -/
theorem gaussReduce_map_subtype (f : MvPowerSeries ι w.valuationSubring) :
    gaussReduce w (map w.valuationSubring.subtype f) = map (residue w.valuationSubring) f := by
  ext u
  rw [coeff_gaussReduce, coeff_map, coeff_map]
  exact res_coe _

theorem hasIntegralCoeffs_map_subtype (f : MvPowerSeries ι w.valuationSubring) :
    HasIntegralCoeffs w (map w.valuationSubring.subtype f) := fun u => by
  rw [coeff_map]
  exact (Valuation.mem_valuationSubring_iff w _).1 (coeff u f).2

/-- A series with integral coefficients comes from a series over the valuation ring. -/
theorem exists_map_subtype_eq {f : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f) :
    ∃ f' : MvPowerSeries ι w.valuationSubring, map w.valuationSubring.subtype f' = f :=
  ⟨fun u => ⟨coeff u f, (Valuation.mem_valuationSubring_iff w _).2 (hf u)⟩, by ext u; rfl⟩

theorem gaussReduce_add {f g : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) : gaussReduce w (f + g) = gaussReduce w f + gaussReduce w g := by
  ext u
  simp only [map_add, coeff_gaussReduce]
  exact res_add (hf u) (hg u)

theorem gaussReduce_mul {f g : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) : gaussReduce w (f * g) = gaussReduce w f * gaussReduce w g := by
  obtain ⟨f, rfl⟩ := exists_map_subtype_eq hf
  obtain ⟨g, rfl⟩ := exists_map_subtype_eq hg
  rw [← map_mul, gaussReduce_map_subtype, gaussReduce_map_subtype, gaussReduce_map_subtype,
    map_mul]

theorem gaussReduce_one : gaussReduce w (1 : MvPowerSeries ι P) = 1 := by
  rw [← map_one (map (σ := ι) w.valuationSubring.subtype), gaussReduce_map_subtype, map_one]

theorem gaussReduce_zero : gaussReduce w (0 : MvPowerSeries ι P) = 0 := by
  ext u
  rw [coeff_gaussReduce, map_zero, map_zero, res_zero]

/-- The reduction of `c + X_i` is `c̄ + X_i` for integral `c`. -/
theorem gaussReduce_C_add_X [DecidableEq ι] {c : P} (hc : w c ≤ 1) (i : ι) :
    gaussReduce w (C c + X i) = C (res w c) + X i := by
  rw [show C c + X i = map w.valuationSubring.subtype (C ⟨c, hc⟩ + X i) by simp,
    gaussReduce_map_subtype, map_add, map_C, map_X, res_of_le_one hc]

/-- **Reduction and substitution.** For integral series `a_i` without constant terms and an
integral series `f`, the substitution `f(a)` is integral and reduces to `f̄(ā)`. -/
theorem gaussReduce_subst {κ : Type*} [Finite κ] {a : κ → MvPowerSeries ι P}
    (ha : ∀ i, HasIntegralCoeffs w (a i)) (ha0 : ∀ i, constantCoeff (a i) = 0)
    {f : MvPowerSeries κ P} (hf : HasIntegralCoeffs w f) :
    HasIntegralCoeffs w (subst a f) ∧
      gaussReduce w (subst a f) = subst (fun i => gaussReduce w (a i)) (gaussReduce w f) := by
  choose a' ha' using fun i => exists_map_subtype_eq (ha i)
  obtain rfl : a = fun i => map w.valuationSubring.subtype (a' i) := funext fun i => (ha' i).symm
  obtain ⟨f, rfl⟩ := exists_map_subtype_eq hf
  have h0 : ∀ i, constantCoeff (a' i) = 0 := fun i => by simpa [constantCoeff_map] using ha0 i
  have hs := (map_subst (hasSubst_of_constantCoeff_zero h0) (h := w.valuationSubring.subtype) f).symm
  refine ⟨by rw [hs]; exact hasIntegralCoeffs_map_subtype _, ?_⟩
  rw [hs]
  simp only [gaussReduce_map_subtype]
  exact map_subst (hasSubst_of_constantCoeff_zero h0) f

variable {w' : Valuation P ℝ≥0}

/-- **Reduction and isometries.** Reduction commutes with moving coefficients by a ring map
keeping absolute values. -/
theorem gaussReduce_map (h : P →+* P) (hh : ∀ x, w' (h x) = w x) (f : MvPowerSeries ι P) :
    gaussReduce w' (map h f) = map (resMap h hh) (gaussReduce w f) := by
  ext u
  simp only [coeff_gaussReduce, coeff_map]
  rw [resMap_res]

theorem hasSubst_gaussReduce {κ : Type*} [Finite κ] {a : κ → MvPowerSeries ι P}
    (ha0 : ∀ i, constantCoeff (a i) = 0) : HasSubst fun i => gaussReduce w (a i) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_gaussReduce, ha0, res_zero]

end Gauss

end LargeField

end Singularity
