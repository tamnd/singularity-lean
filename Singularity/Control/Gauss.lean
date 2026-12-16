/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorCoeff
import Singularity.Link.IdealNorm

/-!
# The Gauss point and control

This file proves the parts of Section 9.2 of Volume 10 of the handbook that concern one local ring `R`, one multiplicative seminorm `v` on `R` bounded by `1` (the seminorm of a point of the link at its centre) and one ring map `τ : R → R[[N]]` whose constant term is the identity (a log Taylor map).

The Gauss value of `f` is `|f|_η = sup_α v(∂^(α) f)`, where `∂^(α) f` is the coefficient of `N^α` in `τ f` (Definition 9.2.1), and the Gauss value of an ideal `J` is the supremum of the Gauss values of its elements. Proposition 9.2.2(4) says that the Gauss value of `J` is `|Tc(J)|_v`, and Proposition 9.2.4 then says that `|Tc(J)|_v ≤ |J|_v`, the inequality of Definition 9.2.3, holds exactly when `J` has the same value at `v` and at the Gauss point.

A multiplicative seminorm bounded by `1` is ultrametric (`seminorm_add_le_max` in `Singularity.Link.IdealNorm`), so the value of an ideal spanned by a set is the supremum of the values of its elements (`seminormIdeal_span_eq_iSup`).

## Main definitions

* `gaussValue v τ f`: `|f|_η`, the Gauss point of Definition 9.2.1 at one element.
* `gaussIdealValue v τ J`: `|J|_η`.
* `TaylorControls v τ J`: `|Tc(J)|_v ≤ |J|_v`, the inequality of Definition 9.2.3.

## Main results

* `apply_eq_one_of_isUnit`: such a seminorm is `1` on units.
* `seminormIdeal_span_eq_iSup`: `|span s|_v = sup_{g ∈ s} v(g)`.
* `le_gaussValue`: `v(f) ≤ |f|_η` (Proposition 9.2.2(1)).
* `gaussIdealValue_eq`: `|J|_η = |Tc(J)|_v` (Proposition 9.2.2(4)).
* `taylorControls_iff_gaussIdealValue`: Proposition 9.2.4.
* `taylorControls_sup`, `taylorControls_top`: Proposition 9.2.5(2) and (4).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity

variable {R : Type*} [CommRing R]

section Seminorm

variable {v : MulRingSeminorm R}

/-- A multiplicative seminorm bounded by `1` is `1` on units. -/
theorem apply_eq_one_of_isUnit (hv : ∀ f, v f ≤ 1) {u : R} (hu : IsUnit u) : v u = 1 := by
  obtain ⟨w, rfl⟩ := hu
  have h : v ↑w * v ↑w⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  refine le_antisymm (hv _) ?_
  have := mul_le_of_le_one_right (apply_nonneg v (w : R)) (hv ↑w⁻¹)
  linarith

/-- The value of the ideal spanned by `s` is the supremum of the values of the elements of `s`. -/
theorem seminormIdeal_span_eq_iSup (hv : ∀ f, v f ≤ 1) (s : Set R) :
    seminormIdeal v (Ideal.span s) = ⨆ g : s, v g := by
  have hb : BddAbove (Set.range fun g : s => v g) := ⟨1, by rintro _ ⟨g, rfl⟩; exact hv g⟩
  have h0 : 0 ≤ ⨆ g : s, v g := Real.iSup_nonneg fun g => apply_nonneg v _
  refine le_antisymm (seminormIdeal_le fun f hf => ?_)
    (Real.iSup_le (fun g => le_seminormIdeal hv (Ideal.subset_span g.2)) (seminormIdeal_nonneg _))
  induction hf using Submodule.span_induction with
  | mem x hx => exact le_ciSup hb ⟨x, hx⟩
  | zero => rw [map_zero]; exact h0
  | add x y _ _ hx hy => exact (seminorm_add_le_max v hv x y).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul]
    calc v r * v x ≤ 1 * v x := mul_le_mul_of_nonneg_right (hv r) (apply_nonneg v x)
      _ = v x := one_mul _
      _ ≤ _ := hx

/-- A finite sum of elements of value at most `c ≥ 0` has value at most `c`. -/
theorem seminorm_sum_le (hv : ∀ f, v f ≤ 1) {ι : Type*} (s : Finset ι) (x : ι → R) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (x i) ≤ c) : v (∑ i ∈ s, x i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (seminorm_add_le_max v hv _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A finite sum of elements of value less than `c > 0` has value less than `c`. -/
theorem seminorm_sum_lt (hv : ∀ f, v f ≤ 1) {ι : Type*} (s : Finset ι) (x : ι → R) {c : ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, v (x i) < c) : v (∑ i ∈ s, x i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (seminorm_add_le_max v hv _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- If `v y < v x`, then `v (x + y) = v x`. -/
theorem seminorm_add_eq_of_lt (hv : ∀ f, v f ≤ 1) {x y : R} (h : v y < v x) :
    v (x + y) = v x := by
  refine le_antisymm ((seminorm_add_le_max v hv x y).trans (max_le le_rfl h.le)) ?_
  have h1 := seminorm_add_le_max v hv (x + y) (-y)
  rw [add_neg_cancel_right, map_neg_eq_map] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

end Seminorm

variable {σ : Type*} (v : MulRingSeminorm R) (τ : R →+* MvPowerSeries σ R)

/-- The Gauss point at one element (Definition 9.2.1): `|f|_η = sup_α v(∂^(α) f)`, where `∂^(α) f` is the coefficient of `N^α` in `τ f`. -/
noncomputable def gaussValue (f : R) : ℝ :=
  ⨆ n, v (coeff n (τ f))

/-- The Gauss point at an ideal: `|J|_η = sup_{f ∈ J} |f|_η`. -/
noncomputable def gaussIdealValue (J : Ideal R) : ℝ :=
  ⨆ f : J, gaussValue v τ f

/-- The inequality of Definition 9.2.3 for one seminorm and one Taylor map: `|Tc(J)|_v ≤ |J|_v`. -/
def TaylorControls (J : Ideal R) : Prop :=
  seminormIdeal v (taylorCoeffIdeal τ J) ≤ seminormIdeal v J

variable {v τ}

theorem coeff_le_gaussValue (hv : ∀ f, v f ≤ 1) (f : R) (n : σ →₀ ℕ) :
    v (coeff n (τ f)) ≤ gaussValue v τ f :=
  le_ciSup (f := fun n => v (coeff n (τ f))) ⟨1, by rintro _ ⟨m, rfl⟩; exact hv _⟩ n

theorem gaussValue_nonneg (f : R) : 0 ≤ gaussValue v τ f :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

/-- The Gauss value is ultrametric. -/
theorem gaussValue_add_le_max (hv : ∀ f, v f ≤ 1) (f g : R) :
    gaussValue v τ (f + g) ≤ max (gaussValue v τ f) (gaussValue v τ g) :=
  Real.iSup_le (fun n => by
    rw [map_add, map_add]
    exact (seminorm_add_le_max v hv _ _).trans
      (max_le_max (coeff_le_gaussValue hv f n) (coeff_le_gaussValue hv g n)))
    (le_max_of_le_left (gaussValue_nonneg f))

/-- Proposition 9.2.2(1): `|f|_η ≤ 1`. -/
theorem gaussValue_le_one (hv : ∀ f, v f ≤ 1) (f : R) : gaussValue v τ f ≤ 1 :=
  Real.iSup_le (fun _ => hv _) zero_le_one

/-- Proposition 9.2.2(1): `v(f) ≤ |f|_η`, since the constant coefficient of `τ f` is `f`. -/
theorem le_gaussValue (hv : ∀ f, v f ≤ 1) (hτ : ∀ f, constantCoeff (τ f) = f) (f : R) :
    v f ≤ gaussValue v τ f := by
  have := coeff_le_gaussValue (τ := τ) hv f 0
  rwa [coeff_zero_eq_constantCoeff_apply, hτ] at this

/-- Proposition 9.2.2(4): `|J|_η = |Tc(J)|_v`. -/
theorem gaussIdealValue_eq (hv : ∀ f, v f ≤ 1) (J : Ideal R) :
    gaussIdealValue v τ J = seminormIdeal v (taylorCoeffIdeal τ J) := by
  have h0 : 0 ≤ seminormIdeal v (taylorCoeffIdeal τ J) := seminormIdeal_nonneg _
  refine le_antisymm (Real.iSup_le (fun f => Real.iSup_le (fun n => ?_) h0) h0) ?_
  · exact le_seminormIdeal hv (Ideal.subset_span ⟨f, f.2, n, rfl⟩)
  · rw [taylorCoeffIdeal, seminormIdeal_span_eq_iSup hv]
    have hb : BddAbove (Set.range fun f : J => gaussValue v τ f) :=
      ⟨1, by rintro _ ⟨f, rfl⟩; exact gaussValue_le_one hv f⟩
    refine Real.iSup_le (fun g => ?_) (Real.iSup_nonneg fun f => ?_)
    · obtain ⟨f, hf, n, hn⟩ := g.2
      rw [← hn]
      exact (coeff_le_gaussValue hv f n).trans (le_ciSup hb ⟨f, hf⟩)
    · exact (apply_nonneg v _).trans (coeff_le_gaussValue hv _ 0)

/-- Proposition 9.2.2(4): `|J|_v ≤ |J|_η`. -/
theorem seminormIdeal_le_gaussIdealValue (hv : ∀ f, v f ≤ 1)
    (hτ : ∀ f, constantCoeff (τ f) = f) (J : Ideal R) :
    seminormIdeal v J ≤ gaussIdealValue v τ J := by
  rw [gaussIdealValue_eq hv]
  exact seminormIdeal_mono hv (le_taylorCoeffIdeal hτ J)

/-- Proposition 9.2.4: `|Tc(J)|_v ≤ |J|_v` if and only if `J` has the same value at the Gauss point and at `v`. -/
theorem taylorControls_iff_gaussIdealValue (hv : ∀ f, v f ≤ 1)
    (hτ : ∀ f, constantCoeff (τ f) = f) (J : Ideal R) :
    TaylorControls v τ J ↔ gaussIdealValue v τ J = seminormIdeal v J := by
  rw [TaylorControls, ← gaussIdealValue_eq hv]
  exact ⟨fun h => le_antisymm h (seminormIdeal_le_gaussIdealValue hv hτ J), le_of_eq⟩

/-- When control holds, `|Tc(J)|_v = |J|_v`. -/
theorem TaylorControls.eq (hv : ∀ f, v f ≤ 1) (hτ : ∀ f, constantCoeff (τ f) = f)
    {J : Ideal R} (h : TaylorControls v τ J) :
    seminormIdeal v (taylorCoeffIdeal τ J) = seminormIdeal v J :=
  le_antisymm h (seminormIdeal_mono hv (le_taylorCoeffIdeal hτ J))

/-- Proposition 9.2.5(2): control of `a` and of `b` gives control of `a + b`. -/
theorem taylorControls_sup (hv : ∀ f, v f ≤ 1) {a b : Ideal R} (ha : TaylorControls v τ a)
    (hb : TaylorControls v τ b) : TaylorControls v τ (a ⊔ b) := by
  rw [TaylorControls, taylorCoeffIdeal_sup, seminormIdeal_sup hv, seminormIdeal_sup hv]
  exact max_le_max ha hb

/-- Proposition 9.2.5(4): the unit ideal is always controlled. -/
theorem taylorControls_top (hτ : ∀ f, constantCoeff (τ f) = f) :
    TaylorControls v τ ⊤ := by
  rw [TaylorControls, taylorCoeffIdeal_top hτ]

end Singularity
