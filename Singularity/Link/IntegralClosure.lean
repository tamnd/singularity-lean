/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.BoundaryCentres
import Singularity.Link.IdealNorm
import Singularity.Scheme.NormalizedBlowupValuations

/-!
# The link sees integral closures

This file proves Proposition 7.6.6 of Volume 10. Let `(X, π)` be a pair with `X` integral and `I`, `J` ideal sheaves with `V(I), V(J) ⊆ V(π)`. If `|I|_w = |J|_w` at every point `w` of the link, then `I` and `J` have the same integral closure and the normalized blowups along them are isomorphic over `X`. Conversely, ideals with the same integral closure have the same values.

The converse holds at every point of `X^beth`: an element integral over `J` has value at most `|J|_w` (Proposition 7.1.6(3)), so `|I|_w ≤ |J|_w` when `I` is integral over `J` at the centre of `w`.

For the direct implication the book turns each discrete valuation `v` of the function field that dominates a local ring `𝒪_{X,x}` with `x ∈ V(π)` into a point of the link (Proposition 7.1.4), and then applies Corollary 6.2.7. Here the point is `w_v = (|·|_v)^t`, where `|g|_v = 2^(log v(g))` on `𝒪_{X,x}` (`BethPoint.ofValuation`) and `t` normalizes `|π|` to `e⁻¹` (Proposition 7.3.6(3)). From `|I|_{w_v} = |J|_{w_v}` and the fact that `|J|` is the value of an element of `J_x` (Proposition 7.1.6), every element of `I_x` has value at most that of some element of `J_x`. At a point `x ∉ V(π)` both stalks are the unit ideal. So the hypothesis of Corollary 6.2.7 (`Singularity.IsNormalizedBlowup.exists_iso_of_dominatingDVR`) holds. Corollary 6.2.7 and Theorem 6.2.6 use the existence of a dominating discrete valuation ring, result A.1.16, which is proved (`Singularity.exists_dominating_isDiscreteValuationRing`).

## Main results

* `Singularity.BethPoint.idealNorm_le_of_isIntegralOverIdeal`: if `I` is integral over `J` at the centre of `w`, then `|I|_w ≤ |J|_w`.
* `Singularity.BethPoint.idealNorm_eq_of_isIntegralOverIdeal`: Proposition 7.6.6, the converse.
* `Singularity.BethPoint.ofValuation`: the point of `X^beth` of a discrete valuation that dominates a local ring.
* `Singularity.IsPair.isIntegralOverIdeal_of_idealNorm_eq`: Proposition 7.6.6, `I` and `J` have the same integral closure.
* `Singularity.IsPair.exists_iso_of_idealNorm_eq`: Proposition 7.6.6, the normalized blowups along `I` and `J` are isomorphic over `X`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped NNReal WithZero

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}} (w : BethPoint X) {I J : X.IdealSheafData}

/-- If every element of `I` at the centre of `w` is integral over `J`, then `|I|_w ≤ |J|_w`. -/
theorem idealNorm_le_of_isIntegralOverIdeal
    (h : ∀ f ∈ stalkIdeal I w.centre, IsIntegralOverIdeal (stalkIdeal J w.centre) f) :
    w.idealNorm I ≤ w.idealNorm J := by
  refine seminormIdeal_le fun f hf => ?_
  obtain ⟨N, hN, a, ha, hf⟩ := h f hf
  refine seminormIdeal_le_of_integral w.le_one hN a (fun i _ => ha i) ?_
  rw [← hf, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => a i * f ^ (N - i)) 0 N 1]
  rfl

/-- Proposition 7.6.6, the converse: if `I` and `J` have the same integral closure at the centre of
`w`, then `|I|_w = |J|_w`. -/
theorem idealNorm_eq_of_isIntegralOverIdeal
    (hIJ : ∀ f ∈ stalkIdeal I w.centre, IsIntegralOverIdeal (stalkIdeal J w.centre) f)
    (hJI : ∀ f ∈ stalkIdeal J w.centre, IsIntegralOverIdeal (stalkIdeal I w.centre) f) :
    w.idealNorm I = w.idealNorm J :=
  (w.idealNorm_le_of_isIntegralOverIdeal hIJ).antisymm (w.idealNorm_le_of_isIntegralOverIdeal hJI)

end BethPoint

namespace BethPoint

variable {X : Scheme.{u}} [IsIntegral X]

/-- The point of `X^beth` centred at `x` of a discrete valuation `v` of the function field that
dominates `𝒪_{X,x}`: the seminorm `|g|_v = 2^(log v(g))`, with `|g|_v = 0` when `v(g) = 0`. It is
at most `1`, and smaller than `1` on the maximal ideal (Proposition 7.1.4). -/
noncomputable def ofValuation (x : X) (v : Valuation X.functionField ℤᵐ⁰)
    (h1 : ∀ r, v (algebraMap (X.presheaf.stalk x) X.functionField r) ≤ 1)
    (hm : ∀ r ∈ maximalIdeal (X.presheaf.stalk x),
      v (algebraMap (X.presheaf.stalk x) X.functionField r) < 1) : BethPoint X where
  centre := x
  seminorm :=
    { toFun := fun g => (WithZeroMulInt.toNNReal (e := (2 : ℝ≥0)) two_ne_zero
        (v (algebraMap _ X.functionField g)) : ℝ)
      map_zero' := by simp only [map_zero, NNReal.coe_zero]
      add_le' := fun a b => by
        have hφ := (WithZeroMulInt.toNNReal_strictMono (e := (2 : ℝ≥0)) one_lt_two).monotone
        have h : v (algebraMap _ X.functionField (a + b)) ≤
            max (v (algebraMap _ X.functionField a)) (v (algebraMap _ X.functionField b)) := by
          rw [map_add]
          exact v.map_add _ _
        rcases le_max_iff.1 h with h | h
        · exact (NNReal.coe_le_coe.2 (hφ h)).trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))
        · exact (NNReal.coe_le_coe.2 (hφ h)).trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))
      neg' := fun a => by simp only [map_neg, Valuation.map_neg]
      map_one' := by simp only [map_one, NNReal.coe_one]
      map_mul' := fun a b => by simp only [map_mul, NNReal.coe_mul] }
  le_one g := by
    have h := (WithZeroMulInt.toNNReal_strictMono (e := (2 : ℝ≥0)) one_lt_two).monotone (h1 g)
    rw [map_one] at h
    exact_mod_cast h
  lt_one g hg := by
    have h := WithZeroMulInt.toNNReal_strictMono (e := (2 : ℝ≥0)) one_lt_two (hm g hg)
    rw [map_one] at h
    exact_mod_cast h

variable [IsLocallyNoetherian X] {π I J : X.IdealSheafData}

/-- Proposition 7.6.6, the main step. Let `x ∈ V(π)` with `π_x ≠ 0` and `v` a discrete valuation
of the function field that dominates `𝒪_{X,x}`. If `|I|_w = |J|_w` on the link, then every element
of `I_x` has value at most that of some element of `J_x`. The point `ofValuation x v` lies in the
band `0 < |π| < 1`, and its point on the link (Proposition 7.3.6(3)) is a power of it. -/
theorem exists_valuation_le_of_idealNorm_eq
    (h : ∀ w : LinkPoint X π, w.idealNorm I = w.idealNorm J) {x : X} (hx : x ∈ π.support)
    (hπ : stalkIdeal π x ≠ ⊥) (v : Valuation X.functionField ℤᵐ⁰)
    (h1 : ∀ r, v (algebraMap (X.presheaf.stalk x) X.functionField r) ≤ 1)
    (hm : ∀ r ∈ maximalIdeal (X.presheaf.stalk x),
      v (algebraMap (X.presheaf.stalk x) X.functionField r) < 1)
    {f : X.presheaf.stalk x} (hf : f ∈ stalkIdeal I x) :
    ∃ g ∈ stalkIdeal J x,
      v (algebraMap _ X.functionField f) ≤ v (algebraMap _ X.functionField g) := by
  have hφ := WithZeroMulInt.toNNReal_strictMono (e := (2 : ℝ≥0)) one_lt_two
  let w := ofValuation x v h1 hm
  have hband : w ∈ band π := by
    refine ⟨?_, (idealNorm_lt_one_iff w).2 hx⟩
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hπ
    have hv : v (algebraMap _ X.functionField g) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ X.functionField)).2 hg0
    have hpos : 0 < w.seminorm g := by
      show (0 : ℝ) < (WithZeroMulInt.toNNReal (e := (2 : ℝ≥0)) two_ne_zero
        (v (algebraMap _ X.functionField g)) : ℝ)
      exact_mod_cast WithZeroMulInt.toNNReal_pos _ hv
    exact hpos.trans_le (le_seminormIdeal w.le_one hg)
  have heq : w.idealNorm I = w.idealNorm J := by
    have hr := h (linkRetraction π ⟨w, hband⟩)
    simp only [linkRetraction_toBethPoint_eq, idealNorm_rpowPos] at hr
    exact (Real.rpow_left_inj (w.idealNorm_nonneg I) (w.idealNorm_nonneg J)
      (linkExponent_pos hband).ne').1 hr
  obtain ⟨g, hg, hgJ⟩ :=
    exists_seminormIdeal_eq w.seminorm w.le_one (IsNoetherian.noetherian (stalkIdeal J x))
  have hfg : w.seminorm f ≤ w.seminorm g :=
    ((le_seminormIdeal w.le_one hf).trans_eq heq).trans_eq hgJ
  change (WithZeroMulInt.toNNReal (e := (2 : ℝ≥0)) two_ne_zero
    (v (algebraMap _ X.functionField f)) : ℝ) ≤ _ at hfg
  exact ⟨g, hg, hφ.le_iff_le.1 (NNReal.coe_le_coe.1 hfg)⟩

end BethPoint

namespace IsPair

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] {s : X ⟶ Spec (.of k)}
  {π I J : X.IdealSheafData}

/-- For a pair, the stalks of an ideal sheaf `J` with `V(J) ⊆ V(π)` are not zero, and every element
of `I_x` has value at most that of some element of `J_x` for each discrete valuation that dominates
`𝒪_{X,x}`, if `|I| = |J|` on the link. -/
theorem exists_valuation_le_of_idealNorm_eq (hp : IsPair s π) (hJ : J.support ≤ π.support)
    (h : ∀ w : LinkPoint X π, w.idealNorm I = w.idealNorm J) (x : X)
    (v : Valuation X.functionField ℤᵐ⁰)
    (h1 : ∀ r, v (algebraMap (X.presheaf.stalk x) X.functionField r) ≤ 1)
    (hm : ∀ r ∈ maximalIdeal (X.presheaf.stalk x),
      v (algebraMap (X.presheaf.stalk x) X.functionField r) < 1)
    {f : X.presheaf.stalk x} (hf : f ∈ stalkIdeal I x) :
    ∃ g ∈ stalkIdeal J x,
      v (algebraMap _ X.functionField f) ≤ v (algebraMap _ X.functionField g) := by
  have := hp.locallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  by_cases hx : x ∈ π.support
  · exact BethPoint.exists_valuation_le_of_idealNorm_eq h hx
      (stalkIdeal_ne_bot_of_interior_eq_empty hp.interior_support x) v h1 hm hf
  · have hJx : stalkIdeal J x = ⊤ := not_not.1 fun h' => hx (hJ (stalkIdeal_ne_top_iff.1 h'))
    refine ⟨1, hJx ▸ Submodule.mem_top, ?_⟩
    rw [map_one, v.map_one]
    exact h1 f

omit [IsIntegral X] in
/-- For a pair `(X, π)`, an ideal sheaf `J` with `V(J) ⊆ V(π)` has nowhere dense support. -/
theorem interior_support_eq_empty (hp : IsPair s π) (hJ : J.support ≤ π.support) :
    interior (J.support : Set X) = ∅ :=
  Set.eq_empty_of_subset_empty (hp.interior_support ▸ interior_mono (SetLike.coe_subset_coe.2 hJ))

/-- **Proposition 7.6.6** of Volume 10, from A.1.16: for a pair `(X, π)` with `X`
integral and ideal sheaves `I`, `J` with `V(I), V(J) ⊆ V(π)`, if `|I|_w = |J|_w` on the link, then
every element of `I_x` is integral over `J_x`. -/
theorem isIntegralOverIdeal_of_idealNorm_eq (hp : IsPair s π)
    (hJ : J.support ≤ π.support) (h : ∀ w : LinkPoint X π, w.idealNorm I = w.idealNorm J) (x : X)
    {f : X.presheaf.stalk x} (hf : f ∈ stalkIdeal I x) :
    IsIntegralOverIdeal (stalkIdeal J x) f := by
  have := hp.locallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  exact (isIntegralOverIdeal_iff_forall_valuation
    (stalkIdeal_ne_bot_of_interior_eq_empty (hp.interior_support_eq_empty hJ) x) f).2
    fun v h1 hm => hp.exists_valuation_le_of_idealNorm_eq hJ h x v h1 hm hf

/-- **Proposition 7.6.6** of Volume 10, from A.1.16: for a pair `(X, π)` with `X`
integral and ideal sheaves `I`, `J` with `V(I), V(J) ⊆ V(π)`, if `|I|_w = |J|_w` on the link, then
the normalized blowups of `X` along `I` and along `J` are isomorphic over `X`. -/
theorem exists_iso_of_idealNorm_eq (hp : IsPair s π)
    (hI : I.support ≤ π.support) (hJ : J.support ≤ π.support)
    (h : ∀ w : LinkPoint X π, w.idealNorm I = w.idealNorm J) {Y Y' : Scheme.{u}} {p : Y ⟶ X}
    {q : Y' ⟶ X} (hpI : IsNormalizedBlowup p I) (hqJ : IsNormalizedBlowup q J) :
    ∃ e : Y ≅ Y', e.hom ≫ q = p := by
  have := hp.locallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have hI' := hp.interior_support_eq_empty hI
  have hJ' := hp.interior_support_eq_empty hJ
  exact hpI.exists_iso_of_dominatingDVR (I.support.isClosed.isNowhereDense_iff.2 hI')
    (J.support.isClosed.isNowhereDense_iff.2 hJ') (stalkIdeal_ne_bot_of_interior_eq_empty hI')
    (stalkIdeal_ne_bot_of_interior_eq_empty hJ')
    (fun x v h1 hm => ⟨fun f hf => hp.exists_valuation_le_of_idealNorm_eq hJ h x v h1 hm hf,
      fun g hg => hp.exists_valuation_le_of_idealNorm_eq hI (fun w => (h w).symm) x v h1 hm hg⟩)
    hqJ

end IsPair

end Singularity
