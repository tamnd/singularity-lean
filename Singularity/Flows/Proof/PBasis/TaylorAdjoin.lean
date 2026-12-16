/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TaylorDisplace
import Singularity.Flows.Proof.Polydisc.SubringNewton

/-!
# Taylor maps of a field and of a closed extension

This file is part (iv) of the first-break lemma M2 of item F25 of the plan for Statement F (issue
#1434). Let `u` be an orthonormal `p`-basis of a subfield `K'` of a spherically complete field `P`
that stays an orthonormal `p`-basis of a closed intermediate field `H`. Write `T'` and `T_H` for
the Taylor maps of `K'` and of `H`. Then `T_H` extends `T'`, and the two compose along a
displacement: evaluating `T'` at a point `b` of `H` and then `T_H` at `y` is the same as
evaluating `T'` at `y + T_H(b)(y)`.

## Main definitions

* `Singularity.taylorEvalAt`: the ring map `K' → H`, `x ↦ T'(x)(b)`, at a point `b` of `H` in the
  open unit polydisc.

## Main results

* `Singularity.IsRingPBasis.valuation_sub_le_of_hasValueAt`: the value of a Taylor map at a
  displacement `z` with `|z_i| ≤ r ≤ 1` is within `r |f g|` of `f g`, uniformly in `g`.
* `Singularity.IsRingPBasis.taylorMap_comp`: the Taylor map of an extension `L` along a `p`-basis
  coming from `K` restricts to the Taylor map of `K`.
* `Singularity.taylorMap_algebraMap`: `T_H` extends `T'`.
* `Singularity.hasValueAt_taylorMap_add`: Taylor maps compose along a displacement.

## Proof

The bound is `HasValueAt.valuation_sub_constantCoeff_le`, since the coefficients of the Taylor
map are at most `|f g|` and its constant terms are `f g`. The extension is the uniqueness of
Taylor maps: both sides have constant terms `g` and send `u_i` to `u_i + X_i`. The values of `T'`
at `b` lie in `H` because `H` is closed and contains the coefficients and `b`. For the
composition, the ring map `f' = (T_H(·)(y)) ∘ (T'(·)(b))` is `r`-close to the inclusion of `K'`
with `r = max(|b|, |y|) < 1`, by the bound applied once on `K'` and once on `H`. So `f'` is the
Taylor map at the displacement `f'(u_i) - u_i = y_i + T_H(b_i)(y)`
(`IsOrthonormalPBasis.hasValueAt_taylorMap_of_close`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Polydisc

noncomputable section

namespace Singularity

section General

variable {K E : Type*} [Field K] [Field E] {p : ℕ} [Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- **Uniform near-identity bound.** Let `x` be a finite `p`-basis of `K`, orthonormal for the
valuation `v ∘ f` of a ring map `f : K → E`. If the Taylor map followed by `f` has the value `y`
at a point `z` with `|z_i| ≤ r ≤ 1`, then `|y - f g| ≤ r |f g|`. The constant `r` does not depend
on `g`. -/
theorem IsRingPBasis.valuation_sub_le_of_hasValueAt (hx : IsRingPBasis p x) (f : K →+* E)
    {v : Valuation E ℝ≥0} (hτ : IsOrthonormalPBasis p (v.comap f) x) {z : ι → E} {r : ℝ≥0}
    (hr : r ≤ 1) (hz : ∀ i, v (z i) ≤ r) {g : K} {y : E}
    (h : HasValueAt v z (hx.taylorMap f g) y) : v (y - f g) ≤ r * v (f g) := by
  have h' := h.valuation_sub_constantCoeff_le (hx.valuation_coeff_taylorMap_le f hτ g) hr hz
  rwa [hx.constantCoeff_taylorMap, mul_comm] at h'

end General

section Comp

variable {K L E : Type*} [Field K] [Field L] [CommRing E] {p : ℕ} [Fact p.Prime] [CharP K p]
  [CharP L p] [CharP E p] {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- **Taylor uniqueness on an extension.** If `x` is a `p`-basis of `K` whose image under
`φ : K → L` is a `p`-basis of `L`, then the Taylor map of `L` restricts along `φ` to the Taylor map
of `K`. -/
theorem IsRingPBasis.taylorMap_comp (hx : IsRingPBasis p x) (φ : K →+* L)
    (hy : IsRingPBasis p (φ ∘ x)) (f : L →+* E) (g : K) :
    hy.taylorMap f (φ g) = hx.taylorMap (f.comp φ) g :=
  RingHom.congr_fun (hx.eq_taylorMap (f.comp φ) (θ := (hy.taylorMap f).comp φ)
    (fun g => hy.constantCoeff_taylorMap f (φ g)) fun i => hy.taylorMap_coord f i) g

end Comp

section Adjoin

variable {P : Type*} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] {w : Valuation P ℝ≥0}
  (hsc : IsSphericallyComplete w) {K' : Subfield P} {H : IntermediateField K' P} {j : ℕ}
  {u : Fin j → K'} (hu : IsOrthonormalPBasis p (w.comap K'.subtype) u)
  (hH : IsOrthonormalPBasis p (w.comap H.val.toRingHom) (algebraMap K' H ∘ u))

/-- The Taylor map of `H` extends the Taylor map of `K'`. -/
theorem taylorMap_algebraMap (x : K') :
    hH.isRingPBasis.taylorMap H.val.toRingHom (algebraMap K' H x) =
      hu.isRingPBasis.taylorMap K'.subtype x :=
  hu.isRingPBasis.taylorMap_comp (algebraMap K' H) hH.isRingPBasis H.val.toRingHom x

include hu in
private theorem isUnitBounded_taylorMap_subfield (x : K') :
    IsUnitBounded w (hu.isRingPBasis.taylorMap K'.subtype x) :=
  isUnitBounded_of_le (hu.isRingPBasis.valuation_coeff_taylorMap_le K'.subtype hu x)

/-- The values `T'(x)(b)` at a point `b` of a closed intermediate field `H` in the open unit
polydisc, as a ring map `K' → H`. -/
def taylorEvalAt (hHc : IsValuedClosed w (H : Set P)) {b : Fin j → H}
    (hb : InOpenUnitPolydisc w fun i => (b i : P)) : K' →+* H :=
  (valueRingHom hsc _ (isUnitBounded_taylorMap_subfield hu) hb).codRestrict H fun x => by
    refine valueAt_mem hsc (S := H.toSubalgebra.toSubring) hHc (fun e => ?_)
      (isUnitBounded_taylorMap_subfield hu x) (fun i => (b i).2) hb
    rw [IsRingPBasis.coeff_taylorMap]
    exact H.algebraMap_mem _

theorem coe_taylorEvalAt (hHc : IsValuedClosed w (H : Set P)) {b : Fin j → H}
    (hb : InOpenUnitPolydisc w fun i => (b i : P)) (x : K') :
    (taylorEvalAt hsc hu hHc hb x : P) =
      valueAt w (fun i => (b i : P)) (hu.isRingPBasis.taylorMap K'.subtype x) :=
  rfl

/-- **Taylor maps compose along a displacement.** Let `u` be an orthonormal `p`-basis of `K'` and
of a closed intermediate field `H`. For a point `b` of `H` and a point `y` of `P`, both in the
open unit polydisc, and `x ∈ K'`, the Taylor map of `K'` has at `y + T_H(b)(y)` the value of
`T_H(T'(x)(b))` at `y`. -/
theorem hasValueAt_taylorMap_add (hHc : IsValuedClosed w (H : Set P)) {b : Fin j → H}
    (hb : InOpenUnitPolydisc w fun i => (b i : P)) {y : Fin j → P}
    (hy : InOpenUnitPolydisc w y) (x : K') :
    HasValueAt w (fun i => y i + valueAt w y (hH.isRingPBasis.taylorMap H.val.toRingHom (b i)))
      (hu.isRingPBasis.taylorMap K'.subtype x)
      (valueAt w y (hH.isRingPBasis.taylorMap H.val.toRingHom (taylorEvalAt hsc hu hHc hb x))) := by
  have hTH : ∀ h, IsUnitBounded w (hH.isRingPBasis.taylorMap H.val.toRingHom h) := fun h =>
    isUnitBounded_of_le (hH.isRingPBasis.valuation_coeff_taylorMap_le _ hH h)
  let φ := taylorEvalAt hsc hu hHc hb
  let ψ := valueRingHom hsc _ hTH hy
  let r : ℝ≥0 := max (Finset.univ.sup fun i => w (b i : P)) (Finset.univ.sup fun i => w (y i))
  have hr : r < 1 := max_lt ((Finset.sup_lt_iff (by simp)).2 fun i _ => hb i)
    ((Finset.sup_lt_iff (by simp)).2 fun i _ => hy i)
  have hbr : ∀ i, w (b i : P) ≤ r := fun i =>
    (Finset.le_sup (f := fun i => w (b i : P)) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hyr : ∀ i, w (y i) ≤ r := fun i =>
    (Finset.le_sup (f := fun i => w (y i)) (Finset.mem_univ i)).trans (le_max_right _ _)
  -- `φ` and `ψ` are `r`-close to the inclusions.
  have hφ : ∀ g : K', w ((φ g : P) - g) ≤ r * w g := fun g =>
    hu.isRingPBasis.valuation_sub_le_of_hasValueAt K'.subtype hu hr.le hbr
      (hasValueAt_valueRingHom hsc _ (isUnitBounded_taylorMap_subfield hu) hb g)
  have hψ : ∀ h : H, w (ψ h - h) ≤ r * w h := fun h =>
    hH.isRingPBasis.valuation_sub_le_of_hasValueAt H.val.toRingHom hH hr.le hyr
      (hasValueAt_valueRingHom hsc _ hTH hy h)
  have hφle : ∀ g : K', w (φ g : P) ≤ w g := fun g => by
    have h := (w.map_add ((φ g : P) - g) g).trans
      (max_le ((hφ g).trans (mul_le_of_le_one_left zero_le hr.le)) le_rfl)
    rwa [sub_add_cancel] at h
  have hf' : ∀ g : K', w ((ψ.comp φ) g - g) ≤ r * w g := fun g => by
    have h : (ψ.comp φ) g - g = (ψ (φ g) - (φ g : P)) + ((φ g : P) - g) := by
      rw [RingHom.comp_apply]
      ring
    rw [h]
    exact (w.map_add _ _).trans (max_le ((hψ (φ g)).trans
      (mul_le_mul_of_nonneg_left (hφle g) zero_le)) (hφ g))
  have h := hu.hasValueAt_taylorMap_of_close hsc (ψ.comp φ) hr hf' x
  -- The displacement is `y + T_H(b)(y)`.
  have hval : ∀ (z : Fin j → P) (c : P) (i : Fin j), valueAt w z (C c + X i) = c + z i :=
    fun z c i => ((hasValueAt_C z c).add (hasValueAt_X z i)).valueAt_eq
  have hφu : ∀ i, φ (u i) = algebraMap K' H (u i) + b i := fun i => Subtype.ext <| by
    show valueAt w (fun i => (b i : P)) (hu.isRingPBasis.taylorMap K'.subtype (u i)) = _
    rw [IsRingPBasis.taylorMap_coord, hval]
    rfl
  have hψu : ∀ i, ψ (algebraMap K' H (u i)) = u i + y i := fun i => by
    show valueAt w y (hH.isRingPBasis.taylorMap H.val.toRingHom ((algebraMap K' H ∘ u) i)) = _
    rw [IsRingPBasis.taylorMap_coord, hval]
    rfl
  have hd : (fun i => (ψ.comp φ) (u i) - u i) =
      fun i => y i + valueAt w y (hH.isRingPBasis.taylorMap H.val.toRingHom (b i)) :=
    funext fun i => by
      rw [RingHom.comp_apply, hφu, map_add, hψu]
      show (u i : P) + y i + valueAt w y (hH.isRingPBasis.taylorMap H.val.toRingHom (b i)) -
        u i = _
      ring
  rw [hd] at h
  exact h

end Adjoin

end Singularity
