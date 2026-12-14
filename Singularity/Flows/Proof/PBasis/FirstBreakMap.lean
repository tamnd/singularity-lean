/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.SupValue
import Singularity.Flows.Proof.PBasis.FirstBreak
import Singularity.Flows.Proof.PBasis.TaylorAdjoin

/-!
# The deck map of a point of the fibre through the origin

This file is part (v) of the first-break lemma M2 of item F25 of the plan for Statement F (issue
#1434). For a point `b` of the open unit polydisc with coordinates in a closed intermediate field
`H` on which the orthonormal `p`-basis `u` of `K'` stays orthonormal, the series `δ = X + T_H(b)`,
built from the Taylor map `T_H` of `H`, is an automorphism of the closed unit polydisc that moves
`0` to `b`. It fixes the Taylor series of every element of `K'` that evaluation at `b` fixes. For
`H = K'(b)` with `b` on the fibre of the base map `β` of level data through `0`, this gives
`β ∘ δ = β`.

## Main definitions

* `Singularity.deckOfPoint`: the family `X_m + T_H(b_m)` for a point `b` of `H`.

## Main results

* `Singularity.isUnitPolydiscAutomorphism_deckOfPoint`,
  `Singularity.displacementNorm_deckOfPoint_le`, `Singularity.valueAt_deckOfPoint_zero` and
  `Singularity.hasValueAt_deckOfPoint`: `δ` is an automorphism with displacement at most `|b|`
  and `δ(0) = b`.
* `Singularity.comp_deckOfPoint` and `Singularity.Model.LevelData.comp_deckOfPoint_β`: `δ` fixes
  the Taylor series of every element fixed by evaluation at `b`, in particular each `β_m`.

## Proof

The linear part of `δ` is `1 + A` with `|A| < 1`, of determinant of absolute value `1`. The value
of `T'(g)` at `δ(y)` is the value at `y` of `T_H(T'(g)(b))` (`hasValueAt_taylorMap_add`), and
`T'(g)(b) = g` by hypothesis, so `T'(g) ∘ δ` and `T'(g)` agree on the open polydisc and are equal
by `eq_zero_of_forall_hasValueAt`. For `g = η t_m` the hypothesis holds because `b` is on the fibre
of `β` through `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
NOTICE.md.
-/

open MvPowerSeries NNReal Singularity.Polydisc

universe u

noncomputable section

namespace Singularity

section Deck

variable {P : Type*} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] {w : Valuation P ℝ≥0}
  {K' : Subfield P} {H : IntermediateField K' P} {j : ℕ}
  {u : Fin j → K'} (hu : IsOrthonormalPBasis p (w.comap K'.subtype) u)
  (hH : IsOrthonormalPBasis p (w.comap H.val.toRingHom) (algebraMap K' H ∘ u))

/-- The deck map of a point `b` of `H`: the family `X_m + T_H(b_m)`. -/
def deckOfPoint (b : Fin j → H) : Fin j → MvPowerSeries (Fin j) P :=
  fun m => X m + hH.isRingPBasis.taylorMap H.val.toRingHom (b m)

/-- At the origin of `H` the deck map is the identity family. -/
example : deckOfPoint hH 0 = fun m => X m := by
  funext m
  simp [deckOfPoint]

/-- The deck map of a point of the open unit polydisc is a unit polydisc automorphism. -/
theorem isUnitPolydiscAutomorphism_deckOfPoint {b : Fin j → H}
    (hb : InOpenUnitPolydisc w fun m => (b m : P)) :
    IsUnitPolydiscAutomorphism w (deckOfPoint hH b) := by
  have hT := fun m => hH.isRingPBasis.valuation_coeff_taylorMap_le H.val.toRingHom hH (b m)
  set M := Matrix.of fun m l =>
    coeff (Finsupp.single l 1) (hH.isRingPBasis.taylorMap H.val.toRingHom (b m)) with hM
  have hA : Matrix.of (fun m l => coeff (Finsupp.single l 1) (deckOfPoint hH b m)) = 1 + M := by
    ext m l
    rcases eq_or_ne m l with rfl | h
    · simp [hM, deckOfPoint, coeff_index_single_X]
    · simp [hM, deckOfPoint, coeff_index_single_X, h, h.symm]
  refine ⟨fun m e => ?_, fun m => ?_, ?_⟩
  · simp only [deckOfPoint]
    rw [map_add]
    refine (w.map_add _ _).trans (max_le ?_ ((hT m e).trans (hb m).le))
    rw [coeff_X]
    split_ifs <;> simp
  · simp only [deckOfPoint]
    rw [map_add, constantCoeff_X, zero_add, IsRingPBasis.constantCoeff_taylorMap]
    exact hb m
  · set κ := Finset.univ.sup fun m => w (b m : P)
    have hκ : κ < 1 := (Finset.sup_lt_iff (by simp)).2 fun m _ => hb m
    have hd := Model.valuation_det_add_sub_det_le (w := w) 1 M (fun _ => 1) hκ.le
      (fun i l => by rw [Matrix.one_apply]; split_ifs <;> simp)
      fun i l => (hT i _).trans ((Finset.le_sup (f := fun m => w (b m : P))
        (Finset.mem_univ i)).trans (mul_one κ).ge)
    rw [Matrix.det_one, Finset.prod_const_one, mul_one] at hd
    have h := w.map_add_eq_of_lt_left (x := 1) (y := (1 + M).det - 1)
      (by rw [map_one]; exact hd.trans_lt hκ)
    rw [hA]
    simpa using h

/-- The deck map of `b` moves points by at most a bound for the coordinates of `b`. -/
theorem displacementNorm_deckOfPoint_le {b : Fin j → H} {r : ℝ≥0} (hr : ∀ m, w (b m : P) ≤ r) :
    displacementNorm w (deckOfPoint hH b) ≤ r :=
  Real.iSup_le (fun m => unitNorm_le_of_forall_le r.2 fun e => by
    simp only [deckOfPoint, add_sub_cancel_left]
    exact_mod_cast (hH.isRingPBasis.valuation_coeff_taylorMap_le _ hH (b m) e).trans (hr m)) r.2

/-- The deck map of `b` sends `0` to `b`. -/
theorem valueAt_deckOfPoint_zero (b : Fin j → H) (m : Fin j) :
    valueAt w 0 (deckOfPoint hH b m) = b m := by
  simp only [deckOfPoint]
  rw [(hasValueAt_zero _).valueAt_eq, map_add, constantCoeff_X, zero_add,
    IsRingPBasis.constantCoeff_taylorMap]
  rfl

/-- The value of the deck map of `b` at `y` is `y + T_H(b)(y)`. -/
theorem hasValueAt_deckOfPoint (hsc : IsSphericallyComplete w) (b : Fin j → H) {y : Fin j → P}
    (hy : InOpenUnitPolydisc w y) (m : Fin j) :
    HasValueAt w y (deckOfPoint hH b m)
      (y m + valueAt w y (hH.isRingPBasis.taylorMap H.val.toRingHom (b m))) :=
  (hasValueAt_X y m).add
    (hasValueAt_valueAt hsc (hH.isRingPBasis.valuation_coeff_taylorMap_le _ hH (b m)) hy)

/-- **The deck map fixes Taylor series.** If evaluation of `T'` at `b` fixes `g ∈ K'`, then the
deck map of `b` fixes the Taylor series `T'(g)`: `T'(g) ∘ δ = T'(g)`. -/
theorem comp_deckOfPoint {k : Type*} [Field k] [Algebra k P] (hP : IsLargeValuedField k w)
    (hHc : IsValuedClosed w (H : Set P)) {b : Fin j → H}
    (hb : InOpenUnitPolydisc w fun m => (b m : P)) {g : K'}
    (hg : taylorEvalAt hP.isSphericallyComplete hu hHc hb g = algebraMap K' H g) :
    comp w (deckOfPoint hH b) (hu.isRingPBasis.taylorMap K'.subtype g) =
      hu.isRingPBasis.taylorMap K'.subtype g := by
  have hsc := hP.isSphericallyComplete
  have hδ := isUnitPolydiscAutomorphism_deckOfPoint hH hb
  have hT := hu.isRingPBasis.valuation_coeff_taylorMap_le K'.subtype hu g
  have hc := valuation_coeff_comp_le hδ.1 hT
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_hasValueAt hP (isUnitBounded_of_le (C := w (g : P)) fun e => ?_)
    fun y hy => ?_
  · rw [map_sub]
    exact (w.map_sub _ _).trans (max_le (hc e) (hT e))
  · have key : valueAt w y (comp w (deckOfPoint hH b) (hu.isRingPBasis.taylorMap K'.subtype g)) =
        valueAt w y (hu.isRingPBasis.taylorMap K'.subtype g) := by
      rw [valueAt_comp hsc hδ.1 hδ.2.1 (isUnitBounded_of_le hT) hy,
        funext fun m => (hasValueAt_deckOfPoint hH hsc b hy m).valueAt_eq,
        (hasValueAt_taylorMap_add hsc hu hH hHc hb hy g).valueAt_eq, hg, taylorMap_algebraMap hu hH]
    simpa [sub_eq_add_neg, key] using
      (hasValueAt_valueAt hsc hc hy).add ((hasValueAt_valueAt hsc hT hy).C_mul (-1))

end Deck

namespace Model

open Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} [Fact p.Prime] [CharP P p] (Y : LevelData p w η t j hj κ)
  {b : Fin j → P}

/-- **The deck map of a fibre point fixes `β`.** -/
theorem LevelData.comp_deckOfPoint_β (hJ : HasConstantNorm w (jacobian Y.β))
    (hb : InOpenUnitPolydisc w b) (hfib : ∀ m, valueAt w b (Y.β m) = valueAt w 0 (Y.β m))
    {m₀ : Fin j} (hm₀ : ∀ m, w (b m) ≤ w (b m₀)) (hb₀ : b m₀ ≠ 0)
    (hmin : ∀ y : Fin j → P, InOpenUnitPolydisc w y → y ≠ 0 →
      (∀ m, valueAt w y (Y.β m) = valueAt w 0 (Y.β m)) → ∃ m, w (b m₀) ≤ w (y m)) (m : Fin j) :
    comp w (deckOfPoint (Y.isOrthonormalPBasis_adjoin_fibre hJ hb hfib hm₀ hb₀ hmin)
      fun i => ⟨b i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩) (Y.β m) = Y.β m := by
  have hm := Y.map_t_mem_K' m
  rw [Y.β_eq m hm, Y.tay'_eq_taylorMap]
  refine comp_deckOfPoint Y.T.isOrthonormalPBasis_u _ Y.T.isLarge (Y.adjoin_fibre hJ hb hfib).2.2
    hb (Subtype.ext ?_)
  rw [coe_taylorEvalAt, ← Y.tay'_eq_taylorMap, ← Y.β_eq m hm]
  refine (hfib m).trans ?_
  rw [(hasValueAt_zero _).valueAt_eq, Y.β_eq m hm, Y.constantCoeff_tay']
  rfl

end Model

end Singularity
