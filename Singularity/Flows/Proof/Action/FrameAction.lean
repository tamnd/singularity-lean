/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ResidueEval
import Singularity.Flows.Proof.Wound.CurveSubst

/-!
# The lift of an additive curve to the closure of `K'[η(K)]`

This file is part of item F41 of the plan for the proof of Statement F (issue #1434). Let `F` be an orthonormal flag frame of a tangent setting `T`, with vectors `x_a`, and let `δ` be a lower unitriangular curve over `κ'[t]`, for `κ'` the residue field of `K'`, that is additive and stabilizes the reduced relations of `F`. The curve gives an action of the additive group on the reduction of the closure `A` of `K'[η(K)]`, and this file lifts it to a family of maps `D_m : A → A` (`Singularity.Hull.OrthonormalFlagFrame.liftOfAdditiveCurve`).

The substitution `X_a ↦ ∑_l δ_{al}(t) X_l` (`Singularity.Wound.curveSubst`, in `Wound/CurveSubst.lean`) is a ring map `κ'[X] → κ'[X][t]`, and its coefficient of `t ^ m` is the Hasse map `D̄_m`. Stabilization makes the `D̄_m` preserve the reduction ideal of the frame, additivity gives the iteration rule `D̄_l D̄_m = C(l + m, l) D̄_(l + m)`, and `δ(0) = 1` gives `D̄_0 = 1`. The residue evaluation `κ'[X] → κ_P`, `X_a ↦ res(x_a)` (`Singularity.Hull.OrthonormalFlagFrame.resEval`, in `Action/ResidueEval.lean`), has kernel the reduction ideal and maps onto the residues of the unit ball of `A`. For `y` in the unit ball of `A` and `m > 0` the lift `D_m y` is the value at the vectors of the frame of a lift of `D̄_m` of a fixed residue preimage of `y`. So `D_m` lifts `D̄_m` on residues, and the lift satisfies the axioms of a lift of an action of the additive group (`Singularity.Arc.IsLiftOfGaAction`).

## Main definitions

* `Singularity.Hull.OrthonormalFlagFrame.liftOfAdditiveCurve F δ`: the lift `D` of the curve `δ`.

## Main results

* `Singularity.Hull.OrthonormalFlagFrame.liftOfAdditiveCurve_flagVec`: the residue formula `D_m(x_a) ≡ ∑_l δ_{al,m} x_l`.
* `Singularity.Hull.OrthonormalFlagFrame.isLiftOfGaAction_liftOfAdditiveCurve`: the lift of a nonconstant additive curve that stabilizes the reduced relations is a lift of an action of the additive group.
* `Singularity.Hull.OrthonormalFlagFrame.exists_isLiftOfGaAction_of_isAdditiveCurve`: such a curve gives a lift of an action of the additive group with the residue formula.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u
namespace Singularity

namespace Hull

namespace OrthonormalFlagFrame

open Wound LargeField

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

/-- **The lift of an additive curve.** For a curve `δ` over `κ'[t]`, `D_0` is the identity, and
for `m > 0` and `y` in the unit ball of the closure `A` of `K'[η(K)]`, `D_m y` is the value at the
vectors of the frame of a lift of `D̄_m Gb`, for a fixed residue preimage `Gb ∈ κ'[X]` of `y`.
Outside the unit ball `D_m` is `0` for `m > 0`. -/
noncomputable def liftOfAdditiveCurve (F : OrthonormalFlagFrame T)
    (δ : Matrix (Fin F.M) (Fin F.M) (Polynomial (LargeField.ResidueField (w.comap T.K'.subtype)))) :
    ℕ → T.adjoinClosureSubring → T.adjoinClosureSubring := fun m y =>
  if m = 0 then y else
    if hy : w (y : P) ≤ 1 then
      ⟨F.evalVec (liftPoly _ ((curveSubst δ (F.exists_resEval_eq y.2 hy).choose).coeff m)),
        F.evalVec_mem_adjoinClosureSubring _⟩
    else 0

section Lift

variable {F : OrthonormalFlagFrame T}
  {δ : Matrix (Fin F.M) (Fin F.M) (Polynomial (LargeField.ResidueField (w.comap T.K'.subtype)))}

/-- `D_0` is the identity. -/
@[simp]
theorem liftOfAdditiveCurve_zero (y : T.adjoinClosureSubring) :
    F.liftOfAdditiveCurve δ 0 y = y :=
  ite_eq_left rfl

theorem coe_liftOfAdditiveCurve_of_ne_zero {m : ℕ} (hm : m ≠ 0) {y : T.adjoinClosureSubring}
    (hy : w (y : P) ≤ 1) :
    (F.liftOfAdditiveCurve δ m y : P) =
      F.evalVec (liftPoly _ ((curveSubst δ (F.exists_resEval_eq y.2 hy).choose).coeff m)) := by
  simp [liftOfAdditiveCurve, hm, hy]

/-- `D_m` preserves the unit ball. -/
theorem valuation_liftOfAdditiveCurve_le_one {y : T.adjoinClosureSubring} (hy : w (y : P) ≤ 1)
    (m : ℕ) : w (F.liftOfAdditiveCurve δ m y : P) ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [liftOfAdditiveCurve_zero]
    exact hy
  · rw [coe_liftOfAdditiveCurve_of_ne_zero hm hy]
    exact F.valuation_evalVec_le_one _

/-- For `m > 0`, the residue of `D_m y` is the residue evaluation of `D̄_m Gb` for every residue
preimage `Gb` of `y`, since `D̄_m` preserves the reduction ideal. -/
theorem res_liftOfAdditiveCurve_of_ne_zero (hs : Stabilizes Polynomial.C F.reducedRelations δ)
    {m : ℕ} (hm : m ≠ 0) {y : T.adjoinClosureSubring} (hy : w (y : P) ≤ 1)
    {Gb : MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))}
    (hGb : F.resEval Gb = res w y) :
    res w (F.liftOfAdditiveCurve δ m y : P) = F.resEval ((curveSubst δ Gb).coeff m) := by
  rw [coe_liftOfAdditiveCurve_of_ne_zero hm hy, ← resEval_apply, ← sub_eq_zero,
    ← map_sub F.resEval, ← Polynomial.coeff_sub, ← map_sub (curveSubst δ), resEval_eq_zero_iff]
  refine hs.coeff_curveSubst_mem rfl (resEval_eq_zero_iff.1 ?_) m
  rw [map_sub, (F.exists_resEval_eq y.2 hy).choose_spec, hGb, sub_self]

/-- For a curve through `1`, the residue of `D_m y` is the residue evaluation of `D̄_m Gb` for every
residue preimage `Gb` of `y`. -/
theorem res_liftOfAdditiveCurve (hδ0 : δ.map Polynomial.constantCoeff = 1)
    (hs : Stabilizes Polynomial.C F.reducedRelations δ) {y : T.adjoinClosureSubring}
    (hy : w (y : P) ≤ 1)
    {Gb : MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))}
    (hGb : F.resEval Gb = res w y) (m : ℕ) :
    res w (F.liftOfAdditiveCurve δ m y : P) = F.resEval ((curveSubst δ Gb).coeff m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [liftOfAdditiveCurve_zero, coeff_zero_curveSubst hδ0, hGb]
  · exact res_liftOfAdditiveCurve_of_ne_zero hs hm hy hGb

/-- **The residue formula.** For `m > 0`, `D_m(x_a) ≡ ∑_l c_l x_l` modulo the open unit ball, for
lifts `c_l` to the valuation ring of `K'` of the coefficients `δ_{al,m}` of `t ^ m`. -/
theorem liftOfAdditiveCurve_flagVec (hs : Stabilizes Polynomial.C F.reducedRelations δ) {m : ℕ}
    (hm : 0 < m) (a : Fin F.M) (c : Fin F.M → (w.comap T.K'.subtype).valuationSubring)
    (hc : ∀ l, IsLocalRing.residue _ (c l) = (δ a l).coeff m) :
    w ((F.liftOfAdditiveCurve δ m ⟨flagVec F.A η F.h a, T.flagVec_mem_adjoinClosureSubring F a⟩ :
      P) - ∑ l, ((c l : T.K') : P) * flagVec F.A η F.h l) < 1 := by
  have hx1 := F.valuation_le_one a
  have hsum : F.evalVec (∑ l, C (c l) * X l) = ∑ l, ((c l : T.K') : P) * flagVec F.A η F.h l := by
    rw [evalVec, eval₂_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X]
    rfl
  refine (res_eq_res_iff (valuation_liftOfAdditiveCurve_le_one hx1 m) ?_).1 ?_
  · rw [← hsum]
    exact F.valuation_evalVec_le_one _
  · rw [res_liftOfAdditiveCurve_of_ne_zero hs hm.ne' hx1 (F.resEval_X a), ← hsum, ← resEval_map,
      coeff_curveSubst_X]
    simp [hc]

/-- **The lift respects the open unit ball**: if `|y| < 1` then `|D_m y| < 1`, since `D̄_m`
preserves the reduction ideal. -/
theorem liftOfAdditiveCurve_mem_reduction (hs : Stabilizes Polynomial.C F.reducedRelations δ)
    {y : T.adjoinClosureSubring} (hy : w (y : P) < 1) (m : ℕ) :
    w (F.liftOfAdditiveCurve δ m y : P) < 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rwa [liftOfAdditiveCurve_zero]
  obtain ⟨Gb, hGb⟩ := F.exists_resEval_eq y.2 hy.le
  have hGb0 : Gb ∈ F.reductionIdeal := by
    rw [← resEval_eq_zero_iff, hGb, res_eq_zero_iff hy.le]
    exact hy
  rw [← res_eq_zero_iff (valuation_liftOfAdditiveCurve_le_one hy.le m),
    res_liftOfAdditiveCurve_of_ne_zero hs hm hy.le hGb, resEval_eq_zero_iff]
  exact hs.coeff_curveSubst_mem rfl hGb0 m

/-- **The lift of a nonconstant additive curve is a lift of an action of the additive group.** For
a lower unitriangular additive curve `δ ≠ 1` over `κ'[t]` that stabilizes the reduced relations of
the frame, the maps `D_m` satisfy the axioms of `Singularity.Arc.IsLiftOfGaAction`. On residues
each axiom is an identity of the Hasse maps `D̄_m`: they are additive, satisfy the Leibniz rule,
the iteration rule and `D̄_0 = 1`, kill the constants for `m > 0`, and vanish for `m` beyond the
degree of `δ`. A nonzero coefficient `δ_{al,m}` with `m > 0` gives `|D_m(x_a)| = 1` by the residue
formula and the orthonormality of the vectors. -/
theorem isLiftOfGaAction_liftOfAdditiveCurve (hδ : IsLowerUnitriangular δ)
    (hs : Stabilizes Polynomial.C F.reducedRelations δ) (hadd : IsAdditiveCurve δ) (hne : δ ≠ 1) :
    Arc.IsLiftOfGaAction w T.K' T.adjoinClosureSubring (F.liftOfAdditiveCurve δ) := by
  have hδ0 := hadd.map_constantCoeff_eq_one hδ
  have hle : ∀ m (y : T.adjoinClosureSubring), w (y : P) ≤ 1 →
      w (F.liftOfAdditiveCurve δ m y : P) ≤ 1 := fun m _ hy =>
    valuation_liftOfAdditiveCurve_le_one hy m
  have hres := fun {y : T.adjoinClosureSubring} (hy : w (y : P) ≤ 1) {Gb} hGb m =>
    res_liftOfAdditiveCurve (F := F) hδ0 hs (y := y) hy (Gb := Gb) hGb m
  refine ⟨fun m y hy => ⟨hle m y hy, fun hy' => liftOfAdditiveCurve_mem_reduction hs hy' m⟩,
    liftOfAdditiveCurve_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the coefficients of `D̄_m Gb` vanish beyond its degree
    intro y hy
    obtain ⟨Gb, hGb⟩ := F.exists_resEval_eq y.2 hy
    refine ⟨(curveSubst δ Gb).natDegree, fun m hm => ?_⟩
    rw [← res_eq_zero_iff (hle m y hy), hres hy hGb m,
      Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]
  · -- additivity
    intro m x y hx hy
    obtain ⟨Gx, hGx⟩ := F.exists_resEval_eq x.2 hx
    obtain ⟨Gy, hGy⟩ := F.exists_resEval_eq y.2 hy
    have hxy : w ((x + y : T.adjoinClosureSubring) : P) ≤ 1 := by
      push_cast
      exact (w.map_add _ _).trans (max_le hx hy)
    have hG : F.resEval (Gx + Gy) = res w ((x + y : T.adjoinClosureSubring) : P) := by
      push_cast
      rw [map_add, hGx, hGy, res_add hx hy]
    push_cast
    rw [sub_sub]
    refine (res_eq_res_iff (hle m _ hxy)
      ((w.map_add _ _).trans (max_le (hle m x hx) (hle m y hy)))).1 ?_
    rw [res_add (hle m x hx) (hle m y hy), hres hxy hG, hres hx hGx, hres hy hGy,
      map_add (curveSubst δ), Polynomial.coeff_add, map_add F.resEval]
  · -- the Leibniz rule
    intro m x y hx hy
    obtain ⟨Gx, hGx⟩ := F.exists_resEval_eq x.2 hx
    obtain ⟨Gy, hGy⟩ := F.exists_resEval_eq y.2 hy
    have hxy : w ((x * y : T.adjoinClosureSubring) : P) ≤ 1 := by
      push_cast
      rw [map_mul]
      exact mul_le_one' hx hy
    have hG : F.resEval (Gx * Gy) = res w ((x * y : T.adjoinClosureSubring) : P) := by
      push_cast
      rw [map_mul, hGx, hGy, res_mul hx hy]
    have hterm : ∀ i ∈ Finset.range (m + 1), w ((F.liftOfAdditiveCurve δ i x : P) *
        (F.liftOfAdditiveCurve δ (m - i) y : P)) ≤ 1 := fun i _ => by
      rw [map_mul]
      exact mul_le_one' (hle i x hx) (hle (m - i) y hy)
    push_cast
    refine (res_eq_res_iff (hle m _ hxy) (Valuation.map_sum_le _ hterm)).1 ?_
    rw [res_sum _ hterm, hres hxy hG, map_mul (curveSubst δ), Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum F.resEval]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [map_mul F.resEval, res_mul (hle i x hx) (hle (m - i) y hy), hres hx hGx, hres hy hGy]
  · -- the iteration rule
    intro l m x hx
    obtain ⟨Gx, hGx⟩ := F.exists_resEval_eq x.2 hx
    have hm1 := hle m x hx
    have hGm : F.resEval ((curveSubst δ Gx).coeff m) = res w (F.liftOfAdditiveCurve δ m x : P) :=
      (hres hx hGx m).symm
    push_cast
    have hc1 := Singularity.valuation_natCast_le_one w ((l + m).choose l)
    refine (res_eq_res_iff (hle l _ hm1) ?_).1 ?_
    · rw [map_mul]
      exact mul_le_one' hc1 (hle (l + m) x hx)
    · rw [res_mul hc1 (hle (l + m) x hx), Arc.res_natCast, hres hm1 hGm l,
        hadd.coeff_curveSubst_coeff, map_mul F.resEval, map_natCast F.resEval,
        hres hx hGx (l + m)]
  · -- the constants of `K'`
    intro m x hm hxK hx
    have hG : F.resEval (C (IsLocalRing.residue _
        (⟨⟨x, hxK⟩, (Valuation.mem_valuationSubring_iff _ _).2 hx⟩ :
          (w.comap T.K'.subtype).valuationSubring))) = res w (x : P) :=
      F.resEval_C _
    rw [← res_eq_zero_iff (hle m x hx), hres hx hG m, coeff_curveSubst_C _ _ hm.ne', map_zero]
  · -- a coefficient of positive order of `δ` is nonzero
    obtain ⟨a, l₀, m, hm, hcoef⟩ := exists_coeff_ne_zero_of_ne_one hδ0 hne
    choose c hc using fun l => IsLocalRing.residue_surjective ((δ a l).coeff m)
    have hlt := liftOfAdditiveCurve_flagVec hs (Nat.pos_of_ne_zero hm) a c hc
    have hsum := F.valuation_sum_flagVec_eq_one c ((hc l₀).trans_ne hcoef)
    exact ⟨m, ⟨flagVec F.A η F.h a, T.flagVec_mem_adjoinClosureSubring F a⟩,
      Nat.pos_of_ne_zero hm, F.valuation_le_one a,
      (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq hsum.symm)).trans hsum⟩

/-- **P2b.** A nonconstant lower unitriangular additive curve over `κ'[t]` that stabilizes the
reduced relations of the frame gives a lift of an action of the additive group on the closure of
`K'[η(K)]`, with the residue formula `D_m(x_a) ≡ ∑_l c_l x_l` on the vectors of the frame for
lifts `c_l` of the coefficients `δ_{al,m}`, `m > 0`. -/
theorem exists_isLiftOfGaAction_of_isAdditiveCurve (hδ : IsLowerUnitriangular δ)
    (hs : Stabilizes Polynomial.C F.reducedRelations δ) (hadd : IsAdditiveCurve δ) (hne : δ ≠ 1) :
    ∃ D : ℕ → T.adjoinClosureSubring → T.adjoinClosureSubring,
      Arc.IsLiftOfGaAction w T.K' T.adjoinClosureSubring D ∧
      ∀ m, 0 < m → ∀ (a : Fin F.M) (c : Fin F.M → (w.comap T.K'.subtype).valuationSubring),
        (∀ l, IsLocalRing.residue _ (c l) = (δ a l).coeff m) →
        w ((D m ⟨flagVec F.A η F.h a, T.flagVec_mem_adjoinClosureSubring F a⟩ : P) -
          ∑ l, ((c l : T.K') : P) * flagVec F.A η F.h l) < 1 :=
  ⟨_, isLiftOfGaAction_liftOfAdditiveCurve hδ hs hadd hne,
    fun _ hm a c hc => liftOfAdditiveCurve_flagVec hs hm a c hc⟩

end Lift

end OrthonormalFlagFrame

end Hull

end Singularity
