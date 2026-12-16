/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.HenselMapTest
import Singularity.Charts.Tower.LiftAction
import Singularity.Charts.Letter.Lipschitz.Action

/-!
# Inverse lifts compose to the identity

Let `T` lift a point action `ℓ` from `C` to `C'` along `ν`, and `Ti` lift an inverse action `ℓi`
from `C₀` to `C` along `ν₀`, with `ν₀ = r ν` for `r` in `chartSub K C'`. Let `Q` be an admissible
point of `chartSub K C'[X₁, …, X_e]` that sends `X_i` to `Q ν · s_i`. Then `Ti` at the point that
is `T Q` on `chartSub K C` and sends `X_i` to `T Q ν₀ · s_i` is `Q` on `chartSub K C₀`. This is
the identity `ℓi.act (ℓ.act P s) s = P` carried to the charts.

## Main results

* `Tower.IsActionLift.apply_inverse`: inverse lifts compose to the identity.

## Proof outline

With `y` the unit factor of `T` at the monomial `ν₀`, the parameter `T Q ν₀ · s_i` is
`Q r · y Q · Q X_i`. Read with this parameter, `Q ↦ (T Q, Q r · y Q · Q X)` is a Henselian family
(`IsActionLift.isHenselFamily` and `IsHenselFamily.eval₂Hom`) whose residue map kills the small
constants of `chartSub K C[X]`, so the left side is Henselian in `Q`. At a test point of `C'` the
clauses `act` of the two lifts make the left side `ℓi.act (ℓ.act P s) s = P` on `chartSub K C₀`,
and the identity principle `eq_of_forall_isPt` concludes.

This is part of item B4.5a of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Tower.IsActionLift

open HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {ℓ ℓi : Letter.HenselianPointAction K e}
  {C₀ C C' : Chart k κ} {ν₀ : chartSub K C} {ν : chartSub K C'}
  {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
    chartSub K C →+* HahnSeries ℝ κ}
  {Ti : (MvPolynomial (Fin e) (chartSub K C) →+* HahnSeries ℝ κ) →
    chartSub K C₀ →+* HahnSeries ℝ κ}

/-- A Henselian family stays one for a smaller ideal of the target. -/
private theorem isHenselFamily_of_le {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
    {J J' : Ideal B} {F : (A →+* HahnSeries ℝ κ) → (B →+* HahnSeries ℝ κ)}
    {τ : B →+* A ⧸ I} (h : IsHenselFamily I J F τ) (hJ : J' ≤ J) : IsHenselFamily I J' F τ :=
  ⟨h.1, fun b hb => h.2 b (hJ hb)⟩

/-- **Inverse lifts compose to the identity.** Let `T` lift `ℓ` from `C` to `C'` along `ν` and
`Ti` lift `ℓi` from `C₀` to `C` along `ν₀`, with `ℓi` inverse to `ℓ`, `C'` regular, `K` with a
Gauss tuple of radius `1`, and `ν₀ = r ν` for `r` in `chartSub K C'`. At an admissible point `Q`
of `chartSub K C'[X]` with `Q X_i = Q ν · s_i`, `Ti` at the point that is `T Q` on
`chartSub K C` and sends `X_i` to `T Q ν₀ · s_i` is `Q` on `chartSub K C₀`. -/
theorem apply_inverse (hC' : IsRegularLocalChart K C') {s₀ : Fin e → HahnSeries ℝ κ}
    (hs₀ : IsGaussTuple K s₀ 1) (h : IsActionLift K ℓ C C' ν T)
    (hi : IsActionLift K ℓi C₀ C ν₀ Ti) (hinv : Letter.IsInverseAction ℓ ℓi)
    {r : chartSub K C'} (hr : (ν₀ : K) = (r : K) * (ν : K)) (f : chartSub K C₀)
    {Q : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hQ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) Q) {s : Fin e → HahnSeries ℝ κ}
    (hs : ∀ i, Q (X i) = Q (MvPolynomial.C ν) * s i) :
    Ti (extendPt (T Q) fun i => T Q ν₀ * s i) f =
      Q (MvPolynomial.C (chartSubIncl K (hi.ring_le.trans h.ring_le) f)) := by
  obtain ⟨y, hy, hTy⟩ := h.unit ν₀ hi.mono
  let y' : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → Fin e → HahnSeries ℝ κ :=
    fun Q i => Q (MvPolynomial.C r) * y Q * Q (X i)
  have hpar : ∀ Q, IsAdmissiblePoint (ballCIdeal (chartSub K C') e) Q →
      ∀ s : Fin e → HahnSeries ℝ κ, (∀ i, Q (X i) = Q (MvPolynomial.C ν) * s i) →
        (fun i => T Q ν₀ * s i) = y' Q := by
    intro Q hQ s hs
    funext i
    have hC : Q (MvPolynomial.C (chartSubIncl K h.dom.ring_le ν₀)) =
        Q (MvPolynomial.C r) * Q (MvPolynomial.C ν) := by
      rw [← map_mul, ← map_mul]
      exact congrArg (fun x => Q (MvPolynomial.C x)) (Subtype.ext hr)
    simp only [y', hTy Q hQ, hC, hs i]
    ring
  have hy' : ∀ i, IsHenselFun (ballCIdeal (chartSub K C') e) (fun Q => y' Q i)
      (MvPolynomial.C r * 1 * X i) :=
    fun i => IsHenselFun.mul (IsHenselFun.mul (isHenselFun_apply (MvPolynomial.C r)) hy)
      (isHenselFun_apply (X i))
  have hfam := isHenselFamily_of_le
    (h.isHenselFamily.eval₂Hom y' (fun i => MvPolynomial.C r * 1 * X i) hy')
    (J' := ballCIdeal (chartSub K C) e) (by
      rw [ballCIdeal, Ideal.span_le]
      rintro _ ⟨c, hc, rfl⟩
      exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2
        (C_mem_ballCIdeal hc))))
  have hF := hfam.isHenselFun (hi.hens f)
    (a := MvPolynomial.C (chartSubIncl K (hi.ring_le.trans h.ring_le) f)) (by
      rw [eval₂Hom_C]
      rfl)
  rw [hpar Q hQ s hs]
  refine eq_of_forall_isPt hC'
    (fun h0 => IsMonomial.ne_zero hC'.z_ne_zero h.mono (by rw [h0, IntermediateField.coe_zero]))
    hs₀ hF
    (isHenselFun_apply _) (fun P t hP ht => ?_) hQ
  have hQ₀ := isAdmissiblePoint_extendPt hC' (ν := ν) hP ht
  have hT : T (extendPt (restrictPt P C') fun i => P (ν : K) * t i) =
      restrictPt (ℓ.act P t) C :=
    RingHom.ext fun x => h.act P t hP ht x
  rw [← hpar _ hQ₀ t (fun i => by simp [extendPt]), hT]
  change Ti (extendPt (restrictPt (ℓ.act P t) C) fun i => ℓ.act P t (ν₀ : K) * t i) f = _
  rw [hi.act _ t (ℓ.isPt_act hP ht) ht f, (hinv P t hP ht).1]
  simp [extendPt]

end Singularity.Charts.Tower.IsActionLift
