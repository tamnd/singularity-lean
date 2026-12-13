/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.CompMul
import Singularity.Flows.Proof.Level.DeckPointSup

/-!
# Pulling series back along automorphisms of the closed unit polydisc

This file is step Q5b'1 of Lemma Q of the plan for Statement F (issue #1434). Over a spherically
complete field, an automorphism `τ` of the closed unit polydisc maps the open unit polydisc onto
itself, even when it does not fix the origin, and every series `k` with integral coefficients is
`f ∘ τ` on the open unit polydisc for a series `f` with integral coefficients. Over a large valued
field, two bounded series with the same values on the open unit polydisc are equal, and the values
of the image of a series under an isometric automorphism `g` of the field are the images under
`g` of its values.

## Main results

* `Singularity.Polydisc.valueAt_valueAt_of_subst_eq_X`: if `F(G) = X`, then `F(G(z)) = z` on the
  open unit polydisc.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.exists_valueAt_eq`: an automorphism of the
  closed unit polydisc maps the open unit polydisc onto itself.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.exists_valueAt_valueAt_eq`: every integral
  series is `f ∘ τ` on the open unit polydisc for an integral `f`.
* `Singularity.Polydisc.eq_of_forall_valueAt_eq`: integral series with the same values on the open
  unit polydisc of a large valued field are equal.
* `Singularity.Polydisc.valueAt_map_ringEquiv`: values of images under an isometric automorphism.

## Proof

Let `a = τ(0)` and `τ₀ = τ - a`, an automorphism fixing the origin, with an integral inverse `c₀`
fixing the origin. Then `τ(c₀(y - a)) = y`, and `f = (k ∘ c₀) ∘ (X - a)` has
`f(τ(v)) = k(c₀(τ₀(v))) = k(v)`. Two series with the same values have a difference with the value
`0` everywhere, which vanishes over a large valued field.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- If the families `F` and `G` with integral coefficients and constant terms `0` satisfy
`F(G) = X`, then `F(G(z)) = z` at every point `z` of the open unit polydisc. -/
theorem valueAt_valueAt_of_subst_eq_X {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hsc : IsSphericallyComplete w) {F G : σ → MvPowerSeries σ P}
    (hFi : ∀ m, HasIntegralCoeffs w (F m)) (hGi : ∀ m, HasIntegralCoeffs w (G m))
    (hG0 : ∀ m, constantCoeff (G m) = 0) (hGF : ∀ m, subst G (F m) = X m) {z : σ → P}
    (hz : InOpenUnitPolydisc w z) :
    InOpenUnitPolydisc w (fun m => valueAt w z (G m)) ∧
      ∀ m, valueAt w (fun m => valueAt w z (G m)) (F m) = z m := by
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  have hb : ∀ m, HasValueAt w z (G m) (valueAt w z (G m)) := fun m =>
    (hGi m).hasValueAt_valueAt hsc hz
  have ho : InOpenUnitPolydisc w fun m => valueAt w z (G m) := fun m =>
    (HasValueAt.valuation_le_of_constantCoeff_eq_zero (hGi m) (hG0 m) hr.le hzr (hb m)).trans_lt hr
  refine ⟨ho, fun m => ?_⟩
  have h2 := HasValueAt.subst hsc hGi hG0 (hFi m).isUnitBounded hz hb
    ((hFi m).hasValueAt_valueAt hsc ho)
  rw [hGF m] at h2
  exact h2.unique (hasValueAt_X z m)

/-- The pointwise inverse of an automorphism `τ` of the closed unit polydisc: with `a = τ(0)`,
an integral family `c₀` fixing the origin with `τ(c₀(y - a)) = y` and `c₀(τ(v) - a) = v` on the
open unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.exists_pointInverse (hsc : IsSphericallyComplete w)
    {τ : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ) :
    ∃ c₀ : Fin j → MvPowerSeries (Fin j) P, (∀ m, HasIntegralCoeffs w (c₀ m)) ∧
      (∀ m, constantCoeff (c₀ m) = 0) ∧
      (∀ y : Fin j → P, InOpenUnitPolydisc w (fun m => y m - constantCoeff (τ m)) →
        InOpenUnitPolydisc w (fun m => valueAt w (fun m => y m - constantCoeff (τ m)) (c₀ m)) ∧
        ∀ m, valueAt w (fun m => valueAt w (fun m => y m - constantCoeff (τ m)) (c₀ m)) (τ m) =
          y m) ∧
      ∀ v : Fin j → P, InOpenUnitPolydisc w v →
        InOpenUnitPolydisc w (fun m => valueAt w v (τ m) - constantCoeff (τ m)) ∧
        ∀ m, valueAt w (fun m => valueAt w v (τ m) - constantCoeff (τ m)) (c₀ m) = v m := by
  set τ₀ : Fin j → MvPowerSeries (Fin j) P := fun m => τ m - C (constantCoeff (τ m)) with hτ₀
  have hτ₀a : IsUnitPolydiscAutomorphism w τ₀ := hτ.sub_constantCoeff
  have hτ₀0 : ∀ m, constantCoeff (τ₀ m) = 0 := fun m => by simp [hτ₀]
  obtain ⟨c₀, hci, hc0, hcτ, hτc⟩ := hτ₀a.exists_inverse hτ₀0
  have hτi : ∀ m, HasIntegralCoeffs w (τ m) := hτ.1
  -- the values of `τ₀` are those of `τ` minus `a`
  have hval : ∀ v, InOpenUnitPolydisc w v → ∀ m,
      valueAt w v (τ₀ m) = valueAt w v (τ m) - constantCoeff (τ m) := fun v hv m =>
    (((hτi m).hasValueAt_valueAt hsc hv).sub_C _).valueAt_eq
  refine ⟨c₀, hci, hc0, fun y hy => ?_, fun v hv => ?_⟩
  · obtain ⟨ho, h⟩ := valueAt_valueAt_of_subst_eq_X hsc hτ₀a.1 hci hc0 hcτ hy
    refine ⟨ho, fun m => ?_⟩
    have := h m
    rw [hval _ ho m] at this
    simpa using congrArg (· + constantCoeff (τ m)) this
  · have e : (fun m => valueAt w v (τ m) - constantCoeff (τ m)) = fun m => valueAt w v (τ₀ m) :=
      funext fun m => (hval v hv m).symm
    rw [e]
    exact valueAt_valueAt_of_subst_eq_X hsc hci hτ₀a.1 hτ₀0 hτc hv

/-- **Surjectivity.** Over a spherically complete field, an automorphism of the closed unit
polydisc maps the open unit polydisc onto itself. -/
theorem IsUnitPolydiscAutomorphism.exists_valueAt_eq (hsc : IsSphericallyComplete w)
    {τ : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ) {y : Fin j → P}
    (hy : InOpenUnitPolydisc w y) :
    ∃ v, InOpenUnitPolydisc w v ∧ (fun m => valueAt w v (τ m)) = y := by
  obtain ⟨c₀, -, -, h, -⟩ := hτ.exists_pointInverse hsc
  obtain ⟨ho, he⟩ := h y fun m => (w.map_sub _ _).trans_lt (max_lt (hy m) (hτ.2.1 m))
  exact ⟨_, ho, funext he⟩

/-- **Pulling back.** Over a spherically complete field, for an automorphism `τ` of the closed
unit polydisc and a series `k` with integral coefficients, some series `f` with integral
coefficients has `f(τ(v)) = k(v)` at every point `v` of the open unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.exists_valueAt_valueAt_eq (hsc : IsSphericallyComplete w)
    {τ : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ)
    {k : MvPowerSeries (Fin j) P} (hk : HasIntegralCoeffs w k) :
    ∃ f, HasIntegralCoeffs w f ∧ ∀ v, InOpenUnitPolydisc w v →
      valueAt w (fun m => valueAt w v (τ m)) f = valueAt w v k := by
  obtain ⟨c₀, hci, hc0, -, hinv⟩ := hτ.exists_pointInverse hsc
  -- the translation `T = X - a`
  set T : Fin j → MvPowerSeries (Fin j) P := fun m => X m - C (constantCoeff (τ m)) with hT
  have hTi : ∀ m, HasIntegralCoeffs w (T m) := fun m u => by
    show w (coeff u (X m - C (constantCoeff (τ m)))) ≤ 1
    rw [map_sub]
    refine w.map_sub_le (LineFlows.valuation_coeff_X_le_one w m u) ?_
    rw [coeff_C]
    split_ifs
    · exact (hτ.2.1 m).le
    · rw [map_zero]
      exact zero_le_one
  have hT0 : ∀ m, w (constantCoeff (T m)) < 1 := fun m => by
    simpa [hT] using hτ.2.1 m
  have hK : HasIntegralCoeffs w (subst c₀ k) := fun u =>
    LineFlows.coeff_subst_le w hc0 hci hk u
  refine ⟨comp w T (subst c₀ k), HasIntegralCoeffs.comp hTi hK, fun v hv => ?_⟩
  have hτv : InOpenUnitPolydisc w fun m => valueAt w v (τ m) :=
    inOpenUnitPolydisc_valueAt hsc hτ.1 hτ.2.1 hv
  obtain ⟨ho, he⟩ := hinv v hv
  have hTv : (fun m => valueAt w (fun m => valueAt w v (τ m)) (T m)) =
      fun m => valueAt w v (τ m) - constantCoeff (τ m) :=
    funext fun m => ((hasValueAt_X _ m).sub_C _).valueAt_eq
  rw [valueAt_comp hsc hTi hT0 hK.isUnitBounded hτv, hTv]
  have h1 := HasValueAt.subst hsc hci hc0 hk.isUnitBounded ho
    (fun m => (hci m).hasValueAt_valueAt hsc ho) (hk.hasValueAt_valueAt hsc
      (by simpa only [he] using hv))
  rw [h1.valueAt_eq]
  simp only [he]

/-- **Identity from values.** Over a large valued field, two series with integral coefficients
with the same values at every point of the open unit polydisc are equal. The proof uses that the
field is large. Some condition on the field is needed: over a trivially valued field the open unit
polydisc is the origin alone, where `X` and `0` have the same value. -/
theorem eq_of_forall_valueAt_eq {k : Type*} [Field k] [Algebra k P] (hP : IsLargeValuedField k w)
    {σ : Type*} [Fintype σ] {f f' : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f)
    (hf' : HasIntegralCoeffs w f')
    (h : ∀ z, InOpenUnitPolydisc w z → valueAt w z f = valueAt w z f') : f = f' := by
  have hsc := hP.isSphericallyComplete
  have hd : HasIntegralCoeffs w (f - f') := fun u => by
    rw [map_sub]
    exact w.map_sub_le (hf u) (hf' u)
  refine sub_eq_zero.1 (eq_zero_of_forall_hasValueAt hP hd.isUnitBounded fun z hz => ?_)
  have e := ((hasValueAt_iff_hasValuedSum.1 (hf.hasValueAt_valueAt hsc hz)).sub
    (hasValueAt_iff_hasValuedSum.1 (hf'.hasValueAt_valueAt hsc hz)))
  rw [h z hz, sub_self] at e
  exact hasValueAt_iff_hasValuedSum.2 (e.congr fun u => by rw [← sub_mul, ← map_sub])

/-- **Values and isometric automorphisms.** For an isometric ring automorphism `g`, the value of
the image of an integral series at `z` is the image of its value at `g⁻¹(z)`. -/
theorem valueAt_map_ringEquiv {σ : Type*} [Fintype σ] (hsc : IsSphericallyComplete w)
    (g : P ≃+* P) (hg : ∀ x, w (g x) = w x) {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f)
    {z : σ → P} (hz : InOpenUnitPolydisc w z) :
    InOpenUnitPolydisc w (fun i => g.symm (z i)) ∧
      valueAt w z (MvPowerSeries.map (g : P →+* P) f) =
        g (valueAt w (fun i => g.symm (z i)) f) := by
  have ho : InOpenUnitPolydisc w fun i => g.symm (z i) := fun i => by
    rw [← hg, RingEquiv.apply_symm_apply]
    exact hz i
  refine ⟨ho, ?_⟩
  have h := (hf.hasValueAt_valueAt hsc ho).map (g : P →+* P) hg
  simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h
  exact h.valueAt_eq

end Polydisc

end Singularity
