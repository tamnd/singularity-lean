/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.CoefficientMapWords
import Singularity.Charts.Letter.Spec.TransportFacts

/-!
# The transport and the coefficients of a subalgebra

Part H4 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `Rs` be a subalgebra of `κ` and `φ : Rs → κ` an algebra map. If the point `Q`
and the parameters `c` have their coefficients in `Rs`, the leading coefficients of `Q` are units
of `Rs` and so is the constant coefficient of `U(Q, c)`, then the transport `T` of a transport base
to `(Q, c)` has its coefficients in `Rs` with unit leading coefficients, and mapping the
coefficients of `T` through `φ` gives the transport to the mapped pair.

## Main results

* `Singularity.Charts.Letter.TransportBase.transportCoeffs`: the transport keeps the coefficients
  in `Rs` and commutes with the coefficient map.

## The proof

The evaluation `ψ` at `(Q, c)` on `K[X][1/U]` has its values in `Rs`-series, since `U(Q, c)` has
order `0` and a unit constant coefficient. On a numerator `a`, `T a` is a limit of values of `ψ`, so
it is an `Rs`-series. On a denominator `b`, the leading coefficient of `T b` is that of `Q b`, a
unit, so `T b` is invertible among `Rs`-series and `T` is an `Rs`-series on fractions too. The
mapped transport is a transport to the mapped pair, since the coefficient map does not increase
absolute values, and the transport is unique.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open HahnSeries NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}

/-- Two series whose difference is smaller than the second have the same leading coefficient. -/
private theorem leadingCoeff_eq_of_absVal_sub_lt {x y : Ω} (h : absVal (x - y) < absVal y) :
    x.leadingCoeff = y.leadingCoeff := by
  have hlt : y.orderTop < (x - y).orderTop :=
    not_le.1 fun h' => not_le.2 h (absVal_le_iff.2 h')
  simpa using leadingCoeff_add_eq_left hlt

/-- The unit condition with the inverse given in `Rs`. -/
private theorem isUnit_leadingCoeffOf_of_exists {Rs : Subalgebra k κ} {z : Ω}
    (hz : z ∈ seriesWithCoeffsIn Rs) (h : ∃ e : Rs, (e : κ) * z.leadingCoeff = 1) :
    IsUnit (leadingCoeffOf Rs ⟨z, hz⟩) := by
  obtain ⟨e, he⟩ := h
  refine IsUnit.of_mul_eq_one_right e (Subtype.ext ?_)
  rw [MulMemClass.coe_mul, coe_leadingCoeffOf, OneMemClass.coe_one]
  exact he

private theorem awayEval_algebraMap_mem {U : MvPolynomial (Fin N) K} {Rs : Subalgebra k κ}
    {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (hQ : ∀ f : K, Q f ∈ seriesWithCoeffsIn Rs) (hc : ∀ i, c i ∈ seriesWithCoeffsIn Rs)
    (h : IsAdmissibleAt U Q c) (p : MvPolynomial (Fin N) K) :
    awayEval U Q c h.ne_zero (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) p) ∈
      seriesWithCoeffsIn Rs := by
  rw [awayEval_algebraMap, evalAt_apply]
  exact MvPolynomial.eval₂_mem (fun _ _ => hQ _) hc

private theorem isUnit_awayEval {U : MvPolynomial (Fin N) K} {Rs : Subalgebra k κ}
    {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (hQ : ∀ f : K, Q f ∈ seriesWithCoeffsIn Rs) (hc : ∀ i, c i ∈ seriesWithCoeffsIn Rs)
    (h : IsAdmissibleAt U Q c) (h4 : ∃ e : Rs, (e : κ) * (evalAt Q c U).coeff 0 = 1) :
    IsUnit (leadingCoeffOf Rs ⟨awayEval U Q c h.ne_zero
      (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) U),
      awayEval_algebraMap_mem hQ hc h U⟩) :=
  isUnit_leadingCoeffOf_of_exists _ (by
    rw [awayEval_algebraMap, leadingCoeff_eq,
      Monomialization.order_eq_zero_of_absVal_eq_one h.abs_eval]
    exact h4)

private theorem awayEval_mem {U : MvPolynomial (Fin N) K} {Rs : Subalgebra k κ}
    {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (hQ : ∀ f : K, Q f ∈ seriesWithCoeffsIn Rs) (hc : ∀ i, c i ∈ seriesWithCoeffsIn Rs)
    (h : IsAdmissibleAt U Q c) (h4 : ∃ e : Rs, (e : κ) * (evalAt Q c U).coeff 0 = 1)
    (x : Localization.Away U) :
    awayEval U Q c h.ne_zero x ∈ seriesWithCoeffsIn Rs :=
  seriesWithCoeffsIn.away_mem _ (awayEval_algebraMap_mem hQ hc h)
    (isUnit_awayEval hQ hc h h4) x

private theorem mapCoeffsOf_awayEval {U : MvPolynomial (Fin N) K} {Rs : Subalgebra k κ}
    {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (φ : Rs →ₐ[k] κ) (hQ : ∀ f : K, Q f ∈ seriesWithCoeffsIn Rs)
    (hc : ∀ i, c i ∈ seriesWithCoeffsIn Rs) (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U (mapCoeffsComp Rs φ Q hQ) (fun i => mapCoeffsOf Rs φ ⟨c i, hc i⟩))
    (h4 : ∃ e : Rs, (e : κ) * (evalAt Q c U).coeff 0 = 1) (x : Localization.Away U) :
    mapCoeffsOf Rs φ ⟨awayEval U Q c h.ne_zero x, awayEval_mem hQ hc h h4 x⟩ =
      awayEval U (mapCoeffsComp Rs φ Q hQ) (fun i => mapCoeffsOf Rs φ ⟨c i, hc i⟩)
        h'.ne_zero x := by
  refine mapCoeffsOf_away _ _ (awayEval_algebraMap_mem hQ hc h)
    (isUnit_awayEval hQ hc h h4) (fun p => ?_) x
  have e : (⟨awayEval U Q c h.ne_zero
      (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) p),
      awayEval_algebraMap_mem hQ hc h p⟩ : seriesWithCoeffsIn Rs) =
      ⟨MvPolynomial.eval₂ (Q : K →+* Ω) c p, MvPolynomial.eval₂_mem (fun _ _ => hQ _) hc⟩ :=
    Subtype.ext (awayEval_algebraMap U Q c _ p)
  rw [e, mapCoeffsOf_eval₂ (Q : K →+* Ω) hQ c hc p, awayEval_algebraMap, evalAt_apply]
  rfl

namespace TransportBase

variable {U : MvPolynomial (Fin N) K} (B : TransportBase K U)

/-- On the numerators the transport takes values in the closure of the values of `ψ`, which are
`Rs`-series. -/
private theorem transport_mem_of_mem_closure {Rs : Subalgebra k κ} {Q : K →ₐ[k] Ω}
    {c : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    (hψ : ∀ x, awayEval U Q c h.ne_zero x ∈ seriesWithCoeffsIn Rs) {a : K}
    (ha : B.W₀ a ∈ Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range) :
    B.transport h a ∈ seriesWithCoeffsIn Rs := by
  refine mem_of_forall_exists_absVal_sub_lt fun δ => ?_
  obtain ⟨y, hy, hlt⟩ := (show B.W₀ a ∈ Polydisc.valuedClosure absVal
    ((awayEval U B.P₀ B.c₀ B.adm.ne_zero).range : Set Ω) from ha)
    _ (absVal_single_pos (κ := κ) δ)
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  exact ⟨_, hψ b, ((B.transport_spec h) a ha b).trans_lt hlt⟩

/-- The transport has the leading coefficients of `Q`. -/
private theorem leadingCoeff_transport {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    {f : K} (hf : f ≠ 0) : (B.transport h f).leadingCoeff = (Q f).leadingCoeff := by
  have e : absVal (B.transport h f - Q f) < absVal (Q f) := B.sameGraded_transport h f hf
  exact leadingCoeff_eq_of_absVal_sub_lt e

/-- The transport to an `Rs`-point with unit leading coefficients is an `Rs`-series. -/
private theorem transport_mem {Rs : Subalgebra k κ} {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (h : IsAdmissibleAt U Q c) (hψ : ∀ x, awayEval U Q c h.ne_zero x ∈ seriesWithCoeffsIn Rs)
    (hR2 : ∀ f, f ≠ 0 → ∃ e : Rs, (e : κ) * (Q f).leadingCoeff = 1) (f : K) :
    B.transport h f ∈ seriesWithCoeffsIn Rs := by
  obtain ⟨a, b, hb, rfl, ha, hb'⟩ := B.frac f
  have hbm := B.transport_mem_of_mem_closure h hψ hb'
  have hu : IsUnit (leadingCoeffOf Rs ⟨B.transport h b, hbm⟩) := by
    refine isUnit_leadingCoeffOf_of_exists hbm ?_
    rw [B.leadingCoeff_transport h hb]
    exact hR2 b hb
  have hi := seriesWithCoeffsIn.inv_mem ⟨B.transport h b, hbm⟩ hu
  rw [_root_.map_div₀, div_eq_mul_inv]
  exact mul_mem (B.transport_mem_of_mem_closure h hψ ha) hi

/-- Mapping the coefficients of the transport gives a transport to the mapped pair. -/
private theorem isTransportTo_mapCoeffsComp {Rs : Subalgebra k κ} (φ : Rs →ₐ[k] κ)
    {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (hQ : ∀ f : K, Q f ∈ seriesWithCoeffsIn Rs)
    (hc : ∀ i, c i ∈ seriesWithCoeffsIn Rs) (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U (mapCoeffsComp Rs φ Q hQ) (fun i => mapCoeffsOf Rs φ ⟨c i, hc i⟩))
    (hR4 : ∃ e : Rs, (e : κ) * (evalAt Q c U).coeff 0 = 1)
    (hm : ∀ f, B.transport h f ∈ seriesWithCoeffsIn Rs) :
    B.IsTransportTo h' (mapCoeffsComp Rs φ (B.transport h) hm) := by
  intro a ha b
  rw [mapCoeffsComp_apply, ← mapCoeffsOf_awayEval φ hQ hc h h' hR4 b]
  exact (absVal_mapCoeffsOf_sub_le _ _).trans ((B.transport_spec h) a ha b)

/-- H4: the transport keeps the coefficients in `Rs`, with unit leading coefficients, and commutes
with the coefficient map `φ`. -/
theorem transportCoeffs (Rs : Subalgebra k κ) (φ : Rs →ₐ[k] κ) : B.TransportCoeffs Rs φ := by
  intro Q c hQ hc h h' hR2 hR4
  have hm := B.transport_mem h (awayEval_mem hQ hc h hR4) hR2
  refine ⟨hm, fun f hf => ?_, B.transport_unique h'
    (B.isTransportTo_mapCoeffsComp φ hQ hc h h' hR4 hm) (B.transport_spec h')⟩
  rw [B.leadingCoeff_transport h hf]
  exact hR2 f hf

end TransportBase

end Singularity.Charts.Letter
