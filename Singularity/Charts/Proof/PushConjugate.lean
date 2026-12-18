/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AuxGauss
import Singularity.Charts.Proof.PushHenselValues

/-!
# Inputs for the pushed families

Let `P` be a push over a tower record `R`. The pushed family `g₁ t` is built on `Q(K)(a)` from
the flow at a point that is `Q` on `K`, and its condition `g₁_Q` asks that an element `h` of
`K(u)(a)` that is the image of `f ∈ K` under the flow is matched with `f`. This file collects
the facts behind that construction: an element of `F(u)` that lies in a field `M ⊇ F` over which
`u` is Gauss lies in `F`; `u` is Gauss over the henselization of `K(a)`; `(u, c)` is Gauss over
`Q(K)(a)`; the field `Q(K)(a)` has countable transcendence degree when `K` is finitely generated;
and the restriction of a point that is `Q` on `K` is again `Q` on `K`.

## Main statements

* `Charts.mem_of_mem_adjoinTuple_of_isGaussTuple`: `F(u) ∩ M = F` when `u` is Gauss of positive
  radius over `M ⊇ F`.
* `Charts.Descent.PushView.IsPushCoreView.isGaussTuple_u_henselization_base`: `u` is Gauss of
  radius `r` over the henselization of `K(a)`.
* `Charts.Descent.PushView.IsPushCoreView.isGaussTuple_uc`: `(u, c)` is Gauss of radii `(r, 1)`
  over `Q(K)(a)`.
* `Charts.Descent.PushView.trdeg_adjoinTuple_field_le`: `trdeg Q(K)(a) ≤ ℵ₀` for `K` finitely
  generated.
* `Charts.Descent.PushView.restrictChartPt_chartPtIncl_eq`: the restriction to the product chart
  of `C₁` of a point that is `Q` on the ring of `C₂` in `K` is `Q` on the ring of `C₁` in `K`.
* `Charts.Descent.PushView.flow_conj_QK_mem`: `J` maps `Q(K)` into the henselization of `Q(K)(a)`.

## The proofs

For the first statement write `h = A(u) / B(u)` with polynomials over `F`. The polynomial
`A - h B` over `M` vanishes at `u`, so its Gauss norm is `0` and it is `0`; at a coefficient
`B_d ≠ 0` this gives `h = A_d / B_d ∈ F`. The Gauss statements come from the Gauss tuple of the
push by restriction, reordering and the tower rule, and pass to the henselization since its
elements are limits of elements of `K(a)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **Intersection with a Gauss extension.** If `u` is Gauss of positive radius over `M` and
`F ≤ M`, then an element of `F(u)` that lies in `M` lies in `F`. -/
theorem mem_of_mem_adjoinTuple_of_isGaussTuple {F M : IntermediateField k Ω} (hFM : F ≤ M)
    {u : Ω} {r : ℝ≥0} (hu : IsGaussTuple M ![u] fun _ => r) (hr : 0 < r) {h : Ω}
    (h₁ : h ∈ adjoinTuple F ![u]) (h₂ : h ∈ M) : h ∈ F := by
  classical
  obtain ⟨A, B, hB, rfl⟩ := exists_eq_div_of_mem_adjoinTuple h₁
  set ι : F →+* M := (IntermediateField.inclusion hFM).toRingHom
  -- Polynomials over `F` take the same values at `u` as their images over `M`.
  have hev : ∀ S : MvPolynomial (Fin 1) F,
      MvPolynomial.aeval ![u] (MvPolynomial.map ι S) = MvPolynomial.aeval ![u] S := fun S => by
    have hcomp : (algebraMap M Ω).comp ι = algebraMap F Ω := RingHom.ext fun _ => rfl
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp, ← MvPolynomial.aeval_def]
  -- `T = A - h B` over `M` vanishes at `u`, so it is zero.
  obtain ⟨T, hT⟩ : ∃ T, T = MvPolynomial.map ι A -
      MvPolynomial.C (⟨_, h₂⟩ : M) * MvPolynomial.map ι B := ⟨_, rfl⟩
  have hTu : MvPolynomial.aeval ![u] T = 0 := by
    rw [hT, map_sub, map_mul, MvPolynomial.aeval_C, hev, hev]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ hB).symm
  have hT0 : T = 0 :=
    (gaussNorm_eq_zero_iff fun _ => hr).1 ((hu T).symm.trans (by rw [hTu, map_zero]))
  -- The coefficient at `d` with `B_d ≠ 0` gives `A_d = h B_d`.
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 fun h0 : B = 0 => hB (by rw [h0, map_zero])
  have hcM := congrArg (fun q : MvPolynomial (Fin 1) M => q.coeff d) (hT0.symm.trans hT)
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map, eq_comm,
    sub_eq_zero] at hcM
  have hAB : ((A.coeff d : F) : Ω) =
      MvPolynomial.aeval ![u] A / MvPolynomial.aeval ![u] B * (B.coeff d : Ω) :=
    congrArg Subtype.val hcM
  have hBd : ((B.coeff d : F) : Ω) ≠ 0 := fun h0 => hd (ZeroMemClass.coe_eq_zero.1 h0)
  rw [eq_div_of_mul_eq hBd hAB.symm]
  exact div_mem (A.coeff d).2 (B.coeff d).2

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView

/-- On a push view, `Q(K)(a)` has countable transcendence degree when `K` is finitely generated. -/
theorem trdeg_adjoinTuple_field_le (P : PushView R) (hKfg : K.FG) :
    Algebra.trdeg k (adjoinTuple P.field a) ≤ Cardinal.aleph0 :=
  trdeg_adjoinTuple_le_aleph0 (F := P.field)
    ((AlgEquiv.ofInjectiveField P.QK).trdeg_eq.symm.trans_lt
      (Monomialization.trdeg_lt_aleph0_of_fg hKfg)).le a

/-- The restriction to the product chart of `C₁` of a point `π` that is `Q` on the ring of `C₂`
in `K` is `Q` on the ring of `C₁` in `K`. -/
theorem restrictChartPt_chartPtIncl_eq {P : PushView R} {π : ChartPt R.C₂ a}
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (f : chartSub K R.C₁) :
    restrictChartPt π (R.h₂ true).dom.ring_le (chartPtIncl K R.C₁ a f) = P.QK (f : K) :=
  (restrictChartPt_apply_eq π _ _
    (chartPtIncl K R.C₂ a ⟨(f : K), mem_chartSub.2 ((R.h₂ true).ring_le (mem_chartSub.1 f.2))⟩)
    (((coe_chartPtIncl K R.C₂ a _).trans (congrArg Subtype.val (Subtype.coe_mk (f : K) _))).trans
      (coe_chartPtIncl K R.C₁ a f).symm)).trans
    ((hK _).trans (congrArg P.QK (Subtype.coe_mk _ _)))

/-- `J` maps `Q(K)` into the henselization of `Q(K)(a)` when `Q̂ ∘ g = J ∘ π` on the chart `C₁`. -/
theorem flow_conj_QK_mem {P : PushView R} (ha : IsGaussTuple K a fun _ => 1)
    {π : ChartPt R.C₂ a} (hπ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π)
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (ha₂ : ∀ i (x : (Monomialization.productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i)
    {t : Fin n} {J : Ω ≃ₐ[k] Ω}
    (hJ : ∀ (y : (Monomialization.productChart R.C₁ a).ring) (f' : chartHenselSubring R.C₂ a),
      (f' : Ω) = (FF t).flow true y →
        extendToHensel π f' = J (restrictChartPt π (R.h₂ true).dom.ring_le y)) (f : K) :
    J (P.QK f) ∈ henselizationField (adjoinTuple P.field a) := by
  have hC := R.mono.2.1.toIsRegularLocalChart
  -- The values of `π` lie in `Q(K)(a)`.
  have hπF : ∀ x, π x ∈ adjoinTuple P.field a := by
    refine chartPt_mem_of_mem π (fun x hx => ?_) fun i x hx => ?_
    · have hxR : (x : Ω) ∈ R.C₂.ring := Monomialization.mem_localRing_of_mem hx
      let c : chartSub K R.C₂ := ⟨⟨(x : Ω), hC.model.2.1 hx⟩, mem_chartSub.2 hxR⟩
      rw [show π x = π (chartPtIncl K R.C₂ a c) from
        congrArg π (Subtype.ext (coe_chartPtIncl K R.C₂ a c).symm), hK c]
      exact le_adjoinTuple P.field a
        (show P.QK (c : K) ∈ P.field from AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · rw [ha₂ i x hx]
      exact mem_adjoinTuple P.field a i
  -- `J ∘ Q` on the ring of `C₁` in `K` is `Q̂` at flow images, and `K` is a fraction field.
  have hJK : ∀ c : chartSub K R.C₁, J (P.QK c) ∈ henselizationField (adjoinTuple P.field a) :=
    fun c => by
      rw [← restrictChartPt_chartPtIncl_eq hK c, ← hJ (chartPtIncl K R.C₁ a c)
        ⟨_, flow_mem_chartHenselSubring (FF t) true (R.g_mem t true) (chartPtIncl K R.C₁ a c).2⟩
        rfl]
      exact hπ.extendToHensel_mem_henselizationField hC ha (fun i => (ha.absVal_eq i).le) hπF _
  obtain ⟨b, hb, s, hs, -, hf⟩ := R.mono.1.toIsRegularLocalChart.model.2.2.1 _ f.2
  have e : f = (⟨b, R.mono.1.toIsRegularLocalChart.model.2.1 hb⟩ : K) /
      ⟨s, R.mono.1.toIsRegularLocalChart.model.2.1 hs⟩ :=
    Subtype.ext (by rw [IntermediateField.coe_div]; exact hf)
  rw [e, map_div₀, map_div₀]
  exact div_mem (hJK ⟨_, mem_chartSub.2 (Monomialization.mem_localRing_of_mem hb)⟩)
    (hJK ⟨_, mem_chartSub.2 (Monomialization.mem_localRing_of_mem hs)⟩)

namespace IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The new variable over `K(a)^h`.** On a push, `u` is Gauss of radius `r` over the
henselization of `K(a)`. -/
theorem isGaussTuple_u_henselization_base :
    IsGaussTuple (henselizationField (adjoinTuple K a)) ![P.u] fun _ => P.r := by
  have h := hP.isGaussTuple_us.comp (f := fun _ : Fin 1 => (0 : Fin (R.e + 1)))
    fun _ _ _ => Subsingleton.elim _ _
  have e1 : (Fin.cons (α := fun _ => Ω) P.u P.s' ∘ fun _ : Fin 1 => (0 : Fin (R.e + 1))) =
      ![P.u] := by
    funext i
    simp
  have e2 : (Fin.cons (α := fun _ => ℝ≥0) P.r 1 ∘ fun _ : Fin 1 => (0 : Fin (R.e + 1))) =
      fun _ => P.r := by
    funext i
    simp
  rw [e1, e2] at h
  exact h.of_limit fun _ hf => (mem_henselizationField.1 hf).2

/-- **The pair `(u, c)` over `Q(K)(a)`.** On a push, `(u, c)` is Gauss of radii `(r, 1, …, 1)`
over `Q(K)(a)` when `a` is Gauss of radius `1` over `K`. -/
theorem isGaussTuple_uc (ha : IsGaussTuple K a fun _ => 1) :
    IsGaussTuple (adjoinTuple P.field a) (Sum.elim ![P.u] P.c)
      (Sum.elim (fun _ => P.r) fun _ => 1) := by
  have hc := (hP.isGaussTuple_later_adjoin ha).comp (f := ⇑finSumFinEquiv)
    finSumFinEquiv.injective
  have e1 : Fin.append a P.c ∘ ⇑finSumFinEquiv = Sum.elim a P.c := by
    funext j
    rcases j with i | i <;> simp
  have e2 : (fun _ : Fin (N + R.e) => (1 : ℝ≥0)) ∘ ⇑finSumFinEquiv =
      Sum.elim (fun _ => 1) fun _ => 1 := by
    funext j
    rcases j with i | i <;> rfl
  rw [e1, e2] at hc
  have hc' := hc.of_sumElim
  rw [Configuration.adjoinTuple_adjoinTuple_comm] at hc'
  exact ((hP.isGaussTuple_u_henselization ha).mono (le_henselizationField _)).sumElim hc'

end IsPushCoreView

end PushView

end Descent

end Singularity.Charts
