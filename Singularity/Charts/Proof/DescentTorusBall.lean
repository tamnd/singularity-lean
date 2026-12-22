/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentTorusDisc
import Singularity.Charts.Proof.DescentGaussQb
import Singularity.Charts.Proof.LetterBall
import Singularity.Charts.Tower.CentredExtend

/-!
# The torus action keeps the unit balls of descent points

Item C-S12-PD of Statement C (issue #1435). On a descent push, suppose that every torus move
over `Q(K)` along `(u, b)` is stable at the chart `R₁`, and that every torus pattern has a
torus move multiplying `(u, b)` by its multipliers. Then the torus action of a pattern, in
either direction, sends two descent points in the same unit ball to two points in the same
unit ball.

* `Charts.Descent.LaterGauss.sameBall_torusAct`: the torus action keeps unit balls.

## The proof

Take the torus move `g` of the pattern, or its inverse for the backward direction. It is
isometric, fixes `Q(K)` and `a`, maps `H(R₁, a)` onto itself and multiplies `(u, b)` by the
multipliers. A point `π` of the product chart of `R₁` that extends to a local contraction `σ`
of `H(R₁, a)` gives the point `f ↦ σ (g f)`. On the descent push `a` is Gauss of radius `1`
over the image of `Qb`, so `|1 + a_l| = 1`, and both the centred point and the point near it
extend. The new points lie over the moved descent points: `g` fixes the values of `Qb` on the
ring of `C₁` and fixes `a`, and on `(u, b)` the extension reads the multipliers at the point.
The new point is centred, since `g (z_i) = w_i z_i` with `w_i` a unit of `H(R₁, a)`, and the
two new points stay near each other, since near points have near extensions.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Tower

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

variable {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

private theorem ne_zero_of_absVal_eq_one {x : Ω} (h : absVal x = 1) : x ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h
  exact zero_ne_one h

private theorem torusMult_none {b : Fin N → Ω} {m : ℕ} {q : Fin m → Option (Fin N)} {ε : Bool}
    {i : Fin m} (h : q i = none) : torusMult b q ε i = 1 := by
  simp [torusMult, h]

private theorem torusMult_true {b : Fin N → Ω} {m : ℕ} {q : Fin m → Option (Fin N)} {i : Fin m}
    {l : Fin N} (h : q i = some l) : torusMult b q true i = 1 + b l := by
  simp [torusMult, h]

private theorem torusMult_false {b : Fin N → Ω} {m : ℕ} {q : Fin m → Option (Fin N)} {i : Fin m}
    {l : Fin N} (h : q i = some l) : torusMult b q false i = (1 + b l)⁻¹ := by
  simp [torusMult, h]

/-- The point `f ↦ σ (g f)` of the product chart of `C`, for `g` stable at `C` fixing `k` and
an extension `σ` of `π` to `H(C, a)`. -/
private def torusPt {C : Chart k κ} {g : Ω ≃+* Ω} (hgS : IsStableAt C a g)
    (hgk : FixesGround k g) (σ : chartHenselSubring C a →+* Ω) {π : ChartPt C a}
    (hσπ : ∀ f, σ (inclHens C a f) = π f) : ChartPt C a :=
  ⟨(σ.comp hgS.hensRestrict).comp (inclHens C a), fun c => by
    show σ (hgS.hensRestrict (inclHens C a (algebraMap k _ c))) = _
    rw [show hgS.hensRestrict (inclHens C a (algebraMap k _ c)) =
      inclHens C a (algebraMap k _ c) from Subtype.ext (hgk c), hσπ, AlgHom.commutes]⟩

section torusPt

variable {C : Chart k κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {hgS : IsStableAt C a g}
  {hgk : FixesGround k g} {σ : chartHenselSubring C a →+* HahnSeries ℝ κ} {π : ChartPt C a}
  {hσπ : ∀ f, σ (inclHens C a f) = π f}

private theorem torusPt_apply (f : (productChart C a).ring) :
    torusPt hgS hgk σ hσπ f = σ (hgS.hensRestrict (inclHens C a f)) :=
  rfl

private theorem torusPt_fix {f : (productChart C a).ring} (hf : g (f : Ω) = f) :
    torusPt hgS hgk σ hσπ f = π f := by
  rw [torusPt_apply, show hgS.hensRestrict (inclHens C a f) = inclHens C a f from Subtype.ext hf,
    hσπ]

/-- At a coordinate `z_i` the point reads `σ (g z_i / z_i) π (z_i)`, with
`|σ (g z_i / z_i)| = 1`. -/
private theorem torusPt_coord (hg : IsIsometric g) (hσ : IsLocalContraction σ) {i : Fin C.r}
    (hz : C.z i ≠ 0) {f : (productChart C a).ring} (hf : (f : Ω) = C.z i) :
    torusPt hgS hgk σ hσπ f = σ ⟨g (C.z i) / C.z i, hgS.2 i⟩ * π f ∧
      absVal (σ ⟨g (C.z i) / C.z i, hgS.2 i⟩) = 1 := by
  have hw : absVal (g (C.z i) / C.z i) = 1 := by
    rw [map_div₀, hg, div_self ((Valuation.ne_zero_iff _).2 hz)]
  refine ⟨?_, hσ.absVal_map_eq_one
    (v := ⟨_, (isHenselClosed_hensClosure _).1 _ (hgS.2 i) hw⟩)
    (Subtype.ext (mul_inv_cancel₀ (ne_zero_of_absVal_eq_one hw)))⟩
  rw [torusPt_apply, show hgS.hensRestrict (inclHens C a f) =
      ⟨g (C.z i) / C.z i, hgS.2 i⟩ * inclHens C a f from Subtype.ext (by
        change g (f : Ω) = g (C.z i) / C.z i * f
        rw [hf, div_mul_cancel₀ _ hz]), map_mul, hσπ]

end torusPt

open Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P) (hG : G.IsLater)

private theorem isGaussTuple_a_Qb (hP : P.IsDescentPush) (hL : G.IsLater) :
    IsGaussTuple G.Qb.fieldRange a fun _ => 1 := by
  have h := (G.isGaussTuple_Qb hP hL).comp (Fin.castAdd_injective N R.e)
  rw [show Fin.append a P.c ∘ Fin.castAdd R.e = a from funext (Fin.append_left a P.c)] at h
  exact h

private theorem absVal_one_add (hP : P.IsDescentPush) (hL : G.IsLater) (l : Fin N) :
    absVal (1 + a l) = 1 := by
  have h := ((G.isGaussTuple_a_Qb hP hL).mul_add (ε := 1) (e := 1) (fun _ => by simp)
    fun _ => by simp).absVal_eq l
  simpa [add_comm] using h

/-- The point `f ↦ σ (g f)` lies over the torus image of the descent point. -/
private theorem liesOver_torusPt (hL : G.IsLater) {g : Ω ≃+* Ω}
    (hgF : ∀ f ∈ P.field, g f = f) (hga : ∀ l, g (a l) = a l) (hgS : IsStableAt G.R₁ a g)
    (hgk : FixesGround k g) {pat : Fin (G.m + 1) → Option (Fin N)} {dir : Bool}
    (hgub : ∀ i, g (G.ub i) = G.ub i * torusMult a pat dir i) (hone : ∀ l, absVal (1 + a l) = 1)
    {σ : chartHenselSubring G.R₁ a →+* Ω} {π : ChartPt G.R₁ a}
    (hσπ : ∀ f, σ (inclHens G.R₁ a f) = π f) {D : G.DPt} (h : G.LiesOver π D) :
    G.LiesOver (torusPt hgS hgk σ hσπ) (G.torusAct pat dir D) := by
  have hQbF : ∀ x : adjoinTuple K G.ub, (x : Ω) ∈ R.C₁.ring → G.Qb x ∈ P.field := fun x hx => by
    have hxK : (x : Ω) ∈ K := R.mono.1.model.localRing_subset hx
    rw [hL.Qb_Q ⟨x, le_adjoinTuple K ![P.u] hxK⟩ x rfl]
    exact show P.QK ⟨x, hxK⟩ ∈ P.field from AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hσa : ∀ l, σ (inclHens G.R₁ a (aPt G.R₁ a l)) = D.1 (aPt R.C₁ a l) := fun l =>
    (hσπ _).trans (h.1.2 l _ _ rfl rfl).symm
  have hmult : ∀ i, ∃ w : chartHenselSubring G.R₁ a, (w : Ω) = torusMult a pat dir i ∧
      σ w = torusMult (fun l => D.1 (aPt R.C₁ a l)) pat dir i := fun i => by
    rcases hq : pat i with _ | l
    · exact ⟨1, (torusMult_none hq).symm, by rw [map_one, torusMult_none hq]⟩
    obtain ⟨X, hX, hσX⟩ : ∃ X : chartHenselSubring G.R₁ a, (X : Ω) = 1 + a l ∧
        σ X = 1 + D.1 (aPt R.C₁ a l) :=
      ⟨1 + inclHens G.R₁ a (aPt G.R₁ a l), rfl, by rw [map_add, map_one, hσa]⟩
    cases dir
    · have hX1 : absVal (X : Ω) = 1 := by rw [hX]; exact hone l
      have hv := (isHenselClosed_hensClosure _).1 _ X.2 hX1
      refine ⟨⟨_, hv⟩, (congrArg Inv.inv hX).trans (torusMult_false hq).symm, ?_⟩
      rw [torusMult_false hq]
      refine (eq_inv_of_mul_eq_one_left (b := σ X) ?_).trans (congrArg Inv.inv hσX)
      rw [← map_mul, show (⟨_, hv⟩ : chartHenselSubring G.R₁ a) * X = 1 from
        Subtype.ext (inv_mul_cancel₀ (ne_zero_of_absVal_eq_one hX1)), map_one]
    · exact ⟨X, hX.trans (torusMult_true hq).symm, by rw [hσX, torusMult_true hq]⟩
  refine ⟨⟨fun x f₀ f₁ hx h₀ h₁ => ?_, fun l f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => ?_⟩
  · exact (h.1.1 x f₀ f₁ hx h₀ h₁).trans
      (torusPt_fix (by rw [h₁]; exact hgF _ (hQbF x hx))).symm
  · exact (h.1.2 l f₀ f₁ h₀ h₁).trans (torusPt_fix (by rw [h₁]; exact hga l)).symm
  · obtain ⟨w, hw, hσw⟩ := hmult i
    show torusPt hgS hgk σ hσπ f = D.2 i * torusMult (fun l => D.1 (aPt R.C₁ a l)) pat dir i
    rw [torusPt_apply, show hgS.hensRestrict (inclHens G.R₁ a f) = inclHens G.R₁ a f * w from
      Subtype.ext (by
        change g (f : Ω) = f * w
        rw [hw, hf]
        exact hgub i), map_mul, hσπ, h.2 i f hf, hσw]

/-- The core: an isometric `g` stable at `R₁`, fixing `Q(K)` and `a`, that multiplies `(u, b)`
by the multipliers of a pattern keeps unit balls under the torus action. -/
private theorem sameBall_of_move (hP : P.IsDescentPush) {g : Ω ≃+* Ω} (hg : IsIsometric g)
    (hgF : ∀ f ∈ P.field, g f = f) (hga : ∀ l, g (a l) = a l) (hgS : IsStableAt G.R₁ a g)
    {pat : Fin (G.m + 1) → Option (Fin N)} {dir : Bool}
    (hgub : ∀ i, g (G.ub i) = G.ub i * torusMult a pat dir i) {D D' : G.DPt}
    (h : G.SameBall hG D D') :
    G.SameBall hG (G.torusAct pat dir D) (G.torusAct pat dir D') := by
  rcases h with rfl | ⟨π, π', hc, hl, hl', hn⟩
  · exact Or.inl rfl
  have hC₁ := hG.chart.toIsRegularLocalChart
  replace hc : IsCentredPt (ptTuple hC₁ a) π := hc
  have haQb := G.isGaussTuple_a_Qb hP hG
  have ha1 : ∀ l, absVal (a l) ≤ 1 := fun l => (haQb.absVal_eq l).le
  have hgk : FixesGround k g := fun c => hgF _ (P.field.algebraMap_mem c)
  have hc' : IsCentredPt (Empty.elim : Empty → (productChart G.R₁ a).ring) π' :=
    ⟨fun f hf => by
      rw [← sub_add_cancel (π' f) (π f)]
      exact Valuation.map_add_le _ (hn.1 f).le (hc.1 f hf),
     fun f hf => by
      rw [← sub_add_cancel (π' f) (π f)]
      exact Valuation.map_add_lt _ (hn.1 f) (hc.2.1 f hf), fun e => e.elim⟩
  have hπ := (hc.existsUnique_extend_chartHensel hC₁ haQb ha1).exists
  have hπ' := (hc'.existsUnique_extend_chartHensel hC₁ haQb ha1).exists
  obtain ⟨hσ, hσπ⟩ := extendToHensel_spec hπ
  obtain ⟨hσ', hσπ'⟩ := extendToHensel_spec hπ'
  have hone := G.absVal_one_add hP hG
  refine Or.inr ⟨torusPt hgS hgk _ hσπ, torusPt hgS hgk _ hσπ',
    ⟨fun f _ => by rw [torusPt_apply]; exact hσ.1 _,
      fun f hf => by rw [torusPt_apply]; exact hσ.2 _ ((hg f).trans_lt hf), ?_⟩,
    G.liesOver_torusPt hG hgF hga hgS hgk hgub hone hσπ hl,
    G.liesOver_torusPt hG hgF hga hgS hgk hgub hone hσπ' hl', fun f => ?_, fun i f hf => ?_⟩
  · rintro (i | l)
    · obtain ⟨e, he⟩ := torusPt_coord (hgS := hgS) (hgk := hgk) (hσπ := hσπ) hg hσ
        (hC₁.z_ne_zero i) (f := ptTuple hC₁ a (.inl i)) rfl
      rw [e, map_mul, he, one_mul]
      exact hc.2.2 (.inl i)
    · rw [torusPt_fix (hgS := hgS) (hgk := hgk) (hσπ := hσπ) (f := ptTuple hC₁ a (.inr l)) (hga l)]
      exact hc.2.2 (.inr l)
  · rw [torusPt_apply, torusPt_apply]
    exact absVal_extendToHensel_sub_lt_one hC₁ ha1 hπ hπ' hn.1 _
  · obtain ⟨e, he⟩ :=
      torusPt_coord (hgS := hgS) (hgk := hgk) (hσπ := hσπ) hg hσ (hC₁.z_ne_zero i) hf
    obtain ⟨e', he'⟩ :=
      torusPt_coord (hgS := hgS) (hgk := hgk) (hσπ := hσπ') hg hσ' (hC₁.z_ne_zero i) hf
    have hπz : absVal (π f) = absVal (G.R₁.z i) := by
      rw [show f = ptTuple hC₁ a (.inl i) from Subtype.ext hf]
      exact hc.2.2 (.inl i)
    have hpos : 0 < absVal (π f) := by
      rw [hπz]
      exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hC₁.z_ne_zero i))
    have hd := absVal_extendToHensel_sub_lt_one hC₁ ha1 hπ hπ' hn.1
      ⟨g (G.R₁.z i) / G.R₁.z i, hgS.2 i⟩
    rw [e, e', map_mul, he, one_mul, show ∀ x y z w : Ω, x * y - z * w = x * (y - w) + (x - z) * w
      from fun x y z w => by ring]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, he', one_mul]
      exact hn.2 i f hf
    · rw [map_mul]
      exact mul_lt_of_lt_one_left hpos hd

/-- **The torus action keeps unit balls.** On a descent push, if every torus move over `Q(K)`
along `(u, b)` is stable at `R₁` and every torus pattern has a torus move multiplying `(u, b)`
by its multipliers, then the torus action of a pattern, in either direction, keeps the unit
balls of descent points. -/
theorem sameBall_torusAct (hP : P.IsDescentPush)
    (hT : ∀ g, IsTorusMove P.field G.ub a g → IsStableAt G.R₁ a g)
    (hpart : ∀ pat : Fin (G.m + 1) → Option (Fin N), ∃ g₁, IsTorusMove P.field G.ub a g₁ ∧
      ∀ i, g₁ (G.ub i) = G.ub i * (pat i).elim 1 fun l => 1 + a l)
    (pat : Fin (G.m + 1) → Option (Fin N)) (dir : Bool) {D D' : G.DPt}
    (h : G.SameBall hG D D') :
    G.SameBall hG (G.torusAct pat dir D) (G.torusAct pat dir D') := by
  obtain ⟨g₁, hg₁, hub⟩ := hpart pat
  have hS := hT g₁ hg₁
  cases dir
  · refine G.sameBall_of_move hG hP hg₁.1.symm
      (fun f hf => (RingEquiv.symm_apply_eq g₁).2 (hg₁.2.2.1 f hf).symm)
      (fun l => (RingEquiv.symm_apply_eq g₁).2 (hg₁.2.1 l).symm) (hS.symm hg₁.1)
      (fun i => ?_) h
    rw [RingEquiv.symm_apply_eq, map_mul, hub i]
    rcases hq : pat i with _ | l
    · simp [torusMult_none hq]
    · rw [torusMult_false hq, map_inv₀, map_add, map_one, hg₁.2.1 l]
      exact (mul_inv_cancel_right₀
        (ne_zero_of_absVal_eq_one (G.absVal_one_add hP hG l)) _).symm
  · refine G.sameBall_of_move hG hP hg₁.1 hg₁.2.2.1 hg₁.2.1 hS
      (fun i => (hub i).trans (congrArg (G.ub i * ·) ?_)) h
    rcases hq : pat i with _ | l
    exacts [(torusMult_none hq).symm, (torusMult_true hq).symm]

end LaterGauss

end Descent

end

end Singularity.Charts
