/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Defs
import Singularity.Charts.Letter.GoodRadius.Transport
import Singularity.Charts.Proof.StartTransportAdjoin

/-!
# The start letter on a Gauss extension

Let `F` be a formal flow of `L` that translates the coordinate `y_j` of a regular local chart `C`
of `L` and is not tight at its radius, let `u` be a Gauss tuple of positive radii over `L`, and let
`w ∈ L(u)` with `|w| ≤ r(F)`. At a point `P` of `L(u)` and `|t| ≤ 1`, the start letter is an
isometric embedding of `L(u)` that is the realization of `F` at `P(w) t` read through `P` on `L`,
is `P` on `u`, and has the leading terms of `P`. Elsewhere it is `P`.

A map of `L(u)` that moves the ring of the chart by less than `1` from a point is fixed by its
values at the coordinates and at `u`, when `Ω` is large: extend the point on `L` to an isometric
automorphism `g` of `Ω`, compare after `g⁻¹` on the ring, then pass to `L` and to `L(u)`.

## Main results

* `Charts.Letter.startAct`: the start letter, with `Charts.Letter.startAct_apply_coord`.
* `Charts.Letter.algHom_ext_of_near`: uniqueness of translates on `L(u)`.
* `Charts.FormalFlow.realizeVia_of_map_eq_add`: the realization at a translated element.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.FormalFlow

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- If `α(x) = x + n X`, the realization of `α` at `b` read through `σ` is `σ(x) + σ(n) b`. -/
theorem realizeVia_of_map_eq_add (F : FormalFlow L) (σ : L →+* HahnSeries ℝ κ)
    (b : HahnSeries ℝ κ) {x n : L}
    (hx : F.toAlgHom x = PowerSeries.C x + PowerSeries.C n * PowerSeries.X) :
    F.realizeVia σ b x = σ x + σ n * b := by
  classical
  have hterm : F.realizeTermVia σ b x = Pi.single 0 (σ x) + Pi.single 1 (σ n * b) := by
    funext e
    rw [FormalFlow.realizeTermVia, hx]
    rcases e with _ | _ | e <;>
      simp [PowerSeries.coeff_C, PowerSeries.coeff_succ_mul_X]
  have h : AbsValTendsToZero (F.realizeTermVia σ b x) := fun ε hε =>
    ⟨2, fun e he => by
      rw [hterm, Pi.add_apply, Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega),
        add_zero, map_zero]
      exact hε⟩
  rw [FormalFlow.realizeVia_eq h, ← HahnSeries.SummableFamily.hsum_single (0 : ℕ) (σ x),
    ← HahnSeries.SummableFamily.hsum_single (1 : ℕ) (σ n * b),
    ← HahnSeries.SummableFamily.hsum_add]
  congr 1
  ext e : 1
  rw [AbsValTendsToZero.family_apply, hterm, HahnSeries.SummableFamily.add_apply,
    HahnSeries.SummableFamily.single_toFun, HahnSeries.SummableFamily.single_toFun, Pi.add_apply]

end Singularity.Charts.FormalFlow

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {j : Fin C.c} {F : FormalFlow L}
  {d : ℕ} {u : Fin d → HahnSeries ℝ κ} {c : Fin d → ℝ≥0}

/-- The restriction to `L` of a map of `L(u)`. -/
private noncomputable def restrictBase (P : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ) :
    L →+* HahnSeries ℝ κ :=
  (P : adjoinTuple L u →+* HahnSeries ℝ κ).comp
    (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom

private theorem absVal_restrictBase {P : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ} (hP : IsPt P)
    (x : L) : absVal (restrictBase P x) = absVal (x : HahnSeries ℝ κ) :=
  hP ⟨x, le_adjoinTuple L u x.2⟩

section StartAct

variable (hC : IsRegularLocalChart L C)
  (hF : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) F.toAlgHom)
  (ht : ¬ IsTightAt L F.toAlgHom F.radius) (hu : IsGaussTuple L u c) (hc : ∀ i, 0 < c i)
  (w : adjoinTuple L u) (hw : absVal (w : HahnSeries ℝ κ) ≤ F.radius)

variable {P : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ} {s : Fin 1 → HahnSeries ℝ κ}

include hw in
private theorem absVal_mul_le_radius (hP : IsPt P) (hs : absVal (s 0) ≤ 1) :
    absVal (P w * s 0) ≤ F.radius := by
  rw [map_mul, show absVal (P w) = absVal (w : HahnSeries ℝ κ) from hP w]
  exact (mul_le_mul hw hs zero_le zero_le).trans_eq (mul_one _)

include hu hc in
private theorem exists_startAlgHom (hP : IsPt P) (hs : absVal (s 0) ≤ 1) :
    ∃ τ : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ, IsPt τ ∧
      (∀ f : L, τ ⟨f, le_adjoinTuple L u f.2⟩ = FormalFlow.realizeFieldVia hC hF
        (absVal_restrictBase hP) ht (absVal_mul_le_radius w hw hP hs) f) ∧
      (∀ i, τ ⟨u i, mem_adjoinTuple L u i⟩ = P ⟨u i, mem_adjoinTuple L u i⟩) ∧ SameGraded P τ := by
  obtain ⟨τ, hτ, hτL, hτu, hτP⟩ := FormalFlow.exists_realizeAdjoinVia hC hF
    (absVal_restrictBase hP) ht (absVal_mul_le_radius w hw hP hs) hu hc
    (P : adjoinTuple L u →+* HahnSeries ℝ κ) hP fun _ => rfl
  refine ⟨{ toRingHom := τ, commutes' := fun a => ?_ }, hτ, hτL, hτu, hτP⟩
  show τ (algebraMap k (adjoinTuple L u) a) = algebraMap k (HahnSeries ℝ κ) a
  rw [← (IntermediateField.inclusion (le_adjoinTuple L u)).commutes a]
  exact (hτL _).trans (FormalFlow.realizeFieldVia_algebraMap hC hF (absVal_restrictBase hP) ht
    (absVal_mul_le_radius w hw hP hs) (fun c => (congrArg P
      ((IntermediateField.inclusion (le_adjoinTuple L u)).commutes c)).trans (P.commutes c)) a)

open Classical in
/-- **The start letter.** At a point `P` of `L(u)` and `|t| ≤ 1`, the realization of `F` at
`P(w) t` read through `P` on `L`, extended to `L(u)` by `P` on `u` and keeping the leading terms of
`P` (`Charts.FormalFlow.exists_realizeAdjoinVia`). Elsewhere it is `P`. -/
noncomputable def startAct (P : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ)
    (s : Fin 1 → HahnSeries ℝ κ) : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ :=
  if h : IsPt P ∧ absVal (s 0) ≤ 1 then (exists_startAlgHom hC hF ht hu hc w hw h.1 h.2).choose
  else P

theorem startAct_of_not (h : ¬ (IsPt P ∧ absVal (s 0) ≤ 1)) :
    startAct hC hF ht hu hc w hw P s = P :=
  dite_eq_right h

private theorem startAct_spec (hP : IsPt P) (hs : absVal (s 0) ≤ 1) :
    IsPt (startAct hC hF ht hu hc w hw P s) ∧
      (∀ f : L, startAct hC hF ht hu hc w hw P s ⟨f, le_adjoinTuple L u f.2⟩ =
        FormalFlow.realizeFieldVia hC hF (absVal_restrictBase hP) ht
          (absVal_mul_le_radius w hw hP hs) f) ∧
      (∀ i, startAct hC hF ht hu hc w hw P s ⟨u i, mem_adjoinTuple L u i⟩ =
        P ⟨u i, mem_adjoinTuple L u i⟩) ∧ SameGraded P (startAct hC hF ht hu hc w hw P s) := by
  rw [startAct, dite_eq_left ⟨hP, hs⟩]
  exact (exists_startAlgHom hC hF ht hu hc w hw hP hs).choose_spec

/-- The start letter keeps the leading terms of the point. -/
theorem sameGraded_startAct (hP : IsPt P) (hs : absVal (s 0) ≤ 1) :
    SameGraded P (startAct hC hF ht hu hc w hw P s) :=
  (startAct_spec hC hF ht hu hc w hw hP hs).2.2.2

/-- The start letter sends points to points. -/
theorem isPt_startAct (hP : IsPt P) (hs : absVal (s 0) ≤ 1) :
    IsPt (startAct hC hF ht hu hc w hw P s) :=
  (startAct_spec hC hF ht hu hc w hw hP hs).1

/-- The start letter is `P` on `u`. -/
theorem startAct_apply_u (i : Fin d) :
    startAct hC hF ht hu hc w hw P s ⟨u i, mem_adjoinTuple L u i⟩ =
      P ⟨u i, mem_adjoinTuple L u i⟩ := by
  by_cases h : IsPt P ∧ absVal (s 0) ≤ 1
  · exact (startAct_spec hC hF ht hu hc w hw h.1 h.2).2.2.1 i
  · rw [startAct_of_not hC hF ht hu hc w hw h]

/-- The start letter adds `P(w) s` to `y_j` and keeps the other coordinates. -/
theorem startAct_apply_coord (hP : IsPt P) (hs : absVal (s 0) ≤ 1) (l : C.Idx)
    (f : adjoinTuple L u) (hf : (f : HahnSeries ℝ κ) = C.coord l) :
    startAct hC hF ht hu hc w hw P s f =
      P f + if l = Sum.inr (Sum.inl j) then P w * s 0 else 0 := by
  have hR := Monomialization.IsRegularLocalChart.coord_mem hC l
  set g : C.ring := ⟨C.coord l, hR⟩
  have hfg : f = ⟨(IsRegularLocalChart.ringToField hC g : HahnSeries ℝ κ),
      le_adjoinTuple L u (IsRegularLocalChart.ringToField hC g).2⟩ := Subtype.ext hf
  have hg : ofAmbient L (C.coord l) = IsRegularLocalChart.ringToField hC g :=
    ofAmbient_of_mem (hC.model.localRing_subset hR)
  rw [hfg, (startAct_spec hC hF ht hu hc w hw hP hs).2.1,
    FormalFlow.realizeFieldVia_ringToField]
  split_ifs with hl
  · subst hl
    have h1 : ofAmbient L (C.normalizer (Sum.inr (Sum.inl j))) = 1 := by
      rw [show C.normalizer (Sum.inr (Sum.inl j)) = 1 from rfl, ofAmbient_of_mem (one_mem L)]
      rfl
    have hx := hF.map_self
    rw [hg, h1] at hx
    rw [FormalFlow.realizeVia_of_map_eq_add _ _ _ hx, map_one, one_mul]
    rfl
  · have hx := hF.map_other l hl
    rw [hg] at hx
    rw [FormalFlow.realizeVia_of_map_eq_C _ _ _ hx, add_zero]
    rfl

/-- The start letter moves the ring of the chart by less than `1`. -/
theorem absVal_startAct_sub_lt (hP : IsPt P) (hs : absVal (s 0) ≤ 1) (f : adjoinTuple L u)
    (hf : (f : HahnSeries ℝ κ) ∈ C.ring) :
    absVal (startAct hC hF ht hu hc w hw P s f - P f) < 1 := by
  set g : L := ⟨f, hC.model.localRing_subset hf⟩
  have hfg : f = ⟨(g : HahnSeries ℝ κ), le_adjoinTuple L u g.2⟩ := rfl
  rcases eq_or_ne g 0 with h0 | h0
  · have : f = 0 := Subtype.ext (congrArg Subtype.val h0 :)
    simp [this]
  rw [hfg, (startAct_spec hC hF ht hu hc w hw hP hs).2.1]
  refine (FormalFlow.hasSameLeadingTerms_realizeFieldVia hC hF (absVal_restrictBase hP) ht
    (absVal_mul_le_radius w hw hP hs) g h0).trans_le ?_
  rw [absVal_restrictBase hP]
  exact hC.model.absVal_le_one hf

end StartAct

/-- **Uniqueness of translates on `L(u)`.** If `Ω` is large and `trdeg_k L ≤ ℵ₀`, two
`k`-algebra maps of `L(u)` that move the ring of a regular local chart of `L` by less than `1`
from a point `P`, agree on the coordinates of the chart and agree on `u` are equal. -/
theorem algHom_ext_of_near (hκ : IsLarge k κ) (hC : IsRegularLocalChart L C)
    (hL : Algebra.trdeg k L ≤ Cardinal.aleph0) {P Q₁ Q₂ : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ}
    (hP : IsPt P)
    (h₁ : ∀ f : adjoinTuple L u, (f : HahnSeries ℝ κ) ∈ C.ring → absVal (Q₁ f - P f) < 1)
    (h₂ : ∀ f : adjoinTuple L u, (f : HahnSeries ℝ κ) ∈ C.ring → absVal (Q₂ f - P f) < 1)
    (hcoord : ∀ (l : C.Idx) (f : adjoinTuple L u), (f : HahnSeries ℝ κ) = C.coord l →
      Q₁ f = Q₂ f)
    (hu : ∀ i, Q₁ ⟨u i, mem_adjoinTuple L u i⟩ = Q₂ ⟨u i, mem_adjoinTuple L u i⟩) :
    Q₁ = Q₂ := by
  set R : C.ring →ₐ[k] adjoinTuple L u := (IntermediateField.inclusion (le_adjoinTuple L u)).comp
    (IsRegularLocalChart.ringToField hC)
  obtain ⟨g, hg, hgP⟩ := exists_algEquiv_extend hκ hL
    (P := P.comp (IntermediateField.inclusion (le_adjoinTuple L u)))
    fun f => hP ⟨f, le_adjoinTuple L u f.2⟩
  have hg' : ∀ x, absVal (g.symm x) = absVal x := fun x =>
    ((hg : ∀ x, absVal (g x) = absVal x) (g.symm x)).symm.trans
      (congrArg absVal (g.apply_symm_apply x))
  have near : ∀ Q : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ,
      (∀ f : adjoinTuple L u, (f : HahnSeries ℝ κ) ∈ C.ring → absVal (Q f - P f) < 1) →
      ∀ f : C.ring, absVal (((g.symm : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp (Q.comp R)) f -
        (f : HahnSeries ℝ κ)) < 1 := by
    intro Q hQ f
    have e : g.symm (P (R f)) = (f : HahnSeries ℝ κ) := by
      rw [show P (R f) = g (f : HahnSeries ℝ κ) from
        (hgP (IsRegularLocalChart.ringToField hC f)).symm]
      exact g.symm_apply_apply _
    show absVal (g.symm (Q (R f)) - (f : HahnSeries ℝ κ)) < 1
    rw [← e, ← map_sub, hg']
    exact hQ (R f) f.2
  have hR := IsRegularLocalChart.algHom_ext hC (near Q₁ h₁) (near Q₂ h₂) fun l hl => by
    show g.symm (Q₁ (R ⟨_, hl⟩)) = g.symm (Q₂ (R ⟨_, hl⟩))
    exact congrArg g.symm (hcoord l _ rfl)
  have hring : ∀ f : C.ring, Q₁ (R f) = Q₂ (R f) := fun f => g.symm.injective
    (show g.symm (Q₁ (R f)) = g.symm (Q₂ (R f)) from DFunLike.congr_fun hR f)
  have hLeq : (Q₁ : adjoinTuple L u →+* HahnSeries ℝ κ).comp
      (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom =
      (Q₂ : adjoinTuple L u →+* HahnSeries ℝ κ).comp
      (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom := RingHom.ext fun x => by
    obtain ⟨a, ha, b, hb, -, hx⟩ := hC.model.2.2.1 x x.2
    have e : IntermediateField.inclusion (le_adjoinTuple L u) x =
        R ⟨a, mem_localRing_of_mem ha⟩ / R ⟨b, mem_localRing_of_mem hb⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_div]; exact hx)
    change Q₁ (IntermediateField.inclusion (le_adjoinTuple L u) x) =
      Q₂ (IntermediateField.inclusion (le_adjoinTuple L u) x)
    rw [e, map_div₀, map_div₀, hring, hring]
  have hev : ∀ S : MvPolynomial (Fin d) L,
      Q₁ (MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom
        (fun i => (⟨u i, mem_adjoinTuple L u i⟩ : adjoinTuple L u)) S) =
      Q₂ (MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom
        (fun i => (⟨u i, mem_adjoinTuple L u i⟩ : adjoinTuple L u)) S) := fun S => by
    change (Q₁ : adjoinTuple L u →+* HahnSeries ℝ κ) _ = (Q₂ : adjoinTuple L u →+* HahnSeries ℝ κ) _
    rw [map_eval₂_adjoinTuple, map_eval₂_adjoinTuple, hLeq]
    congr 1
    funext i
    exact hu i
  ext x
  obtain ⟨S₁, S₂, -, hx⟩ := exists_eq_div_of_mem_adjoinTuple x.2
  have e : x = MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom
      (fun i => (⟨u i, mem_adjoinTuple L u i⟩ : adjoinTuple L u)) S₁ /
      MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L u)).toRingHom
      (fun i => (⟨u i, mem_adjoinTuple L u i⟩ : adjoinTuple L u)) S₂ :=
    Subtype.ext (by
      rw [IntermediateField.coe_div, coe_eval₂_adjoinTuple, coe_eval₂_adjoinTuple, hx])
  rw [e, map_div₀, map_div₀, hev, hev]

end Singularity.Charts.Letter
