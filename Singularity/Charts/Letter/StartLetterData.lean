/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Letter.StartLetterHensel
import Singularity.Charts.Letter.GoodRadius.Slack
import Singularity.Charts.Proof.StartFamilyExists
import Singularity.Charts.ModelLarge

/-!
# The start letter as additive action data

Let `F` translate the non-monomial coordinate `y_j` of a monomial chart of `L`, let `a` be Gauss
of radii `1` over `L`, `u` Gauss of radii `(r, c, c)` over `L(a)` with `r` the radius of `F`, and
`φ` a start family of `F` at `s₀ = u₀ a_{j₀}`. On `L(u)` the start letters at `u₀` and at `-u₀`
are additive action data at `j₀` for every isometric family with automorphism `g = φ s₀`.

Each identity between letters follows from uniqueness of translates on `L(u)`. A move by `g`
read through `J` with `J(a) = a'` adds `P(u₀) a'_{j₀}` to `y_j`, and `g⁻¹` subtracts it. The letter
at `a_{j₀}` is not near the inclusion: `u₀ a_{j₀}` is Gauss of radius `r` over `L`, and slack at `r`
would give a larger radius.

## Main results

* `Charts.Letter.isGaussTuple_mul_of_isGaussTuple`: `u₀ a_{j₀}` is Gauss over `L`.
* `Charts.Letter.exists_additiveActionData_startFamily`: the additive action data.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `u₀ a` is a Gauss element of radius `r` over `L` when `u₀` is Gauss of radius `r` over `L(a)`
and `|a| = 1` with `a ∈ L(a)`. -/
theorem isGaussTuple_mul_of_isGaussTuple {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} (j₀ : Fin N) (ha : absVal (a j₀) = 1) {u₀ : HahnSeries ℝ κ}
    {r : ℝ≥0} (hu₀ : IsGaussTuple (adjoinTuple L a) (fun _ : Fin 1 => u₀) fun _ => r) :
    IsGaussTuple L (fun _ : Fin 1 => u₀ * a j₀) fun _ => r := by
  have h := hu₀.mul_add (ε := fun _ => ⟨a j₀, mem_adjoinTuple L a j₀⟩) (e := 0) (fun _ => ha)
    fun _ => by simp
  have e : (fun _ : Fin 1 => u₀ * a j₀) = fun i => (((fun _ => ⟨a j₀, mem_adjoinTuple L a j₀⟩ :
      Fin 1 → adjoinTuple L a) i : adjoinTuple L a) : HahnSeries ℝ κ) * u₀ +
      (((0 : Fin 1 → adjoinTuple L a) i : adjoinTuple L a) : HahnSeries ℝ κ) := funext fun _ => by
    show u₀ * a j₀ = a j₀ * u₀ + ((0 : adjoinTuple L a) : HahnSeries ℝ κ)
    rw [ZeroMemClass.coe_zero, add_zero, mul_comm]
  rw [e]
  exact h.mono (le_adjoinTuple L a)

section Letter

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {j : Fin C.c}
  {F : FormalFlow L} {d : ℕ} {u : Fin d → HahnSeries ℝ κ} {c : Fin d → ℝ≥0}
  (hκ : IsLarge k κ) (hL : Algebra.trdeg k L ≤ ℵ₀) (hR : IsRegularLocalChart L C)
  (hF : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) F.toAlgHom)
  (ht : ¬ IsTightAt L F.toAlgHom F.radius) (hu : IsGaussTuple L u c) (hc : ∀ i, 0 < c i)

include hκ hL in
/-- A map of `L(u)` near a point `P` on the ring that adds `P(w) s` to `y_j`, fixes the other
coordinates and fixes `u` is the start letter at `w`. -/
private theorem startAct_eq_of_near (w : adjoinTuple L u)
    (hw : absVal (w : HahnSeries ℝ κ) ≤ F.radius) {P Q : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ}
    {s : Fin 1 → HahnSeries ℝ κ} (hP : IsPt P) (hs : absVal (s 0) ≤ 1)
    (hnear : ∀ f : adjoinTuple L u, (f : HahnSeries ℝ κ) ∈ C.ring → absVal (Q f - P f) < 1)
    (hcoord : ∀ (l : C.Idx) (f : adjoinTuple L u), (f : HahnSeries ℝ κ) = C.coord l →
      Q f = P f + if l = Sum.inr (Sum.inl j) then P w * s 0 else 0)
    (hfix : ∀ i, Q ⟨u i, mem_adjoinTuple L u i⟩ = P ⟨u i, mem_adjoinTuple L u i⟩) :
    startAct hR hF ht hu hc w hw P s = Q :=
  algHom_ext_of_near hκ hR hL hP (absVal_startAct_sub_lt hR hF ht hu hc w hw hP hs) hnear
    (fun l f hf => by rw [startAct_apply_coord hR hF ht hu hc w hw hP hs l f hf, hcoord l f hf])
    fun i => by rw [startAct_apply_u, hfix]

include hκ hL in
/-- The start letter at `-w` undoes the start letter at `w`, when the letter fixes `w`. -/
private theorem startAct_neg_startAct (w : adjoinTuple L u)
    (hw : absVal (w : HahnSeries ℝ κ) ≤ F.radius) (w' : adjoinTuple L u)
    (hw' : absVal (w' : HahnSeries ℝ κ) ≤ F.radius) (hneg : w' = -w)
    (hfix : ∀ P s, startAct hR hF ht hu hc w hw P s w = P w)
    {P : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ} {s : Fin 1 → HahnSeries ℝ κ} (hP : IsPt P)
    (hs : absVal (s 0) ≤ 1) :
    startAct hR hF ht hu hc w' hw' (startAct hR hF ht hu hc w hw P s) s = P := by
  subst hneg
  exact startAct_eq_of_near hκ hL hR hF ht hu hc _ hw' (isPt_startAct hR hF ht hu hc w hw hP hs)
    hs (fun f hf => by
      rw [Valuation.map_sub_swap]
      exact absVal_startAct_sub_lt hR hF ht hu hc w hw hP hs f hf)
    (fun l f hf => by
      rw [startAct_apply_coord hR hF ht hu hc w hw hP hs l f hf, map_neg, hfix]
      split_ifs <;> ring)
    fun i => (startAct_apply_u hR hF ht hu hc w hw i).symm

include hκ hL in
/-- Acting by `t` and then by `s` is acting by `s + t`, when the letter fixes `w`. -/
private theorem startAct_startAct (w : adjoinTuple L u)
    (hw : absVal (w : HahnSeries ℝ κ) ≤ F.radius)
    (hfix : ∀ P s, startAct hR hF ht hu hc w hw P s w = P w)
    {P : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ} (hP : IsPt P) {s t : HahnSeries ℝ κ}
    (hs : absVal s ≤ 1) (htt : absVal t ≤ 1) :
    startAct hR hF ht hu hc w hw (startAct hR hF ht hu hc w hw P ![t]) ![s] =
      startAct hR hF ht hu hc w hw P ![s + t] := by
  have hs' : absVal ((![s] : Fin 1 → HahnSeries ℝ κ) 0) ≤ 1 := hs
  have ht' : absVal ((![t] : Fin 1 → HahnSeries ℝ κ) 0) ≤ 1 := htt
  have hst : absVal ((![s + t] : Fin 1 → HahnSeries ℝ κ) 0) ≤ 1 :=
    (Valuation.map_add _ _ _).trans (max_le hs htt)
  refine startAct_eq_of_near hκ hL hR hF ht hu hc w hw (isPt_startAct hR hF ht hu hc w hw hP ht')
    hs' (fun f hf => ?_) (fun l f hf => ?_) fun i => by rw [startAct_apply_u, startAct_apply_u]
  · rw [← sub_sub_sub_cancel_right _ _ (P f)]
    exact (Valuation.map_sub _ _ _).trans_lt
      (max_lt (absVal_startAct_sub_lt hR hF ht hu hc w hw hP hst f hf)
        (absVal_startAct_sub_lt hR hF ht hu hc w hw hP ht' f hf))
  · rw [startAct_apply_coord hR hF ht hu hc w hw hP hst l f hf,
      startAct_apply_coord hR hF ht hu hc w hw hP ht' l f hf, hfix]
    simp only [Matrix.cons_val_zero]
    split_ifs <;> ring

include hκ hL in
/-- A move by an automorphism `g` that adds `e` to `y_j`, fixes the other coordinates and `u`,
and moves the ring by less than `1`, read through an isometry `J` that is `Q` on `L(u)` with
`J(e) = Q(w) s`, is the start letter at `w`. -/
private theorem startAct_eq_of_moves (w : adjoinTuple L u)
    (hw : absVal (w : HahnSeries ℝ κ) ≤ F.radius) {Q Q' : adjoinTuple L u →ₐ[k] HahnSeries ℝ κ}
    {J g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {s e : HahnSeries ℝ κ} (hQ : IsPt Q)
    (hs : absVal s ≤ 1) (hJ : ∀ x, absVal (J x) = absVal x) (hQf : ∀ f : adjoinTuple L u, J f = Q f)
    (hQ'f : ∀ f : adjoinTuple L u, Q' f = J (g f))
    (hg1 : ∀ f ∈ C.ring, absVal (g f - f) < 1)
    (hgc : ∀ l, g (C.coord l) = C.coord l + if l = Sum.inr (Sum.inl j) then e else 0)
    (he : J e = Q w * s) (hgu : ∀ i, g (u i) = u i) :
    Q' = startAct hR hF ht hu hc w hw Q ![s] :=
  (startAct_eq_of_near hκ hL hR hF ht hu hc w hw (s := ![s]) hQ hs
    (fun f hf => by
      rw [hQ'f, ← hQf, ← map_sub, hJ]
      exact hg1 _ hf)
    (fun l f hf => by
      rw [hQ'f, hf, hgc, map_add, ← hf, hQf]
      split_ifs <;> simp [he])
    fun i => by
      rw [hQ'f, ← hQf]
      exact congrArg J (hgu i)).symm

end Letter

/-- **S0b, the start letter as additive action data.** Let `F` translate along the non-monomial
coordinate `y_j` of a monomial chart `C` of `L`, with `|y_j|` below its cap and positive radius `r`,
let `a` be Gauss of radii `1` over `L`, `u` Gauss of radii `(r, c, c)` over `L(a)`, and `φ` a start
family of `F` at `s₀ = u₀ a_{j₀}`. Every isometric family `Φ` over `(L(u), a)` with automorphism
`φ s₀` has additive action data at `j₀`: the letter `ℓ` is the start letter at `u₀` and `ℓi` the
start letter at `-u₀`. -/
theorem exists_additiveActionData_startFamily {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : Algebra.trdeg k L ≤ ℵ₀) (hLM : HasLM L) (hfull : IsFull L)
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (j₀ : Fin N) (ha : IsGaussTuple L a fun _ => 1)
    {u : Fin 3 → HahnSeries ℝ κ} {jT : ℕ} {T : Fin jT → HahnSeries ℝ κ} {C : Chart k κ}
    (hC : IsMonomialChart L C) (j : Fin C.c) {F : FormalFlow L}
    (hF : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) F.toAlgHom)
    (hcap : absVal (C.y j) < F.cap) (hr : 0 < F.radius) {c : ℝ≥0} (hc0 : 0 < c) (hc1 : c < 1)
    (hu : IsGaussTuple (adjoinTuple L a) u ![F.radius, c, c])
    {φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)}
    (h : IsStartFamily G L a u T C F φ (u 0 * a j₀))
    (Φ : Bridge.IsometricFamily (adjoinTuple L u) a) (hΦ : Φ.g = φ (u 0 * a j₀)) :
    Nonempty (AdditiveActionData Φ j₀) := by
  have hκ := isLarge_model h0 h1
  have hR := hC.toIsRegularLocalChart
  have hRK : (C.ring : Set (HahnSeries ℝ κ)) ⊆ L := hR.model.localRing_subset
  obtain ⟨hrc, ht⟩ :=
    FormalFlow.not_isTightAt_radius_of_isCoordinateTranslation h0 h1 hC j F hF hcap
  have hu' : IsGaussTuple L u ![F.radius, c, c] := hu.mono (le_adjoinTuple L a)
  have hc' : ∀ i, 0 < (![F.radius, c, c] : Fin 3 → ℝ≥0) i := fun i => by
    fin_cases i <;> simp [hr, hc0]
  have hc1' : ∀ i, (![F.radius, c, c] : Fin 3 → ℝ≥0) i < 1 := fun i => by
    fin_cases i <;> simp [F.radius_lt_one, hc1]
  have hs₀ : absVal (u 0 * a j₀) = F.radius := by
    rw [map_mul, hu.absVal_eq 0, ha.absVal_eq j₀]
    simp
  set w₀ : adjoinTuple L u := ⟨u 0, mem_adjoinTuple L u 0⟩ with hw₀def
  have hw₀ : absVal (w₀ : HahnSeries ℝ κ) ≤ F.radius := (hu'.absVal_eq 0).le
  have hw₀' : absVal ((-w₀ : adjoinTuple L u) : HahnSeries ℝ κ) ≤ F.radius :=
    (Valuation.map_neg _ _).trans_le hw₀
  obtain ⟨ℓ, hℓ⟩ := exists_henselianPointAction_startAct hκ hL hR hF ht hu' hc' hc1' w₀ hw₀
  obtain ⟨ℓi, hℓi⟩ := exists_henselianPointAction_startAct hκ hL hR hF ht hu' hc' hc1' (-w₀) hw₀'
  have hfix : ∀ P s, startAct hR hF ht hu' hc' w₀ hw₀ P s w₀ = P w₀ := fun _ _ =>
    startAct_apply_u hR hF ht hu' hc' _ hw₀ 0
  have hfix' : ∀ P s, startAct hR hF ht hu' hc' (-w₀) hw₀' P s (-w₀) = P (-w₀) := fun P s => by
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (startAct_apply_u hR hF ht hu' hc' _ hw₀' 0)
  have hgt : ∀ f ∈ C.ring, absVal (φ (u 0 * a j₀) f - f) < 1 := fun f hf => by
    rcases eq_or_ne f 0 with rfl | h0
    · simp
    exact (h.gradedTrivial _ hs₀.le f (subset_henselization _
      (le_adjoinTuple _ a (le_adjoinTuple L u (hRK hf)))) h0).trans_le (hR.model.absVal_le_one hf)
  have hgt' : ∀ f ∈ C.ring, absVal ((φ (u 0 * a j₀)).symm f - f) < 1 := fun f hf => by
    rw [← h.isometric (u 0 * a j₀) ((φ (u 0 * a j₀)).symm f - f), map_sub,
      RingEquiv.apply_symm_apply, Valuation.map_sub_swap]
    exact hgt f hf
  have hgc : ∀ l, φ (u 0 * a j₀) (C.coord l) =
      C.coord l + if l = Sum.inr (Sum.inl j) then u 0 * a j₀ else 0 := fun l => by
    have hl := hRK (Monomialization.IsRegularLocalChart.coord_mem hR l)
    have hamb : ((ofAmbient L (C.coord l) : L) : HahnSeries ℝ κ) = C.coord l := by
      rw [ofAmbient_of_mem hl]
    rw [h.act _ hs₀.le _ (Monomialization.IsRegularLocalChart.coord_mem hR l),
      ← FormalFlow.realizeVia_val]
    split_ifs with hjl
    · subst hjl
      have h1 : ofAmbient L (C.normalizer (Sum.inr (Sum.inl j))) = 1 := by
        rw [show C.normalizer (Sum.inr (Sum.inl j)) = 1 from rfl, ofAmbient_of_mem (one_mem L)]
        rfl
      have hx := hF.map_self
      rw [h1] at hx
      rw [FormalFlow.realizeVia_of_map_eq_add _ _ _ hx, map_one, one_mul,
        IntermediateField.algebraMap_apply, hamb]
    · rw [FormalFlow.realizeVia_of_map_eq_C _ _ _ (hF.map_other l hjl),
        IntermediateField.algebraMap_apply, hamb, add_zero]
  have hgci : ∀ l, (φ (u 0 * a j₀)).symm (C.coord l) =
      C.coord l + if l = Sum.inr (Sum.inl j) then -(u 0 * a j₀) else 0 := fun l => by
    rw [RingEquiv.symm_apply_eq, map_add, hgc]
    split_ifs <;> simp [h.fix_u, h.fix_a]
  have hgui : ∀ i, (φ (u 0 * a j₀)).symm (u i) = u i := fun i => by
    rw [RingEquiv.symm_apply_eq, h.fix_u]
  have hft : Φ.flow true = φ (u 0 * a j₀) := hΦ
  have hff : Φ.flow false = (φ (u 0 * a j₀)).symm := congrArg RingEquiv.symm hΦ
  refine ⟨⟨ℓ, ℓi, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `act_eq`: a move by `g` or `g⁻¹` is the start letter at `u₀` or `-u₀`
    rintro b a' Q Q' hQ ⟨J, hJ, hJQ, hJa, hJQ'⟩
    have hQf : ∀ f : adjoinTuple L u, J f = Q f := fun f => by
      simpa only [ofAmbient_coe] using hJQ f f.2
    have hQ'f : ∀ f : adjoinTuple L u, Q' f = J (Φ.flow b f) := fun f => by
      simpa only [ofAmbient_coe] using hJQ' f f.2
    have ha' : absVal (a' j₀) ≤ 1 := by
      rw [← hJa j₀, (hJ : ∀ x, absVal (J x) = absVal x)]
      exact (ha.absVal_eq j₀).le
    have hJu : J (u 0) = Q w₀ := hQf w₀
    cases b
    · show Q' = ℓi.act Q ![a' j₀]
      rw [hff] at hQ'f
      rw [hℓi]
      exact startAct_eq_of_moves hκ hL hR hF ht hu' hc' (-w₀) hw₀' hQ ha' hJ hQf hQ'f hgt' hgci
        (by rw [map_neg, map_mul, hJu, hJa, map_neg, neg_mul]) hgui
    · show Q' = ℓ.act Q ![a' j₀]
      rw [hft] at hQ'f
      rw [hℓ]
      exact startAct_eq_of_moves hκ hL hR hF ht hu' hc' w₀ hw₀ hQ ha' hJ hQf hQ'f hgt hgc
        (by rw [map_mul, hJu, hJa]) (h.fix_u _)
  · intro P s hP hs
    rw [hℓ]
    exact sameGraded_startAct hR hF ht hu' hc' w₀ hw₀ hP (hs 0)
  · intro P s hP hs
    rw [hℓ, hℓi]
    exact ⟨startAct_neg_startAct hκ hL hR hF ht hu' hc' w₀ hw₀ (-w₀) hw₀' rfl hfix hP (hs 0),
      startAct_neg_startAct hκ hL hR hF ht hu' hc' (-w₀) hw₀' w₀ hw₀ (neg_neg w₀).symm hfix' hP
        (hs 0)⟩
  · intro P s t hP hs htt
    rw [hℓ, startAct_startAct hκ hL hR hF ht hu' hc' w₀ hw₀ hfix hP hs htt]
    exact Charts.IsNear.refl _
  · -- `ne`: the letter at `a_{j₀}` is the point of `u₀ a_{j₀}` on the ring, with slack at `r`
    rw [hℓ]
    rintro ⟨ϑ, hϑ, hnear⟩
    have hP : IsPt (adjoinTuple L u).val := fun _ => rfl
    have ha1 : absVal ((![a j₀] : Fin 1 → HahnSeries ℝ κ) 0) ≤ 1 := (ha.absVal_eq j₀).le
    have hb1 : absVal (u 0 * a j₀) < 1 := hs₀.trans_lt F.radius_lt_one
    set Q := startAct hR hF ht hu' hc' w₀ hw₀ (adjoinTuple L u).val ![a j₀] with hQ
    have hQ₀ : ∀ f : C.ring, (Q.comp (IntermediateField.inclusion (le_adjoinTuple L u)))
        (ofAmbient L f) = IsCoordinateTranslation.point hR hF hb1 f :=
      restrict_eq_point hR hF hb1 (fun f => by
        rw [ofAmbient_of_mem (hRK f.2)]
        exact absVal_startAct_sub_lt hR hF ht hu' hc' w₀ hw₀ hP ha1
          ⟨f, le_adjoinTuple L u (hRK f.2)⟩ f.2)
        fun l f hf => startAct_apply_coord hR hF ht hu' hc' w₀ hw₀ hP ha1 l
          (IntermediateField.inclusion (le_adjoinTuple L u) f) hf
    have hub : IsGaussTuple L (fun _ : Fin 1 => u 0 * a j₀) fun _ => F.radius :=
      isGaussTuple_mul_of_isGaussTuple j₀ (ha.absVal_eq j₀) (u₀ := u 0) (r := F.radius)
        (hu.comp (f := fun _ : Fin 1 => (0 : Fin 3)) fun _ _ _ => Subsingleton.elim _ _)
    have hslack : ∀ (f : C.ring) e, e ≠ 0 → absVal (seriesCoeff L F.toAlgHom e f) *
        F.radius ^ e ≤ ϑ * absVal (f : HahnSeries ℝ κ) := fun f e he => by
      refine (absVal_seriesCoeff_mul_le_point_sub hR hF hb1 hub f he).trans ?_
      rw [← hQ₀ f, ofAmbient_of_mem (hRK f.2)]
      exact hnear ⟨f, le_adjoinTuple L u (hRK f.2)⟩
    obtain ⟨s, hrs, hsc, hs⟩ := exists_isNormNonincreasingAt_gt_of_slack
      (hasGaussElements_of_isLarge hκ) hLM hfull hC F hF hϑ hrc hslack
    exact absurd ((F.isNormNonincreasingAt_iff hsc).1 hs) (not_le.2 hrs)

end Singularity.Charts.Letter
