/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.HenselRoot
import Singularity.Charts.Letter.StartLetter

/-!
# The start letter is a Henselian point action

The start letter `startAct` of `Charts.Letter.StartLetter` is Henselian, in the sense of
`Charts.Letter.IsHenselianAt`, at each `u_i` with `|u_i| ≤ 1` and at each element of the ring `R`
of the chart. At `u_i` it is the point itself, and at a coordinate it is the point plus `w X` at
`y_j`, so these are polynomials in `X`. The ring `R` is the local ring of `k[z, θ]` for a simple
root `θ` of a monic polynomial over `k[z]`, so `Charts.Letter.hensRes_of_root` covers `θ`. The
generators of the model of the chart and the entries of `u` generate the unit ball of `L(u)`, so
the start letter is a Henselian point action.

## Main results

* `Charts.Letter.isHenselianAt_startAct_u`: at `u_i`.
* `Charts.Letter.isHenselianAt_startAct_of_mem_ring`: on the ring of the chart.
* `Charts.Letter.exists_henselianPointAction_startAct`: the Henselian point action.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

open Monomialization HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {j : Fin C.c}
  {F : FormalFlow L} {d : ℕ} {u : Fin d → HahnSeries ℝ κ} {c : Fin d → ℝ≥0}

variable (u) in
/-- An element of the ring of the chart, in the unit ball of `L(u)`. -/
private def ringBall (hC : IsRegularLocalChart L C) {a : HahnSeries ℝ κ} (ha : a ∈ C.ring) :
    unitBall (adjoinTuple L u) :=
  ⟨⟨a, le_adjoinTuple L u (hC.model.localRing_subset ha)⟩,
    (Valuation.mem_integer_iff _ _).2 (hC.model.absVal_le_one ha)⟩

section Hensel

variable (hC : IsRegularLocalChart L C)
  (hF : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) F.toAlgHom)
  (ht : ¬ IsTightAt L F.toAlgHom F.radius) (hu : IsGaussTuple L u c) (hc : ∀ i, 0 < c i)
  (w : adjoinTuple L u) (hw : absVal (w : HahnSeries ℝ κ) ≤ F.radius)

/-- At a coordinate the start letter is a polynomial in `X` with residue the coordinate. -/
private theorem hensRes_coord (l : C.Idx) : HensRes (startAct hC hF ht hu hc w hw)
    (ringBall u hC (Monomialization.IsRegularLocalChart.coord_mem hC l)) := by
  have hl := Monomialization.IsRegularLocalChart.coord_mem hC l
  have hw1 : absVal (w : HahnSeries ℝ κ) < 1 := hw.trans_lt F.radius_lt_one
  have hwb : w ∈ unitBall (adjoinTuple L u) := (Valuation.mem_integer_iff _ _).2 hw1.le
  set r : MvPolynomial (Fin 1) (unitBall (adjoinTuple L u)) := MvPolynomial.C (ringBall u hC hl) +
    if l = Sum.inr (Sum.inl j) then MvPolynomial.C ⟨w, hwb⟩ * MvPolynomial.X 0 else 0 with hr
  refine ⟨fun π => π r, r, isHenselFun_apply r, ?_, fun P s hP hs => ?_⟩
  · rw [hr, add_sub_cancel_left]
    split_ifs
    · exact Ideal.mul_mem_right _ _ (C_mem_ballCIdeal hw1)
    · exact zero_mem _
  · rw [startAct_apply_coord hC hF ht hu hc w hw hP (hs 0) l (ringBall u hC hl) rfl, hr]
    beta_reduce
    rw [evalPt_apply]
    split_ifs <;> simp

/-- **The Hensel root.** For a simple root `θ ∈ R` of a polynomial `f` over `k[z]`, the start
letter has a Henselian residue at `θ`. -/
private theorem hensRes_root {θ : HahnSeries ℝ κ} (hθ : θ ∈ C.ring)
    {f : Polynomial (Algebra.adjoin k (Set.range C.coord))} (hf0 : Polynomial.aeval θ f = 0)
    (hf1 : absVal (Polynomial.aeval θ (Polynomial.derivative f)) = 1) :
    HensRes (startAct hC hF ht hu hc w hw) (ringBall u hC hθ) := by
  have hind := Monomialization.IsRegularLocalChart.algebraicIndependent_coord hC
  have hval : ∀ q : Polynomial (Algebra.adjoin k (Set.range C.coord)),
      (q.map hind.repr.toRingHom).eval₂ (MvPolynomial.aeval C.coord).toRingHom θ =
        Polynomial.aeval θ q := fun q => by
    rw [Polynomial.eval₂_map, show (MvPolynomial.aeval C.coord).toRingHom.comp
      hind.repr.toRingHom = algebraMap (Algebra.adjoin k (Set.range C.coord)) _ from
        RingHom.ext hind.aeval_repr, Polynomial.aeval_def]
  refine hensRes_of_root
    (fun l => ringBall u hC (Monomialization.IsRegularLocalChart.coord_mem hC l))
    (hensRes_coord hC hF ht hu hc w hw) (f := f.map hind.repr.toRingHom) ((hval f).trans hf0) ?_
    (fun P s hP hs x => isPt_startAct hC hF ht hu hc w hw hP (hs 0) x)
    fun P s hP hs => absVal_startAct_sub_lt hC hF ht hu hc w hw hP (hs 0) _ hθ
  rw [Polynomial.derivative_map]
  exact (congrArg absVal (hval _)).trans hf1

/-- The start letter is Henselian at each `u_i` with `|u_i| ≤ 1`. -/
theorem isHenselianAt_startAct_u (i : Fin d) (hu1 : absVal (u i) ≤ 1) :
    IsHenselianAt (startAct hC hF ht hu hc w hw) ⟨u i, mem_adjoinTuple L u i⟩ := by
  have hb : (⟨u i, mem_adjoinTuple L u i⟩ : adjoinTuple L u) ∈ unitBall (adjoinTuple L u) :=
    (Valuation.mem_integer_iff _ _).2 hu1
  refine ⟨fun π => π (MvPolynomial.C ⟨_, hb⟩), MvPolynomial.C ⟨_, hb⟩, isHenselFun_apply _,
    fun P s _ _ => ?_⟩
  rw [startAct_apply_u]
  beta_reduce
  rw [evalPt_apply]
  simp

/-- The start letter is Henselian at each element of the ring of the chart: at the coordinates it
is a polynomial in `X`, at the étale generator `θ` it is the Hensel root, and on the ring it is a
quotient by a unit. -/
theorem isHenselianAt_startAct_of_mem_ring (x : adjoinTuple L u)
    (hx : (x : HahnSeries ℝ κ) ∈ C.ring) :
    IsHenselianAt (startAct hC hF ht hu hc w hw) x := by
  obtain ⟨θ, hθ, f, -, hf0, hf1, hR⟩ :=
    Monomialization.IsRegularLocalChart.exists_monic_root hC
  rw [hR] at hx
  refine isHenselianAt_of_mem_localRing (fun a ha => hensRes_of_mem_adjoin ?_ ha) x hx
  rintro _ (rfl | ⟨l, rfl⟩)
  · exact ⟨ringBall u hC hθ, rfl, hensRes_root hC hF ht hu hc w hw hθ hf0 hf1⟩
  · exact ⟨_, rfl, hensRes_coord hC hF ht hu hc w hw l⟩

end Hensel

/-- **Generators of `L(u)`.** The generators of the model of `C`, which lie in its ring, and the
entries of `u` form a unit-ball generating set of `L(u)` when `|u_i| ≤ 1`. -/
theorem exists_isUnitBallGenerating_adjoinTuple (hC : IsRegularLocalChart L C)
    (hu1 : ∀ i, absVal (u i) ≤ 1) :
    ∃ A : Finset (adjoinTuple L u), IsUnitBallGenerating (adjoinTuple L u) A ∧
      ∀ a ∈ A, (a : HahnSeries ℝ κ) ∈ C.ring ∨ ∃ i, (a : HahnSeries ℝ κ) = u i := by
  classical
  obtain ⟨T, hT⟩ := hC.model.1
  have hTR : ∀ t ∈ T, t ∈ C.ring := fun t ht =>
    ⟨t, hT ▸ Algebra.subset_adjoin ht, 1, one_mem _, map_one _, (div_one t).symm⟩
  have hTK : ∀ t ∈ T, t ∈ adjoinTuple L u := fun t ht =>
    le_adjoinTuple L u (hC.model.localRing_subset (hTR t ht))
  set A : Finset (adjoinTuple L u) := T.attach.image (fun t => ⟨t.1, hTK t.1 t.2⟩) ∪
    Finset.univ.image fun i => ⟨u i, mem_adjoinTuple L u i⟩ with hAd
  have hA : ∀ a ∈ A, (a : HahnSeries ℝ κ) ∈ C.ring ∨ ∃ i, (a : HahnSeries ℝ κ) = u i := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha
      exact Or.inl (hTR t.1 t.2)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact Or.inr ⟨i, rfl⟩
  refine ⟨A, ⟨fun a ha => ?_, fun z => ?_⟩, hA⟩
  · rcases hA a ha with h | ⟨i, h⟩
    · exact hC.model.absVal_le_one h
    · rw [h]
      exact hu1 i
  set E := IntermediateField.adjoin k (A : Set (adjoinTuple L u)) with hEd
  have hAE : ∀ a ∈ A, (a : HahnSeries ℝ κ) ∈ E.map (adjoinTuple L u).val := fun a ha =>
    ⟨a, IntermediateField.subset_adjoin k _ ha, rfl⟩
  have hle : adjoinTuple L u ≤ E.map (adjoinTuple L u).val := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun f hf => ?_) ?_)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 f hf
      have hmod : C.model ≤ (E.map (adjoinTuple L u).val).toSubalgebra := by
        rw [← hT]
        exact Algebra.adjoin_le fun t ht => hAE _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩))
      exact div_mem (hmod ha) (hmod hb)
    · rintro _ ⟨i, rfl⟩
      exact hAE _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨z', hz', hzz⟩ := hle z.2
  obtain ⟨a, ha, b, hb, hab⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (show z ∈ E from Subtype.ext hzz ▸ hz')
  rcases eq_or_ne b 0 with hb0 | hb0
  · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
    rw [hab, hb0, div_zero, zero_div]
  · exact ⟨a, ha, b, hb, hb0, hab⟩

/-- **The start letter is a Henselian point action.** It is Henselian at the generators of
`exists_isUnitBallGenerating_adjoinTuple`, keeps the graded pieces at the inclusion and a Gauss
parameter of radius `1`, and `y_j` is a nonzero element of `L` with `|y_j| < 1`. -/
theorem exists_henselianPointAction_startAct (hκ : IsLarge k κ)
    (hL : Algebra.trdeg k L ≤ Cardinal.aleph0) (hC : IsRegularLocalChart L C)
    (hF : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) F.toAlgHom)
    (ht : ¬ IsTightAt L F.toAlgHom F.radius) (hu : IsGaussTuple L u c) (hc : ∀ i, 0 < c i)
    (hc1 : ∀ i, c i < 1) (w : adjoinTuple L u) (hw : absVal (w : HahnSeries ℝ κ) ≤ F.radius) :
    ∃ ℓ : HenselianPointAction (adjoinTuple L u) 1, ℓ.act = startAct hC hF ht hu hc w hw := by
  have hu1 : ∀ i, absVal (u i) ≤ 1 := fun i => (hu.absVal_eq i).trans_le (hc1 i).le
  obtain ⟨A, hA, hAR⟩ := exists_isUnitBallGenerating_adjoinTuple hC hu1
  obtain ⟨s₀, hs₀⟩ := (hκ _ (trdeg_adjoinTuple_le_aleph0 hL u)).2 1 one_pos 1 fun _ => one_pos
  have hy : C.y j ≠ 0 :=
    (Monomialization.IsRegularLocalChart.algebraicIndependent_coord hC).ne_zero
      (Sum.inr (Sum.inl j))
  refine exists_henselianPointAction_of_isHenselianAt
    ⟨⟨C.y j, le_adjoinTuple L u (hC.model.localRing_subset (hC.y_mem j))⟩,
      fun h => hy (congrArg Subtype.val h), hC.absVal_y_lt_one j⟩ hs₀
    (sameGraded_startAct hC hF ht hu hc w hw (fun _ => rfl) (hs₀.absVal_eq 0).le) hA
    fun x hx => ?_
  rcases hAR x hx with h | ⟨i, h⟩
  · exact isHenselianAt_startAct_of_mem_ring hC hF ht hu hc w hw x h
  · obtain rfl : x = ⟨u i, mem_adjoinTuple L u i⟩ := Subtype.ext h
    exact isHenselianAt_startAct_u hC hF ht hu hc w hw i (hu1 i)

end Singularity.Charts.Letter
