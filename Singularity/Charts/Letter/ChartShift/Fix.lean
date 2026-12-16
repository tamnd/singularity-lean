/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.MonomialChart
import Singularity.Charts.Letter.ChartShift.Cover
import Singularity.Charts.Letter.Defs

/-!
# Translates along a non-monomial coordinate fix an adjoined Gauss tuple

This is the second half of the chart shift that fixes an adjoined tuple, item B3.1c of block B3
of round R1 of Statement C (issue #1435). Let `C` be a monomial chart of `K` and `P`, `Q` two
`k`-algebra maps `K → Ω`. If `Q` agrees with `P` on the monomial coordinates `z` and the residue
coordinates `w` of `C`, then it agrees with `P` on every element of `K` that lies in the field
`k(z, w)`: the elements of `K` on which `Q` and `P` agree form a subfield of `K`. A translate along
a non-monomial coordinate `y_j` moves only `y_j`. So it fixes every entry of a tuple `T` that lies
in `k(z, w)`, and `Charts.Letter.exists_chart_covers` gives such a chart of `K₀(T)`.

## Main results

* `Singularity.Charts.Letter.eq_of_mem_zwField`: two maps that agree on `z` and `w` agree on
  `k(z, w)`.
* `Singularity.Charts.Letter.eq_of_coord_eq_add`: a map that agrees with `P` on every coordinate
  except `y_j` agrees with `P` on `k(z, w)`.
* `Singularity.Charts.Letter.existsChartShiftFixingAdjoinedTuple`: the statement
  `Singularity.Charts.Letter.ExistsChartShiftFixingAdjoinedTuple` of item B3.1c.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The coordinates `z` and `w` of a monomial chart of `K` lie in `K`, so the field `k(z, w)` lies
in `K`. -/
theorem zwField_le_of_isMonomialChart {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart K C) : C.zwField ∅ ≤ K :=
  zwField_le_of_mem (fun i => hC.model.localRing_subset (hC.z_mem i))
    fun i => hC.model.localRing_subset (hC.w_mem i)

/-- Two `k`-algebra maps `P`, `Q` from `K` to `Ω` that agree on the coordinates `z` and `w` of a
monomial chart `C` of `K` agree on every element of `K` in the field `k(z, w)`. The elements of
`K` on which they agree form a subfield `E` of `K` that contains `z` and `w`, so `k(z, w)` lies in
the image of `E` in `Ω`. -/
theorem eq_of_mem_zwField {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart K C) {P Q : K →ₐ[k] HahnSeries ℝ κ}
    (hz : ∀ i (f : K), (f : HahnSeries ℝ κ) = C.z i → Q f = P f)
    (hw : ∀ i (f : K), (f : HahnSeries ℝ κ) = C.w i → Q f = P f)
    (f : K) (hf : (f : HahnSeries ℝ κ) ∈ C.zwField ∅) : Q f = P f := by
  let E : IntermediateField k K :=
    { AlgHom.equalizer Q P with
      inv_mem' := fun x (hx : Q x = P x) => by
        show Q x⁻¹ = P x⁻¹
        rw [map_inv₀, map_inv₀, hx] }
  have hK := zwField_le_of_isMonomialChart hC
  have hle : C.zwField ∅ ≤ E.map K.val := by
    refine zwField_le_of_mem (fun i => ?_) fun i => ?_
    · exact (IntermediateField.mem_map _).2
        ⟨⟨C.z i, hK (mem_zwField_of_z i rfl)⟩, hz i _ rfl, rfl⟩
    · exact (IntermediateField.mem_map _).2
        ⟨⟨C.w i, hK (mem_zwField_of_w i rfl)⟩, hw i _ rfl, rfl⟩
  obtain ⟨x, hx, hxf⟩ := (IntermediateField.mem_map _).1 (hle hf)
  obtain rfl : x = f := Subtype.ext hxf
  exact hx

/-- A `k`-algebra map `Q : K → Ω` that agrees with `P` on every coordinate of a monomial chart `C`
of `K` except the non-monomial coordinate `y_j`, which it moves by `b`, agrees with `P` on every
element of `K` in the field `k(z, w)`. -/
theorem eq_of_coord_eq_add {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart K C) (j : Fin C.c) {P Q : K →ₐ[k] HahnSeries ℝ κ} {b : HahnSeries ℝ κ}
    (hQ : ∀ l (f : K), (f : HahnSeries ℝ κ) = C.coord l →
      Q f = P f + if l = Sum.inr (Sum.inl j) then b else 0)
    (f : K) (hf : (f : HahnSeries ℝ κ) ∈ C.zwField ∅) : Q f = P f :=
  eq_of_mem_zwField hC (fun i f h => by simpa using hQ (Sum.inl i) f h)
    (fun i f h => by simpa using hQ (Sum.inr (Sum.inr i)) f h) f hf

/-- B3.1c. On `K = K₀(T)`, for a Gauss tuple `T` of nonzero elements over `K₀` and `cork K > 0`,
there is a monomial chart `C` of `K` and a non-monomial coordinate `y_j` of `C` such that every
translate `Q` of a point `P` along `y_j` by `b` with `|b| < 1` and the leading terms of `P` fixes
every `T i`. -/
def ExistsChartShiftFixingAdjoinedTuple : Prop := Bridge.StandingHypotheses₁.{u} fun k κ _ =>
  ∀ (K₀ : IntermediateField k (HahnSeries ℝ κ)) (jT : ℕ) (T : Fin jT → HahnSeries ℝ κ),
    Algebra.EssFiniteType k K₀ → IsGaussTuple K₀ T (fun i => absVal (T i)) → (∀ i, T i ≠ 0) →
    HasLMAtAllEmbeddings K₀ →
    ∀ K : IntermediateField k (HahnSeries ℝ κ), K = adjoinTuple K₀ T →
      Monomialization.IsFunctionFieldIn K → HasLM K → IsFull K → 0 < Monomialization.corank K →
      ∃ (C : Chart k κ) (_ : IsMonomialChart K C) (j : Fin C.c),
        ∀ (P Q : K →ₐ[k] HahnSeries ℝ κ) (b : HahnSeries ℝ κ), IsPt P → absVal b < 1 →
          IsTranslate C j P b Q → SameGraded P Q → ∀ i (f : K), (f : _) = T i → Q f = P f

/-- Item B3.1c: the chart of `Charts.Letter.exists_chart_covers` has a non-monomial coordinate
`y_j`, and a translate along `y_j` agrees with the point on `k(z, w)`, which contains every
`T i` (`Charts.Letter.eq_of_coord_eq_add`). -/
theorem existsChartShiftFixingAdjoinedTuple : ExistsChartShiftFixingAdjoinedTuple := by
  intro k κ p _ _ _ _ _ _ _ _ _ K₀ jT T hK₀ hT hT0 hLM₀ K hK _ _ _ hc
  subst hK
  obtain ⟨C, hC, hc', hTC⟩ := exists_chart_covers hK₀ hT hT0 hLM₀ hc
  refine ⟨C, hC, ⟨0, hc'⟩, fun P Q b _ _ hQ _ i f hf => ?_⟩
  exact eq_of_coord_eq_add hC ⟨0, hc'⟩ hQ.2 f (hf ▸ hTC i)

end Singularity.Charts.Letter
