/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.Proof.PushCoord
import Singularity.Monomialization.Chart.AdjunctionCentre
import Singularity.Monomialization.Chart.GaussChart
import Singularity.Monomialization.Chart.Transfer

/-!
# The pushed chart is a regular local chart

Let `C` be a regular local chart of a field `K ⊆ Ω = HahnSeries ℝ κ`, let `u ∈ Ω` be
transcendental over `K` with `|u| < 1`, and let `Q : K(u) → Ω` be a `k`-embedding with `Q u = u`.
The embedding need not keep absolute values. Assume only that on the ring of `C` it keeps the
closed unit ball and the open unit ball: `|Q f| ≤ 1`, and `|Q f| < 1` exactly when `|f| < 1`.

The pushed chart `Cu` has the model `Q(A)[Q z, u]` for the affine model `A` of `C`, the monomial
coordinates `(Q z, u)`, the non-monomial coordinates `Q y` and the residue coordinates `Q w`. It
is the Gauss chart `gaussChart S₀ u` of the image chart `S₀ = Q(C)`. This file shows that `Cu` is
a regular local chart of the image field `Q(K(u))` (`Charts.isRegularLocalChart_pushChart`).

## Main declarations

* `Charts.pushField`: the image `Q(K)` of `K`.
* `Charts.pushImageChart`: the image chart `Q(C)`, with model `Q(A)`.
* `Charts.pushChart`: the pushed chart `Cu`.
* `Charts.fieldRange_eq_adjoinOne`: `Q(K(u)) = Q(K)(u)`.
* `Charts.isRegularLocalChart_pushChart`: the pushed chart is a regular local chart of `Q(K(u))`.

## Proof outline

On the ring of `C`, `Q` maps units to elements of absolute value `1`, so it maps the ring of `C`
onto the ring of `Q(C)`, and an element of `Q(A)` of absolute value less than `1` is the image of
one in the maximal ideal `(z, y)` of `C`. This gives (C1) for `Cu` as in the proof for Gauss
extensions. The residue map of `C` factors through the residue field of `C`, so
`residue f ↦ residue (Q f)` is a `k`-embedding of that field into `κ`; it carries (C3) from `C`
to `Cu`. The count `r + 1 + c + s = trdeg_k K(u)` holds since `u` is transcendental over `K`.

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ}

theorem adjoinTuple_eq_adjoinOne : adjoinTuple K ![u] = adjoinOne K u := by
  unfold adjoinOne adjoinTuple
  congr 2
  ext x
  simp

variable (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) {C : Chart k κ}
  (hC : IsRegularLocalChart K C)

/-- The image `Q(K)` of `K`. -/
noncomputable def pushField : IntermediateField k (HahnSeries ℝ κ) :=
  (Q.comp (IntermediateField.inclusion (le_adjoinTuple K ![u]))).fieldRange

/-- `Q` on the affine model of `C`. -/
noncomputable def pushModelHom : C.model →ₐ[k] HahnSeries ℝ κ :=
  Q.comp (Subalgebra.inclusion (T := (adjoinTuple K ![u]).toSubalgebra)
    fun _ ha => le_adjoinTuple K ![u] (hC.model.2.1 ha))

/-- The image chart `Q(C)`: the model `Q(A)` and the coordinates `Q z`, `Q y`, `Q w`. -/
noncomputable def pushImageChart : Chart k κ where
  model := (pushModelHom Q hC).range
  r := C.r
  c := C.c
  s := C.s
  z i := Q ⟨C.z i, le_adjoinTuple K ![u] (hC.model.localRing_subset (hC.z_mem i))⟩
  y j := Q ⟨C.y j, le_adjoinTuple K ![u] (hC.model.localRing_subset (hC.y_mem j))⟩
  w l := Q ⟨C.w l, le_adjoinTuple K ![u] (hC.model.localRing_subset (hC.w_mem l))⟩

/-- The pushed chart `Cu`: the model `Q(A)[Q z, u]`, the monomial coordinates `(Q z, u)`, the
non-monomial coordinates `Q y` and the residue coordinates `Q w`. -/
noncomputable def pushChart : Chart k κ :=
  gaussChart (pushImageChart Q hC) u

variable {Q}

theorem pushModelHom_apply (a : C.model) :
    pushModelHom Q hC a = Q ⟨a, le_adjoinTuple K ![u] (hC.model.2.1 a.2)⟩ :=
  rfl

variable (hv : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C.ring →
  absVal (Q f) ≤ 1 ∧ (absVal (Q f) < 1 ↔ absVal (f : HahnSeries ℝ κ) < 1))
include hv

theorem absVal_push_eq_one {s : adjoinTuple K ![u]} (hs : (s : HahnSeries ℝ κ) ∈ C.ring)
    (hs1 : absVal (s : HahnSeries ℝ κ) = 1) : absVal (Q s) = 1 :=
  le_antisymm (hv s hs).1 (not_lt.1 fun h => ((hv s hs).2.1 h).ne hs1)

/-- The model `Q(A)` is an affine model of `Q(K)`. -/
theorem isAffineModelIn_pushImageChart :
    IsAffineModelIn (pushField Q) (pushImageChart Q hC).model := by
  refine ⟨?_, ?_, fun f hf => ?_, ?_⟩
  · show (pushModelHom Q hC).range.FG
    rw [← Algebra.map_top]
    exact ((Subalgebra.fg_top _).2 hC.model.1).map _
  · intro x hx
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hx
    exact AlgHom.mem_fieldRange.2 ⟨⟨a, hC.model.2.1 a.2⟩, rfl⟩
  · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hC.model.2.2.1 x x.2
    refine ⟨_, (AlgHom.mem_range _).2 ⟨⟨a, ha⟩, rfl⟩, _, (AlgHom.mem_range _).2 ⟨⟨b, hb⟩, rfl⟩,
      (map_ne_zero Q).2 fun h => hb0 (congrArg Subtype.val h), ?_⟩
    rw [pushModelHom_apply, pushModelHom_apply, ← map_div₀]
    exact congrArg Q (Subtype.ext hx)
  · intro x hx
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hx
    exact (hv _ (mem_localRing_of_mem a.2)).1

/-- `Q` maps the ring of `C` into the ring of `Q(C)`. -/
theorem push_mem_ring {f : adjoinTuple K ![u]} (hf : (f : HahnSeries ℝ κ) ∈ C.ring) :
    Q f ∈ (pushImageChart Q hC).ring := by
  obtain ⟨a, ha, s, hs, hs1, hfe⟩ := hf
  refine ⟨_, (AlgHom.mem_range _).2 ⟨⟨a, ha⟩, rfl⟩, _, (AlgHom.mem_range _).2 ⟨⟨s, hs⟩, rfl⟩,
    absVal_push_eq_one hv (s := ⟨s, _⟩) (mem_localRing_of_mem hs) hs1, ?_⟩
  rw [pushModelHom_apply, pushModelHom_apply, ← map_div₀]
  exact congrArg Q (Subtype.ext hfe)

/-- Every element of the ring of `Q(C)` is the image of an element of the ring of `C`. -/
theorem exists_push_eq_of_mem_ring {g : HahnSeries ℝ κ} (hg : g ∈ (pushImageChart Q hC).ring) :
    ∃ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C.ring ∧ Q f = g := by
  obtain ⟨a', ha', s', hs', hs1, rfl⟩ := hg
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 ha'
  obtain ⟨s, rfl⟩ := (AlgHom.mem_range _).1 hs'
  have hs : absVal (s : HahnSeries ℝ κ) = 1 := le_antisymm (hC.model.2.2.2 s s.2)
    (not_lt.1 fun h => ((hv ⟨s, le_adjoinTuple K ![u] (hC.model.2.1 s.2)⟩
      (mem_localRing_of_mem s.2)).2.2 h).ne hs1)
  have hmem : (a : HahnSeries ℝ κ) / s ∈ C.ring := ⟨a, a.2, s, s.2, hs, rfl⟩
  refine ⟨⟨a, le_adjoinTuple K ![u] (hC.model.2.1 a.2)⟩ /
    ⟨s, le_adjoinTuple K ![u] (hC.model.2.1 s.2)⟩, ?_, ?_⟩
  · rw [IntermediateField.coe_div]
    exact hmem
  · rw [map_div₀]
    rfl

omit hv in
/-- `Q(K(u)) = Q(K)(u)`. -/
theorem fieldRange_eq_adjoinOne (hQu : Q (adjoinParam K u) = u) :
    Q.fieldRange = adjoinOne (pushField Q) u := by
  refine le_antisymm (fun y hy => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · obtain ⟨⟨x, hx⟩, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    clear hy
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · exact le_adjoinOne _ u (AlgHom.mem_fieldRange.2 ⟨⟨x, hx⟩, rfl⟩)
      · obtain rfl := Fin.fin_one_eq_zero i
        show Q (adjoinParam K u) ∈ _
        rw [hQu]
        exact mem_adjoinOne_self
    | algebraMap c =>
      rw [show (⟨algebraMap k _ c, _⟩ : adjoinTuple K ![u]) = algebraMap k _ c from rfl,
        AlgHom.commutes]
      exact IntermediateField.algebraMap_mem _ c
    | add x y hx hy ihx ihy =>
      rw [show (⟨x + y, _⟩ : adjoinTuple K ![u]) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [show (⟨x * y, _⟩ : adjoinTuple K ![u]) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
      exact mul_mem ihx ihy
    | inv x hx ihx =>
      rw [show (⟨x⁻¹, _⟩ : adjoinTuple K ![u]) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
      exact inv_mem ihx
  · rintro _ (hx | ⟨_, rfl⟩)
    · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · exact AlgHom.mem_fieldRange.2 ⟨adjoinParam K u, hQu⟩

/-- The residue map of `C` followed by `Q`: `residue f ↦ residue (Q f)`, a `k`-embedding of the
residue field of `C` into `κ`. -/
theorem exists_residue_push :
    ∃ ρ : residueFieldIn hC.model.2.2.2 →ₐ[k] κ, ∀ (f : adjoinTuple K ![u])
      (hf : (f : HahnSeries ℝ κ) ∈ C.ring),
      ρ ⟨residue (f : HahnSeries ℝ κ), (AlgHom.mem_range _).2 ⟨⟨f, hf⟩, rfl⟩⟩ = residue (Q f) := by
  have hA := hC.model.2.2.2
  have hA₀ := (isAffineModelIn_pushImageChart hC hv).2.2.2
  let Qr : localRing C.model →ₐ[k] localRing (pushImageChart Q hC).model :=
    (Q.comp (Subalgebra.inclusion (T := (adjoinTuple K ![u]).toSubalgebra)
      fun _ hf => le_adjoinTuple K ![u] (hC.model.localRing_subset hf))).codRestrict _
      fun f => push_mem_ring hC hv (f := ⟨f, _⟩) f.2
  let ψ := (residueHom hA₀).comp Qr
  have hker : ∀ a ∈ RingHom.ker (residueHom hA), ψ a = 0 := fun a ha =>
    (residueHom_eq_zero_iff hA₀).2 ((hv ⟨a, le_adjoinTuple K ![u] (hC.model.localRing_subset a.2)⟩
      a.2).2.2 ((residueHom_eq_zero_iff hA).1 ha))
  refine ⟨(Ideal.Quotient.liftₐ _ ψ hker).comp
    (Ideal.quotientKerEquivRange (residueHom hA)).symm.toAlgHom, fun f hf => ?_⟩
  have h : (Ideal.quotientKerEquivRange (residueHom hA)).symm
      ⟨residue (f : HahnSeries ℝ κ), (AlgHom.mem_range _).2 ⟨⟨f, hf⟩, rfl⟩⟩ =
      Ideal.Quotient.mk _ ⟨f, hf⟩ := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.liftₐ _ ψ hker ((Ideal.quotientKerEquivRange (residueHom hA)).symm _) = _
  exact (congrArg (Ideal.Quotient.liftₐ _ ψ hker) h).trans rfl

/-- **The pushed chart is a regular local chart.** Let `C` be a regular local chart of `K`, let
`u` be transcendental over `K` with `|u| < 1`, and let `Q : K(u) → Ω` fix `u` and keep the closed
and the open unit ball on the ring of `C`. Then `Cu = (R; Q z, u; Q y; Q w)`, with `R` the local
ring of `Q(A)[Q z, u]`, is a regular local chart of `Q(K(u))`. -/
theorem isRegularLocalChart_pushChart (hQu : Q (adjoinParam K u) = u) (hu : Transcendental K u)
    (hu1 : absVal u < 1) : IsRegularLocalChart Q.fieldRange (pushChart Q hC) := by
  set S₀ := pushImageChart Q hC
  have hF := isAffineModelIn_pushImageChart hC hv
  have hA₀ := hF.2.2.2
  have hz1 : ∀ i, absVal (S₀.z i) < 1 := fun i => (hv _ (hC.z_mem i)).2.2 (hC.absVal_z_lt_one i)
  have hy1 : ∀ j, absVal (S₀.y j) < 1 := fun j => (hv _ (hC.y_mem j)).2.2 (hC.absVal_y_lt_one j)
  have hmodel : IsAffineModelIn Q.fieldRange (pushChart Q hC).model := by
    rw [fieldRange_eq_adjoinOne hQu]
    exact isAffineModelIn_gaussChart hF (fun i => AlgHom.mem_fieldRange.2 ⟨⟨C.z i,
      hC.model.localRing_subset (hC.z_mem i)⟩, rfl⟩) (fun i => (hz1 i).le) hu1.le
  have hz'1 : ∀ j, absVal ((snocChart S₀ u).z j) < 1 := fun j =>
    Fin.lastCases (by rwa [snocChart_z_last]) (fun i => by rw [snocChart_z_castSucc]; exact hz1 i) j
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu isAlgebraic_zero
  have hR : S₀.ring ≤ (pushChart Q hC).ring := ring_le_gaussChart
  have habs := hmodel.2.2.2
  have hmax : ∀ a ∈ S₀.model, absVal a < 1 → IsInCoordIdeal (snocChart S₀ u) a := by
    intro a ha ha1
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 ha
    obtain ⟨g, h, hg, hh, he⟩ := (hC.maximalIdeal a (mem_localRing_of_mem a.2)).1
      ((hv _ (mem_localRing_of_mem a.2)).2.1 ha1)
    refine isInCoordIdeal_snocChart ⟨fun i => Q ⟨g i, le_adjoinTuple K ![u]
      (hC.model.localRing_subset (hg i))⟩, fun j => Q ⟨h j, le_adjoinTuple K ![u]
      (hC.model.localRing_subset (hh j))⟩, fun i => push_mem_ring hC hv (hg i),
      fun j => push_mem_ring hC hv (hh j), ?_⟩
    rw [pushModelHom_apply]
    have he' : (⟨a, le_adjoinTuple K ![u] (hC.model.2.1 a.2)⟩ : adjoinTuple K ![u]) =
        ∑ i, ⟨g i, le_adjoinTuple K ![u] (hC.model.localRing_subset (hg i))⟩ *
          ⟨C.z i, le_adjoinTuple K ![u] (hC.model.localRing_subset (hC.z_mem i))⟩ +
        ∑ j, ⟨h j, le_adjoinTuple K ![u] (hC.model.localRing_subset (hh j))⟩ *
          ⟨C.y j, le_adjoinTuple K ![u] (hC.model.localRing_subset (hC.y_mem j))⟩ :=
      Subtype.ext (by simpa using he)
    rw [he', map_add, map_sum, map_sum]
    simp only [map_mul]
    rfl
  obtain ⟨ρ, hρ⟩ := exists_residue_push hC hv
  let W : Fin (pushChart Q hC).s → residueFieldIn hC.model.2.2.2 := fun l =>
    ⟨residue (C.w l), (AlgHom.mem_range _).2 ⟨⟨C.w l, hC.w_mem l⟩, rfl⟩⟩
  have hρW : (fun l => ρ (W l)) = fun l => residue ((pushChart Q hC).w l) :=
    funext fun l => hρ ⟨C.w l, _⟩ (hC.w_mem l)
  refine
  { model := hmodel
    z_mem := fun j => mem_localRing_of_mem (z_mem_refine_model (C := snocChart S₀ u) (w' := S₀.w) j)
    y_mem := fun j => hR (push_mem_ring hC hv (hC.y_mem j))
    w_mem := fun l => hR (push_mem_ring hC hv (hC.w_mem l))
    z_ne_zero := gaussChart_z_ne_zero (fun i => (map_ne_zero Q).2 fun h =>
      hC.z_ne_zero i (congrArg Subtype.val h)) hu0
    absVal_z_lt_one := hz'1
    absVal_y_lt_one := hy1
    maximalIdeal := fun f hf => ⟨fun hf1 => ?_,
      fun h => IsInCoordIdeal.absVal_lt_one (C := pushChart Q hC) habs hz'1 hy1 h⟩
    residue_algebraicIndependent := ?_
    residue_isSeparable := fun f hf => ?_
    card_eq_trdeg := ?_ }
  · obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
    have ha1 : absVal a < 1 := by rwa [map_div₀, hs1, div_one] at hf1
    obtain ⟨a₀, ha₀, had⟩ := exists_sub_isInCoordIdeal_refine (C := snocChart S₀ u) ha
    have hadl : absVal (a - a₀) < 1 :=
      IsInCoordIdeal.absVal_lt_one (C := pushChart Q hC) habs hz'1 hy1 had
    have ha₀1 : absVal a₀ < 1 := by
      rw [show a₀ = a + -(a - a₀) by ring]
      exact absVal.map_add_lt ha1 (by rwa [Valuation.map_neg])
    have hc' : IsInCoordIdeal (pushChart Q hC) a₀ :=
      IsInCoordIdeal.of_subset (C := snocChart S₀ u) hR (isInCoordIdeal_z (C := pushChart Q hC))
        (isInCoordIdeal_y (C := pushChart Q hC)) (hmax a₀ ha₀ ha₀1)
    rw [show a / s = s⁻¹ * (a₀ + (a - a₀)) by ring]
    exact (hc'.add had).mul_left (inv_mem_localRing (mem_localRing_of_mem hs) hs1)
  · have h1 : AlgebraicIndependent k W :=
      AlgebraicIndependent.of_comp (residueFieldIn hC.model.2.2.2).val
        hC.residue_algebraicIndependent
    rw [← hρW]
    exact h1.map' (f := ρ) (RingHom.injective ρ.toRingHom)
  · obtain ⟨f₀, hf₀, hr⟩ := exists_residue_eq_refine (C := snocChart S₀ u) hA₀ hz'1 hy1 hf
    obtain ⟨f₁, hf₁, rfl⟩ := exists_push_eq_of_mem_ring hC hv hf₀
    have h : IsSeparable (IntermediateField.adjoin k (Set.range fun l => ρ (W l)))
        (ρ ⟨residue (f₁ : HahnSeries ℝ κ), (AlgHom.mem_range _).2 ⟨⟨f₁, hf₁⟩, rfl⟩⟩) :=
      isSeparable_apply_of_isSeparable ρ W _ (hC.residue_isSeparable f₁ hf₁)
    rw [hρ f₁ hf₁, hρW] at h
    rw [hr]
    exact h
  · show ((C.r + 1 + C.c + C.s : ℕ) : Cardinal) = _
    rw [trdeg_fieldRange, adjoinTuple_eq_adjoinOne, trdeg_adjoinOne_of_transcendental hu,
      ← hC.card_eq_trdeg]
    push_cast
    ring

end Singularity.Charts
