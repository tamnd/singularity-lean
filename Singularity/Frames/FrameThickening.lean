/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSystemExists

/-!
# Independent thickening in the patching system of a frame: the control form

This file restates P6 (independent thickening, Definition 10.1.9 of Volume 10 of the handbook) for the patching system `G(A)` of a link frame `A` as a statement about control on the cube frames, `LinkFrame.CubeThickening`, and shows that the two are equivalent for every choice of Gauss points (`LinkFrame.thickening_framePatchingSystemOf_iff`). In particular P6 for `frameSystemOf` follows from `CubeThickening` (`LinkFrame.thickening_frameSystemOf`).

The log functions of `G(A)` on `L_S` are `q log |J|` for rationals `q > 0` and stable ideals `J` of the cube frame `A_S`, and a model `Z` sees `q log |J|` at `z` exactly when `Z ▷_z J` (`mem_frameVis_iff`). The rational factors `q` do not change linear independence over `ℚ` (`linearIndependent_rat_mul_iff`), and the matching set `Mt(Z', Z)` is the set of points where `Z'` and `Z` control each other (`LinkFrame.mem_frameMt_iff`). So P6 says: let `s = |S|`, let `Z` and `Ψ` be stable ideals of `A_S`, and let `C` be a set of points of `L_S` at which `Z ▷_z Ψ`, such that at every `z ∈ C` there are stable ideals `a_0, ..., a_s` with `Z ▷_z a_l` and with values `log |a_l|_z` linearly independent over `ℚ`. Then there is a stable ideal `Z'` that controls `Ψ` on a neighbourhood of every point of `C`, and that controls `Z` and is controlled by `Z` at every point where `Z ▷ Ψ`.

This is `CubeThickening`. It is a statement about the cube frames of `A` only, not about the Gauss points used to build `G(A)`.

## Main definitions

* `LinkFrame.CubeThickening`: P6 for `G(A)` in terms of control on the cube frames.

## Main results

* `LinkFrame.mem_frameMt_iff`: `Mt(s, t)` of `G(A)` is the set of points where `s` and `t` control each other.
* `LinkFrame.thickening_framePatchingSystemOf_iff`: P6 for `G(A)` is equivalent to `CubeThickening`.
* `LinkFrame.thickening_frameSystemOf`: P6 for `frameSystemOf` from `CubeThickening`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

/-- Multiplying a family of reals by nonzero rationals keeps it linearly independent over `ℚ`, and the converse. -/
theorem linearIndependent_rat_mul_iff {ι : Type*} {q : ι → ℚ} (hq : ∀ i, q i ≠ 0) {x : ι → ℝ} :
    LinearIndependent ℚ (fun i => (q i : ℝ) * x i) ↔ LinearIndependent ℚ x := by
  have h : (fun i => (q i : ℝ) * x i) = (fun i => Units.mk0 (q i) (hq i)) • x :=
    funext fun i => by simp [Units.smul_def, Rat.smul_def]
  rw [h, LinearIndependent.units_smul_iff]

namespace LinkFrame

variable {k : Type u} [Field k]

variable (p : ℕ) (A : LinkFrame.{u} k) in
/-- P6 (independent thickening, Definition 10.1.9) for the patching system `G(A)`, stated through control on the cube frames. Let `s = |S|`, let `Z` and `Ψ` be stable ideals of the cube frame `A_S`, and let `C` be a set of points of `L_S` with `Z ▷_z Ψ` for every `z ∈ C`. Assume that at every `z ∈ C` there are stable ideals `a_0, ..., a_s` with `Z ▷_z a_l` for every `l` and with values `log |a_l|_z` linearly independent over `ℚ`. Then there is a stable ideal `Z'` such that every point of `C` has a neighbourhood on which `Z' ▷ Ψ`, and such that `Z' ▷_z Z` and `Z ▷_z Z'` at every point `z` with `Z ▷_z Ψ`. -/
def CubeThickening : Prop :=
  ∀ {S : Finset Patching.Var} (Z Ψ : (A.cubeFrame S).frame.X.IdealSheafData),
    (A.cubeFrame S).frame.IsStable Z → (A.cubeFrame S).frame.IsStable Ψ →
    ∀ C : Set (A.frameCube S), (∀ z ∈ C, (A.cubeFrame S).ControlsAt p Z Ψ z.1) →
    (∀ z ∈ C, ∃ a : Fin (S.card + 1) → (A.cubeFrame S).frame.X.IdealSheafData,
      (∀ l, (A.cubeFrame S).frame.IsStable (a l)) ∧
      (∀ l, (A.cubeFrame S).ControlsAt p Z (a l) z.1) ∧
      LinearIndependent ℚ (fun l => Real.log (z.1.idealNorm (a l)))) →
    ∃ Z' : (A.cubeFrame S).frame.X.IdealSheafData, (A.cubeFrame S).frame.IsStable Z' ∧
      C ⊆ interior {z : A.frameCube S | (A.cubeFrame S).ControlsAt p Z' Ψ z.1} ∧
      ∀ z : A.frameCube S, (A.cubeFrame S).ControlsAt p Z Ψ z.1 →
        (A.cubeFrame S).ControlsAt p Z' Z z.1 ∧ (A.cubeFrame S).ControlsAt p Z Z' z.1

variable {A : LinkFrame.{u} k} {p : ℕ} (G : ∀ S, GaussPointOnLink p (A.cubeFrame S).cubeBoundary)
variable [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) (hB : A.CubeControlBaseChange p)

/-- The matching set `Mt(s, t)` of `G(A)` (Lemma 10.1.3) is the set of points where `s` and `t` control each other. -/
theorem mem_frameMt_iff {S : Finset Patching.Var} {s t : A.FrameModel S} {z : A.frameCube S} :
    z ∈ (A.framePatchingSystemOf G hk hB).Mt s t ↔
      (A.cubeFrame S).ControlsAt p s.1 t.1 z.1 ∧ (A.cubeFrame S).ControlsAt p t.1 s.1 z.1 :=
  (mem_frameVis_log_iff G t.2).and (mem_frameVis_log_iff G s.2)

/-- P6 for `G(A)`, for any choice of Gauss points, from its control form `CubeThickening`. -/
theorem thickening_framePatchingSystemOf (h : A.CubeThickening p) :
    (A.framePatchingSystemOf G hk hB).Thickening := by
  intro S Z ψ hψ C hC hind
  obtain ⟨q, Ψ, hq, hΨ, rfl⟩ := hψ
  obtain ⟨Z', hZ', hint, hmt⟩ := h Z.1 Ψ Z.2 hΨ C (fun z hz => (mem_frameVis_iff G hq hΨ).1 (hC hz))
    fun z hz => by
      obtain ⟨f, hf, hfz, hlin⟩ := hind z hz
      choose qf a hqf ha hfe using hf
      refine ⟨a, ha, fun l => ?_, ?_⟩
      · have hl := hfz l
        rw [hfe l] at hl
        exact (mem_frameVis_iff G (hqf l) (ha l)).1 hl
      · have he : (fun l => f l z) = fun l => (qf l : ℝ) * Real.log (z.1.idealNorm (a l)) :=
          funext fun l => by rw [hfe l]
        rw [he, linearIndependent_rat_mul_iff fun l => (hqf l).ne'] at hlin
        exact hlin
  refine ⟨⟨Z', hZ'⟩, hint.trans (interior_mono fun z hz => (mem_frameVis_iff G hq hΨ).2 hz),
    fun z hz => ?_⟩
  obtain ⟨h₁, h₂⟩ := hmt z ((mem_frameVis_iff G hq hΨ).1 hz)
  exact (mem_frameMt_iff G hk hB).2 ⟨h₁, h₂⟩

/-- The control form `CubeThickening` from P6 for `G(A)`, for any choice of Gauss points. So `CubeThickening` asks no more than P6. -/
theorem cubeThickening_of_framePatchingSystemOf
    (h : (A.framePatchingSystemOf G hk hB).Thickening) : A.CubeThickening p := by
  intro S Z Ψ hZ hΨ C hC hind
  obtain ⟨Z', hint, hmt⟩ := h ⟨Z, hZ⟩ (fun z => ((1 : ℚ) : ℝ) * Real.log (z.1.idealNorm Ψ))
    ⟨1, Ψ, one_pos, hΨ, rfl⟩ C (fun z hz => (mem_frameVis_iff G one_pos hΨ).2 (hC z hz))
    fun z hz => by
      obtain ⟨a, ha, hc, hlin⟩ := hind z hz
      refine ⟨fun l z => ((1 : ℚ) : ℝ) * Real.log (z.1.idealNorm (a l)),
        fun l => ⟨1, a l, one_pos, ha l, rfl⟩, fun l => (mem_frameVis_iff G one_pos (ha l)).2 (hc l),
        ?_⟩
      exact (linearIndependent_rat_mul_iff (q := fun _ => 1) fun _ => one_ne_zero).2 hlin
  refine ⟨Z'.1, Z'.2, ?_, fun z hz => ?_⟩
  · exact hint.trans (interior_mono fun z hz => (mem_frameVis_iff G one_pos hΨ).1 hz)
  · have hz' := hmt ((mem_frameVis_iff G one_pos hΨ).2 hz)
    exact (mem_frameMt_iff G hk hB (s := Z') (t := ⟨Z, hZ⟩)).1 hz'

/-- P6 for the patching system `G(A)` is equivalent to its control form `CubeThickening`, for any choice of Gauss points. -/
theorem thickening_framePatchingSystemOf_iff :
    (A.framePatchingSystemOf G hk hB).Thickening ↔ A.CubeThickening p :=
  ⟨cubeThickening_of_framePatchingSystemOf G hk hB, thickening_framePatchingSystemOf G hk hB⟩

/-- P6 (independent thickening) for the frame system `frameSystemOf` of `A`, for any choice of Gauss points, from its control form `CubeThickening`. -/
theorem thickening_frameSystemOf (h : A.CubeThickening p) :
    (A.frameSystemOf G hk hB).sys.Thickening :=
  thickening_framePatchingSystemOf G hk hB h

end LinkFrame

end Singularity
