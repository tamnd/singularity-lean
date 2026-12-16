/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSystemExists

/-!
# Slice gluing in the patching system of a frame: the control form

This file restates P2 (slice gluing, Question 11.3.5 of Volume 10 of the handbook) for the patching system `G(A)` of a link frame `A` as a statement about control on the cube frames, `LinkFrame.CubeSliceGluing`, and shows that the two are equivalent for every choice of Gauss points (`LinkFrame.sliceGluing_framePatchingSystemOf_iff`). In particular P2 for `frameSystemOf` follows from `CubeSliceGluing` (`LinkFrame.sliceGluing_frameSystemOf`).

Let `T = S ⊔ {v}` with `v ∉ S`, and let `q : X_T ⟶ X_S` be the map of cube frames. The log functions of `G(A)` are `q log |J|` for rationals `q > 0` and stable ideals `J` of `A_S`, and a model `I` sees `q log |J|` at `z` exactly when `I ▷_z J` (`mem_frameVis_iff`). The pull back of `q log |J|` to `L_T` is `q log |J 𝒪_{X_T}|`, and the restriction of a model `s` is `s 𝒪_{X_T}`. So P2 says: for stable `a`, `b`, `J`, `s₁`, `s₂` of `A_S`, a stable `Ξ` of `A_T` and rationals `q_a, q_b > 0`, there is one stable `r` of `A_S` such that at every point `w` of `L_S` with `-N_v < δ(w) < 0`, where `δ = q_a log |a| - q_b log |b|`:

1. if `Ξ` controls `a 𝒪`, `b 𝒪` and `J 𝒪` at every point `u` of the slice `{u over w | log |t_v|_u = δ(w)}`, then `r ▷_w J`;
2. if moreover `s ∈ {s₁, s₂}` has `s ▷_w a`, `s ▷_w b`, and `Ξ` and `s 𝒪` control each other at every point of the slice, then `r ▷_w s` and `s ▷_w r`.

This is `CubeSliceGluing`. It is a statement about the cube frames of `A` only, not about the Gauss points used to build `G(A)`. The core of it is open (P.c3 of the plan for Statement P): the cleared substitution `∑_{i ≤ K} Ξ_i^N a^{M i} b'^{M (K - i)}` of `Singularity.Frames.FrameSliceGluing` is stable (`LinkFrame.FrameSystem.isStable_sliceIdeal`), but it need not be good at `w`, and goodness and control have to be carried from the slice down to `w`.

## Main definitions

* `LinkFrame.CubeSliceGluing`: P2 for `G(A)` in terms of control on the cube frames.

## Main results

* `LinkFrame.mem_frameVis_comp_frameProj_iff`: a model of `L_T` sees the pull back of `q log |J|` at `u` iff it controls `J 𝒪_{X_T}` at `u`.
* `LinkFrame.sliceGluing_framePatchingSystemOf_iff`: P2 for `G(A)` is equivalent to `CubeSliceGluing`.
* `LinkFrame.sliceGluing_frameSystemOf`: P2 for `frameSystemOf` from `CubeSliceGluing`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

variable (p : ℕ) (A : LinkFrame.{u} k) in
/-- P2 (slice gluing, Question 11.3.5) for the patching system `G(A)`, stated through control on the cube frames. Let `v ∉ S`, `T = S ⊔ {v}`, and `q : X_T ⟶ X_S` the map of cube frames. For rationals `q_a, q_b > 0`, stable ideals `a`, `b`, `J`, `s₁`, `s₂` of `A_S` and a stable ideal `Ξ` of `A_T`, there is a stable ideal `r` of `A_S` with the following property at every point `w` of `L_S` with `-N_v < δ(w) < 0`, where `δ = q_a log |a| - q_b log |b|`. If `Ξ` controls `a 𝒪`, `b 𝒪` and `J 𝒪` at every point `u` of `L_T` over `w` with `log |t_v|_u = δ(w)`, then `r ▷_w J`. If moreover `s ∈ {s₁, s₂}` satisfies `s ▷_w a` and `s ▷_w b`, and `Ξ` and `s 𝒪` control each other at every such `u`, then `r ▷_w s` and `s ▷_w r`. -/
def CubeSliceGluing : Prop :=
  ∀ {S : Finset Patching.Var} (v : Patching.Var), v ∉ S → ∀ (qa qb : ℚ), 0 < qa → 0 < qb →
    ∀ (a b J s₁ s₂ : (A.cubeFrame S).frame.X.IdealSheafData)
      (Ξ : (A.cubeFrame (insert v S)).frame.X.IdealSheafData),
    (A.cubeFrame S).frame.IsStable a → (A.cubeFrame S).frame.IsStable b →
    (A.cubeFrame S).frame.IsStable J → (A.cubeFrame S).frame.IsStable s₁ →
    (A.cubeFrame S).frame.IsStable s₂ → (A.cubeFrame (insert v S)).frame.IsStable Ξ →
    ∃ r : (A.cubeFrame S).frame.X.IdealSheafData, (A.cubeFrame S).frame.IsStable r ∧
      ∀ w : A.frameCube S,
        -v.bound < (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) →
        (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) < 0 →
        (∀ u : A.frameCube (insert v S), A.frameProj (Finset.subset_insert v S) u = w →
          (A.cubeFrame (insert v S)).logCoord ⟨v, Finset.mem_insert_self v S⟩ u.1 =
            (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) →
          (A.cubeFrame (insert v S)).ControlsAt p Ξ
              (a.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) u.1 ∧
            (A.cubeFrame (insert v S)).ControlsAt p Ξ
              (b.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) u.1 ∧
            (A.cubeFrame (insert v S)).ControlsAt p Ξ
              (J.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) u.1) →
        (A.cubeFrame S).ControlsAt p r J w.1 ∧
          ∀ s ∈ ({s₁, s₂} : Set (A.cubeFrame S).frame.X.IdealSheafData),
            (A.cubeFrame S).ControlsAt p s a w.1 → (A.cubeFrame S).ControlsAt p s b w.1 →
            (∀ u : A.frameCube (insert v S), A.frameProj (Finset.subset_insert v S) u = w →
              (A.cubeFrame (insert v S)).logCoord ⟨v, Finset.mem_insert_self v S⟩ u.1 =
                (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) →
              (A.cubeFrame (insert v S)).ControlsAt p Ξ
                  (s.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) u.1 ∧
                (A.cubeFrame (insert v S)).ControlsAt p
                  (s.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) Ξ u.1) →
            (A.cubeFrame S).ControlsAt p r s w.1 ∧ (A.cubeFrame S).ControlsAt p s r w.1

variable {A : LinkFrame.{u} k} {p : ℕ}

/-- The coordinate `ℓ_v` of `G(A)` on `L_{S ⊔ {v}}` is `log |t_v|`. -/
theorem frameCoord_insert {S : Finset Patching.Var} (v : Patching.Var) (u : A.frameCube (insert v S)) :
    A.frameCoord (insert v S) v u =
      (A.cubeFrame (insert v S)).logCoord ⟨v, Finset.mem_insert_self v S⟩ u.1 :=
  dite_eq_left (Finset.mem_insert_self v S)

variable (G : ∀ S, GaussPointOnLink p (A.cubeFrame S).cubeBoundary)

/-- A model `I` of `L_T` sees the pull back `u ↦ q log |J|_{p_{ST}(u)}` of a log function of `L_S` at `u` if and only if `I` controls `J 𝒪_{X_T}` at `u`. -/
theorem mem_frameVis_comp_frameProj_iff {S T : Finset Patching.Var} (h : S ⊆ T)
    {s : A.FrameModel T} {q : ℚ} (hq : 0 < q) {J : (A.cubeFrame S).frame.X.IdealSheafData}
    (hJ : (A.cubeFrame S).frame.IsStable J) {u : A.frameCube T} :
    u ∈ frameVis G s (fun u => (q : ℝ) * Real.log ((A.frameProj h u).1.idealNorm J)) ↔
      (A.cubeFrame T).ControlsAt p s.1 (J.comap (CubeFrame.restrictMap _ _ h)) u.1 := by
  have hr := CubeFrame.restricts_restrictMap (A.cubeFrame T) (A.cubeFrame S) h
  have hJ' := stalkIdeal_comap J (CubeFrame.restrictMap (A.cubeFrame T) (A.cubeFrame S) h)
  have he : (fun u => (q : ℝ) * Real.log ((A.frameProj h u).1.idealNorm J)) =
      fun u : A.frameCube T => (q : ℝ) * Real.log (u.1.idealNorm
        (J.comap (CubeFrame.restrictMap (A.cubeFrame T) (A.cubeFrame S) h))) :=
    funext fun u => by rw [CubeFrame.idealNorm_restrictLink hr u.1 hJ']; rfl
  rw [he]
  exact mem_frameVis_iff G hq (hr.isStable hJ' hJ)

variable [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) (hB : A.CubeControlBaseChange p)

/-- P2 for `G(A)`, for any choice of Gauss points, from its control form `CubeSliceGluing`. -/
theorem sliceGluing_framePatchingSystemOf (h : A.CubeSliceGluing p) :
    (A.framePatchingSystemOf G hk hB).SliceGluing := by
  intro S v hv α β f hα hβ hf Ξ s₁ s₂
  obtain ⟨qa, a, hqa, ha, rfl⟩ := hα
  obtain ⟨qb, b, hqb, hb, rfl⟩ := hβ
  obtain ⟨qf, J, hqf, hJ, rfl⟩ := hf
  obtain ⟨r, hr, hrw⟩ := h v hv qa qb hqa hqb a b J s₁.1 s₂.1 Ξ.1 ha hb hJ s₁.2 s₂.2 Ξ.2
  refine ⟨⟨r, hr⟩, fun w hw₁ hw₂ hsl => ?_⟩
  have hmem : ∀ u : A.frameCube (insert v S), A.frameProj (Finset.subset_insert v S) u = w →
      (A.cubeFrame (insert v S)).logCoord ⟨v, Finset.mem_insert_self v S⟩ u.1 =
        (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) →
      A.frameProj (Finset.subset_insert v S) u = w ∧ A.frameCoord (insert v S) v u =
        (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) :=
    fun u h₁ h₂ => ⟨h₁, (frameCoord_insert v u).trans h₂⟩
  obtain ⟨hJw, hs⟩ := hrw w hw₁ hw₂ fun u h₁ h₂ => by
    obtain ⟨⟨h₃, h₄⟩, h₅⟩ := hsl (hmem u h₁ h₂)
    exact ⟨(mem_frameVis_comp_frameProj_iff G _ hqa ha).1 h₃,
      (mem_frameVis_comp_frameProj_iff G _ hqb hb).1 h₄,
      (mem_frameVis_comp_frameProj_iff G _ hqf hJ).1 h₅⟩
  refine ⟨(mem_frameVis_iff G hqf hJ).2 hJw, fun s hs' hsa hsb hsl' => ?_⟩
  have hs'' : s.1 ∈ ({s₁.1, s₂.1} : Set (A.cubeFrame S).frame.X.IdealSheafData) := by
    rcases hs' with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  obtain ⟨h₁, h₂⟩ := hs s.1 hs'' ((mem_frameVis_iff G hqa ha).1 hsa)
    ((mem_frameVis_iff G hqb hb).1 hsb) fun u h₁ h₂ => by
      obtain ⟨h₃, h₄⟩ := hsl' (hmem u h₁ h₂)
      exact ⟨(mem_frameVis_log_iff G (A.frameRes (Finset.subset_insert v S) s).2).1 h₃,
        (mem_frameVis_log_iff G Ξ.2).1 h₄⟩
  exact ⟨(mem_frameVis_log_iff G s.2).2 h₁, (mem_frameVis_log_iff G hr).2 h₂⟩

/-- The control form `CubeSliceGluing` from P2 for `G(A)`, for any choice of Gauss points. So `CubeSliceGluing` asks no more than P2. -/
theorem cubeSliceGluing_of_framePatchingSystemOf
    (h : (A.framePatchingSystemOf G hk hB).SliceGluing) : A.CubeSliceGluing p := by
  intro S v hv qa qb hqa hqb a b J s₁ s₂ Ξ ha hb hJ hs₁ hs₂ hΞ
  obtain ⟨r, hrw⟩ := h v hv (fun z => (qa : ℝ) * Real.log (z.1.idealNorm a))
    (fun z => (qb : ℝ) * Real.log (z.1.idealNorm b))
    (fun z => ((1 : ℚ) : ℝ) * Real.log (z.1.idealNorm J))
    ⟨qa, a, hqa, ha, rfl⟩ ⟨qb, b, hqb, hb, rfl⟩ ⟨1, J, one_pos, hJ, rfl⟩ ⟨Ξ, hΞ⟩ ⟨s₁, hs₁⟩
    ⟨s₂, hs₂⟩
  refine ⟨r.1, r.2, fun w hw₁ hw₂ hsl => ?_⟩
  obtain ⟨hJw, hs⟩ := hrw w hw₁ hw₂ fun u hu => by
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨c₁, c₂, c₃⟩ := hsl u hu₁ ((frameCoord_insert v u).symm.trans hu₂)
    exact ⟨⟨(mem_frameVis_comp_frameProj_iff G _ hqa ha).2 c₁,
      (mem_frameVis_comp_frameProj_iff G _ hqb hb).2 c₂⟩,
      (mem_frameVis_comp_frameProj_iff G _ one_pos hJ).2 c₃⟩
  refine ⟨(mem_frameVis_iff G one_pos hJ).1 hJw, fun s hs' hsa hsb hsl' => ?_⟩
  have key : ∀ sm : A.FrameModel S, sm ∈ ({⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩} : Set (A.FrameModel S)) →
      (A.cubeFrame S).ControlsAt p sm.1 a w.1 → (A.cubeFrame S).ControlsAt p sm.1 b w.1 →
      (∀ u : A.frameCube (insert v S), A.frameProj (Finset.subset_insert v S) u = w →
        (A.cubeFrame (insert v S)).logCoord ⟨v, Finset.mem_insert_self v S⟩ u.1 =
          (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) →
        (A.cubeFrame (insert v S)).ControlsAt p Ξ
            (sm.1.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) u.1 ∧
          (A.cubeFrame (insert v S)).ControlsAt p
            (sm.1.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) Ξ u.1) →
      (A.cubeFrame S).ControlsAt p r.1 sm.1 w.1 ∧ (A.cubeFrame S).ControlsAt p sm.1 r.1 w.1 := by
    intro sm hsm hsa' hsb' hsl''
    obtain ⟨c₁, c₂⟩ := hs sm hsm ((mem_frameVis_iff G hqa ha).2 hsa')
      ((mem_frameVis_iff G hqb hb).2 hsb') fun u hu => by
        obtain ⟨hu₁, hu₂⟩ := hu
        obtain ⟨d₁, d₂⟩ := hsl'' u hu₁ ((frameCoord_insert v u).symm.trans hu₂)
        exact ⟨(mem_frameVis_log_iff G (A.frameRes (Finset.subset_insert v S) sm).2).2 d₁,
          (mem_frameVis_log_iff G hΞ).2 d₂⟩
    exact ⟨(mem_frameVis_log_iff G sm.2).1 c₁, (mem_frameVis_log_iff G r.2).1 c₂⟩
  rcases hs' with rfl | rfl
  exacts [key ⟨_, hs₁⟩ (Or.inl rfl) hsa hsb hsl', key ⟨_, hs₂⟩ (Or.inr rfl) hsa hsb hsl']

/-- P2 for the patching system `G(A)` is equivalent to its control form `CubeSliceGluing`, for any choice of Gauss points. -/
theorem sliceGluing_framePatchingSystemOf_iff :
    (A.framePatchingSystemOf G hk hB).SliceGluing ↔ A.CubeSliceGluing p :=
  ⟨cubeSliceGluing_of_framePatchingSystemOf G hk hB, sliceGluing_framePatchingSystemOf G hk hB⟩

/-- P2 (slice gluing) for the frame system `frameSystemOf` of `A`, for any choice of Gauss points, from its control form `CubeSliceGluing`. -/
theorem sliceGluing_frameSystemOf (h : A.CubeSliceGluing p) :
    (A.frameSystemOf G hk hB).sys.SliceGluing :=
  sliceGluing_framePatchingSystemOf G hk hB h

end LinkFrame

end Singularity
