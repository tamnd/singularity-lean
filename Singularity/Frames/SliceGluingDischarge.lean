/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSliceControl
import Singularity.Frames.SliceGluingAssembly

/-!
# Slice gluing for the patching system of a frame with the chain conditions

This file is PR P2e of the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432). It proves the control form `LinkFrame.CubeSliceGluing` of P2 (slice gluing, Question 11.3.5 of Volume 10 of the handbook) for every link frame `A` with the chain conditions, and so P2 for the frame system `frameSystemOf` of `A`.

## The proof

Let `v ∉ S`, `T = S ∪ {v}`, `q : X_T ⟶ X_S` the map of cube frames, and write `q_a = n_a / d`, `q_b = n_b / d` with `n_a, n_b, d > 0` (`exists_eq_div_of_pos`). Apply PR P2d (`CubeFrame.Restricts.exists_sliceGluing`) to `α = a^(n_a)`, `β = b^(n_b)`, `M = 1` and `N = d`, which gives the stable `r`. At a point `w` of `L_S` with `-N_v < δ(w) < 0`, put `σ = e^(δ(w))` and let `γ` be the Gauss point of radius `σ` over `w`.

* `γ` lies in `L_T`, lies over `w` (`Restricts.restrictLink_gaussLink`) and has `log |t_v|_γ = log σ = δ(w)` (`Restricts.coordNorm_gaussLink`), so it is a point of the slice over `w`, and the hypotheses of `CubeSliceGluing` hold at `γ`.
* `σ^d |α + β|_w = |a|_w^(n_a)`, since `d δ(w) = n_a log |a|_w - n_b log |b|_w < 0` (`exp_pow_mul_max_eq`).
* Control of `a` and of `q^* a` is the same as control of their powers (`GaussPointOnLink.controlsAt_pow_iff`), and likewise for `b`.

## Main results

* `Singularity.LinkFrame.cubeSliceGluing_of_chainConditions`: `CubeSliceGluing` for a link frame with the chain conditions.
* `Singularity.LinkFrame.frameSystemOf_sliceGluing_of_chainConditions`: P2 for `frameSystemOf`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {p : ℕ} {k : Type u} [Field k]

/-- **Slice gluing on the cube frames** (PR P2e of DS.4c). A link frame `A` with the chain conditions satisfies `CubeSliceGluing`, the control form of P2 (slice gluing, Question 11.3.5) for its patching system. -/
theorem cubeSliceGluing_of_chainConditions [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {A : LinkFrame.{u} k} (hA : A.ChainConditions) : A.CubeSliceGluing p := by
  intro S v hv qa qb hqa hqb a b J s₁ s₂ Ξ ha hb hJ hs₁ hs₂ hΞ
  obtain ⟨na, nb, d, hna, hnb, hd, ea, eb⟩ := exists_eq_div_of_pos qa qb hqa hqb
  have hq := CubeFrame.restricts_restrictMap (A.cubeFrame (insert v S)) (A.cubeFrame S)
    (Finset.subset_insert v S)
  obtain ⟨-, -, -, κ, hκ⟩ := id hq
  let G : GaussPointOnLink p (A.cubeFrame (insert v S)).cubeBoundary :=
    (A.cubeFrame (insert v S)).gaussPointOnLink hk
  let G₀ : GaussPointOnLink p (A.cubeFrame S).cubeBoundary := (A.cubeFrame S).gaussPointOnLink hk
  obtain ⟨r, hr, hgl⟩ := hq.exists_sliceGluing (v := ⟨v, Finset.mem_insert_self v S⟩) hk hA hκ hv
    rfl (ha.pow na) (hb.pow nb) hJ hs₁ hs₂ hΞ one_pos hd
  refine ⟨r, hr, fun w hδ₁ hδ₀ hsl => ?_⟩
  have hσ₀ := (Real.exp_pos ((qa : ℝ) * Real.log (w.1.idealNorm a) -
    (qb : ℝ) * Real.log (w.1.idealNorm b))).le
  have hσ₁ := Real.exp_le_one_iff.2 hδ₀.le
  have hσv := Real.exp_le_exp.2 hδ₁.le
  -- The Gauss point `γ` of radius `e^(δ(w))` over `w` is a point of the slice over `w`.
  let u : A.frameCube (insert v S) :=
    ⟨hq.gaussLink w.1 hσ₀ hσ₁, hq.gaussLink_mem_cubeLink (v := ⟨v, Finset.mem_insert_self v S⟩)
      w.2 rfl hσ₀ hσ₁ hσv⟩
  have hu : A.frameProj (Finset.subset_insert v S) u = w :=
    Subtype.ext (hq.restrictLink_gaussLink w.1 hσ₀ hσ₁)
  have hlog : (A.cubeFrame (insert v S)).logCoord ⟨v, Finset.mem_insert_self v S⟩ u.1 =
      (qa : ℝ) * Real.log (w.1.idealNorm a) - (qb : ℝ) * Real.log (w.1.idealNorm b) := by
    rw [CubeFrame.logCoord, hq.coordNorm_gaussLink w.1 hv hσ₀ hσ₁, Real.log_exp]
  -- The slice relation `σ^d |a^(n_a) + b^(n_b)|_w = |a^(n_a)|_w`.
  have hrel : Real.exp ((qa : ℝ) * Real.log (w.1.idealNorm a) -
      (qb : ℝ) * Real.log (w.1.idealNorm b)) ^ d * w.1.idealNorm (a ^ na ⊔ b ^ nb) ^ 1 =
      w.1.idealNorm (a ^ na) ^ 1 := by
    rw [pow_one, pow_one, BethPoint.idealNorm_sup, BethPoint.idealNorm_pow,
      BethPoint.idealNorm_pow]
    exact exp_pow_mul_max_eq (idealNorm_pos ha w.1) (idealNorm_pos hb w.1) hd
      (by rw [ea, eb]) hδ₀
  -- Control of a power is control of its base.
  have pw : ∀ {I : (A.cubeFrame S).frame.X.IdealSheafData} {n : ℕ}, n ≠ 0 →
      (A.cubeFrame (insert v S)).ControlsAt p Ξ
        (I.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) u.1 →
      (A.cubeFrame (insert v S)).ControlsAt p Ξ
        ((I ^ n).comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) u.1 :=
    fun hn h => by
      rw [idealSheaf_comap_pow]
      exact (G.controlsAt_pow_iff (w := (A.cubeFrame (insert v S)).rescaleLink u)
        ((A.cubeFrame (insert v S)).isAdmissible_cubeBoundary_of_isStable hΞ) hn).2 h
  obtain ⟨cA, cB, cJ⟩ := hsl u hu hlog
  obtain ⟨c1, c2⟩ := hgl w.1 w.2 hσ₀ hσ₁ hσv hrel (pw hna.ne' cA) (pw hnb.ne' cB) cJ
  refine ⟨c1, fun s hsm hsa hsb hsl' => ?_⟩
  have hs : (A.cubeFrame S).frame.IsStable s := by
    rcases hsm with rfl | rfl
    exacts [hs₁, hs₂]
  have pw₀ : ∀ {I : (A.cubeFrame S).frame.X.IdealSheafData} {n : ℕ}, n ≠ 0 →
      (A.cubeFrame S).ControlsAt p s I w.1 → (A.cubeFrame S).ControlsAt p s (I ^ n) w.1 :=
    fun hn h => (G₀.controlsAt_pow_iff (w := (A.cubeFrame S).rescaleLink w)
      ((A.cubeFrame S).isAdmissible_cubeBoundary_of_isStable hs) hn).2 h
  obtain ⟨d1, d2⟩ := hsl' u hu hlog
  exact c2 s hsm (pw₀ hna.ne' hsa) (pw₀ hnb.ne' hsb) d1 d2

/-- **P2 for the frame system of a link frame with the chain conditions** (PR P2e of DS.4c). For every choice of Gauss points, the frame system `frameSystemOf` of a link frame `A` with the chain conditions satisfies P2 (slice gluing, Question 11.3.5). -/
theorem frameSystemOf_sliceGluing_of_chainConditions [Fact p.Prime] [CharP k p]
    {A : LinkFrame.{u} k} (G : ∀ S, GaussPointOnLink p (A.cubeFrame S).cubeBoundary)
    (hk : IsFFiniteField k p) (hB : A.CubeControlBaseChange p) (hA : A.ChainConditions) :
    (A.frameSystemOf G hk hB).sys.SliceGluing :=
  sliceGluing_frameSystemOf G hk hB (cubeSliceGluing_of_chainConditions hk hA)

end LinkFrame

end Singularity
