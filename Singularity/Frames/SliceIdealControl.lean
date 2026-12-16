/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassCorrectionDS
import Singularity.Frames.CoordRefinement
import Singularity.Frames.CubeProductControl
import Singularity.Frames.FrameSliceTaylor
import Singularity.Frames.FrameVis
import Singularity.Frames.WallSliceControl
import Singularity.Frames.WallUnitInvertible

/-!
# Control of the slice ideal after the class correction

This file is PR 8i of the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `c = (t_v) + π^(N_v)` the coordinate ideal of `v`, `a` a stable ideal of `X_S`, `M, N > 0`, and
`𝔟 = Q₀ (q^* a) (q^* (a + b)) (c^N (q^* (a + b))^M + (q^* a)^M)` a stable ideal of `X_T`. There are a stable ideal `Ξ` of `X_T` and `K`, with `Ξ` the Rees ideal `∑_{i ≤ K} Ξ_i 𝒪 t_v^i` of its coefficient ideals `Ξ_i`, such that the cleared substitution `r = sliceIdeal (Ξ_i) a (a + b) M N K` of the coefficient ideals `Ξ_i` of `Ξ` has the following properties at every point `w` of the cube link of `X_S` and every slice value `σ ∈ [e^(-N_v), 1]` with `σ^N |a + b|_w^M = |a|_w^M` at which `𝔟` is good at the Gauss point `γ` of radius `σ` over `w`.

* If `𝔟 ▷_γ q^* J`, then `r ▷_w J`.
* If `𝔟 c` has class zero at `γ`, then every stable `s` with `s ▷_w a`, `s ▷_w a + b` and `q^* s ▷_γ 𝔟 c` controls `r` at `w`.

## The proof

Take `Ξ = 𝔟 c R'` with the class correction `R'` of PR 8f, and `K = K₀ + 1` with `Ξ_n ⊆ Ξ_(K₀)` for all `n`. At `γ` the ideal `𝔟 c` is good (8g), and the centres over the rescaled point `γr` of `γ` of the normalized blowups along `𝔟 c` and along `Ξ` are wall units (the helper of 8i), so the centres along `𝔟 c` carry homogeneous charts (8h). Then 8f gives (W0) and goodness for `Ξ` at `γ`, and `𝔟 c ▷_γ R'` when `𝔟 c` has class zero.

* From `𝔟 ▷_γ q^* J` follow `𝔟 c ▷_γ q^* J` and `Ξ ▷_γ q^* J`, since both products are good. Then `Restricts.controlsAt_sliceIdeal_of_classZeroAt` gives `r ▷_w J`, as `w` is the restriction of `γ`.
* `q^* s ▷_γ R'` by transitivity through `𝔟 c`, so `q^* s ▷_γ Ξ`. The invariant ideal `Ξ` is the Rees ideal of its coefficient ideals up to `K`, and `Restricts.controlsAt_sliceIdeal` gives `s ▷_w r`.

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.exists_sliceIdeal_controlsAt`: a stable `Ξ` and `K` such that the slice ideal `r` is controlled at `w` by `J` and by `s` as above.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- **Control of the slice ideal after the class correction** (PR 8i of DS.4c). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `A` have the chain conditions, `a` be stable, `M, N > 0`, and `𝔟 = Q₀ (q^* a) (q^* (a + b)) (c^N (q^* (a + b))^M + (q^* a)^M)` be stable, with `c` the coordinate ideal of `v`. Then there are a stable `Ξ` and `K`, with `Ξ` the Rees ideal of its coefficient ideals `Ξ_i` up to `K`, with the following property for `r = sliceIdeal (Ξ_i) a (a + b) M N K`. Let `w` be a point of the cube link of `X_S` and `γ` the Gauss point of radius `σ` over `w`, with `e^(-N_v) ≤ σ ≤ 1` and `σ^N |a + b|_w^M = |a|_w^M`, at which `𝔟` is good. Then `𝔟 ▷_γ q^* J` implies `r ▷_w J`; and if `𝔟 c` has class zero at `γ`, every stable `s` with `s ▷_w a`, `s ▷_w a + b` and `q^* s ▷_γ 𝔟 c` controls `r` at `w`. -/
theorem Restricts.exists_sliceIdeal_controlsAt [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hA : A.ChainConditions) (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {a b : C₀.frame.X.IdealSheafData} (ha : C₀.frame.IsStable a)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {Q₀ : C.frame.X.IdealSheafData}
    (hQ : C.frame.IsStable (Q₀ * a.comap q * (a ⊔ b).comap q *
      (C.coordIdeal v ^ N * (a ⊔ b).comap q ^ M ⊔ a.comap q ^ M))) :
    ∃ (Ξ : C.frame.X.IdealSheafData) (K : ℕ), C.frame.IsStable Ξ ∧
      Ξ = C.reesIdeal q v (coeffIdeal q (C.coord v) Ξ) K ∧
      ∀ w : C₀.frame.Link, w ∈ C₀.cubeLink → ∀ {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1),
        Real.exp (-(v : Patching.Var).bound) ≤ σ →
        σ ^ N * w.idealNorm (a ⊔ b) ^ M = w.idealNorm a ^ M →
        C.IsGoodAt p (Q₀ * a.comap q * (a ⊔ b).comap q *
          (C.coordIdeal v ^ N * (a ⊔ b).comap q ^ M ⊔ a.comap q ^ M))
          (hq.gaussLink w hσ₀ hσ₁) →
        (∀ J : C₀.frame.X.IdealSheafData,
          C.ControlsAt p (Q₀ * a.comap q * (a ⊔ b).comap q *
            (C.coordIdeal v ^ N * (a ⊔ b).comap q ^ M ⊔ a.comap q ^ M)) (J.comap q)
            (hq.gaussLink w hσ₀ hσ₁) →
          C₀.ControlsAt p (sliceIdeal (coeffIdeal q (C.coord v) Ξ) a (a ⊔ b) M N K) J w) ∧
        (C.ClassZeroAt κ v (Q₀ * a.comap q * (a ⊔ b).comap q *
            (C.coordIdeal v ^ N * (a ⊔ b).comap q ^ M ⊔ a.comap q ^ M) * C.coordIdeal v)
            (hq.gaussLink w hσ₀ hσ₁) →
          ∀ s : C₀.frame.X.IdealSheafData, C₀.frame.IsStable s →
            C₀.ControlsAt p s a w → C₀.ControlsAt p s (a ⊔ b) w →
            C.ControlsAt p (s.comap q) (Q₀ * a.comap q * (a ⊔ b).comap q *
              (C.coordIdeal v ^ N * (a ⊔ b).comap q ^ M ⊔ a.comap q ^ M) * C.coordIdeal v)
              (hq.gaussLink w hσ₀ hσ₁) →
            C₀.ControlsAt p s (sliceIdeal (coeffIdeal q (C.coord v) Ξ) a (a ⊔ b) M N K) w) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h𝔟c := hQ.mul (C.isStable_coordIdeal v)
  obtain ⟨R', hR', hR'u⟩ := hq.exists_classCorrection hk hA hκ hv hT hQ N
  have hΞ := h𝔟c.mul hR'
  obtain ⟨K₀, hK₀⟩ := exists_forall_le_of_monotone (coeffIdeal_mono q (C.coord v)
    (Q₀ * a.comap q * (a ⊔ b).comap q *
      (C.coordIdeal v ^ N * (a ⊔ b).comap q ^ M ⊔ a.comap q ^ M) * C.coordIdeal v * R'))
  have hK := fun n => (hK₀ n).trans (coeffIdeal_mono q (C.coord v) _ (Nat.le_succ K₀))
  have hTS : ∀ u : T, u ≠ v → (u : Patching.Var) ∈ S := fun u hu =>
    (Finset.mem_insert.1 (hT ▸ u.2 : (u : Patching.Var) ∈ insert (v : Patching.Var) S)).resolve_left
      fun h => hu (Subtype.ext h)
  refine ⟨_, K₀ + 1, hΞ, hq.eq_reesIdeal_of_le v hTS hΞ.1 hK, ?_⟩
  intro w hw σ hσ₀ hσ₁ hσv hσ hgood
  have hγ := hq.gaussLink_mem_cubeLink hw hT hσ₀ hσ₁ hσv
  have hu := hq.isCoordGraded_gaussLink w hv hσ₀ hσ₁
  have hrw := hq.restrictLink_gaussLink w hσ₀ hσ₁
  -- `𝔟 c` is good at `γ`, and the centres over `γr` along it carry homogeneous charts.
  have hgood𝔟c := isGoodAt_mul_coordIdeal hk C v hQ hγ hgood
  have hcentre := hq.centreHasHomChart hk hκ hv hT h𝔟c hu hgood𝔟c hN (by
    intro Z ρ hρ z hz
    exact hq.isWallUnitAt_of_isNormalizedBlowup hv hT hw hσ₀ hσ₁ hσv ha hσ (Q₀ := Q₀) (R := ⊤)
      (by rwa [Scheme.IdealSheafData.mul_top]) (by rwa [Scheme.IdealSheafData.mul_top]) z hz)
  obtain ⟨hW0, hgoodΞ, hctrl⟩ := hR'u hu hγ hcentre
  let G : GaussPointOnLink p C.cubeBoundary := C.gaussPointOnLink hk
  let γr := C.rescaleLink ⟨_, hγ⟩
  have a𝔟c := C.isAdmissible_cubeBoundary_of_isStable h𝔟c
  have aR' := C.isAdmissible_cubeBoundary_of_isStable hR'
  refine ⟨fun J hJ => ?_, fun hz0 s hs hsa hsb hs𝔟c => ?_⟩
  · -- `Ξ ▷_γ q^* J` through `𝔟 c ▷_γ q^* J`, then descend to `w`.
    have hΞJ := C.controlsAt_mul_of_isGoodAt hk a𝔟c aR' (w := γr) hgoodΞ
      ((C.controlsAt_mul_coordIdeal_iff hk v hQ hγ hgood).2 hJ)
    rw [← hrw]
    exact hq.controlsAt_sliceIdeal_of_classZeroAt hk hκ hv hT hΞ (Nat.lt_succ_self K₀) hK₀ ha hM
      hN hu hW0 (hq.isWallUnitAt_of_isNormalizedBlowup hv hT hw hσ₀ hσ₁ hσv ha hσ (Q₀ := Q₀)
        (R := R') hΞ) hΞJ
  · -- `q^* s ▷_γ Ξ`, and `Ξ` is the Rees ideal of its coefficient ideals up to `K₀ + 1`.
    have as := C.isAdmissible_cubeBoundary_of_isStable
      (hq.isStable (stalkIdeal_comap s q) hs)
    have hsR := C.controlsAt_trans hk as a𝔟c (w := γr) hs𝔟c (hctrl hz0)
    have hsΞ := (G.controlsAt_mul_iff (w := γr) as a𝔟c aR').2 ⟨hs𝔟c, hsR⟩
    have hsl : C.coordNorm v (hq.gaussLink w hσ₀ hσ₁) ^ N *
        (restrictLink hq (hq.gaussLink w hσ₀ hσ₁)).idealNorm (a ⊔ b) ^ M =
        (restrictLink hq (hq.gaussLink w hσ₀ hσ₁)).idealNorm a ^ M := by
      rw [hq.coordNorm_gaussLink w hv hσ₀ hσ₁, hrw]
      exact hσ
    rw [← hrw] at hsa hsb ⊢
    exact hq.controlsAt_sliceIdeal hk hv hs (hq.eq_reesIdeal_of_le v hTS hΞ.1 hK) hγ hsl hsa hsb
      hsΞ

end LinkFrame.CubeFrame

end Singularity
