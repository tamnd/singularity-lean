/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallCoeffBase
import Singularity.Frames.BallSupAttain
import Singularity.Frames.BallTubeAttain
import Singularity.Frames.BoundaryMonomialIntegral
import Singularity.Frames.FrameSliceStable

/-!
# The wall makes the ball visible

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432 (PRs H5 and H6 of the attained supremum). Let `C` be a ball tube over `A` with amount `T`, `w` a point of the link of `C` with centre `z`, `u` its restriction to `A`, centred at `y`, and `Λ = |T|_w`. Write `Bs(I, ρ)` for the supremum over the base ball `θ` of radius `ρ` of an ideal `I` of `𝒪_{A,y}`.

* A boundary monomial at the centre of a point of the link has positive norm (`Singularity.LinkFrame.seminorm_pos_of_isBoundaryMonomialAt`). So `0 < Λ`.
* If `Bs(I, ρ) > |J|_w` for every `ρ ∈ (Λ, 1]`, where `J` and `I` are as in `Singularity.LinkFrame.BallTube.ballVisible_of_attain`, then the ball is visible at `z` (`Singularity.LinkFrame.BallTube.ballVisible_of_wall`).
* The restriction `u` is a point of the link of `A` (`Singularity.LinkFrame.BallTube.baseLink`). A radius datum `r^M |b|_u ≤ |a|_u ⟺ Bs(H, r) ≤ |c|_u` with `H ≤ K ≤ c`, and the wall `|a|_w = Λ^M |b|_w` with `|b|_w > 0`, give the hypothesis of the previous item for `I = K_y` (`Singularity.LinkFrame.BallTube.not_ballSupLE_of_wall`).

## The proof

The ball supremum is read through `ballAt`, whose coefficients are the iterated coefficients `θ_e` of the base ball. The iterated coefficients of germs are germs (`Singularity.LinkFrame.BallTube.isBallIntegralAt_baseBall`), so they have norm at most `1` at `u`. `Singularity.BethPoint.exists_iterCoeff_attain` then gives `h ∈ I` and `e ≠ 0` with `|θ_e h|_u ≥ |J|_w / Λ^|e|`. Dividing by the germ `T^|e|` at `w` (`Singularity.BethPoint.NormLE.of_comap_mul`) turns this into the attained coefficient of `ballVisible_of_attain`. For the wall: if `Bs(K, ρ) ≤ |K|_u` with `ρ > Λ`, then `Bs(H, ρ) ≤ |c|_u`, so `ρ^M |b|_u ≤ |a|_u = Λ^M |b|_u` and `ρ ≤ Λ`.

## An example

Over `k = 𝔽_p`, let `A` be the plane with coordinates `x, y` and boundary `(x)`, with ball logarithmic along `x` and a translation along `y`. Let `C` have coordinates `T, x', y'` with `x = T x'` and `y = T y'`, let `z` be `T = x' = 0`, `y' = 1`, and `w` the monomial point with `|T| = |x'| = e^(-1/2)` and `|y'| = 1`. Then `|x|_u = e^(-1)` and `|y|_u = e^(-1/2) = Λ`. For `H = K = c = (y)`, `a = (y)`, `b = (1)` and `M = 1`, the ball supremum is `Bs((y), r) = max(|y|_u, r)`, so `r |b|_u ≤ |a|_u ⟺ Bs((y), r) ≤ |c|_u`, and the wall holds since `(y) 𝒪_{C,z} = (T)`. For `ρ ∈ (Λ, 1]`, `Bs((y), ρ) = ρ > |J|_w`, and the ball is visible at `z`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing MvPowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- **A boundary monomial has positive norm on the link.** The boundary at the centre is `(a)` with `|a|_w = e^(-1)`, and `a^m = s n` for some `m`, since `a` lies in the radical of `(n)`. -/
theorem seminorm_pos_of_isBoundaryMonomialAt {A : LinkFrame.{u} k} (w : A.Link)
    {n : A.X.presheaf.stalk w.centre} (hn : A.IsBoundaryMonomialAt w.centre n) :
    0 < w.seminorm n := by
  obtain ⟨a, -, ha⟩ := A.boundary_invertible w.centre
  obtain ⟨m, hm⟩ := hn.mem_radical ha
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hm
  have h1 : w.seminorm a = Real.exp (-1) := by
    rw [← w.idealNorm_boundary, BethPoint.idealNorm, BethPoint.norm, ha,
      seminormIdeal_span_singleton w.le_one]
  refine (apply_nonneg _ _).lt_of_ne fun h0 => (pow_pos (Real.exp_pos (-1)) m).ne' ?_
  rw [← h1, ← map_pow, ← hs, map_mul, ← h0, mul_zero]

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP A.X.functionField p] [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The restriction of a point of the link of `C` to `A`, a point of the link of `A`: the boundary of `C` is the pullback of that of `A`. -/
noncomputable def baseLink (w : C.Link) : A.Link where
  toBethPoint := w.toBethPoint.comap Tb.base
  idealNorm_boundary := by
    rw [BethPoint.idealNorm_comap, BethPoint.idealNorm, stalkIdeal_comap, pullbackIdealAt,
      ← Tb.boundary]
    exact w.idealNorm_boundary

/-- **The wall makes the ball visible.** Let `w`, `J`, `g` and `I` be as in `ballVisible_of_attain`, and let `Λ = |T|_w`. If the ball supremum `Bs(I, ρ)` of the base ball at the restriction of `w` is not at most `|J|_w` for any `ρ ∈ (Λ, 1]`, then the ball is visible at the centre of `w`. -/
theorem ballVisible_of_wall (hC : C.ChainConditions) (w : C.Link)
    (hT : Tb.TGerm w.centre ∈ maximalIdeal (C.X.presheaf.stalk w.centre))
    {J : C.X.IdealSheafData} {g : C.X.presheaf.stalk w.centre}
    (hg : stalkIdeal J w.centre = Ideal.span {g}) (hg0 : g ≠ 0)
    {I : Ideal (A.X.presheaf.stalk (Tb.base w.centre))}
    (hJ : stalkIdeal J w.centre = I.map (Tb.base.stalkMap w.centre).hom)
    (hI : ∀ c ∈ I, ∀ e : Fin Tb.r → ℕ, ∀ w' : C.Link, w'.centre = w.centre →
      w'.NormLE (Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e (algebraMap _ _ c)))
        (w'.idealNorm J))
    (hH : 0 < w.idealNorm J)
    (hwall : ∀ ρ : ℝ, w.seminorm (Tb.TGerm w.centre) < ρ → ρ ≤ 1 →
      ¬ BallSupLE (ballAt (Tb.isBallIntegralAt_baseBall w.centre)) I
        (w.toBethPoint.comap Tb.base) rfl ρ (w.idealNorm J)) :
    Tb.BallVisible w.centre := by
  set u := w.toBethPoint.comap Tb.base
  have hTg : algebraMap _ C.X.functionField (Tb.TGerm w.centre) = Tb.t Tb.iT :=
    Tb.algebraMap_tGerm _ _
  have hΛ : 0 < w.seminorm (Tb.TGerm w.centre) :=
    seminorm_pos_of_isBoundaryMonomialAt w (Tb.t_monomial _ _ _ hTg)
  have hint : ∀ (a : A.X.presheaf.stalk u.centre) β,
      u.NormLE (iterCoeff Tb.baseBall β (algebraMap _ _ a)) 1 := fun a β => by
    obtain ⟨a', ha'⟩ := Tb.isBallIntegralAt_baseBall w.centre a β
    change u.NormLE (iterCoeff Tb.baseBall β (algebraMap (A.X.presheaf.stalk (Tb.base w.centre)) _ a)) 1
    rw [← ha']
    exact (BethPoint.normLE_algebraMap u a').mono (u.le_one a')
  have hgt : ∀ ρ, w.seminorm (Tb.TGerm w.centre) < ρ → ρ ≤ 1 → ∃ f ∈ I, ∃ e : Fin Tb.r → ℕ,
      ¬ u.NormLE (iterCoeff Tb.baseBall e (algebraMap _ _ f)) (w.idealNorm J / ρ ^ ∑ i, e i) := by
    intro ρ hρ hρ1
    have h := hwall ρ hρ hρ1
    simp only [BallSupLE, TopCat.Presheaf.stalkCongr_hom, not_forall, not_le] at h
    obtain ⟨f, hf, d, hd⟩ := h
    erw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.id_apply] at hd
    refine ⟨f, hf, d, fun hN => hd.not_ge ?_⟩
    have hc : iterCoeff Tb.baseBall d (algebraMap _ _ f) = algebraMap _ A.X.functionField
        (coeff d (ballAt (Tb.isBallIntegralAt_baseBall w.centre) f)) := by
      rw [← coeff_map, map_ballAt, coeff_iterBall]
    have := hN.seminorm_le (a := coeff d (ballAt (Tb.isBallIntegralAt_baseBall w.centre) f))
      (b := 1) (by rw [map_one, mul_one, hc]; rfl)
    rw [map_one, mul_one, le_div_iff₀ (pow_pos (hΛ.trans hρ) _), ← Finsupp.degree_eq_sum] at this
    exact this
  obtain ⟨f, hf, e, he, hatt⟩ := BethPoint.exists_iterCoeff_attain
    (fun i g => constantCoeff_pBasisBall _ _ _ _ g) hint (IsNoetherian.noetherian I) hΛ
    (w.lt_one _ hT) hH (fun f hf => BethPoint.seminorm_le_idealNorm w.toBethPoint
      (by rw [hJ]; exact Ideal.mem_map_of_mem _ hf)) hgt
  refine Tb.ballVisible_of_attain hC w hT hg hg0 hJ hI hH hf he fun d hd hN => hatt d hd ?_
  have hs : 0 < w.seminorm (Tb.TGerm w.centre ^ ∑ i, e i) := by
    rw [map_pow]
    exact pow_pos hΛ _
  have := BethPoint.NormLE.of_comap_mul (Tb.hι w.centre) (hint f e) hs
    (by rwa [map_pow, hTg, mul_comm])
  rwa [map_pow] at this

/-- **The wall gives the hypothesis of `ballVisible_of_wall`.** Let `a`, `b` and `M > 0` be a radius datum of `H` and `c` at the restriction `u` of `w`: `r^M |b|_u ≤ |a|_u` if and only if `Bs(H, r) ≤ |c|_u`, for `r ∈ (0, 1]`, as `exists_ballRadiusDatum` gives. Let `H ≤ K ≤ c` and `|H|_u > 0`. If `|a|_w = Λ^M |b|_w` with `|b|_w > 0` and `Λ = |T|_w` (the wall), then `Bs(K, ρ) > |K|_w` for every `ρ ∈ (Λ, 1]`. -/
theorem not_ballSupLE_of_wall (w : C.Link) {H K c a b : A.X.IdealSheafData} {M : ℕ}
    (hM : 0 < M) (hHK : H ≤ K) (hKc : K ≤ c)
    (hRD : ∀ hu : IsBallIntegralAt Tb.baseBall (Tb.baseLink w).centre,
      0 < (Tb.baseLink w).idealNorm H → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (r ^ M * (Tb.baseLink w).idealNorm b ≤ (Tb.baseLink w).idealNorm a ↔
          BallSupLE (ballAt hu) (stalkIdeal H (Tb.baseLink w).centre)
            (Tb.baseLink w).toBethPoint rfl r ((Tb.baseLink w).idealNorm c)))
    (hH : 0 < w.idealNorm (H.comap Tb.base))
    (hW : w.idealNorm (a.comap Tb.base) =
      w.seminorm (Tb.TGerm w.centre) ^ M * w.idealNorm (b.comap Tb.base))
    (hb : 0 < w.idealNorm (b.comap Tb.base)) :
    ∀ ρ : ℝ, w.seminorm (Tb.TGerm w.centre) < ρ → ρ ≤ 1 →
      ¬ BallSupLE (ballAt (Tb.isBallIntegralAt_baseBall w.centre))
        (stalkIdeal K (Tb.base w.centre)) (w.toBethPoint.comap Tb.base) rfl ρ
        (w.idealNorm (K.comap Tb.base)) := by
  intro ρ hρ hρ1 hBS
  have hΛ0 : 0 ≤ w.seminorm (Tb.TGerm w.centre) := apply_nonneg _ _
  have hn : ∀ L, (Tb.baseLink w).idealNorm L = w.idealNorm (L.comap Tb.base) := fun L =>
    BethPoint.idealNorm_comap _ _ _
  have h1 := (hRD (Tb.isBallIntegralAt_baseBall w.centre) (by rw [hn]; exact hH) ρ
    ⟨hΛ0.trans_lt hρ, hρ1⟩).2 fun f hf d =>
      (hBS f (stalkIdeal_mono hHK _ hf) d).trans ((hn K).symm.le.trans (BethPoint.idealNorm_mono _ hKc))
  rw [hn, hn, hW] at h1
  exact (pow_lt_pow_left₀ hρ hΛ0 hM.ne').not_ge (le_of_mul_le_mul_right h1 hb)

end BallTube

end LinkFrame

end Singularity
