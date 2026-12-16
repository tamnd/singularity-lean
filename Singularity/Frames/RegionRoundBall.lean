/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.RegionRound
import Singularity.Frames.BallTube
import Singularity.Frames.BlowupFrameChain

/-!
# The round base: chain conditions and the ball on the boundary

This file is part of item PC.9 step 3 of Statement P on issue #1432. It proves three of the
obligations that a caller of `CubeFrame.regionRoundFrame_ballTube` meets on the round base `C♭`:
the chain conditions of `C♭`, the ball of amount `T` along `ι x_j` on the image of `K_A`, and the
fact that this ball keeps the boundary generator of `C♭`.

## Main results

* `LinkFrame.CubeFrame.chainConditions_roundBase`: if `A` has the chain conditions, so has `C♭`.
* `LinkFrame.pBasisBall_comp_sumElim`: if `(t, ι x)` is a `p`-basis of `L` and `x` one of `K`, the
  ball of amount `T` along `ι x_j`, restricted to `K`, is the ball of amount `1` along `x_j`, moved
  by `ι` and rescaled by `T`.
* `LinkFrame.CubeFrame.coeffsIn_pBasisBall_roundBase`: if the ball of amount `1` along `x_j` has
  its coefficients in `(a)` for a germ `a` of `A` at the image of `z`, then the ball of amount
  `T = t_(iT)` along `ι x_j` has its coefficients in the ideal of the image of `a` at `z`.

## The proof

The chain conditions pass through each of the four layers of `C♭`: the cube, a blowup, an open
set, a blowup and an open set. The two balls agree on the constant terms and on the `p`-basis `x`,
so they are equal (`IsRingPBasis.ringHom_powerSeries_ext`). For the boundary, coefficient `m` of
the ball along `ι x_j` at the image of `a` is `T^m` times the image of coefficient `m` of the ball
along `x_j` at `a`, and `T` is regular at every point of `C♭`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

section PBasisBall

variable {K L : Type*} [Field K] [Field L] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
  {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {xA : σ → K}
  (hxA : IsRingPBasis p xA) (ι : K →+* L) {t : τ → L} (hxC : IsRingPBasis p (Sum.elim t (ι ∘ xA)))

/-- **The ball along `ι x_j` on `K`** is the ball of amount `1` along `x_j`, moved by `ι` and
rescaled by the amount `T`. -/
theorem pBasisBall_comp_sumElim (T : L) (b : Bool) (j : σ) :
    (pBasisBall hxC T b (Sum.inr j)).comp ι =
      (PowerSeries.rescale T).comp ((PowerSeries.map ι).comp (pBasisBall hxA 1 b j)) := by
  have hC : ∀ c : L, PowerSeries.rescale T (PowerSeries.C c) = PowerSeries.C c := fun c => by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]
  refine hxA.ringHom_powerSeries_ext (fun g => ?_) fun i => ?_
  · rw [RingHom.comp_apply, constantCoeff_pBasisBall, RingHom.comp_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_pBasisBall]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    show pBasisBall hxC _ _ _ (Sum.elim t (ι ∘ xA) (Sum.inr i)) = _
    by_cases hij : i = j
    · subst j
      rw [pBasisBall_coord_self hxC, pBasisBall_coord_self hxA]
      cases b <;> simp [hC, PowerSeries.rescale_X]
    · rw [pBasisBall_coord_of_ne hxC _ _ (i := Sum.inr i) (j := Sum.inr j)
          fun h => hij (Sum.inr_injective h), pBasisBall_coord_of_ne hxA _ _ hij]
      simp [hC]

end PBasisBall

namespace CubeFrame

attribute [local instance] LinkFrame.algebraFunctionField

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)
  {Y : Scheme.{u}} {g : Y ⟶ C.frame.X} [IsIntegral Y] (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N)
  (hg : IsNormalizedBlowup g C.regionIdeal) {ρ : (C.regionFrame hint hg).X.IdealSheafData}
  {Z : Scheme.{u}} {f : Z ⟶ (C.regionFrame hint hg).X} [IsIntegral Z]
  (hint' : ∀ i, ∃ N, (C.regionFrame hint hg).IsIntegralFlow i N)
  (hρ : (C.regionFrame hint hg).IsStable ρ) (hf : IsNormalizedBlowup f ρ)
  (V : ((C.regionFrame hint hg).blowupFrame hint' hρ hf).StableOpen)

/-- **The chain conditions on the round base** (item 6, piece A1): they pass from `A` to the cube
frame, and then through the two blowups and the two open sets. -/
theorem chainConditions_roundBase (hA : A.ChainConditions) :
    (C.roundBase hint hg hint' hρ hf V).ChainConditions :=
  chainConditions_restrictOpen (chainConditions_blowupFrame (chainConditions_restrictOpen
    (chainConditions_blowupFrame (C.chainConditions hA) C.isStable_regionIdeal hg)
    (C.regionOpen hint hg)) hρ hf) V

/-- **The ball keeps the boundary generator of the round base** (item 6, piece C2). Let `a` be a
germ of `A` at the image of `z`, and suppose that the ball of amount `1` along `x_j` has its
coefficients in `(a)` at `a`. Then the ball of amount `T = t_(iT)` along `ι x_j` has its
coefficients in the ideal of the image of `a` at the image of `a`. -/
theorem coeffsIn_pBasisBall_roundBase {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
    [CharP (C.roundBase hint hg hint' hρ hf V).X.functionField p] {q : ℕ} (hq : S.card = q + 1)
    (iT : Fin (q + 1)) {r : ℕ} {xA : Fin r → A.X.functionField} (hxA : IsRingPBasis p xA)
    (hxC : IsRingPBasis p (Sum.elim (C.roundT hint hg hint' hρ hf V hq)
      (C.roundι hint hg hint' hρ hf V ∘ xA)))
    (eA : Fin A.rank ↪ Fin C.frame.rank)
    (heA : ∀ ℓ, C.weightEquiv.symm (ℓ, 0) = Function.extend eA ℓ 0) (b : Bool) (j : Fin r)
    (z : (C.roundBase hint hg hint' hρ hf V).X)
    (a : A.X.presheaf.stalk (C.roundMap hint hg hint' hρ hf V z))
    (ha : CoeffsIn (Ideal.span {a}) (pBasisBall hxA 1 b j (algebraMap _ A.X.functionField a))) :
    CoeffsIn (Ideal.span {((C.roundMap hint hg hint' hρ hf V).stalkMap z).hom a})
      (pBasisBall hxC (C.roundT hint hg hint' hρ hf V hq iT) b (Sum.inr j)
        (algebraMap _ _ (((C.roundMap hint hg hint' hρ hf V).stalkMap z).hom a))) := by
  set φ := ((C.roundMap hint hg hint' hρ hf V).stalkMap z).hom
  have hι : ∀ y, algebraMap _ (C.roundBase hint hg hint' hρ hf V).X.functionField (φ y) =
      C.roundι hint hg hint' hρ hf V (algebraMap _ A.X.functionField y) := fun y => by
    have h := (C.roundWitnessMap hint hg hint' hρ hf V eA heA z).ι_algebraMap y
    erw [C.roundWitnessMap_φ hint hg hint' hρ hf V eA heA z] at h
    exact h.symm
  obtain ⟨s, hs⟩ := C.isRegularRatAt_roundT hint hg hint' hρ hf V hq z iT
  have hc := congrArg (· (algebraMap _ A.X.functionField a))
    (pBasisBall_comp_sumElim hxA (C.roundι hint hg hint' hρ hf V) hxC
      (C.roundT hint hg hint' hρ hf V hq iT) b j)
  simp only [RingHom.comp_apply] at hc
  rw [hι, hc]
  intro n
  obtain ⟨y, hy, e⟩ := ha n
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨s ^ n * φ (c * a), Ideal.mul_mem_left _ _ ?_, ?_⟩
  · rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← e, map_mul, map_pow, hs, hι]

end CubeFrame

end LinkFrame

end Singularity
