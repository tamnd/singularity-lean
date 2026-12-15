/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTube
import Singularity.Frames.BoundaryMonomialIntegral
import Singularity.Frames.CubeRegionExpansion

/-!
# Witnesses on a ball tube

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` (`Singularity.LinkFrame.BallTube`) with new coordinates `t_0, ..., t_q`. The normalized expansions of the germs of the `t_w` are the cube witnesses of the codimension of `C`.

## Main results

* `Singularity.LinkFrame.BallTube.torus_t`, `Singularity.LinkFrame.BallTube.flow_t`: the torus expansion of `t_w` is `t_w (1 + X_w)`, and every flow of `C` fixes `t_w`, except the translation of `w`, which sends it to `t_w + T`.
* `Singularity.LinkFrame.normalizedExpansion_eq_of_flow`: if one flow moves the germ `n` as `n ↦ n + T`, the other flows fix it, and `n` has a single torus character `v`, the normalized expansion of `n` is `1 + X_v + (a^N / n) Y`.
* `Singularity.LinkFrame.BallTube.cube_witness`: the normalized expansion of the germ of `t_w` is a unit series, with coefficient `1` at the torus variable of `w`, and `0` at the indices with a positive entry at another torus variable or at a ball flow.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

namespace BallTube

variable {a q r c : ℕ} (hlen : c = a + (q + 1) + r)

theorem oldIdx_ne_cubeIdx (i : Fin a) (w : Fin (q + 1)) : oldIdx hlen i ≠ cubeIdx hlen w :=
  fun h => by
    have h' : (i : ℕ) = a + w := congrArg Fin.val h
    have := i.isLt
    omega

theorem ballIdx_ne_cubeIdx (j : Fin r) (w : Fin (q + 1)) : ballIdx hlen j ≠ cubeIdx hlen w :=
  fun h => by
    have h' : a + (q + 1) + (j : ℕ) = a + w := congrArg Fin.val h
    have := w.isLt
    omega

theorem cubeIdx_injective : Function.Injective (cubeIdx (r := r) hlen) := fun w w' h =>
  Fin.ext (by have h' : a + (w : ℕ) = a + w' := congrArg Fin.val h; omega)

/-- Every index of the chain `old ++ cube ++ ball` is old, a cube translation or a ball flow. -/
theorem idx_cases (i : Fin c) :
    (∃ i', i = oldIdx hlen i') ∨ (∃ w, i = cubeIdx hlen w) ∨ ∃ j, i = ballIdx hlen j := by
  have := i.isLt
  by_cases h1 : (i : ℕ) < a
  · exact Or.inl ⟨⟨i, h1⟩, Fin.ext rfl⟩
  by_cases h2 : (i : ℕ) < a + (q + 1)
  · exact Or.inr (Or.inl ⟨⟨i - a, by omega⟩, Fin.ext (show (i : ℕ) = a + (i - a) by omega)⟩)
  · exact Or.inr (Or.inr ⟨⟨i - (a + (q + 1)), by omega⟩,
      Fin.ext (show (i : ℕ) = a + (q + 1) + (i - (a + (q + 1))) by omega)⟩)

end BallTube

variable {k : Type u} [Field k]

/-- **One moving flow and one torus character.** If the flow `θ_j` is read at `z` and moves the germ `n` as `n ↦ n + T`, the other flows fix `n`, and the torus expansion of `n` is `n (1 + X_v)`, then the normalized expansion `n⁻¹ Θ♮(n)` is `1 + X_v + (a^(N_j) / n) Y_j`. -/
theorem normalizedExpansion_eq_of_flow {A : LinkFrame.{u} k}
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField} {z : A.X}
    (a n : A.X.presheaf.stalk z) (v : Fin A.rank) (j : Fin A.chainLength)
    (hj : InDom A.flowDomain j z) (hn : algebraMap _ A.X.functionField n ≠ 0)
    (hflow : ∀ i, A.flow i (algebraMap _ _ n) =
      PowerSeries.C (algebraMap _ _ n) + if i = j then PowerSeries.X else 0)
    (hτ : τ (algebraMap _ _ n) = MvPowerSeries.C (algebraMap _ _ n) * (1 + MvPowerSeries.X v)) :
    A.normalizedExpansion τ a n 1 = 1 + MvPowerSeries.X (Sum.inl v) +
      MvPowerSeries.C (algebraMap _ A.X.functionField a ^ A.level j * (algebraMap _ _ n)⁻¹) *
        MvPowerSeries.X (Sum.inr j) := by
  classical
  unfold normalizedExpansion
  rw [mul_one]
  set t := algebraMap _ A.X.functionField n
  set e := Finsupp.sumFinsuppEquivProdFinsupp (α := Fin A.rank) (β := Fin A.chainLength)
    (γ := ℕ) with he
  have hcoeff : ∀ d,
      MvPowerSeries.coeff d (A.scaledExpansion τ (algebraMap _ _ a) t (A.chainAt z)) =
      algebraMap _ _ a ^ (∑ i, A.level i * (e d).2 i) *
        MvPowerSeries.coeff (e d).1 (τ (iterCoeff (A.chainAt z) (e d).2 t)) := fun _ => rfl
  have hflow' : ∀ i, A.chainAt z i t = PowerSeries.C t + if i = j then PowerSeries.X else 0 :=
    fun i => by
      by_cases hi : InDom A.flowDomain i z
      · rw [chainAt_apply_of_inDom hi]
        exact hflow i
      · rw [chainAt_apply_of_not_inDom hi, ite_eq_right fun (h : i = j) => hi (h ▸ hj), add_zero]
  have hit : ∀ d₂ : Fin A.chainLength →₀ ℕ, iterCoeff (A.chainAt z) d₂ t =
      if d₂ = 0 then t else if d₂ = Finsupp.single j 1 then 1 else 0 := by
    intro d₂
    rw [iterCoeff_of_eq_C_add_X _ _ hflow', ← Finsupp.single_eq_pi_single]
    exact if_congr Finsupp.coe_eq_zero rfl (if_congr DFunLike.coe_fn_eq rfl rfl)
  have h00 : (0 : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ) = e.symm (0, 0) := by
    ext (x | x) <;> simp [he]
  have hX1 : Finsupp.single (Sum.inl v) 1 = e.symm (Finsupp.single v 1, 0) := by
    ext (x | x) <;> simp [he, Finsupp.single_apply]
  have hX2 : Finsupp.single (Sum.inr j) 1 = e.symm (0, Finsupp.single j 1) := by
    ext (x | x) <;> simp [he, Finsupp.single_apply]
  ext d
  obtain ⟨⟨d₁, d₂⟩, rfl⟩ := e.symm.surjective d
  rw [MvPowerSeries.coeff_C_mul, hcoeff, Equiv.apply_symm_apply]
  dsimp only
  rw [hit, map_add, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, h00, hX1, hX2]
  simp only [e.symm.injective.eq_iff, Prod.mk.injEq]
  have hj0 : (0 : Fin A.chainLength →₀ ℕ) ≠ Finsupp.single j 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  by_cases h0 : d₂ = 0
  · subst h0
    rw [ite_eq_left rfl, hτ, MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_one,
      MvPowerSeries.coeff_X]
    simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, pow_zero,
      one_mul, inv_mul_cancel_left₀ hn]
    simp [hj0]
  · by_cases h1 : d₂ = Finsupp.single j 1
    · subst h1
      have hsum : ∑ i, A.level i * (Finsupp.single j 1 : _ →₀ ℕ) i = A.level j := by
        rw [Fintype.sum_eq_single j fun i hi => by
          rw [Finsupp.single_apply, ite_eq_right (Ne.symm hi), mul_zero], Finsupp.single_eq_same,
          mul_one]
      rw [ite_eq_right h0, ite_eq_left rfl, map_one, MvPowerSeries.coeff_one, hsum]
      simp only [iff_false_intro h0, and_false, ↓reduceIte, and_true, zero_add]
      by_cases hd : d₁ = 0
      · rw [ite_eq_left hd, mul_one, mul_one, mul_comm]
      · rw [ite_eq_right hd, mul_zero, mul_zero, mul_zero]
    · rw [ite_eq_right h0, ite_eq_right h1]
      simp [h0, h1]

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The coordinate `t_w` is not zero: the translation of `w` moves it. -/
theorem t_ne_zero (w : Fin (Tb.q + 1)) : Tb.t w ≠ 0 := fun h => by
  have h' := Tb.cube_self w
  rw [h, map_zero, map_zero, zero_add] at h'
  exact PowerSeries.X_ne_zero h'.symm

/-- **TOR on the new coordinates**: the torus expansion of `t_w` is `t_w (1 + X_(eT w))`. -/
theorem torus_t {τC : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτC : C.IsTorusExpansion τC) (w : Fin (Tb.q + 1)) :
    τC (Tb.t w) = MvPowerSeries.C (Tb.t w) * (1 + MvPowerSeries.X (Tb.eT w)) := by
  have hneg : ∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin C.rank) C.X.functionField) ^
      (-(Pi.single (Tb.eT w) 1 : Fin C.rank → ℤ) i).toNat = 1 :=
    Finset.prod_eq_one fun i _ => by
      rw [Int.toNat_eq_zero.2 (by rw [Pi.single_apply]; split_ifs <;> norm_num), pow_zero]
  have hpos : ∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin C.rank) C.X.functionField) ^
      ((Pi.single (Tb.eT w) 1 : Fin C.rank → ℤ) i).toNat = 1 + MvPowerSeries.X (Tb.eT w) := by
    rw [Fintype.prod_eq_single (Tb.eT w) fun i hi => by
      rw [Pi.single_apply, ite_eq_right hi, Int.toNat_zero, pow_zero], Pi.single_eq_same,
      Int.toNat_one, pow_one]
  have h := hτC _ _ (Tb.weight_t w)
  rwa [hneg, mul_one, hpos] at h

/-- The ball fixes the new coordinates. -/
theorem ball_t (j : Fin Tb.r) (w : Fin (Tb.q + 1)) :
    C.flow (ballIdx Tb.hlen j) (Tb.t w) = PowerSeries.C (Tb.t w) := by
  rw [Tb.ball]
  exact pBasisBall_coord_of_ne Tb.hxC _ _ (i := Sum.inl w) Sum.inl_ne_inr

/-- Every flow of `C` fixes `t_w`, except the translation of `w`, which sends it to `t_w + T`. -/
theorem flow_t (w : Fin (Tb.q + 1)) (i : Fin C.chainLength) :
    C.flow i (Tb.t w) = PowerSeries.C (Tb.t w) + if i = cubeIdx Tb.hlen w then PowerSeries.X else 0 := by
  rcases idx_cases Tb.hlen i with ⟨i, rfl⟩ | ⟨w', rfl⟩ | ⟨j, rfl⟩
  · rw [Tb.flow_old_t, ite_eq_right (oldIdx_ne_cubeIdx _ _ _), add_zero]
  · by_cases hw : w' = w
    · subst hw
      rw [Tb.cube_self, ite_eq_left rfl]
    · rw [Tb.cube_t _ _ hw, ite_eq_right fun h => hw (cubeIdx_injective _ h), add_zero]
  · rw [Tb.ball_t, ite_eq_right (ballIdx_ne_cubeIdx _ _ _), add_zero]

/-- **The cube witnesses.** The normalized expansion of the germ of `t_w` is a unit series, with coefficient `1` at the torus variable of `w`, and `0` at every index with a positive entry at another torus variable or at a ball flow. -/
theorem cube_witness (hC : C.ChainConditions)
    {τC : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτC : C.IsTorusExpansion τC) {z : C.X} {a : C.X.presheaf.stalk z}
    (ha : stalkIdeal C.boundary z = Ideal.span {a}) (w : Fin (Tb.q + 1)) :
    C.IsUnitSeriesAt z (C.normalizedExpansion τC a (Tb.tGerm z w) 1) ∧
    MvPowerSeries.coeff (Finsupp.single (Sum.inl (Tb.eT w)) 1)
      (C.normalizedExpansion τC a (Tb.tGerm z w) 1) = 1 ∧
    ∀ d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ,
      ((∃ l, l ≠ Tb.eT w ∧ d (Sum.inl l) ≠ 0) ∨ ∃ j, d (Sum.inr (ballIdx Tb.hlen j)) ≠ 0) →
        MvPowerSeries.coeff d (C.normalizedExpansion τC a (Tb.tGerm z w) 1) = 0 := by
  classical
  have hg := Tb.algebraMap_tGerm z w
  have hN := normalizedExpansion_eq_of_flow (τ := τC) a (Tb.tGerm z w) (Tb.eT w)
    (cubeIdx Tb.hlen w) (Tb.cube_dom w z) (by rw [hg]; exact Tb.t_ne_zero w)
    (fun i => by rw [hg]; exact Tb.flow_t w i)
    (by rw [hg]; exact Tb.torus_t hτC w)
  have h1 : MvPowerSeries.coeff (Finsupp.single (Sum.inl (Tb.eT w)) 1)
      (C.normalizedExpansion τC a (Tb.tGerm z w) 1) = 1 := by
    rw [hN, map_add, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    simp [Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  refine ⟨⟨fun d => hC.coeffsIn_normalizedExpansion hτC ha (Tb.t_monomial z _ w hg) 1 d,
    Finsupp.single (Sum.inl (Tb.eT w)) 1, 1, isUnit_one, by rw [map_one, h1]⟩, h1, fun d hd => ?_⟩
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, d s ≠ 0 ∧ s ≠ Sum.inl (Tb.eT w) ∧
      s ≠ Sum.inr (cubeIdx Tb.hlen w) := by
    rcases hd with ⟨l, hl, hd⟩ | ⟨j, hd⟩
    · exact ⟨_, hd, fun h => hl (Sum.inl_injective h), Sum.inl_ne_inr⟩
    · exact ⟨_, hd, Sum.inr_ne_inl, fun h => ballIdx_ne_cubeIdx _ _ _ (Sum.inr_injective h)⟩
  have hne : ∀ s', s' ≠ s → d ≠ Finsupp.single s' 1 := fun s' h' h =>
    hs (by rw [h, Finsupp.single_apply, ite_eq_right h'])
  rw [hN, map_add, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, ite_eq_right fun h => hs (by simp [h]),
    ite_eq_right (hne _ (Ne.symm hs1)), ite_eq_right (hne _ (Ne.symm hs2)), mul_zero, add_zero, add_zero]

end BallTube

end LinkFrame

end Singularity
