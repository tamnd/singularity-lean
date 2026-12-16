/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Lattice
import Singularity.Flows.Proof.Large.Residue
import Singularity.Monomialization.Induction.GaussNorm

/-!
# Unit Gauss points and generic points on circles

Groundwork for row 3 of the overconvergence step (O') in the plan for Statement F (issue #1434),
following Section 19.3, subsection "The descent on levels".

Let `σ : P → Q` be an isometric embedding of valued fields. An element `T` of `Q` is a unit Gauss
point when `|T - σ(c)| = 1` for every `c` in the closed unit disc of `P`. Over an algebraically
closed `P`, the value of a polynomial at a unit Gauss point is its Gauss norm of radius `1`, about
every centre of the closed unit disc (fact (G1)). On the other side, over `P` itself, finitely many
polynomials reach their Gauss norms about a centre `c` at one common point of every circle about
`c`.

## Main definitions

* `Singularity.Overconvergence.IsUnitGaussPoint w v σ T`: the point `T` is at distance `1` from the
  image of the closed unit disc.

## Main results

* `Singularity.Overconvergence.IsUnitGaussPoint.of_pow`: a `p^e`-th root of a unit Gauss point
  is a unit Gauss point in characteristic exponent `p`.
* `Singularity.Overconvergence.gaussNorm_taylor`: the Gauss norm of radius `r` does not change
  under a shift of the centre by at most `r`.
* `Singularity.Overconvergence.IsUnitGaussPoint.valuation_eval₂`: fact (G1), `|F(T)| = ‖F‖_1`.
* `Singularity.Overconvergence.continuous_gaussNorm`: the Gauss norm is continuous in the radius.
* `Singularity.Overconvergence.exists_valuation_eval_eq_gaussNorm`: a generic point on a circle
  for finitely many polynomials.

## The proof

Over an algebraically closed `P` a nonzero polynomial is `F = a ∏ (X - z)`, and `|T - σ(z)|` is
`max(1, |z|)`, which is the factor of `‖X - z‖_1`. For the generic point, a unit `y` whose residue
avoids the finitely many residues of `τ / π`, for the roots `τ` of the shifted polynomials, gives
`|π y - τ| = max(|π|, |τ|)` for every root, and the root count of the Gauss norm does the rest. The
residue field is algebraically closed, hence infinite, so such a residue exists.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal
open Singularity.Monomialization (gaussNorm gaussNorm_le gaussNorm_eq_of le_gaussNorm
  gaussNorm_C_mul_prod valuation_eval_eq_gaussNorm)

namespace Singularity.Overconvergence

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0}

/-- The point `T` of `Q` is a unit Gauss point for `σ : P → Q`: `|T - σ(c)| = 1` for every `c` in
the closed unit disc of `P`. -/
def IsUnitGaussPoint (w : Valuation P ℝ≥0) (v : Valuation Q ℝ≥0) (σ : P →+* Q) (T : Q) : Prop :=
  ∀ c : P, w c ≤ 1 → v (T - σ c) = 1

namespace IsUnitGaussPoint

variable {σ : P →+* Q} {T : Q}

/-- A unit Gauss point has absolute value `1`. -/
theorem valuation_eq_one (hT : IsUnitGaussPoint w v σ T) : v T = 1 := by
  simpa using hT 0 (by simp)

/-- In characteristic exponent `p`, a `p^e`-th root of a unit Gauss point is a unit Gauss point:
`(T - σ(c))^(p^e) = b - σ(c^(p^e))`. -/
theorem of_pow {p : ℕ} [ExpChar Q p] {b : Q} {e : ℕ} (hT : T ^ p ^ e = b)
    (hb : IsUnitGaussPoint w v σ b) : IsUnitGaussPoint w v σ T := by
  intro c hc
  have hce : w (c ^ p ^ e) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le hc
  have key : (T - σ c) ^ p ^ e = b - σ (c ^ p ^ e) := by
    rw [sub_pow_expChar_pow, hT, map_pow]
  have h := hb _ hce
  rw [← key, map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le (pow_pos (expChar_pos (R := Q) p) e).ne').1 h

/-- A shift of a unit Gauss point by the image of the closed unit disc is a unit Gauss point. -/
theorem sub (hT : IsUnitGaussPoint w v σ T) {c : P} (hc : w c ≤ 1) :
    IsUnitGaussPoint w v σ (T - σ c) := fun c' hc' => by
  rw [sub_sub, ← map_add]
  exact hT _ ((w.map_add c c').trans (max_le hc hc'))

/-- For an isometric `σ`, the distance from a unit Gauss point to `σ(z)` is `max(1, |z|)`. -/
theorem valuation_sub_map (hσ : ∀ x, v (σ x) = w x) (hT : IsUnitGaussPoint w v σ T) (z : P) :
    v (T - σ z) = max 1 (w z) := by
  rcases le_or_gt (w z) 1 with h | h
  · rw [hT z h, max_eq_left h]
  · rw [max_eq_right h.le, ← hσ z]
    exact v.map_sub_eq_of_lt_right (by rw [hT.valuation_eq_one, hσ]; exact h)

end IsUnitGaussPoint

private theorem valuation_natCast_le_one (n : ℕ) : w (n : P) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by rw [map_one]))

private theorem gaussNorm_taylor_le {r : ℝ≥0} {c : P} (hc : w c ≤ r) (F : P[X]) :
    gaussNorm w r (taylor c F) ≤ gaussNorm w r F := by
  refine gaussNorm_le fun k => ?_
  rcases eq_zero_or_pos (r ^ k) with h0 | hpos
  · rw [h0, mul_zero]
    exact zero_le
  rw [← le_mul_inv_iff₀ hpos, taylor_coeff, eval_eq_sum_range]
  refine w.map_sum_le fun n _ => ?_
  rw [le_mul_inv_iff₀ hpos, hasseDeriv_coeff, map_mul, map_mul, map_pow]
  calc w ((n + k).choose k : P) * w (F.coeff (n + k)) * w c ^ n * r ^ k
      ≤ 1 * w (F.coeff (n + k)) * r ^ n * r ^ k :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (valuation_natCast_le_one _) le_rfl)
          (pow_le_pow_left₀ zero_le hc n)) le_rfl
    _ = w (F.coeff (n + k)) * r ^ (n + k) := by ring
    _ ≤ gaussNorm w r F := le_gaussNorm F (n + k)

/-- The Gauss norm of radius `r` does not change when the centre moves by at most `r`:
`‖F(X + c)‖_r = ‖F‖_r` for `|c| ≤ r`. -/
theorem gaussNorm_taylor {r : ℝ≥0} {c : P} (hc : w c ≤ r) (F : P[X]) :
    gaussNorm w r (taylor c F) = gaussNorm w r F := by
  refine le_antisymm (gaussNorm_taylor_le hc F) ?_
  have h := gaussNorm_taylor_le (r := r) (c := -c) (by rwa [Valuation.map_neg]) (taylor c F)
  rwa [taylor_taylor, neg_add_cancel, taylor_zero] at h

/-- The Gauss norm of radius `0` is the absolute value of the constant coefficient. -/
theorem gaussNorm_zero_radius (F : P[X]) : gaussNorm w 0 F = w (F.coeff 0) :=
  gaussNorm_eq_of (a := 0) (fun j => by rcases j with _ | j <;> simp) (by simp)

/-- Fact (G1): over an algebraically closed `P` and an isometric `σ`, the value of a polynomial at
a unit Gauss point is its Gauss norm of radius `1`. -/
theorem IsUnitGaussPoint.valuation_eval₂ [IsAlgClosed P] {σ : P →+* Q}
    (hσ : ∀ x, v (σ x) = w x) {T : Q} (hT : IsUnitGaussPoint w v σ T) (F : P[X]) :
    v (F.eval₂ σ T) = gaussNorm w 1 F := by
  by_cases hF : F = 0
  · subst hF
    simp [gaussNorm]
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  rw [← hsplit, gaussNorm_C_mul_prod one_pos (leadingCoeff_ne_zero.2 hF), eval₂_mul, eval₂_C,
    eval₂_multiset_prod, Multiset.map_map, map_mul, map_multiset_prod, Multiset.map_map, hσ]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C]
  exact hT.valuation_sub_map hσ z

/-- Fact (G1) about a centre `c` of the closed unit disc: `|F(T)| = ‖F(X + c)‖_1`. -/
theorem IsUnitGaussPoint.valuation_eval₂_eq_taylor [IsAlgClosed P] {σ : P →+* Q}
    (hσ : ∀ x, v (σ x) = w x) {T : Q} (hT : IsUnitGaussPoint w v σ T) {c : P} (hc : w c ≤ 1)
    (F : P[X]) : v (F.eval₂ σ T) = gaussNorm w 1 (taylor c F) := by
  rw [gaussNorm_taylor hc, hT.valuation_eval₂ hσ]

/-- The Gauss norm `‖F‖_r` is continuous in the radius `r`. -/
theorem continuous_gaussNorm (F : P[X]) : Continuous fun r : ℝ≥0 => gaussNorm w r F := by
  show Continuous fun r : ℝ≥0 => F.support.sup fun j => w (F.coeff j) * r ^ j
  exact Continuous.finset_sup_apply (f := fun j (r : ℝ≥0) => w (F.coeff j) * r ^ j)
    fun j _ => continuous_const.mul (continuous_pow j)

/-- Over an algebraically closed field, a unit avoids finitely many residues: there is `y` with
`|y| = 1` and `|y - s| = max(1, |s|)` for every `s` in a finite set. -/
theorem exists_valuation_sub_eq_max [IsAlgClosed P] (S : Finset P) :
    ∃ y : P, w y = 1 ∧ ∀ s ∈ S, w (y - s) = max 1 (w s) := by
  classical
  have := LargeField.isAlgClosed_residueField (v := w)
  obtain ⟨κ, hκ⟩ := Infinite.exists_notMem_finset (insert 0 (S.image (LargeField.res w)))
  obtain ⟨y, hy1, hyκ⟩ := LargeField.exists_res_eq κ
  have hκ0 : LargeField.res w y ≠ 0 := fun h =>
    hκ (by rw [← hyκ, h]; exact Finset.mem_insert_self _ _)
  have hyv : w y = 1 := (LargeField.res_ne_zero_iff hy1).1 hκ0
  refine ⟨y, hyv, fun s hs => ?_⟩
  rcases le_or_gt (w s) 1 with h | h
  · rw [max_eq_left h]
    refine le_antisymm ((w.map_sub y s).trans (max_le hy1 h)) ?_
    by_contra hlt
    rw [not_le] at hlt
    exact hκ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨s, hs, ((LargeField.res_eq_res_iff hy1 h).2 hlt).symm.trans hyκ⟩))
  · rw [max_eq_right h.le]
    exact w.map_sub_eq_of_lt_right (by rw [hyv]; exact h)

/-- A generic point on a circle: over an algebraically closed `P`, for a centre `c`, a radius
`|π|` and finitely many polynomials `F_l`, some `t` with `|t - c| = |π|` has
`|F_l(t)| = ‖F_l(X + c)‖_|π|` for every `l`. -/
theorem exists_valuation_eval_eq_gaussNorm [IsAlgClosed P] (c π : P) {k : ℕ}
    (F : Fin k → P[X]) :
    ∃ t : P, w (t - c) = w π ∧ ∀ l, w ((F l).eval t) = gaussNorm w (w π) (taylor c (F l)) := by
  classical
  by_cases hπ : π = 0
  · refine ⟨c, by simp [hπ], fun l => ?_⟩
    rw [hπ, map_zero, gaussNorm_zero_radius, taylor_coeff_zero]
  have hπ0 : w π ≠ 0 := (map_ne_zero w).2 hπ
  obtain ⟨y, hy, hys⟩ := exists_valuation_sub_eq_max (w := w)
    ((Finset.univ.biUnion fun l => (taylor c (F l)).roots.toFinset).image fun τ => τ / π)
  have hwu : w (π * y) = w π := by rw [map_mul, hy, mul_one]
  have hu : ∀ l, ∀ τ ∈ (taylor c (F l)).roots, w (π * y - τ) = max (w (π * y)) (w τ) := by
    intro l τ hτ
    have h := hys (τ / π) (Finset.mem_image.2 ⟨τ, Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, Multiset.mem_toFinset.2 hτ⟩, rfl⟩)
    have he : π * y - τ = π * (y - τ / π) := by rw [mul_sub, mul_div_cancel₀ τ hπ]
    rw [he, map_mul, h, map_div₀, mul_max_of_nonneg _ _ zero_le, mul_one,
      mul_div_cancel₀ _ hπ0, hwu]
  refine ⟨π * y + c, by rw [add_sub_cancel_right, hwu], fun l => ?_⟩
  rw [← taylor_eval]
  by_cases hG : taylor c (F l) = 0
  · simp [hG, gaussNorm]
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := taylor c (F l)))
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← hwu, ← hsplit]
  exact valuation_eval_eq_gaussNorm (leadingCoeff_ne_zero.2 hG) (mul_ne_zero hπ hy0) _ (hu l)

end Singularity.Overconvergence
