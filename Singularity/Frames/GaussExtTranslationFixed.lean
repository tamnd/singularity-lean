/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFlowBound
import Singularity.Frames.GaussFixed
import Singularity.Frames.StableIntegralClosurePow

/-!
# The Gauss extension is fixed by the translations

This file continues item PC.9 of the route change for Statement P (issue #1432). Let `C` be a cube frame of a link frame `A` for a finite set `S` of variables, and `τ_v` the translation `t_v ↦ t_v + T` of its chain, of radius `e^(-N_v)`. A point `u` of the link of `C` that is graded in the monomials `t^d` and has `|t_v|_u ≥ e^(-N_v)` is its own Gauss point along `τ_v`. In particular the Gauss extension `γ(w, r)` of any point `w` of the link of `A` is fixed by every translation, since `|t_v| = e^(r_v)` there and `-N_v ≤ r_v`. No condition on `w` is needed, because the translations fix the functions pulled back from `X`.

## The proof

Write `Λ = e^(-N_v)`. A series is bounded by `c` if its coefficient of degree `n` has norm at most `c / Λ^n` (`BethPoint.IsBoundedSeries`). By `LinkFrame.flowGaussLink_eq_of_le` it is enough to bound `τ_v(F)` by `|F|_u` for the germ of a section `F` over `U × 𝔸^S` at the centre of `u`. This germ is `∑_d b_d t^d` (`LinkFrame.CubeFrame.exists_germ_eq_sum`). The translation fixes `b_d`, fixes `t_x` for `x ≠ v` and maps `t_v` to `t_v + T`, which is bounded by `max(|t_v|_u, Λ) = |t_v|_u`. Bounds multiply, so `τ_v(b_d t^d)` is bounded by `|b_d|_u ∏_x |t_x|_u^(d_x) = |b_d t^d|_u`, and this is at most `|F|_u` as `u` is graded. The non-archimedean inequality bounds the sum.

## Main results

* `BethPoint.isBoundedSeries_X_self`, `BethPoint.isBoundedSeries_prod`, `BethPoint.isBoundedSeries_sum`: bounds for `T`, products and sums.
* `LinkFrame.flowGaussLink_eq_of_isBoundedSeries`: `w` is fixed by `θ_i` if `θ_i(f)` is bounded by `|f|_w` for the sections `f` over `U_x`.
* `LinkFrame.CubeFrame.flowGaussLink_translation_eq`: a graded point with `|t_v| ≥ e^(-N_v)` is fixed by `τ_v`.
* `LinkFrame.CubeFrame.flowGaussLink_translation_gaussExt`: the Gauss extension `γ(w, r)` is fixed by every translation.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace BethPoint

variable {Y : Scheme.{u}} [IsIntegral Y] {w : BethPoint Y} {Λ : ℝ}

/-- The series `T` is bounded by the radius `Λ`. -/
theorem isBoundedSeries_X_self (hΛ : 0 < Λ) : w.IsBoundedSeries Λ Λ X := fun m => by
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact normLE_one.mono (by rw [pow_one, div_self hΛ.ne'])
  · exact normLE_zero (div_nonneg hΛ.le (pow_nonneg hΛ.le _))

/-- A finite product of bounded series is bounded by the product of the bounds. -/
theorem isBoundedSeries_prod (hΛ : 0 < Λ) {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) {P : ι → Y.functionField⟦X⟧}
    (hP : ∀ i ∈ s, w.IsBoundedSeries Λ (c i) (P i)) :
    w.IsBoundedSeries Λ (∏ i ∈ s, c i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedSeries_C hΛ (normLE_one (w := w))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hP a (Finset.mem_insert_self a s)).mul hΛ (hc a) (Finset.prod_nonneg fun i _ => hc i)
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

/-- A finite sum of series bounded by `c` is bounded by `c`. -/
theorem isBoundedSeries_sum (hΛ : 0 < Λ) {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    {P : ι → Y.functionField⟦X⟧} (hP : ∀ i ∈ s, w.IsBoundedSeries Λ c (P i)) :
    w.IsBoundedSeries Λ c (∑ i ∈ s, P i) := fun m => by
  rw [map_sum]
  exact NormLE.sum (div_nonneg hc (pow_nonneg hΛ.le m)) fun i hi => hP i hi m

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- `w` is its own Gauss point along `θ_i` if `θ_i(f)` is bounded by `|f|_w` for the radius `Λ_i`, for the germ of every section `f` over `U_x`. -/
theorem flowGaussLink_eq_of_isBoundedSeries {w : A.Link} {i : Fin A.chainLength}
    (h : ∀ f : Γ(A.X, A.stableOpen w.centre), w.toBethPoint.IsBoundedSeries (A.radius i)
      (w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f))
      (A.flow i (algebraMap _ A.X.functionField
        (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f)))) :
    flowGaussLink w i = w :=
  flowGaussLink_eq_of_le fun f n => by
    by_cases hd : w.centre ∈ A.Dom i
    · have h' := h f n
      rw [← chainAt_apply_of_inDom (mem_dom_iff.1 hd)] at h'
      obtain ⟨_, h'⟩ := (BethPoint.normLE_div_pow_iff (A.radius_pos i) n).1 h'
      exact h'
    · exact ratSeminorm_flowRatCoeff_mul_le_of_not_mem w i hd _ n

namespace CubeFrame

variable {S : Finset Patching.Var}

/-- The norm `|t_v|_u` of a coordinate is nonnegative. -/
theorem coordNorm_nonneg (C : A.CubeFrame S) (v : S) (u : C.frame.Link) : 0 ≤ C.coordNorm v u :=
  apply_nonneg _ _

/-- The translation `τ_v` maps `t_x` to a series bounded by `|t_x|_u`, if `e^(-N_v) ≤ |t_v|_u`. -/
theorem isBoundedSeries_translation_coordFn (C : A.CubeFrame S) {u : C.frame.Link} (v x : S)
    (hv : Real.exp (-(v : Patching.Var).bound) ≤ C.coordNorm v u) :
    u.toBethPoint.IsBoundedSeries (Real.exp (-(v : Patching.Var).bound)) (C.coordNorm x u)
      (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v)))
        (C.coordFn x)) := by
  have hΛ := Real.exp_pos (-(v : Patching.Var).bound)
  have hc : u.toBethPoint.IsBoundedSeries (Real.exp (-(v : Patching.Var).bound))
      (C.coordNorm x u) (PowerSeries.C (C.coordFn x)) := by
    refine BethPoint.isBoundedSeries_C hΛ ?_
    rw [← C.algebraMap_germ_coord u.centre x]
    exact u.toBethPoint.normLE_algebraMap _
  have e : C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v)))
      (C.coordFn x) = PowerSeries.C (C.coordFn x) + if x = v then PowerSeries.X else 0 :=
    C.translation_coord v x
  rw [e]
  split_ifs with h
  · subst h
    exact hc.add ((BethPoint.isBoundedSeries_X_self hΛ).mono hΛ hv)
  · simpa using hc

/-- **A graded point is fixed by a translation of small radius.** A point `u` of the link of `A_S` that is graded in the monomials `t^d` and has `e^(-N_v) ≤ |t_v|_u` is its own Gauss point along the translation `τ_v`. -/
theorem flowGaussLink_translation_eq (C : A.CubeFrame S) {u : C.frame.Link}
    (hg : C.IsGaussGraded u) (v : S) (hv : Real.exp (-(v : Patching.Var).bound) ≤ C.coordNorm v u) :
    flowGaussLink u (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) = u := by
  have hΛ := Real.exp_pos (-(v : Patching.Var).bound)
  refine flowGaussLink_eq_of_isBoundedSeries fun F => ?_
  rw [C.translation_radius]
  have hV := C.stableOpen_eq u.centre
  have hUa := (A.stableOpen (C.proj u.centre)).2
  have hz' := A.mem_stableOpen (C.proj u.centre)
  generalize (A.stableOpen (C.proj u.centre) : A.X.Opens) = U at hV hUa hz'
  obtain ⟨s, b, hF⟩ := C.exists_germ_eq_sum hUa hV (C.frame.mem_stableOpen u.centre) hz' F
  rw [hF, map_sum (algebraMap (C.frame.X.presheaf.stalk u.centre) C.frame.X.functionField),
    map_sum (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))))]
  refine BethPoint.isBoundedSeries_sum hΛ s (apply_nonneg _ _) fun d hd => ?_
  have hle := hg.seminorm_le_sum s id (Set.injOn_id _)
    (fun d => A.X.presheaf.germ U (C.proj u.centre) hz' (b d)) hd
  simp only [id] at hle
  refine BethPoint.IsBoundedSeries.mono hΛ ?_ hle
  rw [C.seminorm_germMonomial, map_mul, map_mul]
  have e : C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v)))
      (algebraMap _ C.frame.X.functionField
        (C.proj.stalkMap u.centre (A.X.presheaf.germ U (C.proj u.centre) hz' (b d)))) =
      PowerSeries.C (algebraMap _ C.frame.X.functionField
        (C.proj.stalkMap u.centre (A.X.presheaf.germ U (C.proj u.centre) hz' (b d)))) := by
    rw [C.algebraMap_proj_stalkMap, C.translation_map]
  rw [e]
  refine (BethPoint.isBoundedSeries_C hΛ (u.toBethPoint.normLE_algebraMap _)).mul hΛ
    (apply_nonneg _ _) (Finset.prod_nonneg fun x _ => pow_nonneg (C.coordNorm_nonneg x u) _) ?_
  rw [germMonomial_extendExp, map_prod, map_prod]
  refine BethPoint.isBoundedSeries_prod hΛ _ (fun x => pow_nonneg (C.coordNorm_nonneg x u) _)
    fun x _ => ?_
  rw [map_pow, map_pow, algebraMap_germ_coord]
  exact (C.isBoundedSeries_translation_coordFn v x hv).pow hΛ (C.coordNorm_nonneg x u) _

/-- **The Gauss extension is fixed by the translations.** The Gauss extension `γ(w, r)` of a point `w` of the link of `A` is its own Gauss point along every translation `τ_v` of `A_S`, since `|t_v| = e^(r_v) ≥ e^(-N_v)` there. -/
theorem flowGaussLink_translation_gaussExt (C : A.CubeFrame S) (w : A.Link) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) (v : S) :
    flowGaussLink (C.gaussExt w r hr)
      (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) =
      C.gaussExt w r hr :=
  C.flowGaussLink_translation_eq (C.isGaussGraded_gaussExt w r hr) v
    (by rw [coordNorm_gaussExt]; exact Real.exp_le_exp.2 (hr v).1)

end CubeFrame

end LinkFrame

end Singularity
