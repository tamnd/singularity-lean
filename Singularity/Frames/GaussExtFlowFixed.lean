/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussFixed
import Singularity.Frames.StableIntegralClosurePow

/-!
# The Gauss extension of a point fixed by a flow

This file continues item PC.9 of the route change for Statement P (issue #1432). Let `A` be a link frame, `C` a cube frame of `A` for a finite set `S` of variables, `w` a point of the link of `A` and `γ = γ(w, r)` the Gauss extension of `w` to `C`. If `w` is its own Gauss point along a flow `θ_i` of the chain of `A`, then `γ` is its own Gauss point along the flow `θ'_i` of the chain of `C` that extends `θ_i` by fixing the coordinates `t_v`.

## The proof

By `LinkFrame.flowGaussLink_eq_of_le` it is enough to show `|θ'_{i,n}(F)|_γ Λ_i^n ≤ |F|_γ` for the germ of a section `F` over the torus stable open set `U × 𝔸^S` at the centre of `γ`. This germ is a sum `∑_d b_d t^d` with `b_d` pulled back from `U` and distinct exponents `d` (`LinkFrame.CubeFrame.exists_germ_eq_sum`). The flow `θ'_i` acts as `θ_i` on the coefficients and fixes the `t_v`, so `θ'_{i,n}(F) = ∑_d θ_{i,n}(b_d) t^d`. Since `w` is fixed, `|θ_{i,n}(b_d)|_w Λ_i^n ≤ |b_d|_w`, and this bound passes to `γ`, which lies over `w`. So `|θ_{i,n}(b_d) t^d|_γ Λ_i^n ≤ |b_d t^d|_γ`, which is at most `|F|_γ` because `γ` is graded in the monomials `t^d` (`LinkFrame.CubeFrame.isGaussGraded_gaussExt`). The non-archimedean inequality bounds the sum. No tower of one variable extensions is needed.

## Main results

* `LinkFrame.normLE_coeff_flow_of_flowGaussLink_eq`: `|θ_{i,n}(b)|_w ≤ |b|_w / Λ_i^n` at a point `w` fixed by `θ_i`.
* `LinkFrame.CubeFrame.coeff_flow_castAdd_sum`: `θ'_{i,n}(∑_d b_d t^d) = ∑_d θ_{i,n}(b_d) t^d`.
* `LinkFrame.CubeFrame.flowGaussLink_eq_of_liesOver`: a graded point over a point fixed by `θ_i` is fixed by `θ'_i`.
* `LinkFrame.CubeFrame.flowGaussLink_gaussExt`: the Gauss extension of a point fixed by `θ_i` is fixed by `θ'_i`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- At a point `w` that is its own Gauss point along `θ_i` and at which `θ_i` is read, the germ of a section `b` has `|θ_{i,n}(b)|_w ≤ |b|_w / Λ_i^n`. -/
theorem normLE_coeff_flow_of_flowGaussLink_eq {w : A.Link} {i : Fin A.chainLength}
    (hw : flowGaussLink w i = w) (hd : w.centre ∈ A.Dom i) {U : A.X.Opens} (hU : w.centre ∈ U)
    (b : Γ(A.X, U)) (n : ℕ) :
    w.toBethPoint.NormLE (coeff n (A.flow i (algebraMap _ A.X.functionField
      (A.X.presheaf.germ U w.centre hU b))))
      (w.seminorm (A.X.presheaf.germ U w.centre hU b) / A.radius i ^ n) := by
  rw [← chainAt_apply_of_inDom (mem_dom_iff.1 hd)]
  exact (BethPoint.normLE_div_pow_iff (A.radius_pos i) n).2 ⟨_, flowGaussLink_eq_iff.1 hw _ n⟩

namespace CubeFrame

variable {S : Finset Patching.Var}

/-- The flow `θ'_i` of `A_S` that extends `θ_i` fixes the coordinates. -/
theorem flow_castAdd_coordFn (C : A.CubeFrame S) (i : Fin A.chainLength) (v : S) :
    C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i)) (C.coordFn v) =
      PowerSeries.C (C.coordFn v) :=
  C.flow_coord i v

/-- The flow `θ'_i` fixes the monomials `t^d`. -/
theorem flow_castAdd_germMonomial (C : A.CubeFrame S) (i : Fin A.chainLength) (z : C.frame.X)
    (d : S → ℕ) :
    C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i))
      (algebraMap _ C.frame.X.functionField (C.germMonomial z (extendExp d))) =
      PowerSeries.C (algebraMap _ C.frame.X.functionField (C.germMonomial z (extendExp d))) := by
  simp only [germMonomial_extendExp, map_prod, map_pow, algebraMap_germ_coord,
    flow_castAdd_coordFn]

/-- The coefficient of degree `n` of `θ'_i` on `∑_d a_d t^d` is `∑_d θ_{i,n}(a_d) t^d`. -/
theorem coeff_flow_castAdd_sum (C : A.CubeFrame S) (i : Fin A.chainLength) (z : C.frame.X)
    (s : Finset (S → ℕ)) (a : (S → ℕ) → A.X.presheaf.stalk (C.proj z)) (n : ℕ) :
    coeff n (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i))
      (algebraMap _ C.frame.X.functionField
        (∑ d ∈ s, C.proj.stalkMap z (a d) * C.germMonomial z (extendExp d)))) =
      ∑ d ∈ s, C.ι (coeff n (A.flow i (algebraMap _ A.X.functionField (a d)))) *
        algebraMap _ C.frame.X.functionField (C.germMonomial z (extendExp d)) := by
  simp only [map_sum, map_mul, algebraMap_proj_stalkMap, C.flow_map, flow_castAdd_germMonomial,
    coeff_mul_C, coeff_map]

/-- A graded point `γ` of the link of `A_S` over a point `w` that is its own Gauss point along `θ_i` is its own Gauss point along the flow `θ'_i` of `A_S` that extends `θ_i`. -/
theorem flowGaussLink_eq_of_liesOver (C : A.CubeFrame S) {w : A.Link} {i : Fin A.chainLength}
    (hw : flowGaussLink w i = w) {γ : C.frame.Link}
    (hL : γ.toBethPoint.LiesOver C.proj w.toBethPoint) (hg : C.IsGaussGraded γ) :
    flowGaussLink γ (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i)) = γ := by
  have hΛ := A.radius_pos i
  refine flowGaussLink_eq_of_le fun F n => ?_
  by_cases hd : γ.centre ∈ C.frame.Dom (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i))
  swap
  · exact ratSeminorm_flowRatCoeff_mul_le_of_not_mem γ _ hd _ n
  rw [C.radius_eq]
  have hV := C.stableOpen_eq γ.centre
  have hUa := (A.stableOpen (C.proj γ.centre)).2
  have hz' := A.mem_stableOpen (C.proj γ.centre)
  generalize (A.stableOpen (C.proj γ.centre) : A.X.Opens) = U at hV hUa hz'
  have hU : w.centre ∈ U := hL.1 ▸ hz'
  have hdw : w.centre ∈ A.Dom i := hL.1 ▸ mem_dom_iff.2 (C.inDom_old i (mem_dom_iff.1 hd))
  obtain ⟨s, b, hF⟩ := C.exists_germ_eq_sum hUa hV (C.frame.mem_stableOpen γ.centre) hz' F
  suffices h : γ.toBethPoint.NormLE
      (coeff n (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i))
        (algebraMap _ C.frame.X.functionField
          (C.frame.X.presheaf.germ _ γ.centre (C.frame.mem_stableOpen γ.centre) F))))
      (γ.seminorm (C.frame.X.presheaf.germ _ γ.centre (C.frame.mem_stableOpen γ.centre) F) /
        A.radius i ^ n) by
    rw [← chainAt_apply_of_inDom (mem_dom_iff.1 hd)] at h
    obtain ⟨_, h⟩ := (BethPoint.normLE_div_pow_iff hΛ n).1 h
    exact h
  have hK : ∀ (x : A.X) (hx : x ∈ U) (b : Γ(A.X, U)), x = w.centre →
      algebraMap _ A.X.functionField (A.X.presheaf.germ U x hx b) =
        algebraMap _ A.X.functionField (A.X.presheaf.germ U w.centre hU b) := by
    rintro x hx b rfl
    rfl
  have hcoeff (d : S → ℕ) : γ.toBethPoint.NormLE
      (C.ι (coeff n (A.flow i (algebraMap _ A.X.functionField
        (A.X.presheaf.germ U (C.proj γ.centre) hz' (b d))))))
      (γ.seminorm (C.proj.stalkMap γ.centre (A.X.presheaf.germ U (C.proj γ.centre) hz' (b d))) /
        A.radius i ^ n) := by
    rw [hL.seminorm_stalkMap_germ hU hz', hK _ hz' (b d) hL.1]
    have h := normLE_coeff_flow_of_flowGaussLink_eq hw hdw hU (b d) n
    generalize w.seminorm (A.X.presheaf.germ U w.centre hU (b d)) / A.radius i ^ n = c at h ⊢
    generalize algebraMap _ A.X.functionField (A.X.presheaf.germ U w.centre hU (b d)) = q at h ⊢
    rw [hL.eq_comap] at h
    exact BethPoint.NormLE.comap (C.ι_comp_algebraMap γ.centre) h
  rw [hF, coeff_flow_castAdd_sum]
  refine BethPoint.NormLE.sum (div_nonneg (apply_nonneg _ _) (pow_pos hΛ n).le) fun d hd => ?_
  refine ((hcoeff d).mul (BethPoint.normLE_algebraMap _ _)).mono ?_
  rw [div_mul_eq_mul_div, ← map_mul]
  exact div_le_div_of_nonneg_right (hg.seminorm_le_sum s id (Set.injOn_id _)
    (fun d => A.X.presheaf.germ U (C.proj γ.centre) hz' (b d)) hd) (pow_pos hΛ n).le

/-- **The Gauss extension of a fixed point is fixed.** If `w` is its own Gauss point along `θ_i`, then the Gauss extension `γ(w, r)` is its own Gauss point along the flow `θ'_i` of `A_S` that extends `θ_i`. -/
theorem flowGaussLink_gaussExt (C : A.CubeFrame S) {w : A.Link} {i : Fin A.chainLength}
    (hw : flowGaussLink w i = w) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) :
    flowGaussLink (C.gaussExt w r hr) (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i)) =
      C.gaussExt w r hr :=
  C.flowGaussLink_eq_of_liesOver hw (C.gaussExt_liesOver w r hr) (C.isGaussGraded_gaussExt w r hr)

end CubeFrame

end LinkFrame

end Singularity
