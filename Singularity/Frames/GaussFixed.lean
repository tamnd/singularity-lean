/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussValuative
import Singularity.Frames.MaxGauss

/-!
# Points fixed by the Gauss points

This file continues item PC.9 of the route change for Statement P (issue #1432). Let `A` be a link frame and `w` a point of its link. This file gives criteria for `w` to be its own Gauss point along a flow `θ_i` of the chain (`LinkFrame.flowGaussLink w i = w`) or along the torus (`LinkFrame.torusLink w = w`), and the description of a section of a cube frame `A_S` as a polynomial in the coordinates, for the Gauss extension `γ(w, r)` of `w` to `A_S`.

## The criteria

Both Gauss points are built by `BethPoint.ofSeminorm` from a seminorm `v ≥ |·|_w` on the sections over the torus stable affine open set `U_x` of the centre `x` of `w`. If also `v ≤ |·|_w`, the two points have the same norm `sup_{f ∈ J} v(f)` on every ideal sheaf `J`, so they are equal (Theorem 7.3.7). Conversely, if the Gauss point is `w`, its seminorm on germs is `|·|_w` (`LinkFrame.seminorm_germ_of_ofSeminorm_eq`). So `w_i = w` exactly when `|θ_{i,n}(g)|_w Λ_i^n ≤ |g|_w` for every germ `g` and every `n`, and it is enough to check this on the germs of sections over `U_x`; and `w^T = w` exactly when `|f_ℓ|_w ≤ |f|_w` for every section `f` over `U_x` and every weight `ℓ`.

## Sections of a cube frame

On the preimage `U × 𝔸^S` of an affine open set `U` of `X` a section is a polynomial in the `t_v` with coefficients pulled back from `U` (`LinkFrame.CubeFrame.exists_eq_eval₂`), so its germ is a sum `∑_d b_d t^d` with distinct exponents `d`. At a point `γ` over `w` the norm of a pulled back germ is its norm at `w`.

## Main results

* `LinkFrame.flowGaussLink_eq_of_le`, `LinkFrame.flowGaussLink_eq_iff`: `w` is its own Gauss point along `θ_i`.
* `LinkFrame.torusLink_eq_iff`: `w` is its own Gauss point along the torus.
* `LinkFrame.CubeFrame.exists_germ_eq_sum`: the germ of a section on `U × 𝔸^S` is `∑_d b_d t^d`.
* `BethPoint.LiesOver.seminorm_stalkMap_germ`: `|f^* b|_γ = |b|_w` for `γ` over `w`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- If `w'` lies over `w` along `f`, then the pull back of a germ of a section `b` over `U` has norm `|b|_w` at `w'`. -/
theorem BethPoint.LiesOver.seminorm_stalkMap_germ {X Y : Scheme.{u}} {f : Y ⟶ X}
    {w' : BethPoint Y} {w : BethPoint X} (h : w'.LiesOver f w) {U : X.Opens} (hU : w.centre ∈ U)
    (hU' : f w'.centre ∈ U) (b : Γ(X, U)) :
    w'.seminorm (f.stalkMap w'.centre (X.presheaf.germ U (f w'.centre) hU' b)) =
      w.seminorm (X.presheaf.germ U w.centre hU b) := by
  obtain ⟨h₀, h₁⟩ := h
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact h₁ U hU b

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- A point `p` of the link given by a seminorm `v` on the sections over `U_x`, `x` the centre of `w`, is `w` when `v = |·|_w`. -/
theorem eq_of_toBethPoint_eq_ofSeminorm {w p : A.Link}
    {v : MulRingSeminorm Γ(A.X, A.stableOpen w.centre)} {hv : ∀ f, v f ≤ 1}
    (hp : p.toBethPoint = BethPoint.ofSeminorm (A.stableOpen w.centre).2 v hv)
    (h : v = A.sectionSeminorm w.toBethPoint) : p = w := by
  subst h
  refine LinkPoint.eq_of_idealNorm_eq fun J _ => ?_
  rw [hp, idealNorm_ofSeminorm_stableOpen w.toBethPoint _ hv J,
    idealNorm_eq_seminormIdeal w.toBethPoint J]

/-- `w` is its own Gauss point along `θ_i` if `|θ_{i,n}(f)|_w Λ_i^n ≤ |f|_w` for every section `f` over `U_x` and every `n`. -/
theorem flowGaussLink_eq_of_le {w : A.Link} {i : Fin A.chainLength}
    (h : ∀ (f : Γ(A.X, A.stableOpen w.centre)) (n : ℕ),
      w.toBethPoint.ratSeminorm (flowRatCoeff w i
        (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f) n) * A.radius i ^ n ≤
        w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f)) :
    flowGaussLink w i = w :=
  eq_of_toBethPoint_eq_ofSeminorm (v := flowSeminorm w i) (hv := flowSeminorm_le_one w i)
    (flowGaussLink_toBethPoint w i) (MulRingSeminorm.ext fun f =>
      le_antisymm (flowGaussValue_le w i (h f)) (sectionSeminorm_le_flowSeminorm w i f))

/-- `w` is its own Gauss point along `θ_i` exactly when `|θ_{i,n}(g)|_w Λ_i^n ≤ |g|_w` for every germ `g` at the centre and every `n`. -/
theorem flowGaussLink_eq_iff {w : A.Link} {i : Fin A.chainLength} :
    flowGaussLink w i = w ↔ ∀ (g : A.X.presheaf.stalk w.centre) (n : ℕ),
      w.toBethPoint.ratSeminorm (flowRatCoeff w i g n) * A.radius i ^ n ≤ w.seminorm g := by
  refine ⟨fun h g n => (le_flowGaussValue w i g n).trans_eq ?_,
    fun h => flowGaussLink_eq_of_le fun f n => h _ n⟩
  have e : w.seminorm = flowStalkSeminorm w i :=
    stalkSeminorm_eq_of_germ (A.stableOpen w.centre).2 (A.mem_stableOpen w.centre) fun f =>
      seminorm_germ_of_ofSeminorm_eq (congrArg LinkPoint.toBethPoint h) f
  rw [e, flowStalkSeminorm_apply]

/-- `w` is its own Gauss point along the torus exactly when `|f_ℓ|_w ≤ |f|_w` for every section `f` over `U_x` and every weight `ℓ`. -/
theorem torusLink_eq_iff {w : A.Link} :
    torusLink w = w ↔ ∀ (f : Γ(A.X, A.stableOpen w.centre)) (ℓ : Fin A.rank → ℤ),
      w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre)
        (DirectSum.decompose (A.sectionWeight w.centre) f ℓ)) ≤
        w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f) := by
  refine ⟨fun h f ℓ => ?_, fun h => eq_of_toBethPoint_eq_ofSeminorm
    (v := A.torusSeminorm w.toBethPoint) (hv := torusSeminorm_le_one w.toBethPoint) rfl
    (MulRingSeminorm.ext fun f => le_antisymm (gradedValue_le (apply_nonneg _ _) (h f))
      (le_gradedValue_self (sectionSeminorm_le_one w.toBethPoint) f))⟩
  rw [seminorm_germ_of_ofSeminorm_eq (congrArg LinkPoint.toBethPoint h) f, torusSeminorm_apply]
  exact le_gradedValue (sectionSeminorm_le_one w.toBethPoint) f ℓ

namespace CubeFrame

variable {S : Finset Patching.Var}

/-- On the preimage `U × 𝔸^S` of an affine open set `U` of `X`, the germ of a section is a sum `∑_d b_d t^d` with coefficients `b_d` pulled back from `U` and distinct exponents `d`. -/
theorem exists_germ_eq_sum (C : A.CubeFrame S) {U : A.X.Opens} (hU : IsAffineOpen U)
    {V : C.frame.X.Opens} (hV : V = C.proj ⁻¹ᵁ U) {z : C.frame.X} (hz : z ∈ V)
    (hz' : C.proj z ∈ U) (F : Γ(C.frame.X, V)) : ∃ (s : Finset (S → ℕ)) (b : (S → ℕ) → Γ(A.X, U)),
      C.frame.X.presheaf.germ V z hz F = ∑ d ∈ s, C.proj.stalkMap z
        (A.X.presheaf.germ U (C.proj z) hz' (b d)) *
          C.germMonomial z (extendExp d) := by
  classical
  obtain ⟨Q, rfl⟩ := C.exists_eq_eval₂ hU hV F
  let e : (ULift.{u} S →₀ ℕ) → S → ℕ := fun d v => d ⟨v⟩
  have he : Function.Injective e := fun d d' h => Finsupp.ext fun i => congrFun h i.down
  refine ⟨Q.support.image e,
    fun d => Q.coeff (Finsupp.equivFunOnFinite.symm fun i : ULift.{u} S => d i.down), ?_⟩
  rw [Finset.sum_image fun d _ d' _ h => he h, MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd : (Finsupp.equivFunOnFinite.symm fun i : ULift.{u} S => e d i.down) = d :=
    Finsupp.equivFunOnFinite.symm_apply_apply d
  beta_reduce
  rw [map_mul, map_prod, germMonomial_extendExp, hd]
  congr 1
  · rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply,
      Scheme.Hom.germ_stalkMap_apply]
  · rw [← (Equiv.ulift (α := S)).symm.prod_comp]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow, TopCat.Presheaf.germ_res_apply]
    rfl

end CubeFrame

end LinkFrame

end Singularity
