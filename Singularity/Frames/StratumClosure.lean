/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditionsClosure
import Singularity.Frames.PreScale
import Singularity.Link.BoundaryCentres
import Singularity.Reduction.Snc
import Singularity.Statements.Embedded

/-!
# The closure of a stratum

For Statement P (node SG0V10110G), item P6, step 5, on issue #1432. The book form of the flow clause of a closure frame `C` of a frame `A` (`ClosureFrame.FlowStalkMap`) asks that each flow of `Ỹ` be induced by an unscaled flow of `A` that sends germs at points of `Y` to series of germs there. `StratumClosure` asks it as its field `flow_stalkMap`. A flow of positive level `N` has a pole along `π ⊇ Y`, so it cannot be such a source. The source is instead the pre-scaled flow `θ_i(·)(T_N ε)` of the frame `A^T` on a pre-scaling chart `V` (`LinkFrame.preScale`), which is integral at level `0`. So `StratumClosure` is a predicate on a closure frame of `A^T`, and `ClosureFrame` is unchanged. Pre-scaling charts exist around every point of a frame that fixes the powers of its boundary (`FixesBoundaryPow.exists_preScaleChart`).

`StratumClosure C r φ` asks: (i) the chains of `Ỹ` and `A^T` correspond level by level; (ii) at the points of `Y` where `φ` is a unit, `Y` is cut out transversally by `r` components of `π` and no other component passes; (iii) every flow of `Ỹ` has radius `1`; (iv) `φ` is principal, stable for `A^T`, a unit at the generic point `ξ` of `Y`, and restricts to the boundary of `Ỹ`. From these, `r ≥ 1`, the pre-scaling factor `T_N` vanishes on `Y` at level `N ≥ 1`, the flows of `Ỹ` induced by flows of positive level are additive, and every flow of `Ỹ` is integral of level `0` with coefficients the residues of the scaled coefficients of `A` (the (v) lemma).

## The joint model

The fields were checked by hand on one model; nothing below is used in the proofs. Take the model frame on the affine space in `x, v, z, w, y` with boundary `π = (x q w)`, `q = v² - z³ - x`, and flow `θ(y) = y + ε / (x q w)`, and let `X''` be its blowup at the cusp `V(x, v, z)`. On the chart with coordinates `x1 = x / z`, `v1 = v / z`, `z`, `w`, `y`, the strict transform of `Y = V(x, q)` is `Y'' = V(x1, t)` with `t = z - v1²`, and the boundary is `(z² x1 q1 w)` with `q1 = -(z t + x1)`. Take `φ = (z)`, the inverse image of the ideal `(x, v, z)` of the points where `π` is not snc, and the chart `V = D(w)`, which lies in the localization open of the deeper stratum `V(x1, t, w)` (done first, with `r = 3`). Then the flow index is the identity, the cut at the points of `Y''` where `z` is a unit is by `x1` and `q1` with `r = 2` and exponents `(1, 1)`, the pre-scaled flow `y ↦ y + ε` has radius `1`, `φ` is principal, stable, a unit at `ξ`, and restricts to `(s²)` on `Ỹ''`. Here `T` restricts to `0` because `x1` does, the law of the flow on `Ỹ''` is `X + Y`, and the constant of the (v) lemma is `1`. The model with `π = (x q)` and no `w` is the minimal check: it needs no localization.

## Main definitions

* `Singularity.IsCutByBoundaryAt`: an ideal is cut out by `r` members of a regular system of parameters whose product with positive exponents generates another.
* `Singularity.LinkFrame.ClosureFrame.centre`, `RestrictsTrivially`: the generic point of `Y`, and a flow that is trivial on `Ỹ`.
* `Singularity.LinkFrame.ClosureFrame.StratumClosure`: the closure of a stratum, in the form with pre-scaled flows.

## Main results

* `StratumClosure.one_le`: `r ≥ 1`.
* `StratumClosure.germMap_germT`: `T_N` vanishes on `Y` at level `N ≥ 1`.
* `StratumClosure.isGroupLawCoaction_flow_zero`: the induced flows of positive level are additive.
* `ClosureFrame.coeff_flow_preScale`, `StratumClosure.levelCompat`: the (v) lemma.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The ideal `J` of a local ring is cut out by `r` boundary parameters of `I`: for a regular system of parameters `s` and `r` distinct members `e_1, ..., e_r` of `s`, `J = (e_1, ..., e_r)` and `I = (∏ e_j ^ α_j)` with every `α_j ≥ 1`. So the components of `I` through the point are exactly the `r` components that cut out `J`, and they meet transversally. -/
def IsCutByBoundaryAt {R : Type*} [CommRing R] [IsLocalRing R] (J I : Ideal R) (r : ℕ) : Prop :=
  ∃ s : Finset R, IsRegularSystemOfParameters s ∧ ∃ e : Fin r ↪ R, (∀ j, e j ∈ s) ∧
    J = Ideal.span (Set.range e) ∧ ∃ α : Fin r → ℕ, (∀ j, 0 < α j) ∧ I = Ideal.span {∏ j, e j ^ α j}

namespace LinkFrame.ClosureFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

section

variable {B : LinkFrame.{u} k} (C : B.ClosureFrame)

/-- The image `ξ` in `X` of the generic point of `Ỹ`, the generic point of `Y`. -/
noncomputable abbrev centre : B.X := (C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X)

/-- The flow `j` of `B` restricts to the trivial flow on `Ỹ`: at `ξ`, every coefficient `θ_{j,m}(f)` with `m ≥ 1` of a germ `f` is a germ that vanishes on `Y`. -/
def RestrictsTrivially (j : Fin B.chainLength) : Prop :=
  ∀ (f : B.X.presheaf.stalk C.centre) (m : ℕ), 0 < m → ∃ h : B.X.presheaf.stalk C.centre,
    PowerSeries.coeff m (B.flow j (algebraMap _ _ f)) = algebraMap _ _ h ∧
      C.germMap (genericPoint C.frame.X) h = 0

private theorem centre_mem : C.centre ∈ (C.ideal.support : Set B.X) := by
  rw [← C.ideal.range_subschemeι]
  exact ⟨_, rfl⟩

end

variable {P : A.PreScaleChart}

/-- **The closure of a stratum, with pre-scaled flows** (step 5 of Statement P). `C` is a closure frame of the pre-scaled frame `A^T` on the chart `V` (`LinkFrame.preScale`), `Y ⊆ V` is its closed subscheme with generic point `ξ`, `r` is the number of cut components and `φ` is an ideal sheaf on `V`.

* (i) The chains correspond level by level, in both directions. Every flow of `Ỹ` is induced by a flow of `A^T` (`flowIndex`), in the order of the chain, and `C` has the book form of the flow clause (`flow_stalkMap`). Every flow of `A^T` induces a flow of `Ỹ` or restricts trivially.
* (ii) At every point of `Y` where `φ` is a unit, `Y` is cut out by `r` boundary components of `π`, transversally, and no other component of `π` passes there. So `φ` vanishes at the points of `Y` where the cut fails. Components of `π` through `Y` that do not cut `Y` are kept out of the chart `V` (`V` lies in the localization open of the deeper strata), not put into `φ`.
* (iii) Every flow of `Ỹ` has radius `1`. It is the residue on `Ỹ` of the pre-scaled flow `θ_{i'}(·)(T_(N_{i'}) ε)`, read at level `0`.
* (iv) `φ` is principal, a stable ideal of `A^T` in the sense of `IsStable` (torus invariant, supported in `V(π)`, stable under the flows), a unit at `ξ`, and `π_Ỹ` is its restriction `ρ(φ)`. A stable ideal of `A` gives one of `A^T` by `IsStable.preScale`.

Not covered: the law of the restriction of `θ_i(·)(E^(α N_i) ε)`, flows of `Ỹ` of positive level (by (iii) there are none), and `ChainConditions.withRadius` (no radius is changed). -/
structure StratumClosure (C : (A.preScale P).ClosureFrame) (r : ℕ)
    (φ : (A.preScale P).X.IdealSheafData) : Prop where
  /-- (i) The flows of `Ỹ` come from flows of `A^T` in the order of the chain. -/
  flowIndex_strictMono : StrictMono C.flowIndex
  /-- (i) Every flow of `A^T` induces a flow of `Ỹ` or restricts trivially. -/
  exists_flowIndex_or : ∀ j, (∃ i, C.flowIndex i = j) ∨ C.RestrictsTrivially j
  /-- (i) The flows of `A^T` send germs at the points of `Y` to series of germs there. -/
  flow_stalkMap : C.FlowStalkMap
  /-- (ii) The cut, at the points of `Y` where `φ` is a unit. -/
  cut : ∀ y ∈ (C.ideal.support : Set (A.preScale P).X), stalkIdeal φ y = ⊤ →
    IsCutByBoundaryAt (stalkIdeal C.ideal y) (stalkIdeal (A.preScale P).boundary y) r
  /-- (iii) Every flow of `Ỹ` has level `0`. -/
  radius_eq_one : ∀ i, C.frame.radius i = 1
  /-- (iv) `φ` is principal. -/
  phi_principal : ∀ y, ∃ a, stalkIdeal φ y = Ideal.span {a}
  /-- (iv) `φ` is a stable ideal of `A^T`: torus invariant, supported in `V(π)`, and stable under the flows (every radius of `A^T` is `1`). -/
  phi_stable : (A.preScale P).IsStable φ
  /-- (iv) `φ` is a unit at `ξ`. -/
  phi_unit : stalkIdeal φ C.centre = ⊤
  /-- (iv) `π_Ỹ = ρ(φ)`. -/
  boundary_eq : ∀ (z : C.frame.X) (a : (A.preScale P).X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)),
    stalkIdeal φ ((C.ν ≫ C.ideal.subschemeι) z) = Ideal.span {a} →
      stalkIdeal C.frame.boundary z = Ideal.span {((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom a}

/-- The coefficients of a flow of a closure frame of `A^T` are the residues of the scaled coefficients of `A`: `θ''_{i,m}(ρ f) = ρ(g)` for a germ `g` with image `T_i^m θ_{i',m}(f)` in `K(V)`. This is `FlowStalkMap` read through `coeff_preScale_flow`. -/
theorem coeff_flow_preScale (C : (A.preScale P).ClosureFrame) (hC : C.FlowStalkMap) (i : Fin C.frame.chainLength)
    (z : C.frame.X) (f : (A.preScale P).X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)) (m : ℕ) :
    ∃ g : (A.preScale P).X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z),
      algebraMap _ (A.preScale P).X.functionField g =
        P.V.fieldEquiv (P.V.toFunctionField (P.T (C.flowIndex i)) ^ m * PowerSeries.coeff m
          (A.flow (C.flowIndex i) (P.V.fieldEquiv.symm (algebraMap _ (A.preScale P).X.functionField f)))) ∧
      PowerSeries.coeff m (C.frame.flow i (C.germMap z f)) = C.germMap z g := by
  obtain ⟨g, hg, hg'⟩ := hC i z f m
  refine ⟨g, ?_, hg'⟩
  have key := coeff_preScale_flow P (C.flowIndex i)
    (P.V.fieldEquiv.symm (algebraMap _ (A.preScale P).X.functionField f)) m
  have e : P.V.fieldEquiv (P.V.fieldEquiv.symm (algebraMap _ (A.preScale P).X.functionField f)) =
      algebraMap _ (A.preScale P).X.functionField f :=
    P.V.fieldEquiv.apply_symm_apply _
  exact hg.symm.trans ((congrArg (fun F : (A.preScale P).X.functionField =>
    PowerSeries.coeff m ((A.preScale P).flow (C.flowIndex i) F)) e).symm.trans key)

namespace StratumClosure

variable {C : (A.preScale P).ClosureFrame} {r : ℕ} {φ : (A.preScale P).X.IdealSheafData}

/-- `Y` lies in the boundary, so `r ≥ 1`. At `ξ` the ideal of `Y` is generated by the `r` cut parameters. If `r = 0` it is `0`, so the support of the ideal of `Y` contains a neighbourhood of `ξ` (`mem_interior_support_of_stalkIdeal_eq_bot`), hence is all of the irreducible `V`, against `support_ne_univ`. -/
theorem one_le (h : C.StratumClosure r φ) : 1 ≤ r := by
  have : LocallyOfFiniteType (A.preScale P).toBase := IsVariety.finiteType
  have : IsLocallyNoetherian (A.preScale P).X :=
    LocallyOfFiniteType.isLocallyNoetherian (A.preScale P).toBase
  rw [Nat.one_le_iff_ne_zero]
  rintro rfl
  obtain ⟨-, -, e, -, he, -⟩ := h.cut C.centre (centre_mem C) h.phi_unit
  rw [Set.range_eq_empty, Ideal.span_empty] at he
  have hd := isOpen_interior.dense ⟨_, mem_interior_support_of_stalkIdeal_eq_bot he⟩
  exact C.support_ne_univ (Set.eq_univ_iff_forall.2 fun x =>
    C.ideal.support.isClosed.closure_subset (closure_mono interior_subset (hd x)))

/-- **`T_N` vanishes on `Y`** at level `N ≥ 1`: `ρ(T_N) = 0`. By the cut at `ξ`, `π = (∏ e_j^(α_j))` there with `r ≥ 1`, so `T_N ∈ π^N ⊆ π ⊆ (e_1, ..., e_r)`, the ideal of `Y` at `ξ`, which is the kernel of the map of stalks of `Y` (`ker_stalkMap_subschemeι`). -/
theorem germMap_germT (h : C.StratumClosure r φ) (j : Fin A.chainLength) (hj : 0 < P.level j) :
    C.germMap (genericPoint C.frame.X) (P.germT j C.centre) = 0 := by
  obtain ⟨-, -, e, -, he, α, hα, hπ⟩ := h.cut C.centre (centre_mem C) h.phi_unit
  have j0 : Fin r := ⟨0, h.one_le⟩
  have hπY : stalkIdeal (A.preScale P).boundary C.centre ≤ stalkIdeal C.ideal C.centre := by
    rw [hπ, he, Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := (dvd_pow_self (e j0) (hα j0).ne').trans
      (Finset.dvd_prod_of_mem (fun j => e j ^ α j) (Finset.mem_univ j0))
    rw [hc]
    exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨j0, rfl⟩)
  have hT : P.germT j C.centre ∈ stalkIdeal C.ideal C.centre :=
    hπY (Ideal.pow_le_self hj.ne' ((P.span_germT j C.centre).ge (Ideal.mem_span_singleton_self _)))
  have key : ∀ x : (A.preScale P).X.presheaf.stalk C.centre, x ∈ stalkIdeal C.ideal C.centre →
      C.germMap (genericPoint C.frame.X) x = 0 := fun x hx => by
    have h0 : (C.ideal.subschemeι.stalkMap (C.ν (genericPoint C.frame.X))).hom x = 0 :=
      (ker_stalkMap_subschemeι C.ideal _).ge hx
    have h1 : ((C.ν ≫ C.ideal.subschemeι).stalkMap (genericPoint C.frame.X)).hom x = 0 := by
      rw [Scheme.Hom.stalkMap_comp]
      exact (congrArg (C.ν.stalkMap _).hom h0).trans (map_zero _)
    rw [germMap_apply, h1, map_zero]
  exact key _ hT

/-- **The law on `Ỹ`.** A flow of `Ỹ` induced by a flow of positive level is additive. The pre-scaled source flow is a coaction of `X + Y + c T X Y` (`isGroupLawCoaction_flow` of the chart), so the flow of `Ỹ` is a coaction of `X + Y + ρ(c) ρ(T) X Y` (`ClosureFrame.isGroupLawCoaction_flow_of_flowStalkMap`), and `ρ(T) = 0` (`germMap_germT`). -/
theorem isGroupLawCoaction_flow_zero (h : C.StratumClosure r φ) (hA : A.ChainConditions)
    (i : Fin C.frame.chainLength) (hi : 0 < P.level (C.flowIndex i)) :
    IsGroupLawCoaction (C.frame.flow i) 0 := by
  set j := C.flowIndex i
  let y : P.V.U.toScheme := C.centre
  obtain ⟨c, hc, hlaw⟩ := hA.groupLaw j
  obtain ⟨a, ha⟩ := hc (P.V.U.ι y)
  have hr : algebraMap _ P.V.U.toScheme.functionField ((P.V.U.ι.stalkMap y).hom a * P.germT j y) =
      P.V.fieldEquiv (c * P.V.toFunctionField (P.T j)) := by
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) ((P.V.fieldEquiv_algebraMap y a).symm.trans (congrArg P.V.fieldEquiv ha))
      (P.algebraMap_germT j y)
  have key := C.isGroupLawCoaction_flow_of_flowStalkMap h.flow_stalkMap i (P.isGroupLawCoaction_flow j hlaw) _ hr
  have h0 : C.germMap (genericPoint C.frame.X) ((P.V.U.ι.stalkMap y).hom a * P.germT j y) = 0 := by
    rw [show C.germMap _ ((P.V.U.ι.stalkMap y).hom a * P.germT j y) =
        C.germMap _ ((P.V.U.ι.stalkMap y).hom a) * C.germMap _ (P.germT j y) from map_mul _ _ _,
      show C.germMap _ (P.germT j y) = 0 from h.germMap_germT j hi, mul_zero]
  rwa [h0] at key

/-- **The (v) lemma: the level compatibility at `N' = 0`.** Every flow of `Ỹ` is integral of level `0`, and its coefficients are the residues of the scaled coefficients of `A`: `θ''_{i,m}(ρ f) = ρ(T_i^m θ_{i',m}(f))`, with `T_i^m θ_{i',m}(f)` a germ at the image of `z`. So the substitution of the count is `S_i ↦ c_i S_i` with `c_i = 1`. -/
theorem levelCompat (h : C.StratumClosure r φ) (i : Fin C.frame.chainLength) :
    C.frame.IsIntegralFlow i 0 ∧
      ∀ (z : C.frame.X) (f : (A.preScale P).X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)) (m : ℕ),
        ∃ g : (A.preScale P).X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z),
          algebraMap _ (A.preScale P).X.functionField g =
            P.V.fieldEquiv (P.V.toFunctionField (P.T (C.flowIndex i)) ^ m * PowerSeries.coeff m
              (A.flow (C.flowIndex i)
                (P.V.fieldEquiv.symm (algebraMap _ (A.preScale P).X.functionField f)))) ∧
          PowerSeries.coeff m (C.frame.flow i (C.germMap z f)) = C.germMap z g :=
  ⟨⟨by rw [h.radius_eq_one i]; simp, fun z _ => C.isScaledIntegral_flow_of_flowStalkMap h.flow_stalkMap i 0 z⟩,
    C.coeff_flow_preScale h.flow_stalkMap i⟩

end StratumClosure

end LinkFrame.ClosureFrame

end Singularity
