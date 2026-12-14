/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.NodeBlowup.Cover
import Singularity.Surface.Blowup.Proj

/-!
# The blowup of the node as a scheme

This file proves the scheme part of Volume 8, Section 2.4, Proposition 2.4.3 of the handbook that does not use the family: the blowup of the node along `I = (u, v, t₁, t₂)` is the scheme `Proj S` of the Rees algebra `S = ⊕ I^n t^n`, and its four charts `D₊(x t)` are the schemes `Spec P[I/x]`. Here `P = R[u, v, t₁, t₂] / (u v - t₁ t₂ c)` is the ring `NodeBlowupRing c` of `Singularity/Alteration/NodeBlowup/FirstCharts.lean`.

We specialize the file `Singularity/Surface/Blowup/Proj.lean` to the ideal `I = nodeBlowupCenter c`. For `x ∈ {u, v, t₁, t₂}`, Mathlib gives `D₊(x t) ≅ Spec S_(x t)`, and the ring isomorphism `nodeBlowupAwayEquiv`, the isomorphism `reesAwayEquivIdealChart` of `Singularity/Surface/Blowup/ReesAwayChart.lean` for the node, gives `S_(x t) ≃ P[I/x]`. The theorems `nodeBlowupChartU_eq_idealChart` and the three others of `Singularity/Alteration/NodeBlowup/Cover.lean` identify `P[I/x]` with the ring charts `nodeBlowupChartU c`, `nodeBlowupChartV c`, `nodeBlowupChartT c` and `nodeBlowupChartT₂ c` of the node files. The ring isomorphisms of these files then give `D₊(u t) ≅ Spec R[u, t₁', t₂']`, `D₊(v t) ≅ Spec R[v, t₁', t₂']`, and `D₊(t₁ t) ≅ Spec Q` and `D₊(t₂ t) ≅ Spec Q` with `Q = R[u', v', t, t'] / (u' v' - t' c)`. In the chart `t₁` the variable `t` of `Q` goes to `t₁`, and in the chart `t₂` it goes to `t₂`.

## Main results

* `Singularity.Algebra.nodeBlowupAwayEquiv`: for `x ∈ {u, v, t₁, t₂}`, the degree 0 part of `S_(x t)` is the chart `P[I/x]`.
* `Singularity.Algebra.nodeBlowupScheme c`: the blowup `Proj S` of `Spec P` along `I = (u, v, t₁, t₂)`.
* `Singularity.Algebra.nodeBlowupSchemeToSpec c`: the structure map `Proj S → Spec P`.
* `Singularity.Algebra.nodeBlowupChart c i`: the ring chart of the node files for the variable `i`, as an `R`-subalgebra of `P_x`.
* `Singularity.Algebra.nodeBlowupChartRingEquiv c i`: this ring chart is the chart `P[I/x]` of `Singularity.idealChart`.
* `Singularity.Algebra.blowupSchemeChartIso_nodeBlowup`: the isomorphism `D₊(x t) ≅ Spec P[I/x]` of `Singularity/Surface/Blowup/Proj.lean` is the isomorphism of Mathlib followed by `Spec` of the ring isomorphism `nodeBlowupAwayEquiv`.
* `Singularity.Algebra.nodeBlowupSchemeChartIso c i`: the isomorphism of schemes `D₊(x t) ≅ Spec` of the ring chart.
* `Singularity.Algebra.nodeBlowupSchemeChartι c i`: the open immersion from `Spec` of the ring chart to the blowup. Its image is `D₊(x t)` (`Singularity.Algebra.opensRange_nodeBlowupSchemeChartι`), and it is a map over `Spec P` (`Singularity.Algebra.nodeBlowupSchemeChartι_toSpec`).
* `Singularity.Algebra.iSup_nodeBlowupSchemeChartOpen_eq_top`: the four open sets `D₊(x t)` cover the blowup.
* `Singularity.Algebra.nodeBlowupSchemeChartCover c`: the affine open cover of the blowup by the four charts.
* `Singularity.Algebra.nodeBlowupSchemeChartUIso`, `Singularity.Algebra.nodeBlowupSchemeChartVIso`, `Singularity.Algebra.nodeBlowupSchemeChartTIso`, `Singularity.Algebra.nodeBlowupSchemeChartT₂Iso`: the charts `u` and `v` are `Spec` of a polynomial ring in three variables over `R`, and the charts `t₁` and `t₂` are `Spec Q`.

## What is not proved

This file does not treat the blowup over the base. The file `Singularity/Alteration/NodeBlowup/Family.lean` proves the local form over the base (step B2.2 of tamnd/singularity#9). We do not identify `P` with the ring `k[u, v, t₁, ..., t_m] / (u v - t₁ ⋯ t_μ)` of the handbook; this is the regrouping of the variables in `Singularity/Alteration/NodeBlowup/FirstCharts.lean`. We do not prove the statements on the gluing of the charts beyond the fact that they are open subschemes of one scheme `Proj S`.

## References

* [dJ96] A. J. de Jong, Smoothness, semi-stability and alterations, Publications Mathématiques de l'IHÉS 83 (1996), 4.26.
* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.2.5, II.7.
-/

universe u

namespace Singularity.Algebra

open AlgebraicGeometry CategoryTheory

variable {R : Type u} [CommRing R] (c : R)

/-! ### The charts of the Rees algebra of the node -/

section Rees

theorem nodeBlowupX_mem_center (i : NodeBlowupVar) : nodeBlowupX c i ∈ nodeBlowupCenter c :=
  Ideal.subset_span ⟨i, rfl⟩

/-- Volume 8, Proposition 2.4.3 of the handbook, the charts in algebraic form. Let `I = (u, v, t₁, t₂)` in `P = R[u, v, t₁, t₂] / (u v - t₁ t₂ c)` and let `x` be one of `u, v, t₁, t₂`. The degree 0 part of the localization of the Rees algebra of `I` at `x t` is isomorphic to the chart `P[I/x]`. The theorems `nodeBlowupChartU_eq_idealChart` and the three others identify these charts with the four charts of the node files. -/
noncomputable def nodeBlowupAwayEquiv (i : NodeBlowupVar) :
    HomogeneousLocalization.Away (reesGrade (nodeBlowupCenter c))
        (reesDegOne (nodeBlowupX_mem_center c i)) ≃+*
      idealChart (nodeBlowupCenter c) (nodeBlowupX c i) :=
  reesAwayEquivIdealChart (nodeBlowupX_mem_center c i)

end Rees

/-! ### The ring charts of the node as charts `P[I/x]` -/

section Chart

/-- The ring chart of the node files for the variable `i`: the chart `nodeBlowupChartU c`, `nodeBlowupChartV c`, `nodeBlowupChartT c` or `nodeBlowupChartT₂ c`, an `R`-subalgebra of the localization of `P` at `x = nodeBlowupX c i`. -/
noncomputable def nodeBlowupChart :
    (i : NodeBlowupVar) → Subalgebra R (Localization.Away (nodeBlowupX c i))
  | .u => nodeBlowupChartU c
  | .v => nodeBlowupChartV c
  | .t₁ => nodeBlowupChartT c
  | .t₂ => nodeBlowupChartT₂ c

theorem nodeBlowupChart_u : nodeBlowupChart c .u = nodeBlowupChartU c :=
  rfl

theorem nodeBlowupChart_v : nodeBlowupChart c .v = nodeBlowupChartV c :=
  rfl

theorem nodeBlowupChart_t₁ : nodeBlowupChart c .t₁ = nodeBlowupChartT c :=
  rfl

theorem nodeBlowupChart_t₂ : nodeBlowupChart c .t₂ = nodeBlowupChartT₂ c :=
  rfl

/-- The ring chart of the node files for the variable `i` is the chart `P[I/x]` of `Singularity.idealChart`, with `x = nodeBlowupX c i`. -/
theorem nodeBlowupChart_eq_idealChart (i : NodeBlowupVar) :
    nodeBlowupChart c i =
      (idealChart (nodeBlowupCenter c) (nodeBlowupX c i)).restrictScalars R := by
  cases i with
  | u => exact nodeBlowupChartU_eq_idealChart c
  | v => exact nodeBlowupChartV_eq_idealChart c
  | t₁ => exact nodeBlowupChartT_eq_idealChart c
  | t₂ => exact nodeBlowupChartT₂_eq_idealChart c

/-- The ring isomorphism from the ring chart of the node files to the chart `P[I/x]` of `Singularity.idealChart`. Both are subrings of `P_x` with the same elements, by `nodeBlowupChart_eq_idealChart`. -/
noncomputable def nodeBlowupChartRingEquiv (i : NodeBlowupVar) :
    nodeBlowupChart c i ≃+* idealChart (nodeBlowupCenter c) (nodeBlowupX c i) where
  toFun z := ⟨z.1, (nodeBlowupChart_eq_idealChart c i).le z.2⟩
  invFun z := ⟨z.1, (nodeBlowupChart_eq_idealChart c i).ge z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem coe_nodeBlowupChartRingEquiv (i : NodeBlowupVar) (z : nodeBlowupChart c i) :
    (nodeBlowupChartRingEquiv c i z : Localization.Away (nodeBlowupX c i)) = z :=
  rfl

end Chart

/-! ### The blowup of the node as a scheme -/

section Scheme

/-- Volume 8, Proposition 2.4.3 of the handbook. The blowup of `Spec P` along `I = (u, v, t₁, t₂)`, for `P = R[u, v, t₁, t₂] / (u v - t₁ t₂ c)`. It is the scheme `Proj S` of the Rees algebra `S` of `I`, with the grading `reesGrade I`. -/
noncomputable abbrev nodeBlowupScheme : Scheme.{u} :=
  blowupScheme (nodeBlowupCenter c)

/-- The blowup of the node is `Proj (reesGrade I)`. -/
theorem nodeBlowupScheme_eq_proj :
    nodeBlowupScheme c = Proj (reesGrade (nodeBlowupCenter c)) :=
  rfl

/-- The structure map `Proj S → Spec P` of the blowup of the node. -/
noncomputable def nodeBlowupSchemeToSpec :
    nodeBlowupScheme c ⟶ Spec (CommRingCat.of (NodeBlowupRing c)) :=
  blowupSchemeToSpec (nodeBlowupCenter c)

/-- The open set `D₊(x t)` of the blowup of the node, for `x = nodeBlowupX c i`. -/
noncomputable abbrev nodeBlowupSchemeChartOpen (i : NodeBlowupVar) : (nodeBlowupScheme c).Opens :=
  blowupSchemeChartOpen (nodeBlowupX_mem_center c i)

/-- The open set `D₊(x t)` of the blowup of the node is affine. -/
theorem isAffineOpen_nodeBlowupSchemeChartOpen (i : NodeBlowupVar) :
    IsAffineOpen (nodeBlowupSchemeChartOpen c i) :=
  isAffineOpen_blowupSchemeChartOpen (nodeBlowupX_mem_center c i)

/-- The isomorphism `D₊(x t) ≅ Spec P[I/x]` of `Singularity/Surface/Blowup/Proj.lean`, for the node, is the isomorphism `D₊(x t) ≅ Spec S_(x t)` of Mathlib followed by `Spec` of the ring isomorphism `nodeBlowupAwayEquiv c i : S_(x t) ≃ P[I/x]`. -/
theorem blowupSchemeChartIso_nodeBlowup (i : NodeBlowupVar) :
    blowupSchemeChartIso (nodeBlowupX_mem_center c i) =
      Proj.basicOpenIsoSpec (reesGrade (nodeBlowupCenter c))
          (reesDegOne (nodeBlowupX_mem_center c i)) (reesDegOne_mem (nodeBlowupX_mem_center c i))
          Nat.one_pos ≪≫
        (Scheme.Spec.mapIso (nodeBlowupAwayEquiv c i).toCommRingCatIso.op).symm :=
  rfl

/-- Volume 8, Proposition 2.4.3 of the handbook, the charts as schemes. The open subscheme `D₊(x t)` of the blowup of the node is isomorphic to `Spec` of the ring chart `nodeBlowupChart c i` of the node files, for `x = nodeBlowupX c i`. -/
noncomputable def nodeBlowupSchemeChartIso (i : NodeBlowupVar) :
    (nodeBlowupSchemeChartOpen c i).toScheme ≅ Spec (CommRingCat.of (nodeBlowupChart c i)) :=
  blowupSchemeChartIso (nodeBlowupX_mem_center c i) ≪≫
    Scheme.Spec.mapIso (nodeBlowupChartRingEquiv c i).toCommRingCatIso.op

/-- The chart `Spec` of the ring chart `nodeBlowupChart c i`, mapped to the blowup of the node. -/
noncomputable def nodeBlowupSchemeChartι (i : NodeBlowupVar) :
    Spec (CommRingCat.of (nodeBlowupChart c i)) ⟶ nodeBlowupScheme c :=
  Spec.map (nodeBlowupChartRingEquiv c i).toCommRingCatIso.inv ≫
    blowupSchemeChartι (nodeBlowupX_mem_center c i)

/-- The chart of the blowup of the node is an open immersion. -/
instance isOpenImmersion_nodeBlowupSchemeChartι (i : NodeBlowupVar) :
    IsOpenImmersion (nodeBlowupSchemeChartι c i) :=
  IsOpenImmersion.comp _ _

/-- The chart of the blowup of the node is the inverse of the isomorphism `D₊(x t) ≅ Spec` of the ring chart, followed by the inclusion of `D₊(x t)`. -/
theorem nodeBlowupSchemeChartIso_inv_ι (i : NodeBlowupVar) :
    (nodeBlowupSchemeChartIso c i).inv ≫ (nodeBlowupSchemeChartOpen c i).ι =
      nodeBlowupSchemeChartι c i := by
  rw [nodeBlowupSchemeChartIso, Iso.trans_inv, Category.assoc, blowupSchemeChartIso_inv_ι]
  rfl

/-- The image of the chart of the blowup of the node is the open set `D₊(x t)`. -/
theorem opensRange_nodeBlowupSchemeChartι (i : NodeBlowupVar) :
    (nodeBlowupSchemeChartι c i).opensRange = nodeBlowupSchemeChartOpen c i :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
    (opensRange_blowupSchemeChartι (nodeBlowupX_mem_center c i))

/-- The chart of the blowup of the node is a map over `Spec P`: followed by the structure map of the blowup, it is `Spec` of the map `P → P[I/x]` followed by the ring isomorphism `P[I/x] ≃ nodeBlowupChart c i`. -/
theorem nodeBlowupSchemeChartι_toSpec (i : NodeBlowupVar) :
    nodeBlowupSchemeChartι c i ≫ nodeBlowupSchemeToSpec c =
      Spec.map (CommRingCat.ofHom
          (algebraMap (NodeBlowupRing c) (idealChart (nodeBlowupCenter c) (nodeBlowupX c i))) ≫
        (nodeBlowupChartRingEquiv c i).toCommRingCatIso.inv) := by
  rw [nodeBlowupSchemeChartι, nodeBlowupSchemeToSpec, Category.assoc, blowupSchemeChartι_toSpec,
    Spec.map_comp]

end Scheme

/-! ### The four charts cover the blowup of the node -/

section Cover

/-- Volume 8, Proposition 2.4.3 of the handbook, the cover as schemes. The four open sets `D₊(u t)`, `D₊(v t)`, `D₊(t₁ t)` and `D₊(t₂ t)` cover the blowup of the node. -/
theorem iSup_nodeBlowupSchemeChartOpen_eq_top :
    ⨆ i, nodeBlowupSchemeChartOpen c i = ⊤ :=
  iSup_blowupSchemeChartOpen_eq_top (nodeBlowupX c)

/-- Volume 8, Proposition 2.4.3 of the handbook. The affine open cover of the blowup of the node by `Spec` of the four ring charts of the node files. -/
noncomputable def nodeBlowupSchemeChartCover : (nodeBlowupScheme c).AffineOpenCover where
  I₀ := NodeBlowupVar
  X i := CommRingCat.of (nodeBlowupChart c i)
  f i := nodeBlowupSchemeChartι c i
  idx p := (TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_nodeBlowupSchemeChartOpen_eq_top c).ge (Set.mem_univ p))).choose
  covers p := by
    change p ∈ (nodeBlowupSchemeChartι c _).opensRange
    rw [opensRange_nodeBlowupSchemeChartι]
    exact (TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_nodeBlowupSchemeChartOpen_eq_top c).ge (Set.mem_univ p))).choose_spec

theorem nodeBlowupSchemeChartCover_f (i : NodeBlowupVar) :
    (nodeBlowupSchemeChartCover c).f i = nodeBlowupSchemeChartι c i :=
  rfl

end Cover

/-! ### The four charts as explicit schemes -/

section Explicit

/-- Volume 8, Proposition 2.4.3, part 1 of the handbook, chart `u`, as schemes. The open set `D₊(u t)` of the blowup of the node is isomorphic to `Spec R[u, t₁', t₂']`. -/
noncomputable def nodeBlowupSchemeChartUIso :
    (nodeBlowupSchemeChartOpen c .u).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial NodeBlowupUVar R)) :=
  nodeBlowupSchemeChartIso c .u ≪≫
    Scheme.Spec.mapIso (nodeBlowupChartUEquiv c).toRingEquiv.toCommRingCatIso.op

/-- Volume 8, Proposition 2.4.3, part 1 of the handbook, chart `v`, as schemes. The open set `D₊(v t)` of the blowup of the node is isomorphic to `Spec R[v, t₁', t₂']`. -/
noncomputable def nodeBlowupSchemeChartVIso :
    (nodeBlowupSchemeChartOpen c .v).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial NodeBlowupVVar R)) :=
  nodeBlowupSchemeChartIso c .v ≪≫
    Scheme.Spec.mapIso (nodeBlowupChartVEquiv c).toRingEquiv.toCommRingCatIso.op

/-- Volume 8, Proposition 2.4.3, part 2 of the handbook, chart `t₁`, as schemes. The open set `D₊(t₁ t)` of the blowup of the node is isomorphic to `Spec Q` with `Q = R[u', v', t, t'] / (u' v' - t' c)`. Here `t` goes to `t₁` and `t'` goes to `t₂/t₁`. -/
noncomputable def nodeBlowupSchemeChartTIso :
    (nodeBlowupSchemeChartOpen c .t₁).toScheme ≅ Spec (CommRingCat.of (NodeBlowupQ c)) :=
  nodeBlowupSchemeChartIso c .t₁ ≪≫
    Scheme.Spec.mapIso (nodeBlowupChartTEquiv c).toRingEquiv.toCommRingCatIso.op

/-- Volume 8, Proposition 2.4.3, part 2 of the handbook, chart `t₂`, as schemes. The open set `D₊(t₂ t)` of the blowup of the node is isomorphic to `Spec Q` with `Q = R[u', v', t, t'] / (u' v' - t' c)`. Here `t` goes to `t₂` and `t'` goes to `t₁/t₂`. -/
noncomputable def nodeBlowupSchemeChartT₂Iso :
    (nodeBlowupSchemeChartOpen c .t₂).toScheme ≅ Spec (CommRingCat.of (NodeBlowupQ c)) :=
  nodeBlowupSchemeChartIso c .t₂ ≪≫
    Scheme.Spec.mapIso (nodeBlowupChartT₂Equiv c).toRingEquiv.toCommRingCatIso.op

end Explicit

end Singularity.Algebra
