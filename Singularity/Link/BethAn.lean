/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Analytification
import Singularity.Link.Compact

/-!
# From `X^beth` to `X^an`

This file maps the space `X^beth` of `Singularity.BethPoint` into the analytification `X^an` of `Singularity.AnPoint`, as in Definition 7.1.2(2) and Proposition 7.1.5 of Volume 10.

A point `w` of `X^beth` is a centre `x` with a multiplicative seminorm on `𝒪_{X,x}` bounded by `1`. Its kernel is a prime of `𝒪_{X,x}`, a point of `Spec 𝒪_{X,x}`, and the seminorm induces an absolute value on the residue field of that prime (Proposition 7.1.3(2)). The canonical morphism `Spec 𝒪_{X,x} ⟶ X` maps it to the point `(ξ_w, |·|_w)` of `X^an`, where `ξ_w` is a generization of `x`. For a section `f` over an open set that contains `x`, the value `|f|_w` at `ξ_w` is the seminorm of the germ of `f` at `x`.

The map is the image under a morphism `g : Y ⟶ X` of a point of `Y^an`, `g^an(ξ, |·|) = (g(ξ), |·| on κ(g(ξ)) ⊆ κ(ξ))` (the paragraph after Proposition 7.1.5), which is continuous and satisfies `|f|_{g^an(w)} = |g^* f|_w`.

## Main definitions and results

* `Singularity.AnPoint.map`: the map `g^an : Y^an → X^an` of a morphism `g`, with `Singularity.AnPoint.value_map` and `Singularity.AnPoint.continuous_map`.
* `Singularity.AnPoint.ofSeminorm`: the point of `(Spec R)^an` of an ultrametric seminorm on `R`, the inverse of Proposition 7.1.3(2).
* `Singularity.BethPoint.toAnPoint`: the point of `X^an` of a point of `X^beth`.
* `Singularity.BethPoint.value_toAnPoint`: its value at a section `f` over an open set that contains the centre is the seminorm of the germ of `f`.
* `Singularity.AnPoint.continuous_of_value_eq`: a map to `X^an` with the same points and the same values as a continuous map is continuous.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace AnPoint

variable {X Y : Scheme.{u}}

/-- The value of the restriction of `f` to a smaller open set `V` is the value of `f`. -/
theorem value_res (w : AnPoint X) {U V : X.Opens} (hVU : V ≤ U) (h : w.point ∈ V)
    (f : Γ(X, U)) : w.value ((X.presheaf.map (homOfLE hVU).op).hom f) = w.value f := by
  rw [value_of_mem w h, value_of_mem w (hVU h)]
  exact congrArg (fun z => w.absValue ((X.residue w.point).hom z))
    (X.presheaf.germ_res_apply (homOfLE hVU) w.point h f)

/-- The membership in a subbasic open set `{w ∈ U^an : |f|_w ∈ V}` of `X^an`. -/
theorem mem_subbasic_iff (w : AnPoint X) {U : X.Opens} (f : Γ(X, U)) (V : Set ℝ) :
    (∃ h : w.point ∈ U, w.absValue ((X.evaluation U w.point h).hom f) ∈ V) ↔
      w.point ∈ U ∧ w.value f ∈ V :=
  ⟨fun ⟨h, hV⟩ => ⟨h, by rwa [value_of_mem w h]⟩,
    fun ⟨h, hV⟩ => ⟨h, by rwa [value_of_mem w h] at hV⟩⟩

/-- Two maps to `X^an` with the same points and the same values of all sections have the same
preimages of the subbasic open sets, so one is continuous if the other is. -/
theorem continuous_of_value_eq {α : Type*} [TopologicalSpace α] {φ ψ : α → AnPoint X}
    (hψ : Continuous ψ) (hpt : ∀ a, (φ a).point = (ψ a).point)
    (hval : ∀ a (U : X.Opens) (f : Γ(X, U)), (φ a).value f = (ψ a).value f) :
    Continuous φ := by
  refine continuous_generateFrom_iff.2 fun S hS => ?_
  have hS' := TopologicalSpace.isOpen_generateFrom_of_mem hS
  rcases hS with ⟨U, rfl⟩ | ⟨U, f, V, -, rfl⟩
  · convert hS'.preimage hψ using 1
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hpt]
  · convert hS'.preimage hψ using 1
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_subbasic_iff, hpt, hval]

/-- The image `g^an(w)` of a point `w` of `Y^an` under a morphism `g : Y ⟶ X`: the point `g(ξ_w)`
with the absolute value of `w` restricted to `κ(g(ξ_w)) ⊆ κ(ξ_w)`. -/
noncomputable def map (g : Y ⟶ X) (w : AnPoint Y) : AnPoint X where
  point := g w.point
  absValue := w.absValue.comp (g.residueFieldMap w.point).hom.injective
  isNonarchimedean a b := by
    simp only [AbsoluteValue.comp_apply, map_add]
    exact w.isNonarchimedean _ _

theorem map_point (g : Y ⟶ X) (w : AnPoint Y) : (map g w).point = g w.point :=
  rfl

/-- `|f|_{g^an(w)} = |g^* f|_w`. -/
theorem value_map (g : Y ⟶ X) (w : AnPoint Y) {U : X.Opens} (f : Γ(X, U)) :
    (map g w).value f = w.value ((g.app U).hom f) := by
  by_cases h : g w.point ∈ U
  · rw [value_of_mem (map g w) h, value_of_mem w (U := g ⁻¹ᵁ U) h]
    exact congrArg w.absValue (Scheme.evaluation_naturality_apply g w.point h f)
  · have h' : w.point ∉ g ⁻¹ᵁ U := h
    simp only [value, map_point, h, h', ↓reduceDIte]

/-- The map `g^an` of a morphism `g` is continuous. -/
theorem continuous_map (g : Y ⟶ X) : Continuous (map g) := by
  refine continuous_generateFrom_iff.2 fun S hS => ?_
  rcases hS with ⟨U, rfl⟩ | ⟨U, f, V, hV, rfl⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨g ⁻¹ᵁ U, rfl⟩)
  · refine TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inr ⟨g ⁻¹ᵁ U, (g.app U).hom f, V, hV, ?_⟩)
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_subbasic_iff, value_map, map_point]
    exact Iff.rfl

section Spec

variable (R : CommRingCat.{u})

/-- The point of `(Spec R)^an` of an ultrametric multiplicative seminorm `v` on `R`, through the
bijection of Proposition 7.1.3(2): the prime `ker v` with the absolute value `|a / b| = v(a) / v(b)`
on its residue field. -/
noncomputable def ofSeminorm (v : MulRingSeminorm R) (hv : IsNonarchimedean v) :
    AnPoint (Spec R) :=
  ((bijective_toSeminorm R).2 ⟨v, hv⟩).choose

/-- The seminorm of `ofSeminorm v` is `v`. -/
theorem toSeminorm_ofSeminorm (v : MulRingSeminorm R) (hv : IsNonarchimedean v) :
    (ofSeminorm R v hv).toSeminorm R = v :=
  congrArg Subtype.val ((bijective_toSeminorm R).2 ⟨v, hv⟩).choose_spec

end Spec

end AnPoint

namespace BethPoint

variable {X : Scheme.{u}}

/-- The seminorm of a point of `X^beth` is ultrametric, since it is bounded by `1`. -/
theorem isNonarchimedean (w : BethPoint X) : IsNonarchimedean w.seminorm :=
  fun a b => seminorm_add_le_max _ w.le_one a b

/-- The point `(ξ_w, |·|_w)` of `X^an` of a point `w` of `X^beth` (Definition 7.1.2(2)): the image
of the point of `Spec 𝒪_{X,x}` given by the seminorm of `w` at its centre `x` under the canonical
morphism `Spec 𝒪_{X,x} ⟶ X`. -/
noncomputable def toAnPoint (w : BethPoint X) : AnPoint X :=
  AnPoint.map (X.fromSpecStalk w.centre) (AnPoint.ofSeminorm _ w.seminorm w.isNonarchimedean)

/-- The centre of `w` is a specialization of `ξ_w`. -/
theorem toAnPoint_point_specializes (w : BethPoint X) : w.toAnPoint.point ⤳ w.centre := by
  have h : w.toAnPoint.point ∈ Set.range (X.fromSpecStalk w.centre) := ⟨_, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at h

/-- The value of a section `f` over an open set that contains the centre of `w` at the point
`ξ_w` of `X^an` is the seminorm of the germ of `f` at the centre. -/
theorem value_toAnPoint (w : BethPoint X) {U : X.Opens} (hw : w.centre ∈ U) (f : Γ(X, U)) :
    w.toAnPoint.value f = sectionValue U w f := by
  have hU : (X.fromSpecStalk w.centre) (AnPoint.ofSeminorm _ w.seminorm w.isNonarchimedean).point
      ∈ U :=
    (toAnPoint_point_specializes w).mem_open U.isOpen hw
  rw [toAnPoint, AnPoint.value_map, Scheme.fromSpecStalk_app hw, CommRingCat.hom_comp,
    RingHom.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply, AnPoint.value_res _ le_top hU,
    ← AnPoint.toSeminorm_apply, AnPoint.toSeminorm_ofSeminorm]
  exact (sectionValue_of_mem hw f).symm

end BethPoint

end Singularity
