/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Singularity.Link.AffineLink
import Singularity.Link.BethAnTopology

/-!
# The topology of `X^beth` for a separated scheme

This file proves Proposition 7.3.4(2) of Volume 10: for a separated, quasi-compact, locally Noetherian scheme `X`, the topology of `X^beth` given by the norms of ideal sheaves is the topology induced from `X^an` by `w ↦ (ξ_w, |·|_w)`, the topology of Definition 7.3.2 in the book.

## The proof

The topology of ideal norms is finer (`Singularity.BethPoint.continuous_toAnPoint`). For the converse, let `C` be closed in `X^beth` and cover `X` by finitely many affine open sets `U`. It is enough that each `C ∩ U^beth` is closed for the topology from `X^an`, where `U^beth` is the set of points centred in `U`.

1. `U^beth` is closed for the topology from `X^an` (`Singularity.BethPoint.exists_isOpen_preimage_eq_setOf_centre_notMem`), which is the claim of the book. Let `w` be centred at `x ∉ U` and let `V` be an affine open set containing `x`. As `X` is separated, `U ∩ V` is affine and `Γ(X, U) ⊗ Γ(X, V) → Γ(X, U ∩ V)` is surjective (`Singularity.mem_closure_res_mul_res`): `U ∩ V → U × V` is a base change of the diagonal of `X`, hence a closed immersion into an affine scheme. The basic open sets `D(c) ⊆ U ∩ V` with `c ∈ Γ(X, V)` cover `U ∩ V` and miss `x`, so `1 = Σ b_i c_i` on `U ∩ V` with `b_i ∈ Γ(X, U)` and `c_i ∈ Γ(X, V)` vanishing at `x` (`Singularity.one_mem_closure_res_mul_res`). At a point `v` of `U^beth` with `ξ_v ∈ V` this gives `1 ≤ max_i |b_i|_v |c_i|_v ≤ max_i |c_i|_v`, since `|b_i|_v ≤ 1`, while `|c_i|_w < 1`. So `{u : ξ_u ∈ V, |c_i|_u < 1 for all i}` is a neighbourhood of `w` in `X^an` that misses `U^beth`.
2. The set `K = C ∩ U^beth` is compact, so its image under `w ↦ (f ↦ |f|_w)` in `Γ(X, U) → ℝ` is closed, and this map is injective on `U^beth` (Proposition 7.3.4(1), `Singularity.BethPoint.isEmbedding_sectionValue`). The map factors through `X^an` on `U^beth`, and on the open set `{u : ξ_u ∈ U}` of `X^an` the values `u ↦ |f|_u` are continuous. So the complement of `K` is the union of the complement of `U^beth` and the preimage of an open set of `X^an`.

## Main results

* `Singularity.map_appLE_fromSpec`: sections over `U` pulled back along a morphism into `Spec Γ(X, U)`.
* `Singularity.mem_closure_res_mul_res`: for affine open sets `U`, `V` of a separated scheme, `Γ(X, U) ⊗ Γ(X, V) → Γ(X, U ∩ V)` is surjective.
* `Singularity.BethPoint.exists_isOpen_preimage_eq_setOf_centre_notMem`: `U^beth` is closed for the topology from `X^an`.
* `Singularity.BethPoint.topology_eq_induced`: Proposition 7.3.4(2).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

open scoped TensorProduct

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- For an affine open set `U` and a morphism `p : Y ⟶ Spec Γ(X, U)`, restricting a section from
`U` to `W ⊆ U` and pulling it back along `p ≫ U.fromSpec` is pulling it back along `p`. -/
theorem map_appLE_fromSpec {Y : Scheme.{u}} {U W : X.Opens} (hU : IsAffineOpen U) (hWU : W ≤ U)
    (p : Y ⟶ Spec Γ(X, U)) (e : ⊤ ≤ (p ≫ hU.fromSpec) ⁻¹ᵁ W) :
    X.presheaf.map (homOfLE hWU).op ≫ (p ≫ hU.fromSpec).appLE W ⊤ e =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ p.appTop := by
  have e' : ⊤ ≤ p ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) := fun x hx => hWU (e hx)
  calc X.presheaf.map (homOfLE hWU).op ≫ (p ≫ hU.fromSpec).appLE W ⊤ e
      = hU.fromSpec.app U ≫ p.appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ e' := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.comp_appLE]
    _ = (Scheme.ΓSpecIso Γ(X, U)).inv ≫ p.appTop := by
        rw [hU.fromSpec_app_self, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appTop,
          Scheme.Hom.app_eq_appLE]
        rfl

attribute [local instance] ULift.algebra' in
/-- For affine open sets `U` and `V` of a separated scheme `X`, every section over `U ∩ V` is a sum
of products `b|_{U ∩ V} c|_{U ∩ V}` with `b ∈ Γ(X, U)` and `c ∈ Γ(X, V)`: the map
`Γ(X, U) ⊗ Γ(X, V) → Γ(X, U ∩ V)` is surjective, since `U ∩ V → U × V` is a closed immersion. -/
theorem mem_closure_res_mul_res [X.IsSeparated] {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (a : Γ(X, U ⊓ V)) :
    a ∈ AddSubmonoid.closure {y | ∃ (b : Γ(X, U)) (c : Γ(X, V)),
      y = (X.presheaf.map (homOfLE inf_le_left).op).hom b *
        (X.presheaf.map (homOfLE inf_le_right).op).hom c} := by
  let f := hU.fromSpec
  let g := hV.fromSpec
  let i : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) := specULiftZIsTerminal.from X
  have hf : f ≫ i = Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) Γ(X, U))) :=
    specULiftZIsTerminal.hom_ext _ _
  have hg : g ≫ i = Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) Γ(X, V))) :=
    specULiftZIsTerminal.hom_ext _ _
  let m : pullback f g ⟶ Spec (.of (Γ(X, U) ⊗[ULift.{u} ℤ] Γ(X, V))) :=
    pullback.mapDesc f g i ≫ (pullback.congrHom hf hg).hom ≫
      (pullbackSpecIso (ULift.{u} ℤ) Γ(X, U) Γ(X, V)).hom
  have hm₁ : m ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      pullback.fst f g := by
    simp [m]
  have hm₂ : m ≫ Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := ULift.{u} ℤ)
        (A := Γ(X, U)) (B := Γ(X, V))))) = pullback.snd f g := by
    simp [m]
  have hsurj : Function.Surjective m.appTop := m.app_surjective ⊤ (isAffineOpen_top _)
  let h := pullback.fst f g ≫ f
  have hrange : h.opensRange = U ⊓ V := by
    ext1
    rw [Scheme.Hom.coe_opensRange, IsOpenImmersion.range_pullback_to_base_of_left,
      hU.range_fromSpec, hV.range_fromSpec]
    rfl
  have hpre : h ⁻¹ᵁ (U ⊓ V) = ⊤ := by
    rw [← hrange, Scheme.Hom.preimage_opensRange]
  let θ := h.appLE (U ⊓ V) ⊤ hpre.ge
  have hθ : Function.Injective θ := by
    have : IsIso (h.app (U ⊓ V)) := h.isIso_app _ hrange.ge
    have : homOfLE hpre.ge = eqToHom hpre.symm := Subsingleton.elim _ _
    have : IsIso θ := by
      simp only [θ, Scheme.Hom.appLE, this, eqToHom_op, eqToHom_map]
      infer_instance
    exact (ConcreteCategory.bijective_of_isIso θ).1
  have hθ₁ : X.presheaf.map (homOfLE inf_le_left).op ≫ θ =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
        (Scheme.ΓSpecIso _).inv ≫ m.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, hm₁]
    exact map_appLE_fromSpec hU inf_le_left (pullback.fst f g) _
  have hθ₂ : X.presheaf.map (homOfLE inf_le_right).op ≫ θ =
      CommRingCat.ofHom (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight
        (R := ULift.{u} ℤ)
        (A := Γ(X, U)) (B := Γ(X, V)))) ≫ (Scheme.ΓSpecIso _).inv ≫ m.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, hm₂]
    have gen (k : pullback f g ⟶ X) (hk : k = pullback.snd f g ≫ g)
        (e : ⊤ ≤ k ⁻¹ᵁ (U ⊓ V)) : X.presheaf.map (homOfLE inf_le_right).op ≫ k.appLE _ ⊤ e =
          (Scheme.ΓSpecIso Γ(X, V)).inv ≫ (pullback.snd f g).appTop := by
      subst hk
      exact map_appLE_fromSpec hV inf_le_right (pullback.snd f g) e
    exact gen h pullback.condition _
  let φ : Γ(X, U) ⊗[ULift.{u} ℤ] Γ(X, V) →+* Γ(pullback f g, ⊤) :=
    ((Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[ULift.{u} ℤ] Γ(X, V)))).inv ≫ m.appTop).hom
  have hφ : Function.Surjective φ :=
    hsurj.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2
  have e₁ (b : Γ(X, U)) : θ ((X.presheaf.map (homOfLE inf_le_left).op).hom b) =
      φ (Algebra.TensorProduct.includeLeftRingHom b) :=
    congrArg (fun ψ => ψ.hom b) hθ₁
  have e₂ (c : Γ(X, V)) : θ ((X.presheaf.map (homOfLE inf_le_right).op).hom c) =
      φ (Algebra.TensorProduct.includeRight c) :=
    congrArg (fun ψ => ψ.hom c) hθ₂
  have key (τ : Γ(X, U) ⊗[ULift.{u} ℤ] Γ(X, V)) : ∃ y ∈ AddSubmonoid.closure {y | ∃ (b : Γ(X, U))
      (c : Γ(X, V)), y = (X.presheaf.map (homOfLE inf_le_left).op).hom b *
        (X.presheaf.map (homOfLE inf_le_right).op).hom c}, θ y = φ τ := by
    induction τ using TensorProduct.inductionOn with
    | tmul b c =>
      refine ⟨_, AddSubmonoid.subset_closure ⟨b, c, rfl⟩, ?_⟩
      rw [map_mul, e₁, e₂, ← map_mul]
      congr 1
      simp
    | add τ₁ τ₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁, h₁⟩ := h₁
      obtain ⟨y₂, hy₂, h₂⟩ := h₂
      exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, h₁, h₂, map_add]⟩
  obtain ⟨τ, hτ⟩ := hφ (θ a)
  obtain ⟨y, hy, e⟩ := key τ
  rw [hτ] at e
  exact hθ e ▸ hy

/-- Let `x` be a point outside an affine open set `U` of a separated scheme `X`, and `V` an affine
open set. Then `1 = Σ b_i c_i` on `U ∩ V`, with `b_i ∈ Γ(X, U)` and `c_i ∈ Γ(X, V)` vanishing at
`x`. -/
theorem one_mem_closure_res_mul_res [X.IsSeparated] {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) {x : X} (hx : x ∉ U) :
    (1 : Γ(X, U ⊓ V)) ∈ AddSubmonoid.closure {y | ∃ (b : Γ(X, U)) (c : Γ(X, V)),
      x ∉ X.basicOpen c ∧ y = (X.presheaf.map (homOfLE inf_le_left).op).hom b *
        (X.presheaf.map (homOfLE inf_le_right).op).hom c} := by
  set resL := (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom
  set resR := (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom
  set M := AddSubmonoid.closure {y | ∃ (b : Γ(X, U)) (c : Γ(X, V)),
    x ∉ X.basicOpen c ∧ y = resL b * resR c}
  have hmul : ∀ a : Γ(X, U ⊓ V), ∀ y ∈ M, a * y ∈ M := by
    intro a y hy
    induction mem_closure_res_mul_res hU hV a using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨b', c', rfl⟩ := ha
      induction hy using AddSubmonoid.closure_induction with
      | mem y hy =>
        obtain ⟨b, c, hc, rfl⟩ := hy
        refine AddSubmonoid.subset_closure ⟨b' * b, c' * c, ?_, ?_⟩
        · rw [Scheme.basicOpen_mul]
          exact fun h => hc h.2
        · rw [map_mul, map_mul]
          ring
      | zero => rw [mul_zero]; exact zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | zero => rw [zero_mul]; exact zero_mem _
    | add a₁ a₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  have hspan : Ideal.span (resR '' {c | x ∉ X.basicOpen c}) = ⊤ := by
    refine (hU.inf hV).self_le_iSup_basicOpen_iff.1 fun z hz => ?_
    obtain ⟨c, hcle, hzc⟩ := hV.exists_basicOpen_le (V := U ⊓ V) ⟨z, hz⟩ hz.2
    have hxc : x ∉ X.basicOpen c := fun h => hx (hcle h).1
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨resR c, c, hxc, rfl⟩, ?_⟩
    rw [Scheme.basicOpen_res]
    exact ⟨hz, hzc⟩
  have hle : ∀ y ∈ Ideal.span (resR '' {c | x ∉ X.basicOpen c}), y ∈ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, rfl⟩ := hy
      exact AddSubmonoid.subset_closure ⟨1, c, hc, by rw [map_one, one_mul]⟩
    | zero => exact zero_mem _
    | add y₁ y₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a y _ hy => exact hmul a y hy
  exact hle 1 (hspan ▸ Submodule.mem_top)

namespace AnPoint

/-- The set of points `u` of `X^an` with `ξ_u ∈ U` is open. -/
theorem isOpen_setOf_point_mem (U : X.Opens) : IsOpen {u : AnPoint X | u.point ∈ U} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, rfl⟩)

/-- On the open set `{u : ξ_u ∈ U}` of `X^an` the value `u ↦ |f|_u` of a section `f` over `U` is
continuous. -/
theorem continuousOn_value {U : X.Opens} (f : Γ(X, U)) :
    ContinuousOn (fun u : AnPoint X => u.value f) {u | u.point ∈ U} := by
  refine (continuousOn_open_iff (isOpen_setOf_point_mem U)).2 fun V hV => ?_
  have hS : {u : AnPoint X | ∃ h : u.point ∈ U,
      u.absValue ((X.evaluation U u.point h).hom f) ∈ V} ∈ subbasis X :=
    Or.inr ⟨U, f, V, hV, rfl⟩
  convert TopologicalSpace.isOpen_generateFrom_of_mem hS using 1
  ext u
  exact (mem_subbasic_iff u f V).symm

/-- The value `|f|_u` of a section at a point of `X^an` is nonnegative. -/
theorem value_nonneg (u : AnPoint X) {U : X.Opens} (f : Γ(X, U)) : 0 ≤ u.value f := by
  unfold value
  split_ifs
  exacts [AbsoluteValue.nonneg _ _, le_rfl]

end AnPoint

namespace BethPoint

/-- The point `ξ_w` of a point `w` of `X^beth` centred in an open set `U` lies in `U`. -/
theorem toAnPoint_point_mem {w : BethPoint X} {U : X.Opens} (hw : w.centre ∈ U) :
    w.toAnPoint.point ∈ U :=
  (toAnPoint_point_specializes w).mem_open U.isOpen hw

/-- Proposition 7.3.4(2), the step of the book: for an affine open set `U` of a separated locally
Noetherian scheme, the points of `X^beth` not centred in `U` are the preimage of an open set of
`X^an`, so `U^beth` is closed for the topology induced from `X^an`. -/
theorem exists_isOpen_preimage_eq_setOf_centre_notMem [X.IsSeparated] [IsLocallyNoetherian X]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ T : Set (AnPoint X), IsOpen T ∧ toAnPoint ⁻¹' T = {w : BethPoint X | w.centre ∉ U} := by
  have key : ∀ w : BethPoint X, w.centre ∉ U → ∃ T : Set (AnPoint X), IsOpen T ∧
      w.toAnPoint ∈ T ∧ ∀ v : BethPoint X, v.centre ∈ U → v.toAnPoint ∉ T := by
    intro w hw
    obtain ⟨⟨V, hV⟩, hxV⟩ := exists_affineOpens_mem w.centre
    have hwV := toAnPoint_point_mem hxV
    have step : ∀ y ∈ AddSubmonoid.closure {y | ∃ (b : Γ(X, U)) (c : Γ(X, V)),
        w.centre ∉ X.basicOpen c ∧ y = (X.presheaf.map (homOfLE inf_le_left).op).hom b *
          (X.presheaf.map (homOfLE inf_le_right).op).hom c},
        ∃ T : Set (AnPoint X), IsOpen T ∧ w.toAnPoint ∈ T ∧
          ∀ v : BethPoint X, v.centre ∈ U → v.toAnPoint ∈ T → v.toAnPoint.value y < 1 := by
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem y hy =>
        obtain ⟨b, c, hc, rfl⟩ := hy
        refine ⟨{u | u.point ∈ V ∧ u.value c ∈ Set.Iio 1}, ?_, ⟨hwV, ?_⟩, ?_⟩
        · have hS : {u : AnPoint X | ∃ h : u.point ∈ V,
              u.absValue ((X.evaluation V u.point h).hom c) ∈ Set.Iio 1} ∈ AnPoint.subbasis X :=
            Or.inr ⟨V, c, Set.Iio 1, isOpen_Iio, rfl⟩
          convert TopologicalSpace.isOpen_generateFrom_of_mem hS using 1
          ext u
          exact (AnPoint.mem_subbasic_iff u c _).symm
        · rw [Set.mem_Iio, value_toAnPoint w hxV]
          exact (sectionValue_lt_one_iff hxV c).2 hc
        · rintro v hv ⟨-, hvc⟩
          by_cases hp : v.toAnPoint.point ∈ U ⊓ V
          · rw [AnPoint.value_of_mem _ hp, map_mul, map_mul, ← AnPoint.value_of_mem _ hp,
              ← AnPoint.value_of_mem _ hp, AnPoint.value_res _ inf_le_left hp,
              AnPoint.value_res _ inf_le_right hp,
              value_toAnPoint v hv, sectionValue_of_mem hv]
            exact (mul_le_of_le_one_left (AnPoint.value_nonneg _ _) (v.le_one _)).trans_lt hvc
          · simp only [AnPoint.value, hp, dite_false, zero_lt_one]
      | zero =>
        refine ⟨Set.univ, isOpen_univ, trivial, fun v _ _ => ?_⟩
        simp only [AnPoint.value, map_zero, dite_eq_ite, ite_self, zero_lt_one]
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨T₁, hT₁, hw₁, h₁⟩ := h₁
        obtain ⟨T₂, hT₂, hw₂, h₂⟩ := h₂
        refine ⟨T₁ ∩ T₂, hT₁.inter hT₂, ⟨hw₁, hw₂⟩, fun v hv hvT => ?_⟩
        by_cases hp : v.toAnPoint.point ∈ U ⊓ V
        · have e := fun y : Γ(X, U ⊓ V) => AnPoint.value_of_mem v.toAnPoint hp y
          rw [e, map_add]
          refine (v.toAnPoint.isNonarchimedean _ _).trans_lt (max_lt ?_ ?_)
          · rw [← e]; exact h₁ v hv hvT.1
          · rw [← e]; exact h₂ v hv hvT.2
        · simp only [AnPoint.value, hp, dite_false, zero_lt_one]
    obtain ⟨T, hT, hwT, hvT⟩ := step 1 (one_mem_closure_res_mul_res hU hV hw)
    refine ⟨T ∩ {u | u.point ∈ V}, hT.inter (AnPoint.isOpen_setOf_point_mem V), ⟨hwT, hwV⟩,
      fun v hv hvT' => ?_⟩
    have hp : v.toAnPoint.point ∈ U ⊓ V := ⟨toAnPoint_point_mem hv, hvT'.2⟩
    have := hvT v hv hvT'.1
    rw [AnPoint.value_of_mem _ hp, map_one, map_one] at this
    exact lt_irrefl _ this
  choose! T hT hwT hvT using key
  refine ⟨⋃ w ∈ {w : BethPoint X | w.centre ∉ U}, T w, isOpen_biUnion fun w hw => hT w hw, ?_⟩
  ext v
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨w, hw, hv⟩ hvU => hvT w hw v hvU hv, fun hv => ⟨v, hv, hwT v hv⟩⟩

/-- For a closed set `C` of `X^beth` and an affine open set `U` of a separated quasi-compact locally
Noetherian scheme, the complement of `C ∩ U^beth` is the preimage of an open set of `X^an`. -/
theorem exists_isOpen_preimage_eq_compl [X.IsSeparated] [CompactSpace X] [IsLocallyNoetherian X]
    {U : X.Opens} (hU : IsAffineOpen U) {C : Set (BethPoint X)} (hC : IsClosed C) :
    ∃ T : Set (AnPoint X), IsOpen T ∧ toAnPoint ⁻¹' T = (C ∩ {w | w.centre ∈ U})ᶜ := by
  set A := {w : BethPoint X | w.centre ∈ U}
  have hK : IsCompact (C ∩ A) := (hC.inter (isClosed_setOf_centre_mem U)).isCompact
  have hemb := isEmbedding_sectionValue ⟨U, hU⟩
  have hΦc : ContinuousOn (sectionValue U) A :=
    continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  have hΦi : Set.InjOn (sectionValue U) A := fun w hw w' hw' e =>
    congrArg Subtype.val (hemb.injective (a₁ := ⟨w, hw⟩) (a₂ := ⟨w', hw'⟩) e)
  have hF : IsClosed (sectionValue U '' (C ∩ A)) :=
    (hK.image_of_continuousOn (hΦc.mono Set.inter_subset_right)).isClosed
  have hΨ : ∀ w ∈ A, (fun (u : AnPoint X) (f : Γ(X, U)) => u.value f) w.toAnPoint =
      sectionValue U w := fun w hw => funext fun f => value_toAnPoint w hw f
  obtain ⟨T₀, hT₀, hT₀eq⟩ := exists_isOpen_preimage_eq_setOf_centre_notMem hU
  let W := {u : AnPoint X | u.point ∈ U} ∩
    (fun (u : AnPoint X) (f : Γ(X, U)) => u.value f) ⁻¹' (sectionValue U '' (C ∩ A))ᶜ
  have hW : IsOpen W :=
    (continuousOn_pi.2 fun f => AnPoint.continuousOn_value f).isOpen_inter_preimage
      (AnPoint.isOpen_setOf_point_mem U) hF.isOpen_compl
  refine ⟨T₀ ∪ W, hT₀.union hW, ?_⟩
  ext w
  rw [Set.preimage_union, hT₀eq]
  by_cases hw : w ∈ A
  · have hwA : w.centre ∈ U := hw
    simp only [Set.mem_union, Set.mem_ofPred_eq, hwA, not_true_eq_false, false_or,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, W, toAnPoint_point_mem hwA,
      true_and, hΨ w hw]
    exact ⟨fun h hC' => h ⟨w, hC', rfl⟩,
      fun h ⟨w', hw', e⟩ => h ⟨hΦi hw'.2 hw e ▸ hw'.1, hw⟩⟩
  · have hwA : w.centre ∉ U := hw
    simp only [Set.mem_union, Set.mem_ofPred_eq, hwA, not_false_eq_true, true_or,
      Set.mem_compl_iff, Set.mem_inter_iff]
    exact iff_of_true trivial fun h => hw h.2

/-- Proposition 7.3.4(2) of Volume 10: for a separated, quasi-compact, locally Noetherian scheme
`X`, the topology of `X^beth` given by the norms of ideal sheaves is the topology induced from
`X^an` by `w ↦ (ξ_w, |·|_w)`, the topology of Definition 7.3.2 in the book. -/
theorem topology_eq_induced [X.IsSeparated] [CompactSpace X] [IsLocallyNoetherian X] :
    (inferInstance : TopologicalSpace (BethPoint X)) =
      TopologicalSpace.induced toAnPoint inferInstance := by
  refine le_antisymm continuous_toAnPoint.le_induced (TopologicalSpace.le_def.2 fun S hS => ?_)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => (V.1 : Set X))
    (fun V => V.1.isOpen) fun x _ => by
      obtain ⟨V, hV⟩ := exists_affineOpens_mem x
      exact Set.mem_iUnion.2 ⟨V, hV⟩
  choose T hT hTeq using fun V : X.affineOpens =>
    exists_isOpen_preimage_eq_compl V.2 hS.isClosed_compl
  refine isOpen_induced_iff.2 ⟨⋂ V ∈ t, T V, isOpen_biInter_finset fun V _ => hT V, ?_⟩
  rw [Set.preimage_iInter₂]
  simp_rw [hTeq]
  ext w
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and]
  refine ⟨fun h => ?_, fun h V _ hwS _ => hwS h⟩
  by_contra hwS
  obtain ⟨V, hV, hw⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w.centre))
  exact h V hV hwS hw

end BethPoint

end Singularity
