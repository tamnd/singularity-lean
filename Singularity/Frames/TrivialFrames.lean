/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GlobalR
import Singularity.Frames.GradedPair
import Singularity.Frames.PropertyRCases
import Singularity.Scheme.Dimension

/-!
# The trivial frames of a pair

This file constructs the trivial frames of Definition 12.1.1 of Volume 10. Let `Y` be a normal integral variety over `k` and `π` an invertible ideal sheaf on `Y` such that `Y` is regular off the support of `π`. The trivial frame on `(Y, π)` is the link frame with variety `Y`, boundary `π`, the trivial torus and the trivial chain. In the book `Y` is a connected component of the normalized blowup `X₁` of the normalization of a pair `(X, B)`, and `π` is the inverse image of the ideal of `B`.

The trivial torus has rank `0`, so its only weight is `0`, and the weight space `K_0` is the whole function field. Every additive subgroup is then graded. The trivial chain is empty, so the conditions on flows are empty.

By Lemma 11.1.2(4) (`LinkFrame.trdeg_eq`), `trdeg_k K = n(A) + j(A)` for every link frame `A`, and the dimension of `Y` is `trdeg_k K` (`topologicalKrullDim_eq_toENat_trdeg`). So `n(A) ≤ dim Y`. For a trivial frame this is an equality (Exercise 12.6.1), but only the inequality is used.

The stable ideals of a trivial frame are the ideal sheaves whose support lies in the support of `π` (`LinkFrame.isStable_iff_of_isTrivial`). So the absolute form of global property (R) (`LinkFrame.HasGlobalR.exists_controls_univ`) gives, for every such `J`, one such `I` that controls `J` at every point of the link `L(Y, π)`. This is how global property (R) enters Proposition 12.1.2 and Step 2 of the proof of Theorem 12.3.1.

## Main definitions

* `Singularity.LinkFrame.trivialFrame`: the trivial frame on `(Y, π)` (Definition 12.1.1).
* `Singularity.TrivialFramesHaveGlobalR`: the trivial frames over a normal integral variety with a boundary ideal have global property (R).

## Main results

* `Singularity.LinkFrame.isTrivial_trivialFrame`: the trivial frame has the trivial torus and the trivial chain.
* `Singularity.LinkFrame.n_le_of_topologicalKrullDim_le`: `n(A) ≤ dim X` for every link frame.
* `Singularity.LinkFrame.exists_controls_of_trivialFrame`: global property (R) of the trivial frame on `(Y, π)` gives an ideal sheaf that controls `J` at every point of the link.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- An additive subgroup is graded by the constant family `⊤` over a nonempty index type. -/
theorem isGradedBy_top {Λ K : Type*} [Nonempty Λ] [AddCommGroup K] (S : AddSubgroup K) :
    IsGradedBy (fun _ : Λ => (⊤ : AddSubgroup K)) S := by
  simp only [IsGradedBy, inf_top_eq, iSup_const]

/-- The trivial frame on `(Y, π)` (Definition 12.1.1): the link frame with variety `Y`, boundary `π`, the trivial torus of rank `0`, whose only weight space `K_0` is the function field, and the trivial chain of length `0`. Here `Y` is a normal integral variety over `k`, `π` is invertible, and `Y` is regular off the support of `π`. Each point gets an affine open neighbourhood as its torus stable open set. -/
noncomputable def trivialFrame (Y : Scheme.{u}) (f : Y ⟶ Spec (.of k)) [IsVariety Y f]
    [IsIntegral Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (π : Y.IdealSheafData)
    (hπ : ∀ y : Y, ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y), stalkIdeal π y = Ideal.span {a})
    (hreg : (π.support : Set Y)ᶜ ⊆ regularLocus Y) : LinkFrame k where
  X := Y
  toBase := f
  isIntegrallyClosed := hY
  boundary := π
  boundary_invertible := hπ
  regular_off_boundary := hreg
  rank := 0
  weight _ := ⊤
  mul_mem_weight _ _ _ _ _ _ := AddSubgroup.mem_top _
  inv_mem_weight _ _ _ := AddSubgroup.mem_top _
  base_mem_weight _ := AddSubgroup.mem_top _
  independent := iSupIndep_subsingleton _
  stableOpen y := ⟨_, (exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial).choose_spec.1⟩
  mem_stableOpen y := (exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial).choose_spec.2.1
  graded _ := isGradedBy_top _
  boundary_graded _ := isGradedBy_top _
  chainLength := 0
  flow := Fin.elim0
  radius := Fin.elim0
  radius_pos i := i.elim0
  constantCoeff_flow i := i.elim0
  flow_weight i := i.elim0
  flow_boundary := OnDomain.of_forall fun i => i.elim0

/-- The trivial frame has the trivial torus and the trivial chain. -/
theorem isTrivial_trivialFrame (Y : Scheme.{u}) (f : Y ⟶ Spec (.of k)) [IsVariety Y f]
    [IsIntegral Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (π : Y.IdealSheafData)
    (hπ : ∀ y : Y, ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y), stalkIdeal π y = Ideal.span {a})
    (hreg : (π.support : Set Y)ᶜ ⊆ regularLocus Y) :
    (trivialFrame Y f hY π hπ hreg).IsTrivial :=
  ⟨rfl, rfl⟩

/-- The effective dimension of a link frame is at most the dimension of its variety: `trdeg_k K = n(A) + j(A)` (Lemma 11.1.2(4)), and the dimension of `X` is `trdeg_k K`. -/
theorem n_le_of_topologicalKrullDim_le (A : LinkFrame.{u} k) {d : ℕ}
    (h : topologicalKrullDim A.X ≤ d) : A.n ≤ d := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hdim : topologicalKrullDim A.X =
      ((@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toENat : WithBot ℕ∞) :=
    topologicalKrullDim_eq_toENat_trdeg A.toBase
  rw [hdim, A.trdeg_eq, ← Nat.cast_add, Cardinal.toENat_nat] at h
  have h' : A.n + A.j ≤ d := by exact_mod_cast h
  omega

/-- The absolute form of global property (R) of the trivial frame on `(Y, π)` gives, for every ideal sheaf `J` whose support lies in the support of `π`, an ideal sheaf `I` whose support lies in the support of `π` and which controls `J` at every point of the link `L(Y, π)`. -/
theorem HasAbsoluteGlobalR.exists_controls_of_trivialFrame {p : ℕ} {Y : Scheme.{u}}
    {f : Y ⟶ Spec (.of k)} [IsVariety Y f] [IsIntegral Y]
    {hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)} {π : Y.IdealSheafData}
    {hπ : ∀ y : Y, ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y), stalkIdeal π y = Ideal.span {a}}
    {hreg : (π.support : Set Y)ᶜ ⊆ regularLocus Y}
    (hA : (trivialFrame Y f hY π hπ hreg).HasAbsoluteGlobalR p) {J : Y.IdealSheafData}
    (hJ : (J.support : Set Y) ⊆ π.support) :
    ∃ I : Y.IdealSheafData, (I.support : Set Y) ⊆ π.support ∧
      ∀ w : LinkPoint Y π, ControlsAt p π I J w.toBethPoint := by
  have hT := isTrivial_trivialFrame Y f hY π hπ hreg
  obtain ⟨I, hI, hIJ⟩ := hA J ((isStable_iff_of_isTrivial _ hT J).2 hJ)
  exact ⟨I, (isStable_iff_of_isTrivial _ hT I).1 hI, hIJ⟩

/-- The absolute form of global property (R) (the Remark after Definition 11.1.9) for the trivial frame on `(Y, π)`. If the trivial frame has global property (R), then for every ideal sheaf `J` whose support lies in the support of `π` there is an ideal sheaf `I` whose support lies in the support of `π` and which controls `J` at every point of the link `L(Y, π)`. The stable ideals of a trivial frame are the ideal sheaves with support in that of `π` (`isStable_iff_of_isTrivial`). -/
theorem exists_controls_of_trivialFrame {p : ℕ} {Y : Scheme.{u}} {f : Y ⟶ Spec (.of k)}
    [IsVariety Y f] [IsIntegral Y] {hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)}
    {π : Y.IdealSheafData}
    {hπ : ∀ y : Y, ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y), stalkIdeal π y = Ideal.span {a}}
    {hreg : (π.support : Set Y)ᶜ ⊆ regularLocus Y}
    (hA : (trivialFrame Y f hY π hπ hreg).HasGlobalR p) {J : Y.IdealSheafData}
    (hJ : (J.support : Set Y) ⊆ π.support) :
    ∃ I : Y.IdealSheafData, (I.support : Set Y) ⊆ π.support ∧
      ∀ w : LinkPoint Y π, ControlsAt p π I J w.toBethPoint :=
  hA.hasAbsoluteGlobalR.exists_controls_of_trivialFrame hJ

end LinkFrame

open CategoryTheory in
/-- Global property (R) of the trivial frames over a normal integral variety `Y` with a boundary ideal sheaf `D` (Definition 12.1.1 of Volume 10). For every normalized blowup `p₁ : X₁ ⟶ Y` along `D` the trivial frame on `(X₁, D 𝒪_{X₁})` has global property (R) for the characteristic `p`. In the book `Y` is a component of the normalization of a pair `(X, B)`, `D` the inverse image of the ideal of `B`, and `X₁` a component of the model `X₁` of Proposition 8.2.2. Two normalized blowups along `D` are isomorphic over `Y` (`IsNormalizedBlowup.exists_iso`), so this is a condition on one frame. The properties of `X₁` and `D 𝒪_{X₁}` that `LinkFrame.trivialFrame` needs are arguments; they hold when `Y` is regular off the support of `D` and that support is nowhere dense (`exists_normalizedBlowup_model`). -/
def TrivialFramesHaveGlobalR (p : ℕ) {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (D : Y.IdealSheafData) : Prop :=
  ∀ (X₁ : Scheme.{u}) (p₁ : X₁ ⟶ Y), IsNormalizedBlowup p₁ D →
    ∀ [IsVariety X₁ (p₁ ≫ f)], ∀ [IsIntegral X₁],
      ∀ (hX₁ : ∀ y : X₁, IsIntegrallyClosed (X₁.presheaf.stalk y))
      (hπ : ∀ y : X₁, ∃ a ∈ nonZeroDivisors (X₁.presheaf.stalk y),
        stalkIdeal (D.comap p₁) y = Ideal.span {a})
      (hreg : ((D.comap p₁).support : Set X₁)ᶜ ⊆ regularLocus X₁),
      (LinkFrame.trivialFrame X₁ (p₁ ≫ f) hX₁ (D.comap p₁) hπ hreg).HasGlobalR p

open CategoryTheory in
/-- The absolute form of global property (R) of the trivial frames over a normal integral variety `Y` with a boundary ideal sheaf `D`: for every normalized blowup `p₁ : X₁ ⟶ Y` along `D` the trivial frame on `(X₁, D 𝒪_{X₁})` has the absolute form of global property (R) (`LinkFrame.HasAbsoluteGlobalR`). -/
def TrivialFramesHaveAbsoluteGlobalR (p : ℕ) {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (D : Y.IdealSheafData) : Prop :=
  ∀ (X₁ : Scheme.{u}) (p₁ : X₁ ⟶ Y), IsNormalizedBlowup p₁ D →
    ∀ [IsVariety X₁ (p₁ ≫ f)], ∀ [IsIntegral X₁],
      ∀ (hX₁ : ∀ y : X₁, IsIntegrallyClosed (X₁.presheaf.stalk y))
      (hπ : ∀ y : X₁, ∃ a ∈ nonZeroDivisors (X₁.presheaf.stalk y),
        stalkIdeal (D.comap p₁) y = Ideal.span {a})
      (hreg : ((D.comap p₁).support : Set X₁)ᶜ ⊆ regularLocus X₁),
      (LinkFrame.trivialFrame X₁ (p₁ ≫ f) hX₁ (D.comap p₁) hπ hreg).HasAbsoluteGlobalR p

/-- Global property (R) of the trivial frames implies its absolute form. -/
theorem TrivialFramesHaveGlobalR.absolute {p : ℕ} {k : Type u} [Field k] {Y : Scheme.{u}}
    {f : Y ⟶ Spec (.of k)} {D : Y.IdealSheafData} (hR : TrivialFramesHaveGlobalR p f D) :
    TrivialFramesHaveAbsoluteGlobalR p f D := by
  intro X₁ p₁ hp₁ _ _ hX₁ hπ hreg
  exact (hR X₁ p₁ hp₁ hX₁ hπ hreg).hasAbsoluteGlobalR

end Singularity
