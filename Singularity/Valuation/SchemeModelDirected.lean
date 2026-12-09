/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.SchemeModelLimit

/-!
# The proper models of `K/k` form a directed system

Proposition 4.2.5 of Volume 10 of the handbook takes the inverse limit of the underlying spaces of all proper models `X` of `K/k`, ordered by `Y ≥ X` when there is a `k`-morphism `Y ⟶ X` that induces the identity of `K`. `Singularity/Valuation/SchemeModelLimit.lean` proves that `ZR(K/k)` is homeomorphic to the set `SchemeModel.limit` of compatible families. This file shows that the proper models with these morphisms form a directed inverse system, so that this set is the inverse limit of a directed system of spaces, as in the book.

* The transition morphisms compose, and the identity is one (`SchemeModel.IsKHom.comp`, `SchemeModel.isKHom_id`). So `M ≤ N`, the existence of a transition morphism from `N` to `M`, is a preorder on the proper models.
* There is at most one transition morphism from `N` to `M` (`SchemeModel.IsKHom.ext`). Each point of `N` is the centre of a valuation, and a transition morphism sends the centre of `V` to the centre of `V`, so two of them agree on points. Their maps of stalks agree in `K`, and the values in `K` are injective, so they agree on the spectrum of the stalk at the generic point. This spectrum is dense in the reduced scheme `N`, and `M` is separated over `k`, so the two morphisms are equal. So the morphism `SchemeModel.map` of `M ≤ N` is well defined, and these morphisms compose (`SchemeModel.map_comp`).
* Any two proper models are dominated by a third (`SchemeModel.exists_ge_ge`). Each proper model receives a transition isomorphism from the scheme of a model of Zariski and Samuel (`SchemeModel.exists_isKHom_toSchemeModel`), and two models of Zariski and Samuel have a common upper bound (`Singularity.Monomialization.exists_ge_ge`), whose scheme maps to both by transition morphisms.
* A family lies in `SchemeModel.limit` exactly when it is compatible with the morphisms `SchemeModel.map` (`SchemeModel.mem_limit_iff`). So `schemeModelCenterHomeomorph` is a homeomorphism of `ZR(K/k)` onto the inverse limit of this directed system.

## Main results

* `SchemeModel.instPreorder`, `SchemeModel.instIsDirected`: the proper models of `K/k` form a directed preorder.
* `SchemeModel.IsKHom.ext`, `SchemeModel.map`, `SchemeModel.map_comp`, `SchemeModel.map_id`: the transition morphisms are unique and form an inverse system.
* `SchemeModel.mem_limit_iff`: **Proposition 4.2.5**, the set `SchemeModel.limit` is the inverse limit of the directed system of the underlying spaces.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.Monomialization

namespace SchemeModel

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The identity of a proper model is a transition morphism. -/
theorem isKHom_id (M : SchemeModel k K) : IsKHom M M (𝟙 M.X) := by
  refine ⟨Category.id_comp _, fun x y => ?_⟩
  change M.values x ((𝟙 M.X : M.X ⟶ M.X).stalkMap x y) = M.values x y
  rw [Scheme.Hom.stalkMap_id]
  rfl

/-- **The transition morphisms compose.** -/
theorem IsKHom.comp {M N P : SchemeModel k K} {g : N.X ⟶ M.X} {f : P.X ⟶ N.X} (hg : IsKHom M N g)
    (hf : IsKHom N P f) : IsKHom M P (f ≫ g) :=
  ⟨by rw [Category.assoc, hg.1, hf.1], T8ModelSchemeData.isKMap_comp hf.2 hg.2⟩

/-- Each point of a proper model is the centre of a valuation of `K/k`. -/
theorem exists_center_eq (M : SchemeModel k K) (x : M.X) : ∃ V : ZariskiRiemann k K, M.center V = x := by
  obtain ⟨𝒜, φ, _, hφ⟩ := M.exists_isKHom_toSchemeModel
  obtain ⟨V, hV⟩ := 𝒜.exists_center_eq (inv φ x)
  refine ⟨V, ?_⟩
  rw [← hφ.apply_center, 𝒜.toSchemeModel_center, hV, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

/-- **There is at most one transition morphism from `N` to `M`.** Two of them send each centre to the same point, and each point is a centre, so they agree on points. Their maps of stalks agree in `K`, and the values in `K` are injective, so they agree on the spectrum of the stalk at the generic point. This spectrum is dense in the reduced scheme `N`, and `M` is separated over `k`, so the two morphisms are equal. -/
theorem IsKHom.ext {M N : SchemeModel k K} {g g' : N.X ⟶ M.X} (hg : IsKHom M N g)
    (hg' : IsKHom M N g') : g = g' := by
  set η := genericPoint N.X
  have hη : g η = g' η := by
    obtain ⟨V, hV⟩ := N.exists_center_eq η
    rw [← hV, hg.apply_center, hg'.apply_center]
  have : IsDominant (N.X.fromSpecStalk η) :=
    ⟨(dense_iff_closure_eq.2 (genericPoint_spec N.X)).mono
      (Set.singleton_subset_iff.2 (by rw [Scheme.range_fromSpecStalk]; exact specializes_rfl))⟩
  refine ext_of_isDominant_of_isSeparated M.toSpec (hg.1.trans hg'.1.symm)
    (N.X.fromSpecStalk η) ?_
  have hs : g.stalkMap η = (M.X.presheaf.stalkCongr (.of_eq hη)).hom ≫ g'.stalkMap η := by
    refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
    apply T8TraceIdeal.stalkValue_injective N.e η
    rw [hg.2 η s, CommRingCat.comp_apply, hg'.2 η, T8ModelSchemeCenter.values_stalkCongr _ hη]
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkMap_fromSpecStalk, hs,
    Spec.map_comp, Category.assoc]
  exact congrArg _ (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq hη).ge)

/-- **The order of the book on the proper models of `K/k`.** `M ≤ N`, written `N ≥ M` in the book, when there is a transition morphism from `N` to `M`: a morphism over `Spec k` that induces the identity of `K`. -/
instance instPreorder : Preorder (SchemeModel k K) where
  le M N := ∃ g : N.X ⟶ M.X, IsKHom M N g
  le_refl M := ⟨_, M.isKHom_id⟩
  le_trans _ _ _ := fun ⟨g, hg⟩ ⟨f, hf⟩ => ⟨f ≫ g, hg.comp hf⟩

theorem le_def {M N : SchemeModel k K} : M ≤ N ↔ ∃ g : N.X ⟶ M.X, IsKHom M N g :=
  Iff.rfl

/-- **The transition morphism of `M ≤ N`.** It is the only transition morphism from `N` to `M`. -/
noncomputable def map {M N : SchemeModel k K} (h : M ≤ N) : N.X ⟶ M.X :=
  h.choose

theorem isKHom_map {M N : SchemeModel k K} (h : M ≤ N) : IsKHom M N (map h) :=
  h.choose_spec

/-- A transition morphism is the morphism `map` of the relation it gives. -/
theorem IsKHom.eq_map {M N : SchemeModel k K} {g : N.X ⟶ M.X} (hg : IsKHom M N g) :
    g = map ⟨g, hg⟩ :=
  hg.ext (isKHom_map _)

/-- **The transition morphisms form an inverse system:** the morphism `P ⟶ N` followed by `N ⟶ M` is the morphism `P ⟶ M`. -/
theorem map_comp {M N P : SchemeModel k K} (h : M ≤ N) (h' : N ≤ P) :
    map h' ≫ map h = map (h.trans h') :=
  ((isKHom_map h).comp (isKHom_map h')).ext (isKHom_map _)

/-- The transition morphism of `M ≤ M` is the identity. -/
theorem map_id (M : SchemeModel k K) : map (le_refl M) = 𝟙 M.X :=
  (isKHom_map _).ext M.isKHom_id

/-- **Any two proper models of `K/k` are dominated by a third.** Each receives a transition isomorphism from the scheme of a model of Zariski and Samuel, and two such models have a common upper bound, whose scheme maps to both. -/
theorem exists_ge_ge (M N : SchemeModel k K) : ∃ P, M ≤ P ∧ N ≤ P := by
  obtain ⟨𝒜, φ, -, hφ⟩ := M.exists_isKHom_toSchemeModel
  obtain ⟨ℬ, ψ, -, hψ⟩ := N.exists_isKHom_toSchemeModel
  obtain ⟨𝒞, h₁, h₂⟩ := Monomialization.exists_ge_ge 𝒜 ℬ
  exact ⟨𝒞.toSchemeModel, ⟨_, hφ.comp (ProperModel.isKHom_map h₁)⟩,
    ⟨_, hψ.comp (ProperModel.isKHom_map h₂)⟩⟩

/-- **Proposition 4.2.5, the directed system.** The proper models of `K/k` form a directed system. -/
instance instIsDirected : IsDirected (SchemeModel k K) (· ≤ ·) :=
  ⟨exists_ge_ge⟩

/-- For a function field `K/k` there is a proper model of `K/k`. -/
theorem nonempty (hK : IsFunctionField k K) : Nonempty (SchemeModel k K) :=
  (nonempty_properModel hK).map ProperModel.toSchemeModel

/-- **Proposition 4.2.5, the inverse limit.** A family of points lies in `SchemeModel.limit` exactly when it is compatible with the transition morphisms `map` of the directed system. So `schemeModelCenterHomeomorph` is a homeomorphism of `ZR(K/k)` onto the inverse limit of the directed system of the underlying spaces of the proper models. -/
theorem mem_limit_iff {x : ∀ M : SchemeModel k K, M.X} :
    x ∈ limit k K ↔ ∀ ⦃M N : SchemeModel k K⦄ (h : M ≤ N), map h (x N) = x M :=
  ⟨fun hx _ _ h => hx _ (isKHom_map h), fun hx _ _ _ hg =>
    (congrArg (fun f => f (x _)) hg.eq_map).trans (hx _)⟩

end SchemeModel

end Singularity.Monomialization
