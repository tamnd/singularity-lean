/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The moduli of stable curves as a named hypothesis

This file states the input from the moduli of stable curves that the proof of the theorem of de Jong uses. It is Volume 8, Section 2.2, Hypothesis 2.2.11 of the handbook, the Lean form of the moduli of stable curves. Its field `extension` is a weaker form of Hypothesis 2.2.5 (node SG0000004J). The file answers the open question Q-08 of the project. This is step B3.1 of the milestone issue tamnd/singularity#9.

The named hypothesis is the structure `Singularity.StableCurveModuli`. It is a structure and not an axiom. A theorem that needs the moduli takes a term `M : StableCurveModuli` as an argument. This file does not construct such a term, and it does not prove the theorem of de Jong.

## The fields

The structure has one piece of data and eleven properties. The properties are the parts 1 to 7 of Hypothesis 2.2.11.

* `IsStable f σ`: the class of stable `n`-pointed curves `f : C ⟶ S` with sections `σ i` (Volume 8, Definition 2.2.1). Mathlib has no curves with ordinary double points, so the structure does not define this class. It holds the class as data, and the next fields give the properties of the class that the proof uses.
* `flat`, `isProper`, `locallyOfFinitePresentation`: a stable curve is flat, proper and locally of finite presentation (Definition 2.1.1).
* `geometricallyConnected`, `geometricallyReduced`: the geometric fibres are connected and reduced (Definition 2.1.1). The proof of Proposition 2.4.2 uses the reduced fibres for the property `S₂`.
* `atMostTwoComponents`: at most two irreducible components of a geometric fibre pass through a point. This is the consequence of "at most ordinary double points" that the proof of Lemma 2.4.1 uses.
* `section_comp`, `disjoint`: the `σ i` are sections, and their images are disjoint (Definition 2.2.1). The proof of Lemma 2.4.1 needs three distinct marked points on each fibre.
* `exists_smooth_open`: there is an open set `V` of `C` over which `f` is smooth of relative dimension 1, that contains the images of the sections and that is dense in each fibre. So the marked points lie in the smooth locus, and the smooth locus is dense in each fibre (property (b) of Section 2.4).
* `isStable_of_isPullback`: the class is stable under base change, with the pulled back sections. Section 2.3 keeps property (vi)(g) after each alteration of the base in this way (Lemma 2.3.5).
* `extension`: part 7 of Hypothesis 2.2.11, a weaker form of Hypothesis 2.2.5. Let `Y` be an integral variety over an algebraically closed field `k`, let `U` be a nonempty open set of `Y`, and let `(C → U, σ₁, ..., σₙ)` with `n ≥ 3` be a smooth proper curve with geometrically connected fibres and disjoint sections (`IsSmoothPointedCurve`). Then there are a generically étale alteration `ψ : Y' ⟶ Y`, a nonempty open set `U'` of `Y'` over `U`, and a stable `n`-pointed curve over `Y'` whose restriction to `U'` is the pullback of `C`, with the pulled back sections. This is the only field that uses the moduli space. Step 6 of Section 2.3 uses it.

## What is weaker than the real theorem

The fields are true for the stable curves of Definition 2.2.1, by [DM69], [Knu83, Theorem 2.7] and [dJ96, 2.24 and 4.17]. This is Volume 8, Proposition 2.2.12, which is not in Lean, because Lean has no definition of a stable curve. The structure is weaker than these results in the following points.

* The structure does not state Theorem 2.2.2 (the proper smooth algebraic stack of stable curves) or Hypothesis 2.2.4 (the projective moduli scheme with a level structure). Mathlib has no algebraic stacks, no Jacobians and no level structures. The structure states only the consequence that Section 2.3 uses, as Volume 8, Chapter 4 proposes.
* The class `IsStable` is data, and the structure knows only the properties above. The local form `uv = h` at a node (Proposition 2.1.2), the stability condition on the components of genus 0 and 1, and the genus are not fields. The step of Section 2.4 that blows up the nodes needs the local form, and a later step will add it when the library has the local rings that it needs. The uniqueness of the stable model (used in Example 2.2.7) is not a field, because the proof does not use it.
* The alteration `ψ` is proper and generically étale. Hypothesis 2.2.5 also says that `ψ` is projective, and that `Y'` is projective if `Y` is projective. Mathlib has no projective morphisms, so the structure does not state these parts. The statement `Singularity.deJongAlteration` also uses "proper" in place of "projective".
* The curve `C → U` has no fixed genus, and the stable curve has no genus either. Over `U'` the two curves agree, so the genus of the generic fibre is the same.

## Main results

* `Singularity.IsGenericallyEtale`: a morphism that is finite and étale over a nonempty open set (Volume 8, Definition 1.1.3), and `Singularity.IsGenericallyEtale.id`.
* `Singularity.AtMostTwoComponents`: at most two irreducible components pass through each point.
* `Singularity.IsSmoothPointedCurve`: a smooth proper curve with geometrically connected fibres and disjoint sections.
* `Singularity.StableCurveModuli`: the named hypothesis, Hypothesis 2.2.11.
* `Singularity.StableCurveModuli.section_apply_ne` and `Singularity.StableCurveModuli.injective_section_apply`: the marked points of a fibre are distinct (Corollary 2.2.13).
* `Singularity.StableCurveModuli.surjective` and `Singularity.StableCurveModuli.isSeparated`: a stable curve is surjective and separated.
* `Singularity.StableCurveModuli.connectedSpace_fiber`, `Singularity.StableCurveModuli.isReduced_fiber` and `Singularity.StableCurveModuli.atMostTwoComponents_fiber`: the fibres are connected and reduced, and at most two components pass through each point of a fibre (Corollary 2.2.13).
* `Singularity.StableCurveModuli.exists_isStable_of_isPullback`, `Singularity.StableCurveModuli.exists_isStable_pullback` and `Singularity.StableCurveModuli.exists_isStable_restrict`: the base change of a stable curve, and its restriction to an open set of the base, is a stable curve with the induced sections. The restriction is the last part of Corollary 2.2.13.

## References

* [DM69] P. Deligne, D. Mumford, The irreducibility of the space of curves of given genus, Publications Mathématiques de l'IHÉS 36 (1969), Corollary 2.7 (stable reduction).
* [Knu83] F. F. Knudsen, The projectivity of the moduli space of stable curves II, Mathematica Scandinavica 52 (1983), Theorem 2.7.
* [dJ96] A. J. de Jong, Smoothness, semi-stability and alterations, Publications Mathématiques de l'IHÉS 83 (1996), 2.24, 4.17 and Lemma 4.20.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

/-- The morphism `f : X' ⟶ X` is generically étale (Volume 8, Definition 1.1.3): there is a nonempty open set `U` of `X` such that `f⁻¹(U) ⟶ U` is finite and étale. -/
def IsGenericallyEtale {X X' : Scheme.{u}} (f : X' ⟶ X) : Prop :=
  ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsFinite (f ∣_ U) ∧ Etale (f ∣_ U)

/-- The identity of an integral scheme is generically étale. -/
theorem IsGenericallyEtale.id (X : Scheme.{u}) [IsIntegral X] : IsGenericallyEtale (𝟙 X) :=
  ⟨⊤, ⟨genericPoint X, trivial⟩, inferInstance, inferInstance⟩

/-- At most two irreducible components of the scheme `X` pass through each point of `X`. For a curve with at most ordinary double points over an algebraically closed field this is true, because two branches meet at a node. -/
def AtMostTwoComponents : ObjectProperty Scheme.{u} :=
  fun X => ∀ x : X, {Z : Set X | Z ∈ irreducibleComponents X ∧ x ∈ Z}.encard ≤ 2

/-- The morphism `f : C ⟶ S` with the maps `σ i : S ⟶ C` is a smooth proper `n`-pointed curve: `f` is smooth of relative dimension 1, proper, with geometrically connected fibres, and the `σ i` are sections of `f` with disjoint images. This is the input of Hypothesis 2.2.5 of Volume 8, without the genus. -/
structure IsSmoothPointedCurve {S C : Scheme.{u}} (f : C ⟶ S) {n : ℕ} (σ : Fin n → (S ⟶ C)) :
    Prop where
  smooth : SmoothOfRelativeDimension 1 f
  proper : IsProper f
  geometricallyConnected : GeometricallyConnected f
  section_comp : ∀ i, σ i ≫ f = 𝟙 S
  disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (σ i)) (Set.range (σ j))

/-- **The moduli of stable curves as a named hypothesis** (Volume 8, Section 2.2, Hypothesis 2.2.5, open question Q-08). The field `IsStable f σ` is the class of stable `n`-pointed curves `f : C ⟶ S` with sections `σ i` (Definition 2.2.1). The next ten fields are the properties of this class that the proof of the theorem of de Jong uses. The last field `extension` is Hypothesis 2.2.5: a smooth proper pointed curve over a nonempty open set `U` of an integral variety `Y` over an algebraically closed field extends, after a generically étale alteration `ψ : Y' ⟶ Y`, to a stable pointed curve over `Y'`.

In `extension`, the data are the alteration `ψ`, the open set `U'` of `Y'` with the map `ψU : U' ⟶ U` induced by `ψ`, the stable curve `f' : C' ⟶ Y'` with the sections `τ i`, the map `e : f'⁻¹(U') ⟶ C`, and the restrictions `τU i` of the sections to `U'`. The square with `e`, `f' ∣_ U'`, `f` and `ψU` is a pullback, so `f'⁻¹(U')` is `C ×_U U'`, and `e` maps the restricted sections to the sections `σ i`.

The module docstring lists what is weaker than the theorems of Deligne, Mumford and Knudsen. In short: the structure has no moduli stack, no level structure, no projectivity and no genus, and the class `IsStable` is known only through its fields. -/
structure StableCurveModuli where
  /-- The class of stable pointed curves `f : C ⟶ S` with sections `σ i`. -/
  IsStable : ∀ {S C : Scheme.{u}}, (C ⟶ S) → ∀ {n : ℕ}, (Fin n → (S ⟶ C)) → Prop
  /-- A stable curve is flat. -/
  flat : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → AlgebraicGeometry.Flat f
  /-- A stable curve is proper. -/
  isProper : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → IsProper f
  /-- A stable curve is locally of finite presentation. -/
  locallyOfFinitePresentation : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ}
    {σ : Fin n → (S ⟶ C)}, IsStable f σ → LocallyOfFinitePresentation f
  /-- The geometric fibres of a stable curve are connected. -/
  geometricallyConnected : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → GeometricallyConnected f
  /-- The geometric fibres of a stable curve are reduced. -/
  geometricallyReduced : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → GeometricallyReduced f
  /-- At most two irreducible components of a geometric fibre pass through a point. -/
  atMostTwoComponents : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → geometrically AtMostTwoComponents f
  /-- The maps `σ i` are sections. -/
  section_comp : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → ∀ i, σ i ≫ f = 𝟙 S
  /-- The images of two different sections are disjoint. -/
  disjoint : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → ∀ i j, i ≠ j → Disjoint (Set.range (σ i)) (Set.range (σ j))
  /-- There is an open set `V` over which `f` is smooth of relative dimension 1, that contains the images of the sections, and that is dense in each fibre. -/
  exists_smooth_open : ∀ {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ} {σ : Fin n → (S ⟶ C)},
    IsStable f σ → ∃ V : C.Opens, SmoothOfRelativeDimension 1 (V.ι ≫ f) ∧
      (∀ i, Set.range (σ i) ⊆ (V : Set C)) ∧
      ∀ s : S, f ⁻¹' {s} ⊆ closure ((V : Set C) ∩ f ⁻¹' {s})
  /-- The base change of a stable curve, with the pulled back sections, is a stable curve. -/
  isStable_of_isPullback : ∀ {S S' C C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S}
    {g' : C' ⟶ C} {n : ℕ} {σ : Fin n → (S ⟶ C)} {σ' : Fin n → (S' ⟶ C')},
    IsStable f σ → IsPullback g' f' f g → (∀ i, σ' i ≫ g' = g ≫ σ i) →
      (∀ i, σ' i ≫ f' = 𝟙 S') → IsStable f' σ'
  /-- Hypothesis 2.2.5 of Volume 8: the extension of a smooth pointed curve to a stable pointed curve after a generically étale alteration of the base. -/
  extension : ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u}) (p : Y ⟶ Spec (.of k))
    [IsVariety Y p] [IsIntegral Y] (U : Y.Opens), (U : Set Y).Nonempty →
    ∀ {n : ℕ}, 3 ≤ n → ∀ (C : Scheme.{u}) (f : C ⟶ (U : Scheme.{u}))
      (σ : Fin n → ((U : Scheme.{u}) ⟶ C)), IsSmoothPointedCurve f σ →
      ∃ (Y' : Scheme.{u}) (ψ : Y' ⟶ Y) (U' : Y'.Opens) (ψU : (U' : Scheme.{u}) ⟶ (U : Scheme.{u}))
        (C' : Scheme.{u}) (f' : C' ⟶ Y') (τ : Fin n → (Y' ⟶ C'))
        (e : (f' ⁻¹ᵁ U' : Scheme.{u}) ⟶ C)
        (τU : Fin n → ((U' : Scheme.{u}) ⟶ (f' ⁻¹ᵁ U' : Scheme.{u}))),
        IsAlteration ψ ∧ IsGenericallyEtale ψ ∧ (U' : Set Y').Nonempty ∧
          ψU ≫ U.ι = U'.ι ≫ ψ ∧ IsStable f' τ ∧ IsPullback e (f' ∣_ U') f ψU ∧
          (∀ i, τU i ≫ (f' ⁻¹ᵁ U').ι = U'.ι ≫ τ i) ∧ ∀ i, τU i ≫ e = ψU ≫ σ i

namespace StableCurveModuli

variable (M : StableCurveModuli.{u}) {S C : Scheme.{u}} {f : C ⟶ S} {n : ℕ}
  {σ : Fin n → (S ⟶ C)}

/-- Two different sections of a stable curve meet each fibre in two different points. -/
theorem section_apply_ne (h : M.IsStable f σ) {i j : Fin n} (hij : i ≠ j) (s : S) :
    σ i s ≠ σ j s := fun hs =>
  Set.disjoint_left.mp (M.disjoint h i j hij) ⟨s, rfl⟩ ⟨s, hs.symm⟩

/-- The marked points of a fibre of a stable curve are distinct: the map `i ↦ σ i s` is injective. With `n ≥ 3` this gives the three distinct marked points that the proof of Lemma 2.4.1 of Volume 8 uses. -/
theorem injective_section_apply (h : M.IsStable f σ) (s : S) :
    Function.Injective fun i => σ i s := fun i j hij => by
  by_contra hne
  exact M.section_apply_ne h hne s hij

/-- A stable curve is surjective. -/
theorem surjective (h : M.IsStable f σ) : Surjective f := by
  have := M.geometricallyConnected h
  infer_instance

/-- A stable curve is separated. -/
theorem isSeparated (h : M.IsStable f σ) : IsSeparated f := by
  have := M.isProper h
  infer_instance

/-- The fibres of a stable curve are connected. -/
theorem connectedSpace_fiber (h : M.IsStable f σ) (s : S) : ConnectedSpace (f.fiber s) := by
  have := M.geometricallyConnected h
  infer_instance

/-- The fibres of a stable curve are reduced. -/
theorem isReduced_fiber (h : M.IsStable f σ) (s : S) : IsReduced (f.fiber s) := by
  have := M.geometricallyReduced h
  infer_instance

/-- At most two irreducible components of a fibre of a stable curve pass through each point. -/
theorem atMostTwoComponents_fiber (h : M.IsStable f σ) (s : S) :
    AtMostTwoComponents (f.fiber s) :=
  fiber_of_geometrically (M.atMostTwoComponents h) s

/-- The base change of a stable curve along a pullback square is a stable curve with the induced sections: the sections `σ' i` are the maps to the pullback given by `g ≫ σ i` and the identity of `S'`. -/
theorem exists_isStable_of_isPullback (h : M.IsStable f σ) {S' C' : Scheme.{u}} {f' : C' ⟶ S'}
    {g : S' ⟶ S} {g' : C' ⟶ C} (hP : IsPullback g' f' f g) :
    ∃ σ' : Fin n → (S' ⟶ C'), (∀ i, σ' i ≫ g' = g ≫ σ i) ∧ (∀ i, σ' i ≫ f' = 𝟙 S') ∧
      M.IsStable f' σ' := by
  have hw : ∀ i, (g ≫ σ i) ≫ f = 𝟙 S' ≫ g := fun i => by
    rw [Category.assoc, M.section_comp h i, Category.comp_id, Category.id_comp]
  have h₁ : ∀ i, hP.lift (g ≫ σ i) (𝟙 S') (hw i) ≫ g' = g ≫ σ i := fun i =>
    hP.lift_fst (g ≫ σ i) (𝟙 S') (hw i)
  have h₂ : ∀ i, hP.lift (g ≫ σ i) (𝟙 S') (hw i) ≫ f' = 𝟙 S' := fun i =>
    hP.lift_snd (g ≫ σ i) (𝟙 S') (hw i)
  exact ⟨fun i => hP.lift (g ≫ σ i) (𝟙 S') (hw i), h₁, h₂, M.isStable_of_isPullback h hP h₁ h₂⟩

/-- The pullback of a stable curve along a morphism `g : S' ⟶ S` is a stable curve with the pulled back sections. -/
theorem exists_isStable_pullback (h : M.IsStable f σ) {S' : Scheme.{u}} (g : S' ⟶ S) :
    ∃ σ' : Fin n → (S' ⟶ pullback f g), (∀ i, σ' i ≫ pullback.fst f g = g ≫ σ i) ∧
      (∀ i, σ' i ≫ pullback.snd f g = 𝟙 S') ∧ M.IsStable (pullback.snd f g) σ' :=
  M.exists_isStable_of_isPullback h (IsPullback.of_hasPullback f g)

/-- The restriction of a stable curve to an open set `V` of the base is a stable curve with the restricted sections. -/
theorem exists_isStable_restrict (h : M.IsStable f σ) (V : S.Opens) :
    ∃ σ' : Fin n → ((V : Scheme.{u}) ⟶ (f ⁻¹ᵁ V : Scheme.{u})),
      (∀ i, σ' i ≫ (f ⁻¹ᵁ V).ι = V.ι ≫ σ i) ∧ (∀ i, σ' i ≫ (f ∣_ V) = 𝟙 _) ∧
      M.IsStable (f ∣_ V) σ' :=
  M.exists_isStable_of_isPullback h (isPullback_morphismRestrict f V).flip

end StableCurveModuli

end Singularity
