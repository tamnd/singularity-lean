/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeRegionCount
import Singularity.Frames.CubeRegionUnit
import Singularity.Frames.CubeWitnessMap
import Singularity.Frames.RegionCoordMonomial

/-!
# The round base over the cube region frame

This file is part of item PC.9 step 3 of Statement P on issue #1432. Let `C : A.CubeFrame S` be a cube frame and `C♮` its cube region frame. Take a stable ideal `ρ` of `C♮`, the normalized blowup `f : Z → C♮` along `ρ`, and a torus stable open set `V` of the frame on `Z`. The round base is the restriction `C♭` of the frame on `Z` to `V` (`Singularity.LinkFrame.CubeFrame.roundBase`). It has a map `C♭ → A` (`roundMap`), a map of function fields `ι : K_A → K(C♭)` (`roundι`) and the cube coordinates `t_w` as elements of `K(C♭)` (`roundT`). The ball tube over `A` adds the ball flows to `C♭`.

## Main results

* `LinkFrame.CubeFrame.roundCubeWitnessMap`, `LinkFrame.CubeFrame.roundWitnessMap`: the witness maps from the cube frame and from `A` to `C♭`, composed from the four layers.
* `LinkFrame.CubeFrame.roundWitnessMap_φ`, `LinkFrame.CubeFrame.roundWitnessMap_ι`: the witness map from `A` is the stalk map of `roundMap` and the map `roundι`.
* `LinkFrame.CubeFrame.roundι_toFunctionField`: `roundι` is a map over `k`.
* `LinkFrame.CubeFrame.isRegularRatAt_roundT`, `LinkFrame.CubeFrame.isBoundaryMonomialAt_roundT`: every `t_w` is regular at every point of `C♭`, and every germ with image `t_w` is a boundary monomial.
* `LinkFrame.CubeFrame.trdeg_roundBase`: `trdeg_k K(C♭) = trdeg_k K_A + |S|`.
* `LinkFrame.CubeFrame.one_le_level_roundBase`: the translations of the cube have level at least `1` in `C♭`.

## The proof

Each layer (the blowup and the open set of the cube region, then `f` and `V`) has a witness map, and `WitnessMap.comp` composes them. On `C♮` the germ of `t_w` is a boundary monomial (`isBoundaryMonomialAt_regionFrame`), and boundary monomials pull back along a blowup frame and a restriction. The count is the one of `trdeg_regionFrame_le`, with two more layers, each of which keeps `n` and `j`. The radius of the translation of `t_v` is `e^(-N_v)` with `N_v ≥ 1 > 0`, so its level `⌈N_v⌉` is at least `1`.

## Example

Take for `A` the plane over `F_p` with coordinates `x, y`, boundary `(x)` and an empty chain, and `S = {u, v, T}`. Then `C♭` lies over the cube `A × 𝔸³`, the three coordinates `t_u`, `t_v`, `T` are boundary monomials at every point of `C♭`, and `trdeg_k K(C♭) = 2 + 3 = 5`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

namespace CubeFrame

attribute [local instance] LinkFrame.algebraFunctionField

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)
  {Y : Scheme.{u}} {g : Y ⟶ C.frame.X} [IsIntegral Y] (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N)
  (hg : IsNormalizedBlowup g C.regionIdeal) {ρ : (C.regionFrame hint hg).X.IdealSheafData}
  {Z : Scheme.{u}} {f : Z ⟶ (C.regionFrame hint hg).X} [IsIntegral Z]
  (hint' : ∀ i, ∃ N, (C.regionFrame hint hg).IsIntegralFlow i N)
  (hρ : (C.regionFrame hint hg).IsStable ρ) (hf : IsNormalizedBlowup f ρ)
  (V : ((C.regionFrame hint hg).blowupFrame hint' hρ hf).StableOpen)

/-- **The round base** `C♭`: the frame on the normalized blowup of the cube region frame along `ρ`, restricted to the torus stable open set `V`. -/
noncomputable def roundBase : LinkFrame.{u} k :=
  ((C.regionFrame hint hg).blowupFrame hint' hρ hf).restrictOpen V

/-- The map `C♭ → A`: the inclusion of `V`, the blowup `f`, the inclusion of the cube region, the blowup `g` and the projection of the cube. -/
noncomputable def roundMap : (C.roundBase hint hg hint' hρ hf V).X ⟶ A.X :=
  V.U.ι ≫ f ≫ (C.regionOpen hint hg).U.ι ≫ g ≫ C.proj

/-- The map of function fields `K_S → K(C♭)` of the four layers. -/
noncomputable def roundCubeι :
    C.frame.X.functionField →+* (C.roundBase hint hg hint' hρ hf V).X.functionField :=
  V.fieldEquiv.toRingHom.comp ((blowupFieldEquiv hρ hf).toRingHom.comp
    ((C.regionOpen hint hg).fieldEquiv.toRingHom.comp
      (blowupFieldEquiv C.isStable_regionIdeal hg).toRingHom))

/-- The map of function fields `ι : K_A → K(C♭)`. -/
noncomputable def roundι : A.X.functionField →+* (C.roundBase hint hg hint' hρ hf V).X.functionField :=
  (C.roundCubeι hint hg hint' hρ hf V).comp C.ι

/-- The cube coordinates in `K(C♭)`, indexed by `Fin (q + 1)` along the order of the translations of the cube: `t_w` is the image of `t_v` for `v` the variable of the translation `w`. -/
noncomputable def roundT {q : ℕ} (hq : S.card = q + 1) (w : Fin (q + 1)) :
    (C.roundBase hint hg hint' hρ hf V).X.functionField :=
  C.roundCubeι hint hg hint' hρ hf V (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial
    (C.coord (C.order.symm (Fin.cast hq.symm w))))

/-- **The witness map from the cube frame to `C♭`** at a point `z`: the witness map to the cube region frame, then to the frame on `Z`, then to its restriction to `V`. -/
noncomputable def roundCubeWitnessMap (z : (C.roundBase hint hg hint' hρ hf V).X) :
    C.frame.WitnessMap (C.roundBase hint hg hint' hρ hf V) (g ((C.regionOpen hint hg).U.ι (f (V.U.ι z)))) z :=
  (V.witnessMap z).comp ((blowupFrame_witnessMap hint' hρ hf (V.U.ι z)).comp
    (C.regionWitnessMap hint hg (f (V.U.ι z))))

/-- **The witness map from `A` to `C♭`** at a point `z`, given an embedding `eA` of the torus of `A` into that of the cube. -/
noncomputable def roundWitnessMap (eA : Fin A.rank ↪ Fin C.frame.rank)
    (heA : ∀ ℓ, C.weightEquiv.symm (ℓ, 0) = Function.extend eA ℓ 0)
    (z : (C.roundBase hint hg hint' hρ hf V).X) :
    A.WitnessMap (C.roundBase hint hg hint' hρ hf V) (C.roundMap hint hg hint' hρ hf V z) z :=
  (C.roundCubeWitnessMap hint hg hint' hρ hf V z).comp (C.witnessMap eA heA _)

/-- The map of stalks of the witness map from `A` is the stalk map of `roundMap`. -/
theorem roundWitnessMap_φ (eA : Fin A.rank ↪ Fin C.frame.rank)
    (heA : ∀ ℓ, C.weightEquiv.symm (ℓ, 0) = Function.extend eA ℓ 0)
    (z : (C.roundBase hint hg hint' hρ hf V).X) :
    (C.roundWitnessMap hint hg hint' hρ hf V eA heA z).φ =
      ((C.roundMap hint hg hint' hρ hf V).stalkMap z).hom := by
  have h1 := Scheme.Hom.stalkMap_comp (Y := Z) V.U.ι
    (f ≫ (C.regionOpen hint hg).U.ι ≫ g ≫ C.proj) z
  have h2 := Scheme.Hom.stalkMap_comp f ((C.regionOpen hint hg).U.ι ≫ g ≫ C.proj) (V.U.ι z)
  have h3 := Scheme.Hom.stalkMap_comp (C.regionOpen hint hg).U.ι (g ≫ C.proj) (f (V.U.ι z))
  have h4 := Scheme.Hom.stalkMap_comp g C.proj ((C.regionOpen hint hg).U.ι (f (V.U.ι z)))
  refine Eq.trans ?_ (congrArg CommRingCat.Hom.hom h1).symm
  erw [h2, h3, h4]
  rfl

/-- The map of function fields of the witness map from `A` is `roundι`. -/
theorem roundWitnessMap_ι (eA : Fin A.rank ↪ Fin C.frame.rank)
    (heA : ∀ ℓ, C.weightEquiv.symm (ℓ, 0) = Function.extend eA ℓ 0)
    (z : (C.roundBase hint hg hint' hρ hf V).X) :
    (C.roundWitnessMap hint hg hint' hρ hf V eA heA z).ι = C.roundι hint hg hint' hρ hf V :=
  rfl

/-- **`roundι` is a map over `k`**: each layer is. -/
theorem roundι_toFunctionField (c : k) :
    C.roundι hint hg hint' hρ hf V (toFunctionField A.toBase c) =
      toFunctionField (C.roundBase hint hg hint' hρ hf V).toBase c := by
  have h2 := (congrArg (blowupFieldEquiv C.isStable_regionIdeal hg) (C.ι_toFunctionField c)).trans
    (blowupFieldEquiv_toFunctionField C.isStable_regionIdeal hg c)
  have h3 := (C.regionOpen hint hg).fieldEquiv_toFunctionField c
  have h4 := blowupFieldEquiv_toFunctionField hρ hf c
  have h5 := V.fieldEquiv_toFunctionField c
  exact (congrArg V.fieldEquiv ((congrArg (blowupFieldEquiv hρ hf)
    ((congrArg (C.regionOpen hint hg).fieldEquiv h2).trans h3)).trans h4)).trans h5

variable {q : ℕ} (hq : S.card = q + 1)

/-- **The cube coordinates are regular** at every point of `C♭`: `t_w` is the image of the germ of the section `t_v`. -/
theorem isRegularRatAt_roundT (z : (C.roundBase hint hg hint' hρ hf V).X) (w : Fin (q + 1)) :
    (C.roundBase hint hg hint' hρ hf V).IsRegularRatAt z (C.roundT hint hg hint' hρ hf V hq w) := by
  have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  refine ⟨(C.roundCubeWitnessMap hint hg hint' hρ hf V z).φ
    (C.frame.X.presheaf.germ ⊤ _ trivial (C.coord (C.order.symm (Fin.cast hq.symm w)))), ?_⟩
  rw [← WitnessMap.ι_algebraMap]
  exact congrArg (C.roundCubeWitnessMap hint hg hint' hρ hf V z).ι
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := C.frame.X) (U := ⊤) trivial _)

/-- **The cube coordinates are boundary monomials** at every point of `C♭`: every germ with image `t_w` is one. On the cube region frame this is `isBoundaryMonomialAt_regionFrame`, and boundary monomials pull back along the blowup `f` and to `V`. -/
theorem isBoundaryMonomialAt_roundT (z : (C.roundBase hint hg hint' hρ hf V).X)
    (a : (C.roundBase hint hg hint' hρ hf V).X.presheaf.stalk z) (w : Fin (q + 1))
    (ha : algebraMap _ _ a = C.roundT hint hg hint' hρ hf V hq w) :
    (C.roundBase hint hg hint' hρ hf V).IsBoundaryMonomialAt z a := by
  have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have : Nonempty (⊤ : (C.regionFrame hint hg).X.Opens) := ⟨⟨f (V.U.ι z), trivial⟩⟩
  set v := C.order.symm (Fin.cast hq.symm w)
  set n := C.frame.X.presheaf.germ ⊤ (g ((C.regionOpen hint hg).U.ι (f (V.U.ι z)))) trivial (C.coord v)
  have h1 : (C.regionFrame hint hg).IsBoundaryMonomialAt (f (V.U.ι z))
      ((C.regionWitnessMap hint hg (f (V.U.ι z))).φ n) :=
    C.isBoundaryMonomialAt_regionFrame hint hg _ v _ (by
      rw [C.regionWitnessMap_φ_germ]
      exact Scheme.algebraMap_germ_eq_germToFunctionField (X := (C.regionFrame hint hg).X) (U := ⊤)
        trivial _)
  refine isBoundaryMonomialAt_of_algebraMap_eq ?_
    (IsBoundaryMonomialAt.restrictOpen V (IsBoundaryMonomialAt.blowupFrame hint' hρ hf h1))
  rw [ha]
  change algebraMap _ _ ((C.roundCubeWitnessMap hint hg hint' hρ hf V z).φ n) = _
  rw [← WitnessMap.ι_algebraMap]
  exact congrArg (C.roundCubeWitnessMap hint hg hint' hρ hf V z).ι
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := C.frame.X) (U := ⊤) trivial _)

include hq in
/-- **The count on the round base.** `trdeg_k K(C♭) = trdeg_k K_A + (q + 1)` for `|S| = q + 1`. -/
theorem trdeg_roundBase :
    (@Algebra.trdeg k (C.roundBase hint hg hint' hρ hf V).X.functionField _ _
        (C.roundBase hint hg hint' hρ hf V).algebraFunctionField).toNat =
      (@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toNat + (q + 1) := by
  rw [← hq, (C.roundBase hint hg hint' hρ hf V).trdeg_eq, A.trdeg_eq, roundBase, n_restrictOpen,
    j_restrictOpen, n_blowupFrame, j_blowupFrame, regionFrame, n_restrictOpen, j_restrictOpen,
    n_blowupFrame, j_blowupFrame, C.n_eq, C.j_eq, ← Nat.cast_add, ← Nat.cast_add,
    Cardinal.toNat_natCast, Cardinal.toNat_natCast, Nat.add_assoc]

/-- **The translations of the cube have level at least `1`** in `C♭`: the radius of the translation of `t_v` is `e^(-N_v)` with `N_v > 0`. -/
theorem one_le_level_roundBase (v : S) :
    1 ≤ (C.roundBase hint hg hint' hρ hf V).level
      (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) := by
  have hb : ∀ x : Patching.Var, 0 < x.bound := by
    rintro (_ | ⟨_, e⟩) <;> simp only [Patching.Var.bound] <;> positivity
  rw [level, Nat.one_le_ceil_iff]
  have h : (C.roundBase hint hg hint' hρ hf V).radius
      (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) =
        Real.exp (-(v : Patching.Var).bound) := C.translation_radius v
  rw [h, Real.log_exp, neg_neg]
  exact hb v

end CubeFrame

end LinkFrame

end Singularity
