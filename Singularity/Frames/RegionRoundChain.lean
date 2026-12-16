/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.RegionRound

/-!
# The chain and the weights of the round base

This file is part of item PC.9 step 3 of Statement P on issue #1432. Let `C : A.CubeFrame S` be a cube frame with `|S| = q + 1` and `C♭` its round base (`Singularity.LinkFrame.CubeFrame.roundBase`). The chain of `C♭` is the chain of the cube frame: first the chain of `A`, then the translations `t_v ↦ t_v + T` of the cube. This file computes the flows of `C♭` on `ι(K_A)` and on the coordinates `t_w`, the radii of the old flows, and the weights of `ι(K_A)` and of the `t_w`. These are the fields of a ball tube over `A` on the chain of `C♭`.

## Main results

* `LinkFrame.CubeFrame.roundBase_flow_old`, `LinkFrame.CubeFrame.roundBase_flow_old_t`, `LinkFrame.CubeFrame.roundBase_radius_old`: an old flow of `C♭` is the flow of `A` on `ι(K_A)`, fixes every `t_w` and has the radius of `A`.
* `LinkFrame.CubeFrame.roundBase_cube_old`, `LinkFrame.CubeFrame.roundBase_cube_t`, `LinkFrame.CubeFrame.roundBase_cube_self`: the translation of `t_w` fixes `ι(K_A)` and the other `t_w'`, and sends `t_w` to `t_w + X`.
* `LinkFrame.CubeFrame.roundBase_weight_old`, `LinkFrame.CubeFrame.roundBase_weight_t`: `ι(K_ℓ)` has weight `ℓ` extended along `eA`, and `t_w` has the weight of its coordinate.

## The proof

The witness map from the cube frame to `C♭` (`roundCubeWitnessMap`) keeps the chain, the radii and the characters, and its map of function fields sends `ι` to `roundι` and `t_v` to `t_w`. So each statement is a field of the cube frame (`flow_map`, `flow_coord`, `radius_eq`, `translation_map`, `translation_coord`, `mem_weight_iff`) moved along the witness map. For the weight of `t_w`, `t_v = ι(1) · t^(e_v)` lies in `K_(0, e_v)`, and the split of the characters sends `(0, e_v)` to `e_(eS v)`.

## Example

Take for `A` the plane over `F_p` with coordinates `x, y`, torus rank `1` and an empty chain, and `S = {u, v, T}`. The chain of `C♭` is the three translations. The translation of `t_u` sends `t_u` to `t_u + X` and fixes `t_v`, `T`, `x` and `y`. With `eA` the first coordinate and `eS` the next three, `x` has weight `e_0`, and `t_u`, `t_v`, `T` have weights `e_1`, `e_2`, `e_3`.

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

/-- **An old flow of `C♭` on `ι(K_A)`** is the flow of `A`, mapped by `ι`. -/
theorem roundBase_flow_old (i : Fin A.chainLength) (a : A.X.functionField) :
    (C.roundBase hint hg hint' hρ hf V).flow (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i))
        (C.roundι hint hg hint' hρ hf V a) =
      PowerSeries.map (C.roundι hint hg hint' hρ hf V) (A.flow i a) := by
  refine ((C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).flow_map
    (C.chainEmb i) (C.ι a)).trans ?_
  rw [C.chainEmb_apply, C.flow_map]
  exact (RingHom.congr_fun (PowerSeries.map_comp C.ι (C.roundCubeι hint hg hint' hρ hf V)) _).symm

/-- **The radius of an old flow of `C♭`** is the radius of the flow of `A`. -/
theorem roundBase_radius_old (i : Fin A.chainLength) :
    (C.roundBase hint hg hint' hρ hf V).radius (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i)) =
      A.radius i :=
  C.radius_eq i

/-- **The translation of `t_w` fixes `ι(K_A)`.** -/
theorem roundBase_cube_old {q : ℕ} (hq : S.card = q + 1) (w : Fin (q + 1)) (a : A.X.functionField) :
    (C.roundBase hint hg hint' hρ hf V).flow
        (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (Fin.cast hq.symm w)))
        (C.roundι hint hg hint' hρ hf V a) =
      PowerSeries.C (C.roundι hint hg hint' hρ hf V a) := by
  have h := C.translation_map (C.order.symm (Fin.cast hq.symm w)) a
  rw [Equiv.apply_symm_apply] at h
  refine ((C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).flow_map
    (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (Fin.cast hq.symm w))) (C.ι a)).trans ?_
  rw [h, PowerSeries.map_C]
  rfl

variable {q : ℕ} (hq : S.card = q + 1)

/-- **An old flow of `C♭` fixes every `t_w`.** -/
theorem roundBase_flow_old_t (i : Fin A.chainLength) (w : Fin (q + 1)) :
    (C.roundBase hint hg hint' hρ hf V).flow (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i))
        (C.roundT hint hg hint' hρ hf V hq w) =
      PowerSeries.C (C.roundT hint hg hint' hρ hf V hq w) := by
  refine ((C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).flow_map
    (C.chainEmb i) (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial
      (C.coord (C.order.symm (Fin.cast hq.symm w))))).trans ?_
  rw [C.chainEmb_apply, C.flow_coord, PowerSeries.map_C]
  rfl

/-- **The translation of `t_w` fixes `t_w'`** for `w' ≠ w`. -/
theorem roundBase_cube_t (w w' : Fin (q + 1)) (hw : w ≠ w') :
    (C.roundBase hint hg hint' hρ hf V).flow
        (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (Fin.cast hq.symm w)))
        (C.roundT hint hg hint' hρ hf V hq w') =
      PowerSeries.C (C.roundT hint hg hint' hρ hf V hq w') := by
  have h := C.translation_coord (C.order.symm (Fin.cast hq.symm w)) (C.order.symm (Fin.cast hq.symm w'))
  rw [Equiv.apply_symm_apply, ite_eq_right fun e => hw (by simpa using e.symm), add_zero] at h
  refine ((C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).flow_map
    (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (Fin.cast hq.symm w)))
    (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial
      (C.coord (C.order.symm (Fin.cast hq.symm w'))))).trans ?_
  rw [h, PowerSeries.map_C]
  rfl

/-- **The translation of `t_w` sends `t_w` to `t_w + X`.** -/
theorem roundBase_cube_self (w : Fin (q + 1)) :
    (C.roundBase hint hg hint' hρ hf V).flow
        (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (Fin.cast hq.symm w)))
        (C.roundT hint hg hint' hρ hf V hq w) =
      PowerSeries.C (C.roundT hint hg hint' hρ hf V hq w) + PowerSeries.X := by
  have h := C.translation_coord (C.order.symm (Fin.cast hq.symm w)) (C.order.symm (Fin.cast hq.symm w))
  rw [Equiv.apply_symm_apply, ite_eq_left rfl] at h
  refine ((C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).flow_map
    (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (Fin.cast hq.symm w)))
    (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial
      (C.coord (C.order.symm (Fin.cast hq.symm w))))).trans ?_
  rw [h, map_add, PowerSeries.map_C, PowerSeries.map_X]
  rfl

/-- **The weight of `ι(K_ℓ)`** in `C♭` is `ℓ`, extended along `eA`. -/
theorem roundBase_weight_old (eA : Fin A.rank ↪ Fin C.frame.rank)
    (heA : ∀ ℓ, C.weightEquiv.symm (ℓ, 0) = Function.extend eA ℓ 0) (ℓ : Fin A.rank → ℤ)
    (a : A.X.functionField) (ha : a ∈ A.weight ℓ) :
    C.roundι hint hg hint' hρ hf V a ∈
      (C.roundBase hint hg hint' hρ hf V).weight (Function.extend eA ℓ 0) :=
  (C.roundWitnessMap hint hg hint' hρ hf V eA heA (genericPoint _)).weight_map ℓ a ha

/-- **The weight of `t_w`** in `C♭` is the character of its coordinate, along a split `eA`, `eS` of the characters of the cube frame. -/
theorem roundBase_weight_t (eA : Fin A.rank ↪ Fin C.frame.rank) (eS : S ↪ Fin C.frame.rank)
    (hsplit : ∀ ℓ a, C.weightEquiv.symm (ℓ, a) = Function.extend eA ℓ 0 + Function.extend eS a 0)
    (w : Fin (q + 1)) :
    C.roundT hint hg hint' hρ hf V hq w ∈ (C.roundBase hint hg hint' hρ hf V).weight
      (Pi.single (eS (C.order.symm (Fin.cast hq.symm w))) 1) := by
  set v := C.order.symm (Fin.cast hq.symm w)
  have hs : C.weightEquiv.symm (0, Pi.single v 1) = Pi.single (eS v) 1 := by
    rw [hsplit, show Function.extend eA (0 : Fin A.rank → ℤ) 0 = 0 from Function.extend_const _ 0,
      zero_add]
    funext j
    by_cases h : ∃ u, eS u = j
    · obtain ⟨u, rfl⟩ := h
      rw [eS.injective.extend_apply]
      simp only [Pi.single_apply, eS.injective.eq_iff]
    · rw [Function.extend_apply' _ _ _ h, Pi.single_eq_of_ne fun e => h ⟨v, e.symm⟩]
      rfl
  have h1 : C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) ∈
      C.frame.weight (Pi.single (eS v) 1) := by
    rw [← hs, C.mem_weight_iff]
    refine ⟨1, by simpa using A.base_mem_weight 1, ?_⟩
    rw [map_one, one_mul, Finset.prod_eq_single v (fun u _ hu => by rw [Pi.single_eq_of_ne hu, zpow_zero])
      (fun h => absurd (Finset.mem_univ v) h), Pi.single_eq_same, zpow_one]
  have h2 := (C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).weight_map _ _ h1
  have hx : ∀ ℓ : Fin C.frame.rank → ℤ,
      Function.extend (C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).eT ℓ 0 = ℓ :=
    fun ℓ => funext fun j =>
      (C.roundCubeWitnessMap hint hg hint' hρ hf V (genericPoint _)).eT.injective.extend_apply ℓ 0 j
  rw [hx] at h2
  exact h2

end CubeFrame

end LinkFrame

end Singularity
