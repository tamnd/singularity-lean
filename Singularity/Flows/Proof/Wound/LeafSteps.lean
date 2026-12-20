/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafCompose

/-!
# Composing leaf discs and the Artin-Schreier step

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. A leaf disc (`Singularity.Model.IsLeafDisc`) of the quotient
coordinates is built along an Artin-Schreier tower, one step at a time. This file proves that leaf
discs compose, and that an Artin-Schreier leaf of one coordinate of a curve gives a leaf disc of
the Artin-Schreier step over that curve.

## Main results

* `Singularity.Model.IsLeafDisc.trans`: if `(u, A)` is a leaf disc of `Z` over `U` and `(v, B)` is
  a leaf disc of an integral family `S` without constant terms over `u`, then `(v, A(B))` is a leaf
  disc of `Z(S)` over `U`.
* `Singularity.Model.IsArtinSchreierLeaf.pow_sub_C_mul_eq`: the equation `y^p - π^(p-1) y = H(e)`
  of an Artin-Schreier leaf.
* `Singularity.Model.IsLeafDisc.of_artinSchreierLeaf`: an Artin-Schreier leaf `(e, y)` of the
  coordinate `u_a` gives the leaf disc `(u(e)` with `y` in place `a, e)` of the Artin-Schreier step
  on the coordinate `a` over `u`.

## Proof

For the composition, `Z(S(v)) = Z(u(B)) = U(A(B))`. A solution `Z(S(a)) = U(f)` gives the
solution `S(a)` of `Z`, which is integral because `S` is, hence `θ` with `S(a) = u(θ)` and
`f = A(θ)`; then `a` is a solution of `S` over `u`, hence `θ'` with `a = v(θ')` and `θ = B(θ')`,
so `f = A(B)(θ')`. The unit and linear coefficients of `A(B)` come from
`Singularity.Model.exists_unit_coeff_subst` and `Singularity.Model.coeff_one_subst`.

For the Artin-Schreier step, the step is formally injective, so by
`Singularity.Model.IsLeafDisc.of_integral` only the integrality of `θ` is left. A solution `b` of
the step over `u(f)` gives the solution `(f, b_a)` of the Artin-Schreier leaf, hence an integral
`θ₀` with `e(θ₀) = f`, and `θ = θ₀` since `e` has a nonzero linear coefficient.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc LargeField

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Composition of leaf discs.** If `(u, A)` is a leaf disc of `Z` over `U` and `(v, B)` is a
leaf disc of `S` over `u`, with `S` integral without constant terms, then `(v, A(B))` is a leaf
disc of `Z(S)` over `U`. -/
theorem IsLeafDisc.trans {Z S : Fin j → MvPowerSeries (Fin j) P}
    {U u v : Fin j → PowerSeries P} {A B : PowerSeries P} (hZ : IsLeafDisc w Z U u A)
    (hS : IsLeafDisc w S u v B) (hSi : ∀ m, HasIntegralCoeffs w (S m) ∧ constantCoeff (S m) = 0) :
    IsLeafDisc w (fun m => subst S (Z m)) U v (PowerSeries.subst B A) := by
  obtain ⟨hB0, hBi⟩ := hS.A_integral
  have hus : HasSubst u := hasSubst_of_constantCoeff_zero fun m => (hZ.u_integral m).1
  have hvs : HasSubst v := hasSubst_of_constantCoeff_zero fun m => (hS.u_integral m).1
  have hSs : HasSubst S := hasSubst_of_constantCoeff_zero fun m => (hSi m).2
  have hBs := PowerSeries.HasSubst.of_constantCoeff_zero' hB0
  have hAs := PowerSeries.HasSubst.of_constantCoeff_zero' hZ.A_integral.1
  refine ⟨hS.u_integral, ⟨PowerSeries.constantCoeff_subst_eq_zero hB0 _ hZ.A_integral.1,
    (gaussReduce_subst (a := fun _ : Unit => B) (fun _ => hBi) (fun _ => hB0)
      hZ.A_integral.2).1⟩, exists_unit_coeff_subst hZ.A_integral hS.A_integral hZ.exists_unit
      hS.exists_unit, ?_, fun m => ?_, ?_⟩
  · rw [coeff_one_subst hB0]
    exact mul_ne_zero hZ.coeff_one_ne hS.coeff_one_ne
  · calc subst v (subst S (Z m)) = subst (fun s => subst v (S s)) (Z m) :=
          subst_comp_subst_apply hSs hvs _
      _ = subst (fun s => PowerSeries.subst B (u s)) (Z m) := by simp only [hS.subst_eq]
      _ = PowerSeries.subst B (subst u (Z m)) := (subst_comp_subst_apply hus hBs.const _).symm
      _ = PowerSeries.subst B (PowerSeries.subst A (U m)) := by rw [hZ.subst_eq m]
      _ = PowerSeries.subst (PowerSeries.subst B A) (U m) :=
          PowerSeries.subst_comp_subst_apply hAs hBs _
  intro Q _ w' i hi m' a f ha hf0 hfi h
  have has : HasSubst a := hasSubst_of_constantCoeff_zero fun m => (ha m).1
  have hS0 : ∀ s, constantCoeff (MvPowerSeries.map i (S s)) = 0 := fun s => by
    rw [constantCoeff_map, (hSi s).2, map_zero]
  have hSs' : HasSubst fun s => MvPowerSeries.map i (S s) := hasSubst_of_constantCoeff_zero hS0
  have ha' : ∀ s, constantCoeff (subst a (MvPowerSeries.map i (S s))) = 0 ∧
      HasIntegralCoeffs w' (subst a (MvPowerSeries.map i (S s))) := fun s =>
    ⟨constantCoeff_subst_eq_zero has (fun m => (ha m).1) (hS0 s),
      (gaussReduce_subst (fun m => (ha m).2) (fun m => (ha m).1)
        (HasIntegralCoeffs.map_of_isometry i hi (hSi s).1)).1⟩
  have hZa : ∀ m, subst (fun s => subst a (MvPowerSeries.map i (S s))) (MvPowerSeries.map i (Z m)) =
      PowerSeries.subst f (PowerSeries.map i (U m)) := fun m => by
    rw [← subst_comp_subst_apply hSs' has, ← map_subst hSs]
    exact h m
  obtain ⟨θ, hθ0, hθi, hθA, hθu⟩ := hZ.factor Q w' i hi m' _ f ha' hf0 hfi hZa
  obtain ⟨θ', hθ'0, hθ'i, hθ'B, hθ'v⟩ := hS.factor Q w' i hi m' a θ ha hθ0 hθi hθu
  refine ⟨θ', hθ'0, hθ'i, ?_, hθ'v⟩
  have hB' : PowerSeries.constantCoeff (PowerSeries.map i B) = 0 := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hB0]
  have hmap : PowerSeries.map i (PowerSeries.subst B A) =
      PowerSeries.subst (PowerSeries.map i B) (PowerSeries.map i A) := PowerSeries.map_subst hBs A
  rw [hmap, PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hB')
    (PowerSeries.HasSubst.of_constantCoeff_zero hθ'0), hθ'B, hθA]

/-- The equation of an Artin-Schreier leaf: `y^p - π^(p-1) y = H(e)`. -/
theorem IsArtinSchreierLeaf.pow_sub_C_mul_eq {p : ℕ} {π : P} {H e y : PowerSeries P}
    (h : IsArtinSchreierLeaf w p π H e y) :
    y ^ p - C (π ^ (p - 1)) * y = PowerSeries.subst e H := by
  have hs : HasSubst ![e, y] := hasSubst_of_constantCoeff_zero fun m => (h.u_integral m).1
  have h₁ := h.subst_eq 1
  have h₂ := subst_map_artinSchreierSubst (RingHom.id P) p 1 π hs 1
  simp only [MvPowerSeries.map_id, RingHom.id_apply] at h₂
  rw [h₂] at h₁
  simpa using h₁

/-- **The Artin-Schreier step.** With `p ≥ 2` and `π ≠ 0`, an Artin-Schreier leaf `(e, y)` of the
coordinate `u_a` of an integral curve `u` without constant terms gives the leaf disc of the
Artin-Schreier step on the coordinate `a` over `u` whose disc is `u(e)` with `y` in place `a`, and
whose series is `e`. -/
theorem IsLeafDisc.of_artinSchreierLeaf {p : ℕ} (hp : 2 ≤ p) {π : P} (hπ : π ≠ 0) {a : Fin j}
    {u : Fin j → PowerSeries P} {e y : PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m))
    (h : IsArtinSchreierLeaf w p π (u a) e y) :
    IsLeafDisc w (artinSchreierSubst p a π) u
      (Function.update (fun m => PowerSeries.subst e (u m)) a y) e := by
  set v := Function.update (fun m => PowerSeries.subst e (u m)) a y with hv
  obtain ⟨he0, hei⟩ := h.A_integral
  have hy : PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y := h.u_integral 1
  have hv' : ∀ m, PowerSeries.constantCoeff (v m) = 0 ∧ HasIntegralCoeffs w (v m) := by
    intro m
    rcases eq_or_ne m a with rfl | hm
    · rw [hv, Function.update_self]
      exact hy
    · rw [hv, Function.update_of_ne hm]
      exact ⟨PowerSeries.constantCoeff_subst_eq_zero he0 _ (hu m).1,
        (gaussReduce_subst (a := fun _ : Unit => e) (fun _ => hei) (fun _ => he0) (hu m).2).1⟩
  have hvs : HasSubst v := hasSubst_of_constantCoeff_zero fun m => (hv' m).1
  refine IsLeafDisc.of_integral (isFormallyInjective_artinSchreierSubst hp hπ a) hv'
    h.A_integral h.exists_unit h.coeff_one_ne (fun m => ?_) ?_
  · have h₂ := subst_map_artinSchreierSubst (RingHom.id P) p a π hvs m
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at h₂
    rw [h₂]
    split_ifs with hm
    · rw [hm, hv, Function.update_self]
      exact h.pow_sub_C_mul_eq
    · rw [hv, Function.update_of_ne hm]
  intro Q _ w' i hi m' b f θ hb hf0 hfi hW hθ0 hθA _
  have hfs := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  have hs₂ : HasSubst ![f, b a] := hasSubst_of_constantCoeff_zero fun m => by
    fin_cases m
    exacts [hf0, (hb a).1]
  have h₀ := hW a
  rw [subst_map_artinSchreierSubst i p a π (hasSubst_of_constantCoeff_zero fun m => (hb m).1) a,
    ite_eq_left_of_eq_true _ _ (eq_self a)] at h₀
  have hW₂ : ∀ m, subst ![f, b a] (MvPowerSeries.map i (artinSchreierSubst p 1 π m)) =
      PowerSeries.subst f (PowerSeries.map i (![PowerSeries.X, u a] m)) := fun m => by
    rw [subst_map_artinSchreierSubst i p 1 π hs₂ m]
    fin_cases m
    · simp [PowerSeries.subst_X hfs]
    · simpa using h₀
  obtain ⟨θ₀, hθ₀0, hθ₀i, hθ₀A, -⟩ := h.factor Q w' i hi m' ![f, b a] f
    (fun m => by fin_cases m; exacts [⟨hf0, hfi⟩, hb a]) hf0 hfi hW₂
  have he' : PowerSeries.constantCoeff (PowerSeries.map i e) = 0 := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, he0]
  have he1 : PowerSeries.coeff 1 (PowerSeries.map i e) ≠ 0 := by
    rw [PowerSeries.coeff_map]
    exact (map_ne_zero i).2 h.coeff_one_ne
  rwa [eq_of_subst_eq_subst he' he1 hθ0 hθ₀0 (hθA.trans hθ₀A.symm)]

end Model

end Singularity
