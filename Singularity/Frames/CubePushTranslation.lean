/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubePushField

/-!
# Coordinate translations on a cube frame with new variables

This file is part of item PC.9 of Statement P on issue #1432, for Step 4 of the proof of Theorem 7.12 (the cell decomposition) of Volume 10. Let `C′` be a cube frame on `S′` over the cube frame `C` on `S` by `q`, with the map `κ : K → K′` of function fields, and let the new variables `ν i` be the elements of `S′` outside `S`. A coordinate translation `β` of a chart of `K` is carried to `K′`: there is a ring map `α : K′ → K′[[X]]` with constant term the identity that extends `β` along `κ` and fixes every `t_{ν i}`, and `α` is a coordinate translation of every chart of `K′` whose coordinates are the images under `κ` of the coordinates of the chart of `K` together with coordinates fixed by `α`.

## The proof

`K′` is the field of fractions of `K[T_i]` through `κ` and `T_i ↦ t_{ν i}` (`Restricts.isFractionRing_pushEval`). The map `K[T_i] → K′[[X]]` given by `β` followed by `κ` on the coefficients and `T_i ↦ t_{ν i}` sends a polynomial `P` to a series with constant term the image of `P` in `K′`, which is nonzero for `P ≠ 0`. So it extends to `K′`, as in `exists_isPushBall`.

## Main results

* `Singularity.RingChart.IsTranslation.extend`: a translation of a chart of `K` along `ξ_i`, extended along `κ`, is the translation of a chart of `K′` along the image of `ξ_i` if it fixes the coordinates of that chart that do not come from `K`.
* `Singularity.LinkFrame.CubeFrame.Restricts.exists_pushTranslation`: a ring map `β : K → K[[X]]` with constant term the identity extends along `κ` to a ring map `α : K′ → K′[[X]]` with constant term the identity that fixes the `t_{ν i}`.

## An example

Let `S = {a}` and `S′ = {a, a′}` with the new variable `t_{a′}`, and let `β` be the translation `t_a ↦ t_a + X` of the chart with the single coordinate `t_a`. Then `α` is the translation `t_a ↦ t_a + X`, `t_{a′} ↦ t_{a′}` of `K′ = K(t_{a′})`, and it is the translation along `t_a` of the chart of `K′` with coordinates `t_a, t_{a′}`. Nothing depends on the characteristic.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace RingChart

variable {K L : Type*} [Field K] [Field L]

/-- **A translation extended along a field map.** Let `β` be the translation of the chart `Ch` of `K` along `ξ_i`, and `κ : K → L`. Let `Ch′` be a chart of `L` whose coordinate `e j` is `κ(ξ_j)`, with the same flag, for an injective `e`. If `α : L → L[[X]]` has constant term the identity, extends `β` along `κ`, and fixes the coordinates of `Ch′` outside the range of `e`, then `α` is the translation of `Ch′` along `e i`. -/
theorem IsTranslation.extend {Ch : RingChart K} {Ch' : RingChart L} {i : Fin Ch.d}
    {β : K →+* PowerSeries K} (h : Ch.IsTranslation i β) (κ : K →+* L)
    {e : Fin Ch.d → Fin Ch'.d} (hcoord : ∀ j, Ch'.coord (e j) = κ (Ch.coord j))
    (hmono : ∀ j, Ch'.monomial (e j) = Ch.monomial j) {α : L →+* PowerSeries L}
    (hα : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hακ : ∀ g, α (κ g) = PowerSeries.map κ (β g))
    (hfix : ∀ j', j' ∉ Set.range e → α (Ch'.coord j') = PowerSeries.C (Ch'.coord j')) :
    Ch'.IsTranslation (e i) α where
  constantCoeff_eq := hα
  map_self := by
    rw [hcoord, hακ, h.map_self, _root_.map_add, _root_.map_mul, PowerSeries.map_C,
      PowerSeries.map_C, PowerSeries.map_X]
    simp only [normalizer, hmono, hcoord]
    split_ifs <;> simp
  map_other j' hj' := by
    by_cases hr : j' ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hr
      rw [hcoord, hακ, h.map_other j fun hji => hj' (congrArg e hji), PowerSeries.map_C]
    · exact hfix j' hr

end RingChart

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S' : Finset Patching.Var}
  {C : A.CubeFrame S} {C' : A.CubeFrame S'} {q : C'.frame.X ⟶ C.frame.X} {s : ℕ}
  {ν : Fin s → S'} {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- **Translations pushed to new variables.** A ring map `β : K → K[[X]]` with constant term the identity extends along `κ` to a ring map `α : K′ → K′[[X]]` with constant term the identity that fixes the coordinates `t_{ν i}` of the new variables: the extension to the field of fractions `K′` of `K[T_i]` of the map given by `β`, `κ` on the coefficients and `T_i ↦ t_{ν i}`. -/
theorem Restricts.exists_pushTranslation (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hν : Function.Injective ν) (hνS : ∀ i, (ν i : Patching.Var) ∉ S)
    (hS' : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v)
    (β : C.frame.X.functionField →+* PowerSeries C.frame.X.functionField)
    (hβ : ∀ g, PowerSeries.constantCoeff (β g) = g) :
    ∃ α : C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField,
      (∀ f, PowerSeries.constantCoeff (α f) = f) ∧
        (∀ g, α (κ g) = PowerSeries.map κ (β g)) ∧
          ∀ i, α (C'.coordFn (ν i)) = PowerSeries.C (C'.coordFn (ν i)) := by
  let _ := (pushEval κ ν).toAlgebra
  have hF := hq.isFractionRing_pushEval hκ hν hνS hS'
  let φ : MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField →+*
      PowerSeries C'.frame.X.functionField :=
    MvPolynomial.eval₂Hom ((PowerSeries.map κ).comp β) fun i =>
      PowerSeries.C (C'.coordFn (ν i.down))
  have hφ : PowerSeries.constantCoeff.comp φ = pushEval κ ν := by
    refine MvPolynomial.ringHom_ext (fun g => ?_) (fun i => ?_)
    · simp only [φ, pushEval, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hβ]
    · simp [φ, pushEval]
  have hunit : ∀ P : nonZeroDivisors (MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField),
      IsUnit (φ P) := fun P => by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← RingHom.comp_apply, hφ, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (hq.injective_pushEval hκ hν hνS hS')).2
      (nonZeroDivisors.ne_zero P.2)
  let α : C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField :=
    IsLocalization.lift hunit
  have hlift : ∀ P, α (pushEval κ ν P) = φ P := IsLocalization.lift_eq hunit
  refine ⟨α, fun f => ?_, fun g => by simpa [φ, pushEval] using hlift (MvPolynomial.C g),
    fun i => by simpa [φ, pushEval] using hlift (MvPolynomial.X ⟨i⟩)⟩
  have := IsLocalization.ringHom_ext (nonZeroDivisors
    (MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField))
    (j := PowerSeries.constantCoeff.comp α) (k := RingHom.id _)
    (RingHom.ext fun P => by
      change PowerSeries.constantCoeff (α (pushEval κ ν P)) = pushEval κ ν P
      rw [hlift, ← RingHom.comp_apply, hφ])
  exact DFunLike.congr_fun this f

end LinkFrame.CubeFrame

end Singularity
