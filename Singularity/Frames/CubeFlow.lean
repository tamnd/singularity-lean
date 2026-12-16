/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Singularity.Frames.CubeField
import Singularity.Statements.Frame

/-!
# The flows of a cube frame

Let `A` be a link frame with variety `X` and function field `K`, and `n` a set of variables. The chain of the cube frame of Definition 11.1.7 of Volume 10 of the handbook consists of the flows `θ_i` of `A`, extended to `K' = K(t)` by `θ_i(t_v) = t_v`, followed by the translations `τ_v(g) = g|_(t_v ↦ t_v + ε)`. This file constructs these ring maps `K' → K'⟦ε⟧`. They are the fifth stage of the construction of the cube frames.

## The proof

The book argues as follows. The `t_v` are algebraically independent over `K`, so a ring map `K → K'⟦ε⟧` extends to `K[t]` with any images of the `t_v`. If the constant terms are `ι` and the `t_v`, then a nonzero `h ∈ K[t]` goes to a series with constant term `h ≠ 0`, which is a unit of `K'⟦ε⟧`. As `K'` is the field of fractions of `K[t]`, the map extends to `K'`, and its constant term is the identity.

## Main results

* `Singularity.affineSpaceFieldEquiv`: `K'` is the field of fractions of `K[t]`.
* `Singularity.ringHom_ext_affineSpaceField`: ring maps from `K'` are determined by their values on `ι K` and the `t_v`.
* `Singularity.affineSpaceFlow`: the extension of a ring map `K → K'⟦ε⟧` to `K'`.
* `Singularity.LinkFrame.cubeFlow`, `Singularity.LinkFrame.cubeTranslation`: the flows `θ_i^S` and `τ_v`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

section AffineSpace

variable (n : Type u) (X : Scheme.{u}) [IsIntegral X]

/-- `K' = K(t)` is the field of fractions of `K[t]`, by `P ↦ P(t)`. -/
noncomputable def affineSpaceFieldEquiv :
    FractionRing (MvPolynomial n X.functionField) ≃+* 𝔸(n; X).functionField :=
  RingEquiv.ofBijective (IsFractionRing.lift (injective_eval₂Hom_affineSpaceVar n (X := X)))
    ⟨RingHom.injective _, fun y => by
      have hle : Subfield.closure
          (Set.range (affineSpaceFieldMap n X) ∪ Set.range (affineSpaceVar n X)) ≤
            Subfield.closure
              (MvPolynomial.eval₂Hom (affineSpaceFieldMap n X) (affineSpaceVar n X)).range :=
        Subfield.closure_mono (Set.union_subset
          (Set.range_subset_iff.2 fun g => ⟨MvPolynomial.C g, MvPolynomial.eval₂Hom_C _ _ _⟩)
          (Set.range_subset_iff.2 fun i => ⟨MvPolynomial.X i, MvPolynomial.eval₂Hom_X' _ _ _⟩))
      rw [closure_affineSpaceFieldMap, top_le_iff, ← IsFractionRing.lift_fieldRange
        (K := FractionRing (MvPolynomial n X.functionField))
        (injective_eval₂Hom_affineSpaceVar n (X := X))] at hle
      exact RingHom.mem_fieldRange.1 (by rw [hle]; trivial)⟩

theorem affineSpaceFieldEquiv_algebraMap (P : MvPolynomial n X.functionField) :
    affineSpaceFieldEquiv n X (algebraMap _ _ P) =
      MvPolynomial.eval₂Hom (affineSpaceFieldMap n X) (affineSpaceVar n X) P :=
  IsFractionRing.lift_algebraMap (injective_eval₂Hom_affineSpaceVar n (X := X)) P

variable {n X}

/-- Two ring maps from `K' = K(t)` that agree on `ι K` and on the `t_i` are equal. -/
theorem ringHom_ext_affineSpaceField {L : Type*} [CommRing L]
    {f g : 𝔸(n; X).functionField →+* L}
    (hι : f.comp (affineSpaceFieldMap n X) = g.comp (affineSpaceFieldMap n X))
    (hT : ∀ i, f (affineSpaceVar n X i) = g (affineSpaceVar n X i)) : f = g := by
  have h : f.comp (affineSpaceFieldEquiv n X).toRingHom =
      g.comp (affineSpaceFieldEquiv n X).toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial n X.functionField))
      (MvPolynomial.ringHom_ext (fun b => ?_) fun i => ?_)
    · simpa [affineSpaceFieldEquiv_algebraMap] using DFunLike.congr_fun hι b
    · simpa [affineSpaceFieldEquiv_algebraMap] using hT i
  ext y
  obtain ⟨q, rfl⟩ := (affineSpaceFieldEquiv n X).surjective y
  exact DFunLike.congr_fun h q

/-- If the constant terms of `ψ(g)` and `s_i` are `ι(g)` and `t_i`, then the constant term of the image of `P ∈ K[t]` under `t_i ↦ s_i` is `P(t)`. -/
theorem constantCoeff_comp_eval₂Hom (ψ : X.functionField →+* 𝔸(n; X).functionField⟦X⟧)
    (s : n → 𝔸(n; X).functionField⟦X⟧) (hψ : ∀ g, constantCoeff (ψ g) = affineSpaceFieldMap n X g)
    (hs : ∀ i, constantCoeff (s i) = affineSpaceVar n X i) :
    constantCoeff.comp (MvPolynomial.eval₂Hom ψ s) =
      MvPolynomial.eval₂Hom (affineSpaceFieldMap n X) (affineSpaceVar n X) :=
  MvPolynomial.ringHom_ext (fun b => by simp [hψ]) fun i => by simp [hs]

/-- The extension to `K' = K(t)` of a ring map `ψ : K → K'⟦ε⟧` by `t_i ↦ s_i`, when the constant terms of `ψ(g)` and `s_i` are `ι(g)` and `t_i`. -/
noncomputable def affineSpaceFlow (ψ : X.functionField →+* 𝔸(n; X).functionField⟦X⟧)
    (s : n → 𝔸(n; X).functionField⟦X⟧) (hψ : ∀ g, constantCoeff (ψ g) = affineSpaceFieldMap n X g)
    (hs : ∀ i, constantCoeff (s i) = affineSpaceVar n X i) :
    𝔸(n; X).functionField →+* 𝔸(n; X).functionField⟦X⟧ :=
  (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial n X.functionField))
    (S := FractionRing (MvPolynomial n X.functionField)) (g := MvPolynomial.eval₂Hom ψ s)
    fun P => by
      rw [isUnit_iff_constantCoeff, ← RingHom.comp_apply, constantCoeff_comp_eval₂Hom ψ s hψ hs,
        isUnit_iff_ne_zero, map_ne_zero_iff _ (injective_eval₂Hom_affineSpaceVar n)]
      exact nonZeroDivisors.coe_ne_zero P).comp (affineSpaceFieldEquiv n X).symm.toRingHom

section affineSpaceFlow

variable (ψ : X.functionField →+* 𝔸(n; X).functionField⟦X⟧) (s : n → 𝔸(n; X).functionField⟦X⟧)
  (hψ : ∀ g, constantCoeff (ψ g) = affineSpaceFieldMap n X g)
  (hs : ∀ i, constantCoeff (s i) = affineSpaceVar n X i)

theorem affineSpaceFlow_eval₂Hom (P : MvPolynomial n X.functionField) :
    affineSpaceFlow ψ s hψ hs (MvPolynomial.eval₂Hom (affineSpaceFieldMap n X) (affineSpaceVar n X) P) =
      MvPolynomial.eval₂Hom ψ s P := by
  rw [affineSpaceFlow, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    ← affineSpaceFieldEquiv_algebraMap, RingEquiv.symm_apply_apply, IsLocalization.lift_eq]

theorem affineSpaceFlow_map (g : X.functionField) :
    affineSpaceFlow ψ s hψ hs (affineSpaceFieldMap n X g) = ψ g := by
  simpa using affineSpaceFlow_eval₂Hom ψ s hψ hs (MvPolynomial.C g)

theorem affineSpaceFlow_var (i : n) :
    affineSpaceFlow ψ s hψ hs (affineSpaceVar n X i) = s i := by
  simpa using affineSpaceFlow_eval₂Hom ψ s hψ hs (MvPolynomial.X i)

/-- The constant term of the extension is the identity. -/
theorem constantCoeff_affineSpaceFlow (y : 𝔸(n; X).functionField) :
    constantCoeff (affineSpaceFlow ψ s hψ hs y) = y := by
  have h : constantCoeff.comp (affineSpaceFlow ψ s hψ hs) = RingHom.id _ :=
    ringHom_ext_affineSpaceField (RingHom.ext fun g => by simp [affineSpaceFlow_map, hψ])
      fun i => by simp [affineSpaceFlow_var, hs]
  exact DFunLike.congr_fun h y

end affineSpaceFlow

end AffineSpace

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (n : Type u)

/-- The flow `θ_i^S` of the cube frame: the flow `θ_i` of `A`, extended to `K' = K(t)` by `θ_i^S(t_v) = t_v` (Definition 11.1.7). -/
noncomputable def cubeFlow (i : Fin A.chainLength) :
    𝔸(n; A.X).functionField →+* 𝔸(n; A.X).functionField⟦X⟧ :=
  affineSpaceFlow ((PowerSeries.map (affineSpaceFieldMap n A.X)).comp (A.flow i))
    (fun v => C (affineSpaceVar n A.X v))
    (fun g => by
      rw [← coeff_zero_eq_constantCoeff_apply, RingHom.comp_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, A.constantCoeff_flow])
    fun v => constantCoeff_C _

theorem cubeFlow_map (i : Fin A.chainLength) (g : A.X.functionField) :
    A.cubeFlow n i (affineSpaceFieldMap n A.X g) =
      PowerSeries.map (affineSpaceFieldMap n A.X) (A.flow i g) :=
  affineSpaceFlow_map ..

theorem cubeFlow_var (i : Fin A.chainLength) (v : n) :
    A.cubeFlow n i (affineSpaceVar n A.X v) = C (affineSpaceVar n A.X v) :=
  affineSpaceFlow_var ..

theorem constantCoeff_cubeFlow (i : Fin A.chainLength) (y : 𝔸(n; A.X).functionField) :
    constantCoeff (A.cubeFlow n i y) = y :=
  constantCoeff_affineSpaceFlow ..

variable [DecidableEq n]

/-- The translation `τ_v(g) = g|_(t_v ↦ t_v + ε)` of the cube frame (Definition 11.1.7). -/
noncomputable def cubeTranslation (v : n) :
    𝔸(n; A.X).functionField →+* 𝔸(n; A.X).functionField⟦X⟧ :=
  affineSpaceFlow (C.comp (affineSpaceFieldMap n A.X))
    (fun u => C (affineSpaceVar n A.X u) + if u = v then PowerSeries.X else 0)
    (fun g => constantCoeff_C _) fun u => by split_ifs <;> simp

theorem cubeTranslation_map (v : n) (g : A.X.functionField) :
    A.cubeTranslation n v (affineSpaceFieldMap n A.X g) = C (affineSpaceFieldMap n A.X g) :=
  affineSpaceFlow_map ..

theorem cubeTranslation_var (v u : n) :
    A.cubeTranslation n v (affineSpaceVar n A.X u) =
      C (affineSpaceVar n A.X u) + if u = v then PowerSeries.X else 0 :=
  affineSpaceFlow_var ..

theorem constantCoeff_cubeTranslation (v : n) (y : 𝔸(n; A.X).functionField) :
    constantCoeff (A.cubeTranslation n v y) = y :=
  constantCoeff_affineSpaceFlow ..

end LinkFrame

end Singularity
