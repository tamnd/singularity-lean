/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubePushField
import Singularity.Frames.PushVisible

/-!
# The pushed ball on a cube frame

Statement P (issue #1432), item PC.7g, the frame side of step G19: the ball along which the radii step pushes, carried from the function field `K` of the cube frame `C` to the function field `K′` of a cube frame `C′` with new variables, and the hand-off `V` of the assembly `DirectionData.isDirectionConclusion_of_push` built from `DirectionData.PushVisibleAt`.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.IsPushBall κ ν qK qb`: `qb : K′ → K′[[σ]]` has constant term the identity, extends the ball `qK` of `K` along `κ`, and fixes the new coordinates `t_{ν i}`.
* `Singularity.LinkFrame.CubeFrame.DirectionData.pushRadii D x mult qK π a`: the hand-off for the ball `qK` with coordinates `x` and multiplicative coordinates `mult`, the boundary generator `π` on `K` and the exponent `a`: for all chart binders of the direction conclusion and every ball `qb` that extends `qK`, `PushVisibleAt` holds with `π₀ = κ(π)` and `h = π₀^a`.

## Main results

* `Singularity.LinkFrame.CubeFrame.exists_isPushBall`: a ball of `K` with constant term the identity has a pushed ball. The field `K′` is the field of fractions of `K[T_i]` through `κ` and `T_i ↦ t_{ν i}` (`Restricts.isFractionRing_pushEval`), and `qb` extends to it the map given by `qK`, `κ` on the coefficients and `T_i ↦ t_{ν i}`; the image of a nonzero polynomial has a nonzero constant term, so it is a unit of `K′[[σ]]`.

## The choices

The hand-off quantifies over every `qb` with the clauses of `IsPushBall`, not over one chosen ball. The radii step then reads the ball it is given, and the descent needs one ball with these clauses; it gets it from the existence theorem `LinkFrame.CubeFrame.exists_isPushBall`, so that the hand-off is not used for a `qK` and a `κ` with no such ball. With this form no uniqueness of the ball is needed. The ball `qK` on `K` and its coordinates are parameters: they come from the chart `C♯` of the direction data and are fixed before the radii. The generator `π₀` of the boundary at the pushed centre is pinned to `κ(π)` for one element `π` of the stalk at the centre of `η₁ = C.gaussExtOf w ρ`, which the caller takes to generate the boundary there (`boundary_invertible` of the frame of `C`). So `π` is chosen on `K` before the radii, the exponent `k` with `ϖ^k ∈ (π)` from `radical_ϖ` and the exponent `n₀` of the ball denominator depend only on the direction data, and `c₀ = k n₀` in (W1) does not depend on `C′`. The exponent `a` is a parameter for the same reason; it is chosen after `π` and the ball denominator of `qK`, as the bound in (W1) asks.

## An example

With no new variables (`s = 0`), no directions and the empty ball (`σ` empty), the only `IsPushBall` is the constant embedding, and `pushRadii` says at each `C′` what `PushVisibleAt` says in the cell-free case: (W1) holds with `u = h₀ = 1`, `c₀ = 0` and `a ≥ Σ_{v ∈ S} ⌈N_v⌉ + 2`, (W4) and (W5) range over the empty set, and the rest is the chart clause at the centre, with the flows of the chain scaled by `π₀` to their level. The characteristic plays no role.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- `qb` is a pushed ball of the ball `qK` of `K` on `K′` along `κ`, for the new coordinates `t_{ν i}`: the constant term of `qb f` is `f`, `qb (κ g)` is `qK g` with `κ` applied to its coefficients, and `qb` fixes every `t_{ν i}`. -/
def IsPushBall {C : A.CubeFrame S} {S' : Finset Patching.Var} {C' : A.CubeFrame S'}
    (κ : C.frame.X.functionField →+* C'.frame.X.functionField) {s : ℕ} (ν : Fin s → S')
    {σX : Type*}
    (qK : letI := (toFunctionField C.frame.toBase).toAlgebra
      C.frame.X.functionField →ₐ[k] MvPowerSeries σX C.frame.X.functionField)
    (qb : letI := (toFunctionField C'.frame.toBase).toAlgebra
      C'.frame.X.functionField →ₐ[k] MvPowerSeries σX C'.frame.X.functionField) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (qb f) = f) ∧
    (∀ g, qb (κ g) = MvPowerSeries.map κ (qK g)) ∧
    ∀ i, qb (C'.coordFn (ν i)) = MvPowerSeries.C (C'.coordFn (ν i))

variable {C : A.CubeFrame S} {w : A.Link} {ρ : Patching.Var → ℝ}
  {hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0}

/-- The hand-off of the push for the ball `qK` of `K` with coordinates `x` and multiplicative coordinates `mult`, and the exponent `a`: for all chart binders of the direction conclusion (the cube frame `C′` over `C` with map `κ` of function fields, the new variables `ν` with radii `c`, and the translations `α′` that extend `α` and fix the new variables), every `qb` with `IsPushBall κ ν qK qb`, `PushVisibleAt` holds at `η′ = C'.gaussExtOf w ρ'` for `qb`, the coordinates `κ ∘ x`, the generator `π₀ = κ(π)` and `a`. The element `π` of the stalk at the centre of `η₁ = C.gaussExtOf w ρ` is meant to generate the boundary there; it is fixed on `K`, so that the exponents in (W1) do not depend on `C′`. The descent reads it through `exists_isPushBall`, the existence of a pushed ball. -/
def DirectionData.pushRadii (D : C.DirectionData w ρ hρ) {σX : Type*}
    (x : σX → C.frame.X.functionField) (mult : σX → Prop)
    (qK : letI := (toFunctionField C.frame.toBase).toAlgebra
      C.frame.X.functionField →ₐ[k] MvPowerSeries σX C.frame.X.functionField)
    (π : C.frame.X.presheaf.stalk (C.gaussExtOf w ρ hρ).centre) (a : ℕ) : D.Radii :=
  fun s c ℓ F => ∀ {S' : Finset Patching.Var} (C' : A.CubeFrame S') (q : C'.frame.X ⟶ C.frame.X)
    (_ : C'.Restricts C q) (κ : C.frame.X.functionField →+* C'.frame.X.functionField)
    (_ : ∀ x, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q x)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk x) C'.frame.X.functionField).comp (q.stalkMap x).hom)
    (ν : Fin s → S') (_ : Function.Injective ν) (_ : ∀ i, (ν i : Patching.Var) ∉ S)
    (_ : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) (ρ' : Patching.Var → ℝ)
    (hρ' : ∀ v ∈ S', -v.bound ≤ ρ' v ∧ ρ' v < 0) (_ : ∀ v ∈ S, ρ' v = ρ v)
    (_ : ∀ i, ρ' (ν i) = Real.log (c i))
    (α' : (Σ γ, D.Dir γ) → (C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField))
    (_ : ∀ l g, α' l (κ g) = PowerSeries.map κ (D.α l.1 l.2 g))
    (_ : ∀ l i, α' l (C'.coordFn (ν i)) = PowerSeries.C (C'.coordFn (ν i)))
    (qb : letI := (toFunctionField C'.frame.toBase).toAlgebra
      C'.frame.X.functionField →ₐ[k] MvPowerSeries σX C'.frame.X.functionField)
    (_ : IsPushBall κ ν qK qb),
    D.PushVisibleAt ℓ F C' κ ν ρ' hρ' α' (fun i => κ (x i)) mult qb
      (κ (algebraMap _ C.frame.X.functionField π)) a

section Exists

variable {S' : Finset Patching.Var} {C' : A.CubeFrame S'} {q : C'.frame.X ⟶ C.frame.X} {s : ℕ}
  {ν : Fin s → S'} {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- `κ` is compatible with the maps from `k`: both come from the sections of `Spec k`, and `q` is a map over `k`. -/
private theorem κ_toFunctionField (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom) (c : k) :
    κ (toFunctionField C.frame.toBase c) = toFunctionField C'.frame.toBase c := by
  set z := genericPoint C'.frame.X
  set t := C.frame.toBase.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
  have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨q z, trivial⟩⟩
  have hgen : ∀ y, @algebraMap _ C'.frame.X.functionField _ _
      (stalkFunctionFieldAlgebra C'.frame.X z) y = y := fun y => by
    change (C'.frame.X.presheaf.stalkSpecializes _).hom y = y
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have h1 : toFunctionField C.frame.toBase c =
      algebraMap _ C.frame.X.functionField (C.frame.X.presheaf.germ ⊤ (q z) trivial t) :=
    ((sectionsToFunctionField_apply ⊤ (q z) trivial t).trans rfl).symm
  rw [h1, ← RingHom.comp_apply, hκ z, RingHom.comp_apply]
  refine (hgen _).trans ((Scheme.Hom.germ_stalkMap_apply q ⊤ z trivial t).trans ?_)
  change _ = ((Scheme.ΓSpecIso (.of k)).inv ≫ C'.frame.toBase.appTop ≫
    C'.frame.X.presheaf.germ ⊤ z trivial).hom c
  obtain ⟨-, hproj, -⟩ := hq
  rw [← C'.proj_toBase, ← hproj, Category.assoc, C.proj_toBase, Scheme.Hom.comp_appTop]
  rfl

/-- A ball `qK` of `K` with constant term the identity has a pushed ball on `K′` along `κ` for the new variables `ν`: the extension to the field of fractions `K′` of `K[T_i]` of the map given by `qK`, `κ` on the coefficients and `T_i ↦ t_{ν i}`. This is the discharger of the quantifier over the pushed balls in `DirectionData.pushRadii`. -/
theorem exists_isPushBall (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hν : Function.Injective ν) (hνS : ∀ i, (ν i : Patching.Var) ∉ S)
    (hS' : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) {σX : Type*}
    (qK : letI := (toFunctionField C.frame.toBase).toAlgebra
      C.frame.X.functionField →ₐ[k] MvPowerSeries σX C.frame.X.functionField)
    (hqK : ∀ g, MvPowerSeries.constantCoeff (qK g) = g) :
    letI := (toFunctionField C'.frame.toBase).toAlgebra
    ∃ qb : C'.frame.X.functionField →ₐ[k] MvPowerSeries σX C'.frame.X.functionField,
      IsPushBall κ ν qK qb := by
  let _ := (toFunctionField C.frame.toBase).toAlgebra
  let _ := (toFunctionField C'.frame.toBase).toAlgebra
  let _ := (pushEval κ ν).toAlgebra
  have hF := hq.isFractionRing_pushEval hκ hν hνS hS'
  let φ : MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField →+*
      MvPowerSeries σX C'.frame.X.functionField :=
    MvPolynomial.eval₂Hom ((MvPowerSeries.map κ).comp qK.toRingHom)
      fun i => MvPowerSeries.C (C'.coordFn (ν i.down))
  have hφ : (MvPowerSeries.constantCoeff).comp φ = pushEval κ ν := by
    refine MvPolynomial.ringHom_ext (fun g => ?_) (fun i => ?_)
    · simp [φ, pushEval, hqK]
    · simp [φ, pushEval]
  have hunit : ∀ P : nonZeroDivisors (MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField),
      IsUnit (φ P) := fun P => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← RingHom.comp_apply, hφ, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (hq.injective_pushEval hκ hν hνS hS')).2
      (nonZeroDivisors.ne_zero P.2)
  let qb₀ : C'.frame.X.functionField →+* MvPowerSeries σX C'.frame.X.functionField :=
    IsLocalization.lift hunit
  have hlift : ∀ P, qb₀ (pushEval κ ν P) = φ P := IsLocalization.lift_eq hunit
  have hC : ∀ g, qb₀ (κ g) = MvPowerSeries.map κ (qK g) := fun g => by
    simpa [φ, pushEval] using hlift (MvPolynomial.C g)
  refine ⟨{ qb₀ with commutes' := fun c => ?_ }, fun f => ?_, hC, fun i => ?_⟩
  · change qb₀ (toFunctionField C'.frame.toBase c) = algebraMap k _ c
    rw [← κ_toFunctionField hq hκ c, hC, MvPowerSeries.algebraMap_apply]
    erw [qK.commutes c]
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
    exact congrArg MvPowerSeries.C (κ_toFunctionField hq hκ c)
  · have := IsLocalization.ringHom_ext (nonZeroDivisors
      (MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField))
      (j := (MvPowerSeries.constantCoeff).comp qb₀) (k := RingHom.id _)
      (RingHom.ext fun P => by
        change MvPowerSeries.constantCoeff (qb₀ (pushEval κ ν P)) = pushEval κ ν P
        rw [hlift, ← RingHom.comp_apply, hφ])
    exact DFunLike.congr_fun this f
  · simpa [φ, pushEval] using hlift (MvPolynomial.X ⟨i⟩)

end Exists

end LinkFrame.CubeFrame

end Singularity
