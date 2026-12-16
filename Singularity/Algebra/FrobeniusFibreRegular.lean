/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FrobeniusPushforward
import Singularity.Algebra.KunzConverseGeneral
import Singularity.Algebra.ExcellenceCores

/-!
# Regular fibres from a bijective relative Frobenius

Let `R → T` be a map of rings of prime characteristic `p`. The relative Frobenius is the `T`-linear map `T ⊗_R F_* R → F_* T`, `t ⊗ a ↦ t^p a`. This file shows that if it is bijective, then the Frobenius of `T ⊗_R C` is flat for each `R`-algebra `C` with a flat Frobenius, the ring `T ⊗_R C` is regular for each field `C` over `R` with `T ⊗_R C` Noetherian, and `T` is a regular `R`-algebra if `T` is Noetherian and flat over `R`. This is a step of Theorem 3.4.5 of Volume 10 of the handbook (Kunz): an F-finite ring is excellent. There the relative Frobenius of the completion map `R → R̂` is bijective.

The ring map `Singularity.Algebra.relativeFrobenius` of `Singularity/Algebra/RelativeFrobenius.lean` is the same construction with the factors of the tensor product in the other order, seen as a ring map.

## Main definitions

* `Singularity.Algebra.FrobeniusPushforward.algebraOver`: `F_* B` as an `A`-algebra through `A → B → F_* B`.
* `Singularity.Algebra.FrobeniusPushforward.algebraPushforward`: `F_* B` as an `F_* A`-algebra through `A → B`.
* `Singularity.Algebra.linearRelativeFrobenius`: the relative Frobenius `T ⊗_R F_* R → F_* T`.

## Main results

* `Singularity.Algebra.linearRelativeFrobenius_tmul`: `t ⊗ a ↦ t^p a`.
* `Singularity.Algebra.flat_frobenius_tensorProduct_of_bijective`: if the relative Frobenius is bijective and the Frobenius of `C` is flat, then the Frobenius of `T ⊗_R C` is flat.
* `Singularity.Algebra.isRegularRing_tensorProduct_of_bijective`: if the relative Frobenius is bijective, then `T ⊗_R C` is regular for a field `C` over `R` with `T ⊗_R C` Noetherian.
* `Singularity.Algebra.isRegularAlgebra_of_bijective`: if the relative Frobenius is bijective and `T` is Noetherian and flat over `R`, then `T` is a regular `R`-algebra.

## The proof

Put `S = T ⊗_R C`. The bijectivity says that the square `R → T`, `R → F_* R`, `T → F_* T`, `F_* R → F_* T` is a pushout. The square `F_* R → F_* T`, `F_* R → F_* C`, `F_* T → F_* S`, `F_* C → F_* S` is the pushout `S = T ⊗_R C` itself. Pasting the two gives that `F_* S` is `T ⊗_R F_* C`. Since `S = T ⊗_R C`, cancelling this pushout gives that `F_* S` is the base change `S ⊗_C F_* C`, so it is flat over `S` when `F_* C` is flat over `C`. For a field `C`, the module `F_* C` is free, and the theorem of Kunz with its converse turns the flat Frobenius into regularity. For a prime `q` of `R` and a finite extension `k'` of `κ(q)`, the fibre `(κ(q) ⊗_R T) ⊗_{κ(q)} k'` is `T ⊗_R k'`, which is essentially of finite type over the Noetherian ring `T`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open TensorProduct

namespace Singularity.Algebra

namespace FrobeniusPushforward

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime]

/-- The module `F_* B` as an `A`-algebra through `A → B → F_* B`, that is `a • x = a^p x`. This is a local instance. -/
noncomputable abbrev algebraOver [CharP B p] : Algebra A (FrobeniusPushforward B p) :=
  ((algebraMap B (FrobeniusPushforward B p)).comp (algebraMap A B)).toAlgebra

/-- The ring `F_* B` as an `F_* A`-algebra through the map `A → B`. This is a local instance. -/
abbrev algebraPushforward [CharP A p] [CharP B p] :
    Algebra (FrobeniusPushforward A p) (FrobeniusPushforward B p) :=
  inferInstanceAs (Algebra A B)

attribute [local instance 100] algebraOver algebraPushforward

/-- The tower `A → B → F_* B`. -/
theorem isScalarTower_algebraOver [CharP B p] :
    IsScalarTower A B (FrobeniusPushforward B p) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The tower `A → F_* A → F_* B`: both ways send `a` to `a^p`. -/
theorem isScalarTower_algebraPushforward [CharP A p] [CharP B p] :
    IsScalarTower A (FrobeniusPushforward A p) (FrobeniusPushforward B p) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    (congrArg (of B p) (map_pow (algebraMap A B) a p)).symm

variable (D : Type u) [CommRing D] [Algebra A D] [Algebra B D] [IsScalarTower A B D]

/-- The tower `A → B → F_* D` for a tower `A → B → D`. -/
theorem isScalarTower_algebraOver_of_isScalarTower [CharP D p] :
    IsScalarTower A B (FrobeniusPushforward D p) :=
  IsScalarTower.of_algebraMap_eq fun a => congrArg (of D p)
    (show algebraMap A D a ^ p = algebraMap B D (algebraMap A B a) ^ p by
      rw [← IsScalarTower.algebraMap_apply])

omit [Fact p.Prime] in
/-- The tower `F_* A → F_* B → F_* D` for a tower `A → B → D`. -/
theorem isScalarTower_algebraPushforward_of_isScalarTower [CharP A p] [CharP B p] [CharP D p] :
    IsScalarTower (FrobeniusPushforward A p) (FrobeniusPushforward B p)
      (FrobeniusPushforward D p) :=
  IsScalarTower.of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply A B D a

/-- The tower `A → F_* B → F_* D` for a tower `A → B → D`. -/
theorem isScalarTower_algebraOver_algebraPushforward [CharP B p] [CharP D p] :
    IsScalarTower A (FrobeniusPushforward B p) (FrobeniusPushforward D p) :=
  IsScalarTower.of_algebraMap_eq fun a => congrArg (of D p)
    (show algebraMap A D a ^ p = algebraMap B D (algebraMap A B a ^ p) by
      rw [map_pow, ← IsScalarTower.algebraMap_apply])

end FrobeniusPushforward

open FrobeniusPushforward

attribute [local instance 100] FrobeniusPushforward.algebraOver
  FrobeniusPushforward.algebraPushforward

attribute [local instance] FrobeniusPushforward.isScalarTower_algebraOver
  FrobeniusPushforward.isScalarTower_algebraPushforward

variable (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] (p : ℕ) [Fact p.Prime] [CharP R p]
  [CharP T p]

/-- The relative Frobenius `T ⊗_R F_* R → F_* T`, `t ⊗ a ↦ t^p a`. It is `T`-linear for the action of `T` on `F_* T` through the Frobenius. -/
noncomputable def linearRelativeFrobenius :
    T ⊗[R] FrobeniusPushforward R p →ₗ[T] FrobeniusPushforward T p :=
  LinearMap.liftBaseChange T
    (IsScalarTower.toAlgHom R (FrobeniusPushforward R p) (FrobeniusPushforward T p)).toLinearMap

/-- The relative Frobenius sends `t ⊗ a` to `t^p a`. -/
@[simp]
theorem linearRelativeFrobenius_tmul (t : T) (a : FrobeniusPushforward R p) :
    linearRelativeFrobenius R T p (t ⊗ₜ a) =
      of T p (t ^ p * algebraMap R T ((of R p).symm a)) :=
  rfl

/-- If the relative Frobenius `T ⊗_R F_* R → F_* T` is bijective, then the square of `R → T` and the Frobenius maps is a pushout. -/
theorem isPushout_of_bijective (h : Function.Bijective (linearRelativeFrobenius R T p)) :
    Algebra.IsPushout R T (FrobeniusPushforward R p) (FrobeniusPushforward T p) := by
  rw [Algebra.isPushout_iff]
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective (linearRelativeFrobenius R T p) h)
    fun x => ?_
  rw [LinearEquiv.ofBijective_apply, linearRelativeFrobenius_tmul, one_pow, one_mul]
  rfl

/-- If the relative Frobenius of `R → T` is bijective and the Frobenius of `C` is flat, then the Frobenius of `T ⊗_R C` is flat. The module `F_* (T ⊗_R C)` is the base change of `F_* C` along `C → T ⊗_R C`. -/
theorem flat_frobenius_tensorProduct_of_bijective (C : Type u) [CommRing C] [Algebra R C]
    [CharP C p] [CharP (T ⊗[R] C) p] (h : Function.Bijective (linearRelativeFrobenius R T p))
    (hC : (frobenius C p).Flat) : (frobenius (T ⊗[R] C) p).Flat := by
  let : Algebra C (T ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
  -- the scalar towers of the two pastings
  have := isScalarTower_algebraOver_of_isScalarTower R T p (T ⊗[R] C)
  have := isScalarTower_algebraOver_of_isScalarTower R C p (T ⊗[R] C)
  have := isScalarTower_algebraPushforward_of_isScalarTower R T p (T ⊗[R] C)
  have := isScalarTower_algebraPushforward_of_isScalarTower R C p (T ⊗[R] C)
  have := isScalarTower_algebraOver_algebraPushforward R T p (T ⊗[R] C)
  have := isScalarTower_algebraOver_algebraPushforward R C p (T ⊗[R] C)
  -- the square of `R → T` and the Frobenius maps is a pushout
  have : Algebra.IsPushout R (FrobeniusPushforward R p) T (FrobeniusPushforward T p) :=
    (isPushout_of_bijective R T p h).symm
  -- the square `F_* R → F_* C`, `F_* T → F_* S` is the pushout `S = T ⊗_R C`
  have hS : Algebra.IsPushout (FrobeniusPushforward R p) (FrobeniusPushforward C p)
      (FrobeniusPushforward T p) (FrobeniusPushforward (T ⊗[R] C) p) :=
    (inferInstance : Algebra.IsPushout R C T (T ⊗[R] C))
  -- pasting: `F_* S` is `T ⊗_R F_* C`
  have hbig : Algebra.IsPushout R (FrobeniusPushforward C p) T
      (FrobeniusPushforward (T ⊗[R] C) p) :=
    (Algebra.IsPushout.comp_iff R (FrobeniusPushforward R p) T
      (T := FrobeniusPushforward C p) (S' := FrobeniusPushforward T p)
      (T' := FrobeniusPushforward (T ⊗[R] C) p)).2 hS
  -- cancelling `S = T ⊗_R C`: `F_* S` is `S ⊗_C F_* C`
  have hD : Algebra.IsPushout C (FrobeniusPushforward C p) (T ⊗[R] C)
      (FrobeniusPushforward (T ⊗[R] C) p) :=
    (Algebra.IsPushout.comp_iff R C T (T := FrobeniusPushforward C p) (S' := T ⊗[R] C)
      (T' := FrobeniusPushforward (T ⊗[R] C) p)).1 hbig
  have : Module.Flat C (FrobeniusPushforward C p) := hC
  exact Module.Flat.isBaseChange (R := C) (S := T ⊗[R] C) (M := FrobeniusPushforward C p)
    (FrobeniusPushforward (T ⊗[R] C) p) hD.symm.out

/-- If the relative Frobenius of `R → T` is bijective, then `T ⊗_R C` is a regular ring for each field `C` over `R` with `T ⊗_R C` Noetherian. Its Frobenius is flat, and the theorem of Kunz with its converse applies. -/
theorem isRegularRing_tensorProduct_of_bijective (C : Type u) [Field C] [Algebra R C]
    [IsNoetherianRing (T ⊗[R] C)] (h : Function.Bijective (linearRelativeFrobenius R T p)) :
    IsRegularRing (T ⊗[R] C) := by
  rcases subsingleton_or_nontrivial (T ⊗[R] C) with hs | hn
  · exact isRegularRing_iff.2 fun P hP => absurd (Subsingleton.elim P ⊤) hP.ne_top
  have hp : (p : ℕ).Prime := Fact.out
  have : CharP (T ⊗[R] C) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (algebraMap T (T ⊗[R] C)), CharP.cast_eq_zero, map_zero])
  have : CharP C p := (CharP.charP_iff_prime_eq_zero hp).2
    ((Algebra.TensorProduct.includeRight : C →ₐ[R] T ⊗[R] C).toRingHom.injective (by
      rw [map_natCast, CharP.cast_eq_zero, map_zero]))
  have hC : (frobenius C p).Flat :=
    show Module.Flat C (FrobeniusPushforward C p) from inferInstance
  exact (isRegularRing_iff_flat_frobenius (p := p)).2
    (flat_frobenius_tensorProduct_of_bijective R T p C h hC)

/-- If the relative Frobenius of `R → T` is bijective and `T` is Noetherian and flat over `R`, then `T` is a regular `R`-algebra. For a prime `q` of `R` and a finite extension `k'` of `κ(q)`, the ring `(κ(q) ⊗_R T) ⊗_{κ(q)} k'` is `T ⊗_R k'`, which is Noetherian, as it is essentially of finite type over `T`. -/
theorem isRegularAlgebra_of_bijective [IsNoetherianRing T] [Module.Flat R T]
    (h : Function.Bijective (linearRelativeFrobenius R T p)) : IsRegularAlgebra R T := by
  refine ⟨inferInstance, fun q _ k' _ _ _ => ?_⟩
  let : Algebra R k' :=
    ((algebraMap q.ResidueField k').comp (algebraMap R q.ResidueField)).toAlgebra
  have : IsScalarTower R q.ResidueField k' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType R k' := Algebra.EssFiniteType.comp R q.ResidueField k'
  have : IsNoetherianRing (T ⊗[R] k') := Algebra.EssFiniteType.isNoetherianRing T _
  have := isRegularRing_tensorProduct_of_bijective R T p k' h
  let e : (q.ResidueField ⊗[R] T) ⊗[q.ResidueField] k' ≃+* T ⊗[R] k' :=
    (Algebra.TensorProduct.comm q.ResidueField (q.ResidueField ⊗[R] T) k').toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange (R := R) (S := q.ResidueField)
        (T := q.ResidueField) (A := k') (B := T)).toRingEquiv.trans
        (Algebra.TensorProduct.comm R k' T).toRingEquiv)
  exact IsRegularRing.of_ringEquiv e.symm

end Singularity.Algebra
