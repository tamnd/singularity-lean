/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Separable ring maps of fields

This file is part of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of Statement F (issue #1434). The canonical subgroup is built over a separably closed field `κ` and compared across ring maps `T : κ → E` into larger fields. The comparison holds for separable maps: those for which every finite set of elements of `E` that is linearly independent over `κ` stays linearly independent after raising to the `p`-th power. This is the hypothesis of Mathlib's theorem that a finitely generated extension with this property has a separating transcendence basis (`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType`), which the specialisation step of C1 uses.

The extensions of `κ` that are separable and algebraic give separable maps, by Mathlib's `LinearIndependent.map_pow_expChar_pow_of_isSeparable`; in particular so do surjective maps, such as the automorphisms used for Galois descent. Separability passes to the first factor of a composite. A separably closed field is infinite, since over a finite field with `q` elements the polynomial `X^q - X - 1` is separable without roots.

## Main definitions

* `Singularity.Wound.IsSeparableHom p T`: every finite `κ`-linearly independent subset of `E` stays independent under `x ↦ x ^ p`, for the `κ`-algebra structure on `E` given by `T`.

## Main results

* `Singularity.Wound.isSeparableHom_algebraMap_iff`: the condition for the algebra map of a `κ`-algebra.
* `Singularity.Wound.isSeparableHom_algebraMap`: separable algebraic extensions give separable maps.
* `Singularity.Wound.isSeparableHom_of_surjective`: surjective maps are separable.
* `Singularity.Wound.IsSeparableHom.of_comp`: separability of `i ∘ T` gives that of `T`.
* `Singularity.Wound.infinite_of_isSepClosed`: a separably closed field is infinite.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

namespace Wound

variable {κ E : Type*} [Field κ] [Field E]

/-- The ring map `T : κ → E` is separable: for the `κ`-algebra structure on `E` given by `T`, every
finite `κ`-linearly independent subset of `E` stays independent under `x ↦ x ^ p`. -/
def IsSeparableHom (p : ℕ) (T : κ →+* E) : Prop :=
  letI := T.toAlgebra
  ∀ s : Finset E, LinearIndepOn κ id (s : Set E) → LinearIndepOn κ (· ^ p) (s : Set E)

/-- For the algebra map of a `κ`-algebra, separability is the condition for that algebra. -/
theorem isSeparableHom_algebraMap_iff [Algebra κ E] {p : ℕ} :
    IsSeparableHom p (algebraMap κ E) ↔
      ∀ s : Finset E, LinearIndepOn κ id (s : Set E) → LinearIndepOn κ (· ^ p) (s : Set E) := by
  have : (algebraMap κ E).toAlgebra = ‹Algebra κ E› := Algebra.algebra_ext _ _ fun _ => rfl
  unfold IsSeparableHom
  rw [this]

/-- A separable algebraic extension gives a separable map. -/
theorem isSeparableHom_algebraMap [Algebra κ E] (p : ℕ) [ExpChar κ p] [Algebra.IsSeparable κ E] :
    IsSeparableHom p (algebraMap κ E) := by
  rw [isSeparableHom_algebraMap_iff]
  intro s hs
  have := LinearIndependent.map_pow_expChar_pow_of_isSeparable p 1 hs
  simpa only [pow_one, LinearIndepOn, id] using this

/-- A surjective map is separable. -/
theorem isSeparableHom_of_surjective (p : ℕ) [ExpChar κ p] {T : κ →+* E}
    (hT : Function.Surjective T) : IsSeparableHom p T := by
  let := T.toAlgebra
  have : Algebra.IsSeparable κ E := ⟨fun x => by
    obtain ⟨c, rfl⟩ := hT x
    exact isSeparable_algebraMap c⟩
  exact isSeparableHom_algebraMap p

/-- A ring isomorphism is separable. -/
theorem isSeparableHom_ringEquiv (p : ℕ) [ExpChar κ p] (σ : κ ≃+* E) :
    IsSeparableHom p (σ : κ →+* E) :=
  isSeparableHom_of_surjective p σ.surjective

/-- If `i ∘ T` is separable then so is `T`. -/
theorem IsSeparableHom.of_comp {K : Type*} [Field K] {p : ℕ} {T : κ →+* K} {i : K →+* E}
    (h : IsSeparableHom p (i.comp T)) : IsSeparableHom p T := by
  classical
  let := T.toAlgebra
  let := (i.comp T).toAlgebra
  let f : K →ₗ[κ] E :=
    { toFun := i
      map_add' := map_add i
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, RingHom.comp_apply,
          RingHom.id_apply] }
  intro s hs
  have h1 : LinearIndepOn κ id ((s.image i : Finset E) : Set E) := by
    rw [Finset.coe_image]
    exact (hs.map_injOn f fun _ _ _ _ hxy => i.injective hxy).id_image
  have h2 := h (s.image i) h1
  rw [Finset.coe_image] at h2
  have h3 : LinearIndepOn κ ((· ^ p) ∘ i) (s : Set K) := h2.comp_of_image i.injective.injOn
  refine LinearIndepOn.of_comp f ?_
  convert h3 using 1
  funext x
  simp [f, map_pow]

/-- A separably closed field is infinite: over a finite field with `q` elements, the polynomial
`X ^ q - X - 1` is separable and has no root. -/
theorem infinite_of_isSepClosed (k : Type*) [Field k] [IsSepClosed k] : Infinite k := by
  by_contra hk
  rw [not_infinite_iff_finite] at hk
  have := Fintype.ofFinite k
  set q := Fintype.card k
  set f : k[X] := X ^ q - X - 1
  have hq : (q : k[X]) = 0 := by
    rw [← map_natCast C, FiniteField.cast_card_eq_zero, map_zero]
  have hd : derivative f = -1 := by
    simp [f, derivative_X_pow, hq]
  have hsep : f.Separable := by
    rw [separable_def, hd]
    exact isCoprime_one_right.neg_right
  have hdeg : f.degree ≠ 0 := by
    intro h0
    have := derivative_of_natDegree_zero (natDegree_eq_of_degree_eq_some h0)
    rw [hd, neg_eq_zero] at this
    exact one_ne_zero this
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root f hdeg hsep
  have : x ^ q - x - 1 = 0 := by simpa [f] using hx
  rw [FiniteField.pow_card, sub_self, zero_sub, neg_eq_zero] at this
  exact one_ne_zero this

end Wound

end Singularity
