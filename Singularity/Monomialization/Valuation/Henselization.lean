/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1Henselization

/-!
# The henselization inside a big field

Facts of Proposition 13.3.2 of Volume 10 of the handbook on the henselization `F^h` of a subfield `F` of a fixed field `Ω` (Definition 4.5.1, `Singularity.henselizationOver`): the fixed field of the decomposition group in the separable closure `F^s` of `F` in `Ω`.

## Main results

* `mem_henselizationOver_iff_forall_fixed`: `x ∈ F^h` if and only if `x` is separable over `F` and fixed by the decomposition group.
* `henselizationOver_mono`: for subfields `F ⊆ F'` of `Ω`, `F^h ⊆ F'^h`. For `a ∈ F'` this gives the inclusion `F^h(a) ⊆ F(a)^h` of Proposition 13.3.2 (H5).

## The other inclusion

The inclusion `F(a)^h ⊆ F^h(a)` of Proposition 13.3.2 (H5) needs (H2), and it is `Singularity.Monomialization.henselizationIn_adjoinOne` in `Singularity/Monomialization/OneVariable/Henselian.lean`, for `Ω = κ((t^ℝ))` algebraically closed.

## Proof outline

An `F'`-automorphism `σ` of `F'^s` maps an element separable over `F` to a root of the same minimal polynomial over `F`, so it restricts to an `F`-automorphism of `F^s`, which is bijective since `F^s` is algebraic over `F`. If `σ` lies in the decomposition group of `F'^s`, its restriction lies in that of `F^s`, and so it fixes every element of `F^h`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial
open scoped Pointwise

universe u v

namespace Singularity.Monomialization

variable {Ω : Type v} [Field Ω]

section Subfield

variable {k : Type u} [Field k] [Algebra k Ω] {F F' : IntermediateField k Ω}

/-- A polynomial over `F ⊆ F'`, read over `F'`, has the same values in `Ω`. -/
theorem aeval_map_inclusion (h : F ≤ F') (f : F[X]) (x : Ω) :
    aeval x (f.map (IntermediateField.inclusion h : F →+* F')) = aeval x f := by
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

/-- For subfields `F ⊆ F'` of `Ω`, the minimal polynomial over `F'` of an element integral over `F` has degree at most that over `F`. -/
theorem natDegree_minpoly_le_of_le (h : F ≤ F') {x : Ω} (hx : IsIntegral F x) :
    (minpoly F' x).natDegree ≤ (minpoly F x).natDegree := by
  have hdvd : minpoly F' x ∣ (minpoly F x).map (IntermediateField.inclusion h : F →+* F') :=
    minpoly.dvd F' x (by rw [aeval_map_inclusion]; exact minpoly.aeval F x)
  have hne : (minpoly F x).map (IntermediateField.inclusion h : F →+* F') ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 (minpoly.ne_zero hx)
  exact (natDegree_le_of_dvd hdvd hne).trans (natDegree_map_le)

/-- An element separable over `F` is separable over every subfield `F' ⊇ F`. -/
theorem mem_separableClosure_of_le (h : F ≤ F') {x : Ω} (hx : x ∈ separableClosure F Ω) :
    x ∈ separableClosure F' Ω := by
  rw [mem_separableClosure_iff] at hx ⊢
  exact (Polynomial.Separable.map hx (f := (IntermediateField.inclusion h : F →+* F'))).of_dvd
    (minpoly.dvd F' x (by rw [aeval_map_inclusion]; exact minpoly.aeval F x))

end Subfield

/-- Membership in the henselization `K^h`: an element of `Ω` lies in `K^h` if and only if it is separable over `K` and fixed by the decomposition group. -/
theorem mem_henselizationOver_iff_forall_fixed (W : ValuationSubring Ω) (K : Type u) [Field K]
    [Algebra K Ω] {x : Ω} : x ∈ henselizationOver (F := K) W ↔ ∃ hx : x ∈ separableClosure K Ω,
      ∀ σ ∈ (W.comap (algebraMap (separableClosure K Ω) Ω)).decompositionSubgroup K,
        σ ⟨x, hx⟩ = ⟨x, hx⟩ := by
  unfold henselizationOver sepDecompositionSubgroup
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun σ hσ => (IntermediateField.mem_fixedField_iff _ _).1 hy σ hσ⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, (IntermediateField.mem_fixedField_iff _ _).2 h, rfl⟩

/-- An automorphism `σ` of a field `L` stabilizes a valuation ring `A` of `L` if and only if `σ z ∈ A ↔ z ∈ A` for every `z`. -/
theorem smul_valuationSubring_eq_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (A : ValuationSubring L) :
    σ • A = A ↔ ∀ z, σ z ∈ A ↔ z ∈ A := by
  constructor
  · intro h z
    have hz := ValuationSubring.smul_mem_pointwise_smul_iff (g := σ) (S := A) (x := z)
    rwa [h] at hz
  · intro h
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
    simp [AlgEquiv.smul_def]

section Restrict

variable {k : Type u} [Field k] [Algebra k Ω] {F F' : IntermediateField k Ω}

/-- An `F'`-automorphism `σ` of the separable closure of `F'` in `Ω` maps an element separable over `F ⊆ F'` to an element separable over `F`, a root of the same minimal polynomial. -/
theorem isSeparable_algEquiv_apply (h : F ≤ F')
    (σ : separableClosure F' Ω ≃ₐ[F'] separableClosure F' Ω) {z : separableClosure F' Ω}
    (hz : IsSeparable F (z : Ω)) : IsSeparable F (σ z : Ω) := by
  have h0 :
      aeval z ((minpoly F (z : Ω)).map (IntermediateField.inclusion h : F →+* F')) = 0 := by
    apply (algebraMap (separableClosure F' Ω) Ω).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact (aeval_map_inclusion h _ _).trans (minpoly.aeval F _)
  refine hz.of_dvd (minpoly.dvd F _ ?_)
  rw [← aeval_map_inclusion h]
  change aeval (algebraMap (separableClosure F' Ω) Ω (σ z)) _ = 0
  rw [aeval_algebraMap_apply, ← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, h0, map_zero, map_zero]

/-- The restriction of an `F'`-automorphism `σ` of the separable closure `F'^s` of `F'` in `Ω` to an `F`-algebra map of the separable closure `F^s` of `F ⊆ F'`. -/
noncomputable def restrictSeparableClosureHom (h : F ≤ F')
    (σ : separableClosure F' Ω ≃ₐ[F'] separableClosure F' Ω) :
    separableClosure F Ω →ₐ[F] separableClosure F Ω where
  toFun y := ⟨σ ⟨y, mem_separableClosure_of_le h y.2⟩,
    mem_separableClosure_iff.2 (isSeparable_algEquiv_apply h σ (mem_separableClosure_iff.1 y.2))⟩
  map_one' := Subtype.ext <| congrArg (Subtype.val : separableClosure F' Ω → Ω) (map_one σ)
  map_mul' x y := Subtype.ext <| congrArg (Subtype.val : separableClosure F' Ω → Ω) <|
    map_mul σ ⟨x, mem_separableClosure_of_le h x.2⟩ ⟨y, mem_separableClosure_of_le h y.2⟩
  map_zero' := Subtype.ext <| congrArg (Subtype.val : separableClosure F' Ω → Ω) (map_zero σ)
  map_add' x y := Subtype.ext <| congrArg (Subtype.val : separableClosure F' Ω → Ω) <|
    map_add σ ⟨x, mem_separableClosure_of_le h x.2⟩ ⟨y, mem_separableClosure_of_le h y.2⟩
  commutes' c := Subtype.ext <| congrArg (Subtype.val : separableClosure F' Ω → Ω) <|
    σ.commutes ⟨c, h c.2⟩

/-- The restriction of an `F'`-automorphism `σ` of `F'^s` to an `F`-automorphism of `F^s`, for `F ⊆ F'`; it is bijective since `F^s` is algebraic over `F`. -/
noncomputable def restrictSeparableClosure (h : F ≤ F')
    (σ : separableClosure F' Ω ≃ₐ[F'] separableClosure F' Ω) :
    separableClosure F Ω ≃ₐ[F] separableClosure F Ω :=
  haveI : Module.IsTorsionFree F (separableClosure F Ω) := DivisionSemiring.to_moduleIsTorsionFree
  AlgEquiv.ofBijective (restrictSeparableClosureHom h σ) (Algebra.IsAlgebraic.algHom_bijective _)

/-- Proposition 13.3.2, for subfields `F ⊆ F'` of `Ω`: the henselization `F^h` lies in `F'^h`. For `a ∈ F'` this gives the inclusion `F^h(a) ⊆ F(a)^h` of (H5). -/
theorem henselizationOver_mono (W : ValuationSubring Ω) (h : F ≤ F') :
    (henselizationOver (F := F) W).restrictScalars k ≤
      (henselizationOver (F := F') W).restrictScalars k := by
  intro x hx
  obtain ⟨hxs, hfix⟩ := (mem_henselizationOver_iff_forall_fixed W F).1 hx
  refine (mem_henselizationOver_iff_forall_fixed W F').2 ⟨mem_separableClosure_of_le h hxs, fun σ hσ => ?_⟩
  have hσ' := (smul_valuationSubring_eq_iff σ _).1 (MulAction.mem_stabilizer_iff.1 hσ)
  have hτ : restrictSeparableClosure h σ ∈
      (W.comap (algebraMap (separableClosure F Ω) Ω)).decompositionSubgroup F :=
    MulAction.mem_stabilizer_iff.2 ((smul_valuationSubring_eq_iff _ _).2 fun z =>
      hσ' ⟨z, mem_separableClosure_of_le h z.2⟩)
  exact Subtype.ext (congrArg (Subtype.val : separableClosure F Ω → Ω) (hfix _ hτ))

end Restrict

end Singularity.Monomialization
