/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingSKrasner
import Singularity.Valuation.T5ExchangeBase

/-!
# The main case of Setting S

This file is Level 7 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678), box G4. It proves Theorem 3.59.14, part 4, of Volume 9 of the handbook: in the main case of Setting S, with `E = k(x, t₁)` and `g = P(X) - t₁` for a polynomial `P` over `k(x)`, a root `η` of `g` gives `E(η) = k(x, η)`, and `k(x, η)` has the property M. The property M comes from Theorem 3.47.2, part 3 (`Singularity.T4Final.rationalFieldM_holds`), which is proved from the property M of Target T1 (`Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds`).

All fields are intermediate fields of a field `Ω` with a valuation subring `W`. The values are in multiplicative notation.

1. **The field** (`adjoin_insert_eq_of_aeval_eq`, `restrictScalars_adjoin_eq_of_aeval_eq`). If `P(η) = t₁` with `P` over `k(x)`, then `t₁ ∈ k(x, η)`, so `k(x, t₁, η) = k(x, η)` and `E(η) = k(x, η)`.
2. **The transcendence** (`transcendental_of_aeval_eq`). If `t₁` is transcendental over `k(x)`, then `η` is transcendental over `k(x)`. Otherwise `t₁ = P(η)` is algebraic over `k(x)`.
3. **The immediate extension** (`isImmediateOver_of_le_henselization`). Let the value group of `W` be archimedean, let `L/k(x)` be immediate, and let `k(x, η)` lie in the henselization `L^h`. Each element of `L^h` is a limit of elements of `L` (Volume 9, Lemma 4.5.1 of the handbook), so `k(x, η)/k(x)` is immediate.
4. **The property M** (`hasPropertyM_adjoin_of_aeval_eq`). Let `W` have rank one and contain `k`, let the values of `x` be linearly independent over `ℚ`, and let `k(x, η)/k(x)` be immediate. Then Theorem 3.47.2, part 3, applies to `z = η`, and it gives M(`k(x, η)`).
5. **Setting S** (`SettingS.hasPropertyM_adjoin_root_of_mem_henselization`, `SettingS.hasPropertyM_adjoin_root`). In Setting S with `E = k(x, t₁)` and `g = P(X) - t₁`, let `η` be a root of `g` in the henselization `F^h` of `F = E(t)`. Then `F^h/k(x)` is immediate, the value group is archimedean, and the values of `x` give an element of value less than 1, so `W` has rank one. Items 1 to 4 give the result. Under the condition (K) with `g` separable, box G3 gives `η ∈ F^h`.
6. **The data of Part T5-R** (`hasPropertyM_adjoin_root_secondLevel`). In the data of Part T5-R, let `η` be in the henselization `N₂` of `F` with `P(η) = t₁` for a polynomial `P` over `k(x)`. Then `k(x, t₁)(η) = k(x, η)`, and `k(x, η)` has the property M as a subfield of `Ω`.

## Main results

* `adjoin_insert_eq_of_aeval_eq` and `restrictScalars_adjoin_eq_of_aeval_eq`: `k(x, t₁, η) = k(x, η)`.
* `transcendental_of_aeval_eq`: `η` is transcendental over `k(x)`.
* `hasPropertyM_adjoin_of_aeval_eq`: M(`k(x, η)`) from Theorem 3.47.2, part 3.
* `SettingS.hasPropertyM_adjoin_root_of_mem_henselization` and `SettingS.hasPropertyM_adjoin_root`: Theorem 3.59.14, part 4, in Setting S (box G4).
* `hasPropertyM_adjoin_root_secondLevel`: Theorem 3.59.14, part 4, in the data of Part T5-R.

## The choices

* The polynomial `g` of Setting S is a polynomial over `E`, and `P` is a polynomial over `k(x)`. The file states `g = P(X) - t₁` as the equality `g(y) = P(y) - t₁` for each `y ∈ Ω`. The lemma `aeval_map_sub_C` shows that the polynomial `P(X) - t₁` over `E` has this property.
* The handbook asks that `P` is monic. The proofs do not use it, so the file does not ask it.
* The handbook defines the main case by `E = k(x, t₁)` with the values of `x` linearly independent over `ℚ` and `t₁` transcendental over `k(x)`. Then `E` is in Setting RF (Definition 3.46.1). The Lean form of Theorem 3.47.2, part 3 (`Singularity.T4Assembly.RationalFieldM`), asks in addition that `k(x, z)/k(x)` is immediate. So the theorems in Setting S ask that `E/k(x)` is immediate. In the data of Part T5-R this is a condition of `Singularity.IsRationalSecondLevel`, so the theorem in the data of Part T5-R has no additional hypothesis.
* The handbook uses that `k(x, η)` has rank one because it is a subfield of `F^h`. The file proves the rank one from the archimedean value group of `Ω` and an element `x i` with `v(x i) ≠ 1`.

## What is not proved

* Box G5 (Theorem 3.59.14, part 2, M(`F(η)`)), box G6 and box G8 (the second level exchange) are not proved here. The step from M(`F(η)`) down to M(`F`) (Question 3.59.15) is not proved here.
* The case of algebraic type of Part T5-R, Part T5-HR and Target T5 are not proved here.

## References

* The handbook, Volume 9, Definition 3.59.1 (Setting S and the main case) and Theorem 3.59.14, part 4.
* The handbook, Volume 9, Theorem 3.47.2, part 3 (the property M of `k(x, z)`).
* The handbook, Volume 9, Lemma 4.5.1 (the henselization is in the closure).
* The plan of Target T5 (issue #678): the box G4.
-/

universe u

open Polynomial IntermediateField

namespace Singularity

namespace T5SettingSMain

/-! ### The field `k(x, η)` -/

section Field

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {m : ℕ} {x : Fin m → Ω} {t₁ η : Ω}

/-- **The element `t₁` is in `k(x, η)`** (Volume 9, Theorem 3.59.14, part 4, of the handbook). If `P(η) = t₁` for a polynomial `P` over `k(x)`, then `t₁ ∈ k(x, η)`. -/
theorem mem_adjoin_of_aeval_eq (P : (adjoin K (Set.range x))[X]) (hP : aeval η P = t₁) :
    t₁ ∈ adjoin K (insert η (Set.range x)) := by
  have h : aeval η P ∈ adjoin (adjoin K (Set.range x)) {η} :=
    algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ η)
  have h' : aeval η P ∈ (adjoin (adjoin K (Set.range x)) {η}).restrictScalars K := h
  rwa [adjoin_adjoin_left, Set.union_singleton, hP] at h'

/-- **The field `k(x, t₁, η)` is `k(x, η)`** (Volume 9, Theorem 3.59.14, part 4, of the handbook). If `P(η) = t₁` for a polynomial `P` over `k(x)`, then `k(x, t₁, η) = k(x, η)`. -/
theorem adjoin_insert_eq_of_aeval_eq (P : (adjoin K (Set.range x))[X]) (hP : aeval η P = t₁) :
    adjoin K (insert η (insert t₁ (Set.range x))) = adjoin K (insert η (Set.range x)) := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · exact subset_adjoin K _ (Set.mem_insert _ _)
    · exact mem_adjoin_of_aeval_eq P hP
    · exact subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · exact adjoin.mono K _ _ (Set.insert_subset_insert (Set.subset_insert _ _))

/-- **The field `E(η)` is `k(x, η)`** (Volume 9, Theorem 3.59.14, part 4, of the handbook). Let `E = k(x, t₁)`. If `P(η) = t₁` for a polynomial `P` over `k(x)`, then `E(η) = k(x, η)`. -/
theorem restrictScalars_adjoin_eq_of_aeval_eq (P : (adjoin K (Set.range x))[X])
    (hP : aeval η P = t₁) :
    (adjoin (adjoin K (insert t₁ (Set.range x))) {η}).restrictScalars K =
      adjoin K (insert η (Set.range x)) := by
  rw [adjoin_adjoin_left, Set.union_singleton]
  exact adjoin_insert_eq_of_aeval_eq P hP

/-- **The element `η` is transcendental over `k(x)`** (Volume 9, Theorem 3.59.14, part 4, of the handbook). Let `t₁` be transcendental over `k(x)`, and let `P(η) = t₁` for a polynomial `P` over `k(x)`. Then `η` is transcendental over `k(x)`. -/
theorem transcendental_of_aeval_eq (P : (adjoin K (Set.range x))[X]) (hP : aeval η P = t₁)
    (ht₁ : Transcendental (adjoin K (Set.range x)) t₁) :
    Transcendental (adjoin K (Set.range x)) η := by
  rw [← hP] at ht₁
  exact (transcendental_aeval_iff.1 ht₁).1

/-- **The polynomial `P(X) - t₁`.** Let `K₀ ≤ E`, let `P` be a polynomial over `K₀`, and let `t₁ ∈ E`. Then the polynomial `P(X) - t₁` over `E` has the value `P(y) - t₁` at each `y ∈ Ω`. -/
theorem aeval_map_sub_C {K₀ E : IntermediateField K Ω} (h : K₀ ≤ E) (P : K₀[X]) (ht₁ : t₁ ∈ E)
    (y : Ω) : aeval y (P.map (inclusion h).toRingHom - C ⟨t₁, ht₁⟩) = aeval y P - t₁ := by
  rw [map_sub, T5SettingS.aeval_map_inclusion, aeval_C] <;> rfl

end Field

/-! ### The immediate extension and the rank one -/

section Valued

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (W : ValuationSubring Ω)

/-- **A subfield of the henselization is immediate** (Volume 9, Lemma 4.5.1 of the handbook). Let the value group of `W` be archimedean, let `L/K₀` be immediate, and let `C ≤ L^h`. Then `C/K₀` is immediate. Each element of `L^h` is a limit of elements of `L`. -/
theorem isImmediateOver_of_le_henselization [IsAlgClosed Ω]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {K₀ L C : IntermediateField K Ω} (hL : IsImmediateOver W K₀ L)
    (hC : C ≤ henselization W.valuation L) : IsImmediateOver W K₀ C :=
  T5ExchangeBase.isImmediateOver_of_forall_approx hL fun _ hz _ hy =>
    exists_valuation_sub_lt_of_mem_henselization W harch L (hC hz) hy

/-- **The rank one.** Let the value group of `W` be archimedean, let `m > 0`, and let the values of `x` be linearly independent over `ℚ`. Then `W` has dimension 1. The element `x 0` or its inverse has a value less than 1. -/
theorem ringKrullDim_eq_one_of_isValueIndependent
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {m : ℕ} (hm : 0 < m) {x : Fin m → Ω} (hx : IsValueIndependent W x) : ringKrullDim W = 1 := by
  have hne := T5ExchangeBase.valuation_ne_one hx ⟨0, hm⟩
  have h0 : x ⟨0, hm⟩ ≠ 0 := hx.1 ⟨0, hm⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact T4ClosureForm.ringKrullDim_eq_one_of_forall_pow_lt W harch h0 hlt
  · refine T4ClosureForm.ringKrullDim_eq_one_of_forall_pow_lt W harch (inv_ne_zero h0) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt

end Valued

/-! ### The property M of `k(x, η)` -/

/-- **The property M of `k(x, η)`** (Volume 9, Theorem 3.59.14, part 4, of the handbook, from Theorem 3.47.2, part 3). Let `p` be prime, let `k` be algebraically closed of characteristic `p`, and let `W` be a valuation subring of `Ω` of dimension 1 that contains `k`. Let `m > 0`, let the values of `x` be linearly independent over `ℚ`, and let `t₁` be transcendental over `k(x)`. Let `P(η) = t₁` for a polynomial `P` over `k(x)`, and let `k(x, η)/k(x)` be immediate. Then `k(x, η)` has the property M. The proof is `Singularity.T4Final.rationalFieldM_holds` with `z = η`. -/
theorem hasPropertyM_adjoin_of_aeval_eq {p : ℕ} (hp : p.Prime) {k Ω : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)
    (hk : ∀ a : k, algebraMap k Ω a ∈ W) (hW : ringKrullDim W = 1) {m : ℕ} (hm : 0 < m)
    {x : Fin m → Ω} (hx : IsValueIndependent W x) {t₁ η : Ω}
    (ht₁ : Transcendental (adjoin k (Set.range x)) t₁) (P : (adjoin k (Set.range x))[X])
    (hP : aeval η P = t₁)
    (himm : IsImmediateOver W (adjoin k (Set.range x)) (adjoin k (insert η (Set.range x)))) :
    HasPropertyM k (W.comap (algebraMap (adjoin k (insert η (Set.range x))) Ω)) :=
  T4Final.rationalFieldM_holds p hp k Ω W hk hW m x η hm hx
    (transcendental_of_aeval_eq P hP ht₁) himm

/-! ### Setting S in the main case (box G4) -/

namespace SettingS

variable {p : ℕ} {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → Ω} {t₁ t : Ω} {c : ℕ → Ω}
  {g : (adjoin K (insert t₁ (Set.range x)))[X]}

/-- **The main case with a root in the henselization** (Volume 9, Theorem 3.59.14, part 4, of the handbook, box G4). Let `K` be algebraically closed of characteristic `p`, and let `W` contain `K`. Let Setting S hold with `E = k(x, t₁)`, with `m > 0`, with the values of `x` linearly independent over `ℚ`, with `t₁` transcendental over `k(x)` and with `E/k(x)` immediate. Let `g = P(X) - t₁` for a polynomial `P` over `k(x)`, and let `η` be a root of `g` in the henselization `F^h` of `F = E(t)`. Then `E(η) = k(x, η)`, and `k(x, η)` has the property M. -/
theorem hasPropertyM_adjoin_root_of_mem_henselization
    (S : T5SettingS.SettingS W (adjoin K (insert t₁ (Set.range x))) t c g) (hp : p.Prime)
    [IsAlgClosed K] [CharP K p] (hk : ∀ a : K, algebraMap K Ω a ∈ W) (hm : 0 < m)
    (hx : IsValueIndependent W x) (ht₁ : Transcendental (adjoin K (Set.range x)) t₁)
    (himmE : IsImmediateOver W (adjoin K (Set.range x)) (adjoin K (insert t₁ (Set.range x))))
    (P : (adjoin K (Set.range x))[X]) (hg : ∀ y : Ω, aeval y g = aeval y P - t₁) {η : Ω}
    (hη : aeval η g = 0)
    (hηh : η ∈ henselization W.valuation
      ((adjoin (adjoin K (insert t₁ (Set.range x))) {t}).restrictScalars K)) :
    (adjoin (adjoin K (insert t₁ (Set.range x))) {η}).restrictScalars K =
        adjoin K (insert η (Set.range x)) ∧
      HasPropertyM K (W.comap (algebraMap (adjoin K (insert η (Set.range x))) Ω)) := by
  have hP : aeval η P = t₁ := by
    rw [hg] at hη
    exact sub_eq_zero.1 hη
  refine ⟨restrictScalars_adjoin_eq_of_aeval_eq P hP, ?_⟩
  set E := adjoin K (insert t₁ (Set.range x))
  set F := (adjoin E {t}).restrictScalars K
  have hEF : E ≤ F := fun z hz => (adjoin E {t}).algebraMap_mem ⟨z, hz⟩
  have hC : adjoin K (insert η (Set.range x)) ≤ henselization W.valuation F := by
    rw [adjoin_le_iff]
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hηh
    · exact (isHenselizationIn_henselization W.valuation F).le
        (hEF (subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have himm : IsImmediateOver W (adjoin K (Set.range x)) (adjoin K (insert η (Set.range x))) :=
    isImmediateOver_of_le_henselization W S.arch
      (T5ExchangeBase.isImmediateOver_trans himmE S.immediate) hC
  exact hasPropertyM_adjoin_of_aeval_eq hp W hk
    (ringKrullDim_eq_one_of_isValueIndependent W S.arch hm hx) hm hx ht₁ P hP himm

/-- **The main case** (Volume 9, Theorem 3.59.14, part 4, of the handbook, box G4). Let `K` be algebraically closed of characteristic `p`, and let `W` contain `K`. Let Setting S hold with `E = k(x, t₁)`, with `m > 0`, with the values of `x` linearly independent over `ℚ`, with `t₁` transcendental over `k(x)` and with `E/k(x)` immediate. Let `g = P(X) - t₁` for a polynomial `P` over `k(x)`, let `g` be separable, let `η` be a root of `g`, and let (K) hold: `v(t - η) < v(η - η')` for each root `η' ≠ η` of `g`. Then `E(η) = k(x, η)`, and `k(x, η)` has the property M. Box G3 (`Singularity.T5SettingS.SettingS.mem_henselization_adjoin`) gives that `η` is in the henselization of `E(t)`. -/
theorem hasPropertyM_adjoin_root
    (S : T5SettingS.SettingS W (adjoin K (insert t₁ (Set.range x))) t c g) (hp : p.Prime)
    [IsAlgClosed K] [CharP K p] (hk : ∀ a : K, algebraMap K Ω a ∈ W) (hm : 0 < m)
    (hx : IsValueIndependent W x) (ht₁ : Transcendental (adjoin K (Set.range x)) t₁)
    (himmE : IsImmediateOver W (adjoin K (Set.range x)) (adjoin K (insert t₁ (Set.range x))))
    (P : (adjoin K (Set.range x))[X]) (hg : ∀ y : Ω, aeval y g = aeval y P - t₁)
    (hsep : g.Separable) {η : Ω} (hη : aeval η g = 0)
    (hK : ∀ η' : Ω, aeval η' g = 0 → η' ≠ η → W.valuation (t - η) < W.valuation (η - η')) :
    (adjoin (adjoin K (insert t₁ (Set.range x))) {η}).restrictScalars K =
        adjoin K (insert η (Set.range x)) ∧
      HasPropertyM K (W.comap (algebraMap (adjoin K (insert η (Set.range x))) Ω)) :=
  hasPropertyM_adjoin_root_of_mem_henselization S hp hk hm hx ht₁ himmE P hg hη
    (S.mem_henselization_adjoin hsep hη hK).1

end SettingS

/-! ### The data of Part T5-R -/

/-- **The main case in the data of Part T5-R** (Volume 9, Theorem 3.59.14, part 4, of the handbook, box G4). Let `(x, t₁, t₂)` be the data of Part T5-R for a valuation `V` of `F/k` of rank one, let `Ω` be algebraically closed and algebraic over `F` with a valuation ring `W` over `V`, and let `N₂` be the henselization of `F` in `Ω`. Let `η ∈ N₂` with `P(η) = t₁` for a polynomial `P` over `k(x)`. Then `k(x, t₁)(η) = k(x, η)`, and `k(x, η)` has the property M as a subfield of `Ω`. -/
theorem hasPropertyM_adjoin_root_secondLevel {p : ℕ} (hp : p.Prime) {k F Ω : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (P : (adjoin k (Set.range (algebraMap F Ω ∘ x)))[X]) {η : Ω}
    (hP : aeval η P = algebraMap F Ω t₁)
    (hηN : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    T5Assembly.baseIn k Ω x t₁ ⊔ adjoin k {η} =
        adjoin k (insert η (Set.range (algebraMap F Ω ∘ x))) ∧
      HasPropertyM k
        (W.comap (algebraMap (adjoin k (insert η (Set.range (algebraMap F Ω ∘ x)))) Ω)) := by
  have hm := T5Bridge.pos_of_isRationalSecondLevel hk hV hd
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hbase : T5Assembly.baseIn k Ω x t₁ =
      adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x))) :=
    T4ClosureForm.map_adjoin_insert _ t₁ x
  refine ⟨?_, ?_⟩
  · rw [hbase, ← adjoin_union, Set.union_singleton]
    exact adjoin_insert_eq_of_aeval_eq P hP
  -- The field `k` is in `W`.
  have hkW : ∀ a : k, algebraMap k Ω a ∈ W := fun a => by
    have h := hk a
    rw [← hW] at h
    rw [IsScalarTower.algebraMap_apply k F Ω]
    exact h
  -- The values of `x` in `Ω`.
  have hXW : IsValueIndependent W (algebraMap F Ω ∘ x) :=
    T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hd.1
  -- The element `t₁` is transcendental over `k(x)` in `Ω`.
  have hT : AlgebraicIndependent k fun o : Option (Fin m) => o.elim t₁ x :=
    AlgebraicIndependent.option_iff.2 ⟨T5Bridge.IsValueIndependent.algebraicIndependent hk hd.1,
      IntermediateField.transcendental_adjoin_iff.1 hd.2.2.1⟩
  have hTΩ := hT.map' (f := IsScalarTower.toAlgHom k F Ω)
    (fun a b hab => (algebraMap F Ω).injective hab)
  have heq : ((IsScalarTower.toAlgHom k F Ω) ∘ fun o : Option (Fin m) => o.elim t₁ x) =
      fun o : Option (Fin m) => o.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
    funext o
    rcases o with _ | i <;> rfl
  rw [heq] at hTΩ
  have ht₁ : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₁) :=
    IntermediateField.transcendental_adjoin_iff.2 (AlgebraicIndependent.option_iff.1 hTΩ).2
  -- The immediacy of `k(x, η)` over `k(x)`.
  have hFimm : IsImmediateOver V (adjoin k (Set.range x)) ⊤ :=
    T5ExchangeBase.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  have hΩimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x)))
      (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    have h := (T4ClosureForm.isImmediateOver_map_iff (VB := W)
      (f := IsScalarTower.toAlgHom k F Ω) hW _ _).2 hFimm
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map] at h
    exact h
  have hC : adjoin k (insert η (Set.range (algebraMap F Ω ∘ x))) ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    rw [adjoin_le_iff]
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hηN
    · exact (isHenselizationIn_henselization W.valuation _).le
        (AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩)
  exact hasPropertyM_adjoin_of_aeval_eq hp W hkW
    (ringKrullDim_eq_one_of_isValueIndependent W harch hm hXW) hm hXW ht₁ P hP
    (isImmediateOver_of_le_henselization W harch hΩimm hC)

end T5SettingSMain

end Singularity
