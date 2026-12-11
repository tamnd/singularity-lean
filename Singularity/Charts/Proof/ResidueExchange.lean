/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The residue exchange (Lemma V, inseparable case)

Item SC15 of the plan of Statement C (issue #1435), the inseparable case of the residue part of Lemma V. Let `k` be a perfect field of characteristic `p`, let `ρ_1, …, ρ_s` be algebraically independent over `k` in a field `κ`, and let `λ ∈ κ` be algebraic over `k(ρ)`. Then `λ` can replace one of the `ρ_i`: for some index `i`, the family `w♮` obtained from `ρ` by putting `λ` in place of `ρ_i` is algebraically independent over `k`, `λ` is separable over `k(w♮)`, and each element separable over `k(ρ)` is separable over `k(w♮)`. When `λ` is separable over `k(ρ)`, `w♮ = ρ` qualifies; the content of the lemma is the case of an inseparable `λ`.

The proof applies the exchange of a separating transcendence basis in Mathlib (`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_adjoin_eq_top`) to the field `K = k(ρ, λ)`, whose transcendence basis over `k` is `ρ`. Its hypothesis, that `k`-linearly independent elements of `K` have `k`-linearly independent `p`-th powers, holds because `k` is perfect. The lemma gives an index `i` of the family `(λ, ρ)` such that the other `s` members form a transcendence basis of `K` over which `K` is separable. These `s` members are `w♮`. An element separable over `k(ρ)` is separable over `K`, hence over `k(w♮)` by transitivity.

Perfectness is needed. If `k` is imperfect, `s = 0` and `λ` is a `p`-th root of an element of `k` that is not a `p`-th power, then `λ` is algebraic over `k` but not separable over `k`, and the only family `w♮` is the empty one.

## Main results

* `exists_residueExchange`: the exchange for one element `λ` algebraic over `k(ρ)`.
* `exists_residueExchange_adjoin`: the form for a subfield. If every element of a subfield `E` is separable over `k(ρ)` and `λ` is algebraic over `E`, then for some exchange `w♮` every element of `k(E, λ)` is separable over `k(w♮)`.
-/

universe u

namespace Singularity.Charts

open IntermediateField

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Separability goes up along an inclusion of intermediate fields. -/
private lemma isSeparable_of_le_of_le {F₁ F₂ : IntermediateField k κ} (h : F₁ ≤ F₂) {x : κ}
    (hx : IsSeparable F₁ x) : IsSeparable F₂ x := by
  let : Algebra F₁ F₂ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F₁ F₂ κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsSeparable.tower_top (L := F₂) hx

/-- Transitivity of separability for intermediate fields `F ≤ E`. -/
private lemma isSeparable_trans_of_le {F E : IntermediateField k κ} (h : F ≤ E)
    (hE : ∀ y ∈ E, IsSeparable F y) {x : κ} (hx : IsSeparable E x) : IsSeparable F x := by
  let : Algebra F E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F E κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable F E := ⟨fun y => by
    have hy := hE y y.2
    unfold IsSeparable at hy ⊢
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom F E κ) (algebraMap E κ).injective y]
    exact hy⟩
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (F := F) hx

/-- **Lemma V, the residue exchange.** Let `k` be perfect of characteristic `p`, let `ρ` be algebraically independent over `k`, and let `t` be algebraic over `k(ρ)`. Then for some family `w` whose members are members of `ρ` or `t`, `w` is algebraically independent over `k`, `t` is separable over `k(w)`, and each element separable over `k(ρ)` is separable over `k(w)`. -/
theorem exists_residueExchange (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]
    {s : ℕ} {ρ : Fin s → κ} (hρ : AlgebraicIndependent k ρ) {t : κ}
    (ht : IsAlgebraic (IntermediateField.adjoin k (Set.range ρ)) t) :
    ∃ w : Fin s → κ, (∀ l, w l ∈ Set.range ρ ∨ w l = t) ∧ AlgebraicIndependent k w ∧
      IsSeparable (IntermediateField.adjoin k (Set.range w)) t ∧
      ∀ x : κ, IsSeparable (IntermediateField.adjoin k (Set.range ρ)) x →
        IsSeparable (IntermediateField.adjoin k (Set.range w)) x := by
  classical
  -- the field `K = k(ρ, t)` and its generators `b = (t, ρ)`
  let a : Option (Fin s) → κ := fun o => o.elim t ρ
  let K : IntermediateField k κ := IntermediateField.adjoin k (Set.range a)
  have hmem : ∀ o, a o ∈ K := fun o => IntermediateField.subset_adjoin k _ ⟨o, rfl⟩
  let b : Option (Fin s) → K := fun o => ⟨a o, hmem o⟩
  let ρ' : Fin s → K := fun i => b (some i)
  have hb : IntermediateField.adjoin k (Set.range b) = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hρ'ind : AlgebraicIndependent k ρ' := AlgebraicIndependent.of_comp (x := ρ') K.val hρ
  -- `t` is algebraic over `k[ρ]` inside `K`
  have ht' : IsAlgebraic (Algebra.adjoin k (Set.range ρ')) (b none) := by
    by_contra hcon
    have h1 := (hρ'ind.option_iff_transcendental (b none)).mpr hcon
    have h2 := h1.map' (f := K.val) K.val.toRingHom.injective
    have h3 : AlgebraicIndependent k (fun o : Option (Fin s) => o.elim t ρ) := by
      convert h2 using 1
      funext o
      cases o <;> rfl
    exact (hρ.option_iff_transcendental t).mp h3 (IntermediateField.isAlgebraic_adjoin_iff.mp ht)
  -- so `ρ` is a transcendence basis of `K`
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range ρ')) K := by
    rw [← algebraicClosure.eq_top_iff, ← (IntermediateField.restrictScalars_injective k).eq_iff,
      IntermediateField.restrictScalars_top, eq_top_iff, ← hb, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    cases o with
    | none => exact IntermediateField.isAlgebraic_adjoin_iff.mpr ht'
    | some i =>
      exact isAlgebraic_algebraMap (⟨ρ' i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin k (Set.range ρ'))
  have hρ'B : IsTranscendenceBasis k ρ' :=
    hρ'ind.isTranscendenceBasis_iff_isAlgebraic.mpr
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp halg)
  let e0 : Fin s ≃ {j : Option (Fin s) // j ≠ none} :=
    { toFun := fun i => ⟨some i, Option.some_ne_none i⟩
      invFun := fun j => j.1.get (Option.ne_none_iff_isSome.1 j.2)
      left_inv := fun _ => rfl
      right_inv := fun j => by
        obtain ⟨_ | j, hj⟩ := j
        · exact absurd rfl hj
        · rfl }
  have ha' : IsTranscendenceBasis k (fun j : {j : Option (Fin s) // j ≠ none} => b j) :=
    (isTranscendenceBasis_equiv' e0 rfl).mp hρ'B
  -- `k`-linearly independent elements of `K` have `k`-linearly independent `p`-th powers
  have : ExpChar k p := .prime hp.out
  have : CharP K p := .of_ringHom_of_ne_zero (algebraMap k K) p hp.out.ne_zero
  have H : ∀ S : Finset K,
      LinearIndepOn k _root_.id (S : Set K) → LinearIndepOn k (· ^ p) (S : Set K) := by
    intro S hS
    apply hS.map_of_injective_injective (frobeniusEquiv k p).symm (frobenius K p).toAddMonoidHom
    · intro r hr
      simpa using hr
    · intro m hm
      change m ^ p = 0 at hm
      exact (pow_eq_zero_iff hp.out.ne_zero).mp hm
    · intro r m
      change ((frobeniusEquiv k p).symm r • m) ^ p = r • m ^ p
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, frobeniusEquiv_symm_pow_p]
  -- the exchange of a separating transcendence basis
  obtain ⟨i, hT, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_adjoin_eq_top
      p hp.out H none hb ha'
  have hcard : Fintype.card {j : Option (Fin s) // ¬ j = i} = s := by
    simp [Fintype.card_subtype_compl]
  let e2 : {j : Option (Fin s) // j ≠ i} ≃ Fin s := Fintype.equivFinOfCardEq hcard
  let w : Fin s → κ := fun l => a (e2.symm l).1
  have hwK : IntermediateField.adjoin k (Set.range w) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact hmem _)
  -- `K` is separable over `k(w)`
  have hmap : (IntermediateField.adjoin k (b '' {i}ᶜ)).map K.val =
      IntermediateField.adjoin k (Set.range w) := by
    rw [IntermediateField.adjoin_map]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨e2 ⟨j, hj⟩, ?_⟩
      show a (e2.symm (e2 ⟨j, hj⟩)).1 = a j
      rw [Equiv.symm_apply_apply]
    · rintro ⟨l, rfl⟩
      exact ⟨b (e2.symm l).1, ⟨(e2.symm l).1, (e2.symm l).2, rfl⟩, rfl⟩
  have hKsep : ∀ y ∈ K, IsSeparable (IntermediateField.adjoin k (Set.range w)) y := by
    intro y hy
    let F₁ := IntermediateField.adjoin k (b '' {i}ᶜ)
    let e : F₁ ≃ₐ[k] IntermediateField.adjoin k (Set.range w) :=
      (IntermediateField.equivMap F₁ K.val).trans (IntermediateField.equivOfEq hmap)
    let : Algebra F₁ κ := ((algebraMap K κ).comp (algebraMap F₁ K)).toAlgebra
    let f : K →ₐ[F₁] κ := { algebraMap K κ with commutes' := fun _ => rfl }
    have h1 : IsSeparable F₁ y := by
      have hy' := Algebra.IsSeparable.isSeparable F₁ (⟨y, hy⟩ : K)
      unfold IsSeparable at hy' ⊢
      rw [← minpoly.algHom_eq f f.toRingHom.injective] at hy'
      exact hy'
    have he : (algebraMap (IntermediateField.adjoin k (Set.range w)) κ).comp
        (e.toRingEquiv : F₁ →+* IntermediateField.adjoin k (Set.range w)) =
        (RingEquiv.refl κ : κ →+* κ).comp (algebraMap F₁ κ) := by
      ext z
      rfl
    exact IsSeparable.of_equiv_equiv e.toRingEquiv (RingEquiv.refl κ) he h1
  refine ⟨w, fun l => ?_, ?_, hKsep t (hmem none), fun x hx => ?_⟩
  · show a (e2.symm l).1 ∈ Set.range ρ ∨ a (e2.symm l).1 = t
    cases (e2.symm l).1 with
    | none => exact Or.inr rfl
    | some j => exact Or.inl ⟨j, rfl⟩
  · exact (hT.1.comp e2.symm e2.symm.injective).map' (f := K.val) K.val.toRingHom.injective
  · have hρK : IntermediateField.adjoin k (Set.range ρ) ≤ K :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact hmem (some j))
    exact isSeparable_trans_of_le hwK hKsep (isSeparable_of_le_of_le hρK hx)

/-- **Lemma V, the residue exchange for a subfield.** Let `k` be perfect of characteristic `p`, let `ρ` be algebraically independent over `k`, let every element of a subfield `E` be separable over `k(ρ)`, and let `t` be algebraic over `E`. Then for some family `w` whose members are members of `ρ` or `t`, `w` is algebraically independent over `k` and every element of `k(E, t)` is separable over `k(w)`. -/
theorem exists_residueExchange_adjoin (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {s : ℕ} {ρ : Fin s → κ} (hρ : AlgebraicIndependent k ρ) (E : IntermediateField k κ)
    (hE : ∀ x ∈ E, IsSeparable (IntermediateField.adjoin k (Set.range ρ)) x) {t : κ}
    (ht : IsAlgebraic E t) :
    ∃ w : Fin s → κ, (∀ l, w l ∈ Set.range ρ ∨ w l = t) ∧ AlgebraicIndependent k w ∧
      ∀ x ∈ IntermediateField.adjoin k (insert t (E : Set κ)),
        IsSeparable (IntermediateField.adjoin k (Set.range w)) x := by
  let K₀ := IntermediateField.adjoin k (Set.range ρ)
  let S := algebraicClosure K₀ κ
  have hES : ∀ x ∈ E, x ∈ S := fun x hx =>
    mem_algebraicClosure_iff.mpr (hE x hx).isIntegral.isAlgebraic
  -- `t` is algebraic over `k(ρ)`
  have htK₀ : IsAlgebraic K₀ t := by
    let : Algebra E S := RingHom.toAlgebra
      { toFun := fun x => ⟨x.1, hES x.1 x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have : IsScalarTower E S κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact (IsAlgebraic.tower_top (L := S) ht).restrictScalars K₀
  obtain ⟨w, hwρ, hw, htw, hsep⟩ := exists_residueExchange p hρ htK₀
  refine ⟨w, hwρ, hw, fun x hx => ?_⟩
  have hle : IntermediateField.adjoin k (insert t (E : Set κ)) ≤
      (separableClosure (IntermediateField.adjoin k (Set.range w)) κ).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | hy)
    · exact mem_separableClosure_iff.mpr htw
    · exact mem_separableClosure_iff.mpr (hsep y (hE y hy))
  exact mem_separableClosure_iff.mp (hle hx)

end Singularity.Charts
