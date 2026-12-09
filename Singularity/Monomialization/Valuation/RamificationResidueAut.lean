/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.RamificationTheorem

/-!
# The Galois group modulo inertia is the automorphism group of the residue extension

This file proves Theorem 4.5.3(a) of Volume 10 of the handbook. Let `(K, v)` be a henselian field, `L / K` a finite Galois extension with group `G`, and `w` the extension of `v` to `L`, with inertia group `G^T`, ramification field `K^V`, residue field `κ_w` and image `κ_v` of the residue field of `K` in `κ_w`. Then `κ_w / κ_v` is normal and `σ ↦ (ā ↦ σ(a)‾)` induces an isomorphism `G / G^T ≅ Aut(κ_w / κ_v)`.

The decomposition group `G^Z` acts on `κ_w` by `κ_v`-automorphisms, and the kernel of the action is `G^T` by definition. The proof of the surjectivity and of the normality is by counting, following the proof of Theorem 4.5.3 (`Singularity.Monomialization.ramificationTheory`), which gives `(G : G^T) = [κ_{K^V} : κ_v]_s`, the number of `κ_v`-embeddings of `κ_{K^V}` into an algebraic closure `Ω` of `κ_w`.

* Since `κ_w / κ_{K^V}` is purely inseparable, two `κ_v`-embeddings of `κ_w` into `Ω` that agree on `κ_{K^V}` are equal. So restricting to `κ_{K^V}` embeds `Aut(κ_w / κ_v)` into the `κ_v`-embeddings of `κ_{K^V}` into `Ω`, and `|Aut(κ_w / κ_v)| ≤ (G : G^T)`.
* The image of `G` in `Aut(κ_w / κ_v)` has `(G : G^T)` elements, so it is everything, and the restriction is a bijection.
* So every `κ_v`-embedding of `κ_w` into `Ω` is an automorphism of `κ_w` followed by the inclusion, and `κ_w / κ_v` is normal.

## Main definitions

* `Singularity.Monomialization.residueAut`: the action of `G^Z` on `κ_w`, a homomorphism to `Aut(κ_w / κ_v)`.
* `Singularity.Monomialization.residueAutHom`: over a henselian field, the same as a homomorphism from `G`.
* `Singularity.Monomialization.inertiaQuotientEquiv`: Theorem 4.5.3(a), the isomorphism `G / G^T ≅ Aut(κ_w / κ_v)`.

## Main results

* `Singularity.Monomialization.ker_residueAut`: the kernel of the action of `G^Z` is `G^T`.
* `Singularity.Monomialization.index_inertiaGroup_eq_finSepDegree`: over a henselian field, `(G : G^T) = [κ_{K^V} : κ_v]_s`.
* `Singularity.Monomialization.residueAutHom_surjective`: Theorem 4.5.3(a), every `κ_v`-automorphism of `κ_w` comes from `G`.
* `Singularity.Monomialization.normal_residueField`: Theorem 4.5.3(a), `κ_w / κ_v` is normal.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorem 5.2.7.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section Action

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

variable (K W) in
/-- **The action of `G^Z` on `κ_w`.** An element `σ` of the decomposition group acts on the residue field by `ā ↦ σ(a)‾`, and fixes the image `κ_v` of the residue field of `K`. -/
noncomputable def residueAut :
    W.decompositionSubgroup K →* (ResidueField W ≃ₐ[residueImage K W] ResidueField W) where
  toFun σ :=
    { toFun := fun x => σ • x
      invFun := fun x => σ⁻¹ • x
      left_inv := fun x => inv_smul_smul σ x
      right_inv := fun x => smul_inv_smul σ x
      map_mul' := fun x y => smul_mul' σ x y
      map_add' := fun x y => smul_add σ x y
      commutes' := fun c => smul_eq_of_mem_residueImage σ c.2 }
  map_one' := AlgEquiv.ext fun x => one_smul (W.decompositionSubgroup K) x
  map_mul' σ τ := AlgEquiv.ext fun x => mul_smul σ τ x

theorem residueAut_apply (σ : W.decompositionSubgroup K) (x : ResidueField W) :
    residueAut K W σ x = σ • x :=
  rfl

/-- An element of `G^Z` acts trivially on `κ_w` if and only if it lies in `G^T`. -/
theorem mem_ker_residueAut_iff (σ : W.decompositionSubgroup K) :
    σ ∈ (residueAut K W).ker ↔ (σ : L ≃ₐ[K] L) ∈ inertiaGroup K W := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h => ⟨σ, MonoidHom.mem_ker.2 (RingEquiv.ext fun r => ?_), rfl⟩,
    fun h => AlgEquiv.ext fun x => smul_eq_of_mem_inertiaGroup h x⟩
  have h1 : σ • r = r := AlgEquiv.congr_fun h r
  exact h1

/-- **The kernel of the action of `G^Z` on `κ_w` is `G^T`.** -/
theorem ker_residueAut :
    (residueAut K W).ker = (inertiaGroup K W).subgroupOf (W.decompositionSubgroup K) := by
  ext σ
  rw [mem_ker_residueAut_iff, Subgroup.mem_subgroupOf]

variable [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [ExpChar (ResidueField W) p]

include p in
/-- Two `κ_v`-embeddings of `κ_w` into a field that agree on the image `κ_{K^V}` of the residue field of the ramification field are equal: for `x ∈ κ_w`, some `x ^ (p ^ n)` lies in `κ_{K^V}`, since `κ_w / κ_{K^V}` is purely inseparable. -/
theorem algHom_ext_of_eqOn_residueImage {Ω : Type*} [Field Ω] [Algebra (residueImage K W) Ω]
    {φ ψ : ResidueField W →ₐ[residueImage K W] Ω}
    (h : ∀ x ∈ residueImage (ramificationField K W) W, φ x = ψ x) : φ = ψ := by
  have := expChar_of_injective_ringHom φ.toRingHom.injective p
  have hpi := isPurelyInseparable_residueField_ramificationField (K := K) (W := W) p
  rw [isPurelyInseparable_iff_pow_mem _ p] at hpi
  ext r
  obtain ⟨n, y, hy⟩ := hpi r
  have h1 : φ r ^ p ^ n = ψ r ^ p ^ n := by
    rw [← map_pow, ← map_pow, ← hy]
    exact h _ y.2
  rw [← sub_eq_zero, ← pow_eq_zero_iff (pow_ne_zero n (expChar_pos Ω p).ne'),
    sub_pow_expChar_pow, h1, sub_self]

variable (K W) in
/-- The restriction of a `κ_v`-automorphism of `κ_w` to `κ_{K^V}`, as an embedding into an algebraic closure of `κ_w`. -/
noncomputable def residueAutRestrict
    (τ : ResidueField W ≃ₐ[residueImage K W] ResidueField W) :
    residueIntermediateField K W (ramificationField K W) →ₐ[residueImage K W]
      AlgebraicClosure (ResidueField W) :=
  ((IsScalarTower.toAlgHom _ (ResidueField W) _).comp τ.toAlgHom).comp
    (residueIntermediateField K W _).val

include p in
/-- A `κ_v`-automorphism of `κ_w` is determined by its restriction to `κ_{K^V}`. -/
theorem residueAutRestrict_injective : Function.Injective (residueAutRestrict K W) := by
  intro τ τ' h
  have h2 : (IsScalarTower.toAlgHom (residueImage K W) (ResidueField W)
      (AlgebraicClosure (ResidueField W))).comp τ.toAlgHom =
      (IsScalarTower.toAlgHom _ _ _).comp τ'.toAlgHom :=
    algHom_ext_of_eqOn_residueImage p fun x hx => AlgHom.congr_fun h ⟨x, hx⟩
  ext x
  exact (algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W))).injective
    (AlgHom.congr_fun h2 x)

end Action

section Henselian

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- **Theorem 4.5.3, `(G : G^T) = [κ_{K^V} : κ_v]_s`, over a henselian field.** This is one of the equalities in the proof of `Singularity.Monomialization.ramificationTheory`: in `[K^V : K] = (G : G^T) (G^T : G^V) ≤ [κ_{K^V} : κ_v]_s e(v' / v) ≤ f(v' / v) e(v' / v) ≤ [K^V : K]` all are equalities. -/
theorem index_inertiaGroup_eq_finSepDegree (hV : IsHenselian V) (hW : IsExtension V W) (p : ℕ)
    [ExpChar (ResidueField W) p] :
    (inertiaGroup K W).index =
      Field.finSepDegree (residueImage K W)
        (residueIntermediateField K W (ramificationField K W)) := by
  have hdeg : Module.finrank K (ramificationField K W) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) * (inertiaGroup K W).index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, ramificationField,
      IntermediateField.fixingSubgroup_fixedField,
      Subgroup.relIndex_mul_index (ramificationGroup_le_inertiaGroup K W)]
  set F := ramificationField K W
  set W' := W.comap (algebraMap F L)
  have h1 := relIndex_ramificationGroup_le_ramificationIndex (K := K) (W := W) p
  have h2 := index_inertiaGroup_le_finSepDegree hV hW p
  have h3 := finSepDegree_le_inertiaDegree (W := W) F
  have h4 := ramificationIndex_mul_inertiaDegree_le_finrank K W'
  have he := ramificationIndex_pos K W'
  set r := (ramificationGroup K W).relIndex (inertiaGroup K W)
  set t := (inertiaGroup K W).index
  set s := Field.finSepDegree (residueImage K W) (residueIntermediateField K W F)
  set e := ramificationIndex K W'
  set f := inertiaDegree K W'
  have hc : r * t ≤ e * t := Nat.mul_le_mul_right t h1
  have hd : e * t ≤ e * s := Nat.mul_le_mul_left e h2
  have hd' : e * s ≤ e * f := Nat.mul_le_mul_left e h3
  have hef : e * f = r * t := le_antisymm (h4.trans hdeg.le) (hc.trans (hd.trans hd'))
  exact Nat.eq_of_mul_eq_mul_left he (le_antisymm hd (hd'.trans (hef.le.trans hc)))

omit [FiniteDimensional K L] in
/-- Over a henselian field, every element of `G` lies in the decomposition group `G^Z`. -/
theorem mem_decompositionSubgroup_of_isHenselian (hV : IsHenselian V) (hW : IsExtension V W)
    (σ : L ≃ₐ[K] L) : σ ∈ W.decompositionSubgroup K := by
  rw [decompositionSubgroup_eq_top hV hW]
  exact Subgroup.mem_top σ

omit [FiniteDimensional K L] in
/-- Over a henselian field, the image of `G^Z = G` in `Aut(κ_w / κ_v)` has `(G : G^T)` elements. -/
theorem natCard_range_residueAut (hV : IsHenselian V) (hW : IsExtension V W) :
    Nat.card (Set.range (residueAut K W)) = (inertiaGroup K W).index := by
  rw [← MonoidHom.coe_range]
  change Nat.card (residueAut K W).range = _
  rw [← Subgroup.index_ker, ker_residueAut]
  show (inertiaGroup K W).relIndex _ = _
  rw [decompositionSubgroup_eq_top hV hW]
  exact Subgroup.relIndex_top_right _

variable (hV : IsHenselian V) (hW : IsExtension V W)

/-- **The action of `G` on `κ_w`**, over a henselian field, where `G^Z = G`: the homomorphism `G → Aut(κ_w / κ_v)` sending `σ` to `ā ↦ σ(a)‾`. -/
noncomputable def residueAutHom :
    (L ≃ₐ[K] L) →* (ResidueField W ≃ₐ[residueImage K W] ResidueField W) where
  toFun σ := residueAut K W ⟨σ, mem_decompositionSubgroup_of_isHenselian hV hW σ⟩
  map_one' := (residueAut K W).map_one
  map_mul' σ τ := (residueAut K W).map_mul ⟨σ, mem_decompositionSubgroup_of_isHenselian hV hW σ⟩
    ⟨τ, mem_decompositionSubgroup_of_isHenselian hV hW τ⟩

omit [FiniteDimensional K L] in
/-- The kernel of the action of `G` on `κ_w` is `G^T`. -/
theorem ker_residueAutHom : (residueAutHom hV hW).ker = inertiaGroup K W := by
  ext σ
  exact mem_ker_residueAut_iff ⟨σ, mem_decompositionSubgroup_of_isHenselian hV hW σ⟩

variable (p : ℕ) [ExpChar (ResidueField W) p]
include hV hW p

/-- Over a henselian field, `Aut(κ_w / κ_v)` is finite with at most `(G : G^T)` elements: it embeds into the `κ_v`-embeddings of `κ_{K^V}` into an algebraic closure of `κ_w`, and there are `[κ_{K^V} : κ_v]_s = (G : G^T)` of these. -/
theorem finite_and_natCard_residueAut_le :
    Finite (ResidueField W ≃ₐ[residueImage K W] ResidueField W) ∧
      Nat.card (ResidueField W ≃ₐ[residueImage K W] ResidueField W) ≤
        (inertiaGroup K W).index := by
  have := finiteDimensional_residueIntermediateField K W (ramificationField K W)
  rw [index_inertiaGroup_eq_finSepDegree hV hW p,
    Field.finSepDegree_eq_of_isAlgClosed _ _ (AlgebraicClosure (ResidueField W))]
  exact ⟨Finite.of_injective _ (residueAutRestrict_injective p),
    Nat.card_le_card_of_injective _ (residueAutRestrict_injective p)⟩

/-- **Theorem 4.5.3(a), surjectivity, for `G^Z`.** Over a henselian field, every `κ_v`-automorphism of `κ_w` is induced by an element of `G^Z = G`. -/
theorem residueAut_surjective : Function.Surjective (residueAut K W) := by
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_residueAut_le hV hW p
  refine Set.range_eq_univ.1 (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_)
  rw [Set.ncard_univ, ← Nat.card_coe_set_eq, natCard_range_residueAut hV hW]
  exact hcard

/-- **Theorem 4.5.3(a): `κ_w / κ_v` is normal.** Over a henselian field, the restriction from `Aut(κ_w / κ_v)` to the `κ_v`-embeddings of `κ_{K^V}` into an algebraic closure `Ω` of `κ_w` is a bijection, so every `κ_v`-embedding of `κ_w` into `Ω` is an automorphism of `κ_w` followed by the inclusion. -/
theorem normal_residueField : Normal (residueImage K W) (ResidueField W) := by
  set k₀ := residueImage K W
  set Ω := AlgebraicClosure (ResidueField W)
  set ι := IsScalarTower.toAlgHom k₀ (ResidueField W) Ω
  set E := residueIntermediateField K W (ramificationField K W)
  have := finiteDimensional_residueIntermediateField K W (ramificationField K W)
  have : FiniteDimensional k₀ (ResidueField W) :=
    Module.finite_of_finrank_pos (inertiaDegree_pos K W)
  have : Algebra.IsAlgebraic k₀ Ω := Algebra.IsAlgebraic.trans k₀ (ResidueField W) Ω
  have : IsAlgClosure k₀ Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨hfin, -⟩ := finite_and_natCard_residueAut_le hV hW p
  have hsurj : Function.Surjective (residueAutRestrict K W) := by
    refine ((residueAutRestrict_injective p).bijective_of_nat_card_le ?_).2
    rw [← Field.finSepDegree_eq_of_isAlgClosed k₀ E Ω, ← index_inertiaGroup_eq_finSepDegree hV hW p,
      ← natCard_range_residueAut hV hW]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have key : ∀ φ : ResidueField W →ₐ[k₀] Ω,
      ∃ τ : ResidueField W ≃ₐ[k₀] ResidueField W, φ = ι.comp τ.toAlgHom := fun φ => by
    obtain ⟨τ, hτ⟩ := hsurj (φ.comp E.val)
    exact ⟨τ, algHom_ext_of_eqOn_residueImage p fun x hx => (AlgHom.congr_fun hτ ⟨x, hx⟩).symm⟩
  let e : ResidueField W ≃ₐ[k₀] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have hn : Normal k₀ ι.fieldRange := by
    rw [IntermediateField.normal_iff_forall_fieldRange_le]
    intro σ y hy
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    obtain ⟨τ, hτ⟩ := key (σ.comp e.toAlgHom)
    obtain ⟨x, rfl⟩ := e.surjective z
    exact AlgHom.mem_fieldRange.2 ⟨τ x, (AlgHom.congr_fun hτ x).symm⟩
  exact Normal.of_algEquiv e.symm

/-- **Theorem 4.5.3(a), surjectivity.** Over a henselian field, every `κ_v`-automorphism of `κ_w` is induced by an element of `G`. -/
theorem residueAutHom_surjective : Function.Surjective (residueAutHom hV hW) := fun τ => by
  obtain ⟨σ, rfl⟩ := residueAut_surjective hV hW p τ
  exact ⟨σ.1, rfl⟩

/-- **Theorem 4.5.3(a), the isomorphism `G / G^T ≅ Aut(κ_w / κ_v)`** ([EP, Theorem 5.2.7]). Over a henselian field and for `L / K` finite Galois, `σ ↦ (ā ↦ σ(a)‾)` induces an isomorphism from `G / G^T` onto the group of `κ_v`-automorphisms of `κ_w`. The subgroup `G^T` is normal by `Singularity.Monomialization.inertiaGroup_normal_of_isHenselian`. -/
noncomputable def inertiaQuotientEquiv [(inertiaGroup K W).Normal] :
    (L ≃ₐ[K] L) ⧸ inertiaGroup K W ≃* (ResidueField W ≃ₐ[residueImage K W] ResidueField W) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_residueAutHom hV hW).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (residueAutHom_surjective hV hW p))

theorem inertiaQuotientEquiv_mk [(inertiaGroup K W).Normal] (σ : L ≃ₐ[K] L) (x : ResidueField W) :
    inertiaQuotientEquiv hV hW p (σ : (L ≃ₐ[K] L) ⧸ inertiaGroup K W) x =
      (⟨σ, mem_decompositionSubgroup_of_isHenselian hV hW σ⟩ : W.decompositionSubgroup K) • x :=
  rfl

end Henselian

end Singularity.Monomialization
