/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Singularity.Valuation.Chevalley
import Singularity.Valuation.Extension.DecompositionFieldImmediate
import Singularity.Valuation.T1Henselization

/-!
# The henselization is immediate

Volume 3, Section 3.4 of the handbook (Definition 3.4.9) defines the henselization of a valued field as a decomposition field, and Volume 5, Lemma 1.3.3 ([CP19, Lemma 4.3]) uses it. Let `Ω` be a separably closed field, let `F` be a field with an `F`-algebra structure on `Ω`, let `W` be a valuation subring of `Ω`, let `S` be the separable closure of `F` in `Ω`, and let `H = Singularity.henselizationOver W` be the fixed field of the decomposition group `D` of `W ∩ S` in `Gal(S/F)`. This file proves three facts.

(a) `H` is immediate over `F`: each element of `H` has the value of an element of `F` (`e = 1`), and each element of `H ∩ W` is congruent modulo the maximal ideal of `W` to an element of `F ∩ W` (`f = 1`). For a finite Galois extension `L/F` the facts hold for the decomposition field of `W ∩ L` by `Singularity.DecompositionFieldImmediate`. Let `x ∈ H`, and let `M ⊆ S` be a finite Galois extension of `F` that contains `x`. Then `x` is in the decomposition field of `W ∩ M`, because each element of the decomposition group of `W ∩ M` lifts to an element of `D`. The lift uses `AlgEquiv.liftNormal` and the transitivity of `Gal(S/M)` on the extensions of `W ∩ M` to `S`. This transitivity follows from the finite case by the compactness of `Gal(S/M)` in the Krull topology.

(b) For a finite Galois extension `L/F` inside `Ω`, the decomposition field of `W ∩ L` is `H ∩ L`. This is the restriction argument of (a) in both directions.

(c) If the valuation ring `W ∩ F` is henselian, then each algebraic extension `K/F` inside `Ω` has exactly one valuation ring over `W ∩ F`, namely `W ∩ K`. Let `V` be a valuation ring of `K` over `W ∩ F`, and let `W'` be an extension of `V` to `Ω` (the theorem of Chevalley). Let `x` be separable over `F`. The conjugates of `x` over the henselian field `F` have the value of `x` for `W` and for `W'`, so the constant coefficient `c₀` of the minimal polynomial of `x` has `w(c₀) = w(x)^n` and `w'(c₀) = w'(x)^n`. As `w` and `w'` agree on `F`, `x ∈ W ↔ x ∈ W'`. For an arbitrary `x ∈ K`, a power `x^(q^n)` with `q` the exponential characteristic is separable over `F`.

In the handbook, (a) and (b) are parts 2 and 1 of Theorem 3.4.11 of Volume 3, Section 3.4, with Theorem 3.4.4 for each degree and Proposition 3.4.5 as steps, and (c) is Theorem 3.4.12.

## Main results

* `Singularity.exists_algEquiv_apply_mem_iff_of_comap_eq`: in a Galois extension `S/F` of arbitrary degree, the Galois group acts transitively on the valuation subrings of `S` with a given intersection with `F`.
* `Singularity.algebraMap_mem_fixedField_decompositionSubgroup_iff`: for a normal intermediate extension `M`, an element of `M` is in the decomposition field of `W ∩ S` if and only if it is in the decomposition field of `W ∩ M`.
* `Singularity.exists_valuation_algebraMap_eq_of_mem_henselizationOver`: each element of the henselization has the value of an element of `F` (`e = 1`).
* `Singularity.exists_valuation_sub_lt_one_of_mem_henselizationOver`: the residue field of the henselization is the residue field of `W ∩ F` (`f = 1`).
* `Singularity.mem_henselizationOver_iff` and `Singularity.henselizationOver_inf_eq`: for a finite Galois extension `L/F` inside `Ω`, the decomposition field of `W ∩ L` is `H ∩ L`.
* `Singularity.valuation_algebraMap_coeff_zero_eq_pow`: over a henselian field, the norm of a separable element `x` of degree `n` has the value `w(x)^n`.
* `Singularity.eq_comap_of_henselianLocalRing` and `Singularity.existsUnique_comap_eq_of_henselianLocalRing`: over a henselian field, an algebraic extension inside `Ω` has exactly one valuation ring over the valuation ring of `F`.

## What is not proved

* The degree formula `[L : F^Z] = e f d` with the defect `d` for the decomposition field `F^Z` of a finite Galois extension `L/F` is not proved. The later steps B3.4 and B4 of the milestone use it.
* The value group and the residue field of `H` are compared with those of `F` element by element. The file does not build the isomorphisms of value groups and residue fields as bundled maps.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [EP05] A. J. Engler and A. Prestel, *Valued Fields*, Springer (2005), Sections 5.1 and 5.2.
* [ZS2] O. Zariski and P. Samuel, *Commutative Algebra*, Volume II, Chapter VI, Section 12.
-/

open IntermediateField Polynomial
open scoped Pointwise

namespace Singularity

section Comap

variable {K L : Type*} [Field K] [Field L]

/-- Two elements of `K` have the same value for the restriction of `W` along `f` if and only if their images have the same value for `W`. -/
theorem valuation_comap_eq_iff (W : ValuationSubring L) (f : K →+* L) (a b : K) :
    (W.comap f).valuation a = (W.comap f).valuation b ↔
      W.valuation (f a) = W.valuation (f b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [map_zero, Valuation.zero_iff, map_eq_zero_iff f f.injective]
  · have hb1 : (W.comap f).valuation b ≠ 0 := ((W.comap f).valuation.ne_zero_iff).2 hb
    have hb2 : W.valuation (f b) ≠ 0 :=
      (W.valuation.ne_zero_iff).2 ((map_ne_zero f).2 hb)
    have h1 := valuation_comap_eq_one_iff W f (a / b)
    simp only [map_div₀] at h1
    rwa [div_eq_one_iff_eq hb1, div_eq_one_iff_eq hb2] at h1

/-- A positive power of `x` is in a valuation subring if and only if `x` is. -/
theorem pow_mem_valuationSubring_iff (W : ValuationSubring L) {n : ℕ} (hn : n ≠ 0) (x : L) :
    x ^ n ∈ W ↔ x ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff hn]

end Comap

section Krull

variable {F S : Type*} [Field F] [Field S] [Algebra F S]

/-- In the Krull topology, the set of automorphisms `τ` such that `τ y` has a given property is open. -/
theorem isOpen_setOf_apply [Algebra.IsIntegral F S] (y : S) (P : S → Prop) :
    IsOpen {τ : S ≃ₐ[F] S | P (τ y)} := by
  rw [isOpen_iff_forall_mem_open]
  intro τ hτ
  refine ⟨(fun ρ => τ⁻¹ * ρ) ⁻¹' (MulAction.stabilizer (S ≃ₐ[F] S) y : Set (S ≃ₐ[F] S)),
    fun ρ hρ => ?_,
    (stabilizer_isOpen_of_isIntegral y).preimage (continuous_const.mul continuous_id), ?_⟩
  · have h1 : (τ⁻¹ * ρ) • y = y := MulAction.mem_stabilizer_iff.1 hρ
    rw [mul_smul, inv_smul_eq_iff, AlgEquiv.smul_def, AlgEquiv.smul_def] at h1
    change P (ρ y)
    rw [h1]
    exact hτ
  · change τ⁻¹ * τ ∈ MulAction.stabilizer (S ≃ₐ[F] S) y
    rw [inv_mul_cancel]
    exact one_mem _

/-- **Transitivity on a finite Galois subextension.** Let `S/F` be normal, let `L ⊆ S` be a finite Galois extension of `F`, and let `W₁, W₂` be valuation subrings of `S` with the same intersection with `F`. Then there is an `F`-automorphism `τ` of `S` with `τ y ∈ W₂ ↔ y ∈ W₁` for each `y ∈ L`. -/
theorem exists_algEquiv_forall_mem_apply_mem_iff [Normal F S] (L : IntermediateField F S)
    [FiniteDimensional F L] [IsGalois F L] {W₁ W₂ : ValuationSubring S}
    (h : W₁.comap (algebraMap F S) = W₂.comap (algebraMap F S)) :
    ∃ τ : S ≃ₐ[F] S, ∀ y ∈ L, τ y ∈ W₂ ↔ y ∈ W₁ := by
  have hU : (W₂.comap (algebraMap L S)).comap
      (algebraMap (fixedField (⊤ : Subgroup (L ≃ₐ[F] L))) L) =
      (W₁.comap (algebraMap L S)).comap
        (algebraMap (fixedField (⊤ : Subgroup (L ≃ₐ[F] L))) L) := by
    ext z
    have hz : (z : L) ∈ (⊥ : IntermediateField F L) :=
      (IsGalois.mem_bot_iff_fixed (z : L)).2 fun f =>
        (mem_fixedField_iff _ _).1 z.2 f (Subgroup.mem_top f)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hz
    have e : ∀ W : ValuationSubring S, z ∈ (W.comap (algebraMap L S)).comap
        (algebraMap (fixedField (⊤ : Subgroup (L ≃ₐ[F] L))) L) ↔
          c ∈ W.comap (algebraMap F S) := by
      intro W
      change algebraMap L S (z : L) ∈ W ↔ algebraMap F S c ∈ W
      rw [IsScalarTower.algebraMap_apply F L S c, hc]
    rw [e, e, h]
  obtain ⟨σ, -, hσ⟩ := exists_mem_smul_eq_of_comap_fixedField_eq (⊤ : Subgroup (L ≃ₐ[F] L)) hU
  refine ⟨σ.liftNormal S, fun y hy => ?_⟩
  have h1 : σ ⟨y, hy⟩ ∈ W₂.comap (algebraMap L S) ↔
      (⟨y, hy⟩ : L) ∈ W₁.comap (algebraMap L S) := by
    rw [← hσ, ← AlgEquiv.smul_def, ValuationSubring.smul_mem_pointwise_smul_iff]
  have h2 : σ.liftNormal S y = algebraMap L S (σ ⟨y, hy⟩) :=
    AlgEquiv.liftNormal_commutes σ S ⟨y, hy⟩
  rw [h2]
  exact h1

/-- **Transitivity in a Galois extension of arbitrary degree.** Let `S/F` be Galois and let `W₁, W₂` be valuation subrings of `S` with the same intersection with `F`. Then `τ W₁ = W₂` for an element `τ` of `Gal(S/F)`: `τ y ∈ W₂ ↔ y ∈ W₁` for each `y`. The proof uses the finite case and the compactness of `Gal(S/F)`. -/
theorem exists_algEquiv_apply_mem_iff_of_comap_eq [IsGalois F S] {W₁ W₂ : ValuationSubring S}
    (h : W₁.comap (algebraMap F S) = W₂.comap (algebraMap F S)) :
    ∃ τ : S ≃ₐ[F] S, ∀ y, τ y ∈ W₂ ↔ y ∈ W₁ := by
  classical
  have hclosed : ∀ y : S, IsClosed {τ : S ≃ₐ[F] S | τ y ∈ W₂ ↔ y ∈ W₁} := by
    intro y
    rw [← isOpen_compl_iff, Set.compl_setOf]
    exact isOpen_setOf_apply y fun z => ¬(z ∈ W₂ ↔ y ∈ W₁)
  have hfin : ∀ u : Finset S,
      (Set.univ ∩ ⋂ y ∈ u, {τ : S ≃ₐ[F] S | τ y ∈ W₂ ↔ y ∈ W₁}).Nonempty := by
    intro u
    haveI : Finite (u : Set S) := u.finite_toSet.to_subtype
    obtain ⟨τ, hτ⟩ := exists_algEquiv_forall_mem_apply_mem_iff
      (FiniteGaloisIntermediateField.adjoin F (u : Set S)).toIntermediateField h
    refine ⟨τ, Set.mem_univ _, Set.mem_iInter₂.2 fun y hy => hτ y ?_⟩
    exact FiniteGaloisIntermediateField.subset_adjoin F (u : Set S) (Finset.mem_coe.2 hy)
  obtain ⟨τ, -, hτ⟩ := isCompact_univ.inter_iInter_nonempty
    (fun y : S => {τ : S ≃ₐ[F] S | τ y ∈ W₂ ↔ y ∈ W₁}) hclosed hfin
  exact ⟨τ, fun y => Set.mem_iInter.1 hτ y⟩

end Krull

section Lift

variable {F M S : Type*} [Field F] [Field M] [Field S] [Algebra F M] [Algebra F S] [Algebra M S]
  [IsScalarTower F M S] [IsGalois F S]

/-- **Lifting decomposition groups.** Let `S/F` be Galois, let `M` be an intermediate field and let `V` be a valuation subring of `S`. Each `F`-automorphism `σ` of `M` in the decomposition group of `V ∩ M` is the restriction of an element `τ` of the decomposition group of `V`. -/
theorem exists_mem_decompositionSubgroup_algebraMap_eq (V : ValuationSubring S)
    {σ : M ≃ₐ[F] M} (hσ : σ ∈ (V.comap (algebraMap M S)).decompositionSubgroup F) :
    ∃ τ ∈ V.decompositionSubgroup F, ∀ m, τ (algebraMap M S m) = algebraMap M S (σ m) := by
  have : IsGalois M S := IsGalois.tower_top_of_isGalois F M S
  have hcomap : (σ.liftNormal S • V).comap (algebraMap M S) = V.comap (algebraMap M S) := by
    ext m
    obtain ⟨m', rfl⟩ := σ.surjective m
    rw [apply_mem_iff_of_mem_decompositionSubgroup hσ m', ValuationSubring.mem_comap,
      ValuationSubring.mem_comap, ← AlgEquiv.liftNormal_commutes σ S, ← AlgEquiv.smul_def,
      ValuationSubring.smul_mem_pointwise_smul_iff]
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_apply_mem_iff_of_comap_eq hcomap
  refine ⟨ρ.restrictScalars F * σ.liftNormal S,
    (mem_decompositionSubgroup_iff V _).2 fun y => ?_, fun m => ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, hρ, ← AlgEquiv.smul_def,
      ValuationSubring.smul_mem_pointwise_smul_iff]
  · rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.liftNormal_commutes,
      AlgEquiv.commutes]

/-- **Decomposition fields and restriction.** Let `S/F` be Galois, let `M` be an intermediate field that is normal over `F`, and let `V` be a valuation subring of `S`. An element `m` of `M` is in the decomposition field of `V` if and only if it is in the decomposition field of `V ∩ M`. -/
theorem algebraMap_mem_fixedField_decompositionSubgroup_iff [Normal F M] (V : ValuationSubring S)
    (m : M) : algebraMap M S m ∈ fixedField (V.decompositionSubgroup F) ↔
      m ∈ fixedField ((V.comap (algebraMap M S)).decompositionSubgroup F) := by
  constructor
  · intro h
    rw [mem_fixedField_iff]
    intro σ hσ
    obtain ⟨τ, hτ, hτm⟩ := exists_mem_decompositionSubgroup_algebraMap_eq V hσ
    have h1 := (mem_fixedField_iff _ _).1 h τ hτ
    rw [hτm] at h1
    exact (algebraMap M S).injective h1
  · intro h
    rw [mem_fixedField_iff]
    intro τ hτ
    have hres : τ.restrictNormal M ∈ (V.comap (algebraMap M S)).decompositionSubgroup F := by
      rw [mem_decompositionSubgroup_iff]
      intro m'
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
        AlgEquiv.restrictNormal_commutes]
      exact apply_mem_iff_of_mem_decompositionSubgroup hτ _
    have h1 := (mem_fixedField_iff _ _).1 h _ hres
    have h2 := AlgEquiv.restrictNormal_commutes τ M m
    rw [h1] at h2
    exact h2.symm

end Lift

section Immediate

variable {F S : Type*} [Field F] [Field S] [Algebra F S] [IsGalois F S]

/-- **The value group of the decomposition field** (`e = 1`, infinite case). Let `S/F` be Galois and let `V` be a valuation subring of `S`. Each element of the fixed field of the decomposition group of `V` has the value of an element of `F`. -/
theorem exists_valuation_algebraMap_eq_of_mem_fixedField_decompositionSubgroup
    {V : ValuationSubring S} {y : S} (hy : y ∈ fixedField (V.decompositionSubgroup F)) :
    ∃ c : F, V.valuation (algebraMap F S c) = V.valuation y := by
  obtain ⟨M, hM⟩ : ∃ M : FiniteGaloisIntermediateField F S, y ∈ M.toIntermediateField :=
    ⟨FiniteGaloisIntermediateField.adjoin F ({y} : Set S),
      FiniteGaloisIntermediateField.subset_adjoin F ({y} : Set S) (Set.mem_singleton y)⟩
  have hyD := (algebraMap_mem_fixedField_decompositionSubgroup_iff
    (M := M.toIntermediateField) V ⟨y, hM⟩).1 hy
  obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_decompositionField hyD
  refine ⟨c, ?_⟩
  rw [valuation_comap_eq_iff, ← IsScalarTower.algebraMap_apply] at hc
  exact hc

/-- **The residue field of the decomposition field** (`f = 1`, infinite case). Let `S/F` be Galois and let `V` be a valuation subring of `S`. Each element of `V` in the fixed field of the decomposition group of `V` is congruent modulo the maximal ideal of `V` to an element of `V ∩ F`. -/
theorem exists_valuation_sub_lt_one_of_mem_fixedField_decompositionSubgroup
    {V : ValuationSubring S} {y : S} (hy : y ∈ fixedField (V.decompositionSubgroup F))
    (hyV : y ∈ V) : ∃ c : F, algebraMap F S c ∈ V ∧ V.valuation (y - algebraMap F S c) < 1 := by
  obtain ⟨M, hM⟩ : ∃ M : FiniteGaloisIntermediateField F S, y ∈ M.toIntermediateField :=
    ⟨FiniteGaloisIntermediateField.adjoin F ({y} : Set S),
      FiniteGaloisIntermediateField.subset_adjoin F ({y} : Set S) (Set.mem_singleton y)⟩
  have hyD := (algebraMap_mem_fixedField_decompositionSubgroup_iff
    (M := M.toIntermediateField) V ⟨y, hM⟩).1 hy
  have hyV' : (⟨y, hM⟩ : M.toIntermediateField) ∈ V.comap (algebraMap M.toIntermediateField S) :=
    hyV
  obtain ⟨c, hcV, hc⟩ := exists_valuation_sub_lt_one_of_mem_decompositionField hyD hyV'
  refine ⟨c, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at hcV
    exact hcV
  · rw [valuation_comap_lt_one_iff, map_sub, ← IsScalarTower.algebraMap_apply] at hc
    exact hc

end Immediate

section Henselization

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsSepClosed Ω]

/-- **The henselization has the value group of the base** (`e = 1`). Let `Ω` be separably closed and let `W` be a valuation subring of `Ω`. Each element of `Singularity.henselizationOver W` has the value of an element of `F`. -/
theorem exists_valuation_algebraMap_eq_of_mem_henselizationOver (W : ValuationSubring Ω)
    {x : Ω} (hx : x ∈ henselizationOver (F := F) W) :
    ∃ c : F, W.valuation (algebraMap F Ω c) = W.valuation x := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_fixedField_decompositionSubgroup
    (F := F) (V := W.comap (algebraMap (separableClosure F Ω) Ω)) hy
  refine ⟨c, ?_⟩
  rw [valuation_comap_eq_iff, ← IsScalarTower.algebraMap_apply] at hc
  exact hc

/-- **The henselization has the residue field of the base** (`f = 1`). Let `Ω` be separably closed and let `W` be a valuation subring of `Ω`. Each element of `W ∩ Singularity.henselizationOver W` is congruent modulo the maximal ideal of `W` to an element of `W ∩ F`. -/
theorem exists_valuation_sub_lt_one_of_mem_henselizationOver (W : ValuationSubring Ω) {x : Ω}
    (hx : x ∈ henselizationOver (F := F) W) (hxW : x ∈ W) :
    ∃ c : F, algebraMap F Ω c ∈ W ∧ W.valuation (x - algebraMap F Ω c) < 1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨c, hcV, hc⟩ := exists_valuation_sub_lt_one_of_mem_fixedField_decompositionSubgroup
    (F := F) (V := W.comap (algebraMap (separableClosure F Ω) Ω)) hy hxW
  refine ⟨c, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at hcV
    exact hcV
  · rw [valuation_comap_lt_one_iff, map_sub, ← IsScalarTower.algebraMap_apply] at hc
    exact hc

/-- **The decomposition field is the trace of the henselization.** Let `Ω` be separably closed, let `W` be a valuation subring of `Ω` and let `L ⊆ Ω` be a Galois extension of `F`. An element `y` of `L` is in `Singularity.henselizationOver W` if and only if it is in the decomposition field of `W ∩ L`. -/
theorem mem_henselizationOver_iff (W : ValuationSubring Ω) (L : IntermediateField F Ω)
    [IsGalois F L] (y : L) : (y : Ω) ∈ henselizationOver (F := F) W ↔
      y ∈ fixedField ((W.comap (algebraMap L Ω)).decompositionSubgroup F) := by
  have hLS : L ≤ separableClosure F Ω := le_separableClosure F Ω L
  letI : Algebra L (separableClosure F Ω) := (inclusion hLS).toRingHom.toAlgebra
  haveI : IsScalarTower L (separableClosure F Ω) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F L (separableClosure F Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcomap : (W.comap (algebraMap (separableClosure F Ω) Ω)).comap
      (algebraMap L (separableClosure F Ω)) = W.comap (algebraMap L Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [← hcomap, ← algebraMap_mem_fixedField_decompositionSubgroup_iff
    (W.comap (algebraMap (separableClosure F Ω) Ω)) y]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hz' : z = algebraMap L (separableClosure F Ω) y := Subtype.ext hzy
    rw [← hz']
    exact hz
  · intro h
    exact ⟨algebraMap L (separableClosure F Ω) y, h, rfl⟩

/-- **The decomposition field as an intersection.** Let `Ω` be separably closed, let `W` be a valuation subring of `Ω` and let `L ⊆ Ω` be a Galois extension of `F`. The image in `Ω` of the decomposition field of `W ∩ L` is `L ∩ Singularity.henselizationOver W`. -/
theorem henselizationOver_inf_eq (W : ValuationSubring Ω) (L : IntermediateField F Ω)
    [IsGalois F L] : henselizationOver (F := F) W ⊓ L =
      (fixedField ((W.comap (algebraMap L Ω)).decompositionSubgroup F)).map L.val := by
  ext x
  rw [IntermediateField.mem_inf, IntermediateField.mem_map]
  constructor
  · rintro ⟨hxH, hxL⟩
    exact ⟨⟨x, hxL⟩, (mem_henselizationOver_iff W L ⟨x, hxL⟩).1 hxH, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(mem_henselizationOver_iff W L y).2 hy, y.2⟩

end Henselization

section Henselian

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsSepClosed Ω]

/-- **The norm over a henselian field.** Let `Ω` be separably closed, let `W` be a valuation subring of `Ω` such that `W ∩ F` is henselian, and let `x ∈ Ω` be separable over `F` of degree `n`. Then the constant coefficient `c₀` of the minimal polynomial of `x` has `w(c₀) = w(x)^n`. -/
theorem valuation_algebraMap_coeff_zero_eq_pow (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))] {x : Ω} (hx : IsSeparable F x) :
    W.valuation (algebraMap F Ω ((minpoly F x).coeff 0)) =
      W.valuation x ^ (minpoly F x).natDegree := by
  classical
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap F Ω)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  have hsp : ((minpoly F x).map (algebraMap F Ω)).Splits := IsSepClosed.splits_codomain _ hx
  have hroots : ∀ r ∈ ((minpoly F x).map (algebraMap F Ω)).roots,
      W.valuation r = W.valuation x := by
    intro r hr
    have hr0 : aeval r (minpoly F x) = 0 :=
      (mem_aroots'.1 (show r ∈ (minpoly F x).aroots Ω from hr)).2
    have h1 := valuation_aeval_eq_of_isConjRoot W.valuation hx hsp
      (isConjRoot_of_aeval_eq_zero hx.isIntegral hr0) X
    rwa [aeval_X, aeval_X] at h1
  have hcard : (minpoly F x).natDegree = ((minpoly F x).map (algebraMap F Ω)).roots.card := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hc := hsp.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hx.isIntegral).map _)
  rw [coeff_map] at hc
  have hrep : Multiset.map W.valuation ((minpoly F x).map (algebraMap F Ω)).roots =
      Multiset.replicate (minpoly F x).natDegree (W.valuation x) := by
    rw [hcard, ← Multiset.card_map W.valuation]
    refine Multiset.eq_replicate_card.2 fun b hb => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb
    exact hroots r hr
  rw [hc, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod,
    hrep, Multiset.prod_replicate]

/-- Over a henselian field, a separable element `x` is in `W` if and only if the constant coefficient of its minimal polynomial is. -/
theorem mem_iff_coeff_zero_mem (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))] {x : Ω} (hx : IsSeparable F x) :
    x ∈ W ↔ (minpoly F x).coeff 0 ∈ W.comap (algebraMap F Ω) := by
  rw [ValuationSubring.mem_comap, ← W.valuation_le_one_iff, ← W.valuation_le_one_iff,
    valuation_algebraMap_coeff_zero_eq_pow W hx,
    pow_le_one_iff (minpoly.natDegree_pos hx.isIntegral).ne']

/-- Let `W ∩ F` be henselian and let `W'` be a valuation subring of `Ω` with `W' ∩ F = W ∩ F`. Then `W` and `W'` contain the same elements that are separable over `F`. -/
theorem mem_iff_mem_of_comap_eq_of_isSeparable (W W' : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))]
    (h : W'.comap (algebraMap F Ω) = W.comap (algebraMap F Ω)) {x : Ω}
    (hx : IsSeparable F x) : x ∈ W' ↔ x ∈ W := by
  have : HenselianLocalRing (W'.comap (algebraMap F Ω)) := by
    rw [h]
    infer_instance
  rw [mem_iff_coeff_zero_mem W' hx, mem_iff_coeff_zero_mem W hx, h]

/-- Let `W ∩ F` be henselian and let `W'` be a valuation subring of `Ω` with `W' ∩ F = W ∩ F`. Then `W` and `W'` contain the same elements of each algebraic extension `K ⊆ Ω` of `F`. -/
theorem mem_iff_mem_of_comap_eq (W W' : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))]
    (h : W'.comap (algebraMap F Ω) = W.comap (algebraMap F Ω)) (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] (x : K) : (x : Ω) ∈ W' ↔ (x : Ω) ∈ W := by
  obtain ⟨q, hq⟩ := ExpChar.exists (separableClosure F K)
  obtain ⟨n, hn'⟩ := IsPurelyInseparable.pow_mem (separableClosure F K) q x
  obtain ⟨s, hs⟩ := RingHom.mem_range.1 hn'
  have hn : q ^ n ≠ 0 := pow_ne_zero n (expChar_ne_zero (R := separableClosure F K) q)
  have h1 : IsSeparable F (K.val (algebraMap (separableClosure F K) K s)) :=
    (isSeparable_map_iff K.val K.val.injective).2 (mem_separableClosure_iff.1 s.2)
  have h2 : K.val (algebraMap (separableClosure F K) K s) = K.val x ^ q ^ n := by
    rw [hs, map_pow]
  rw [h2] at h1
  rw [← pow_mem_valuationSubring_iff W' hn (x : Ω), ← pow_mem_valuationSubring_iff W hn (x : Ω)]
  exact mem_iff_mem_of_comap_eq_of_isSeparable W W' h h1

/-- **Uniqueness of the extension over a henselian field.** Let `Ω` be separably closed, let `W` be a valuation subring of `Ω` such that `W ∩ F` is henselian, and let `K ⊆ Ω` be an algebraic extension of `F`. Each valuation subring `V` of `K` with `V ∩ F = W ∩ F` is `W ∩ K`. -/
theorem eq_comap_of_henselianLocalRing (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))] (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] {V : ValuationSubring K}
    (hV : V.comap (algebraMap F K) = W.comap (algebraMap F Ω)) :
    V = W.comap (algebraMap K Ω) := by
  obtain ⟨W', hW'⟩ := ValuationSubring.exists_comap_eq (L := Ω) V
  have h : W'.comap (algebraMap F Ω) = W.comap (algebraMap F Ω) := by
    rw [← hV, ← hW', ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  ext x
  rw [← hW', ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  exact mem_iff_mem_of_comap_eq W W' h K x

/-- **Exactly one extension over a henselian field.** Let `Ω` be separably closed, let `W` be a valuation subring of `Ω` such that `W ∩ F` is henselian, and let `K ⊆ Ω` be an algebraic extension of `F`. Then `W ∩ K` is the only valuation subring of `K` over `W ∩ F`. -/
theorem existsUnique_comap_eq_of_henselianLocalRing (W : ValuationSubring Ω)
    [HenselianLocalRing (W.comap (algebraMap F Ω))] (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] :
    ∃! V : ValuationSubring K, V.comap (algebraMap F K) = W.comap (algebraMap F Ω) := by
  have hW : (W.comap (algebraMap K Ω)).comap (algebraMap F K) = W.comap (algebraMap F Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  exact ⟨W.comap (algebraMap K Ω), hW, fun V hV => eq_comap_of_henselianLocalRing W K hV⟩

end Henselian

end Singularity
