/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.AbhyankarSubfieldBasis
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Valuation.Extension

/-!
# The residue field of the monomial subfield of an Abhyankar valuation

Let `V` be an Abhyankar valuation of a function field `K/k` whose residue field `Kv` is separably generated over `k`. The file `Singularity/Valuation/AbhyankarSubfieldBasis.lean` chooses a subfield `K₀ = k(x_1, ..., x_r, y_1, ..., y_t)` of `K` for the proof of the theorem of Knaf-Kuhlmann (Volume 5, Theorem 2.2.1 of the handbook). The residues `ȳ_j` are a separating transcendence basis of `Kv/k`, so `Kv` is separable over `k(ȳ)`. The residues of the elements of `K₀ ∩ V` lie in `k(ȳ)`.

The theorem `Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_finrank_residueField_eq` takes a valuation `v₀` of `K₀` that `v` extends (`Valuation.HasExtension`). It asks that `Kv` is separable over the residue field `K₀v₀` of `v₀`, as an algebra over `K₀v₀`, and that `[Kv : K₀v₀] = [K : K₀]`. This file proves the first condition and states the result in that form.

The proof is short. The map `K₀v₀ → Kv` is injective. Its image contains the image of `k` and the residues `ȳ_j`, because `k ⊆ K₀ ∩ V` and `y_j ∈ K₀ ∩ V`. So the image contains `k(ȳ)`. The residues of `K₀ ∩ V` lie in `k(ȳ)`, so the image is exactly `k(ȳ)`. An element `z` of `Kv` is separable over `k(ȳ)`. Its minimal polynomial over `k(ȳ)` has coefficients in the image of `K₀v₀`, so it is the image of a separable polynomial over `K₀v₀` with root `z`. The minimal polynomial of `z` over `K₀v₀` divides this polynomial, so it is separable.

## Main results

* `Singularity.isSeparable_of_forall_mem_range`: if `L` is separable over a subfield `E`, and `E` lies in the image of a field `F` with `Algebra F L`, then `L` is separable over `F`.
* `Singularity.adjoin_residue_subset_range_algebraMap`: if `y_j ∈ K₀`, then `k(ȳ)` lies in the image of the residue field of `v₀` in the residue field of `v`.
* `Singularity.range_algebraMap_residueField_eq_adjoin_residue`: if also the residues of `K₀ ∩ V` lie in `k(ȳ)`, then this image is `k(ȳ)`.
* `Singularity.isSeparable_residueField_of_isSeparable_adjoin_residue`: if `Kv` is separable over `k(ȳ)` and `y_j ∈ K₀`, then `Kv` is separable over the residue field of `v₀`.
* `Singularity.IsAbhyankarValuation.exists_isSeparable_residueField_comap`: the choice of `K₀` in the proof of Volume 5, Theorem 2.2.1, in the form of `Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_finrank_residueField_eq`. For each valuation `v₀` of `K₀` that `v` extends, `Kv` is separable over `K₀v₀`, the image of `K₀v₀` is `k(ȳ)`, and the equality `[Kv : K₀v₀] = [K : K₀]` gives local uniformization of `v`.

## What is not proved

The file does not prove `Singularity.localUniformization_abhyankar`. The library proves that statement by another route (`Singularity.localUniformization_abhyankar_holds` in `Singularity/Monomialization/Abhyankar/PerfectUniformization.lean`). The only hypothesis of `Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_finrank_residueField_eq` that is still open is the equality `[Kv : K₀v₀] = [K : K₀]`. Here `e = 1`, so by the fundamental inequality this equality says that the defect of `K/K₀` is 1 and that `v` is the only extension of `v₀` to `K`. The second fact is false in general. The proof in the handbook replaces `K₀` by its henselization and uses the generalized stability theorem of Kuhlmann (Volume 5, Theorem 2.2.2) for the defect. The henselization and this theorem are not in the library.

## References

* [KK05] H. Knaf, F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem.
-/

open IsLocalRing TensorProduct

namespace Singularity

/-! ### Separability over a larger field -/

section Separable

variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k L] [Algebra F L]

/-- **Separability over a field that contains a subfield.** Let `E` be a subfield of `L` that contains the image of `k`, and let `F` be a field with `Algebra F L`. Assume that `L` is separable over `E`, and that each element of `E` is in the image of `F`. Then `L` is separable over `F`.

The minimal polynomial of `z ∈ L` over `E` has coefficients in the image of `F`. So it is the image of a polynomial `q` over `F`. The polynomial `q` is separable and has the root `z`, and the minimal polynomial of `z` over `F` divides `q`. -/
theorem isSeparable_of_forall_mem_range (E : IntermediateField k L)
    (hsep : Algebra.IsSeparable E L) (hE : ∀ e ∈ E, e ∈ Set.range (algebraMap F L)) :
    Algebra.IsSeparable F L := by
  refine ⟨fun z => ?_⟩
  have hp : (minpoly E z).Separable := hsep.isSeparable' z
  have hlift : (minpoly E z).map (algebraMap E L) ∈ Polynomial.lifts (algebraMap F L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map, IntermediateField.algebraMap_apply]
    exact hE _ ((minpoly E z).coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  have hqs : q.Separable := by
    rw [← Polynomial.separable_map (algebraMap F L), hq]
    exact hp.map
  have hq0 : Polynomial.aeval z q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval]
  exact hqs.of_dvd (minpoly.dvd F z hq0)

end Separable

/-! ### The residue field of a restriction -/

section Residue

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {K₀ : IntermediateField k K}
  {Γ₀ Γ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ]
  (v₀ : Valuation K₀ Γ₀) (v : Valuation K Γ) [v₀.HasExtension v]
  [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]

/-- **The field `k(ȳ)` lies in the residue field of the restriction.** Let `K₀` be a subfield of `K` that contains `k`, and let the valuation `v` of `K` extend the valuation `v₀` of `K₀`. Let `y_j` be elements of the valuation ring of `v` that lie in `K₀`. Then each element of `k(ȳ)` is in the image of the residue field of `v₀` in the residue field of `v`. -/
theorem adjoin_residue_subset_range_algebraMap {κ : Type*} {y : κ → v.valuationSubring}
    (hy : ∀ j, (y j : K) ∈ K₀) :
    ∀ e ∈ IntermediateField.adjoin k (Set.range fun j => residue v.valuationSubring (y j)),
      e ∈ Set.range
        (algebraMap (ResidueField v₀.valuationSubring) (ResidueField v.valuationSubring)) := by
  intro e he
  have hk : ∀ a : k, algebraMap k (ResidueField v.valuationSubring) a ∈
      (algebraMap (ResidueField v₀.valuationSubring)
        (ResidueField v.valuationSubring)).fieldRange := by
    intro a
    have hmem : algebraMap k K₀ a ∈ v₀.valuationSubring := by
      rw [← comap_valuationSubring_eq_of_hasExtension v₀ v, ValuationSubring.mem_comap,
        ← IsScalarTower.algebraMap_apply k K₀ K,
        IsScalarTower.algebraMap_apply k v.valuationSubring K]
      exact (algebraMap k v.valuationSubring a).2
    refine RingHom.mem_fieldRange.mpr
      ⟨residue v₀.valuationSubring ⟨algebraMap k K₀ a, hmem⟩, ?_⟩
    rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v₀ v]
    show residue v.valuationSubring _ =
      residue v.valuationSubring (algebraMap k v.valuationSubring a)
    refine congrArg (residue v.valuationSubring) (Subtype.ext ?_)
    rw [Valuation.HasExtension.coe_algebraMap_valuationSubring_eq]
    exact (IsScalarTower.algebraMap_apply k K₀ K a).symm.trans
      (IsScalarTower.algebraMap_apply k v.valuationSubring K a)
  have hyr : ∀ j, residue v.valuationSubring (y j) ∈
      (algebraMap (ResidueField v₀.valuationSubring)
        (ResidueField v.valuationSubring)).fieldRange := by
    intro j
    have hmem : (⟨(y j : K), hy j⟩ : K₀) ∈ v₀.valuationSubring := by
      rw [← comap_valuationSubring_eq_of_hasExtension v₀ v, ValuationSubring.mem_comap]
      exact (y j).2
    refine RingHom.mem_fieldRange.mpr
      ⟨residue v₀.valuationSubring ⟨⟨(y j : K), hy j⟩, hmem⟩, ?_⟩
    rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v₀ v]
    exact congrArg (residue v.valuationSubring) (Subtype.ext rfl)
  have hle : IntermediateField.adjoin k (Set.range fun j => residue v.valuationSubring (y j)) ≤
      (algebraMap (ResidueField v₀.valuationSubring)
        (ResidueField v.valuationSubring)).fieldRange.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hyr j
  exact (RingHom.mem_fieldRange (f := algebraMap (ResidueField v₀.valuationSubring)
    (ResidueField v.valuationSubring))).mp (hle he)

/-- **The residue field of the restriction is `k(ȳ)`.** Let `K₀` be a subfield of `K` that contains `k`, and let the valuation `v` of `K` extend the valuation `v₀` of `K₀`. Let `y_j` be elements of the valuation ring of `v` that lie in `K₀`, and assume that the residue of each element of `K₀ ∩ V` lies in `k(ȳ)`. Then the image of the residue field of `v₀` in the residue field of `v` is `k(ȳ)`. -/
theorem range_algebraMap_residueField_eq_adjoin_residue {κ : Type*}
    {y : κ → v.valuationSubring} (hy : ∀ j, (y j : K) ∈ K₀)
    (hres : ∀ (c : K₀) (hc : (c : K) ∈ v.valuationSubring),
      residue v.valuationSubring ⟨(c : K), hc⟩ ∈
        IntermediateField.adjoin k (Set.range fun j => residue v.valuationSubring (y j))) :
    Set.range (algebraMap (ResidueField v₀.valuationSubring) (ResidueField v.valuationSubring)) =
      (IntermediateField.adjoin k (Set.range fun j => residue v.valuationSubring (y j)) :
        Set (ResidueField v.valuationSubring)) := by
  refine Set.Subset.antisymm ?_ (fun e he => adjoin_residue_subset_range_algebraMap v₀ v hy e he)
  rintro _ ⟨w, rfl⟩
  obtain ⟨c, rfl⟩ := residue_surjective w
  rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v₀ v]
  exact hres (c : K₀) (Valuation.HasExtension.algebraMap_mem_valuationSubring v₀ v c)

/-- **Separability over the residue field of the restriction.** Let `K₀` be a subfield of `K` that contains `k`, and let the valuation `v` of `K` extend the valuation `v₀` of `K₀`. Let `y_j` be elements of the valuation ring of `v` that lie in `K₀`. If the residue field of `v` is separable over `k(ȳ)`, then it is separable over the residue field of `v₀`. -/
theorem isSeparable_residueField_of_isSeparable_adjoin_residue {κ : Type*}
    {y : κ → v.valuationSubring} (hy : ∀ j, (y j : K) ∈ K₀)
    (hsep : Algebra.IsSeparable
      (IntermediateField.adjoin k (Set.range fun j => residue v.valuationSubring (y j)))
      (ResidueField v.valuationSubring)) :
    Algebra.IsSeparable (ResidueField v₀.valuationSubring) (ResidueField v.valuationSubring) :=
  isSeparable_of_forall_mem_range _ hsep (adjoin_residue_subset_range_algebraMap v₀ v hy)

end Residue

/-! ### The form of the local uniformization theorem -/

section Abhyankar

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The residue extension over the monomial subfield** (the choice of the subfield in the proof of Volume 5, Theorem 2.2.1 of the handbook, in the form of `Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_finrank_residueField_eq`). Let `v` be an Abhyankar valuation of the function field `K/k` whose residue field `Kv` is separably generated over `k`. Let `r` be the rational rank of the value group, and let `t` be the transcendence degree of `Kv` over `k`. Then there are `x_1, ..., x_r ∈ K` and `y_1, ..., y_t` in the valuation ring with the following properties, for `K₀ = k(x, y)`.

1. The `x_i` are not zero, their values are linearly independent over `ℤ`, and each value of `K` is the value of an element of `K₀`. So `e = 1` for `K/K₀`.
2. The residues `ȳ_j` are algebraically independent over `k`, and `K` is a finite extension of `K₀`.
3. Let `v₀` be a valuation of `K₀` that `v` extends. Then `Kv` is separable over the residue field `K₀v₀` of `v₀`, and the image of `K₀v₀` in `Kv` is `k(ȳ)`.
4. If moreover `[Kv : K₀v₀] = [K : K₀]`, then `v` has local uniformization over `k`.

The equality in part 4 is not proved. By the fundamental inequality with `e = 1`, it says that the defect of `K/K₀` is 1 and that `v` is the only extension of `v₀` to `K`. So this theorem is not `Singularity.localUniformization_abhyankar`. -/
theorem IsAbhyankarValuation.exists_isSeparable_residueField_comap (hK : IsFunctionField k K)
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]
    (hv : IsAbhyankarValuation k v.valuationSubring)
    (hsg : Algebra.IsSeparablyGenerated k (ResidueField v.valuationSubring))
    (Γ₀ : Type*) [LinearOrderedCommGroupWithZero Γ₀] :
    ∃ (r t : ℕ) (x : Fin r → K) (y : Fin t → v.valuationSubring),
      Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) = r ∧
      Algebra.trdeg k (ResidueField v.valuationSubring) = t ∧
      (∀ i, x i ≠ 0) ∧
      (∀ a : Fin r → ℤ, v (laurentMonomial x a) = 1 → a = 0) ∧
      (∀ z : K, z ≠ 0 →
        ∃ c : IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K))),
          v.valuationSubring.valuation (algebraMap
            (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K c) =
            v.valuationSubring.valuation z) ∧
      AlgebraicIndependent k (fun j => residue v.valuationSubring (y j)) ∧
      FiniteDimensional
        (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K ∧
      ∀ (v₀ : Valuation
          (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) Γ₀)
        [v₀.HasExtension v],
        Algebra.IsSeparable (ResidueField v₀.valuationSubring)
          (ResidueField v.valuationSubring) ∧
        Set.range (algebraMap (ResidueField v₀.valuationSubring)
          (ResidueField v.valuationSubring)) =
          (IntermediateField.adjoin k (Set.range fun j => residue v.valuationSubring (y j)) :
            Set (ResidueField v.valuationSubring)) ∧
        (Module.finrank (ResidueField v₀.valuationSubring) (ResidueField v.valuationSubring) =
            Module.finrank
              (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K →
          HasLocalUniformization k v.valuationSubring) := by
  obtain ⟨r, t, x, y, hr, ht, hx0, hx, hval, hy, hsep, hres, -, hfin, -, -⟩ :=
    hv.exists_isMonomialValuation_comap_of_isSeparablyGenerated hK hsg
  have hx' : ∀ a : Fin r → ℤ, v (laurentMonomial x a) = 1 → a = 0 := fun a ha =>
    hx a ((Valuation.isEquiv_valuation_valuationSubring v).eq_one_iff_eq_one.mp ha)
  have hyK : ∀ j, (y j : K) ∈
      IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K))) := fun j =>
    IntermediateField.subset_adjoin k (Set.range (Sum.elim x fun j => (y j : K)))
      (Set.mem_range_self (f := Sum.elim x fun j => (y j : K)) (Sum.inr j))
  refine ⟨r, t, x, y, hr, ht, hx0, hx', hval, hy, hfin, ?_⟩
  intro v₀ _
  have hsep₀ : Algebra.IsSeparable (ResidueField v₀.valuationSubring)
      (ResidueField v.valuationSubring) :=
    isSeparable_residueField_of_isSeparable_adjoin_residue v₀ v hyK hsep
  refine ⟨hsep₀, range_algebraMap_residueField_eq_adjoin_residue v₀ v hyK hres,
    fun hf => ?_⟩
  exact hasLocalUniformization_of_isAbhyankarValuation_of_finrank_residueField_eq hK v hv hx0 hx'
    hy (by rw [hr, Fintype.card_fin]) (by rw [ht, Fintype.card_fin]) v₀ hf

end Abhyankar

end Singularity
