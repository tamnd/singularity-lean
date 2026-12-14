/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Abhyankar
import Singularity.Valuation.Abhyankar.ResidueField

/-!
# The case of equality of Abhyankar's inequality for function fields

This file proves the case of equality of Theorem 4.3.2 of Volume 10 of the handbook for function fields, Step 4 of its proof. Let `K / k` be finitely generated and `v` an Abhyankar valuation of `K` trivial on `k` (Definition 4.3.1, `Singularity.Monomialization.IsAbhyankarValuation`). Then `Γ_v ≅ ℤ^{rr(v)}` and `κ_v` is finitely generated over `k`.

The proof is Corollary 2.2.4 of Volume 3, `Singularity.IsAbhyankarValuation.exists_basis_valueGroup` and `Singularity.IsAbhyankarValuation.fg_residueField`, through `Singularity.Monomialization.isAbhyankarValuation_iff_toValuationSubring`. This file is outside the main line, because the files of Volume 3 that it uses are.

## Main results

* `Singularity.Monomialization.IsAbhyankarValuation.exists_basis_valueGroup`: the value group of an Abhyankar valuation is free with a basis of `rr(v)` elements.
* `Singularity.Monomialization.IsAbhyankarValuation.fg_residueField`: the residue field of an Abhyankar valuation is finitely generated over `k`.
-/

open IsLocalRing

namespace Singularity.Monomialization

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ZariskiRiemann k K}

/-- **Theorem 4.3.2, the case of equality, the value group.** Let `K / k` be finitely generated and `v` an Abhyankar valuation of `K` trivial on `k`. Then the value group `Γ_v` is free with a basis of `rr(v)` elements: `Γ_v ≅ ℤ^{rr(v)}`. -/
theorem IsAbhyankarValuation.exists_basis_valueGroup (hK : IsFunctionField k K)
    (hV : IsAbhyankarValuation V) :
    Nonempty (Module.Basis (Fin (valuationRationalRank V.toValuationSubring).toNat) ℤ
      (Additive V.toValuationSubring.ValueGroupˣ)) := by
  let _ : Algebra k V.toValuationSubring :=
    ((algebraMap k K).codRestrict V.toValuationSubring V.algebraMap_mem).toAlgebra
  have : IsScalarTower k V.toValuationSubring K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr : valuationRationalRank V.toValuationSubring < Cardinal.aleph0 :=
    le_self_add.trans_lt
      ((valuationRationalRank_add_valuationResidueTrdeg_le V).trans_lt
        (trdeg_lt_aleph0_of_isFunctionField hK))
  exact ((isAbhyankarValuation_iff_toValuationSubring hK V).mp hV).exists_basis_valueGroup hK
    (Cardinal.cast_toNat_of_lt_aleph0 hr).symm

/-- **Theorem 4.3.2, the case of equality, the residue field.** Let `K / k` be finitely generated and `v` an Abhyankar valuation of `K` trivial on `k`, with valuation ring `O_v` a `k`-algebra compatible with `K`. Then the residue field `κ_v` is finitely generated over `k`. -/
theorem IsAbhyankarValuation.fg_residueField (hK : IsFunctionField k K)
    (hV : IsAbhyankarValuation V) [Algebra k V.toValuationSubring]
    [IsScalarTower k V.toValuationSubring K] :
    (⊤ : IntermediateField k (ResidueField V.toValuationSubring)).FG :=
  ((isAbhyankarValuation_iff_toValuationSubring hK V).mp hV).fg_residueField hK

end Singularity.Monomialization
