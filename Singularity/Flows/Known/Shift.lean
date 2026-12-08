/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Statements.Flow

/-!
# The dimension shift of Statement F

This file proves Theorem 19.2.5 of Volume 10. Let `k` be a field finitely generated over a field `F`, with `r = trdeg_F k`. If Statement `F_{m+r}(F)` holds, then Statement `F_m(k)` holds.

The proof is the book's. Let `K / k` be a function field with `trdeg_k K ≤ m` and `v` a valuation of `K` as in Statement F over `k`. Read over `F`, `K` is a function field, since `K` is finitely generated over `k` and `k` over `F`, and `trdeg_F K = r + trdeg_k K ≤ m + r`. The valuation ring of `v` contains `F`, since it contains `k`. Thickness is absolute: it refers to the additive derivations of `K`, which do not depend on the ground field. The residue field `κ` contains `k`, so `trdeg_F κ = r + trdeg_k κ`, and `rr(v) + trdeg_F κ < trdeg_F K`. So `F_{m+r}(F)` gives an approximate additive flow of `K`, and the conditions on a flow do not mention the ground field.

The book takes `F` perfect, so that `k` is F-finite. Statement F in Lean is stated over every field, and the proof does not use that `F` is perfect, so the theorem is stated for every field `F`.

## Main results

* `Singularity.ApproximateAdditiveFlowOver.shift`: Theorem 19.2.5, Statement `F_{m+r}(F)` implies Statement `F_m(k)`.
-/

universe u

namespace Singularity

/-- **Theorem 19.2.5 (dimension shift).** Let `k` be a field finitely generated over a field `F`, with `r = trdeg_F k`, and let `m ≥ 0`. If Statement `F_{m+r}(F)` holds, then Statement `F_m(k)` holds. The book takes `F` perfect; the proof does not use it. -/
theorem ApproximateAdditiveFlowOver.shift {p : ℕ} [Fact p.Prime] {F k : Type u} [Field F]
    [Field k] [Algebra F k] {r m : ℕ} (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r)
    (hF : ApproximateAdditiveFlowOver p F (m + r)) : ApproximateAdditiveFlowOver p k m := by
  intro K _ _ _ hK hKm v hv _ _ hthick hcork
  let _ : Algebra F K := ((algebraMap k K).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F k K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra F v.valuationSubring :=
    ((algebraMap k v.valuationSubring).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F v.valuationSubring K := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply k v.valuationSubring K (algebraMap F k x)
  have : IsScalarTower F k (IsLocalRing.ResidueField v.valuationSubring) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hKF : IsFunctionField F K := by
    have := IntermediateField.fg_top_iff.mp hk
    have := IntermediateField.fg_top_iff.mp hK
    exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp F k K)
  have htK : Algebra.trdeg F K = r + Algebra.trdeg k K := by
    rw [← hr, trdeg_add_eq F k]
  have htκ : Algebra.trdeg F (IsLocalRing.ResidueField v.valuationSubring) =
      r + Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring) := by
    rw [← hr, trdeg_add_eq F k]
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.mp (hKm.trans_lt Cardinal.natCast_lt_aleph0)
  have hfin := hcork.trans (ht.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (le_self_add.trans_lt hfin)
  obtain ⟨s, hs⟩ := Cardinal.lt_aleph0.mp (le_add_self.trans_lt hfin)
  rw [ha, hs, ht] at hcork
  rw [ht] at hKm
  norm_cast at hcork hKm
  refine hF K hKF ?_ v hv hthick ?_
  · rw [htK, ht]
    exact_mod_cast (show r + t ≤ m + r by omega)
  · rw [htκ, htK, ha, hs, ht]
    exact_mod_cast (show a + (r + s) < r + t by omega)

end Singularity
