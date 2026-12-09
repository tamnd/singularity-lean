/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.RamificationResidueCharacter
import Singularity.Monomialization.Valuation.RamificationResidueCount

/-!
# Theorem 4.5.3, the main theorem of ramification theory

This file proves Theorem 4.5.3 of Volume 10 of the handbook, in the parts that Corollaries 4.5.4 and 4.5.5 use, and so discharges the statement `RamificationTheory`. Let `(K, v)` be a henselian field, `L / K` a finite Galois extension with group `G`, `w` the extension of `v` to `L`, with inertia group `G^T`, ramification group `G^V` and ramification field `K^V`, and let `v'` be the restriction of `w` to `K^V`. The parts over `K^V` are proved in `Valuation/RamificationCharacter.lean` and `Valuation/RamificationNorm.lean`. The parts on `K^V / K` follow by counting:

  `[K^V : K] = (G : G^V) = (G : G^T) (G^T : G^V) ≤ [κ_{K^V} : κ_K]_s e(v' / v) ≤ f(v' / v) e(v' / v) ≤ [K^V : K]`.

The first bound is `index_inertiaGroup_le_finSepDegree` and `relIndex_ramificationGroup_le_ramificationIndex`, the last one is the fundamental inequality. So all are equalities.

* `e(v' / v) f(v' / v) = [K^V : K]`, so `K^V / K` is defectless.
* `e(v' / v) = (G^T : G^V)`, which is prime to `p`, and `e(v' / v)` is the index of `Γ_v` in `Γ_{K^V}`.
* `[κ_{K^V} : κ_K]_s = [κ_{K^V} : κ_K]`, so `κ_{K^V} / κ_K` is separable.

## Main results

* `Singularity.Monomialization.relIndex_valueGroupImage`: the index of `Γ_v` in `Γ_F` is `e(v' / v)` for an intermediate field `F`.
* `Singularity.Monomialization.ramificationTheory`: Theorem 4.5.3, the statement `RamificationTheory`.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorems 5.2.7, 5.2.9 and 5.3.3.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section ValueGroup

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (W : ValuationSubring L)

/-- For an intermediate field `F` and the restriction `v'` of `w` to `F`, the index of the image `Γ_v` of the value group of `K` in the image `Γ_F` of the value group of `F` is `e(v' / v)`. -/
theorem relIndex_valueGroupImage (F : IntermediateField K L) :
    (valueGroupImage K W).relIndex (valueGroupImage F W) =
      ramificationIndex K (W.comap (algebraMap F L)) := by
  have : FiniteDimensional F L := Module.Finite.right K F L
  have hle : valueGroupImage K W ≤ valueGroupImage F W := by
    refine Subgroup.map_mono (sup_le_sup_left ?_ _)
    rintro _ ⟨c, rfl⟩
    exact ⟨Units.map (algebraMap K F : K →* F) c,
      Units.ext (IsScalarTower.algebraMap_apply K F L c).symm⟩
  have h := Subgroup.relIndex_mul_index hle
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, ← ramificationIndex_eq_card,
    ← ramificationIndex_eq_card, ramificationIndex_mul (L := F) K W, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (ramificationIndex_pos F W) h

end ValueGroup

/-- **Theorem 4.5.3, the main theorem of ramification theory** ([EP, Theorems 5.2.7, 5.2.9 and 5.3.3]), in the parts that Corollaries 4.5.4 and 4.5.5 use. Over a henselian field and for `L / K` finite Galois, the ramification field `K^V` is defectless over `K`, its value group has index prime to `p` over that of `K` and its residue field is separable over that of `K`, and over `K^V` the field `L` has `p`-power degree, a `p`-group of value groups and a purely inseparable residue extension. -/
theorem ramificationTheory : RamificationTheory.{u} := by
  intro K L _ _ _ _ _ V hV p _ W hW
  have := hW.expChar_residueField p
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
  have hf := inertiaDegree_pos K W'
  set r := (ramificationGroup K W).relIndex (inertiaGroup K W)
  set t := (inertiaGroup K W).index
  set s := Field.finSepDegree (residueImage K W) (residueIntermediateField K W F)
  set e := ramificationIndex K W'
  set f := inertiaDegree K W'
  have hc : r * t ≤ e * t := Nat.mul_le_mul_right t h1
  have hd : e * t ≤ e * s := Nat.mul_le_mul_left e h2
  have hd' : e * s ≤ e * f := Nat.mul_le_mul_left e h3
  have hef : e * f = r * t := le_antisymm (h4.trans hdeg.le) (hc.trans (hd.trans hd'))
  have hs : s = f := Nat.eq_of_mul_eq_mul_left he (le_antisymm hd' (hef.le.trans (hc.trans hd)))
  have ht : t = f := Nat.eq_of_mul_eq_mul_left he (le_antisymm (hd.trans hd') (hef.le.trans hc))
  have hr : r = e := Nat.eq_of_mul_eq_mul_right (ht ▸ hf) (by rw [← hef, ht])
  refine ⟨?_, exists_finrank_ramificationField_eq_pow p,
    isPGroup_valueGroup_quotient_ramificationField p,
    isPurelyInseparable_residueField_ramificationField p, ?_,
    isSeparable_of_finSepDegree_eq_inertiaDegree F hs⟩
  · rw [IsDefectlessExtension, defect, hdeg, ← hef]
    push_cast
    exact div_self (by positivity)
  · rw [relIndex_valueGroupImage]
    change e.Coprime p
    rw [← hr]
    exact coprime_relIndex_ramificationGroup p

end Singularity.Monomialization
