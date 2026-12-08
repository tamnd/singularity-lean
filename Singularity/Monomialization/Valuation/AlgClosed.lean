/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdjoinRoot
import Singularity.Monomialization.Valuation.Fundamental
import Singularity.Monomialization.Valuation.Multiplicativity

/-!
# Maximal fields with divisible value group and algebraically closed residue field

The remark after Theorem 5.1.6 of Volume 10 of the handbook. A maximal valued field `(K, v)` whose value group is divisible and whose residue field is algebraically closed is algebraically closed. This is the proof of Theorem 5.1.6(a) with the Hahn field replaced by any maximal field.

## Main results

* `Singularity.Monomialization.isImmediate_of_isAlgClosed_residueField`: over such a valuation ring every finite extension is immediate.
* `Singularity.Monomialization.isAlgClosed_of_isMaximallyComplete`: a maximal field with divisible value group and algebraically closed residue field is algebraically closed.

## The proof

Let `L / K` be finite and `w` an extension of `v` to `L` (Chevalley, `Singularity.ValuationSubring.exists_comap_eq`). The ramification index `e` is finite (Theorem 4.4.3), so for `x ∈ L^×` the power `x^e` lies in `K^× O_w^×`, say `x^e = c u`. As the value group of `v` is divisible, `v(c) = v(d^e)` for some `d ∈ K`. Then `(x / d)^e` is a unit of `O_w`, so `x / d` is a unit as the value group of `w` is torsion free, and `x ∈ K^× O_w^×`. So `e = 1`. The residue field `κ_v` is algebraically closed and `κ_w` is a finite extension of its image, so `f = 1`. The extension is immediate, and `L = K` by maximality. For `L = K[T] / (p)` with `p` irreducible this gives a root of `p` in `K`.

The divisibility of the value group is stated for the valuation `V.valuation`: for `n ≠ 0` every value is the value of an `n`-th power.
-/

open IsLocalRing Polynomial

universe u

namespace Singularity.Monomialization

variable {K : Type u} [Field K]

/-- Let `V` be a valuation ring of `K` whose value group is divisible and whose residue field is algebraically closed. Then every finite extension `L / K` is immediate for every valuation ring `W` of `L` extending `V`: `e(w / v) = f(w / v) = 1`. -/
theorem isImmediate_of_isAlgClosed_residueField {V : ValuationSubring K}
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : K, ∃ y : K, V.valuation (y ^ n) = V.valuation x)
    [IsAlgClosed (ResidueField V)] {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]
    (W : ValuationSubring L) (hW : IsExtension V W) : IsImmediate K W := by
  obtain rfl : W.comap (algebraMap K L) = V := hW
  refine ⟨?_, ?_⟩
  · show (W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range).index = 1
    set H := W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range
    have hn : H.index ≠ 0 := (ramificationIndex_pos K W).ne'
    refine Subgroup.index_eq_one.2 (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨y, hy, _, ⟨c, rfl⟩, hyc⟩ := Subgroup.mem_sup.1 (H.pow_index_mem x)
    obtain ⟨d, hd⟩ := hdiv _ hn c
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_pow hn, map_zero, eq_comm, Valuation.zero_iff] at hd
      exact c.ne_zero hd
    set D := Units.mk0 d hd0
    have hcd : c * (D ^ H.index)⁻¹ ∈ (W.comap (algebraMap K L)).unitGroup := by
      rw [ValuationSubring.mem_unitGroup_iff, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_mk0, map_mul, map_inv₀, hd,
        mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.ne_zero)]
    rw [mem_unitGroup_comap_iff] at hcd
    set ι := Units.map (algebraMap K L : K →* L)
    have hz : (x * (ι D)⁻¹) ^ H.index ∈ W.unitGroup := by
      rw [mul_pow, inv_pow, ← hyc, ← map_pow, mul_assoc, ← map_inv, ← map_mul]
      exact mul_mem hy hcd
    rw [ValuationSubring.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow] at hz
    have hz1 := pow_left_injective hn (hz.trans (one_pow _).symm)
    rw [← inv_mul_cancel_right x (ι D)]
    exact mul_mem (Subgroup.mem_sup_left ((W.mem_unitGroup_iff _).2 hz1))
      (Subgroup.mem_sup_right ⟨D, rfl⟩)
  · have hc : IsAlgClosed (residueImage K W) := by
      have h := map_top_residueField (L := K) W
      rw [← RingHom.fieldRange_eq_map] at h
      exact IsAlgClosed.of_ringEquiv _ _ ((RingEquiv.ofBijective _
        (residueMap W (algebraMap K L)).rangeRestrictField_bijective).trans
          (RingEquiv.subfieldCongr h))
    have := finiteDimensional_residueField_of_finiteDimensional (K := K) W
      (F := residueImage K W) (exists_algebraMap_residueImage_eq W)
    exact (AlgEquiv.ofBijective (Algebra.ofId _ _)
      IsAlgClosed.algebraMap_bijective_of_isIntegral).toLinearEquiv.finrank_eq.symm.trans
        (Module.finrank_self _)

/-- **The remark after Theorem 5.1.6.** A maximal valued field `(K, v)` whose value group is divisible and whose residue field is algebraically closed is algebraically closed. Divisibility is stated for the valuation of `V`: for `n ≠ 0` every value is the value of an `n`-th power. -/
theorem isAlgClosed_of_isMaximallyComplete {V : ValuationSubring K} (hV : IsMaximallyComplete V)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : K, ∃ y : K, V.valuation (y ^ n) = V.valuation x)
    [IsAlgClosed (ResidueField V)] : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root _ fun p _ hirr => ?_
  have := Fact.mk hirr
  have := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  obtain ⟨W, hW⟩ := ValuationSubring.exists_comap_eq (L := AdjoinRoot p) V
  obtain ⟨c, hc⟩ := hV _ W hW (isImmediate_of_isAlgClosed_residueField hdiv W hW)
    (AdjoinRoot.root p)
  refine ⟨c, (AdjoinRoot.of p).injective ?_⟩
  rw [map_zero, ← eval₂_at_apply, ← AdjoinRoot.algebraMap_eq, hc, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.eval₂_root]

end Singularity.Monomialization
