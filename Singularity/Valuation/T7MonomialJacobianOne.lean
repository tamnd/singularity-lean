/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7RegularPBasis
import Singularity.Valuation.T7ClassGeneral
import Singularity.Valuation.LocalUniformizationCurves

/-!
# The monomial Jacobian statement in dimension one (Target T7)

This file is part of the work on Target T7 (tamnd/singularity-lean#685, boxes B6 and A2). It proves the monomial Jacobian statement `MJ(1, k)` of Volume 9, Proposition 2.8.14 of the handbook (Proposition 11.6.3 of the textbook), with no hypothesis, for a perfect field `k` of characteristic `p`. It also proves the statement of Target T7 for the transcendence degree one (box A2).

## Main results

* `Singularity.IsInT7Class.monomialJacobian_one`: let `k` be perfect of characteristic `p`. If `(F, V)` is in the class `C(1, k)`, then `MJ(F, V)` holds (box B6).
* `Singularity.monomialJacobianInDim_one`: **`MJ(1, k)`** (Proposition 2.8.14) for a perfect field `k` of characteristic `p`.
* `Singularity.monomialJacobianInDim_one_of_isAlgClosed`: `MJ(1, k)` for an algebraically closed field `k` of characteristic `p`.
* `Singularity.localUniformizationPthRootStep_one`: the statement `LocalUniformizationPthRootStep p 1` of Target T7 holds for a prime `p` (box A2).

## The proof

Let `(F, V)` be in the class `C(1, k)`, let `k ⊆ M ⊆ F` with `[F : M] < ∞`, and let `A ⊆ V ∩ M` be an affine model of `M/k` whose local ring `T_A` at the center is regular. The pair `(M, V ∩ M)` is in the class `C(1, k)` (`Singularity.IsInT7Class.comap_of_finiteDimensional`, Volume 9, Lemma 2.8.2). The ring `T_A` is a local domain essentially of finite type over `k`, with fraction field `M` and with image in `V ∩ M`. So `T_A` has dimension one and residue field `k` (`Singularity.IsInT7Class.localDomain`, box B1.3). Then `Singularity.monomialJacobian_of_forall_ringKrullDim_eq_one` gives `MJ(F, V)`.

For box A2, let `L = K[z]` with `z ^ p = a ∈ K`. Then `L/K` is finite, so `L/k` is a function field of transcendence degree one. Each valuation of a function field of transcendence degree at most one has local uniformization (`Singularity.hasLocalUniformization_of_trdeg_le_one`). The proof of that theorem uses the normalization of an affine model, which is regular at the center because it is a normal local domain of dimension one.

## What is not proved

* `MJ(n, k)` for `n ≥ 2` is not proved. It is open for `n ≥ 4` (Problem 2.8.16).
* The statement `LocalUniformizationPthRootStep p n` for `n ≥ 2` is not proved here. It is open for `n ≥ 4`.

## References

* Volume 9, Section 2.8 of the handbook: Lemma 2.8.2, Definition 2.8.12 and Proposition 2.8.14.
* The textbook, Section 11.6: Definition 11.6.1 and Proposition 11.6.3.
-/

open IsLocalRing Singularity.T7ClassClosure

universe u v

namespace Singularity

section MonomialJacobian

variable (p : ℕ) [Fact p.Prime] {k : Type v} [Field k] [CharP k p] [PerfectRing k p]
  {F : Type u} [Field F] [Algebra k F]

/-- **`MJ(F, ν)` for the class `C(1, k)`** (Volume 9, Proposition 2.8.14 of the handbook, Proposition 11.6.3 of the textbook, box B6). Let `k` be a perfect field of characteristic `p`, and let `(F, V)` be in the class `C(1, k)`. Then `MJ(F, V)` holds, with `A' = A`.

Let `k ⊆ M ⊆ F` with `[F : M] < ∞`. Then `(M, V ∩ M)` is in the class `C(1, k)`, so the local ring `T_A` at the center of each affine model `A ⊆ V ∩ M` has dimension one and residue field `k` (Lemma 2.8.2, part 3). Then `Singularity.monomialJacobian_of_forall_ringKrullDim_eq_one` applies. -/
theorem IsInT7Class.monomialJacobian_one {V : ValuationSubring F} [Algebra k V]
    [IsScalarTower k V F] (h : IsInT7Class k 1 V) : MonomialJacobian p k V := by
  refine monomialJacobian_of_forall_ringKrullDim_eq_one p k V ?_
  intro M _ _ _ _ _ A hAV hA _
  have hkW : ∀ c : k, algebraMap k M c ∈ V.comap (algebraMap M F) := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k V F]
    exact (algebraMap k V c).2
  let : Algebra k (V.comap (algebraMap M F)) :=
    ((algebraMap k M).codRestrict _ hkW).toAlgebra
  have : IsScalarTower k (V.comap (algebraMap M F)) M :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hW : IsInT7Class k 1 (V.comap (algebraMap M F)) := h.comap_of_finiteDimensional rfl
  have := essFiniteType_centerSubring (V := V.comap (algebraMap M F)) hA.1
  have : IsFractionRing (centerSubring (V.comap (algebraMap M F)) A.toSubring) M :=
    isFractionRing_centerSubring hA.2
  have : IsScalarTower k (centerSubring (V.comap (algebraMap M F)) A.toSubring) M :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hres, hd⟩ := hW.localDomain (R := centerSubring (V.comap (algebraMap M F)) A.toSubring)
    fun t => mem_of_mem_centerSubring' (fun a ha => hAV a ha) t.2
  exact ⟨by exact_mod_cast hd, hres⟩

variable (k) in
/-- **`MJ(1, k)`** (Volume 9, Proposition 2.8.14 of the handbook, Proposition 11.6.3 of the textbook, box B6). Let `k` be a perfect field of characteristic `p`. For each function field `F/k` of transcendence degree one and each valuation `V` of `F/k` of rank one with residue field `k`, `MJ(F, V)` holds. -/
theorem monomialJacobianInDim_one : MonomialJacobianInDim.{u, v} p 1 k := by
  intro F _ _ hF htr V _ _ hdim hres
  exact IsInT7Class.monomialJacobian_one p ⟨hF, htr, hdim, hres⟩

end MonomialJacobian

/-- **`MJ(1, k)` over an algebraically closed field** (Volume 9, Proposition 2.8.14 of the handbook, box B6). Let `k` be an algebraically closed field of characteristic `p`. Then `MJ(1, k)` holds, because `k` is perfect. -/
theorem monomialJacobianInDim_one_of_isAlgClosed (p : ℕ) [Fact p.Prime] (k : Type v) [Field k]
    [IsAlgClosed k] [CharP k p] : MonomialJacobianInDim.{u, v} p 1 k :=
  monomialJacobianInDim_one p k

/-- **Target T7 in transcendence degree one** (box A2). For a prime `p`, the statement `Singularity.LocalUniformizationPthRootStep p 1` holds. Let `L = K[z]` with `z ^ p = a ∈ K`. Then `L/K` is finite, so `L/k` is a function field of transcendence degree one, and each valuation of `L/k` has local uniformization (`Singularity.hasLocalUniformization_of_trdeg_le_one`). -/
theorem localUniformizationPthRootStep_one (p : ℕ) [hp : Fact p.Prime] :
    LocalUniformizationPthRootStep.{u} p 1 := by
  intro k K _ _ _ _ _ hK htr V _ _ _ _ _ a _ L _ _ _ _ z hz hL W hW
  have : FiniteDimensional K L := finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  have hkW : ∀ c : k, algebraMap k L c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, ← ValuationSubring.mem_comap, hW,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  let : Algebra k W := ((algebraMap k L).codRestrict W hkW).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine hasLocalUniformization_of_trdeg_le_one (isFunctionField_of_finiteDimensional hK) ?_ W
  exact_mod_cast ((trdeg_eq_of_finiteDimensional (K := K)).trans htr).le

end Singularity
