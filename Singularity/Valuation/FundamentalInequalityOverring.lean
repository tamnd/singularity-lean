/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Index
import Singularity.Valuation.CompositeValuation
import Singularity.Valuation.Extension.FundamentalInequalityIndependent

/-!
# The fundamental inequality through a common overring

This file proves Volume 3, Theorem 3.1.2 of the handbook (the fundamental inequality `∑ e_i f_i ≤ n`) for several extensions `w_1, ..., w_g` of a valuation of any rank, when the valuation rings `V_i` of the `w_i` lie in one valuation ring `W` of `L` and `V_i ⊔ V_l = W` for `i ≠ l`. So `W` is the smallest valuation ring that contains two of the rings. For `W = L` this is the independent case of `Singularity.Valuation.Extension.FundamentalInequalityIndependent`. For `g = 2` there is always such a ring `W`, namely `V_1 ⊔ V_2`, so the fundamental inequality holds for two extensions in each rank.

Mathlib writes valuations multiplicatively, and the value group is the group of units `V.ValueGroupˣ`.

The proof is the reduction through `W`. Let `W_K = W ∩ K`, and let `k_W` and `k_{W_K}` be the residue fields. Let `Ō_i` be the image of `V_i` in `k_W` (`ValuationSubring.reductionOfLE`).

1. The map `W_K → W` is a local homomorphism, so it gives a map `k_{W_K} → k_W` (`ValuationSubring.residueFieldComapMap`).
2. The comparison lemma: for `a ∈ W_K`, the residue of `a` is in `Ō_i` if and only if `a ∈ V_i`. So `Ō_i ∩ k_{W_K}` is the image of `V_i ∩ K` in `k_{W_K}`, and the rings `Ō_i` have the same intersection with `k_{W_K}`.
3. The rings `Ō_i` are distinct, and `Ō_i ⊔ Ō_l = k_W` for `i ≠ l`, because `O ↦ Ō` is an order isomorphism.
4. The ramification index is multiplicative: the index of a subgroup `H` of `Γ_{V_i}` is the index of its part in the value group of `Ō_i` times the index of its image in `Γ_W` (`ValuationSubring.index_eq_index_reductionSubgroup_mul_index_map`). The residue field of `V_i` is the residue field of `Ō_i`.
5. The independent case for the rings `Ō_i` of `k_W` over `k_{W_K}` gives `∑ e(Ō_i) f(Ō_i) ≤ [k_W : k_{W_K}]`, and the case `g = 1` for `W` gives `e(W) [k_W : k_{W_K}] ≤ n`. Together, `∑ e_i f_i ≤ e(W) ∑ e(Ō_i) f(Ō_i) ≤ n`.

## Main results

* `Singularity.ValuationSubring.residueFieldComapMap`: the map `k_{W ∩ K} → k_W`.
* `Singularity.ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff`: the comparison lemma. For `O ⊆ W` and `a ∈ W ∩ K`, the residue of `a` is in `Ō` if and only if `a ∈ O`.
* `Singularity.ValuationSubring.comap_residueFieldComapMap_reductionOfLE`: so `Ō ∩ k_{W ∩ K}` is the image of `O ∩ K` in the residue field of `W ∩ K`.
* `Singularity.ValuationSubring.index_eq_index_reductionSubgroup_mul_index_map`: the multiplicativity of the ramification index through `W`.
* `Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq`: Theorem 3.1.2 of the handbook, `∑ e_i f_i ≤ n`, for distinct extensions in one valuation ring `W` with `V_i ⊔ V_l = W` for `i ≠ l`, in each rank.
* `Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_fin_two`: Theorem 3.1.2 of the handbook for two distinct extensions, in each rank.

## What is not proved

The fundamental inequality for `g ≥ 3` is not proved in general. The remaining case has rings with different smallest common overrings, for example `V_1 ⊔ V_2 = W` and `V_1 ⊔ V_3 = L` with `W ≠ L`. The proof needs the induction that groups the extension rings by their common overrings: two rings are in one group if their join is not `L`, the joins `W_C` of the groups are independent, and the inequality for each group is applied to the residue field of `W_C`. This needs a recursion on the chain of overrings, and the comparison of the rings `W_C ∩ K` of the different groups, which can be different. This induction is not in Lean.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI, Section 10 and Section 11.
* [EP05] A. J. Engler, A. Prestel, Valued Fields, Section 2.3 and Section 3.3.
-/

open IsLocalRing

namespace Singularity

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

section Restriction

variable (K) in
/-- The map `W ∩ K → W`, the restriction of the map `K → L`. -/
def ValuationSubring.restrictAlgebraMap (W : ValuationSubring L) :
    W.comap (algebraMap K L) →+* W :=
  ((algebraMap K L).comp (W.comap (algebraMap K L)).subtype).codRestrict W fun x =>
    ValuationSubring.mem_comap.mp x.2

theorem ValuationSubring.coe_restrictAlgebraMap_apply (W : ValuationSubring L)
    (x : W.comap (algebraMap K L)) :
    (ValuationSubring.restrictAlgebraMap K W x : L) = algebraMap K L (x : K) :=
  rfl

/-- The map `W ∩ K → W` is a local homomorphism: an element of `W ∩ K` that is a unit of `W` is a unit of `W ∩ K`. -/
instance ValuationSubring.isLocalHom_restrictAlgebraMap (W : ValuationSubring L) :
    IsLocalHom (ValuationSubring.restrictAlgebraMap K W) := by
  refine ⟨fun x hx => ?_⟩
  have hx1 : W.valuation (algebraMap K L (x : K)) = 1 :=
    (ValuationSubring.valuation_eq_one_iff W _).mp hx
  have hx0 : (x : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hx1
    exact zero_ne_one hx1
  have hxL : algebraMap K L (x : K) ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hx0
  obtain ⟨h1, h2⟩ := (ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem W hxL).mp hx1
  have h2' : algebraMap K L (x : K)⁻¹ ∈ W := by
    rw [map_inv₀]
    exact h2
  refine (ValuationSubring.valuation_eq_one_iff _ x).mpr ?_
  exact (ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ hx0).mpr
    ⟨ValuationSubring.mem_comap.mpr h1, ValuationSubring.mem_comap.mpr h2'⟩

variable (K) in
/-- **The map of residue fields** `k_{W ∩ K} → k_W` (Volume 3, proof of Theorem 3.1.2 of the handbook). It is induced by the local homomorphism `W ∩ K → W`. -/
noncomputable def ValuationSubring.residueFieldComapMap (W : ValuationSubring L) :
    ResidueField (W.comap (algebraMap K L)) →+* ResidueField W :=
  ResidueField.map (ValuationSubring.restrictAlgebraMap K W)

theorem ValuationSubring.residueFieldComapMap_residue (W : ValuationSubring L)
    (a : W.comap (algebraMap K L)) :
    ValuationSubring.residueFieldComapMap K W (residue _ a) =
      residue W (ValuationSubring.restrictAlgebraMap K W a) :=
  ResidueField.map_residue _ a

/-- For `O ⊆ W` in `L`, the ring `O ∩ K` lies in `W ∩ K`. -/
theorem ValuationSubring.comap_algebraMap_le_comap {O W : ValuationSubring L} (h : O ≤ W) :
    O.comap (algebraMap K L) ≤ W.comap (algebraMap K L) := fun _ hx =>
  ValuationSubring.mem_comap.mpr (h (ValuationSubring.mem_comap.mp hx))

/-- **Comparison with `W ∩ K`** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `O ⊆ W` be valuation rings of `L`, and let `a ∈ W ∩ K`. Then the image in `k_W` of the residue of `a` is in the valuation ring `Ō` of `k_W` if and only if `a ∈ O`. -/
theorem ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff
    {O W : ValuationSubring L} (h : O ≤ W) (a : W.comap (algebraMap K L)) :
    ValuationSubring.residueFieldComapMap K W (residue _ a) ∈ ValuationSubring.reductionOfLE h ↔
      (a : K) ∈ O.comap (algebraMap K L) := by
  have h1 := ValuationSubring.residue_mem_reductionOfLE_iff h
    (ValuationSubring.restrictAlgebraMap K W a)
  rw [← ValuationSubring.residueFieldComapMap_residue W a] at h1
  exact h1

/-- **The reduction of `O ∩ K`** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `O ⊆ W` be valuation rings of `L`. The intersection of the valuation ring `Ō` of `k_W` with the residue field of `W ∩ K` is the image of `O ∩ K` in the residue field of `W ∩ K`. -/
theorem ValuationSubring.comap_residueFieldComapMap_reductionOfLE {O W : ValuationSubring L}
    (h : O ≤ W) :
    (ValuationSubring.reductionOfLE h).comap (ValuationSubring.residueFieldComapMap K W) =
      ValuationSubring.reductionOfLE (ValuationSubring.comap_algebraMap_le_comap (K := K) h) := by
  refine ValuationSubring.ext _ _ fun z => ?_
  obtain ⟨a, rfl⟩ := residue_surjective (R := W.comap (algebraMap K L)) z
  rw [ValuationSubring.mem_comap]
  exact (ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff h a).trans
    (ValuationSubring.residue_mem_reductionOfLE_iff
      (ValuationSubring.comap_algebraMap_le_comap (K := K) h) a).symm

end Restriction

section ValueGroup

variable {O W : ValuationSubring L}

/-- The part in the value group of `Ō` of a subgroup `H` of the value group of `O`: the values `v_Ō(res(u))` of the units `u` of `W` with `v_O(u) ∈ H`. -/
noncomputable def ValuationSubring.reductionSubgroup (h : O ≤ W) (H : Subgroup O.ValueGroupˣ) :
    Subgroup (ValuationSubring.reductionOfLE h).ValueGroupˣ :=
  (H.comap (ValuationSubring.unitsToValueGroupOfLE O W)).map
    (ValuationSubring.unitsToValueGroupReductionOfLE h)

/-- **Multiplicativity of the ramification index** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `O ⊆ W` be valuation rings of `L`, and let `H` be a subgroup of the value group of `O`. The index of `H` is the index of its part in the value group of `Ō` times the index of its image in the value group of `W`. The value group of `Ō` is the kernel of the map `Γ_O → Γ_W`, and the first index is the index of `H` in this kernel. -/
theorem ValuationSubring.index_eq_index_reductionSubgroup_mul_index_map (h : O ≤ W)
    (H : Subgroup O.ValueGroupˣ) :
    H.index = (ValuationSubring.reductionSubgroup h H).index *
      (H.map (Units.map (O.mapOfLE W h).toMonoidHom)).index := by
  have hker : (ValuationSubring.unitsToValueGroupReductionOfLE h).ker ≤
      H.comap (ValuationSubring.unitsToValueGroupOfLE O W) := by
    rw [ValuationSubring.ker_unitsToValueGroupReductionOfLE h]
    intro w hw
    rw [Subgroup.mem_comap, (MonoidHom.mem_ker).mp hw]
    exact H.one_mem
  rw [ValuationSubring.reductionSubgroup,
    Subgroup.index_map_eq _ (ValuationSubring.surjective_unitsToValueGroupReductionOfLE h) hker,
    Subgroup.index_comap, ValuationSubring.range_unitsToValueGroupOfLE h, Subgroup.index_map,
    MonoidHom.range_eq_top_of_surjective _ (surjective_unitsMap_mapOfLE O W h),
    Subgroup.index_top, mul_one,
    ← Subgroup.relIndex_sup_left (Units.map (O.mapOfLE W h).toMonoidHom).ker H,
    Subgroup.relIndex_mul_index le_sup_left]

/-- The values of `K` at `W` lie in the image of `H`. Let `O ⊆ W`, and let `H` contain the values at `O` of the nonzero elements of `K`. Then the image of `H` in the value group of `W` contains the values at `W` of the nonzero elements of `K`. -/
theorem ValuationSubring.mem_map_unitsMap_mapOfLE (h : O ≤ W) {H : Subgroup O.ValueGroupˣ}
    (hH : ∀ (c : K) (u : O.ValueGroupˣ),
      (u : O.ValueGroup) = O.valuation (algebraMap K L c) → u ∈ H)
    (c : K) (u : W.ValueGroupˣ) (hu : (u : W.ValueGroup) = W.valuation (algebraMap K L c)) :
    u ∈ H.map (Units.map (O.mapOfLE W h).toMonoidHom) := by
  have hc0 : algebraMap K L c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu
    exact u.ne_zero hu
  have hv0 : O.valuation (algebraMap K L c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  refine Subgroup.mem_map.mpr ⟨Units.mk0 _ hv0, hH c _ (Units.val_mk0 hv0), Units.ext ?_⟩
  rw [Units.coe_map, Units.val_mk0]
  exact (O.mapOfLE_valuation_apply W h _).trans hu.symm

/-- The values of the residue field of `W ∩ K` at `Ō` lie in the part of `H`. Let `O ⊆ W`, and let `H` contain the values at `O` of the nonzero elements of `K`. Then the part of `H` in the value group of `Ō` contains the values at `Ō` of the nonzero elements of the residue field of `W ∩ K`. -/
theorem ValuationSubring.mem_reductionSubgroup_of_eq (h : O ≤ W) {H : Subgroup O.ValueGroupˣ}
    (hH : ∀ (c : K) (u : O.ValueGroupˣ),
      (u : O.ValueGroup) = O.valuation (algebraMap K L c) → u ∈ H)
    (c : ResidueField (W.comap (algebraMap K L)))
    (u : (ValuationSubring.reductionOfLE h).ValueGroupˣ)
    (hu : (u : (ValuationSubring.reductionOfLE h).ValueGroup) =
      (ValuationSubring.reductionOfLE h).valuation (ValuationSubring.residueFieldComapMap K W c)) :
    u ∈ ValuationSubring.reductionSubgroup h H := by
  obtain ⟨a, rfl⟩ := residue_surjective (R := W.comap (algebraMap K L)) c
  rw [ValuationSubring.residueFieldComapMap_residue] at hu
  have hb : residue W (ValuationSubring.restrictAlgebraMap K W a) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu
    exact u.ne_zero hu
  have hunit : IsUnit (ValuationSubring.restrictAlgebraMap K W a) :=
    (residue_ne_zero_iff_isUnit _).mp hb
  refine Subgroup.mem_map.mpr ⟨hunit.unit, Subgroup.mem_comap.mpr (hH (a : K) _ ?_), ?_⟩
  · rw [ValuationSubring.coe_unitsToValueGroupOfLE_apply, IsUnit.unit_spec,
      ValuationSubring.coe_restrictAlgebraMap_apply]
  · apply Units.ext
    rw [ValuationSubring.coe_unitsToValueGroupReductionOfLE_apply, IsUnit.unit_spec]
    exact hu.symm

end ValueGroup

/-- **The fundamental inequality through a common overring** (Volume 3, Theorem 3.1.2 of the handbook, in each rank). Let `L/K` be finite of degree `n`, and let `V_1, ..., V_g` be distinct valuation rings of `L` with the same intersection with `K`. Let `W` be a valuation ring of `L` that contains each `V_l`, with `V_i ⊔ V_l = W` for `i ≠ l`. For each `l`, let `H_l` be a subgroup of the units of the value group of `V_l` that contains the values of the nonzero elements of `K`, and let `F_l` be a field with a map to the residue field of `V_l` whose image contains the residues of the elements of `K ∩ V_l`. Then the sum over `l` of the index of `H_l` times the dimension of the residue field of `V_l` over `F_l` is at most `n`. For `H_l` the values of `K` and `F_l` the residue field of `K`, this is `∑ e_l f_l ≤ n`. The proof is the reduction to the residue field of `W`, where the images of the `V_l` are independent. -/
theorem ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq
    [FiniteDimensional K L] {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (hV : Function.Injective V)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    (W : ValuationSubring L) (hVW : ∀ l, V l ≤ W) (hind : ∀ i l, i ≠ l → V i ⊔ V l = W)
    (H : ∀ l, Subgroup (V l).ValueGroupˣ)
    (hH : ∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l)
    {F : σ → Type*} [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))]
    (hF : ∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩) :
    ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
      Module.finrank K L := by
  classical
  letI : Algebra (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
    (ValuationSubring.residueFieldComapMap K W).toAlgebra
  -- The data at `W`.
  let HW : Subgroup W.ValueGroupˣ :=
    ⨅ l, (H l).map (Units.map ((V l).mapOfLE W (hVW l)).toMonoidHom)
  have hHW : ∀ (c : K) (u : W.ValueGroupˣ),
      (u : W.ValueGroup) = W.valuation (algebraMap K L c) → u ∈ HW := fun c u hu =>
    Subgroup.mem_iInf.mpr fun l =>
      ValuationSubring.mem_map_unitsMap_mapOfLE (hVW l) (hH l) c u hu
  have hFW : ∀ (c : K) (hc : algebraMap K L c ∈ W),
      ∃ f : ResidueField (W.comap (algebraMap K L)),
        algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) f =
          residue W ⟨algebraMap K L c, hc⟩ := fun c hc =>
    ⟨residue _ ⟨c, ValuationSubring.mem_comap.mpr hc⟩,
      ValuationSubring.residueFieldComapMap_residue W ⟨c, ValuationSubring.mem_comap.mpr hc⟩⟩
  have hW := card_quotient_mul_finrank_residueField_le_finrank W HW hHW hFW
  haveI : FiniteDimensional (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
    finiteDimensional_residueField_of_finiteDimensional W hFW
  haveI : Finite (W.ValueGroupˣ ⧸ HW) := finite_quotient_valueGroup_of_finiteDimensional W HW hHW
  have hW0 : HW.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  -- The data at the residue field of `W`.
  let V' : σ → ValuationSubring (ResidueField W) := fun l => ValuationSubring.reductionOfLE (hVW l)
  have hV' : Function.Injective V' := fun i l hil => hV (le_antisymm
    ((ValuationSubring.reductionOfLE_le_reductionOfLE_iff (hVW i) (hVW l)).mp hil.le)
    ((ValuationSubring.reductionOfLE_le_reductionOfLE_iff (hVW l) (hVW i)).mp hil.ge))
  have hc' : ∀ i l, (V' i).comap (algebraMap (ResidueField (W.comap (algebraMap K L)))
      (ResidueField W)) = (V' l).comap (algebraMap (ResidueField (W.comap (algebraMap K L)))
      (ResidueField W)) := by
    intro i l
    refine ValuationSubring.ext _ _ fun z => ?_
    obtain ⟨a, rfl⟩ := residue_surjective (R := W.comap (algebraMap K L)) z
    have hil : (a : K) ∈ (V i).comap (algebraMap K L) ↔ (a : K) ∈ (V l).comap (algebraMap K L) := by
      rw [hc i l]
    exact ((ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff (hVW i) a).trans
      hil).trans (ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff (hVW l) a).symm
  have hind' : ∀ i l, i ≠ l → V' i ⊔ V' l = ⊤ := by
    intro i l hil
    have hj : ∀ j, V' j ≤ V' i ⊔ V' l → V j ≤ ValuationSubring.liftResidue W (V' i ⊔ V' l) := by
      intro j hj
      refine (ValuationSubring.reductionOfLE_le_reductionOfLE_iff (hVW j)
        (ValuationSubring.liftResidue_le (V' i ⊔ V' l))).mp ?_
      rw [ValuationSubring.reductionOfLE_liftResidue]
      exact hj
    have hle : W ≤ ValuationSubring.liftResidue W (V' i ⊔ V' l) :=
      (hind i l hil).symm.le.trans (sup_le (hj i le_sup_left) (hj l le_sup_right))
    refine top_le_iff.mp fun z _ => ?_
    obtain ⟨x, rfl⟩ := residue_surjective (R := W) z
    exact (ValuationSubring.coe_mem_liftResidue_iff x).mp (hle x.2)
  let H' : ∀ l, Subgroup (V' l).ValueGroupˣ := fun l =>
    ValuationSubring.reductionSubgroup (hVW l) (H l)
  have hH' : ∀ l (c : ResidueField (W.comap (algebraMap K L))) (u : (V' l).ValueGroupˣ),
      (u : (V' l).ValueGroup) = (V' l).valuation
        (algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c) → u ∈ H' l :=
    fun l c u hu => ValuationSubring.mem_reductionSubgroup_of_eq (hVW l) (hH l) c u hu
  letI : ∀ l, Algebra (F l) (ResidueField (V' l)) := fun l =>
    ((ValuationSubring.residueFieldEquivReductionOfLE (hVW l)).toRingHom.comp
      (algebraMap (F l) (ResidueField (V l)))).toAlgebra
  have hF' : ∀ l (c : ResidueField (W.comap (algebraMap K L)))
      (hc : algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c ∈ V' l),
      ∃ f : F l, algebraMap (F l) (ResidueField (V' l)) f =
        residue (V' l) ⟨algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c,
          hc⟩ := by
    intro l c hcl
    obtain ⟨a, rfl⟩ := residue_surjective (R := W.comap (algebraMap K L)) c
    have haV : algebraMap K L (a : K) ∈ V l :=
      (ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff (hVW l) a).mp hcl
    obtain ⟨f, hf⟩ := hF l (a : K) haV
    have hXY : ValuationSubring.toReductionOfLE (hVW l) ⟨algebraMap K L (a : K), haV⟩ =
        ⟨algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) (residue _ a),
          hcl⟩ := by
      apply Subtype.ext
      rw [ValuationSubring.coe_toReductionOfLE_apply]
      exact (ValuationSubring.residueFieldComapMap_residue W a).symm
    refine ⟨f, ?_⟩
    calc algebraMap (F l) (ResidueField (V' l)) f
        = ValuationSubring.residueFieldEquivReductionOfLE (hVW l)
            (algebraMap (F l) (ResidueField (V l)) f) := rfl
      _ = ValuationSubring.residueFieldEquivReductionOfLE (hVW l)
            (residue (V l) ⟨algebraMap K L (a : K), haV⟩) := by rw [hf]
      _ = residue (V' l)
            (ValuationSubring.toReductionOfLE (hVW l) ⟨algebraMap K L (a : K), haV⟩) :=
          ValuationSubring.residueFieldEquivReductionOfLE_residue (hVW l) _
      _ = residue (V' l) ⟨algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W)
            (residue _ a), hcl⟩ := by rw [hXY]
  have hfr : ∀ l, Module.finrank (F l) (ResidueField (V' l)) =
      Module.finrank (F l) (ResidueField (V l)) := by
    intro l
    let e : ResidueField (V l) ≃ₐ[F l] ResidueField (V' l) :=
      AlgEquiv.ofRingEquiv (f := ValuationSubring.residueFieldEquivReductionOfLE (hVW l))
        fun _ => rfl
    exact e.toLinearEquiv.finrank_eq.symm
  have he : ∀ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) ≤
      Nat.card ((V' l).ValueGroupˣ ⧸ H' l) * Nat.card (W.ValueGroupˣ ⧸ HW) := by
    intro l
    have hle : HW ≤ (H l).map (Units.map ((V l).mapOfLE W (hVW l)).toMonoidHom) :=
      iInf_le (fun l => (H l).map (Units.map ((V l).mapOfLE W (hVW l)).toMonoidHom)) l
    have hidx := ValuationSubring.index_eq_index_reductionSubgroup_mul_index_map (hVW l) (H l)
    show (H l).index ≤ (H' l).index * HW.index
    rw [hidx]
    exact Nat.mul_le_mul le_rfl
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) (Subgroup.index_dvd_of_le hle))
  have hsum := ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top
    (K := ResidueField (W.comap (algebraMap K L))) (L := ResidueField W) V' hV' hc' hind' H' hH'
    hF'
  calc ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l))
      ≤ ∑ l, Nat.card (W.ValueGroupˣ ⧸ HW) * (Nat.card ((V' l).ValueGroupˣ ⧸ H' l) *
          Module.finrank (F l) (ResidueField (V' l))) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [hfr l, ← mul_assoc, mul_comm (Nat.card (W.ValueGroupˣ ⧸ HW))]
        exact Nat.mul_le_mul (he l) le_rfl
    _ = Nat.card (W.ValueGroupˣ ⧸ HW) * ∑ l, Nat.card ((V' l).ValueGroupˣ ⧸ H' l) *
          Module.finrank (F l) (ResidueField (V' l)) := by
        rw [Finset.mul_sum]
    _ ≤ Nat.card (W.ValueGroupˣ ⧸ HW) *
          Module.finrank (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
        Nat.mul_le_mul le_rfl hsum
    _ ≤ Module.finrank K L := hW

/-- **The fundamental inequality for two extensions** (Volume 3, Theorem 3.1.2 of the handbook for `g = 2`, in each rank). Let `L/K` be finite of degree `n`, and let `V_0 ≠ V_1` be valuation rings of `L` with the same intersection with `K`. With `H_l` and `F_l` as in `ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq`, the sum over `l` of the index of `H_l` times the dimension of the residue field of `V_l` over `F_l` is at most `n`. So `e_0 f_0 + e_1 f_1 ≤ n`. Take `W = V_0 ⊔ V_1`. -/
theorem ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_fin_two
    [FiniteDimensional K L] (V : Fin 2 → ValuationSubring L) (hV : V 0 ≠ V 1)
    (hc : (V 0).comap (algebraMap K L) = (V 1).comap (algebraMap K L))
    (H : ∀ l, Subgroup (V l).ValueGroupˣ)
    (hH : ∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l)
    {F : Fin 2 → Type*} [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))]
    (hF : ∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩) :
    ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
      Module.finrank K L := by
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hinj : Function.Injective V := by
    intro i j hij
    rcases key i with rfl | rfl <;> rcases key j with rfl | rfl
    · rfl
    · exact absurd hij hV
    · exact absurd hij.symm hV
    · rfl
  have hc' : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L) := by
    intro i l
    rcases key i with rfl | rfl <;> rcases key l with rfl | rfl
    · rfl
    · exact hc
    · exact hc.symm
    · rfl
  have hVW : ∀ l, V l ≤ V 0 ⊔ V 1 := by
    intro l
    rcases key l with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  have hind : ∀ i l, i ≠ l → V i ⊔ V l = V 0 ⊔ V 1 := by
    intro i l hil
    rcases key i with rfl | rfl <;> rcases key l with rfl | rfl
    · exact absurd rfl hil
    · rfl
    · exact sup_comm _ _
    · exact absurd rfl hil
  exact ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq V hinj hc'
    (V 0 ⊔ V 1) hVW hind H hH hF

end Singularity
