/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Singularity.Monomialization.Valuation.Extension
import Singularity.Valuation.Extension.FundamentalInequalityGeneral

/-!
# The fundamental inequality

Theorem 4.4.3 of Volume 10 of the handbook, for the ramification index and the inertia degree of Definition 4.4.1 (`Singularity.Monomialization.ramificationIndex`, `Singularity.Monomialization.inertiaDegree`). Let `(K, v)` be a valued field and `L / K` a finite extension. Then `v` has only finitely many extensions `w_1, ..., w_g` to `L`, and `∑ e_i f_i ≤ [L : K]`.

The inequality is Theorem 3.1.2 of Volume 3, `Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_injective`, for each rank and each `g`. This file translates it. The ramification index of Definition 4.4.1 is the index of `K^× O_w^×` in `L^×`. The value map `L^× → Γ_w` is onto with kernel `O_w^×`, so this is the index of the image `Γ_v` of `K^×` in `Γ_w` (`ramificationIndex_eq_card`). The finiteness of the set of extensions follows, since each extension contributes `e_i f_i ≥ 1`.

## Main results

* `Singularity.Monomialization.ramificationIndex_pos`, `Singularity.Monomialization.inertiaDegree_pos`: for `L / K` finite, `e` and `f` are finite and positive.
* `Singularity.Monomialization.ramificationIndex_mul_inertiaDegree_le_finrank`, `Singularity.Monomialization.one_le_defect`: for one extension, `e f ≤ [L : K]`, so the defect is at least `1`.
* `Singularity.Monomialization.sum_ramificationIndex_mul_inertiaDegree_le_finrank_of_injective`: `∑ e_i f_i ≤ [L : K]` for a finite family of distinct extensions.
* `Singularity.Monomialization.finite_setOf_isExtension` and `Singularity.Monomialization.ncard_setOf_isExtension_le`: `v` has at most `[L : K]` extensions to `L`.
* `Singularity.Monomialization.sum_ramificationIndex_mul_inertiaDegree_le_finrank`: Theorem 4.4.3, `∑ e_i f_i ≤ [L : K]` over all the extensions of `v`.
* `Singularity.Monomialization.sum_ramificationIndex_mul_inertiaDegree_eq_finrank_of_isSeparable`: the case of equality for `v` discrete of rank one and `L / K` separable, from the named input below.

## Named inputs

* `Singularity.Monomialization.FundamentalEquality`: the case of equality of Theorem 4.4.3, Appendix A.4.5 [Ser79, Chapter I, Section 4, Propositions 8 and 10]. If `O_v` is a discrete valuation ring and the integral closure of `O_v` in `L` is a finite `O_v`-module, then `∑ e_i f_i = [L : K]`.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section Index

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The value map `L^× → Γ_w` of a valuation ring `W` of `L`, onto the value group `W.ValueGroupˣ`. -/
noncomputable def unitsValuation (W : ValuationSubring L) : Lˣ →* W.ValueGroupˣ :=
  Units.map (W.valuation : L →* W.ValueGroup)

/-- The image `Γ_v` in `Γ_w` of the value group of the restriction `v` of `W` to `K`: the image of `K^× O_w^×` under the value map. -/
noncomputable def valueGroupImage (W : ValuationSubring L) : Subgroup W.ValueGroupˣ :=
  (W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range).map (unitsValuation W)

variable {K}

/-- The value map `L^× → Γ_w` is onto. -/
theorem unitsValuation_surjective (W : ValuationSubring L) :
    Function.Surjective (unitsValuation W) := by
  intro γ
  obtain ⟨x, hx⟩ := W.valuation_surjective γ
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (by rw [← hx, map_zero])
  exact ⟨Units.mk0 x hx0, Units.ext hx⟩

variable (K) in
/-- **Definition 4.4.1, the ramification index as an index of value groups.** The ramification index `e(w / v)`, the index of `K^× O_w^×` in `L^×`, is the index `(Γ_w : Γ_v)`. -/
theorem ramificationIndex_eq_card (W : ValuationSubring L) :
    ramificationIndex K W = Nat.card (W.ValueGroupˣ ⧸ valueGroupImage K W) := by
  have hker : (unitsValuation W).ker ≤ W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range :=
    fun x hx => le_sup_left (a := W.unitGroup) ((W.mem_unitGroup_iff x).mpr
      (congrArg Units.val (MonoidHom.mem_ker.mp hx)))
  rw [← Subgroup.index_eq_card, valueGroupImage,
    ← Subgroup.index_comap_of_surjective _ (unitsValuation_surjective W), Subgroup.comap_map_eq,
    sup_of_le_left hker]
  rfl

/-- The value of a nonzero element of `K` lies in the image `Γ_v` of the value group of `K`. -/
theorem mem_valueGroupImage (W : ValuationSubring L) (c : K) (u : W.ValueGroupˣ)
    (hu : (u : W.ValueGroup) = W.valuation (algebraMap K L c)) : u ∈ valueGroupImage K W := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by rw [hu, map_zero, map_zero])
  refine ⟨Units.map (algebraMap K L : K →* L) (Units.mk0 c hc),
    le_sup_right (b := (Units.map (algebraMap K L : K →* L)).range) ⟨_, rfl⟩, Units.ext ?_⟩
  exact hu.symm

/-- The residue of an element of `O_w ∩ K` lies in the image `κ_v` of the residue field of `K`. -/
theorem exists_algebraMap_residueImage_eq (W : ValuationSubring L) (c : K)
    (hc : algebraMap K L c ∈ W) :
    ∃ f : residueImage K W,
      algebraMap (residueImage K W) (ResidueField W) f = residue W ⟨algebraMap K L c, hc⟩ :=
  ⟨⟨_, Subfield.subset_closure ⟨⟨_, hc⟩, ⟨c, rfl⟩, rfl⟩⟩, rfl⟩

variable [FiniteDimensional K L]

variable (K) in
/-- For `L / K` finite, the ramification index `e(w / v)` is finite and positive. -/
theorem ramificationIndex_pos (W : ValuationSubring L) : 0 < ramificationIndex K W := by
  have := finite_quotient_valueGroup_of_finiteDimensional (K := K) W (valueGroupImage K W)
    (mem_valueGroupImage W)
  rw [ramificationIndex_eq_card]
  exact Nat.card_pos

variable (K) in
/-- For `L / K` finite, the inertia degree `f(w / v)` is finite and positive. -/
theorem inertiaDegree_pos (W : ValuationSubring L) : 0 < inertiaDegree K W := by
  have := finiteDimensional_residueField_of_finiteDimensional (K := K) W
    (F := residueImage K W) (exists_algebraMap_residueImage_eq W)
  exact Module.finrank_pos

/-- **Theorem 4.4.3, the fundamental inequality, for a family.** Let `L / K` be finite and let `w_1, ..., w_g` be distinct extensions of `v` to `L`. Then `∑ e_i f_i ≤ [L : K]`. -/
theorem sum_ramificationIndex_mul_inertiaDegree_le_finrank_of_injective {σ : Type*} [Fintype σ]
    (V : ValuationSubring K) (W : σ → ValuationSubring L) (hW : Function.Injective W)
    (hext : ∀ i, IsExtension V (W i)) :
    ∑ i, ramificationIndex K (W i) * inertiaDegree K (W i) ≤ Module.finrank K L := by
  simp only [ramificationIndex_eq_card, inertiaDegree]
  exact ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_injective W hW
    (fun i l => (hext i).trans (hext l).symm) (fun i => valueGroupImage K (W i))
    (fun i => mem_valueGroupImage (W i)) (F := fun i => residueImage K (W i))
    (fun i => exists_algebraMap_residueImage_eq (W i))

variable (K) in
/-- **Theorem 4.4.3 for one extension.** For `L / K` finite and `w` a valuation of `L`, `e(w / v) f(w / v) ≤ [L : K]`, where `v` is the restriction of `w` to `K`. -/
theorem ramificationIndex_mul_inertiaDegree_le_finrank (W : ValuationSubring L) :
    ramificationIndex K W * inertiaDegree K W ≤ Module.finrank K L := by
  simpa using sum_ramificationIndex_mul_inertiaDegree_le_finrank_of_injective
    (W.comap (algebraMap K L)) (fun _ : Unit => W) (fun _ _ _ => Subsingleton.elim _ _)
    fun _ => rfl

variable (K) in
/-- For `L / K` finite, the defect `d(w / v)` of Definition 4.4.2 is at least `1`. -/
theorem one_le_defect (W : ValuationSubring L) : 1 ≤ defect K W := by
  have he := ramificationIndex_pos K W
  have hf := inertiaDegree_pos K W
  rw [defect, one_le_div (by positivity)]
  exact_mod_cast ramificationIndex_mul_inertiaDegree_le_finrank K W

/-- A finite set of distinct extensions of `v` to `L` has at most `[L : K]` elements. -/
theorem card_le_finrank_of_isExtension (V : ValuationSubring K) (t : Finset (ValuationSubring L))
    (ht : ∀ W ∈ t, IsExtension V W) : t.card ≤ Module.finrank K L :=
  calc t.card = ∑ _W : t, 1 := by simp
    _ ≤ ∑ W : t, ramificationIndex K (W : ValuationSubring L) *
          inertiaDegree K (W : ValuationSubring L) :=
        Finset.sum_le_sum fun W _ =>
          Nat.succ_le_of_lt (Nat.mul_pos (ramificationIndex_pos K _) (inertiaDegree_pos K _))
    _ ≤ Module.finrank K L :=
        sum_ramificationIndex_mul_inertiaDegree_le_finrank_of_injective V (fun W : t => W.1)
          Subtype.val_injective fun W => ht W W.2

/-- **Theorem 4.4.3, finiteness.** For `L / K` finite, `v` has only finitely many extensions to `L`. -/
theorem finite_setOf_isExtension (V : ValuationSubring K) :
    {W : ValuationSubring L | IsExtension V W}.Finite := by
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h (Module.finrank K L + 1)
  have := card_le_finrank_of_isExtension V t fun W hW => ht hW
  omega

/-- For `L / K` finite, `v` has at most `[L : K]` extensions to `L`. -/
theorem ncard_setOf_isExtension_le (V : ValuationSubring K) :
    {W : ValuationSubring L | IsExtension V W}.ncard ≤ Module.finrank K L := by
  have hfin := finite_setOf_isExtension (L := L) V
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_le_finrank_of_isExtension V hfin.toFinset fun W hW => hfin.mem_toFinset.mp hW

/-- **Theorem 4.4.3, the fundamental inequality.** Let `(K, v)` be a valued field and `L / K` a finite extension, and let `w_1, ..., w_g` be the extensions of `v` to `L`. Then `∑ e(w_i / v) f(w_i / v) ≤ [L : K]`. -/
theorem sum_ramificationIndex_mul_inertiaDegree_le_finrank (V : ValuationSubring K) :
    ∑ W ∈ (finite_setOf_isExtension (L := L) V).toFinset,
      ramificationIndex K W * inertiaDegree K W ≤ Module.finrank K L := by
  have hfin := finite_setOf_isExtension (L := L) V
  rw [← Finset.sum_coe_sort hfin.toFinset]
  exact sum_ramificationIndex_mul_inertiaDegree_le_finrank_of_injective V
    (fun W : hfin.toFinset => (W : ValuationSubring L)) Subtype.val_injective
    fun W => hfin.mem_toFinset.mp W.2

end Index

section Equality

/-- **Theorem 4.4.3, the case of equality**, Appendix A.4.5 [Ser79, Chapter I, Section 4, Propositions 8 and 10]. Let `L / K` be finite, let `O_v` be a discrete valuation ring of `K`, and let the integral closure of `O_v` in `L` be a finite `O_v`-module. Then `∑ e(w_i / v) f(w_i / v) = [L : K]`, the sum over the extensions `w_i` of `v` to `L`. The book cites it. This is a definition of a proposition. -/
def FundamentalEquality : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (V : ValuationSubring K) [IsDiscreteValuationRing V] [Algebra V L] [IsScalarTower V K L],
    Module.Finite V (integralClosure V L) →
      ∑ W ∈ (finite_setOf_isExtension (L := L) V).toFinset,
        ramificationIndex K W * inertiaDegree K W = Module.finrank K L

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Theorem 4.4.3, the case of equality for separable extensions.** Let `O_v` be a discrete valuation ring of `K` and `L / K` finite and separable. Given the named input `FundamentalEquality`, `∑ e(w_i / v) f(w_i / v) = [L : K]`. The integral closure of `O_v` in `L` is a finite `O_v`-module by Mathlib (`IsIntegralClosure.finite`). -/
theorem sum_ramificationIndex_mul_inertiaDegree_eq_finrank_of_isSeparable
    (h : FundamentalEquality.{u, v}) [Algebra.IsSeparable K L] (V : ValuationSubring K)
    [IsDiscreteValuationRing V] [Algebra V L] [IsScalarTower V K L] :
    ∑ W ∈ (finite_setOf_isExtension (L := L) V).toFinset,
      ramificationIndex K W * inertiaDegree K W = Module.finrank K L :=
  h K L V (IsIntegralClosure.finite V K L (integralClosure V L))

end Equality

end Singularity.Monomialization
