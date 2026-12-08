/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Multiplicativity
import Singularity.Monomialization.Valuation.Ramification

/-!
# Tame extensions are defectless

Corollary 4.5.4 of Volume 10 of the handbook. Let `(K, v)` be henselian and `L / K` a finite Galois extension, with the extension `w` of `v` to `L`. The extension is tame if its ramification group `G^V` is trivial (Definition 4.5.2), that is, `L = K^V`. Then `[L : K] = e f`, the ramification index `e` is prime to the residue characteristic, and `κ_w / κ_v` is separable.

## Main definitions

* `Singularity.Monomialization.IsTame K W`: Definition 4.5.2, the ramification group `G^V` of `w` is trivial.

## Main results

* `Singularity.Monomialization.ramificationField_eq_top`: if `G^V = 1`, then `K^V = L`.
* `Singularity.Monomialization.IsTame.finrank_eq`, `Singularity.Monomialization.IsTame.coprime_ramificationIndex` and `Singularity.Monomialization.IsTame.isSeparable_residueField`: Corollary 4.5.4, from the named input `RamificationTheory` of Theorem 4.5.3.

## The proof

The proof is the book's. Since `L = K^V`, Theorem 4.5.3 gives `d(K^V / K) = 1`, that `Γ_{K^V} / Γ_v` has order prime to `p`, and that the residue field of `K^V` is separable over `κ_v`. The field `K^V` is `L` itself, so `Γ_{K^V} = Γ_w` and the residue field of `K^V` is `κ_w`.

## Choices

Theorem 4.5.3 is about the restriction of `w` to the intermediate field `K^V`, a field different from `L` in Lean even when `K^V = L`. The step from `K^V` to `L` is Proposition 4.4.5 for `K ⊆ K^V ⊆ L` (`ramificationIndex_mul`, `inertiaDegree_mul` and `defect_mul`): `[L : K^V] = 1`, so `e(L / K^V) = f(L / K^V) = 1` by the fundamental inequality.
-/

open IsLocalRing

universe u

namespace Singularity.Monomialization

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

variable (K) in
/-- **Definition 4.5.2, tame extensions.** Over a henselian field, a Galois extension `L / K` with the extension `w` of `v` is tame if the ramification group `G^V` of `w` is trivial, that is, `L = K^V`. -/
def IsTame (W : ValuationSubring L) : Prop :=
  ramificationGroup K W = ⊥

/-- If the ramification group `G^V` is trivial, then the ramification field `K^V` is `L`. -/
theorem ramificationField_eq_top {W : ValuationSubring L} (hW : IsTame K W) :
    ramificationField K W = ⊤ := by
  rw [ramificationField, show ramificationGroup K W = ⊥ from hW]
  exact IntermediateField.fixedField_bot

section Corollary

variable [FiniteDimensional K L] {V : ValuationSubring K} {W : ValuationSubring L}

/-- Over a tame extension, `e(L / K^V) = f(L / K^V) = 1`, since `[L : K^V] = 1`. -/
theorem IsTame.ramificationIndex_mul_inertiaDegree_eq_one (hW : IsTame K W) :
    ramificationIndex (ramificationField K W) W = 1 ∧ inertiaDegree (ramificationField K W) W = 1 := by
  have h1 : Module.finrank (ramificationField K W) L = 1 := by
    rw [ramificationField_eq_top hW]
    exact IntermediateField.finrank_top
  have hle := ramificationIndex_mul_inertiaDegree_le_finrank (ramificationField K W) W
  have he := ramificationIndex_pos (ramificationField K W) W
  have hf := inertiaDegree_pos (ramificationField K W) W
  rw [h1] at hle
  exact mul_eq_one.mp (le_antisymm hle (Nat.mul_pos he hf))

/-- **Corollary 4.5.4, `[L : K] = e f`.** Let `(K, v)` be henselian with residue characteristic exponent `p`, and `L / K` finite Galois and tame for the extension `w` of `v`. Given the named input `RamificationTheory`, `L / K` is defectless. -/
theorem IsTame.isDefectlessExtension [IsGalois K L] (hR : RamificationTheory.{u})
    (hV : IsHenselian V) (p : ℕ) [ExpChar (ResidueField V) p] (hW : IsExtension V W) (hT : IsTame K W) :
    IsDefectlessExtension K W := by
  obtain ⟨hd, -⟩ := hR K L V hV p W hW
  obtain ⟨he, hf⟩ := hT.ramificationIndex_mul_inertiaDegree_eq_one
  have hd' : defect (ramificationField K W) W = 1 := by
    rw [defect, he, hf, ramificationField_eq_top hT, IntermediateField.finrank_top]
    norm_num
  have hd'' : defect K (W.comap (algebraMap (ramificationField K W) L)) = 1 := hd
  rw [IsDefectlessExtension, defect_mul (L := ramificationField K W) K W, hd', hd'', mul_one]

/-- **Corollary 4.5.4, `[L : K] = e f`**, as an equality of natural numbers. -/
theorem IsTame.finrank_eq [IsGalois K L] (hR : RamificationTheory.{u})
    (hV : IsHenselian V) (p : ℕ) [ExpChar (ResidueField V) p] (hW : IsExtension V W) (hT : IsTame K W) :
    Module.finrank K L = ramificationIndex K W * inertiaDegree K W := by
  have hd := hT.isDefectlessExtension hR hV p hW
  have he := ramificationIndex_pos K W
  have hf := inertiaDegree_pos K W
  rw [IsDefectlessExtension, defect, div_eq_one_iff_eq (by positivity)] at hd
  exact_mod_cast hd

/-- **Corollary 4.5.4, `e` is prime to `p`.** Let `(K, v)` be henselian with residue characteristic exponent `p`, and `L / K` finite Galois and tame for the extension `w` of `v`. Given the named input `RamificationTheory`, the ramification index `e(w / v)` is prime to `p`. -/
theorem IsTame.coprime_ramificationIndex [IsGalois K L] (hR : RamificationTheory.{u})
    (hV : IsHenselian V) (p : ℕ) [ExpChar (ResidueField V) p] (hW : IsExtension V W) (hT : IsTame K W) :
    Nat.Coprime (ramificationIndex K W) p := by
  obtain ⟨-, -, -, -, hc, -⟩ := hR K L V hV p W hW
  have htop : valueGroupImage (ramificationField K W) W = ⊤ := by
    rw [← Subgroup.index_eq_one, Subgroup.index_eq_card, ← ramificationIndex_eq_card]
    exact hT.ramificationIndex_mul_inertiaDegree_eq_one.1
  rwa [htop, Subgroup.relIndex_top_right, Subgroup.index_eq_card, ← ramificationIndex_eq_card] at hc

/-- **Corollary 4.5.4, `κ_w / κ_v` is separable.** Let `(K, v)` be henselian with residue characteristic exponent `p`, and `L / K` finite Galois and tame for the extension `w` of `v`. Given the named input `RamificationTheory`, the residue field `κ_w` is separable over the image `κ_v` of the residue field of `K`. -/
theorem IsTame.isSeparable_residueField [IsGalois K L] (hR : RamificationTheory.{u})
    (hV : IsHenselian V) (p : ℕ) [ExpChar (ResidueField V) p] (hW : IsExtension V W) (hT : IsTame K W) :
    Algebra.IsSeparable (residueImage K W) (ResidueField W) := by
  obtain ⟨-, -, -, -, -, hs⟩ := hR K L V hV p W hW
  refine ⟨fun x => hs x ?_⟩
  obtain ⟨b, rfl⟩ := residue_surjective x
  have hb : (b : L) ∈ ramificationField K W := by
    rw [ramificationField_eq_top hT]
    exact IntermediateField.mem_top
  exact Subfield.subset_closure ⟨b, ⟨⟨b, hb⟩, rfl⟩, rfl⟩

end Corollary

end Singularity.Monomialization
