/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Fundamental
import Singularity.Valuation.DefectlessBestApproximation

/-!
# Valuation bases and best approximation

Lemma 4.4.7 and Corollary 4.4.8 of Volume 10 of the handbook, for the ramification index and the inertia degree of Definition 4.4.1 (`Singularity.Monomialization.ramificationIndex`, `Singularity.Monomialization.inertiaDegree`).

Let `(L, w) / (K, v)` be a finite extension with `e f = [L : K]`. Choose `a_1, ..., a_e ∈ L^×` whose values represent the cosets of `Γ_v` in `Γ_w`, and `b_1, ..., b_f ∈ O_w` whose residues form a basis of `κ_w` over `κ_v`. Lemma 4.4.7 says that the products `a_i b_j` form a basis of `L` over `K`, and that the value of `∑ c_ij a_i b_j` is the smallest of the values `v(c_ij) + w(a_i)`. Corollary 4.4.8 says that over a defectless extension each `a ∈ L` has a best approximation in `K`.

Both are translations of results of Volume 3 of the handbook, proved in `Singularity/Valuation/Extension/RamificationResidueBound.lean`, `Singularity/Valuation/DefectlessDistance.lean` and `Singularity/Valuation/DefectlessBestApproximation.lean` for a subgroup `H` of the value group and a field `F` mapping to the residue field. Here `H` is the image `Γ_v` of the value group of `K` (`Singularity.Monomialization.valueGroupImage`) and `F` is the image `κ_v` of the residue field of `K` (`Singularity.Monomialization.residueImage`).

## Main results

* `Singularity.Monomialization.exists_basis_valuation_sum_eq`: Lemma 4.4.7, the valuation basis.
* `Singularity.Monomialization.exists_forall_valuation_sub_le_of_isDefectlessExtension`: Corollary 4.4.8, best approximation over a defectless extension.

## Choices

The valuations are multiplicative, as in Mathlib. The smallest additive value `min (v(c_ij) + w(a_i))` of Lemma 4.4.7 is the largest multiplicative value `w(c_ij a_i)`, and Lemma 4.4.7 gives a pair `p` at which it is reached. The best approximation `c_0` of Corollary 4.4.8, with `w(a - c_0) ≥ w(a - c)` in additive notation, has `w(a - c_0) ≤ w(a - c)` here.

"The values of the `a_i` represent the cosets" is the statement that `i ↦ w(a_i) Γ_v` is a bijection onto `Γ_w / Γ_v`. The residues of the `b_j` are given as a basis of `κ_w` over the image `κ_v` of the residue field of `K`.

Corollary 4.4.8 assumes in the book that `v` has exactly one extension `w` to `L`. The proof does not use this, and the statement here holds for each valuation ring `W` of `L` with `d(w / v) = 1`.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- **Lemma 4.4.7 (valuation independence).** Let `W` be a valuation ring of `L`, with restriction `v` to `K`, such that `e(w / v) f(w / v) = [L : K]`. Let `a_i ∈ L^×` have values that represent the cosets of `Γ_v` in `Γ_w`, and let `b_j ∈ O_w` have residues that form a basis of `κ_w` over `κ_v`. Then the products `a_i b_j` form a basis of `L` over `K`, and for all `c_ij ∈ K` the value `w(∑ c_ij a_i b_j)` is the largest of the values `w(c_ij a_i)`, which in the additive notation of the book is `min (v(c_ij) + w(a_i))`. -/
theorem exists_basis_valuation_sum_eq (W : ValuationSubring L)
    (hn : ramificationIndex K W * inertiaDegree K W = Module.finrank K L)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → Lˣ)
    (ha : Function.Bijective fun i =>
      (QuotientGroup.mk (unitsValuation W (a i)) : W.ValueGroupˣ ⧸ valueGroupImage K W))
    (b : κ → W) (β : Module.Basis κ (residueImage K W) (ResidueField W))
    (hb : ∀ j, residue W (b j) = β j) :
    ∃ B : Module.Basis (ι × κ) K L, (∀ q, B q = (a q.1 : L) * (b q.2 : L)) ∧
      ∀ c : ι × κ → K, ∃ p : ι × κ,
        W.valuation (∑ q, c q • B q) = W.valuation (algebraMap K L (c p) * a p.1) ∧
          ∀ q, W.valuation (algebraMap K L (c q) * a q.1) ≤
            W.valuation (algebraMap K L (c p) * a p.1) := by
  classical
  have hx := Singularity.valuation_mul_ne_of_injective_mk W (valueGroupImage K W)
    (mem_valueGroupImage W) (x := fun i => (a i : L)) (fun i => rfl) ha.injective
  have hli : LinearIndependent (residueImage K W) fun j => residue W (b j) := by
    rw [show (fun j => residue W (b j)) = ⇑β from funext hb]
    exact β.linearIndependent
  have hy := fun d hd hs j => Singularity.valuation_lt_one_of_linearIndependent_residue W
    (exists_algebraMap_residueImage_eq W) hli d hd hs j
  have hy0 : ∀ j, W.valuation (b j : L) ≤ 1 := fun j => W.valuation_le_one (b j)
  have hind := Singularity.linearIndependent_mul_of_valuation W (fun i => (a i).ne_zero) hx hy0 hy
  have hcard : Fintype.card (ι × κ) = Module.finrank K L := by
    rw [Fintype.card_prod, ← hn, ramificationIndex_eq_card, inertiaDegree,
      Module.finrank_eq_card_basis β, ← Nat.card_eq_fintype_card, Nat.card_eq_of_bijective _ ha]
  have : Nonempty ι := ha.surjective 1 |>.nonempty
  have : Nonempty κ := β.index_nonempty
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hind hcard, fun q => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank], fun c => ?_⟩
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Algebra.smul_def]
  exact Singularity.exists_valuation_sum_eq_max W hx hy0 hy c

/-- **Corollary 4.4.8 (best approximation).** Let `L / K` be finite and `W` a valuation ring of `L` with `d(w / v) = 1` over its restriction `v` to `K`. Then each `a ∈ L` has a best approximation in `K`: there is `c_0 ∈ K` with `w(a - c_0) ≤ w(a - c)` for all `c ∈ K`, that is, `w(a - c_0)` is the largest element of `w(a - K)` in the additive notation of the book. The book assumes that `v` has exactly one extension to `L`, which the proof does not use. -/
theorem exists_forall_valuation_sub_le_of_isDefectlessExtension [FiniteDimensional K L]
    (W : ValuationSubring L)
    (hd : IsDefectlessExtension K W) (a : L) :
    ∃ c₀ : K, ∀ c : K,
      W.valuation (a - algebraMap K L c₀) ≤ W.valuation (a - algebraMap K L c) := by
  by_cases ha : a ∈ Set.range (algebraMap K L)
  · obtain ⟨c₀, rfl⟩ := ha
    exact ⟨c₀, fun c => by simp⟩
  have he := ramificationIndex_pos K W
  have hf := inertiaDegree_pos K W
  have hn : ramificationIndex K W * inertiaDegree K W = Module.finrank K L := by
    rw [IsDefectlessExtension, defect, div_eq_one_iff_eq (by positivity)] at hd
    exact_mod_cast hd.symm
  rw [ramificationIndex_eq_card, inertiaDegree] at hn
  obtain ⟨c₀, -, hc₀⟩ := Singularity.exists_forall_valuation_sub_le_of_card_mul_finrank_eq W
    (valueGroupImage K W) (mem_valueGroupImage W) (exists_algebraMap_residueImage_eq W) hn a ha
  exact ⟨c₀, hc₀⟩

end Singularity.Monomialization
