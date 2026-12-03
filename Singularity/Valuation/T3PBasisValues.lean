/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PIndependence
import Singularity.Valuation.IndependentValuesInCosets

/-!
# A `p`-basis with independent values

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves Steps 1 to 3 of the proof of Lemma 7.3.9 of Volume 9 of the handbook (Lemma 6.8.1): a `p`-basis stays a `p`-basis when we multiply its elements by nonzero `p`-th powers, and this moves the values to values that are linearly independent over `ℚ`.

## Main results

* `Singularity.T3PBasisValues.isPBasis_of_adjoin_eq_top_of_card_le`: if `L(B) = K` with `L = k K^p`, and `B` has at most as many elements as a `p`-basis, then `B` is a `p`-basis.
* `Singularity.T3PBasisValues.isPBasis_image_mul_pow`: Step 1 of the proof of Lemma 7.3.9. If `(c_i)` is a `p`-basis and each `w_i ≠ 0`, then `(c_i w_i^p)` is a `p`-basis. Step 2 of the proof of Lemma 7.3.10 uses the same fact.
* `Singularity.T3PBasisValues.exists_isPBasis_linearIndependent`: Steps 1 to 3 of the proof of Lemma 7.3.9. A `p`-basis `(c_i)` of a field `N` with `c_i ∈ F` can be changed to a `p`-basis `(c_i w_i^p)` of `N` whose values are linearly independent over `ℚ`.

## The proof

Let `L = k K^p`. Each `w^p` lies in `L`, so `L(c_i w_i^p) = L(c_i) = K`. A family that generates `K` over `L` has at most `p^n` monomials, and `[K : L] = p^n` when a `p`-basis has `n` elements. So the monomials are a basis. The values `ν(c_i) + p ν(w_i)` are chosen by `Singularity.exists_linearIndependent_add_nsmul_real`, which is Step 2 of the proof of Lemma 7.3.9.

## The scope

* The valuation is a map `ν : F → ℝ` with `ν(x y) = ν(x) + ν(y)` for `x, y ≠ 0`, and the value group `Γ` is given by the condition that each `γ ∈ Γ` is a value `ν(w)` with `w ≠ 0`. In the handbook, `N` is the completion `F̂`, and the family `c` comes from Lemma 7.2.3, part 2. This file does not prove Lemma 7.2.3.
* Lemma 7.3.10 and Theorem 7.3.12 are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3: Lemma 7.3.9 (Lemma 6.8.1), Steps 1 to 3 of the proof, and Lemma 7.3.10 (Lemma 6.8.2), Step 2 of the proof of part 1.
* The handbook, Volume 9, Section 6.8: Lemmas 6.8.1 and 6.8.2.
-/

namespace Singularity

namespace T3PBasisValues

open Singularity.Algebra Module

section Criterion

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]

/-- **A criterion for a `p`-basis** (Volume 9, Lemma 7.3.9, Step 1 of the proof, which is Lemma 6.8.1, of the handbook). Let `C` be a `p`-basis of `K` over `k`, and put `L = k K^p`. If `L(B) = K` and `B` has at most as many elements as `C`, then `B` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_of_adjoin_eq_top_of_card_le {B C : Finset K} (hC : IsPBasis k p C)
    (htop : IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K) = ⊤)
    (hcard : B.card ≤ C.card) : IsPBasis k p B := by
  have hF := finrank_pSubring_eq hC
  have : FiniteDimensional (pSubring (K := K) k p) K :=
    Module.finite_of_finrank_pos (by rw [hF]; exact pow_pos hp.out.pos _)
  have hB : finrank (pSubring (K := K) k p)
      (IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K)) = p ^ C.card := by
    rw [htop, IntermediateField.finrank_top', hF]
  have hle := finrank_adjoin_le (k := k) (p := p) B
  rw [hB] at hle
  have hcard' : B.card = C.card :=
    le_antisymm hcard ((pow_le_pow_iff_right₀ hp.out.one_lt).mp hle)
  refine ⟨(isPIndependent_iff_finrank (k := k) (p := p) B).mpr (by rw [hB, hcard']), ?_⟩
  rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, htop]
  simp

/-- A `p`-basis `B` of `K` over `k` generates `K` over `L = k K^p`. -/
theorem adjoin_eq_top_of_isPBasis {B : Finset K} (hB : IsPBasis k p B) :
    IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K) = ⊤ := by
  have h := hB.2
  rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring] at h
  rw [eq_top_iff]
  intro x _
  exact h (Submodule.mem_top (x := x))

/-- **Rescaling keeps a `p`-basis** (Volume 9, Lemma 7.3.9, Step 1 of the proof, which is Lemma 6.8.1, and Lemma 7.3.10, Step 2 of the proof of part 1, which is Lemma 6.8.2, of the handbook). Let `(c_i)` be an injective family whose image is a `p`-basis of `K` over `k`, and let each `w_i ≠ 0`. Then the image of `(c_i w_i^p)` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_image_mul_pow [DecidableEq K] {ι : Type*} [Fintype ι] {c : ι → K}
    (hc : Function.Injective c) (hB : IsPBasis k p (Finset.univ.image c)) (w : ι → K)
    (hw : ∀ i, w i ≠ 0) : IsPBasis k p (Finset.univ.image fun i => c i * w i ^ p) := by
  refine isPBasis_of_adjoin_eq_top_of_card_le hB ?_ ?_
  · rw [eq_top_iff, ← adjoin_eq_top_of_isPBasis hB, IntermediateField.adjoin_le_iff]
    rintro _ hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    set E := IntermediateField.adjoin (pSubring (K := K) k p)
      ((Finset.univ.image fun i => c i * w i ^ p : Finset K) : Set K)
    have hw' : w i ^ p ∈ E :=
      E.algebraMap_mem (⟨w i ^ p, pow_mem_pSubring _⟩ : pSubring (K := K) k p)
    have hcw : c i * w i ^ p ∈ E :=
      IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have e : c i = c i * w i ^ p * (w i ^ p)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hw i)), mul_one]
    rw [SetLike.mem_coe, e]
    exact E.mul_mem hcw (E.inv_mem hw')
  · rw [Finset.card_image_of_injective _ hc]
    exact Finset.card_image_le

end Criterion

section Values

variable {k F N : Type*} [Field k] [Field F] [Field N] [Algebra k N] [Algebra F N] {p : ℕ}
  [hp : Fact p.Prime]

/-- The value of a power is a multiple of the value. -/
theorem map_pow_of_add (ν : F → ℝ) (hν : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y)
    {w : F} (hw : w ≠ 0) (n : ℕ) : ν (w ^ n) = n • ν w := by
  induction n with
  | zero =>
    have h := hν 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, zero_smul]
    linarith
  | succ n ih =>
    rw [pow_succ, hν _ _ (pow_ne_zero _ hw) hw, ih, succ_nsmul]

/-- **A `p`-basis with independent values** (Volume 9, Lemma 7.3.9, Steps 1 to 3 of the proof, which is Lemma 6.8.1, of the handbook). Let `ν : F → ℝ` be additive on nonzero elements, and let each element of the subgroup `Γ` be a value `ν(w)` with `w ≠ 0`. Let `Γ` contain `m` elements that are linearly independent over `ℚ`, and let `d ≤ m`. Let `c_1, …, c_d ∈ F` be nonzero, with `c` injective, such that their images form a `p`-basis of `N` over `k`. Then there are nonzero `w_1, …, w_d ∈ F` such that the images of `b_i = c_i w_i^p` form a `p`-basis of `N` over `k` and the values `ν(b_1), …, ν(b_d)` are linearly independent over `ℚ`. -/
theorem exists_isPBasis_linearIndependent [DecidableEq N] (ν : F → ℝ)
    (hν : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y) {Γ : AddSubgroup ℝ}
    (hΓ : ∀ γ ∈ Γ, ∃ w : F, w ≠ 0 ∧ ν w = γ) {m d : ℕ} {e : Fin m → ℝ} (he : ∀ i, e i ∈ Γ)
    (hli : LinearIndependent ℚ e) (hdm : d ≤ m) {c : Fin d → F} (hc0 : ∀ i, c i ≠ 0)
    (hc : Function.Injective c)
    (hB : IsPBasis k p (Finset.univ.image fun i => algebraMap F N (c i))) :
    ∃ w : Fin d → F, (∀ i, w i ≠ 0) ∧
      IsPBasis k p (Finset.univ.image fun i => algebraMap F N (c i * w i ^ p)) ∧
        LinearIndependent ℚ (fun i => ν (c i * w i ^ p)) := by
  obtain ⟨g, hgΓ, hgli⟩ :=
    exists_linearIndependent_add_nsmul_real (n := p) hp.out.ne_zero he hli hdm (fun i => ν (c i))
  choose w hw0 hwν using fun i => hΓ (g i) (hgΓ i)
  refine ⟨w, hw0, ?_, ?_⟩
  · have h := isPBasis_image_mul_pow ((algebraMap F N).injective.comp hc) hB
      (fun i => algebraMap F N (w i)) (fun i => (map_ne_zero _).mpr (hw0 i))
    simpa only [Function.comp_apply, map_mul, map_pow] using h
  · convert hgli using 2 with i
    rw [hν _ _ (hc0 i) (pow_ne_zero _ (hw0 i)), map_pow_of_add ν hν (hw0 i), hwν]

end Values

end T3PBasisValues

end Singularity
