/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.GaussFraction
import Singularity.Flows.Proof.Large.MonicValues
import Singularity.Flows.Proof.Large.NewtonApprox
import Singularity.Flows.Proof.Level.HullDefs

/-!
# A dense orthonormal family from a simple root

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), track T-D,
step D3. Let `s` be a Gauss point over `K'`, write `E = K' (s)`, and let `θ` be a simple root of an
integral monic polynomial over `E`. A field `K1` between `K' (s, θ)` and its closure then carries a
finite family `β` that is orthonormal over the values `G (s)` of polynomials over `K'` and whose
combinations, divided by unit values `h (s)`, are dense in `K1`. The family is `1, θ, ..., θ^(r-1)`
for the least degree `r` in which `θ` has a small integral monic value over `E`.

## Main results

* `Singularity.LargeField.IsDenseGaussBasis`: the property of the family `β`.
* `Singularity.LargeField.exists_eval_eq_of_mem_sup_closure_insert`: adjoining a root `θ` of a
  monic polynomial over `E` to `E` gives only the values `f (θ)` of polynomials `f` over `E`.
* `Singularity.LargeField.exists_isDenseGaussBasis`: the family exists.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField

variable {P : Type*} [Field P]

/-- **Adjoining an integral root gives polynomial values.** If `θ` is a root of a monic polynomial
with coefficients in `E = K' ⊔ closure S`, then every point of `K' ⊔ closure (insert θ S)` is
`f (θ)` for a polynomial `f` with coefficients in `E`. -/
theorem exists_eval_eq_of_mem_sup_closure_insert (K' : Subfield P) {S : Set P} {θ : P} {g : P[X]}
    (hg : g.Monic) (hgE : ∀ i, g.coeff i ∈ K' ⊔ Subfield.closure S) (hθ : g.eval θ = 0) {z : P}
    (hz : z ∈ K' ⊔ Subfield.closure (insert θ S)) :
    ∃ f : P[X], (∀ i, f.coeff i ∈ K' ⊔ Subfield.closure S) ∧ f.eval θ = z := by
  have hK : K' ≤ K' ⊔ Subfield.closure S := le_sup_left
  have hS : ∀ x ∈ S, x ∈ K' ⊔ Subfield.closure S := fun x hx =>
    le_sup_right (a := K') (Subfield.subset_closure hx)
  generalize K' ⊔ Subfield.closure S = E at hK hS hgE ⊢
  -- `θ` is integral over `E`, so `E⟮θ⟯` is the image of `aeval θ`.
  have hlift : g ∈ lifts (algebraMap E P) :=
    (lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hgE n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift hg
  have hint : IsIntegral E θ := ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, hθ]⟩
  have hle : K' ⊔ Subfield.closure (insert θ S) ≤ (IntermediateField.adjoin E {θ}).toSubfield := by
    refine sup_le (fun x hx => IntermediateField.algebraMap_mem _ (⟨x, hK hx⟩ : E))
      (Subfield.closure_le.2 ?_)
    rintro x (rfl | hx)
    · exact IntermediateField.mem_adjoin_simple_self _ _
    · exact IntermediateField.algebraMap_mem _ (⟨x, hS x hx⟩ : E)
  have hz' : z ∈ (IntermediateField.adjoin E {θ}).toSubalgebra :=
    (IntermediateField.mem_toSubalgebra _ _).2 ((IntermediateField.mem_toSubfield _ _).1 (hle hz))
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨q', rfl⟩ := (AlgHom.mem_range _).1 hz'
  refine ⟨q'.map E.subtype, fun i => ?_, ?_⟩
  · rw [coeff_map]
    exact (q'.coeff i).2
  · rw [eval_map, aeval_def]
    rfl

variable (w : Valuation P ℝ≥0) (K' K1 : Subfield P) {e : ℕ} (s : Fin e → P)

/-- **Dense orthonormal family.** The family `β` of integral points of `K1` is orthonormal over the
values at `s` of polynomials over `K'`: a combination `∑ G_j (s) β_j` is at least as large as every
coefficient of every `G_j`. It is dense: every point of `K1` is a limit of such combinations
divided by unit values `h (s)`, where `h` has integral coefficients. -/
def IsDenseGaussBasis {r : ℕ} (β : Fin r → P) : Prop :=
  (∀ i, β i ∈ K1 ∧ w (β i) ≤ 1) ∧
  (∀ (a : Fin r → MvPolynomial (Fin e) K') i I,
    w ((a i).coeff I : P) ≤ w (∑ j, MvPolynomial.aeval s (a j) * β j)) ∧
  ∀ x ∈ K1, ∀ ε : ℝ≥0, 0 < ε → ∃ (a : Fin r → MvPolynomial (Fin e) K')
    (h : MvPolynomial (Fin e) K'), (∀ d, w (h.coeff d : P) ≤ 1) ∧ w (MvPolynomial.aeval s h) = 1 ∧
      w (x - (∑ j, MvPolynomial.aeval s (a j) * β j) / MvPolynomial.aeval s h) < ε

variable {w K' K1 s}

/-- **A dense orthonormal family from a simple root.** Let `s` be a Gauss point over `K'` with
`|s_i| ≤ 1`, and `θ` a simple root (`|g' (θ)| = 1`) of an integral monic `g` over `E = K' (s)`. A
field `K1` containing `K' (s, θ)` and inside its closure has a dense orthonormal family. -/
theorem exists_isDenseGaussBasis (H : IsGaussPoint w K' s) (hs : ∀ i, w (s i) ≤ 1)
    {θ : P} {g : P[X]} (hg : g.Monic)
    (hco : ∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s) ∧ w (g.coeff i) ≤ 1)
    (hθ : g.eval θ = 0) (hder : w ((derivative g).eval θ) = 1)
    (hle : K' ⊔ Subfield.closure (insert θ (Set.range s)) ≤ K1)
    (hcl : (K1 : Set P) ⊆
      Polydisc.valuedClosure w ↑(K' ⊔ Subfield.closure (insert θ (Set.range s)))) :
    ∃ (r : ℕ) (β : Fin r → P), IsDenseGaussBasis w K' K1 s β := by
  have hθ1 : w θ ≤ 1 := valuation_le_of_isRoot (w := w) hg le_rfl (fun i => (hco i).2) hθ
  -- The least degree `r` with a small integral monic value. It is positive, so `β 0 = 1`.
  obtain ⟨r, hr0, -, ⟨c, hcE, hcθ⟩, hmin⟩ := exists_minimal_hasSmallMonicValue hg hco hθ
  have hon : ∀ f : P[X], f.natDegree < r → (∀ i, f.coeff i ∈ K' ⊔ Subfield.closure (Set.range s)) →
      ∀ i, w (f.coeff i) ≤ w (f.eval θ) := fun f hf hfE i =>
    valuation_coeff_le_valuation_eval hθ1 hmin hf hfE i
  have haE : ∀ a : MvPolynomial (Fin e) K',
      MvPolynomial.aeval s a ∈ K' ⊔ Subfield.closure (Set.range s) := fun a =>
    mem_sup_closure_range_iff.2 ⟨a, 1, by rw [map_one, div_one]⟩
  refine ⟨r, fun i => θ ^ (i : ℕ), fun i => ⟨?_, ?_⟩, fun a i I => ?_, fun x hx ε hε => ?_⟩
  · exact pow_mem (hle (le_sup_right (a := K')
      (Subfield.subset_closure (Set.mem_insert θ _)))) _
  · rw [map_pow]
    exact pow_le_one₀ zero_le hθ1
  · exact (H (a i) I).trans (valuation_le_valuation_sum_pow hθ1 hmin r le_rfl
      (fun j => MvPolynomial.aeval s (a j)) (fun j => haE (a j)) i)
  -- The monic polynomial of degree `r` with small value at `θ`.
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : P[X], g₀ = X ^ r + ∑ i : Fin r, C (c i) * X ^ (i : ℕ) := ⟨_, rfl⟩
  have hdeg : degree (∑ i : Fin r, C (c i) * X ^ (i : ℕ)) < degree ((X : P[X]) ^ r) :=
    (degree_sum_fin_lt c).trans_eq (degree_X_pow r).symm
  have hg₀m : g₀.Monic := hg₀ ▸ monic_X_pow_add (degree_sum_fin_lt c)
  have hg₀r : g₀.natDegree = r := by
    rw [hg₀, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  have hg₀E : ∀ n, g₀.coeff n ∈ K' ⊔ Subfield.closure (Set.range s) ∧ w (g₀.coeff n) ≤ 1 := by
    intro n
    refine mem_integerSubring.1 ?_
    rw [hg₀, coeff_add, coeff_X_pow, finsetSum_coeff]
    refine add_mem ?_ (sum_mem fun i _ => ?_)
    · split_ifs
      exacts [one_mem _, zero_mem _]
    · rw [coeff_C_mul_X_pow]
      split_ifs
      exacts [mem_integerSubring.2 (hcE i), zero_mem _]
  have hg₀θ : w (g₀.eval θ) < 1 := by
    simpa [hg₀, eval_finsetSum] using hcθ
  -- Approximate `x` in `K' (s, θ)`, then by the power span, then clear the denominators.
  obtain ⟨z, hz, hxz⟩ := hcl hx ε hε
  obtain ⟨f, hfE, rfl⟩ := exists_eval_eq_of_mem_sup_closure_insert K' hg (fun i => (hco i).1) hθ hz
  obtain ⟨ρ, hρr, hρE, hfρ⟩ := exists_natDegree_lt_valuation_eval_sub_lt hθ1 hr0 hon hg hco hθ hder
    hg₀m hg₀r hg₀E hg₀θ hfE hε
  obtain ⟨h, hh1, hh, ha⟩ := H.exists_common_unit_fraction hs (x := fun j : Fin r => ρ.coeff j)
    fun j => hρE j
  choose a ha using ha
  have hh0 : MvPolynomial.aeval s h ≠ 0 := fun h0 => by simp [h0] at hh
  have hρ :
      (∑ j, MvPolynomial.aeval s (a j) * θ ^ (j : ℕ)) / MvPolynomial.aeval s h = ρ.eval θ := by
    rw [eval_eq_sum_range' hρr, ← Fin.sum_univ_eq_sum_range (fun i => ρ.coeff i * θ ^ i),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ha j, mul_right_comm, mul_div_cancel_right₀ _ hh0]
  refine ⟨a, h, hh1, hh, ?_⟩
  rw [hρ, ← sub_add_sub_cancel x (f.eval θ)]
  exact w.map_add_lt hxz hfρ

end Singularity.LargeField
