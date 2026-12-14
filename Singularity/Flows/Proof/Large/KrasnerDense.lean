/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Monomialization.Induction.ContinuityOfRoots
import Singularity.Valuation.T3Krasner
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# Krasner's lemma over the closure of a subfield

For the stability step of Statement F (#1434), a separable element `θ` over the closure `Kc` of a subfield `C` of `P` has to be replaced by a root `t` of a monic polynomial with coefficients in `C`, without changing the field `Kc(θ)`, and with that polynomial irreducible over `Kc`.

## The proof

Let `μ` be the minimal polynomial of `θ` over `Kc` and `n` its degree. Take `δ` below the distances from `θ` to its other conjugates. Approximate each coefficient of `μ` by an element of `C`, so that the monic `G` has `‖μ - G‖ max(1, |θ|)^n < δ^n`. By the continuity of roots (`Singularity.Monomialization.exists_isRoot_valuation_sub_pow_le`), `G` has a root `t` with `|t - θ| < δ`. Krasner's lemma with degrees (`Singularity.T3Krasner.adjoin_eq_adjoin_of_isHenselianIn`) gives `Kc(t) = Kc(θ)`, since the minimal polynomial of `t` divides `G`. Then that minimal polynomial has degree `n`, so it is `G`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial IntermediateField

namespace Singularity.LargeField

variable {P : Type*} [Field P] [Valued P ℝ≥0]

/-- **The conjugates are separated.** Let `θ` be integral over a subfield `K` of `P`. Then some `δ > 0` is at most `|θ - θ'|` for each conjugate `θ' ≠ θ` of `θ` over `K`: the conjugates are among the finitely many roots of the minimal polynomial. -/
theorem exists_pos_le_valuation_sub_of_isConjRoot (K : Subfield P) {θ : P} (hθ : IsIntegral K θ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ θ', IsConjRoot K θ θ' → θ ≠ θ' → δ ≤ Valued.v (θ - θ') := by
  classical
  set S := ((minpoly K θ).aroots P).toFinset.erase θ
  have hS : ∀ θ', IsConjRoot K θ θ' → θ ≠ θ' → θ' ∈ S := fun θ' h hne => by
    rw [Finset.mem_erase, Multiset.mem_toFinset, mem_aroots]
    exact ⟨Ne.symm hne, minpoly.ne_zero hθ, h.aeval_eq_zero⟩
  rcases S.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun θ' h hne => absurd (hS θ' h hne) (by simp [h0])⟩
  obtain ⟨b, hb, hmin⟩ := S.exists_min_image (fun x => Valued.v (θ - x)) hne
  refine ⟨Valued.v (θ - b), ?_, fun θ' h hne => hmin θ' (hS θ' h hne)⟩
  rw [pos_iff_ne_zero, Valuation.ne_zero_iff, sub_ne_zero]; exact (Finset.ne_of_mem_erase hb).symm

variable [(Valued.v : Valuation P ℝ≥0).IsNontrivial]

/-- **Approximation of the coefficients.** Let `μ` be a monic polynomial over `P` whose coefficients lie in the closure of a subfield `C`, and let `ε > 0`. Then some monic `G` of the same degree with coefficients in `C` has Gauss norm `‖μ - G‖ < ε`. -/
theorem exists_monic_coeff_mem_gaussNorm_sub_lt (C : Subfield P) {μ : P[X]} (hμ : μ.Monic)
    (hμC : ∀ i, μ.coeff i ∈ C.topologicalClosure) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ G : P[X], G.Monic ∧ G.natDegree = μ.natDegree ∧ (∀ i, G.coeff i ∈ C) ∧
      Monomialization.gaussNorm Valued.v 1 (μ - G) < ε := by
  classical
  choose c hcC hc using fun i => T3PDegreeAtMostM.mem_closure_iff_valuation.1
    (show μ.coeff i ∈ closure (C : Set P) from hμC i) ε hε
  set n := μ.natDegree
  set D : P[X] := ∑ i ∈ Finset.range n, Polynomial.C (μ.coeff i - c i) * X ^ i
  have hD : ∀ m, D.coeff m = if m < n then μ.coeff m - c m else 0 := fun m => by
    simp only [D, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  have hDdeg : D.degree < μ.degree := by
    rw [degree_eq_natDegree hμ.ne_zero, degree_lt_iff_coeff_zero]
    intro m hm
    simp only [hD, ite_eq_right_iff]
    exact fun h => absurd h (not_lt.2 hm)
  refine ⟨μ - D, hμ.sub_of_left hDdeg, natDegree_eq_of_degree_eq
    (degree_sub_eq_left_of_degree_lt hDdeg), fun i => ?_, ?_⟩
  · rw [coeff_sub, hD]
    split_ifs with hi
    · rw [sub_sub_cancel]; exact hcC i
    · rw [sub_zero]
      rcases (not_lt.1 hi).eq_or_lt with h | h
      · rw [← h, hμ.coeff_natDegree]; exact C.one_mem
      · rw [coeff_eq_zero_of_natDegree_lt h]; exact C.zero_mem
  · rw [sub_sub_cancel, Monomialization.gaussNorm, Finset.sup_lt_iff (by rwa [bot_eq_zero'])]
    intro m _
    rw [one_pow, mul_one, hD]
    split_ifs
    exacts [hc m, by rwa [map_zero]]

variable [IsAlgClosed P]

/-- **Krasner's lemma over the closure of a subfield.** Let `P` be algebraically closed, let `C` be a subfield of `P` with closure `Kc`, and let conjugates over `Kc` have the same value. Let `θ` be separable over `Kc`. Then some monic `G` with coefficients in `C` has a root `t` with `Kc(t) = Kc(θ)`, and `G` is the image of the minimal polynomial of `t` over `Kc`, so it is irreducible over `Kc`.

For a large valued field `(P, v)` (`Singularity.IsLargeValuedField`), the field `isAlgClosed` gives `IsAlgClosed P`, as `Singularity.T3Krasner` needs, and `Valued.mk' v` gives the valued instance. The field `surjective` makes `v` nontrivial, and `isSphericallyComplete` gives the hypothesis on `Kc`, as in the corollary below. -/
theorem exists_monic_coeff_mem_adjoin_eq (C : Subfield P)
    (hH : T3AxSenTate.IsHenselianIn C.topologicalClosure) {θ : P}
    (hθ : IsSeparable C.topologicalClosure θ) :
    ∃ G : P[X], G.Monic ∧ (∀ i, G.coeff i ∈ C) ∧ ∃ t, G.IsRoot t ∧
      C.topologicalClosure⟮t⟯ = C.topologicalClosure⟮θ⟯ ∧
      (minpoly C.topologicalClosure t).map (algebraMap C.topologicalClosure P) = G := by
  set Kc := C.topologicalClosure
  have hθi := hθ.isIntegral
  set μ := (minpoly Kc θ).map (algebraMap Kc P)
  have hμ : μ.Monic := (minpoly.monic hθi).map _
  have hμdeg : μ.natDegree = (minpoly Kc θ).natDegree := (minpoly.monic hθi).natDegree_map _
  have hμC : ∀ i, μ.coeff i ∈ Kc := fun i => by rw [coeff_map]; exact ((minpoly Kc θ).coeff i).2
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_valuation_sub_of_isConjRoot Kc hθi
  set M := max 1 (Valued.v θ) ^ μ.natDegree
  have hM : 0 < M := pow_pos (lt_max_of_lt_left one_pos) _
  obtain ⟨G, hG, hGdeg, hGC, hGε⟩ :=
    exists_monic_coeff_mem_gaussNorm_sub_lt C hμ hμC (div_pos (pow_pos hδ μ.natDegree) hM)
  obtain ⟨t, ht, htθ⟩ := Monomialization.exists_isRoot_valuation_sub_pow_le Valued.v hμ hG
    hGdeg.symm (by rw [hGdeg, hμdeg]; exact (minpoly.natDegree_pos hθi).ne')
    (IsAlgClosed.splits G) (α := θ) (by rw [IsRoot, eval_map, ← aeval_def, minpoly.aeval])
  have hlt : Valued.v (θ - t) < δ := by
    rw [Valuation.map_sub_swap]
    refine lt_of_pow_lt_pow_left₀ μ.natDegree zero_le ?_
    rw [hGdeg] at htθ
    calc _ ≤ _ := htθ
      _ < δ ^ μ.natDegree / M * M := mul_lt_mul_of_pos_right hGε hM
      _ = _ := div_mul_cancel₀ _ hM.ne'
  obtain ⟨Gk, hGkmap, hGkdeg, hGkm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap Kc P) G).2 fun i =>
      Set.mem_range.2 ⟨⟨G.coeff i, Subfield.le_topologicalClosure C (hGC i)⟩, rfl⟩) hG
  have hGk0 : aeval t Gk = 0 := by rw [aeval_def, eval₂_eq_eval_map, hGkmap]; exact ht
  have hti : IsIntegral Kc t := ⟨Gk, hGkm, by rwa [aeval_def] at hGk0⟩
  have hdvd : minpoly Kc t ∣ Gk := minpoly.dvd Kc t hGk0
  have hle : (minpoly Kc t).natDegree ≤ (minpoly Kc θ).natDegree := by
    rw [← hμdeg, ← hGdeg, ← hGkdeg]; exact natDegree_le_of_dvd hdvd hGkm.ne_zero
  have heq : Kc⟮θ⟯ = Kc⟮t⟯ := T3Krasner.adjoin_eq_adjoin_of_isHenselianIn hH hθ hti
    (fun θ' h hne => hlt.trans_le (hsep θ' h hne)) hle
  have hfin : (minpoly Kc t).natDegree = (minpoly Kc θ).natDegree := by
    rw [← adjoin.finrank hti, ← adjoin.finrank hθi, heq]
  refine ⟨G, hG, hGC, t, ht, heq.symm, ?_⟩
  rw [← hGkmap, eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hti) hGkm hdvd
    (by rw [hGkdeg, hGdeg, hμdeg, hfin])]

/-- **Krasner's lemma over the closure, spherically complete case.** If `P` is spherically complete, then conjugates over the closure of each subfield have the same value (`Singularity.Arc.isHenselianIn_topologicalClosure`), so `exists_monic_coeff_mem_adjoin_eq` applies with no hypothesis on the closure. -/
theorem exists_monic_coeff_mem_adjoin_eq_of_isSphericallyComplete
    (hsc : IsSphericallyComplete (Valued.v : Valuation P ℝ≥0)) (C : Subfield P) {θ : P}
    (hθ : IsSeparable C.topologicalClosure θ) :
    ∃ G : P[X], G.Monic ∧ (∀ i, G.coeff i ∈ C) ∧ ∃ t, G.IsRoot t ∧
      C.topologicalClosure⟮t⟯ = C.topologicalClosure⟮θ⟯ ∧
      (minpoly C.topologicalClosure t).map (algebraMap C.topologicalClosure P) = G :=
  exists_monic_coeff_mem_adjoin_eq C (Arc.isHenselianIn_topologicalClosure hsc C) hθ

end Singularity.LargeField
