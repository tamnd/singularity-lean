/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3AxSenTate
import Mathlib.FieldTheory.Relrank
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# The closure of an algebraic closure bounds the `p`-degree

This file is part of the Lean work on Target T3 (milestone S11, issue #673), step B5 of the proof tree, the case `d ≤ m`. It proves Theorem 7.2.12 (Theorem 6.8.9) and Corollary 7.2.13 (Corollary 6.8.10) of Volume 9 of the handbook. Let `k` be a perfect field, let `z = (z_1, ..., z_m)`, and let `K = k(z)`. If a field `F` is in the closure of the algebraic closure of `K`, then the closure of `F` has a `p`-degree at most `p ^ m`.

The fields are subfields of one algebraically closed complete valued field `Ω` of characteristic `p` with values in `ℝ≥0`. The closures are closures in `Ω`. The field `k(z)` is `genField k z`, the subfield of `Ω` that `k` and the `z_i` generate. The algebraic closure of `K` in `Ω` is `algClosure K` (`Singularity.T3AxSenTate.algClosure`).

## Main results

* `Singularity.T3ClosurePDegree.pDegree_eq_of_relfinrank_ne_zero`: Volume 9, Lemma 6.2.1, of the handbook, for subfields of `Ω`. If `L` is finite over `K`, then `[L : L^p] = [K : K^p]`.
* `Singularity.T3ClosurePDegree.pDegree_genField_le`: if `k` is perfect, then `[k(z) : k(z)^p]` is finite and at most `p ^ m`.
* `Singularity.T3ClosurePDegree.finiteDimensional_and_pDegree_le_of_isIntegral`: if `M` is algebraic over `k(z)`, then `[M : M^p] ≤ p ^ m`.
* `Singularity.T3ClosurePDegree.isHenselianIn_of_isClosed`: a closed subfield of `Ω` with a valuation that is not trivial is henselian in the form `IsHenselianIn` (fact (F2)).
* `Singularity.T3ClosurePDegree.finiteDimensional_and_pDegree_closure_le`: Theorem 7.2.12 (Theorem 6.8.9). Let `H` be henselian, with `k ⊆ H`, `z_i ∈ H` and `H` in the closure of the algebraic closure of `k(z)`. Then `[Ĥ : Ĥ^p] ≤ p ^ m`.
* `Singularity.T3ClosurePDegree.finiteDimensional_and_pDegree_closure_le_of_subset`: Corollary 7.2.13 (Corollary 6.8.10). If `F ⊆ C_z` for some `z ∈ F^m`, then `[F̂ : F̂^p] ≤ p ^ m`, that is, `d ≤ m`.

## The proof

For Lemma 6.2.1, write `K^p` and `L^p` for the images of `K` and `L` under the Frobenius map of `Ω`. The tower law for `K^p ⊆ K ⊆ L` and for `K^p ⊆ L^p ⊆ L` gives `[K : K^p] [L : K] = [L^p : K^p] [L : L^p]`. The Frobenius map gives `[L^p : K^p] = [L : K]`, and so `[L : L^p] = [K : K^p]`. The field `k(z)` is `k(z)^p(z)`, since `k = k^p`, and each `z_i` is a root of `X ^ p - z_i ^ p`, so `[k(z) : k(z)^p] ≤ p ^ m`. A family in `M` that is linearly independent over `M^p` lies in a field `L = K(s)` that is finite over `K`, so it has at most `[L : L^p] = [K : K^p]` elements.

For Theorem 7.2.12, let `M = K̃ ∩ H`. Proposition 7.2.11 (`Singularity.T3AxSenTate.subset_closure_rootSet`) puts `H` in the closure of the perfect closure of `M`. The field `M` is algebraic over `K`, so `[M : M^p] ≤ p ^ m`. Lemma 7.2.3 (`Singularity.T3CompletionDegree.finiteDimensional_and_pDegree_le`) gives `[M̂ : M̂^p] ≤ [M : M^p]`, and Theorem 7.2.9 (`Singularity.T3PDegreeAtMostM.finiteDimensional_and_pDegree_le`) for `M̂ ⊆ Ĥ` gives `[Ĥ : Ĥ^p] ≤ [M̂ : M̂^p]`.

For Corollary 7.2.13, the handbook applies Theorem 7.2.12 to the henselization `F^h`. Here the proof applies it to the closure `F̂` of `F`. This field is complete, so it is henselian: the norm of `Ω` on the algebraic closure of `F̂` is the spectral norm (`spectralNorm_unique_field_norm_ext`), and the spectral norm of `x` depends only on the minimal polynomial of `x`.

## The scope

* The handbook asks that the valuation is trivial on `k`. The proof here does not use this. It asks instead that the valuation of `H` is not trivial, and it shows from this that the valuation of `M` is not trivial.
* The field `F` of Corollary 7.2.13 is a subfield of `Ω`, and `F̂` is its closure in `Ω`. In the handbook `Ω` is the completion of an algebraic closure of `F̂`. The corollary does not ask that `F` is a function field.
* Theorem 7.3.12 (Theorem 6.8.3) is not proved here. Its proof needs Theorem 7.3.4, Proposition 7.3.7 and Lemma 7.3.10 of step B4.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: Theorem 7.2.12 (Theorem 6.8.9) and Corollary 7.2.13 (Corollary 6.8.10).
* The handbook, Volume 9, Lemma 6.2.1 and Section 6.8: the case `d ≤ m`.
* S. Bosch, U. Güntzer, R. Remmert, Non-Archimedean Analysis, Theorem 3.2.1/2 (the spectral norm).
-/

open scoped NNReal Polynomial

open Polynomial Module Singularity.T3CompletionDegree Singularity.T3PDegreeAtMostM
  Singularity.T3AxSenTate

namespace Singularity

namespace T3ClosurePDegree

section Frobenius

variable {Ω : Type*} [Field Ω]

/-- **The field `k(z)`.** The subfield of `Ω` that a subfield `k` and a finite family `z` generate. -/
def genField (k : Subfield Ω) {m : ℕ} (z : Fin m → Ω) : Subfield Ω :=
  Subfield.closure ((k : Set Ω) ∪ Set.range z)

/-- **The closure of `A ∪ insert t s`.** The field that `A`, `s` and `t` generate is the field that `A(s)` and `t` generate. -/
theorem closure_union_insert (A : Subfield Ω) (s : Set Ω) (t : Ω) :
    Subfield.closure ((A : Set Ω) ∪ insert t s) =
      Subfield.closure (insert t (Subfield.closure ((A : Set Ω) ∪ s) : Set Ω)) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro x (hx | rfl | hx)
    · exact Subfield.subset_closure
        (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inl hx)))
    · exact Subfield.subset_closure (Set.mem_insert _ _)
    · exact Subfield.subset_closure
        (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inr hx)))
  · rw [Subfield.closure_le]
    rintro x (rfl | hx)
    · exact Subfield.subset_closure (Or.inr (Set.mem_insert _ _))
    · exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.subset_insert _ _)) hx

/-- **The degree of a simple extension.** Let `t` be integral over a subfield `A` of `Ω`. Then the degree of `A(t)` over `A` is the degree of the minimal polynomial of `t` over `A`. -/
theorem relfinrank_closure_insert {A : Subfield Ω} {t : Ω} (ht : IsIntegral A t) :
    A.relfinrank (Subfield.closure (insert t (A : Set Ω))) = (minpoly A t).natDegree := by
  have h : A ≤ Subfield.closure (insert t (A : Set Ω)) := fun x hx =>
    Subfield.subset_closure (Set.mem_insert_of_mem t hx)
  rw [Subfield.relfinrank_eq_finrank_of_le h]
  have e : Subfield.extendScalars h = IntermediateField.adjoin A {t} := by
    apply IntermediateField.toSubfield_injective
    rw [Subfield.extendScalars_toSubfield, IntermediateField.adjoin_toSubfield]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_insert_iff,
      SetLike.mem_coe]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · rintro (⟨y, rfl⟩ | rfl)
      · exact Or.inr y.2
      · exact Or.inl rfl
  rw [e, IntermediateField.adjoin.finrank ht]

/-- **A finite extension.** Let `T` be a finite set of elements of `Ω` that are integral over a subfield `A`. Then the field `A(T)` is finite over `A`. -/
theorem relfinrank_closure_ne_zero (A : Subfield Ω) (T : Finset Ω)
    (hT : ∀ t ∈ T, IsIntegral A t) :
    A.relfinrank (Subfield.closure ((A : Set Ω) ∪ T)) ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Subfield.closure_eq, Subfield.relfinrank_self]
  | insert t T _ ih =>
    have ih := ih fun s hs => hT s (Finset.mem_insert_of_mem hs)
    set B := Subfield.closure ((A : Set Ω) ∪ T) with hB
    have hAB : A ≤ B := fun x hx => Subfield.subset_closure (Or.inl hx)
    have htB : IsIntegral B t := isIntegral_of_le hAB (hT t (Finset.mem_insert_self t T))
    rw [Finset.coe_insert, closure_union_insert, ← hB,
      ← Subfield.relfinrank_mul_relfinrank hAB
        (fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem t hx)),
      relfinrank_closure_insert htB]
    exact mul_ne_zero ih (minpoly.natDegree_pos htB).ne'

variable {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

omit [CharP Ω p] in
/-- **The degree of an extension by `p`-th roots.** Let `T` be a finite set of elements `t` of `Ω` with `t ^ p ∈ A`. Then `[A(T) : A] ≤ p ^ |T|`. -/
theorem relfinrank_closure_le (A : Subfield Ω) (T : Finset Ω) (hT : ∀ t ∈ T, t ^ p ∈ A) :
    A.relfinrank (Subfield.closure ((A : Set Ω) ∪ T)) ≤ p ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Subfield.closure_eq, Subfield.relfinrank_self]
  | insert t T htT ih =>
    have ih := ih fun s hs => hT s (Finset.mem_insert_of_mem hs)
    set B := Subfield.closure ((A : Set Ω) ∪ T) with hB
    have hAB : A ≤ B := fun x hx => Subfield.subset_closure (Or.inl hx)
    have htA : t ^ p ∈ A := hT t (Finset.mem_insert_self t T)
    set c : B := ⟨t ^ p, hAB htA⟩ with hc
    have hq : aeval t (X ^ p - C c) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_eq_zero.mpr rfl
    have hne : (X ^ p - C c : B[X]) ≠ 0 := X_pow_sub_C_ne_zero hp.out.pos c
    have htB : IsIntegral B t := isAlgebraic_iff_isIntegral.mp ⟨_, hne, hq⟩
    have hdeg : (minpoly B t).natDegree ≤ p :=
      (natDegree_le_of_dvd (minpoly.dvd B t hq) hne).trans natDegree_X_pow_sub_C.le
    rw [Finset.coe_insert, closure_union_insert, ← hB,
      ← Subfield.relfinrank_mul_relfinrank hAB
        (fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem t hx)),
      relfinrank_closure_insert htB, Finset.card_insert_of_notMem htT, pow_succ]
    exact Nat.mul_le_mul ih hdeg

/-- **The `p`-degree as a relative degree.** For a subfield `N` of `Ω`, the `p`-degree `[N : N^p]` is the degree of `N` over the image of `N` under the Frobenius map of `Ω`. -/
theorem pDegree_eq_relfinrank (N : Subfield Ω) :
    pDegree N p = (N.map (frobenius Ω p)).relfinrank N := by
  have : CharP N p := (algebraMap N Ω).charP (algebraMap N Ω).injective p
  have h : (N.map (frobenius Ω p)).comap N.subtype = pthPowers N p := by
    ext x
    rw [Subfield.mem_comap, Subfield.mem_map, ← SetLike.mem_coe, coe_pthPowers_eq_range]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, frobenius_def (R := Ω) (p := p) _⟩
  unfold pDegree
  rw [← h, Subfield.finrank_comap, Subfield.fieldRange_subtype]

/-- **A finite extension has the same `p`-degree.** Volume 9, Lemma 6.2.1, of the handbook, for subfields of `Ω`. Let `K ≤ L` be subfields of `Ω` with `L` finite over `K`. Then `[L : L^p] = [K : K^p]`. The proof is the tower law for `K^p ⊆ K ⊆ L` and for `K^p ⊆ L^p ⊆ L`, with `[L^p : K^p] = [L : K]`. -/
theorem pDegree_eq_of_relfinrank_ne_zero {K L : Subfield Ω} (hKL : K ≤ L)
    (h : K.relfinrank L ≠ 0) : pDegree L p = pDegree K p := by
  rw [pDegree_eq_relfinrank, pDegree_eq_relfinrank]
  have h1 : K.map (frobenius Ω p) ≤ K := by
    rintro _ ⟨x, hx, rfl⟩
    rw [frobenius_def]
    exact pow_mem hx p
  have h2 : K.map (frobenius Ω p) ≤ L.map (frobenius Ω p) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hKL hx, rfl⟩
  have h3 : L.map (frobenius Ω p) ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    rw [frobenius_def]
    exact pow_mem hx p
  have e1 := Subfield.relfinrank_mul_relfinrank h1 hKL
  have e2 := Subfield.relfinrank_mul_relfinrank h2 h3
  rw [Subfield.relfinrank_map_map] at e2
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h) ?_
  rw [e2, ← e1, mul_comm]

/-- **The `p`-degree of `k(z)`.** Let `k` be a perfect subfield of `Ω`, and let `z` be a family of `m` elements of `Ω`. Then `[k(z) : k(z)^p]` is not zero, so it is finite, and it is at most `p ^ m`. The field `k(z)` is `k(z)^p(z)`, and each `z_i` is a root of `X ^ p - z_i ^ p`. -/
theorem pDegree_genField_le {k : Subfield Ω} (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {m : ℕ}
    (z : Fin m → Ω) : pDegree (genField k z) p ≠ 0 ∧ pDegree (genField k z) p ≤ p ^ m := by
  classical
  set K := genField k z with hKdef
  set A := K.map (frobenius Ω p) with hA
  set T : Finset Ω := Finset.univ.image z with hT
  have hzK : ∀ i, z i ∈ K := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have hkK : k ≤ K := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hAK : A ≤ K := by
    rintro _ ⟨x, hx, rfl⟩
    rw [frobenius_def]
    exact pow_mem hx p
  have hK : Subfield.closure ((A : Set Ω) ∪ T) = K := by
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro x (hx | hx)
      · exact hAK hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact hzK i
    · rw [hKdef, genField, Subfield.closure_le]
      rintro x (hx | ⟨i, rfl⟩)
      · obtain ⟨y, hy, rfl⟩ := hk x hx
        exact Subfield.subset_closure (Or.inl ⟨y, hkK hy, frobenius_def (R := Ω) (p := p) y⟩)
      · exact Subfield.subset_closure (Or.inr (Finset.mem_image_of_mem z (Finset.mem_univ i)))
  have hTA : ∀ t ∈ T, t ^ p ∈ A := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨z i, hzK i, frobenius_def (R := Ω) (p := p) (z i)⟩
  have hle := relfinrank_closure_le A T hTA
  have hne := relfinrank_closure_ne_zero A T fun t ht =>
    isAlgebraic_iff_isIntegral.mp ⟨X ^ p - C (⟨t ^ p, hTA t ht⟩ : A),
      X_pow_sub_C_ne_zero hp.out.pos _, by
        rw [map_sub, map_pow, aeval_X, aeval_C]
        exact sub_eq_zero.mpr rfl⟩
  rw [hK] at hle hne
  have hcard : T.card ≤ m := Finset.card_image_le.trans (by simp)
  rw [pDegree_eq_relfinrank]
  exact ⟨hne, hle.trans (Nat.pow_le_pow_right hp.out.pos hcard)⟩

/-- **An algebraic extension of `k(z)`.** Let `k` be a perfect subfield of `Ω`, let `z` be a family of `m` elements of `Ω`, and let `M` be a subfield of `Ω` that contains `k(z)` and is algebraic over `k(z)`. Then `[M : M^p]` is finite and at most `p ^ m`. This is the second and the third inequality of Theorem 7.2.12 (Theorem 6.8.9) in Volume 9 of the handbook. -/
theorem finiteDimensional_and_pDegree_le_of_isIntegral {k M : Subfield Ω}
    (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {m : ℕ} (z : Fin m → Ω) (hKM : genField k z ≤ M)
    (hM : ∀ x ∈ M, IsIntegral (genField k z) x) :
    FiniteDimensional (pthPowers M p) M ∧ pDegree M p ≤ p ^ m := by
  classical
  set K := genField k z with hKdef
  obtain ⟨hK0, hKm⟩ := pDegree_genField_le (p := p) hk z
  have H : ∀ s : Finset M, (LinearIndependent (pthPowers M p) fun i : s => (i : M)) →
      s.card ≤ p ^ m := by
    intro s hs
    set T : Finset Ω := s.image Subtype.val with hT
    set L := Subfield.closure ((K : Set Ω) ∪ T) with hL
    have hKL : K ≤ L := fun x hx => Subfield.subset_closure (Or.inl hx)
    have hLM : L ≤ M := by
      rw [hL, Subfield.closure_le]
      rintro x (hx | hx)
      · exact hKM hx
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
        exact y.2
    have hfin : K.relfinrank L ≠ 0 := relfinrank_closure_ne_zero K T (by
      intro t ht
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
      exact hM _ y.2)
    have hLK := pDegree_eq_of_relfinrank_ne_zero (p := p) hKL hfin
    have hLpos : 0 < finrank (pthPowers L p) L := by
      have : pDegree L p ≠ 0 := hLK ▸ hK0
      exact Nat.pos_of_ne_zero this
    have : FiniteDimensional (pthPowers L p) L := Module.finite_of_finrank_pos hLpos
    let g : s → L := fun i =>
      ⟨((i : M) : Ω), Subfield.subset_closure (Or.inr (Finset.mem_image_of_mem _ i.2))⟩
    have hg : LinearIndependent (pthPowers L p) g := linearIndependent_of_inclusion hLM hs
    have h1 := hg.fintype_card_le_finrank
    rw [Fintype.card_coe] at h1
    have h2 : finrank (pthPowers L p) L ≤ p ^ m := by
      change pDegree L p ≤ p ^ m
      rw [hLK]
      exact hKm
    exact h1.trans h2
  have hrank := rank_le H
  have hfin : FiniteDimensional (pthPowers M p) M :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  exact ⟨hfin, finrank_le_of_rank_le hrank⟩

end Frobenius

section Valued

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The closure of a subfield.** The set of the closure of a subfield `K` of `Ω` is the closure of the set `K`. -/
theorem coe_topologicalClosure (K : Subfield Ω) :
    (K.topologicalClosure : Set Ω) = closure (K : Set Ω) :=
  rfl

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **An element of value greater than `1`.** If the valuation of a subfield `H` is not trivial, then some `y ∈ H` has `v y > 1`. -/
theorem exists_one_lt_of_nontrivial {H : Subfield Ω}
    (h : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) : ∃ y ∈ H, 1 < Valued.v y := by
  obtain ⟨x, hx, h0, h1⟩ := h
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · refine ⟨x⁻¹, inv_mem hx, ?_⟩
    rw [map_inv₀]
    exact (one_lt_inv₀ (pos_iff_ne_zero.mpr h0)).mpr hlt
  · exact ⟨x, hx, hgt⟩

/-- **The valuation of `M` is not trivial.** Volume 9, Theorem 7.2.12 (Theorem 6.8.9), of the handbook, the first step in another form. Let `H` be in the closure of the perfect closure of `M`, and let the valuation of `H` be not trivial. Then the valuation of `M` is not trivial. -/
theorem exists_mem_of_subset_closure_rootSet {p : ℕ} [hp : Fact p.Prime] {M H : Subfield Ω}
    (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hHP : (H : Set Ω) ⊆ closure (rootSet M p)) :
    ∃ x ∈ M, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := by
  obtain ⟨y, hy, hy1⟩ := exists_one_lt_of_nontrivial hHv
  obtain ⟨a, ⟨n, ha⟩, hya⟩ := mem_closure_iff_valuation.mp (hHP hy) 1 one_pos
  have hva : Valued.v a = Valued.v y := by
    have : Valued.v (a - y) < Valued.v y := by
      rw [Valuation.map_sub_swap]
      exact hya.trans hy1
    exact Valuation.map_eq_of_sub_lt _ this
  refine ⟨a ^ p ^ n, ha, ?_, ?_⟩
  · rw [map_pow, hva]
    exact pow_ne_zero _ (zero_lt_one.trans hy1).ne'
  · rw [map_pow, hva]
    exact (one_lt_pow₀ hy1 (pow_ne_zero n hp.out.ne_zero)).ne'

/-- **A closed subfield is henselian.** Fact (F2) of Volume 9, Section 7.2, of the handbook, in the form `IsHenselianIn`. Let `Ω` be a complete valued field with values in `ℝ≥0`, and let `H` be a closed subfield of `Ω` with a valuation that is not trivial. Then conjugate elements over `H` in `Ω` have the same value. The norm of `Ω` on the algebraic closure of `H` in `Ω` is the spectral norm over the complete field `H` (`spectralNorm_unique_field_norm_ext`), and the spectral norm of `x` depends only on the minimal polynomial of `x` over `H`. -/
theorem isHenselianIn_of_isClosed [CompleteSpace Ω] {H : Subfield Ω}
    (hHc : IsClosed (H : Set Ω)) (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    IsHenselianIn H := by
  classical
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  have : IsUltrametricDist Ω :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (Valued.isNonarchimedean_norm (L := Ω) (Γ₀ := ℝ≥0))
  obtain ⟨x₀, hx₀, h0, h1⟩ := hHv
  let : NontriviallyNormedField H := NontriviallyNormedField.ofNormNeOne
    ⟨⟨x₀, hx₀⟩, fun h => h0 (by rw [show x₀ = 0 from congrArg Subtype.val h, map_zero]), by
      show ‖x₀‖ ≠ 1
      rw [norm_eq]
      exact_mod_cast h1⟩
  have : IsUltrametricDist H := IsUltrametricDist.subtype _
  have : CompleteSpace H := hHc.completeSpace_coe
  set L := algebraicClosure H Ω with hL
  let f : AbsoluteValue L ℝ :=
    ⟨⟨fun x => ‖x‖, norm_mul⟩, norm_nonneg, fun _ => norm_eq_zero, norm_add_le⟩
  have hf : ∀ c : H, f (algebraMap H L c) = ‖c‖ := fun _ => rfl
  have hmin : ∀ w : L, minpoly H w = minpoly H (w : Ω) := fun w =>
    (minpoly.algebraMap_eq (algebraMap L Ω).injective w).symm
  intro x y hx hxy
  have hy : IsIntegral H y := hxy.isIntegral hx
  have ex : f ⟨x, hx⟩ = spectralNorm H L (⟨x, hx⟩ : L) := spectralNorm_unique_field_norm_ext hf _
  have ey : f ⟨y, hy⟩ = spectralNorm H L (⟨y, hy⟩ : L) := spectralNorm_unique_field_norm_ext hf _
  have hn : ‖y‖ = ‖x‖ := by
    change f ⟨y, hy⟩ = f ⟨x, hx⟩
    rw [ex, ey]
    unfold spectralNorm
    rw [hmin, hmin]
    exact congrArg spectralValue hxy.symm
  rw [norm_eq, norm_eq] at hn
  exact_mod_cast hn

variable [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **The closure bounds the `p`-degree.** Volume 9, Theorem 7.2.12 (Theorem 6.8.9), of the handbook. Let `Ω` be an algebraically closed complete valued field of characteristic `p` with values in `ℝ≥0` and a valuation that is not trivial. Let `k` be a perfect subfield of `Ω`, let `H` be a henselian subfield (`IsHenselianIn`) with a valuation that is not trivial, with `k ≤ H`, and let `z` be a family of `m` elements of `H`. Assume that `H` is in the closure of the algebraic closure of `K = k(z)`. Then the closure `Ĥ` of `H` has a finite `p`-degree, and `[Ĥ : Ĥ^p] ≤ p ^ m`. The proof goes through `M = K̃ ∩ H` and its closure `M̂`, with `[Ĥ : Ĥ^p] ≤ [M̂ : M̂^p] ≤ [M : M^p] ≤ p ^ m`. -/
theorem finiteDimensional_and_pDegree_closure_le {k H : Subfield Ω}
    (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {m : ℕ} (z : Fin m → Ω) (hkH : k ≤ H)
    (hzH : ∀ i, z i ∈ H) (hH : IsHenselianIn H)
    (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hHC : (H : Set Ω) ⊆ closure (algClosure (genField k z) : Set Ω)) :
    FiniteDimensional (pthPowers H.topologicalClosure p) H.topologicalClosure ∧
      pDegree H.topologicalClosure p ≤ p ^ m := by
  classical
  set K := genField k z with hKdef
  set M : Subfield Ω := algClosure K ⊓ H with hM
  have hKH : K ≤ H :=
    Subfield.closure_le.mpr (Set.union_subset hkH (Set.range_subset_iff.mpr hzH))
  have hHP : (H : Set Ω) ⊆ closure (rootSet M p) := subset_closure_rootSet hKH hH hHC
  have hMv := exists_mem_of_subset_closure_rootSet hHv hHP
  have hKM : K ≤ M := fun x hx =>
    Subfield.mem_inf.mpr ⟨(isIntegral_algebraMap : IsIntegral K (algebraMap K Ω ⟨x, hx⟩)), hKH hx⟩
  obtain ⟨hMfin, hMdeg⟩ := finiteDimensional_and_pDegree_le_of_isIntegral (p := p) hk z hKM
    (fun x hx => (Subfield.mem_inf.mp hx).1)
  set Mc := M.topologicalClosure with hMcdef
  have hMMc : M ≤ Mc := Subfield.le_topologicalClosure M
  have hMcc : IsClosed (Mc : Set Ω) := Subfield.isClosed_topologicalClosure M
  have hMcv : ∃ x ∈ Mc, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    let ⟨x, hx, h⟩ := hMv
    ⟨x, hMMc hx, h⟩
  -- Lemma 7.2.3: `[M̂ : M̂^p] ≤ [M : M^p]`.
  have hMc : FiniteDimensional (pthPowers Mc p) Mc ∧ pDegree Mc p ≤ pDegree M p := by
    let := subfieldValued Mc
    have : (Valued.v : Valuation Mc ℝ≥0).IsNontrivial := isNontrivial_subfieldValued hMcv
    have : CompleteSpace Mc := hMcc.completeSpace_coe
    have : CharP Mc p := (algebraMap Mc Ω).charP (algebraMap Mc Ω).injective p
    have : FiniteDimensional (pthPowers M p) M := hMfin
    refine T3CompletionDegree.finiteDimensional_and_pDegree_le (Subfield.inclusion hMMc) ?_
    show Dense (Set.range (Subfield.inclusion hMMc))
    rw [Subtype.dense_iff]
    intro x hx
    rw [hMcdef, coe_topologicalClosure] at hx
    refine closure_mono ?_ hx
    intro y hy
    exact ⟨⟨y, hMMc hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  obtain ⟨hMcfin, hMcdeg⟩ := hMc
  -- Theorem 7.2.9 for `M̂ ⊆ Ĥ`.
  have hMcH : Mc ≤ H.topologicalClosure := Subfield.topologicalClosure_minimal M
    (inf_le_right.trans (Subfield.le_topologicalClosure H)) (Subfield.isClosed_topologicalClosure H)
  have hHcl : (H.topologicalClosure : Set Ω) ⊆ closure (rootSet Mc p) := by
    rw [coe_topologicalClosure]
    exact closure_minimal (hHP.trans (closure_mono (rootSet_mono hMMc))) isClosed_closure
  have : FiniteDimensional (pthPowers Mc p) Mc := hMcfin
  obtain ⟨h1, h2⟩ := T3PDegreeAtMostM.finiteDimensional_and_pDegree_le (p := p) hMcH hMcc
    (Subfield.isClosed_topologicalClosure H) hMcv hHcl
  exact ⟨h1, h2.trans (hMcdeg.trans hMdeg)⟩

/-- **The closure and the `p`-degree.** Volume 9, Corollary 7.2.13 (Corollary 6.8.10), of the handbook. Let `Ω` be an algebraically closed complete valued field of characteristic `p` with values in `ℝ≥0` and a valuation that is not trivial. Let `k` be a perfect subfield of `Ω`, let `F` be a subfield with `k ≤ F` and a valuation that is not trivial, and let `z` be a family of `m` elements of `F`. If `F ⊆ C_z`, the closure of the algebraic closure of `k(z)`, then the closure `F̂` of `F` has a finite `p`-degree, and `[F̂ : F̂^p] ≤ p ^ m`. In the notation of the handbook, `d ≤ m`. -/
theorem finiteDimensional_and_pDegree_closure_le_of_subset {k F : Subfield Ω}
    (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {m : ℕ} (z : Fin m → Ω) (hkF : k ≤ F)
    (hzF : ∀ i, z i ∈ F) (hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hFC : (F : Set Ω) ⊆ closure (algClosure (genField k z) : Set Ω)) :
    FiniteDimensional (pthPowers F.topologicalClosure p) F.topologicalClosure ∧
      pDegree F.topologicalClosure p ≤ p ^ m := by
  set H := F.topologicalClosure with hHdef
  have hFH : F ≤ H := Subfield.le_topologicalClosure F
  have hHc : IsClosed (H : Set Ω) := Subfield.isClosed_topologicalClosure F
  have hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    let ⟨x, hx, h⟩ := hFv
    ⟨x, hFH hx, h⟩
  have hHH : H.topologicalClosure = H :=
    le_antisymm (Subfield.topologicalClosure_minimal H le_rfl hHc)
      (Subfield.le_topologicalClosure H)
  have hHC : (H : Set Ω) ⊆ closure (algClosure (genField k z) : Set Ω) := by
    rw [hHdef, coe_topologicalClosure]
    exact closure_minimal hFC isClosed_closure
  have h := finiteDimensional_and_pDegree_closure_le (p := p) hk z (hkF.trans hFH)
    (fun i => hFH (hzF i)) (isHenselianIn_of_isClosed hHc hHv) hHv hHC
  rw [hHH] at h
  exact h

end Valued

end T3ClosurePDegree

end Singularity
