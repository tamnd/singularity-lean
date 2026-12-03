/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2ConjugateSwap
import Singularity.Valuation.T2FiniteChainM
import Singularity.Valuation.T2UnionPerturbation

/-!
# Algebraic maximality in residue characteristic 0

This file is part of the Lean work on Target T2 of the milestone HR2 (issue #580), for the case `p = 0`. Target T2 is the tame part of local uniformization in transcendence defect 1. The Lean statements are `Singularity.LocalUniformizationTameCorankOne p r` and `Singularity.PropertyMTameCorankOne p r` in `Singularity/Valuation/TameCorankOne.lean`, and the handbook statement is Volume 9, Theorem 5.1.1. For a prime `p` the fourteen named hypotheses `Singularity.T2Assembly.T2Hypotheses p r` are proved in `Singularity/Valuation/T2Proof.lean`. This file proves fact (M1) of Volume 9, Section 3.55, for `p = 0`, and three of the named hypotheses for `p = 0` that only need fact (M1).

## Main results

* `Singularity.mem_of_isImmediateWithin_of_charZero`: **the trace lemma in residue characteristic 0.** Let `K` be a henselian subfield of `Ω` of characteristic 0, and let each positive integer have value `1`. Let `β ∈ Ω` be algebraic over `K` with `K(β)` immediate over `K`. Then `β ∈ K`.
* `Singularity.isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero`: **a henselian field of residue characteristic 0 is algebraically maximal** (Volume 5, Lemma 4.5.5, in residue characteristic 0).
* `Singularity.T2CharZeroMaximal.monomialAlgebraicallyMaximal_zero`: fact (M1) of Volume 9, Section 3.55, for `p = 0`. This is `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal 0 r`.
* `Singularity.T2CharZeroMaximal.unionBaseMaximal_zero` and `Singularity.T2CharZeroMaximal.powerBaseMaximal_zero`: the union bases of Section 5.4 are algebraically maximal for `p = 0` (Volume 9, Lemma 5.4.1, part 3).
* `Singularity.T2CharZeroMaximal.finiteChainM_zero`, `Singularity.T2CharZeroMaximal.perturbation_zero` and `Singularity.T2CharZeroMaximal.tameDescent_zero`: the fields `finiteChainM`, `perturb` and `tame` of `Singularity.T2Assembly.T2Hypotheses 0 r`.

## The proof

Let `K` be henselian, and let `β` be algebraic over `K` of degree `n`, with `K(β)` immediate over `K`. The field has characteristic 0, so `β` is separable and `n ≠ 0` in `K`. Let `b = Tr(β) / n` be the mean of the conjugates of `β`. Each conjugate `β'` has `v(β' - a) = v(β - a)` for each `a ∈ K`, because the extension of a henselian valuation is unique. So `v(n (β - b)) = v(∑ (β - β')) ≤ v(β - a)`. The value of `n` is `1`, so `b` is a best approximation of `β` in `K`. If `β ≠ b`, the immediate extension gives `a ∈ K` with `v(β - b - a) < v(β - b)`. This is false, so `β = b ∈ K`. This is the proof of `Singularity.mem_of_isImmediateIn_of_coprime` for a prime `p`, with the condition "the degree is prime to `p`" replaced by "the residue characteristic is 0". In residue characteristic 0 no Sylow and Artin-Schreier steps are necessary.

In the settings of Targets T1 and T2 the nonzero constants of `k` have value `1`. For `p = 0` the positive integers are nonzero constants, so they have value `1`. The henselization of `k(x)` and the union bases are henselizations, so they are henselian. So they are algebraically maximal.

## What is not proved

* The other fields of `Singularity.T2Assembly.T2Hypotheses 0 r` are not treated here. So the statements `LocalUniformizationTameCorankOne 0 r` and `PropertyMTameCorankOne 0 r` are not proved in this file.
* The result is a result of this project. It has not been checked by a reader outside the project.

## References

* The handbook, Volume 9, Section 3.55, fact (M1), Lemma 5.4.1 and Theorem 5.11.3.
* The handbook, Volume 5, Lemma 4.5.5 and Theorem 4.5.24.
-/

open IntermediateField Polynomial

namespace Singularity

section General

variable {Ω : Type*} [Field Ω]

/-- **The trace lemma in residue characteristic 0.** Let `K` be a subfield of a field `Ω` of characteristic 0, with a henselian valuation ring `W ∩ K`, and let each positive integer have value `1`. Let `β ∈ Ω` be integral over `K`, with its minimal polynomial split in `Ω`. If `K(β)` is immediate over `K`, then `β ∈ K`.

The mean `b` of the conjugates of `β` is in `K`. Each conjugate `β'` has `v(β' - a) = v(β - a)` for `a ∈ K`, so `v(β - b) ≤ v(β - a)` for each `a ∈ K`. An immediate extension has no best approximation outside `K`. -/
theorem mem_of_isImmediateWithin_of_charZero [CharZero Ω] (W : ValuationSubring Ω)
    (K : Subfield Ω) [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))]
    (hval : ∀ n : ℕ, n ≠ 0 → W.valuation (n : Ω) = 1) {β : Ω} (hint : IsIntegral K β)
    (hsp : ((minpoly K β).map (algebraMap K Ω)).Splits)
    (hβ : IsImmediateWithin W K (K⟮β⟯ : Set Ω)) : β ∈ K := by
  have : CharZero K := (algebraMap K Ω).charZero
  have hsep : IsSeparable K β := (minpoly.irreducible hint).separable
  set f := minpoly K β with hf
  set n := f.natDegree with hndef
  have hn0 : n ≠ 0 := (minpoly.natDegree_pos hint).ne'
  have hmon : f.Monic := minpoly.monic hint
  have hcard : (f.map (algebraMap K Ω)).roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_map]
  have hsum : algebraMap K Ω f.nextCoeff = -(f.map (algebraMap K Ω)).roots.sum := by
    rw [← nextCoeff_map (algebraMap K Ω).injective]
    exact hsp.nextCoeff_eq_neg_sum_roots_of_monic (hmon.map _)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn0
  set b : K := -f.nextCoeff / n with hb
  have hkey : (n : Ω) * (β - algebraMap K Ω b) =
      ((f.map (algebraMap K Ω)).roots.map fun r => β - r).sum := by
    have hnΩ : (n : Ω) ≠ 0 := Nat.cast_ne_zero.2 hn0
    have hroots : (f.map (algebraMap K Ω)).roots.sum = -algebraMap K Ω f.nextCoeff := by
      rw [hsum, neg_neg]
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id', hroots, hb, map_div₀, map_neg, map_natCast, mul_sub]
    congr 1
    field_simp
  have hconj : ∀ r ∈ (f.map (algebraMap K Ω)).roots, ∀ a : K,
      W.valuation (r - algebraMap K Ω a) = W.valuation (β - algebraMap K Ω a) := by
    intro r hr a
    have hr' : aeval r f = 0 := by
      rw [mem_roots (hmon.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have h := valuation_aeval_eq_of_isConjRoot W.valuation hsep hsp
      (isConjRoot_of_aeval_eq_zero hint hr') (X - C a)
    simpa using h
  have hle : ∀ a : K, W.valuation (β - algebraMap K Ω b) ≤ W.valuation (β - algebraMap K Ω a) := by
    intro a
    have h1 : W.valuation ((n : Ω) * (β - algebraMap K Ω b)) =
        W.valuation (β - algebraMap K Ω b) := by
      rw [map_mul, hval n hn0, one_mul]
    rw [← h1, hkey]
    refine valuation_multiset_sum_le W.valuation fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hsub : β - r = (β - algebraMap K Ω a) - (r - algebraMap K Ω a) := by ring
    rw [hsub]
    exact (Valuation.map_sub _ _ _).trans (by rw [hconj r hr a, max_self])
  by_contra hβK
  have hz0 : β - algebraMap K Ω b ≠ 0 := by
    intro h
    apply hβK
    rw [sub_eq_zero.1 h]
    exact b.2
  have hzmem : β - algebraMap K Ω b ∈ (K⟮β⟯ : Set Ω) :=
    sub_mem (mem_adjoin_simple_self K β) (IntermediateField.algebraMap_mem _ b)
  obtain ⟨a, ha, hlt⟩ := hβ _ hzmem hz0
  have h2 := hle (b + ⟨a, ha⟩)
  rw [map_add] at h2
  have h3 : β - (algebraMap K Ω b + algebraMap K Ω ⟨a, ha⟩) = β - algebraMap K Ω b - a := by
    rw [sub_add_eq_sub_sub]
    rfl
  rw [h3] at h2
  exact not_lt_of_ge h2 hlt

/-- **A henselian subfield of residue characteristic 0 is algebraically maximal.** Let `Ω` be algebraically closed of characteristic 0, with a valuation ring `W`, and let each positive integer have value `1`. Let `K` be a subfield with `W ∩ K` henselian. Then `K` has no proper immediate algebraic extension inside `Ω`. -/
theorem isAlgebraicallyMaximalWithin_of_charZero [IsAlgClosed Ω] [CharZero Ω]
    (W : ValuationSubring Ω) (K : Subfield Ω)
    [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))]
    (hval : ∀ n : ℕ, n ≠ 0 → W.valuation (n : Ω) = 1) : IsAlgebraicallyMaximalWithin W K :=
  fun _ hα himm =>
    mem_of_isImmediateWithin_of_charZero W K hval hα.isIntegral (IsAlgClosed.splits _) himm

/-- **A henselian field of residue characteristic 0 is algebraically maximal** (Volume 5, Lemma 4.5.5 of the handbook, in residue characteristic 0). Let `Ω` be algebraically closed of characteristic 0, with a valuation ring `W`, and let each positive integer have value `1`. Let `E` be an intermediate field of `Ω / F` that is henselian for the valuation of `W`. Then `E` is algebraically maximal in `Ω` in the sense of `Singularity.IsAlgebraicallyMaximalIn`. -/
theorem isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero {F : Type*} [Field F] [Algebra F Ω]
    [IsAlgClosed Ω] [CharZero Ω] (W : ValuationSubring Ω) {E : IntermediateField F Ω}
    (hE : IsHenselianIn W.valuation E) (hval : ∀ n : ℕ, n ≠ 0 → W.valuation (n : Ω) = 1) :
    IsAlgebraicallyMaximalIn E W.valuation := by
  have : HenselianLocalRing
      (W.valuation.valuationSubring.comap (algebraMap E.toSubfield Ω)) := hE
  exact isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin W E.toSubfield
    (isAlgebraicallyMaximalWithin_of_charZero W E.toSubfield hval)

/-- In characteristic 0, if the nonzero constants of `k` have value `1`, then each positive integer has value `1`. -/
theorem valuation_natCast_eq_one_of_charZero {k : Type*} [Field k] [CharZero k] [Algebra k Ω]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k Ω c) = 1) (n : ℕ) (hn : n ≠ 0) : v (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap k Ω)]
  exact hk _ (Nat.cast_ne_zero.2 hn)

end General

namespace T2CharZeroMaximal

universe u

/-- **Fact (M1) of Section 3.55 for `p = 0`** (Volume 9 of the handbook). The hypothesis `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal 0 r` holds: in the setting of Target T1 in characteristic 0, the henselization of `k(x)` in `Ω` is algebraically maximal, for a value basis `x`. The henselization is henselian, and the positive integers are nonzero constants, so they have value `1`. -/
theorem monomialAlgebraicallyMaximal_zero (r : ℕ) :
    T1CompleteCase.MonomialAlgebraicallyMaximal.{u} 0 r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x _
  have : CharZero k := CharP.charP_to_charZero k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  exact isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero W
    (isHenselizationIn_henselization _ _).isHenselianIn
    (valuation_natCast_eq_one_of_charZero W.valuation fun _ hc =>
      valuation_algebraMap_eq_one_of_isT1Setting hS hc)

/-- **The union base is algebraically maximal for `p = 0`** (Volume 9, Lemma 5.4.1, part 3, of the handbook). The hypothesis `Singularity.T2Perturbation.UnionBaseMaximal 0 r` holds. The union base is a henselization, so it is henselian, and the residue characteristic is 0. -/
theorem unionBaseMaximal_zero (r : ℕ) : T2Perturbation.UnionBaseMaximal.{u} 0 r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ _ _
  have : CharZero k := CharP.charP_to_charZero k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  exact isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero W
    (isHenselizationIn_henselization _ _).isHenselianIn
    (valuation_natCast_eq_one_of_charZero W.valuation fun _ hc =>
      T2UnionMaximal.valuation_algebraMap_eq_one_of_isT2Setting hS hc)

/-- **The union base of `G' = n₀⁻¹ G` is algebraically maximal for `p = 0`** (Volume 9, Lemma 5.4.1, part 3, of the handbook). The hypothesis `Singularity.T2TameDescent.PowerBaseMaximal 0 r` holds, by the same argument as `unionBaseMaximal_zero`. -/
theorem powerBaseMaximal_zero (r : ℕ) : T2TameDescent.PowerBaseMaximal.{u} 0 r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ _ _ _ _ _
  have : CharZero k := CharP.charP_to_charZero k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  exact isAlgebraicallyMaximalIn_of_isHenselianIn_of_charZero W
    (isHenselizationIn_henselization _ _).isHenselianIn
    (valuation_natCast_eq_one_of_charZero W.valuation fun _ hc =>
      T2UnionMaximal.valuation_algebraMap_eq_one_of_isT2Setting hS hc)

/-- **Hypothesis B13 of Target T2 for `p = 0`** (Volume 9, Proposition 5.9.2 of the handbook). The field `finiteChainM` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds. This is `Singularity.T2FiniteChainM.finiteChainM_holds` with `monomialAlgebraicallyMaximal_zero`. -/
theorem finiteChainM_zero (r : ℕ) : T2Assembly.FiniteChainM.{u} 0 r :=
  T2FiniteChainM.finiteChainM_holds 0 r (monomialAlgebraicallyMaximal_zero r)

/-- **Perturbation over the union base for `p = 0`** (Volume 9, Lemma 5.4.3 of the handbook). The field `perturb` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds. This is `Singularity.T2Perturbation.perturbation_of_unionBaseMaximal` with `unionBaseMaximal_zero`. -/
theorem perturbation_zero (r : ℕ) : T2Assembly.Perturbation.{u} 0 r :=
  T2Perturbation.perturbation_of_unionBaseMaximal (unionBaseMaximal_zero r)

/-- **The tame descent for `p = 0`** (hypothesis B7 of Target T2, Volume 9, Proposition 5.4.12 of the handbook). The field `tame` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds. This is `Singularity.T2TameDescent.tameDescent_of_powerBaseMaximal` with `powerBaseMaximal_zero` and the two merged lemmas of `Singularity.Valuation.T2ConjugateSwap`, which hold for each `p`. -/
theorem tameDescent_zero (r : ℕ) : T2Assembly.TameDescent.{u} 0 r :=
  T2TameDescent.tameDescent_of_powerBaseMaximal (powerBaseMaximal_zero r)
    (T2ConjugateSwap.conjugateApproximation_holds 0 r) (T2ConjugateSwap.swapCoordinate_holds 0 r)

end T2CharZeroMaximal

end Singularity
