/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.FU
import Singularity.Monomialization.PBasis.Degree

/-!
# Fields of class (FU)

Proposition 23.2.7(1) and (2) of Volume 10 of the handbook: every F-finite field, and every algebraic extension of an F-finite field, is in class (FU).

## Main results

* `isFFiniteField_of_isAlgebraic`: an algebraic extension of an F-finite field is F-finite. This is the part of Theorem 3.2.4(e) that the proof of the book uses.
* `isFU_of_fFinite`: Proposition 23.2.7(1).
* `isFU_of_algebraic`: Proposition 23.2.7(2).

## The proof

The book cites Theorem 3.2.4(e), `pdeg K ≤ pdeg F` for `K / F` algebraic. The proof here shows only that `K` is F-finite. If it were not, `K` would have a `p`-independent finite set `T` with more than `pdeg F` elements. The set `T` is `p`-independent in the finite extension `F(T)` of `F` (`IsPIndependent.of_image`), whose `p`-degree is `pdeg F` by Theorem 3.2.4(b). This is impossible.

## What is not here

Proposition 23.2.7(3), for separably generated extensions of F-finite fields, is not in this file.
-/

open Module Singularity.Algebra

universe u

namespace Singularity

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p]

/-- A field is F-finite if and only if its subfield `⊤` is. -/
theorem isFFiniteField_top_iff : IsFFiniteField (⊤ : Subfield K) p ↔ IsFFiniteField K p := by
  have : FiniteDimensional (⊤ : Subfield K) K := ⟨⟨{1}, eq_top_iff.2 fun x _ => by
    simpa [Subfield.smul_def] using
      Submodule.smul_mem _ (⟨x, Subfield.mem_top x⟩ : (⊤ : Subfield K))
        (Submodule.subset_span (Finset.mem_singleton_self (1 : K)))⟩⟩
  exact (isFFiniteField_iff_of_finite (M := (⊤ : Subfield K))).symm

/-- An algebraic extension `K` of an F-finite field `F` is F-finite (Theorem 3.2.4(e), first claim). -/
theorem isFFiniteField_of_isAlgebraic {F : Type u} [Field F] [CharP F p] [Algebra F K]
    [Algebra.IsAlgebraic F K] (hF : IsFFiniteField F p) : IsFFiniteField K p := by
  classical
  by_contra hK
  obtain ⟨BF, hBF⟩ := isFFiniteField_iff_hasPBasis.1 hF
  obtain ⟨T, hT, hcard⟩ := exists_isPIndependent_card hK (BF.card + 1)
  set L := IntermediateField.adjoin F (T : Set K)
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : CharP L p := (Algebra.charP_iff L K p).mpr inferInstance
  have hL : IsFFiniteField L p := (isFFiniteField_iff_of_finite (M := F)).2 hF
  obtain ⟨BL, hBL⟩ := isFFiniteField_iff_hasPBasis.1 hL
  have hdeg : BL.card = BF.card := by
    have := pDegree_eq_of_finite (M := F) (L := L) (p := p)
    rw [IsPBasis.pDegree_eq hBL, IsPBasis.pDegree_eq hBF] at this
    exact_mod_cast this
  have hsub (x : K) (hx : x ∈ T) : x ∈ L := IntermediateField.subset_adjoin F _ hx
  have himage : (T.subtype (· ∈ L)).image (algebraMap L K) = T := by
    have := Finset.subtype_map_of_mem hsub
    rw [Finset.map_eq_image] at this
    exact this
  have h := IsPIndependent.pow_card_le hL (IsPIndependent.of_image (K := K) (by rwa [himage]))
  rw [finrank_frobenius_range_eq hBL, hdeg, Finset.card_subtype, Finset.filter_true_of_mem hsub,
    hcard] at h
  exact absurd h (not_le.2 (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _)))

/-- **F-finite fields are in class (FU)** (Proposition 23.2.7(1)). -/
theorem isFU_of_fFinite (hK : IsFFiniteField K p) : IsFU p K :=
  fun _ => ⟨⊤, fun x _ => Subfield.mem_top x, isFFiniteField_top_iff.2 hK, isSeparablyPlaced_top⟩

/-- **Algebraic extensions of F-finite fields are in class (FU)** (Proposition 23.2.7(2)). -/
theorem isFU_of_algebraic {F : Type u} [Field F] [CharP F p] [Algebra F K]
    [Algebra.IsAlgebraic F K] (hF : IsFFiniteField F p) : IsFU p K :=
  isFU_of_fFinite (isFFiniteField_of_isAlgebraic hF)

end Singularity
