/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.FU
import Singularity.Monomialization.PBasis.DegreeCount

/-!
# Fields of class (FU)

Proposition 23.2.7 of Volume 10 of the handbook: every F-finite field, every algebraic extension of an F-finite field, and every separably generated extension of an F-finite field is in class (FU).

## Main results

* `isFFiniteField_of_isAlgebraic`: an algebraic extension of an F-finite field is F-finite. This is the part of Theorem 3.2.4(e) that the proof of the book uses.
* `isFFiniteField_of_essFiniteType`: a finitely generated extension of an F-finite field is F-finite, from Theorem 3.2.4(c).
* `isFU_of_fFinite`: Proposition 23.2.7(1).
* `isFU_of_algebraic`: Proposition 23.2.7(2).
* `isFU_of_separablyGenerated`: Proposition 23.2.7(3).

## The proofs

The book cites Theorem 3.2.4(e), `pdeg K ≤ pdeg F` for `K / F` algebraic. The proof here shows only that `K` is F-finite. If it were not, `K` would have a `p`-independent finite set `T` with more than `pdeg F` elements. The set `T` is `p`-independent in the finite extension `F(T)` of `F` (`IsPIndependent.of_image`), whose `p`-degree is `pdeg F` by Theorem 3.2.4(b). This is impossible.

For (3), the book takes for a finite set `S` a finite `T₀ ⊆ T` such that `S` is algebraic over `F(T₀)`. Here `T₀` comes from the matroid of algebraic independence of Mathlib, which is finitary. The field `K₀ = F(T₀)(S)` is F-finite, `T \ T₀` is algebraically independent over `K₀`, and `K` is separable algebraic over `K₀(T \ T₀)`. Corollary 3.2.10 is `preservesPIndep_adjoin` followed by `PreservesPIndep.trans`.

## What is not here

The last assertion of Proposition 23.2.7, about `𝔽_p(t₁, t₂, ...)` and its finitely generated separable extensions, is not in this file.
-/

open Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion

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

/-- A finitely generated extension `K` of an F-finite field `F` is F-finite (Theorem 3.2.4(c)). -/
theorem isFFiniteField_of_essFiniteType {F : Type u} [Field F] [CharP F p] [Algebra F K]
    [Algebra.EssFiniteType F K] (hF : IsFFiniteField F p) : IsFFiniteField K p := by
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis F K
  rw [← pDegree_lt_top_iff, pDegree_eq_card_add_of_isTranscendenceBasis hF ht]
  exact WithTop.add_lt_top.2 ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.2 hF⟩

/-- **Separably generated extensions of F-finite fields are in class (FU)** (Proposition 23.2.7(3)). Let `F` be F-finite and let `T ⊆ K` be algebraically independent over `F`, of any cardinality, with `K / F(T)` separable algebraic. Then `K` is in class (FU). -/
theorem isFU_of_separablyGenerated {F : Type u} [Field F] [CharP F p] [Algebra F K] {T : Set K}
    (hT : AlgebraicIndependent F ((↑) : T → K))
    [Algebra.IsSeparable (IntermediateField.adjoin F T) K] (hF : IsFFiniteField F p) :
    IsFU p K := by
  intro S
  have halg (U : Set K) (s : K) : s ∈ (AlgebraicIndependent.matroid F K).closure U ↔
      IsAlgebraic (IntermediateField.adjoin F U) s := by
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
      IntermediateField.isAlgebraic_adjoin_iff]
  obtain ⟨T₀, hT₀T, hT₀fin, -, hST₀⟩ :=
    (AlgebraicIndependent.matroid F K).exists_subset_finite_closure_of_subset_closure
      S.finite_toSet fun s _ => (halg T s).2 (Algebra.IsAlgebraic.isAlgebraic s)
  set E₀ := IntermediateField.adjoin F T₀
  set K₀ := IntermediateField.adjoin E₀ (S : Set K)
  set T₁ := T \ T₀
  set L := IntermediateField.adjoin K₀ T₁
  have : Finite T₀ := hT₀fin.to_subtype
  have : FiniteDimensional E₀ K₀ := IntermediateField.finiteDimensional_adjoin fun s hs =>
    ((halg T₀ s).1 (hST₀ hs)).isIntegral
  have : CharP E₀ p := (Algebra.charP_iff E₀ K p).mpr inferInstance
  have : CharP K₀ p := (Algebra.charP_iff K₀ K p).mpr inferInstance
  have : CharP L p := (Algebra.charP_iff L K p).mpr inferInstance
  -- `T₁` is algebraically independent over `F(T₀)`, hence over its algebraic extension `K₀`.
  have hT₁ : AlgebraicIndependent K₀ ((↑) : T₁ → K) := by
    have h := ((AlgebraicIndependent.iff_adjoin_image (Subtype.val ⁻¹' T₀)).1 hT).2
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 hT₀T] at h
    have h₁ : AlgebraicIndependent E₀ fun i : ((Subtype.val ⁻¹' T₀ : Set T)ᶜ : Set T) =>
      (i : K) := IntermediateField.algebraicIndependent_adjoin_iff.2 h
    exact (h₁.extendScalars K₀).comp (fun t : T₁ => ⟨⟨t.1, t.2.1⟩, t.2.2⟩)
      fun a b hab => Subtype.ext (congrArg (fun t => t.1.1) hab)
  -- `F(T) = F(T₀)(T₁) ⊆ K₀(T₁)`, so `K` is separable algebraic over `K₀(T₁)`.
  have hle (y : K) (hy : y ∈ IntermediateField.adjoin F T) : y ∈ L := by
    rw [← Set.union_sdiff_cancel hT₀T, ← IntermediateField.adjoin_adjoin_left] at hy
    exact (IntermediateField.adjoin_le_iff (T := L.restrictScalars E₀)).2
      (IntermediateField.subset_adjoin K₀ T₁) hy
  let : Algebra (IntermediateField.adjoin F T) L :=
    ((IntermediateField.adjoin F T).val.toRingHom.codRestrict L fun y => hle y y.2).toAlgebra
  have : IsScalarTower (IntermediateField.adjoin F T) L K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable L K :=
    ⟨fun x => (Algebra.IsSeparable.isSeparable (IntermediateField.adjoin F T) x).tower_top L⟩
  exact ⟨K₀.toSubfield, IntermediateField.subset_adjoin E₀ _,
    (isFFiniteField_iff_of_finite (M := E₀) (L := K₀)).2 (isFFiniteField_of_essFiniteType hF),
    PreservesPIndep.trans (E := L) (preservesPIndep_adjoin hT₁)
      (preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance)⟩

end Singularity
