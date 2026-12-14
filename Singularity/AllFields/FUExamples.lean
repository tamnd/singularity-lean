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
* `isFU_of_fFinite`: Proposition 23.2.7(1).
* `isFU_of_algebraic`: Proposition 23.2.7(2).
* `isFU_of_separablyGenerated`: Proposition 23.2.7(3).
* `algebraicIndependent_X_fractionRing`, `adjoin_range_X_fractionRing`: the variables of `MvPolynomial σ k` are algebraically independent over `k` and generate its field of fractions over `k`.
* `isFU_of_adjoin_eq_top`: a purely transcendental extension `F(T)` of an F-finite field `F` is in class (FU).
* `isFU_mvPolynomial`: Proposition 23.2.7, last assertion, first claim. The field `𝔽_p(t₁, t₂, ...)` is in class (FU).
* `isFU_of_essFiniteType`: a finitely generated separable extension of a purely transcendental extension `F(T)` of an F-finite field `F` is in class (FU).
* `isFU_of_essFiniteType_mvPolynomial`: Proposition 23.2.7, last assertion, second claim. Every finitely generated separable extension of `𝔽_p(t₁, t₂, ...)` is in class (FU).

## The proofs

The book cites Theorem 3.2.4(e), `pdeg K ≤ pdeg F` for `K / F` algebraic. The proof here shows only that `K` is F-finite. If it were not, `K` would have a `p`-independent finite set `T` with more than `pdeg F` elements. The set `T` is `p`-independent in the finite extension `F(T)` of `F` (`IsPIndependent.of_image`), whose `p`-degree is `pdeg F` by Theorem 3.2.4(b). This is impossible.

For (3), the book takes for a finite set `S` a finite `T₀ ⊆ T` such that `S` is algebraic over `F(T₀)`. Here `T₀` comes from the matroid of algebraic independence of Mathlib, which is finitary. The field `K₀ = F(T₀)(S)` is F-finite, `T \ T₀` is algebraically independent over `K₀`, and `K` is separable algebraic over `K₀(T \ T₀)`. Corollary 3.2.10 is `preservesPIndep_adjoin` followed by `PreservesPIndep.trans`.

For the last assertion, `𝔽_p(t₁, t₂, ...)` is `F(T)` with `F = 𝔽_p`, which is perfect and so F-finite, and `T` the set of the variables. A finitely generated separable extension `K` of `L = F(T)` has a separating transcendence basis `x` over `L` (`Algebra.IsTranscendentalSeparable` of Mathlib). The union of `x` and `T` is algebraically independent over `F` (`AlgebraicIndependent.sumElim_comp`), and the field it generates over `F` is `L(x)`, over which `K` is separable algebraic. Then (3) applies.

## The choices

The field `𝔽_p(t₁, t₂, ...)` is the field of fractions of `MvPolynomial ℕ (ZMod p)`. A finitely generated extension is one that is essentially of finite type (`Algebra.EssFiniteType`), and a separable extension is one that is separable in the sense of Mathlib (`Algebra.IsTranscendentalSeparable`), which agrees with Definition 3.2.2 by `isSeparablyPlaced_iff_isTranscendentalSeparable`.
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

/-- A purely transcendental extension `F(T)` of an F-finite field `F` is in class (FU): `T ⊆ K` is algebraically independent over `F` and generates `K` over `F`. -/
theorem isFU_of_adjoin_eq_top {F : Type u} [Field F] [CharP F p] [Algebra F K] {T : Set K}
    (hT : AlgebraicIndependent F ((↑) : T → K)) (htop : IntermediateField.adjoin F T = ⊤)
    (hF : IsFFiniteField F p) : IsFU p K := by
  have : Algebra.IsSeparable (IntermediateField.adjoin F T) K := ⟨fun x => by
    have hx : x ∈ IntermediateField.adjoin F T := htop ▸ IntermediateField.mem_top
    exact isSeparable_algebraMap (K := K) (⟨x, hx⟩ : IntermediateField.adjoin F T)⟩
  exact isFU_of_separablyGenerated hT hF

/-- The variables of `MvPolynomial σ k`, in its field of fractions, are algebraically independent over `k`. -/
theorem algebraicIndependent_X_fractionRing (σ k : Type*) [Field k] :
    AlgebraicIndependent k (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) ∘
      MvPolynomial.X) :=
  (MvPolynomial.algebraicIndependent_X σ k).map'
    (f := IsScalarTower.toAlgHom k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))
    (IsFractionRing.injective _ _)

/-- The field of fractions of `MvPolynomial σ k` is generated over `k` by the variables. -/
theorem adjoin_range_X_fractionRing (σ k : Type*) [Field k] :
    IntermediateField.adjoin k (Set.range (algebraMap (MvPolynomial σ k)
      (FractionRing (MvPolynomial σ k)) ∘ MvPolynomial.X)) = ⊤ := by
  set E := IntermediateField.adjoin k (Set.range (algebraMap (MvPolynomial σ k)
    (FractionRing (MvPolynomial σ k)) ∘ MvPolynomial.X))
  have hmem (a : MvPolynomial σ k) : algebraMap _ (FractionRing (MvPolynomial σ k)) a ∈ E := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ c
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact mul_mem ha (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) x
  exact div_mem (hmem a) (hmem b)

/-- **The field `𝔽_p(t₁, t₂, ...)` is in class (FU)** (Proposition 23.2.7, last assertion, first claim). It is purely transcendental over the perfect, hence F-finite, field `𝔽_p`. -/
theorem isFU_mvPolynomial : IsFU p (FractionRing (MvPolynomial ℕ (ZMod p))) :=
  isFU_of_adjoin_eq_top (algebraicIndependent_X_fractionRing ℕ (ZMod p)).to_subtype_range
    (adjoin_range_X_fractionRing ℕ (ZMod p)) (isFFiniteField_of_perfectRing (ZMod p) p)

/-- **Finitely generated separable extensions of purely transcendental extensions of F-finite fields are in class (FU).** Let `F` be F-finite, `L = F(T)` with `T` algebraically independent over `F`, and `K` a finitely generated separable extension of `L`. Then `K` is in class (FU). A separating transcendence basis `x` of `K / L` and the image of `T` are together algebraically independent over `F`, they generate `L(x)` over `F`, and `K / L(x)` is separable algebraic, so Proposition 23.2.7(3) applies. -/
theorem isFU_of_essFiniteType {F : Type u} {L : Type*} [Field F] [CharP F p] [Field L]
    [Algebra F L] [Algebra L K] [Algebra F K] [IsScalarTower F L K] {T : Set L}
    (hT : AlgebraicIndependent F ((↑) : T → L)) (htop : IntermediateField.adjoin F T = ⊤)
    (hF : IsFFiniteField F p) [Algebra.EssFiniteType L K]
    [Algebra.IsTranscendentalSeparable L K] : IsFU p K := by
  have : Algebra.EssFiniteType L (⊤ : IntermediateField L K) :=
    .of_surjective (IntermediateField.topEquiv (F := L) (E := K)).symm.toAlgHom
      IntermediateField.topEquiv.symm.surjective
  have := Algebra.IsTranscendentalSeparable.forall_isSeparablyGenerated (k := L) (K := K) ⊤ this
  obtain ⟨s, hs, hsep⟩ := (IntermediateField.topEquiv (F := L) (E := K)).isSeparablyGenerated
  set T' := Set.range (Sum.elim ((↑) : s → K) (algebraMap L K ∘ ((↑) : T → L)))
  -- The image of `L` lies in `F(T')`, since `L = F(T)`.
  have hL (l : L) : algebraMap L K l ∈ IntermediateField.adjoin F T' := by
    have hl : l ∈ IntermediateField.adjoin F T := htop ▸ IntermediateField.mem_top
    have h1 : algebraMap L K l ∈
        (IntermediateField.adjoin F T).map (IsScalarTower.toAlgHom F L K) := ⟨l, hl, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    exact IntermediateField.adjoin.mono F _ _
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨Sum.inr ⟨t, ht⟩, rfl⟩) h1
  -- `L(x)` and `F(T')` are the same subfield of `K`.
  have heq : (IntermediateField.adjoin L s).toSubfield =
      (IntermediateField.adjoin F T').toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | hy)
      · exact hL l
      · exact Subfield.subset_closure (Or.inr ⟨Sum.inl ⟨_, hy⟩, rfl⟩)
    · rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨i | i, rfl⟩)
      · rw [IsScalarTower.algebraMap_apply F L K]
        exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
      · exact Subfield.subset_closure (Or.inr i.2)
      · exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
  -- So `K / F(T')` is separable, from `K / L(x)` by the tower `L(x) ⊆ F(T') ⊆ K`.
  have hle (y : K) (hy : y ∈ IntermediateField.adjoin L s) :
      y ∈ IntermediateField.adjoin F T' := by
    show y ∈ (IntermediateField.adjoin F T').toSubfield
    rw [← heq]
    exact hy
  let : Algebra (IntermediateField.adjoin L s) (IntermediateField.adjoin F T') :=
    ((IntermediateField.adjoin L s).val.toRingHom.codRestrict (IntermediateField.adjoin F T')
      fun y => hle y y.2).toAlgebra
  have : IsScalarTower (IntermediateField.adjoin L s) (IntermediateField.adjoin F T') K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable (IntermediateField.adjoin F T') K :=
    ⟨fun x => (Algebra.IsSeparable.isSeparable (IntermediateField.adjoin L s) x).tower_top _⟩
  exact isFU_of_separablyGenerated (hT.sumElim_comp hs.1).to_subtype_range hF

/-- **Finitely generated separable extensions of `𝔽_p(t₁, t₂, ...)` are in class (FU)** (Proposition 23.2.7, last assertion, second claim). -/
theorem isFU_of_essFiniteType_mvPolynomial {K : Type} [Field K] [CharP K p]
    [Algebra (FractionRing (MvPolynomial ℕ (ZMod p))) K]
    [Algebra.EssFiniteType (FractionRing (MvPolynomial ℕ (ZMod p))) K]
    [Algebra.IsTranscendentalSeparable (FractionRing (MvPolynomial ℕ (ZMod p))) K] : IsFU p K := by
  let L := FractionRing (MvPolynomial ℕ (ZMod p))
  let _ : Algebra (ZMod p) K := ((algebraMap L K).comp (algebraMap (ZMod p) L)).toAlgebra
  have : IsScalarTower (ZMod p) L K := .of_algebraMap_eq fun _ => rfl
  exact isFU_of_essFiniteType (F := ZMod p) (L := L)
    (algebraicIndependent_X_fractionRing ℕ (ZMod p)).to_subtype_range
    (adjoin_range_X_fractionRing ℕ (ZMod p)) (isFFiniteField_of_perfectRing (ZMod p) p)

end Singularity
