/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Extension
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Singularity.Valuation.ExtensionComparable
import Singularity.Valuation.RankDimension
import Singularity.Valuation.RankOneArchimedean
import Singularity.Valuation.T1CompleteCase
import Singularity.Valuation.T1KummerArtinSchreier

/-!
# The algebraic maximality of the henselization of `k(x)`

This file is part of the Lean proof of Target T1 (milestone S10). The file `Singularity/Valuation/T1CompleteCase.lean` states the hypothesis `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal p r`: in the setting of Target T1, the henselization of `B = k(x)` in `Ω` is algebraically maximal, for a value basis `x` of `V` (Volume 9, Section 3.55, fact (M1) of the handbook). This file proves it for each prime `p`, by transport from the Hahn model `Singularity.t1Base` of `Singularity/Valuation/T1HahnBase.lean`. The Hahn model is algebraically maximal by `Singularity.isAlgebraicallyMaximalWithin_t1Base`. The file proves a general form for elements `y` of `Ω` with free values, so that it also gives the hypothesis `MonomialBaseMaximal` of the perturbation lemma (Volume 5, Corollary 4.5.6).

## Main results

* `Singularity.isAlgebraicallyMaximalWithin_of_ringEquiv`: a valued isomorphism of henselian subfields of algebraically closed fields keeps algebraic maximality (Section 3.45, fact (a)).
* `Singularity.exists_smul_eq_of_comap_eq`: in a finite Galois extension, two valuation rings with the same intersection with the base are conjugate [Kuh-book].
* `Singularity.exists_valued_separableClosure`: if `W₁ ∩ K = W₂ ∩ K`, then the separable closure of `K` in `Ω₁` has a valued `K`-embedding into `Ω₂`.
* `Singularity.exists_ringEquiv_henselizationOver`: the henselizations of `K` in `Ω₁` and in `Ω₂` are valued isomorphic.
* `Singularity.isAlgebraicallyMaximalWithin_henselizationOver`: the algebraic maximality of the henselization depends only on the valuation ring of `K`.
* `Singularity.mulArchimedean_of_ringKrullDim_eq_one`: a valuation ring of dimension 1 with a value group of finite rational rank has an archimedean value group.
* `Singularity.mulArchimedean_of_comap_eq`: an algebraic extension keeps an archimedean value group.
* `Singularity.exists_valuation_aeval_eq_dominant`: each polynomial in `y` has the value of its dominant monomial (Section 3.53).
* `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`: the general form of fact (M1). For `y ∈ Ω` algebraically independent over `k` with values that are linearly independent over `ℤ`, the henselization of `k(y)` is algebraically maximal.
* `Singularity.algebraicIndependent_of_valuation_laurentMonomial`: elements with free values are algebraically independent (Section 3.53).
* `Singularity.isAlgebraicallyMaximalIn_henselization_of_comap_eq`: fact (M1) for a value basis of a valuation of rank 1, with any transcendence degree. Target T6 uses it for the Abhyankar cell.
* `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`: the same in the setting of Target T1. This is the statement of the hypothesis `MonomialBaseMaximal p r` of the perturbation lemma.
* `Singularity.monomialAlgebraicallyMaximal_holds`: fact (M1) in the form `MonomialAlgebraicallyMaximal p r`, for a prime `p`.
* `Singularity.completeCase_of_henselizationDense`: `HenselizationDense p r` gives `CompleteCase p r`, for a prime `p`.

## The proof

1. The value group of `W` is archimedean, because `V` has dimension 1 and `Ω` is algebraic over `K`. The map `ε : a ↦ v(y ^ a)` is an isomorphism of `ℤ ^ r` onto an archimedean subgroup `Γ` of the value group, because the values of `y` are linearly independent.
2. Each polynomial `f ≠ 0` has a monomial `y ^ d` of largest value, and `v(f(y)) = v(y ^ d)`. Here `B = k(y)` is the image of the rational function field `k(X)`. The same monomial `X ^ d` gives the order of the image of `f` in the Hahn field over `Γ`. So the valuation ring of `Ω` and the valuation ring of the Hahn model have the same intersection with `k(X)`.
3. Let `φ` be a valued embedding into `Ω₂` of a subfield `E` of `Ω₁`, and let `α ∈ Ω₁` be separable over `E`. Let `L` be the normal closure of `E(α)` over `E`. Extend `φ` to `L` in some way. The two valuation rings of `L` that we get are conjugate under `Gal(L/E)`. So a change by an automorphism of `L` gives a valued extension of `φ` to `L`. By Zorn's lemma, the separable closure of `k(X)` has a valued embedding.
4. The image of the henselization is henselian, so it contains the henselization of the image, and conversely. So the two henselizations of `k(X)` are valued isomorphic.
5. Let `α` be algebraic over the henselization `H₁` with `H₁(α)` immediate. A valued embedding of `H₁(α)` over the isomorphism `H₁ ≅ H₂` sends `α` to an element `β` with `H₂(β)` immediate over `H₂`. So `β ∈ H₂` and `α ∈ H₁`.
6. For a value basis `x` of `V`, the images of `x` in `Ω` have linearly independent values. By the dominant monomial, they are algebraically independent over `k`.

## What is not proved

* The case of characteristic 0 is not treated. The theorems assume that `p` is prime, because the algebraic maximality of the Hahn model is proved only for a prime `p`.
* `HenselizationDense p r` (Lemma 4.5.1 and fact (M2) of Section 3.55) is still a hypothesis of `Singularity.completeCase_of_henselizationDense`.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 3.45, fact (a); Section 3.53; Section 3.55, fact (M1) and Proposition 3.55.3.
* The handbook, Volume 5, Corollary 4.5.6 and Theorem 4.5.24 (a second proof of the algebraic maximality).
* The handbook, Volume 3, Lemma 1.2.6.
* [Kuh-book] F.-V. Kuhlmann, Valuation theory, book in preparation. The conjugacy of the extensions of a valuation to a normal extension, in step 3 of the proof.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial IntermediateField
open scoped Pointwise

namespace Singularity

/-! ### Values and membership -/

section Values

variable {Ω : Type*} [Field Ω]

/-- A strict inequality of values in terms of membership: `w(a) < w(b)` if and only if `b ≠ 0` and either `a = 0` or `b / a ∉ W`. -/
theorem valuation_lt_iff_div_notMem (W : ValuationSubring Ω) (a b : Ω) :
    W.valuation a < W.valuation b ↔ b ≠ 0 ∧ (a = 0 ∨ b / a ∉ W) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Valuation.pos_iff]
  have hle : W.valuation b ≤ W.valuation a ↔ b / a ∈ W := by
    rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ha)]
  rw [← not_le, hle]
  constructor
  · intro h
    refine ⟨?_, Or.inr h⟩
    rintro rfl
    exact h (by simp)
  · rintro ⟨-, h⟩
    exact h.resolve_left ha

/-- Let `f₁ : A → Ω₁` and `f₂ : A → Ω₂` be field homomorphisms such that `f₁ a ∈ W₁` if and only if `f₂ a ∈ W₂`. Then they give the same strict inequalities of values. -/
theorem valuation_lt_iff_of_mem_iff {Ω₁ Ω₂ A : Type*} [Field Ω₁] [Field Ω₂] [Field A]
    (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂) (f₁ : A →+* Ω₁) (f₂ : A →+* Ω₂)
    (h : ∀ a, f₂ a ∈ W₂ ↔ f₁ a ∈ W₁) (a b : A) :
    W₂.valuation (f₂ a) < W₂.valuation (f₂ b) ↔ W₁.valuation (f₁ a) < W₁.valuation (f₁ b) := by
  rw [valuation_lt_iff_div_notMem, valuation_lt_iff_div_notMem, ← map_div₀, ← map_div₀, h,
    map_ne_zero_iff f₂ f₂.injective, map_ne_zero_iff f₁ f₁.injective,
    map_eq_zero_iff f₂ f₂.injective, map_eq_zero_iff f₁ f₁.injective]

/-- **Valuation rings along a valued isomorphism.** Let `e : A ≃ B` be compatible with the valuation rings: `j₂ (e a) ∈ W₂` if and only if `j₁ a ∈ W₁`. Then `e` restricts to an isomorphism of `W₁ ∩ A` with `W₂ ∩ B`. -/
def comapRingEquivOfMemIff {A B Ω₁ Ω₂ : Type*} [Field A] [Field B] [Field Ω₁] [Field Ω₂]
    (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂) (j₁ : A →+* Ω₁) (j₂ : B →+* Ω₂)
    (e : A ≃+* B) (h : ∀ a, j₂ (e a) ∈ W₂ ↔ j₁ a ∈ W₁) : W₁.comap j₁ ≃+* W₂.comap j₂ where
  toFun a := ⟨e a.1, (h a.1).2 a.2⟩
  invFun b := ⟨e.symm b.1, (h _).1 (by rw [e.apply_symm_apply]; exact b.2)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)

end Values

/-! ### Embeddings over a henselian field keep the valuation ring -/

section Henselian

variable {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂]
  [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)

/-- **An embedding over a henselian field keeps the valuation ring** (Volume 9, Section 3.45, fact (a) of the handbook). Let `W₁ ∩ K` and `W₂ ∩ K` be henselian and equal. Let `y` be integral over `K` in an intermediate field `L` of `Ω₁`, and let `ψ : L → Ω₂` be a `K`-embedding. Then `ψ y ∈ W₂` if and only if `y ∈ W₁`. Both values are fixed by the constant coefficient of the minimal polynomial of `y`. -/
theorem apply_mem_iff_of_henselian [HenselianLocalRing (W₁.comap (algebraMap K Ω₁))]
    [HenselianLocalRing (W₂.comap (algebraMap K Ω₂))]
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁)
    {L : IntermediateField K Ω₁} (ψ : L →ₐ[K] Ω₂) (y : L) (hy : IsIntegral K y) :
    ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
  have h1 : IsIntegral K (y : Ω₁) := hy.map L.val
  have h2 : IsIntegral K (ψ y) := hy.map ψ
  have hm2 : minpoly K (ψ y) = minpoly K y := minpoly.algHom_eq ψ ψ.injective y
  have hm1 : minpoly K (y : Ω₁) = minpoly K y := minpoly.algHom_eq L.val L.val.injective y
  have e1 := valuation_pow_natDegree_minpoly W₁ h1
  have e2 := valuation_pow_natDegree_minpoly W₂ h2
  rw [hm1] at e1
  rw [hm2] at e2
  have hn : (minpoly K y).natDegree ≠ 0 := (minpoly.natDegree_pos hy).ne'
  rw [← W₁.valuation_le_one_iff, ← W₂.valuation_le_one_iff, ← pow_le_one_iff hn,
    ← pow_le_one_iff (x := W₁.valuation (y : Ω₁)) hn, e1, e2, W₁.valuation_le_one_iff,
    W₂.valuation_le_one_iff, hK]

end Henselian

/-! ### The transport of algebraic maximality -/

section Transport

variable {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
  (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)

/-- **Algebraic maximality is kept by a valued isomorphism** (Volume 9, Section 3.45, fact (a) of the handbook). Let `F₁ ⊆ Ω₁` and `F₂ ⊆ Ω₂` be subfields of algebraically closed fields with henselian valuation rings `W₁ ∩ F₁` and `W₂ ∩ F₂`. Let `φ : F₁ ≃ F₂` be an isomorphism with `φ a ∈ W₂` if and only if `a ∈ W₁`. If `F₂` is algebraically maximal in `Ω₂`, then `F₁` is algebraically maximal in `Ω₁`.

Let `α` be algebraic over `F₁` with `F₁(α)` immediate over `F₁`. Choose an `F₁`-embedding `ψ` of `F₁(α)` into `Ω₂` over `φ`. It keeps the valuation ring (`Singularity.apply_mem_iff_of_henselian`), so it keeps the strict inequalities of values. Thus `F₂(ψ α) ⊆ ψ(F₁(α))` is immediate over `F₂`, and `ψ α ∈ F₂`. Then `α ∈ F₁`. -/
theorem isAlgebraicallyMaximalWithin_of_ringEquiv (F₁ : Subfield Ω₁) (F₂ : Subfield Ω₂)
    [HenselianLocalRing (W₁.comap (algebraMap F₁ Ω₁))]
    [HenselianLocalRing (W₂.comap (algebraMap F₂ Ω₂))]
    (φ : F₁ ≃+* F₂) (hφ : ∀ a : F₁, (φ a : Ω₂) ∈ W₂ ↔ (a : Ω₁) ∈ W₁)
    (h : IsAlgebraicallyMaximalWithin W₂ F₂) : IsAlgebraicallyMaximalWithin W₁ F₁ := by
  intro α hα himm
  let _ : Algebra F₁ Ω₂ := ((algebraMap F₂ Ω₂).comp (φ : F₁ →+* F₂)).toAlgebra
  have hφ' : ∀ a : F₁, algebraMap F₁ Ω₂ a = (φ a : Ω₂) := fun _ => rfl
  have : HenselianLocalRing (W₂.comap (algebraMap F₁ Ω₂)) :=
    henselianLocalRing_of_ringEquiv (comapRingEquiv W₂ (algebraMap F₂ Ω₂) (algebraMap F₁ Ω₂)
      φ.symm fun b => by rw [hφ', RingEquiv.apply_symm_apply]; rfl)
  have hint : IsIntegral F₁ α := hα.isIntegral
  have : Algebra.IsAlgebraic F₁ F₁⟮α⟯ := isAlgebraic_adjoin_simple hint
  let ψ : F₁⟮α⟯ →ₐ[F₁] Ω₂ := IsAlgClosed.lift
  have hmem : ∀ y : F₁⟮α⟯, ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := fun y =>
    apply_mem_iff_of_henselian W₁ W₂ (fun a => hφ a) ψ y (Algebra.IsIntegral.isIntegral y)
  have hlt : ∀ y z : F₁⟮α⟯, W₂.valuation (ψ y) < W₂.valuation (ψ z) ↔
      W₁.valuation (y : Ω₁) < W₁.valuation (z : Ω₁) := fun y z =>
    valuation_lt_iff_of_mem_iff W₁ W₂ (F₁⟮α⟯.val : F₁⟮α⟯ →+* Ω₁) (ψ : F₁⟮α⟯ →+* Ω₂) hmem y z
  set β := ψ (AdjoinSimple.gen F₁ α) with hβ
  have hβalg : IsAlgebraic F₂ β := by
    refine ⟨(minpoly F₁ α).map (φ : F₁ →+* F₂),
      (Polynomial.map_ne_zero_iff φ.injective).2 (minpoly.ne_zero hint), ?_⟩
    rw [aeval_def, eval₂_map]
    change eval₂ (algebraMap F₁ Ω₂) β (minpoly F₁ α) = 0
    rw [← aeval_def, hβ, aeval_algHom_apply, ← minpoly_gen, minpoly.aeval, map_zero]
  let E : IntermediateField F₂ Ω₂ := ψ.fieldRange.toSubfield.toIntermediateField fun b =>
    AlgHom.mem_fieldRange.2 ⟨algebraMap F₁ F₁⟮α⟯ (φ.symm b), by
      rw [AlgHom.commutes, hφ', RingEquiv.apply_symm_apply]; rfl⟩
  have hβE : F₂⟮β⟯ ≤ E := adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
  have himm2 : IsImmediateWithin W₂ F₂ (F₂⟮β⟯ : Set Ω₂) := by
    intro z hz hz0
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 (hβE hz)
    have hy0 : (y : Ω₁) ≠ 0 := by
      intro hy
      apply hz0
      rw [show y = 0 from Subtype.ext hy, map_zero]
    obtain ⟨a, ha, hlt1⟩ := himm (y : Ω₁) y.2 hy0
    refine ⟨φ ⟨a, ha⟩, (φ ⟨a, ha⟩).2, ?_⟩
    have := (hlt (y - algebraMap F₁ F₁⟮α⟯ ⟨a, ha⟩) y).2 hlt1
    rwa [map_sub, AlgHom.commutes, hφ'] at this
  obtain hβF := h β hβalg himm2
  set c := φ.symm ⟨β, hβF⟩
  have hc : algebraMap F₁ F₁⟮α⟯ c = AdjoinSimple.gen F₁ α := by
    apply ψ.injective
    change ψ (algebraMap F₁ F₁⟮α⟯ c) = ψ (AdjoinSimple.gen F₁ α)
    rw [AlgHom.commutes, hφ', RingEquiv.apply_symm_apply]
  have : ((algebraMap F₁ F₁⟮α⟯ c : F₁⟮α⟯) : Ω₁) = α := by rw [hc]; rfl
  rw [← this]
  exact c.2

end Transport

/-! ### Conjugate valuation rings -/

section Conjugate

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **The extensions of a valuation to a finite Galois extension are conjugate** [Kuh-book]. Let `L/K` be finite Galois and let `U₁`, `U₂` be valuation subrings of `L` with `U₁ ∩ K = U₂ ∩ K`. Then `σ U₁ = U₂` for some `σ ∈ Gal(L/K)`.

Suppose not. For each `σ`, `Singularity.exists_isIntegral_sub_one_of_ne` gives `a_σ` integral over `A = U₁ ∩ K` with `a_σ ≡ 1` for `σ U₁` and `a_σ ≡ 0` for `U₂`. Let `b = 1 - ∏_σ (1 - a_σ)`. Then `b ≡ 0` for `U₂`, and `τ b ≡ 1` for `U₁` and each `τ`. The norm of `b` then has value `1` for `U₁` and value less than `1` for `U₂`. This is not possible, since `U₁ ∩ K = U₂ ∩ K`. -/
theorem exists_smul_eq_of_comap_eq (U₁ U₂ : ValuationSubring L)
    (h : U₂.comap (algebraMap K L) = U₁.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, σ • U₁ = U₂ := by
  classical
  by_contra hne
  push Not at hne
  set A := U₁.comap (algebraMap K L) with hA
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ha : ∀ σ : L ≃ₐ[K] L, ∃ a : L, IsIntegral A a ∧ (σ • U₁).valuation (a - 1) < 1 ∧
      U₂.valuation a < 1 := fun σ =>
    exists_isIntegral_sub_one_of_ne (comap_pointwise_smul σ U₁) h (hne σ)
  choose a hai ha1 ha2 using ha
  set b : L := 1 - ∏ σ, (1 - a σ) with hb
  have hint : ∀ τ : L ≃ₐ[K] L, IsIntegral A (τ b) := by
    intro τ
    have hbi : IsIntegral A b :=
      isIntegral_one.sub (IsIntegral.prod _ fun σ _ => isIntegral_one.sub (hai σ))
    exact hbi.map ((τ : L →ₐ[K] L).restrictScalars A)
  have hint' : ∀ τ σ : L ≃ₐ[K] L, IsIntegral A (1 - τ (a σ)) := fun τ σ =>
    isIntegral_one.sub ((hai σ).map ((τ : L →ₐ[K] L).restrictScalars A))
  -- `b ≡ 0` for `U₂`.
  have hb2 : U₂.valuation b < 1 := by
    have := valuation_prod_sub_one_lt_one U₂ Finset.univ (fun σ => 1 - a σ) fun σ _ => by
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact ha2 σ
    rwa [← Valuation.map_neg, neg_sub] at this
  -- `τ b ≡ 1` for `U₁`.
  have hb1 : ∀ τ : L ≃ₐ[K] L, U₁.valuation (τ b - 1) < 1 := by
    intro τ
    have e : τ b - 1 = -∏ σ, (1 - τ (a σ)) := by
      rw [hb, map_sub, map_one, map_prod]
      simp only [map_sub, map_one]
      ring
    rw [e, Valuation.map_neg, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ⁻¹),
      map_mul]
    have h1 : U₁.valuation (1 - τ (a τ⁻¹)) < 1 := by
      have := (valuation_inv_smul_lt_one_iff τ U₁ (a τ⁻¹ - 1)).1 (ha1 τ⁻¹)
      rwa [map_sub, map_one, ← Valuation.map_neg, neg_sub] at this
    have h2 : U₁.valuation (∏ σ ∈ Finset.univ.erase τ⁻¹, (1 - τ (a σ))) ≤ 1 := by
      rw [U₁.valuation_le_one_iff]
      exact prod_mem fun σ _ => mem_of_isIntegral (A := A) rfl (hint' τ σ)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  -- The norm of `b`.
  have hN := Algebra.norm_eq_prod_automorphisms K b
  set N := Algebra.norm K b
  have hN1 : U₁.valuation (algebraMap K L N - 1) < 1 := by
    rw [hN]
    exact valuation_prod_sub_one_lt_one U₁ Finset.univ _ fun τ _ => hb1 τ
  have hNv : U₁.valuation (algebraMap K L N) = 1 := by
    have e : algebraMap K L N = 1 + (algebraMap K L N - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hN2 : U₂.valuation (algebraMap K L N) < 1 := by
    rw [hN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)), map_mul]
    have h2 : U₂.valuation (∏ τ ∈ (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1, τ b) ≤ 1 := by
      rw [U₂.valuation_le_one_iff]
      exact prod_mem fun τ _ => mem_of_isIntegral (A := A) h (hint τ)
    refine lt_of_le_of_lt (mul_le_of_le_one_right' h2) ?_
    simpa using hb2
  rw [← valuation_comap_lt_one_iff, h, valuation_comap_lt_one_iff, hNv] at hN2
  exact lt_irrefl _ hN2

end Conjugate

/-! ### Valued embeddings of the separable closure -/

section Extension

variable {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂]
  [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)

/-- A lift `φ : L → Ω₂` of `K → Ω₂`, for an intermediate field `L` of `Ω₁`, is valued if `φ y ∈ W₂` if and only if `y ∈ W₁`. -/
def IsValuedLift (φ : Lifts K Ω₁ Ω₂) : Prop :=
  ∀ y : φ.carrier, φ.emb y ∈ W₂ ↔ (y : Ω₁) ∈ W₁

omit [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] in
/-- The lift `K → Ω₂` of `K` itself is valued if `W₁ ∩ K = W₂ ∩ K`. -/
theorem isValuedLift_bot (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁) :
    IsValuedLift W₁ W₂ (⊥ : Lifts K Ω₁ Ω₂) := by
  intro y
  obtain ⟨a, rfl⟩ := (botEquiv K Ω₁).symm.surjective y
  change algebraMap K Ω₂ (botEquiv K Ω₁ ((botEquiv K Ω₁).symm a)) ∈ W₂ ↔ _
  rw [AlgEquiv.apply_symm_apply, hK, botEquiv_symm]
  rfl

omit [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] in
/-- The union of a nonempty chain of valued lifts is valued. -/
theorem isValuedLift_union (c : Set (Lifts K Ω₁ Ω₂)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (hv : ∀ φ ∈ c, IsValuedLift W₁ W₂ φ) : IsValuedLift W₁ W₂ (Lifts.union c hc) := by
  intro y
  have : Nonempty c := hne.to_subtype
  have hdir : Directed (· ≤ ·) (fun i : c => i.1.carrier) :=
    hc.directedOn.directed_val.mono_comp _ fun _ _ h => h.1
  have hy : (y : Ω₁) ∈ ((⨆ i : c, i.1.carrier : IntermediateField K Ω₁) : Set Ω₁) := by
    rw [← Lifts.carrier_union c hc]
    exact y.2
  rw [coe_iSup_of_directed hdir, Set.mem_iUnion] at hy
  obtain ⟨i, hi⟩ := hy
  have hle := Lifts.le_union c hc i.2
  have e := hle.2 ⟨y, hi⟩
  have hy' : inclusion hle.1 ⟨y, hi⟩ = y := rfl
  rw [hy'] at e
  rw [e]
  exact hv i.1 i.2 ⟨y, hi⟩

/-- **A valued lift extends to a separable element** (the conjugacy of the extensions of a valuation to a normal extension, [Kuh-book]). Let `φ` be a valued lift and let `α ∈ Ω₁` be separable over `K` and outside the domain `E` of `φ`. Let `L` be the splitting field over `E` of the minimal polynomial of `α`. Extend `φ` to some `ψ₀ : L → Ω₂`. The valuation rings `W₁ ∩ L` and `ψ₀⁻¹ W₂` have the same intersection with `E`, so they are conjugate by some `σ ∈ Gal(L/E)` (`Singularity.exists_smul_eq_of_comap_eq`). Then `ψ₀ ∘ σ` is a valued lift with domain `L`. -/
theorem exists_isValuedLift_gt (φ : Lifts K Ω₁ Ω₂) (hφ : IsValuedLift W₁ W₂ φ) {α : Ω₁}
    (hα : IsSeparable K α) (hαφ : α ∉ φ.carrier) :
    ∃ φ' : Lifts K Ω₁ Ω₂, φ < φ' ∧ IsValuedLift W₁ W₂ φ' := by
  classical
  set E := φ.carrier with hE
  let _ : Algebra E Ω₂ := φ.emb.toAlgebra
  have hαE : IsSeparable E α := hα.tower_top E
  set f := minpoly E α with hf
  set L : IntermediateField E Ω₁ := adjoin E (f.rootSet Ω₁) with hL
  have hsp : (f.map (algebraMap E Ω₁)).Splits := IsAlgClosed.splits _
  have : f.IsSplittingField E L := adjoin_rootSet_isSplittingField hsp
  have : FiniteDimensional E L := IsSplittingField.finiteDimensional L f
  have : IsGalois E L := IsGalois.of_separable_splitting_field (p := f) hαE
  have hαL : α ∈ L := subset_adjoin E _
    ((mem_rootSet_of_ne (minpoly.ne_zero hαE.isIntegral)).2 (minpoly.aeval E α))
  let ψ₀ : L →ₐ[E] Ω₂ := IsAlgClosed.lift
  set U₁ := W₁.comap (algebraMap L Ω₁) with hU₁
  set U₂ := W₂.comap (ψ₀ : L →+* Ω₂) with hU₂
  have hU : U₂.comap (algebraMap E L) = U₁.comap (algebraMap E L) := by
    ext e
    simp only [hU₁, hU₂, ValuationSubring.mem_comap]
    change ψ₀ (algebraMap E L e) ∈ W₂ ↔ _
    rw [AlgHom.commutes]
    exact hφ e
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_comap_eq U₁ U₂ hU
  let ψ : L →ₐ[E] Ω₂ := ψ₀.comp σ.toAlgHom
  have hψ : ∀ y : L, ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
    intro y
    have : σ y ∈ U₂ ↔ y ∈ U₁ := by
      rw [← hσ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
        AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact this
  let φ' : Lifts K Ω₁ Ω₂ := ⟨L.restrictScalars K, ψ.restrictScalars K⟩
  refine ⟨φ', Lifts.lt_iff.mpr ⟨?_, AlgHom.toRingHom_injective ψ.comp_algebraMap⟩, fun y => hψ y⟩
  rw [IsConcreteLE.lt_iff_le_and_exists]
  exact ⟨fun z hz => L.algebraMap_mem ⟨z, hz⟩, α, hαL, hαφ⟩

/-- **A valued embedding of the separable closure.** Let `W₁ ∩ K = W₂ ∩ K`. Then there is a `K`-embedding `ψ` of the separable closure of `K` in `Ω₁` into `Ω₂` with `ψ y ∈ W₂` if and only if `y ∈ W₁`. This follows from Zorn's lemma and `Singularity.exists_isValuedLift_gt`. -/
theorem exists_valued_separableClosure
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁) :
    ∃ ψ : separableClosure K Ω₁ →ₐ[K] Ω₂, ∀ y, ψ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
  obtain ⟨φ, -, hφ⟩ := zorn_le_nonempty₀ {φ : Lifts K Ω₁ Ω₂ | IsValuedLift W₁ W₂ φ}
    (fun c hcs hc y hy => ⟨Lifts.union c hc, isValuedLift_union W₁ W₂ c hc ⟨y, hy⟩ hcs,
      fun z hz => Lifts.le_union c hc hz⟩) ⊥ (isValuedLift_bot W₁ W₂ hK)
  have hle : separableClosure K Ω₁ ≤ φ.carrier := by
    intro α hα
    by_contra hαφ
    obtain ⟨φ', hlt, hv⟩ := exists_isValuedLift_gt W₁ W₂ φ hφ.prop
      (mem_separableClosure_iff.1 hα) hαφ
    exact hφ.not_gt hv hlt
  exact ⟨φ.emb.comp (inclusion hle), fun y => hφ.prop (inclusion hle y)⟩

end Extension

/-! ### Henselizations of valued isomorphic fields -/

section Henselization

variable {K Ω₁ Ω₂ : Type*} [Field K] [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂]
  [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] (W₁ : ValuationSubring Ω₁) (W₂ : ValuationSubring Ω₂)

/-- **The henselizations of a field with two embeddings are valued isomorphic** (Volume 9, Section 3.45, fact (a) of the handbook, with the conjugacy of extensions [Kuh-book]). Let `K` embed into algebraically closed fields `Ω₁` and `Ω₂` with `W₁ ∩ K = W₂ ∩ K`. Let `H₁` and `H₂` be the henselizations of `K` in `Ω₁` and `Ω₂`. Then there is an isomorphism `H₁ ≃ H₂` with `φ y ∈ W₂` if and only if `y ∈ W₁`.

Let `χ` be the restriction to `H₁` of a valued embedding of the separable closure (`Singularity.exists_valued_separableClosure`). Its image `I` is henselian, so `H₂ ⊆ I`. The inverse image `J ⊆ H₁` of `H₂` is henselian, so `H₁ ⊆ J`. Thus `I = H₂`. -/
theorem exists_ringEquiv_henselizationOver
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁) :
    ∃ φ : henselizationOver (F := K) W₁ ≃+* henselizationOver (F := K) W₂,
      ∀ y, (φ y : Ω₂) ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := by
  obtain ⟨ψ, hψ⟩ := exists_valued_separableClosure W₁ W₂ hK
  set H₁ := henselizationOver (F := K) W₁ with hH₁
  set H₂ := henselizationOver (F := K) W₂ with hH₂
  have : HenselianLocalRing (W₁.comap (algebraMap H₁ Ω₁)) :=
    henselianLocalRing_henselizationOver (F := K) W₁
  have : HenselianLocalRing (W₂.comap (algebraMap H₂ Ω₂)) :=
    henselianLocalRing_henselizationOver (F := K) W₂
  have hHS : H₁ ≤ separableClosure K Ω₁ := henselizationOver_le_separableClosure W₁
  let χ : H₁ →ₐ[K] Ω₂ := ψ.comp (inclusion hHS)
  have hχ : ∀ y : H₁, χ y ∈ W₂ ↔ (y : Ω₁) ∈ W₁ := fun y => hψ _
  -- The image `I` of `H₁`.
  let I : IntermediateField K Ω₂ := χ.fieldRange
  let e : H₁ ≃+* I := RingEquiv.ofBijective
    ((χ : H₁ →+* Ω₂).codRestrict I fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    ⟨fun a b hab => χ.injective (congrArg Subtype.val hab), fun z => by
      obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 z.2
      exact ⟨y, Subtype.ext hy⟩⟩
  have : HenselianLocalRing (W₂.comap (algebraMap I Ω₂)) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquivOfMemIff W₁ W₂ (algebraMap H₁ Ω₁) (algebraMap I Ω₂) e fun y => hχ y)
  have h21 : H₂ ≤ I := henselizationOver_le W₂ I
  -- The inverse image `J` of `H₂`.
  let C : IntermediateField K H₁ := H₂.comap χ
  let J : IntermediateField K Ω₁ := C.map H₁.val
  let g : C →+* H₂ := (χ.toRingHom.comp (C.val : C →+* H₁)).codRestrict H₂ fun y => y.2
  have hg : Function.Bijective g := by
    refine ⟨fun a b hab => Subtype.ext (χ.injective (congrArg Subtype.val hab)), fun z => ?_⟩
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 (h21 z.2)
    have hyC : y ∈ C := by
      change χ y ∈ H₂
      rw [hy]
      exact z.2
    exact ⟨⟨y, hyC⟩, Subtype.ext hy⟩
  let e' : J ≃+* H₂ := (equivMap C H₁.val).symm.toRingEquiv.trans (RingEquiv.ofBijective g hg)
  have he' : ∀ a : J, (e' a : Ω₂) ∈ W₂ ↔ (a : Ω₁) ∈ W₁ := by
    intro a
    obtain ⟨y, rfl⟩ := (equivMap C H₁.val).surjective a
    change χ ((equivMap C H₁.val).symm (equivMap C H₁.val y) : H₁) ∈ W₂ ↔ _
    rw [AlgEquiv.symm_apply_apply, coe_equivMap_apply]
    exact hχ y
  have : HenselianLocalRing (W₁.comap (algebraMap J Ω₁)) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquivOfMemIff W₁ W₂ (algebraMap J Ω₁) (algebraMap H₂ Ω₂) e' he').symm
  have hHJ : H₁ ≤ J := henselizationOver_le W₁ J
  have h12 : I ≤ H₂ := by
    intro z hz
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    obtain ⟨y', hy', hyy⟩ := (IntermediateField.mem_map C).1 (hHJ y.2)
    have : y' = y := Subtype.ext hyy
    rw [← this]
    exact hy'
  have hIH : I = H₂ := le_antisymm h12 h21
  exact ⟨e.trans (equivOfEq hIH).toRingEquiv, fun y => hχ y⟩

/-- **The algebraic maximality of the henselization depends only on the valued field** (Volume 9, Section 3.45, fact (a) of the handbook). Let `K` embed into algebraically closed fields `Ω₁` and `Ω₂` with `W₁ ∩ K = W₂ ∩ K`. If the henselization of `K` in `Ω₂` is algebraically maximal in `Ω₂`, then the henselization of `K` in `Ω₁` is algebraically maximal in `Ω₁`. -/
theorem isAlgebraicallyMaximalWithin_henselizationOver
    (hK : ∀ a : K, algebraMap K Ω₂ a ∈ W₂ ↔ algebraMap K Ω₁ a ∈ W₁)
    (h : IsAlgebraicallyMaximalWithin W₂ (henselizationOver (F := K) W₂).toSubfield) :
    IsAlgebraicallyMaximalWithin W₁ (henselizationOver (F := K) W₁).toSubfield := by
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_henselizationOver W₁ W₂ hK
  have : HenselianLocalRing
      (W₁.comap (algebraMap (henselizationOver (F := K) W₁).toSubfield Ω₁)) :=
    henselianLocalRing_henselizationOver (F := K) W₁
  have : HenselianLocalRing
      (W₂.comap (algebraMap (henselizationOver (F := K) W₂).toSubfield Ω₂)) :=
    henselianLocalRing_henselizationOver (F := K) W₂
  exact isAlgebraicallyMaximalWithin_of_ringEquiv W₁ W₂ _ _ φ hφ h

end Henselization

/-! ### Fields with the same image -/

section SameRange

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- If the image of `F` is in the image of `F'`, then the henselization of `F` is in the henselization of `F'`. -/
theorem henselizationOver_toSubfield_le {F F' : Type*} [Field F] [Field F'] [Algebra F Ω]
    [Algebra F' Ω] (h : (algebraMap F Ω).fieldRange ≤ (algebraMap F' Ω).fieldRange) :
    (henselizationOver (F := F) W).toSubfield ≤ (henselizationOver (F := F') W).toSubfield := by
  set H' := henselizationOver (F := F') W with hH'
  have hF : ∀ a : F, algebraMap F Ω a ∈ H'.toSubfield := fun a => by
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 (h (RingHom.mem_fieldRange.2 ⟨a, rfl⟩))
    rw [← hb]
    exact H'.algebraMap_mem b
  let E : IntermediateField F Ω := H'.toSubfield.toIntermediateField hF
  let e : H' ≃+* E :=
    { toFun := fun y => ⟨y, y.2⟩
      invFun := fun y => ⟨y, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : HenselianLocalRing (W.comap (algebraMap H' Ω)) :=
    henselianLocalRing_henselizationOver (F := F') W
  have : HenselianLocalRing (W.comap (algebraMap E Ω)) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquivOfMemIff W W (algebraMap H' Ω) (algebraMap E Ω) e fun _ => Iff.rfl)
  exact fun z hz => henselizationOver_le W E hz

/-- **Fields with the same image have the same henselization.** -/
theorem henselizationOver_toSubfield_eq {F F' : Type*} [Field F] [Field F'] [Algebra F Ω]
    [Algebra F' Ω] (h : (algebraMap F Ω).fieldRange = (algebraMap F' Ω).fieldRange) :
    (henselizationOver (F := F) W).toSubfield = (henselizationOver (F := F') W).toSubfield :=
  le_antisymm (henselizationOver_toSubfield_le W h.le) (henselizationOver_toSubfield_le W h.ge)

end SameRange

/-! ### Valuation rings that agree on monomials -/

section Monomials

/-- An additive character with values in a field has no zero value. -/
theorem addChar_apply_ne_zero {G F : Type*} [AddGroup G] [Field F] (m : AddChar G F) (γ : G) :
    m γ ≠ 0 := by
  intro h
  have := AddChar.map_add_eq_mul m γ (-γ)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

/-- If `a` and `b` have the values of `m γ` and `m δ`, then `a / b` has the value of `m (γ - δ)`. -/
theorem valuation_div_eq_of_addChar {G F Ω : Type*} [AddGroup G] [Field F] [Field Ω]
    (W : ValuationSubring Ω) (f : F →+* Ω) (m : AddChar G F) {a b : F} {γ δ : G}
    (ha : W.valuation (f a) = W.valuation (f (m γ)))
    (hb : W.valuation (f b) = W.valuation (f (m δ))) :
    W.valuation (f (a / b)) = W.valuation (f (m (γ - δ))) := by
  rw [map_div₀, map_div₀, ha, hb, ← map_div₀, ← map_div₀, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, div_eq_mul_inv]

/-- **Two valuation rings that agree on monomials.** Let `F` be the fraction field of `A`, with two embeddings `f₁ : F → Ω₁` and `f₂ : F → Ω₂`. Let `m` be an additive character of `G` with values in `F`. Suppose that `f₂ (m γ) ∈ W₂` if and only if `f₁ (m γ) ∈ W₁`, and that each `P ≠ 0` in `A` has the value of some `m γ` for both valuations at once. Then `f₂ a ∈ W₂` if and only if `f₁ a ∈ W₁`, for each `a ∈ F`. -/
theorem mem_iff_of_addChar {A F G Ω₁ Ω₂ : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [AddGroup G] [Field Ω₁] [Field Ω₂] (W₁ : ValuationSubring Ω₁)
    (W₂ : ValuationSubring Ω₂) (f₁ : F →+* Ω₁) (f₂ : F →+* Ω₂) (m : AddChar G F)
    (hm : ∀ γ, f₂ (m γ) ∈ W₂ ↔ f₁ (m γ) ∈ W₁)
    (h : ∀ P : A, P ≠ 0 → ∃ γ, W₁.valuation (f₁ (algebraMap A F P)) = W₁.valuation (f₁ (m γ)) ∧
      W₂.valuation (f₂ (algebraMap A F P)) = W₂.valuation (f₂ (m γ))) (a : F) :
    f₂ a ∈ W₂ ↔ f₁ a ∈ W₁ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, W₁.zero_mem, W₂.zero_mem]
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := A) a
  have hP : P ≠ 0 := by
    rintro rfl
    simp at ha
  obtain ⟨γ, h₁, h₂⟩ := h P hP
  obtain ⟨δ, h₁', h₂'⟩ := h Q (nonZeroDivisors.ne_zero hQ)
  rw [← W₁.valuation_le_one_iff, ← W₂.valuation_le_one_iff,
    valuation_div_eq_of_addChar W₁ f₁ m h₁ h₁', valuation_div_eq_of_addChar W₂ f₂ m h₂ h₂',
    W₁.valuation_le_one_iff, W₂.valuation_le_one_iff]
  exact hm (γ - δ)

end Monomials

/-! ### The dominant monomial -/

section Dominant

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (U : ValuationSubring L) {n : ℕ}
  {y : Fin n → L}

/-- **The dominant monomial** (Volume 9, Section 3.53 of the handbook). Let the nonzero constants have value 1, and let the Laurent monomials in `y` have distinct values. Then each polynomial `f ≠ 0` has a monomial `y ^ d` of largest value, and `f(y)` has the value of `y ^ d`. -/
theorem exists_valuation_aeval_eq_dominant (hy : ∀ i, y i ≠ 0)
    (hk : ∀ c : k, c ≠ 0 → U.valuation (algebraMap k L c) = 1)
    (hind : ∀ a : Fin n → ℤ, U.valuation (laurentMonomial y a) = 1 → a = 0)
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    ∃ d ∈ f.support, (∀ d' ∈ f.support,
        U.valuation (laurentMonomial y fun i => (d' i : ℤ)) ≤
          U.valuation (laurentMonomial y fun i => (d i : ℤ))) ∧
      U.valuation (MvPolynomial.aeval y f) = U.valuation (laurentMonomial y fun i => (d i : ℤ)) := by
  classical
  have hinj : ∀ d d' : Fin n →₀ ℕ, U.valuation (laurentMonomial y fun i => (d i : ℤ)) =
      U.valuation (laurentMonomial y fun i => (d' i : ℤ)) → d = d' := by
    intro d d' h
    have h0 : U.valuation (laurentMonomial y fun i => (d' i : ℤ)) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hy _)
    have h1 : U.valuation (laurentMonomial y ((fun i => (d i : ℤ)) - fun i => (d' i : ℤ))) = 1 := by
      rw [laurentMonomial_sub hy, map_div₀]
      exact (div_eq_one_iff_eq h0).2 h
    have h2 := hind _ h1
    ext i
    have h3 := congrFun h2 i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h3
    exact_mod_cast h3
  have hne : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hf)
  obtain ⟨d, hd, hmax⟩ := f.support.exists_max_image
    (fun d => U.valuation (laurentMonomial y fun i => (d i : ℤ))) hne
  refine ⟨d, hd, hmax, ?_⟩
  have hterm : ∀ d' ∈ f.support, U.valuation (algebraMap k L (f.coeff d') * ∏ i, y i ^ d' i) =
      U.valuation (laurentMonomial y fun i => (d' i : ℤ)) := by
    intro d' hd'
    rw [map_mul, hk _ (MvPolynomial.mem_support_iff.1 hd'), one_mul, laurentMonomial_natCast]
  have hsum := Valuation.map_sum_eq_of_lt U.valuation hd
    (f := fun d' => algebraMap k L (f.coeff d') * ∏ i, y i ^ d' i) fun d' hd' => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
      rw [hterm d' hd'.1, hterm d hd]
      exact lt_of_le_of_ne (hmax d' hd'.1) fun h => hd'.2 (hinj _ _ h)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', hsum, hterm d hd]

/-- **Free values give algebraic independence** (Volume 9, Section 3.53 of the handbook). Let the nonzero constants have value 1, and let the Laurent monomials in `y` have distinct values. Then `y_1, ..., y_n` are algebraically independent over `k`. A polynomial `f ≠ 0` has the value of its dominant monomial, and this value is not 0. -/
theorem algebraicIndependent_of_valuation_laurentMonomial (hy : ∀ i, y i ≠ 0)
    (hk : ∀ c : k, c ≠ 0 → U.valuation (algebraMap k L c) = 1)
    (hind : ∀ a : Fin n → ℤ, U.valuation (laurentMonomial y a) = 1 → a = 0) :
    AlgebraicIndependent k y := by
  refine algebraicIndependent_iff_injective_aeval.2 ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
  by_contra hf0
  obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant U hy hk hind hf0
  rw [hf, map_zero, eq_comm, Valuation.zero_iff] at hd
  exact laurentMonomial_ne_zero hy _ hd

end Dominant

/-! ### The value group of `V` -/

section ValueGroup

open T1DescentAssembly

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- **A valuation ring of dimension 1 has an archimedean value group** (Volume 3, Lemma 1.2.6 of the handbook). Let the value group of `V` have finite rational rank. Then it has finitely many convex subgroups. If `V` has dimension 1, then there are exactly two of them, `1` and the group. So the group is archimedean. -/
theorem mulArchimedean_of_ringKrullDim_eq_one {r : ℕ} (hr : rationalRank V = r)
    (hV : ringKrullDim V = 1) : MulArchimedean V.ValueGroupˣ := by
  classical
  have hfin := (IsConvexSubgroup.finite_and_card_le (G := V.ValueGroupˣ) hr).1
  have hdim := ringKrullDim_eq_natCard_convexSubgroup_sub_one V
  rw [hV] at hdim
  have hcard : Nat.card {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} - 1 = 1 := by
    exact_mod_cast hdim.symm
  rw [← forall_isConvexSubgroup_iff_mulArchimedean]
  intro H hH
  by_contra hne
  push Not at hne
  have hbt : (⊥ : Subgroup V.ValueGroupˣ) ≠ ⊤ := fun h => hne.2 (eq_top_iff.2 (by rw [← h]; exact bot_le))
  let f : Fin 3 → {H : Subgroup V.ValueGroupˣ // IsConvexSubgroup H} :=
    ![⟨⊥, isConvexSubgroup_bot⟩, ⟨H, hH⟩, ⟨⊤, isConvexSubgroup_top⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact hne.1 hij.symm
      | exact hne.1 hij
      | exact hne.2 hij
      | exact hne.2 hij.symm
      | exact hbt hij
      | exact hbt hij.symm
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at this
  omega

variable {n : ℕ} {x : Fin n → K}

/-- The value of the Laurent monomial `x ^ a`, as a unit of the value group. -/
noncomputable def monomialValue (hx : ∀ i, x i ≠ 0) (a : Fin n → ℤ) : V.ValueGroupˣ :=
  Units.mk0 (V.valuation (laurentMonomial x a)) ((Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hx a))

theorem coe_monomialValue (hx : ∀ i, x i ≠ 0) (a : Fin n → ℤ) :
    (monomialValue V hx a : V.ValueGroup) = V.valuation (laurentMonomial x a) :=
  rfl

/-- The map `a ↦ v(x ^ a)` to the value group, written additively and with the reverse order. -/
noncomputable def monomialValueHom (hx : ∀ i, x i ≠ 0) :
    (Fin n → ℤ) →+ Additive (V.ValueGroupˣ)ᵒᵈ :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (OrderDual.toDual (monomialValue V hx a))) fun a b => by
    change Additive.ofMul (OrderDual.toDual (monomialValue V hx (a + b))) =
      Additive.ofMul (OrderDual.toDual (monomialValue V hx a * monomialValue V hx b))
    congr 2
    ext
    rw [Units.val_mul, coe_monomialValue, coe_monomialValue, coe_monomialValue,
      laurentMonomial_add hx, map_mul]

/-- A subgroup of an archimedean ordered group is archimedean. -/
theorem archimedean_addSubgroup {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [Archimedean G] (H : AddSubgroup G) : Archimedean H :=
  ⟨fun x y hy => by
    obtain ⟨n, hn⟩ := Archimedean.arch (x : G) (show (0 : G) < y from hy)
    exact ⟨n, by rw [← Subtype.coe_le_coe, AddSubgroup.coe_nsmul]; exact hn⟩⟩

/-- **An algebraic extension keeps an archimedean value group.** Let `Ω` be algebraic over `K`, and let `W ∩ K = V`. If the value group of `V` is archimedean, then so is the value group of `W`. Each value of `W` has a positive power that is a value of `V` (`Singularity.exists_pow_valuation_eq_algebraMap`). -/
theorem mulArchimedean_of_comap_eq {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    {W : ValuationSubring Ω} (h : W.comap (algebraMap K Ω) = V) [MulArchimedean V.ValueGroupˣ] :
    MulArchimedean W.ValueGroupˣ := by
  have hle : ∀ a b : K, V.valuation a ≤ V.valuation b ↔
      W.valuation (algebraMap K Ω a) ≤ W.valuation (algebraMap K Ω b) :=
    valuation_le_iff_of_comap_eq h
  have hpow : ∀ g : W.ValueGroupˣ, ∃ n : ℕ, 0 < n ∧ ∃ c : K, c ≠ 0 ∧
      W.valuation (algebraMap K Ω c) = ((g ^ n : W.ValueGroupˣ) : W.ValueGroup) := by
    intro g
    obtain ⟨u, hu⟩ := W.valuation_surjective (g : W.ValueGroup)
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [map_zero] at hu
      exact Units.ne_zero g hu.symm
    obtain ⟨n, hn, c, hc⟩ := exists_pow_valuation_eq_algebraMap (w := W.valuation) hu0
      (Algebra.IsAlgebraic.isAlgebraic (R := K) u)
    refine ⟨n, hn, c, fun hc0 => ?_, ?_⟩
    · rw [hc0, map_zero, map_zero] at hc
      exact pow_ne_zero n hu0 ((Valuation.zero_iff _).1 hc)
    · rw [← hc, map_pow, hu, Units.val_pow_eq_pow_val]
  refine ⟨fun a b hb => ?_⟩
  obtain ⟨n, hn, c, hc0, hc⟩ := hpow a
  obtain ⟨m, hm, d, hd0, hd⟩ := hpow b
  have hbm : 1 < b ^ m := one_lt_pow' hb hm.ne'
  set dV : V.ValueGroupˣ := Units.mk0 (V.valuation d) ((Valuation.ne_zero_iff _).2 hd0) with hdV
  set cV : V.ValueGroupˣ := Units.mk0 (V.valuation c) ((Valuation.ne_zero_iff _).2 hc0) with hcV
  have h1d : 1 < dV := by
    rw [← Units.val_lt_val, Units.val_one, hdV, Units.val_mk0, ← map_one V.valuation,
      lt_iff_not_ge, hle]
    simp only [map_one]
    rw [hd, ← Units.val_one, Units.val_le_val, not_le]
    exact hbm
  obtain ⟨M, hM⟩ := MulArchimedean.arch cV h1d
  have h1 : a ^ n ≤ b ^ (m * M) := by
    rw [← Units.val_le_val, Units.val_pow_eq_pow_val, hcV, hdV, Units.val_mk0, Units.val_mk0,
      ← map_pow, hle, map_pow, map_pow] at hM
    rw [← Units.val_le_val, ← hc, pow_mul, Units.val_pow_eq_pow_val, ← hd]
    exact hM
  refine ⟨m * M, ?_⟩
  have h2 : b ^ (m * M) ≤ (b ^ (m * M)) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right' hb.le (Nat.le_mul_of_pos_right _ hn)
  exact le_of_pow_le_pow_left' hn.ne' (h1.trans h2)

end ValueGroup

/-! ### Fact (M1) -/

section Monomial

open T1DescentAssembly T1CompleteCase

universe u

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {r : ℕ}

attribute [local instance] archimedean_addSubgroup

/-- **The henselization of a monomial field is algebraically maximal** (Volume 9, Section 3.55, fact (M1) of the handbook, in the general form of Volume 5, Corollary 4.5.6). Let `k` be algebraically closed of characteristic `p > 0`, and let `W` be a valuation ring of `Ω` with an archimedean value group and value `1` on the nonzero constants. Let `y_1, ..., y_r ∈ Ω` be algebraically independent over `k` with values that are linearly independent over `ℤ`. Then the henselization of `B = k(y)` in `Ω` is algebraically maximal.

The map `a ↦ v(y ^ a)` is an isomorphism `ε` of `ℤ ^ r` onto a subgroup `Γ` of the value group, and `Γ` is archimedean. Each polynomial has the value of its dominant monomial. So `B` with the valuation of `W` is valued isomorphic to `k(X)` with the monomial valuation of `ε` in the Hahn model over `Γ`. The henselization of the Hahn model is algebraically maximal (`Singularity.isAlgebraicallyMaximalWithin_t1Base`), and algebraic maximality is transported by `Singularity.isAlgebraicallyMaximalWithin_henselizationOver`. -/
theorem isAlgebraicallyMaximalIn_henselization_of_hasFreeValues (p : ℕ) [Fact p.Prime] [CharP k p]
    [MulArchimedean W.ValueGroupˣ] (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    {y : Fin r → Ω} (hindy : AlgebraicIndependent k y) (hind : HasFreeValues W y) :
    IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range y))) W.valuation := by
  classical
  have hy0 : ∀ i, y i ≠ 0 := fun i => hindy.ne_zero i
  -- The exponents `ε : ℤ ^ r ≅ Γ`.
  have hεinj : Function.Injective (monomialValueHom W hy0) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => hind a ?_
    have h := congrArg (fun z : Additive (W.ValueGroupˣ)ᵒᵈ =>
      ((OrderDual.ofDual (Additive.toMul z) : W.ValueGroupˣ) : W.ValueGroup)) ha
    exact h
  set ε := AddMonoidHom.ofInjective hεinj with hε
  have hle : ∀ a b, W.valuation (laurentMonomial y a) ≤ W.valuation (laurentMonomial y b) ↔
      ε b ≤ ε a := by
    intro a b
    rw [← Subtype.coe_le_coe, hε, AddMonoidHom.ofInjective_apply, AddMonoidHom.ofInjective_apply]
    exact Iff.rfl
  -- The field `B = k(y)` and the rational function field `k(X)`.
  set e₁ := hindy.aevalEquivField with he₁
  let _ : Algebra (FractionRing (MvPolynomial (Fin r) k)) Ω :=
    ((adjoin k (Set.range y)).val.toRingHom.comp e₁.toAlgHom.toRingHom).toAlgebra
  have hf₁ : ∀ P : MvPolynomial (Fin r) k, algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω
      (algebraMap _ _ P) = MvPolynomial.aeval y P := fun P =>
    hindy.aevalEquivField_algebraMap_apply_coe P
  have hm₁ : ∀ γ, algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω
      (rationalLaurentMonomial (Fin r) k γ) = laurentMonomial y γ := by
    intro γ
    rw [rationalLaurentMonomial_apply, map_prod, laurentMonomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, hf₁, MvPolynomial.aeval_X]
  -- The Hahn model.
  let _ : Algebra (FractionRing (MvPolynomial (Fin r) k))
      (HahnClosure (monomialValueHom W hy0).range k) := hahnAlgebra (rationalHahnLF k ε)
  have hm₂ : ∀ γ, (rationalHahnLF k ε (rationalLaurentMonomial (Fin r) k γ) :
      HahnSeries (monomialValueHom W hy0).range k) = HahnSeries.single (ε γ) 1 := fun γ =>
    rationalHahn_rationalLaurentMonomial ε γ
  have hmem : ∀ γ, algebraMap (FractionRing (MvPolynomial (Fin r) k))
      (HahnClosure (monomialValueHom W hy0).range k) (rationalLaurentMonomial (Fin r) k γ) ∈
        hahnClosureValuationSubring (monomialValueHom W hy0).range k ↔
      algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω (rationalLaurentMonomial (Fin r) k γ) ∈
        W := by
    intro γ
    rw [hm₁, ← W.valuation_le_one_iff,
      show (1 : W.ValueGroup) = W.valuation (laurentMonomial y 0) by
        rw [laurentMonomial_zero, map_one],
      hle, map_zero]
    change algebraMap _ _ (rationalHahnLF k ε (rationalLaurentMonomial (Fin r) k γ)) ∈ _ ↔ _
    rw [mem_hahnClosureValuationSubring_iff, hm₂, HahnSeries.orderTop_single one_ne_zero,
      WithTop.coe_nonneg]
  have hpoly : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → ∃ γ,
      W.valuation (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω (algebraMap _ _ P)) =
        W.valuation (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω
          (rationalLaurentMonomial (Fin r) k γ)) ∧
      (hahnClosureValuationSubring (monomialValueHom W hy0).range k).valuation
          (algebraMap (FractionRing (MvPolynomial (Fin r) k))
            (HahnClosure (monomialValueHom W hy0).range k) (algebraMap _ _ P)) =
        (hahnClosureValuationSubring (monomialValueHom W hy0).range k).valuation
          (algebraMap (FractionRing (MvPolynomial (Fin r) k))
            (HahnClosure (monomialValueHom W hy0).range k)
              (rationalLaurentMonomial (Fin r) k γ)) := by
    intro P hP
    obtain ⟨d, hd, hmax, hval⟩ := exists_valuation_aeval_eq_dominant W hy0 hk hind hP
    refine ⟨fun i => (d i : ℤ), by rw [hf₁, hm₁, hval], ?_⟩
    have hb : rationalHahnLF k ε (rationalLaurentMonomial (Fin r) k fun i => (d i : ℤ)) ≠ 0 :=
      (_root_.map_ne_zero _).2 (addChar_apply_ne_zero _ _)
    refine hahnClosure_valuation_eq_of_orderTop_eq hb ?_
    rw [hm₂, HahnSeries.orderTop_single one_ne_zero]
    change (rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)
      (algebraMap _ _ P)).orderTop = _
    rw [rationalHahn_algebraMap _ (weight_monomialExponent_injective ε), ← HahnSeries.addVal_apply,
      addVal_monomialHahn _ (weight_monomialExponent_injective ε)]
    apply le_antisymm
    · have h := monomialWeight_le (γ := monomialExponent ε) (MvPolynomial.mem_support_iff.1 hd)
      rwa [weight_monomialExponent] at h
    · rw [monomialWeight]
      refine Finset.le_inf fun d' hd' => ?_
      rw [weight_monomialExponent, WithTop.coe_le_coe]
      exact (hle _ _).1 (hmax d' hd')
  have hK := mem_iff_of_addChar W (hahnClosureValuationSubring (monomialValueHom W hy0).range k)
    (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω)
    (algebraMap (FractionRing (MvPolynomial (Fin r) k))
      (HahnClosure (monomialValueHom W hy0).range k))
    (rationalLaurentMonomial (Fin r) k) hmem hpoly
  have hmax₀ := isAlgebraicallyMaximalWithin_henselizationOver W
    (hahnClosureValuationSubring (monomialValueHom W hy0).range k) hK
    (isAlgebraicallyMaximalWithin_t1Base ε p)
  -- The fraction field and `B` have the same image in `Ω`.
  have hrange : (algebraMap (FractionRing (MvPolynomial (Fin r) k)) Ω).fieldRange =
      (algebraMap (adjoin k (Set.range y)) Ω).fieldRange := by
    ext z
    rw [RingHom.mem_fieldRange, RingHom.mem_fieldRange]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e₁ a, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨e₁.symm b, ?_⟩
      change ((e₁ (e₁.symm b) : adjoin k (Set.range y)) : Ω) = _
      rw [AlgEquiv.apply_symm_apply]
      rfl
  rw [henselizationOver_toSubfield_eq W hrange] at hmax₀
  have hfinal := isAlgebraicallyMaximalIn_of_isAlgebraicallyMaximalWithin W _ hmax₀
  show IsAlgebraicallyMaximalIn ((henselizationOver (F := adjoin k (Set.range y))
    W.valuation.valuationSubring).restrictScalars k) W.valuation
  rw [ValuationSubring.valuationSubring_valuation]
  exact hfinal

variable {K : Type*} [Field K] [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω]
  [Algebra.IsAlgebraic K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra k Ω] [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- In the setting of Target T1, the value group of `W` is archimedean. -/
theorem mulArchimedean_of_isT1Setting (hS : IsT1Setting r k K Ω V W) :
    MulArchimedean W.ValueGroupˣ :=
  have := mulArchimedean_of_ringKrullDim_eq_one V hS.data.rationalRank_eq hS.data.ringKrullDim_eq
  mulArchimedean_of_comap_eq V hS.comap_eq

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- In the setting of Target T1, the nonzero constants have value `1` for `W`. -/
theorem valuation_algebraMap_eq_one_of_isT1Setting (hS : IsT1Setting r k K Ω V W) {c : k}
    (hc : c ≠ 0) : W.valuation (algebraMap k Ω c) = 1 := by
  rw [IsScalarTower.algebraMap_apply k K Ω, ← valuation_eq_one_iff_of_comap_eq hS.comap_eq]
  exact MonomialValuation.valuation_algebraMap_eq_one (V := V) hc

/-- **The henselian monomial base is algebraically maximal** (Volume 9, Section 3.55, fact (M1), and Volume 5, Corollary 4.5.6 of the handbook). In the setting of Target T1, let `k` have characteristic `p > 0`, and let `z_1, ..., z_r ∈ Ω` be algebraically independent over `k` with values that are linearly independent over `ℤ`. Then the henselization of `k(z)` in `Ω` is algebraically maximal. -/
theorem isAlgebraicallyMaximalIn_henselization_of_isT1Setting (p : ℕ) [Fact p.Prime] [CharP k p]
    (hS : IsT1Setting r k K Ω V W) {z : Fin r → Ω} (hz : AlgebraicIndependent k z)
    (hfree : HasFreeValues W z) :
    IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z))) W.valuation := by
  have := mulArchimedean_of_isT1Setting hS
  exact isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p
    (fun _ hc => valuation_algebraMap_eq_one_of_isT1Setting hS hc) hz hfree

/-- **The henselization of `k(x)` is algebraically maximal, for a valuation of rank 1** (Volume 9, Section 3.55, fact (M1), and Proposition 13.7.3, and Volume 5, Corollary 4.5.6 of the handbook). Let `k` have characteristic `p > 0`, let `Ω` be algebraic over `K`, and let `W ∩ K = V`. Let `V` have dimension 1 and rational rank `r`, and let `x` be a value basis of `V`. Then the henselization of `B = k(x)` in `Ω` is algebraically maximal. The images `y` of `x` in `Ω` have values that are linearly independent over `ℤ`. By the dominant monomial, they are algebraically independent over `k`. The transcendence degree of `K` over `k` is not used. -/
theorem isAlgebraicallyMaximalIn_henselization_of_comap_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    (hcomap : W.comap (algebraMap K Ω) = V) (hdim : ringKrullDim V = 1)
    (hr : rationalRank V = r) {x : Fin r → K} (hx : IsValueBasis V x) :
    IsAlgebraicallyMaximalIn
      (henselization W.valuation ((adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)))
      W.valuation := by
  classical
  have : MulArchimedean W.ValueGroupˣ :=
    have := mulArchimedean_of_ringKrullDim_eq_one V hr hdim
    mulArchimedean_of_comap_eq V hcomap
  set y : Fin r → Ω := fun i => algebraMap K Ω (x i) with hy
  have hy0 : ∀ i, y i ≠ 0 := fun i => (_root_.map_ne_zero _).2 (hx.ne_zero i)
  have hly : ∀ a, laurentMonomial y a = algebraMap K Ω (laurentMonomial x a) := fun a =>
    (map_laurentMonomial (algebraMap K Ω) x a).symm
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun _ hc => by
    rw [IsScalarTower.algebraMap_apply k K Ω, ← valuation_eq_one_iff_of_comap_eq hcomap]
    exact MonomialValuation.valuation_algebraMap_eq_one (V := V) hc
  have hind : HasFreeValues W y := by
    intro a ha
    refine hx.independent a ?_
    rwa [hly, ← valuation_eq_one_iff_of_comap_eq hcomap] at ha
  have hindy : AlgebraicIndependent k y :=
    algebraicIndependent_of_valuation_laurentMonomial W hy0 hk hind
  have hB : (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω) =
      adjoin k (Set.range y) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  rw [hB]
  exact isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk hindy hind

/-- **The henselization of `k(x)` is algebraically maximal** (Volume 9, Section 3.55, fact (M1) of the handbook). In the setting of Target T1, let `k` have characteristic `p > 0`, and let `x` be a value basis of `V`. Then the henselization of `B = k(x)` in `Ω` is algebraically maximal. This is `Singularity.isAlgebraicallyMaximalIn_henselization_of_comap_eq`. -/
theorem isAlgebraicallyMaximalIn_henselization_of_isValueBasis (p : ℕ) [Fact p.Prime] [CharP k p]
    (hS : IsT1Setting r k K Ω V W) {x : Fin r → K} (hx : IsValueBasis V x) :
    IsAlgebraicallyMaximalIn
      (henselization W.valuation ((adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)))
      W.valuation :=
  isAlgebraicallyMaximalIn_henselization_of_comap_eq p hS.comap_eq hS.data.ringKrullDim_eq
    hS.data.rationalRank_eq hx

/-- **Fact (M1) of Section 3.55** (Volume 9 of the handbook). For a prime `p`, the hypothesis `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal p r` holds. -/
theorem monomialAlgebraicallyMaximal_holds (p r : ℕ) [Fact p.Prime] :
    MonomialAlgebraicallyMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x hx
  exact isAlgebraicallyMaximalIn_henselization_of_isValueBasis p hS hx

/-- **The complete case from the density of henselizations** (Volume 9, Proposition 3.55.3, part 2 of the handbook). For a prime `p`, `HenselizationDense p r` gives `CompleteCase p r`. Fact (M1) is `Singularity.monomialAlgebraicallyMaximal_holds`. -/
theorem completeCase_of_henselizationDense {p r : ℕ} [Fact p.Prime]
    (hD : HenselizationDense.{u} p r) : CompleteCase.{u} p r :=
  completeCase_of_algebraicallyMaximal hD (monomialAlgebraicallyMaximal_holds p r)

end Monomial

end Singularity
