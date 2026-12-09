/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.TranscendentalSeparable
import Singularity.Monomialization.Abhyankar.ResidueField
import Singularity.Monomialization.Chart.Trivial
import Singularity.Valuation.DecompositionField

/-!
# The normal form of corank `0`

Proposition 13.4.2(a) and (b) of Volume 10 of the handbook. Let `k` be perfect, let `Ω` be algebraically closed and let `K` be a function field in `Ω` of corank `0`. There are `W₁, …, W_s ∈ K` with `|W_l| = 1`, where `s = s(K)`, and `θ ∈ K^h` with `|θ| ≤ 1`, such that the absolute value is trivial on `κ₀ = k(W, θ)` and the residue field of `κ₀` is the residue field `κ_K` of `K`.

## Main results

* `exists_root_henselizationIn`: Hensel's lemma in `K^h` (Definition 4.5.1), a simple root of the reduction of a monic polynomial over `K^h` lifts to a root in `K^h`.
* `absVal_eval_map_le_one_and_residue`: over a trivially valued field `F`, `|p(u)| ≤ 1` and the residue of `p(u)` is `p̄(ū)` when `|u| ≤ 1`.
* `exists_trivial_residueField_eq`: Proposition 13.4.2(b), with `κ₀ = k(W, θ)`, `W` in `K` with `|W_l| = 1`, and `θ ∈ K^h` with `|θ| ≤ 1`.
* `IsNormalForm` and `exists_isNormalForm`: the normal form `κ₀ = k(W, θ)`, `x₁, …, x_r` of Proposition 13.4.2, with (a) and (b) as in the book.
* `exists_trivial_residueField_eq_of_isSeparablyGenerated` and `exists_isNormalForm_of_isSeparablyGenerated`: the same over any field `k`, for `K` whose residue field is separably generated over `k`.

## The proof

Perfectness of `k` is used only to find a separating transcendence basis of `κ_K`, so the proof gives the normal form over any `k` for which `κ_K` is separably generated over `k`, as in Theorem 4.3.3 (Knaf and Kuhlmann).

The proof is the book's, Steps 1 to 3. The residue field `κ_K` is finitely generated over `k` (`fg_residueField`), so over the perfect field `k` it has a separating transcendence basis `W̄` (`exists_finset_isTranscendenceBasis_and_isSeparable`), and `κ_K = k(W̄)(ϑ̄)` for a primitive element `ϑ̄`. Lift `W̄` to `W ∈ K` with `|W| ≤ 1`. The residue map identifies the trivially valued field `F = k(W)` with `k(W̄)`, and carries a monic `g ∈ F[X]` to the minimal polynomial `ḡ` of `ϑ̄`. By Hensel's lemma in `K^h`, `g` has a root `θ ∈ K^h` with residue `ϑ̄`. A non-zero element of `κ₀ = F(θ)` is `h(θ)` with `h ∈ F[X]`, and `g` does not divide `h`, so its residue `h̄(ϑ̄)` is not zero and its absolute value is `1`.

The book takes `W̄` of `s` elements. Mathlib gives `W̄` as a finite set of elements of `κ_K`, of `s = s(K)` elements since it is a transcendence basis, and the statement reindexes `W` by `Fin s`. The residues `W̄_l` are not `0`, so `|W_l| = 1`. Hensel's lemma is applied through `Singularity.henselianLocalRing_henselizationOver`, the henselian property of the valuation ring of `K^h`.
-/

open Polynomial

open scoped IntermediateField

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-- Hensel's lemma in the henselization `K^h` (Definition 4.5.1), for `Ω` algebraically closed: let `G` be a monic polynomial with coefficients in `K^h` of absolute value at most `1`, and let `u ∈ K^h` with `|u| ≤ 1`, `|G(u)| < 1` and `|G'(u)| = 1`. Then `G` has a root `θ ∈ K^h` with `|θ - u| < 1`. -/
theorem exists_root_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    (K : IntermediateField k (HahnSeries ℝ κ)) {G : (HahnSeries ℝ κ)[X]} (hG : G.Monic)
    (hGK : ∀ i, G.coeff i ∈ henselizationIn K) (hG1 : ∀ i, absVal (G.coeff i) ≤ 1)
    {u : HahnSeries ℝ κ} (huK : u ∈ henselizationIn K) (hu : absVal u ≤ 1)
    (h1 : absVal (G.eval u) < 1) (h2 : absVal (G.derivative.eval u) = 1) :
    ∃ θ ∈ henselizationIn K, G.eval θ = 0 ∧ absVal (θ - u) < 1 := by
  set V := (absVal : Valuation (HahnSeries ℝ κ) NNReal).valuationSubring
  have hV := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) NNReal)
  set A := V.comap (algebraMap (henselizationIn K) (HahnSeries ℝ κ))
  have : HenselianLocalRing A := henselianLocalRing_henselizationOver (F := K) _
  set j : A →+* HahnSeries ℝ κ := (algebraMap (henselizationIn K) (HahnSeries ℝ κ)).comp A.subtype
  have hmax (a : A) : a ∈ IsLocalRing.maximalIdeal A ↔ absVal (j a) < 1 :=
    (ValuationSubring.valuation_lt_one_iff A a).trans
      ((Singularity.valuation_comap_lt_one_iff V _ _).trans hV.lt_one_iff_lt_one.symm)
  have hunit (a : A) : IsUnit a ↔ absVal (j a) = 1 :=
    (ValuationSubring.valuation_eq_one_iff A a).trans
      ((Singularity.valuation_comap_eq_one_iff V _ _).trans hV.eq_one_iff_eq_one.symm)
  have hmem {x : HahnSeries ℝ κ} (hx : x ∈ henselizationIn K) (hx1 : absVal x ≤ 1) :
      (⟨x, hx⟩ : henselizationIn K) ∈ A :=
    ValuationSubring.mem_comap.2 ((Valuation.mem_valuationSubring_iff _ _).2 hx1)
  -- Lift `G` and `u` to the valuation ring `A` of `K^h`.
  have hlift : G ∈ lifts j := (lifts_iff_coeff_lifts G).2 fun i =>
    ⟨⟨⟨G.coeff i, hGK i⟩, hmem (hGK i) (hG1 i)⟩, rfl⟩
  obtain ⟨q, hqG, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift hG
  set u₀ : A := ⟨⟨u, huK⟩, hmem huK hu⟩
  have heval (p : A[X]) (a : A) : j (p.eval a) = (p.map j).eval (j a) := by
    rw [eval_map, eval₂_at_apply]
  obtain ⟨a, ha, hau⟩ := HenselianLocalRing.is_henselian q hqm u₀
    ((hmax _).2 (by rw [heval, hqG]; exact h1))
    ((hunit _).2 (by rw [heval, ← derivative_map, hqG]; exact h2))
  refine ⟨j a, (a : henselizationIn K).2, ?_, ?_⟩
  · rw [← hqG, ← heval, ha.eq_zero, map_zero]
  · have h := (hmax _).1 hau
    rw [map_sub] at h
    exact h

section Trivial

variable {F : IntermediateField k (HahnSeries ℝ κ)} (htriv : ∀ c ∈ F, c ≠ 0 → absVal c = 1)
include htriv

/-- Step 3 of the proof of Proposition 13.4.2: let `F` be trivially valued, `p ∈ F[X]` and `|u| ≤ 1`. Then `|p(u)| ≤ 1`, and the residue of `p(u)` is `p̄(ū)`, where `p̄` is the image of `p` under the residue map of `F`. -/
theorem absVal_eval_map_le_one_and_residue (p : F[X]) {u : HahnSeries ℝ κ} (hu : absVal u ≤ 1) :
    absVal ((p.map (algebraMap F (HahnSeries ℝ κ))).eval u) ≤ 1 ∧
      residue ((p.map (algebraMap F (HahnSeries ℝ κ))).eval u) =
        (p.map (residueAlgHom htriv : F →+* κ)).eval (residue u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add]
    exact ⟨absVal.map_add_le hp.1 hq.1, by rw [residue_add, hp.2, hq.2]⟩
  | monomial n c =>
    simp only [map_monomial, eval_monomial, IntermediateField.algebraMap_apply]
    have hc : absVal (c : HahnSeries ℝ κ) ≤ 1 := absVal_le_one_of_trivial htriv c.2
    have hun : absVal (u ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one' hu n
    exact ⟨by rw [map_mul]; exact mul_le_one' hc hun,
      by rw [residue_mul hc hun, residue_pow hu]; rfl⟩

end Trivial

variable (k) in
/-- A separably generated extension `L / k` of finite type has a finite separating transcendence basis: a finite transcendence basis `s` with `L` separable over `k(s)`. Over a perfect field this is `exists_isTranscendenceBasis_and_isSeparable_of_perfectField`. -/
theorem exists_finset_isTranscendenceBasis_and_isSeparable (L : Type*) [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] [Algebra.IsSeparablyGenerated k L] :
    ∃ s : Finset L, IsTranscendenceBasis k ((↑) : s → L) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set L)) L := by
  obtain ⟨s, hs, hsep⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := L)
  have := finite_of_isTranscendenceBasis hs
  obtain ⟨t, rfl⟩ := (Set.finite_coe_iff.1 this).exists_finset_coe
  exact ⟨t, hs, hsep⟩

/-- **Proposition 13.4.2(b)**, with the `W` of (a), for a residue field separably generated over `k`. Let `Ω` be algebraically closed and let `K` be a function field in `Ω` of corank `0`, with `s = s(K)`, whose residue field `κ_K` is separably generated over `k`. The book takes `k` perfect, and uses this only to find a separating transcendence basis of `κ_K`. There are `W₁, …, W_s ∈ K` with `|W_l| = 1` and `θ ∈ K^h` with `|θ| ≤ 1` such that the absolute value is trivial on `κ₀ = k(W, θ)` and the residue field of `κ₀` is the residue field `κ_K` of `K`. Since the absolute value is trivial on `κ₀`, the residue map is injective on `κ₀`, so it is an isomorphism `κ₀ → κ_K`. -/
theorem exists_trivial_residueField_eq_of_isSeparablyGenerated [IsAlgClosed (HahnSeries ℝ κ)]
    [Algebra.IsSeparablyGenerated k (residueField K)] (hK : K.FG) (h0 : corank K = 0) :
    ∃ (W : Fin (residueTrdeg K).toNat → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ),
      (∀ l, W l ∈ K ∧ absVal (W l) = 1) ∧ θ ∈ henselizationIn K ∧ absVal θ ≤ 1 ∧
      (∀ c ∈ IntermediateField.adjoin k (Set.range W ∪ {θ}), c ≠ 0 → absVal c = 1) ∧
      residueField (IntermediateField.adjoin k (Set.range W ∪ {θ})) = residueField K := by
  classical
  set R := residueField K
  -- Step 1: a separating transcendence basis `W̄` of `κ_K` and a primitive element `ϑ̄`.
  have : Algebra.EssFiniteType k R := IntermediateField.essFiniteType_iff.2 (fg_residueField hK h0)
  obtain ⟨s, hsb, hsep⟩ := exists_finset_isTranscendenceBasis_and_isSeparable k R
  set B := IntermediateField.adjoin k (s : Set R)
  have : Algebra.EssFiniteType B R := Algebra.EssFiniteType.of_comp k B R
  have : FiniteDimensional B R := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨α, hα⟩ := Field.exists_primitive_element B R
  -- Every subfield of `κ` containing `W̄` and `ϑ̄` contains `κ_K`.
  have hgen (M : IntermediateField k κ) (hsM : ∀ i : s, ((i : R) : κ) ∈ M)
      (hαM : (α : κ) ∈ M) : R ≤ M := by
    intro x hx
    have h1 : (⟨x, hx⟩ : R) ∈ (B⟮α⟯).restrictScalars k :=
      (IntermediateField.mem_restrictScalars k).2 (hα ▸ IntermediateField.mem_top)
    rw [IntermediateField.restrictScalars_adjoin] at h1
    have h2 : x ∈ (IntermediateField.adjoin k ((B : Set R) ∪ {α})).map R.val := ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map] at h2
    refine IntermediateField.adjoin_le_iff.2 ?_ h2
    rintro _ ⟨y, hy | hy, rfl⟩
    · have h3 : R.val y ∈ B.map R.val := ⟨y, hy, rfl⟩
      rw [IntermediateField.adjoin_map] at h3
      refine IntermediateField.adjoin_le_iff.2 ?_ h3
      rintro _ ⟨z, hz, rfl⟩
      exact hsM ⟨z, hz⟩
    · rw [Set.mem_singleton_iff.1 hy]
      exact hαM
  -- Lifts `W` of `W̄` and `u` of `ϑ̄` to `K`.
  choose W hW hWr using fun i : s => mem_residueField_iff.1 (i : R).2
  obtain ⟨u, ⟨huK, hu1⟩, hur⟩ := mem_residueField_iff.1 α.2
  have hW1 := fun i => (hW i).2
  have hres : AlgebraicIndependent k fun i => residue (W i) := by
    simp only [hWr]
    exact hsb.1.map' (f := R.val) Subtype.val_injective
  -- Step 2: `F = k(W)` is trivially valued, with residue field `F̄ = k(W̄)`.
  set F := IntermediateField.adjoin k (Set.range W)
  have htriv : ∀ c ∈ F, c ≠ 0 → absVal c = 1 := fun c hc hc0 =>
    absVal_eq_one_of_mem_adjoin hW1 hres hc hc0
  set ρ : F →+* κ := (residueAlgHom htriv : F →+* κ)
  set Fbar := IntermediateField.adjoin k (Set.range fun i => residue (W i))
  have hρF (c : F) : ρ c ∈ Fbar := residue_mem_adjoin hW1 hres c.2
  have hFρ (y : κ) (hy : y ∈ Fbar) : y ∈ Set.range ρ := by
    refine AlgHom.mem_fieldRange.1
      ((IntermediateField.adjoin_le_iff.2 ?_ : Fbar ≤ (residueAlgHom htriv).fieldRange) hy)
    rintro _ ⟨i, rfl⟩
    exact AlgHom.mem_fieldRange.2 ⟨⟨W i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩, rfl⟩
  -- `ϑ̄` is separable over `F̄`.
  have hsepα : IsSeparable Fbar (α : κ) := by
    have h := isSeparable_map R.val B (Algebra.IsSeparable.isSeparable B α)
    have hB : B.map R.val = Fbar := by
      rw [IntermediateField.adjoin_map]
      congr 1
      ext y
      simp [hWr]
    rwa [hB] at h
  -- Step 3: the monic `g ∈ F[X]` with reduction the minimal polynomial `ḡ` of `ϑ̄` over `F̄`.
  have hlift : (minpoly Fbar (α : κ)).map (algebraMap Fbar κ) ∈ lifts ρ :=
    (lifts_iff_coeff_lifts _).2 fun i => by
    rw [coeff_map]
    exact hFρ _ ((minpoly Fbar (α : κ)).coeff i).2
  obtain ⟨g, hgρ, -, hgm⟩ :=
    lifts_and_degree_eq_and_monic hlift ((minpoly.monic hsepα.isIntegral).map _)
  have hρ : ∀ p : F[X], (p.map ρ).eval (α : κ) = 0 → g ∣ p := by
    intro p hp
    have hpl : p.map ρ ∈ lifts (algebraMap Fbar κ) := (lifts_iff_coeff_lifts _).2 fun i => by
      rw [coeff_map]
      exact ⟨⟨_, hρF _⟩, rfl⟩
    obtain ⟨p', hp'⟩ := (mem_lifts _).1 hpl
    have hd : minpoly Fbar (α : κ) ∣ p' :=
      minpoly.dvd _ _ (by rw [aeval_def, ← eval_map, hp', hp])
    rw [← map_dvd_map ρ ρ.injective hgm, hgρ, ← hp']
    exact Polynomial.map_dvd _ hd
  -- `|g(u)| < 1` and `|g'(u)| = 1`.
  have hGu := absVal_eval_map_le_one_and_residue htriv g hu1
  have hG'u := absVal_eval_map_le_one_and_residue htriv (derivative g) hu1
  have hG0 : (g.map ρ).eval (residue u) = 0 := by
    rw [hgρ, hur, eval_map_algebraMap, minpoly.aeval]
  have hG'0 : ((derivative g).map ρ).eval (residue u) ≠ 0 := by
    rw [← derivative_map, hgρ, derivative_map, hur, eval_map_algebraMap]
    exact Polynomial.Separable.aeval_derivative_ne_zero hsepα (minpoly.aeval _ _)
  have hG'1 : absVal ((g.map (algebraMap F (HahnSeries ℝ κ))).derivative.eval u) = 1 := by
    rw [derivative_map]
    exact hG'u.1.antisymm (not_lt.1 fun h =>
      hG'0 (hG'u.2.symm.trans (residue_eq_zero_of_absVal_lt_one h)))
  have hG1 : absVal ((g.map (algebraMap F (HahnSeries ℝ κ))).eval u) < 1 :=
    hGu.1.lt_of_ne fun h => residue_ne_zero_of_absVal_eq_one h (hGu.2.trans hG0)
  have hGK (i : ℕ) : (g.map (algebraMap F (HahnSeries ℝ κ))).coeff i ∈ F := by
    rw [coeff_map]
    exact (g.coeff i).2
  have hFK : F ≤ K := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hW i).1)
  -- Hensel's lemma gives the root `θ ∈ K^h` of `g` with residue `ϑ̄`.
  obtain ⟨θ, hθK, hθ, hθu⟩ := exists_root_henselizationIn K (hgm.map _)
    (fun i => le_henselizationIn K (hFK (hGK i))) (fun i => absVal_le_one_of_trivial htriv (hGK i))
    (le_henselizationIn K huK) hu1 hG1 hG'1
  have hθ1 : absVal θ ≤ 1 := by simpa using absVal.map_add_le hθu.le hu1
  have hθr : residue θ = α := by rw [residue_eq_of_absVal_sub_lt_one hθu, hur]
  have hgθ : aeval θ g = 0 := by rw [← eval_map_algebraMap]; exact hθ
  -- `κ₀ = k(W, θ) = F(θ)` lies in `K^h` and is trivially valued.
  have hκ₀ : IntermediateField.adjoin k (Set.range W ∪ {θ}) = (F⟮θ⟯).restrictScalars k :=
    (IntermediateField.adjoin_adjoin_left _ _ _).symm
  have hκK : IntermediateField.adjoin k (Set.range W ∪ {θ}) ≤ henselizationIn K := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (⟨i, rfl⟩ | h)
    · exact le_henselizationIn K (hW i).1
    · rwa [Set.mem_singleton_iff.1 h]
  have htrivκ : ∀ c ∈ IntermediateField.adjoin k (Set.range W ∪ {θ}), c ≠ 0 →
      absVal c = 1 := by
    intro c hc hc0
    have hθa : IsAlgebraic F θ := ⟨g, hgm.ne_zero, hgθ⟩
    have hc' : c ∈ (F⟮θ⟯).toSubalgebra := by
      rw [hκ₀] at hc
      exact (IntermediateField.mem_restrictScalars k).1 hc
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθa,
      Algebra.adjoin_singleton_eq_range_aeval] at hc'
    obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).1 hc'
    have hh := absVal_eval_map_le_one_and_residue htriv h hθ1
    rw [eval_map_algebraMap, hθr] at hh
    exact hh.1.antisymm (not_lt.1 fun hlt => hc0 (aeval_eq_zero_of_dvd_aeval_eq_zero
      (hρ h (hh.2.symm.trans (residue_eq_zero_of_absVal_lt_one hlt))) hgθ))
  -- The residue field of `κ₀` is `κ_K`.
  have hresκ : residueField (IntermediateField.adjoin k (Set.range W ∪ {θ})) =
      residueField K := by
    have hθκ : θ ∈ IntermediateField.adjoin k (Set.range W ∪ {θ}) :=
      IntermediateField.subset_adjoin k _ (Or.inr rfl)
    refine le_antisymm ?_ (hgen _ (fun i => ?_) ?_)
    · refine le_of_le_of_eq ?_ (residueField_henselizationIn K)
      rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
      exact mem_residueField (hκK hf) hf1
    · rw [← hWr i]
      exact mem_residueField (IntermediateField.subset_adjoin k _ (Or.inl ⟨i, rfl⟩)) (hW1 i)
    · rw [← hθr]
      exact mem_residueField hθκ hθ1
  -- The residues of the `W` are not `0`, so `|W| = 1`, and `W` has `s(K)` elements.
  have hW1' (i : s) : absVal (W i) = 1 :=
    (hW1 i).antisymm (not_lt.1 fun h => hres.ne_zero i (residue_eq_zero_of_absVal_lt_one h))
  have hR : residueTrdeg K = Algebra.trdeg k R := by
    show Algebra.trdeg k (IntermediateField.adjoin k (R : Set κ)) = _
    rw [IntermediateField.adjoin_self]
  have hn : Nat.card s = (residueTrdeg K).toNat := by
    rw [hR, ← hsb.cardinalMk_eq_trdeg]
    rfl
  set e : Fin (residueTrdeg K).toNat ≃ s := (Finite.equivFinOfCardEq hn).symm
  have hrange : Set.range (W ∘ e) = Set.range W := e.surjective.range_comp W
  refine ⟨W ∘ e, θ, fun l => ⟨(hW (e l)).1, hW1' (e l)⟩, hθK, hθ1, ?_, ?_⟩
  · rw [hrange]
    exact htrivκ
  · rw [hrange]
    exact hresκ

/-- **Proposition 13.4.2(b)**, with the `W` of (a). Let `k` be perfect, let `Ω` be algebraically closed and let `K` be a function field in `Ω` of corank `0`, with `s = s(K)`. There are `W₁, …, W_s ∈ K` with `|W_l| = 1` and `θ ∈ K^h` with `|θ| ≤ 1` such that the absolute value is trivial on `κ₀ = k(W, θ)` and the residue field of `κ₀` is the residue field `κ_K` of `K`. The residue field `κ_K` is finitely generated over the perfect field `k`, so it is separably generated, and this is `exists_trivial_residueField_eq_of_isSeparablyGenerated`. -/
theorem exists_trivial_residueField_eq [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    (hK : K.FG) (h0 : corank K = 0) :
    ∃ (W : Fin (residueTrdeg K).toNat → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ),
      (∀ l, W l ∈ K ∧ absVal (W l) = 1) ∧ θ ∈ henselizationIn K ∧ absVal θ ≤ 1 ∧
      (∀ c ∈ IntermediateField.adjoin k (Set.range W ∪ {θ}), c ≠ 0 → absVal c = 1) ∧
      residueField (IntermediateField.adjoin k (Set.range W ∪ {θ})) = residueField K := by
  have : Algebra.EssFiniteType k (residueField K) :=
    IntermediateField.essFiniteType_iff.2 (fg_residueField hK h0)
  exact exists_trivial_residueField_eq_of_isSeparablyGenerated hK h0

variable (K) in
/-- The normal form of **Proposition 13.4.2** for a subfield `K` of `Ω`, with `r = rr(K)` and `s = s(K)`: (a) `x_1, …, x_r` lie in `K` and their orders form a basis of the value group of `K`, and `W_1, …, W_s ∈ K` have `|W_l| = 1`, and (b) `κ₀ = k(W, θ)` for some `θ ∈ K^h` with `|θ| ≤ 1`, the absolute value is trivial on `κ₀`, and the residue field of `κ₀` is the residue field `κ_K` of `K`. So `κ₀` is the field of the book. The fields `fg` and `le_henselization` follow from `exists_eq_adjoin`, and are kept since the results below use them. The tuple `x` is indexed by `ℕ` from `0`, as in `gaussTower`, and only `x_0, …, x_{r-1}` matter. -/
structure IsNormalForm (κ₀ : IntermediateField k (HahnSeries ℝ κ)) (x : ℕ → HahnSeries ℝ κ) :
    Prop where
  mem : ∀ i < (ratRank K).toNat, x i ∈ K
  linearIndependent : LinearIndependent ℤ fun i : Fin (ratRank K).toNat => (x i).order
  order_mem_span : ∀ f ∈ K, f ≠ 0 →
    f.order ∈ Submodule.span ℤ (Set.range fun i : Fin (ratRank K).toNat => (x i).order)
  exists_eq_adjoin : ∃ (W : Fin (residueTrdeg K).toNat → HahnSeries ℝ κ) (θ : HahnSeries ℝ κ),
    (∀ l, W l ∈ K ∧ absVal (W l) = 1) ∧ θ ∈ henselizationIn K ∧ absVal θ ≤ 1 ∧
      κ₀ = IntermediateField.adjoin k (Set.range W ∪ {θ})
  fg : κ₀.FG
  le_henselization : κ₀ ≤ henselizationIn K
  absVal_eq_one : ∀ c ∈ κ₀, c ≠ 0 → absVal c = 1
  residueField_eq : residueField κ₀ = residueField K

/-- **Proposition 13.4.2(a) and (b)**, for a residue field separably generated over `k`: for `Ω` algebraically closed, a function field `K` in `Ω` of corank `0` whose residue field is separably generated over `k` has a normal form, with `κ₀ = k(W, θ)` as in the book, from `exists_basis_valueGroup` and `exists_trivial_residueField_eq_of_isSeparablyGenerated`. -/
theorem exists_isNormalForm_of_isSeparablyGenerated [IsAlgClosed (HahnSeries ℝ κ)]
    [Algebra.IsSeparablyGenerated k (residueField K)] (hK : K.FG) (h0 : corank K = 0) :
    ∃ κ₀ x, IsNormalForm K κ₀ x := by
  obtain ⟨W, θ, hW, hθK, hθ1, hκ, hres⟩ :=
    exists_trivial_residueField_eq_of_isSeparablyGenerated hK h0
  have hκK : IntermediateField.adjoin k (Set.range W ∪ {θ}) ≤ henselizationIn K := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (⟨i, rfl⟩ | h)
    · exact le_henselizationIn K (hW i).1
    · rwa [Set.mem_singleton_iff.1 h]
  obtain ⟨y, hy, hyi, hyspan⟩ := exists_basis_valueGroup hK h0
  have hxy (i : Fin (ratRank K).toNat) : Function.extend Fin.val y 0 i = y i :=
    Fin.val_injective.extend_apply y 0 i
  refine ⟨_, Function.extend Fin.val y 0, fun i hi => ?_, by simpa only [hxy] using hyi,
    by simpa only [hxy] using hyspan, ⟨W, θ, hW, hθK, hθ1, rfl⟩,
    IntermediateField.fg_adjoin_of_finite ((Set.finite_range W).union (Set.finite_singleton θ)),
    hκK, hκ, hres⟩
  rw [show Function.extend Fin.val y 0 i = y ⟨i, hi⟩ from hxy ⟨i, hi⟩]
  exact (hy _).1

/-- **Proposition 13.4.2(a) and (b)**: for `k` perfect and `Ω` algebraically closed, a function field `K` in `Ω` of corank `0` has a normal form, with `κ₀ = k(W, θ)` as in the book. The residue field of `K` is finitely generated over the perfect field `k`, so it is separably generated, and this is `exists_isNormalForm_of_isSeparablyGenerated`. -/
theorem exists_isNormalForm [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)] (hK : K.FG)
    (h0 : corank K = 0) : ∃ κ₀ x, IsNormalForm K κ₀ x := by
  have : Algebra.EssFiniteType k (residueField K) :=
    IntermediateField.essFiniteType_iff.2 (fg_residueField hK h0)
  exact exists_isNormalForm_of_isSeparablyGenerated hK h0

end Singularity.Monomialization
