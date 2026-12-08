/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussExtension
import Singularity.Charts.GaussShape
import Singularity.Monomialization.Chart.EtaleOver
import Singularity.Monomialization.Main.OneVariableStep

/-!
# Corank zero and local monomialization at all embeddings

Section 20.4 of Volume 10 of the handbook. This file has Proposition 20.4.5 and Proposition 20.4.4.

Proposition 20.4.5: let `k` be perfect and `n ≥ 1`. Under the hypotheses of Corollary 17.4.2 (`Monomialization.lm_of_statements`), Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement T in transcendence degree `n`, every subfield `K₀` finitely generated over `k` with `trdeg_k K₀ ≤ n` has LM at all embeddings (`Charts.hasLMAtAllEmbeddings_of_statements`). Let `Q` be a `k`-embedding of `K₀` and `L = Q(K₀)`; it is finitely generated over `k` with the same transcendence degree (Proposition 20.4.3). If the absolute value of `L` is trivial, `L` has LM by Proposition 20.4.2 (`Charts.hasLM_of_trivial`). Otherwise `L` is a function field in `Ω`, of transcendence degree at least `1` by Lemma 14.1.2(b), and Corollary 17.4.2 gives LM for `L`. The argument from `LM_m(Ω)` for `1 ≤ m ≤ n` is `Charts.hasLMAtAllEmbeddings_of_lmInDim`.

The hypotheses are those of `Monomialization.lm_of_statements`, including the results of the book that the main line takes as named inputs there. Proposition 20.4.4, the model step at corank `0`, without its parts (a) and (b): let `k` be perfect, `K` a subfield finitely generated over `k` with `cork(K) = 0`, `b` a finite Gauss tuple over `K` of radii `c ∈ (0, 1]^N`, `A` an affine model of `K` and `Ψ ⊆ K(b)^×` finite. Then `A[b]` is an affine model of `K(b)` (`Charts.isAffineModelIn_adjoinTuple`), `cork(K(b)) = 0` (`Charts.corank_adjoinTuple`, from Lemma 20.2.9(a)), and there is a monomial chart of `K(b)` with monomial denominators over `A[b]`, without non-monomial coordinates, in which every element of `Ψ` and every `b_i` is an adapted monomial, with property (P) of Theorem 20.4.1 for `L = K` (`Charts.corankZero_model`). The field `K` has LM by Proposition 20.4.2 if its absolute value is trivial and by Theorem 13.4.5 (`Monomialization.lm_of_corank_eq_zero`) otherwise, given Theorems 13.4.3 (`Monomialization.GeneralizedStability`) and 13.3.7 (`Monomialization.HenselizationInvariance`). Theorem 20.4.1 with property (P) (`Charts.hasLMWith_gaussExtension`) gives the chart, and Lemma 20.1.3(a) (`Charts.IsMonomialChart.card_y_eq_cork`) shows that it has no non-monomial coordinates. Parts (a) and (b) (`Charts.corankZero_model_etale`) are Lemma 13.3.3(b) and (c) for this chart, proved in `Monomialization.IsRegularLocalChart.standardEtalePresentation`.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open Monomialization in
/-- The proof of Proposition 20.4.5 of Volume 10: let `k` be perfect. If `LM_m(Ω)` holds for `1 ≤ m ≤ n`, then every subfield `K₀` finitely generated over `k` with `trdeg_k K₀ ≤ n` has LM at all embeddings. For a `k`-embedding `Q`, the image `Q(K₀)` has LM by Proposition 20.4.2 if its absolute value is trivial. Otherwise it is a function field in `Ω` of the same transcendence degree, which is at least `1` by Lemma 14.1.2(b). -/
theorem hasLMAtAllEmbeddings_of_lmInDim [PerfectField k] {n : ℕ}
    (hLM : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) {K₀ : IntermediateField k (HahnSeries ℝ κ)}
    (hK : K₀.FG) (hn : Algebra.trdeg k K₀ ≤ n) : HasLMAtAllEmbeddings K₀ := by
  intro Q
  by_cases htriv : ∀ f ∈ Q.fieldRange, f ≠ 0 → absVal f = 1
  · exact hasLM_of_trivial (fg_fieldRange hK Q) htriv
  push Not at htriv
  obtain ⟨f, hf, hf0, hf1⟩ := htriv
  have hL : IsFunctionFieldIn Q.fieldRange :=
    ⟨fg_fieldRange hK Q, f, hf, (Valuation.ne_zero_iff _).2 hf0, hf1⟩
  have hd : Algebra.trdeg k Q.fieldRange ≤ n := by rwa [trdeg_fieldRange]
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hd.trans_lt Cardinal.natCast_lt_aleph0)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hL.trdeg_ne_zero (by rw [hm, Nat.cast_zero])
  have hmn : m ≤ n := by
    rw [hm] at hd
    exact_mod_cast hd
  exact hLM m (Nat.one_le_iff_ne_zero.2 hm0) hmn _ hL hm

open Monomialization in
/-- Proposition 20.4.5 of Volume 10, LM at all embeddings from the hypotheses of Corollary 17.4.2: let `k` be perfect and `n ≥ 1`. If Statements O and X hold in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement T in transcendence degree `n`, then every subfield `K₀` finitely generated over `k` with `trdeg_k K₀ ≤ n` has LM at all embeddings. The other hypotheses are the named inputs of `Monomialization.lm_of_statements`. For a `k`-embedding `Q`, the image `Q(K₀)` has LM by Proposition 20.4.2 if its absolute value is trivial, and by Corollary 17.4.2 otherwise. -/
theorem hasLMAtAllEmbeddings_of_statements [PerfectField k] [IsAlgClosed κ] {p n : ℕ}
    [ExpChar k p] (hp : 2 ≤ p) (h1343 : GeneralizedStability k κ)
    (h1337 : HenselizationInvariance k κ)
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementOIn k κ p d ∧ StatementXIn k κ p d)
    (hT : StatementTIn k κ n) {K₀ : IntermediateField k (HahnSeries ℝ κ)} (hK : K₀.FG)
    (hn : Algebra.trdeg k K₀ ≤ n) : HasLMAtAllEmbeddings K₀ :=
  hasLMAtAllEmbeddings_of_lmInDim (lm_of_statements hp h1343 h1337 hOX hT) hK hn

section CorankZero

open NNReal Monomialization

/-- If `A` is an affine model of `K` and the entries of the finite tuple `b` have `|b_i| ≤ 1`, then `A[b]` is an affine model of `K(b)`. -/
theorem isAffineModelIn_adjoinTuple {K : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn K A) {ι : Type*} [Finite ι]
    {b : ι → HahnSeries ℝ κ} (hb : ∀ i, absVal (b i) ≤ 1) :
    IsAffineModelIn (adjoinTuple K b)
      (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ Set.range b)) := by
  obtain ⟨hAfg, hAK, hdiv, habs⟩ := hA
  refine ⟨?_, ?_, fun f hf => exists_div_of_mem_adjoin ?_,
    fun a ha => absVal_le_one_of_mem_adjoin ?_ ha⟩
  · rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hAfg.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range b, rfl⟩)
  · refine Algebra.adjoin_le (S := (adjoinTuple K b).toSubalgebra)
      (Set.union_subset (fun x hx => le_adjoinTuple K b (hAK hx)) ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_adjoinTuple K b i
  · refine (IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)) hf
    · intro x hx
      obtain ⟨a, ha, d, hd, -, rfl⟩ := hdiv x hx
      exact div_mem (IntermediateField.subset_adjoin k _ (Or.inl ha))
        (IntermediateField.subset_adjoin k _ (Or.inl hd))
    · rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  · rintro x (hx | ⟨i, rfl⟩)
    · exact habs x hx
    · exact hb i

/-- Lemma 20.2.9(a) of Volume 10 for a finite Gauss tuple: if `L` is finitely generated over `k` and `b` is a finite Gauss tuple over `L` with positive radii, then `cork(L(b)) = cork(L)`. The entries are adjoined one at a time: `b none` is a Gauss element over `L(b ∘ some)` (`isGaussTuple_adjoinTuple_some`), so `IsGaussTuple.corank_adjoinOne` applies. -/
theorem corank_adjoinTuple {L : IntermediateField k (HahnSeries ℝ κ)} (hLfg : L.FG) {ι : Type*}
    [Finite ι] {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hG : IsGaussTuple L b c)
    (hc : ∀ i, 0 < c i) : corank (adjoinTuple L b) = corank L := by
  induction ι using Finite.induction_empty_option generalizing L with
  | @of_equiv ι₁ ι₂ e ih =>
    have h := ih hLfg (hG.comp e.injective) fun i => hc (e i)
    simpa only [adjoinTuple, e.surjective.range_comp] using h
  | h_empty => rw [adjoinTuple_of_isEmpty]
  | @h_option ι _ ih =>
    have hb : 0 < absVal (b none) := by
      rw [hG.absVal_eq none]
      exact hc none
    rw [adjoinTuple_option, (isGaussTuple_adjoinTuple_some hG).corank_adjoinOne hb
      (fg_adjoinTuple hLfg _), ih hLfg (hG.comp (Option.some_injective ι)) fun i => hc (some i)]

/-- Proposition 20.4.4 of Volume 10, the model step at corank `0`, without parts (a) and (b): let `k` be perfect, `K` finitely generated over `k` with `cork(K) = 0`, `b` a finite Gauss tuple over `K` of radii `c ∈ (0, 1]^N`, `A` an affine model of `K` and `Ψ ⊆ K(b)^×` finite. Then `A[b]` is an affine model of `K(b)`, `cork(K(b)) = 0`, and there is a monomial chart `(R; z; ; w)` of `K(b)` with monomial denominators over `A[b]` in which every element of `Ψ` and every `b_i` is an adapted monomial, and which has property (P) of Theorem 20.4.1 with `L = K`: for some monomial chart `C₀` of `K`, `HasGaussShape K C₀.ring b C`. Theorem 13.4.5 (`lm_of_corank_eq_zero`) gives LM for `K`, from Theorems 13.4.3 and 13.3.7, the hypotheses `h1343` and `h1337`. -/
theorem corankZero_model [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    (h1343 : GeneralizedStability k κ) (h1337 : HenselizationInvariance k κ)
    {K : IntermediateField k (HahnSeries ℝ κ)} (hK : K.FG) (hK0 : corank K = 0) {ι : Type*}
    [Fintype ι] {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hG : IsGaussTuple K b c)
    (hc : ∀ i, 0 < c i) (hc1 : ∀ i, c i ≤ 1) {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : IsAffineModelIn K A) (Ψ : Finset (HahnSeries ℝ κ))
    (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K b ∧ ψ ≠ 0) :
    IsAffineModelIn (adjoinTuple K b)
        (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ Set.range b)) ∧
      corank (adjoinTuple K b) = 0 ∧
      ∃ C : Chart k κ, IsMonomialChart (adjoinTuple K b) C ∧
        HasMonomialDenominators C
          (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ Set.range b)) ∧
        (∀ ψ ∈ Ψ, IsAdapted C ψ) ∧ (∀ i, IsAdapted C (b i)) ∧ C.c = 0 ∧
        ∃ C₀ : Chart k κ, IsMonomialChart K C₀ ∧ HasGaussShape K C₀.ring b C := by
  classical
  have hb : ∀ i, absVal (b i) ≤ 1 := fun i => (hG.absVal_eq i).trans_le (hc1 i)
  have hb0 : ∀ i, b i ≠ 0 := fun i h => (hc i).ne' (by rw [← hG.absVal_eq i, h, map_zero])
  have hAb := isAffineModelIn_adjoinTuple hA hb
  have hcork : corank (adjoinTuple K b) = 0 := (corank_adjoinTuple hK hG hc).trans hK0
  have hLM : HasLM K := by
    by_cases htriv : ∀ f ∈ K, f ≠ 0 → absVal f = 1
    · exact hasLM_of_trivial hK htriv
    push Not at htriv
    obtain ⟨f, hf, hf0, hf1⟩ := htriv
    exact lm_of_corank_eq_zero h1343 h1337 ⟨hK, f, hf, (Valuation.ne_zero_iff _).2 hf0, hf1⟩ hK0
  obtain ⟨C, hC, hCA, hCΨ, hP⟩ := hasLMWith_gaussExtension hLM hK hG hc _ hAb
    (Ψ ∪ Finset.univ.image b) (by
      intro ψ hψ
      rcases Finset.mem_union.1 hψ with hψ | hψ
      · exact hΨ ψ hψ
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
        exact ⟨mem_adjoinTuple K b i, hb0 i⟩)
  refine ⟨hAb, hcork, C, hC, hCA, fun ψ hψ => hCΨ ψ (Finset.mem_union_left _ hψ),
    fun i => hCΨ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))), ?_,
    hP⟩
  rw [hC.card_y_eq_cork, hcork]

/-- Proposition 20.4.4 of Volume 10 with parts (a) and (b): under the hypotheses of `corankZero_model`, there is a monomial chart `C = (R; z; ; w)` of `K(b)` as there such that (a) `R` contains the local ring `k[z, w]_{(z)}` of `k[z, w]` at its centre and is essentially étale over it, and (b) there is `θ ∈ R` whose minimal polynomial `G` over `k(z, w)` is monic with coefficients in `k[z, w]`, with `|G'(θ)| = 1`, such that `R` is the local ring of `k[z, w, θ]` at its centre. Here `k[z, w]` is generated by the coordinates of `C`, which has no non-monomial coordinates. Both parts are Lemma 13.3.3(b) and (c) for the chart of `corankZero_model` (`Monomialization.IsRegularLocalChart.standardEtalePresentation`). -/
theorem corankZero_model_etale [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    (h1343 : GeneralizedStability k κ) (h1337 : HenselizationInvariance k κ)
    {K : IntermediateField k (HahnSeries ℝ κ)} (hK : K.FG) (hK0 : corank K = 0) {ι : Type*}
    [Fintype ι] {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hG : IsGaussTuple K b c)
    (hc : ∀ i, 0 < c i) (hc1 : ∀ i, c i ≤ 1) {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : IsAffineModelIn K A) (Ψ : Finset (HahnSeries ℝ κ))
    (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K b ∧ ψ ≠ 0) :
    ∃ C : Chart k κ, IsMonomialChart (adjoinTuple K b) C ∧
      HasMonomialDenominators C (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ Set.range b)) ∧
      (∀ ψ ∈ Ψ, IsAdapted C ψ) ∧ (∀ i, IsAdapted C (b i)) ∧ C.c = 0 ∧
      (∃ C₀ : Chart k κ, IsMonomialChart K C₀ ∧ HasGaussShape K C₀.ring b C) ∧
      (∃ h : localRing (Algebra.adjoin k (Set.range C.coord)) ≤ C.ring,
        letI : Algebra (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring :=
          (Subalgebra.inclusion h).toRingHom.toAlgebra
        Algebra.FormallyEtale (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring ∧
          Algebra.EssFiniteType (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring) ∧
      ∃ θ ∈ C.ring, (minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ).Monic ∧
        (∀ i, ((minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ).coeff i :
          HahnSeries ℝ κ) ∈ Algebra.adjoin k (Set.range C.coord)) ∧
        absVal (Polynomial.aeval θ (Polynomial.derivative
          (minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ))) = 1 ∧
        C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) := by
  obtain ⟨-, -, C, hC, hCA, hCΨ, hCb, hC0, hP⟩ :=
    corankZero_model h1343 h1337 hK hK0 hG hc hc1 hA Ψ hΨ
  obtain ⟨⟨h, -, -, -, -, het, hft⟩, θ, hθ, hcoeff, hder, hR⟩ :=
    Monomialization.IsRegularLocalChart.standardEtalePresentation hC.toIsRegularLocalChart
  have hmin : minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ ≠ 0 := fun h0 => by
    simp [h0] at hder
  exact ⟨C, hC, hCA, hCΨ, hCb, hC0, hP, ⟨h, het, hft⟩, θ, hθ,
    minpoly.monic (minpoly.ne_zero_iff.1 hmin), hcoeff, hder, hR⟩

end CorankZero

end Charts

end Singularity
