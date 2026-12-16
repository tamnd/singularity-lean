/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.LargeModel

/-!
# Generic points of all radii

This file proves Theorem 5.2.6 of Volume 10 (generic points exist). Let `F` be a subfield of `Ω = κ((t^ℝ))` and `c ∈ ℝ_{>0}^N`. Let `Λ ⊆ κ` be the field generated over `k` by the leading coefficients of the nonzero elements of `F`, and let `ω_1, …, ω_N ∈ κ` be algebraically independent over `Λ`. Then `u = (ω_1 t^{-log c_1}, …, ω_N t^{-log c_N})` is a Gauss tuple of radii `c` over `F`. When `trdeg_k F ≤ ℵ₀` and `trdeg_k κ` exceeds `ℵ₀` and `#k`, as in Definition 5.2.2, such `ω_i` exist, so Gauss tuples of all radii exist over `F`.

## Main results

* `Charts.absVal_sum_smul_eq_sup`: a finite sum `∑_d ω^d g_d` of Hahn series `g_d` with leading coefficients in a field `K₀ ⊆ κ`, for `ω` algebraically independent over `K₀`, has absolute value `max_d |g_d|`.
* `Charts.absVal_eval₂_single`: the Gauss formula of Step 2 of the proof, under a map of fields `σ : R → Ω` that need not fix `k`.
* `Charts.isGaussTuple_single`: Theorem 5.2.6, the Gauss tuple `u` of radii `c` over `F`.
* `Charts.exists_algebraicIndependent_leadingCoeffSet`, `Charts.exists_isGaussTuple`: Theorem 5.2.6, the existence of the `ω_i`, and Gauss tuples of all radii.

## The proof

Step 2 of the book: the term `P_d u^d` is `ω^d` times a series `g_d` of absolute value `|P_d| c^d` whose leading coefficient is `lc(P_d)`. Let `μ` be the least order of a nonzero `g_d`. The coefficient of `t^μ` in `P(u)` is `∑ lc(P_d) ω^d` over the `d` of order `μ`, a polynomial in `ω` over `Λ` with a nonzero coefficient, so it is not `0`; the lower coefficients vanish. So `P(u)` has order `μ`.

Step 1 of the book bounds `trdeg_k Λ` by `trdeg_k F` through the residue field and the value group. The existence here uses cardinalities instead: `#F ≤ #k ⊔ ℵ₀` when `trdeg_k F ≤ ℵ₀`, so `#Λ ≤ #k ⊔ ℵ₀ < #κ`, and a transcendence basis of `κ` over `Λ` has cardinality `#κ` (`Charts.cardinalMk_eq_of_isTranscendenceBasis`), so it is infinite.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

/-- A finite product of powers of monomials `t^{a_i} r_i` is the monomial `t^{∑ e_i a_i} ∏ r_i^{e_i}`. -/
theorem finsuppProd_single_pow {ι : Type*} (d : ι →₀ ℕ) (a : ι → ℝ) (r : ι → κ) :
    (d.prod fun i e => (HahnSeries.single (a i) (r i) : HahnSeries ℝ κ) ^ e) =
      HahnSeries.single (d.sum fun i e => e • a i) (d.prod fun i e => r i ^ e) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  generalize d.support = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih]
    dsimp only
    rw [HahnSeries.single_pow, HahnSeries.single_mul_single]

/-- Let `ω_i ∈ κ` be algebraically independent over a field `K₀ ⊆ κ`, and let `g_d`, for `d` in a finite set `s` of exponents, be series whose leading coefficients lie in `K₀`. Then `|∑_d ω^d g_d| = max_d |g_d|`. The coefficient of the least order `μ` of a nonzero `g_d` is `∑ lc(g_d) ω^d` over the `d` of order `μ`, which is not `0`. -/
theorem absVal_sum_smul_eq_sup {K₀ : Type*} [Field K₀] [Algebra K₀ κ] {ι : Type*} {ω : ι → κ}
    (hω : AlgebraicIndependent K₀ ω) (s : Finset (ι →₀ ℕ)) (g : (ι →₀ ℕ) → HahnSeries ℝ κ)
    (hg : ∀ d ∈ s, (g d).leadingCoeff ∈ Set.range (algebraMap K₀ κ)) :
    absVal (∑ d ∈ s, (d.prod fun i e => ω i ^ e) • g d) = s.sup fun d => absVal (g d) := by
  classical
  set s' := s.filter fun d => g d ≠ 0 with hs'
  rcases s'.eq_empty_or_nonempty with h | hne
  · have hz : ∀ d ∈ s, g d = 0 := fun d hd => by
      by_contra h'
      have hmem : d ∈ s' := Finset.mem_filter.2 ⟨hd, h'⟩
      rw [h] at hmem
      exact Finset.notMem_empty _ hmem
    rw [Finset.sum_eq_zero fun d hd => by rw [hz d hd, smul_zero], map_zero]
    exact (le_antisymm (Finset.sup_le fun d hd => by rw [hz d hd, map_zero]) zero_le).symm
  obtain ⟨d₀, hd₀, hmin⟩ := s'.exists_min_image (fun d => (g d).order) hne
  have hd₀s : d₀ ∈ s := (Finset.mem_filter.1 hd₀).1
  have hg₀ : g d₀ ≠ 0 := (Finset.mem_filter.1 hd₀).2
  set μ := (g d₀).order with hμ
  have hle : ∀ d ∈ s, g d ≠ 0 → μ ≤ (g d).order := fun d hd h =>
    hmin d (Finset.mem_filter.2 ⟨hd, h⟩)
  have hg' : ∀ d, ∃ x : K₀, d ∈ s → algebraMap K₀ κ x = (g d).leadingCoeff := fun d =>
    if h : d ∈ s then ⟨(hg d h).choose, fun _ => (hg d h).choose_spec⟩
    else ⟨0, fun h' => absurd h' h⟩
  choose r hr using hg'
  set T := s.filter fun d => g d ≠ 0 ∧ (g d).order = μ with hT
  set Pbar : MvPolynomial ι K₀ := ∑ d ∈ T, MvPolynomial.monomial d (r d) with hPbar
  set S := ∑ d ∈ s, (d.prod fun i e => ω i ^ e) • g d with hS
  have hd₀T : d₀ ∈ T := Finset.mem_filter.2 ⟨hd₀s, hg₀, rfl⟩
  have hcoeff : S.coeff μ = MvPolynomial.aeval ω Pbar := by
    rw [hS, HahnSeries.coeff_sum, hPbar, map_sum, hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    split_ifs with h
    · rw [MvPolynomial.aeval_monomial, hr d hd, ← h.2, ← HahnSeries.leadingCoeff_eq, mul_comm]
    · by_cases h0 : g d = 0
      · rw [h0, HahnSeries.coeff_zero, mul_zero]
      · have hlt : μ < (g d).order := lt_of_le_of_ne (hle d hd h0) fun he => h ⟨h0, he.symm⟩
        rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero]
  have hPbar0 : Pbar ≠ 0 := by
    have hcoef : Pbar.coeff d₀ = r d₀ := by
      simp only [hPbar, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        hd₀T, ite_true]
    intro h0
    have hr0 : r d₀ = 0 := by
      rw [← hcoef, h0]
      simp
    apply hg₀
    rw [← HahnSeries.leadingCoeff_eq_zero, ← hr d₀ hd₀s, hr0, map_zero]
  have hSμ : S.coeff μ ≠ 0 := by
    rw [hcoeff]
    exact fun h0 => hPbar0 ((injective_iff_map_eq_zero _).1
      (algebraicIndependent_iff_injective_aeval.1 hω) _ h0)
  have hlow : ∀ x < μ, S.coeff x = 0 := by
    intro x hx
    rw [hS, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases h0 : g d = 0
    · rw [h0, HahnSeries.coeff_zero, mul_zero]
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (hx.trans_le (hle d hd h0)), mul_zero]
  have hS0 : S ≠ 0 := fun h0 => hSμ (by rw [h0, HahnSeries.coeff_zero])
  have hord : S.order = μ := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hSμ) (not_lt.1 fun hlt => ?_)
    exact hS0 (HahnSeries.coeff_order_eq_zero.1 (hlow _ hlt))
  have hsup : (s.sup fun d => absVal (g d)) = absVal (g d₀) := by
    refine le_antisymm (Finset.sup_le fun d hd => ?_) (Finset.le_sup (f := fun d => absVal (g d)) hd₀s)
    by_cases h0 : g d = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [absVal_of_ne_zero h0, absVal_of_ne_zero hg₀]
    exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (neg_le_neg (hle d hd h0)))
  rw [hsup, absVal_of_ne_zero hS0, absVal_of_ne_zero hg₀, hord]

/-- The Gauss formula of all radii under a map of fields (Theorem 5.2.6 of Volume 10, Step 2). Let `σ : R → Ω` be a map of fields, which need not fix `k`, and `ω_i ∈ κ` algebraically independent over a field `K₀ ⊆ κ` that contains the leading coefficient of every `σ(f)`. Let `c_i > 0` and `u_i = ω_i t^{-log c_i}`. Then `|P^σ(u)| = max_d |σ(P_d)| c^d` for every polynomial `P` over `R`. -/
theorem absVal_eval₂_single {R : Type*} [Field R] (σ : R →+* HahnSeries ℝ κ)
    {K₀ : Type*} [Field K₀] [Algebra K₀ κ]
    (hlc : ∀ f : R, (σ f).leadingCoeff ∈ Set.range (algebraMap K₀ κ))
    {ι : Type*} (ω : ι → κ) (hω : AlgebraicIndependent K₀ ω) (c : ι → ℝ≥0) (hc : ∀ i, 0 < c i)
    (P : MvPolynomial ι R) :
    absVal (MvPolynomial.eval₂ σ (fun i => HahnSeries.single (-Real.log (c i)) (ω i)) P) =
      P.support.sup fun d => absVal (σ (P.coeff d)) * d.prod fun i e => c i ^ e := by
  classical
  set g : (ι →₀ ℕ) → HahnSeries ℝ κ := fun d =>
    σ (P.coeff d) * HahnSeries.single (d.sum fun i e => e • -Real.log (c i)) 1 with hg
  have hterm : ∀ d, σ (P.coeff d) * (d.prod fun i e =>
      (HahnSeries.single (-Real.log (c i)) (ω i) : HahnSeries ℝ κ) ^ e) =
      (d.prod fun i e => ω i ^ e) • g d := by
    intro d
    rw [finsuppProd_single_pow, ← HahnSeries.C_mul_eq_smul, hg]
    have h : (HahnSeries.single (d.sum fun i e => e • -Real.log (c i)) (d.prod fun i e => ω i ^ e) :
        HahnSeries ℝ κ) = HahnSeries.C (d.prod fun i e => ω i ^ e) *
          HahnSeries.single (d.sum fun i e => e • -Real.log (c i)) 1 := by
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    rw [h]
    ring
  have habs : ∀ d, absVal (g d) = absVal (σ (P.coeff d)) * d.prod fun i e => c i ^ e := by
    intro d
    have h1 : (HahnSeries.single (d.sum fun i e => e • -Real.log (c i)) (1 : κ)) =
        d.prod fun i e => (HahnSeries.single (-Real.log (c i)) (1 : κ)) ^ e := by
      rw [finsuppProd_single_pow]
      simp [Finsupp.prod]
    rw [hg, map_mul, h1, map_finsuppProd]
    simp only [map_pow, absVal_single_neg_log (hc _)]
  have hlcg : ∀ d ∈ P.support, (g d).leadingCoeff ∈ Set.range (algebraMap K₀ κ) := by
    intro d _
    rw [hg, HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_of_single, mul_one]
    exact hlc _
  conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_monomial, hterm]
  rw [absVal_sum_smul_eq_sup hω P.support g hlcg]
  simp only [habs]

variable {k : Type u} [Field k] [Algebra k κ]

/-- The leading coefficients of the nonzero elements of the subfield `L` of `Ω`. They generate the field `Λ` of Theorem 5.2.6 of Volume 10 over `k`. -/
def leadingCoeffSet (L : IntermediateField k (HahnSeries ℝ κ)) : Set κ :=
  {x | ∃ f ∈ L, f ≠ 0 ∧ HahnSeries.leadingCoeff f = x}

/-- **Theorem 5.2.6 of Volume 10** (generic points exist). Let `L` be a subfield of `Ω` and `c ∈ ℝ_{>0}^ι`. If `ω_i ∈ κ` are algebraically independent over the field `Λ` generated over `k` by the leading coefficients of the nonzero elements of `L`, then `u = (ω_i t^{-log c_i})` is a Gauss tuple of radii `c` over `L`. -/
theorem isGaussTuple_single (L : IntermediateField k (HahnSeries ℝ κ)) {ι : Type*} (ω : ι → κ)
    (hω : AlgebraicIndependent (IntermediateField.adjoin k (leadingCoeffSet L)) ω)
    (c : ι → ℝ≥0) (hc : ∀ i, 0 < c i) :
    IsGaussTuple L (fun i => HahnSeries.single (-Real.log (c i)) (ω i)) c := by
  intro P
  rw [MvPolynomial.aeval_def]
  refine absVal_eval₂_single (algebraMap L (HahnSeries ℝ κ)) (fun f => ?_) ω hω c hc P
  by_cases hf : f = 0
  · exact ⟨0, by rw [hf, map_zero, map_zero, HahnSeries.leadingCoeff_zero]⟩
  · exact ⟨⟨_, IntermediateField.subset_adjoin _ _
      ⟨(f : HahnSeries ℝ κ), f.2, fun h => hf (by exact_mod_cast h), rfl⟩⟩, rfl⟩

omit [Algebra k κ] in
/-- A field `F` over `k` of transcendence degree at most `ℵ₀` has cardinality at most `#k ⊔ ℵ₀`. -/
theorem cardinalMk_le_of_trdeg_le_aleph0 {F : Type u} [Field F] [Algebra k F]
    (h : Algebra.trdeg k F ≤ ℵ₀) : #F ≤ #k ⊔ ℵ₀ := by
  obtain ⟨ι, x, hx⟩ : ∃ (ι : Type u) (x : ι → F), IsTranscendenceBasis k x :=
    exists_isTranscendenceBasis' k F
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hx.isEmpty_iff_isAlgebraic.1 hι
    exact Algebra.IsAlgebraic.cardinalMk_le_max k F
  · have h2 : #F = #k ⊔ #ι ⊔ ℵ₀ := by simpa using hx.lift_cardinalMk_eq_max_lift
    rw [h2, hx.cardinalMk_eq_trdeg]
    exact max_le (max_le le_sup_left (h.trans le_sup_right)) le_sup_right

/-- **Theorem 5.2.6 of Volume 10**, the existence of the `ω_i`. If `trdeg_k κ` exceeds `ℵ₀` and `#k`, and the subfield `F` of `Ω` has `trdeg_k F ≤ ℵ₀`, then there are `N` elements of `κ` algebraically independent over the field generated over `k` by the leading coefficients of `F`. -/
theorem exists_algebraicIndependent_leadingCoeffSet (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : Algebra.trdeg k F ≤ ℵ₀) (N : ℕ) :
    ∃ ω : Fin N → κ, AlgebraicIndependent (IntermediateField.adjoin k (leadingCoeffSet F)) ω := by
  set Λ := IntermediateField.adjoin k (leadingCoeffSet F)
  have hset : #(leadingCoeffSet F) ≤ #k ⊔ ℵ₀ := by
    have hsub : leadingCoeffSet F ⊆ Set.range fun f : F => (f : HahnSeries ℝ κ).leadingCoeff :=
      fun _ ⟨f, hf, _, he⟩ => ⟨⟨f, hf⟩, he⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans
      (Cardinal.mk_range_le.trans (cardinalMk_le_of_trdeg_le_aleph0 hF))
  have hΛ : #Λ ≤ #k ⊔ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le k _).trans
    (max_le (max_le le_sup_left hset) le_sup_right)
  have hκ : #k ⊔ ℵ₀ < #κ := (max_lt h1 h0).trans_le trdeg_le_cardinalMk_self
  obtain ⟨ι, x, hx⟩ : ∃ (ι : Type u) (x : ι → κ), IsTranscendenceBasis Λ x :=
    exists_isTranscendenceBasis' Λ κ
  have hι := cardinalMk_eq_of_isTranscendenceBasis hx (le_sup_right.trans_lt hκ) (hΛ.trans_lt hκ)
  have : Infinite ι := Cardinal.infinite_iff.2 (by rw [hι]; exact (le_sup_right.trans_lt hκ).le)
  let e : Fin N ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

/-- **Theorem 5.2.6 of Volume 10**: if `trdeg_k κ` exceeds `ℵ₀` and `#k`, then over every subfield `F` of `Ω` with `trdeg_k F ≤ ℵ₀` there are Gauss tuples of all radii `c ∈ ℝ_{>0}^N`, of the form `(ω_i t^{-log c_i})`. -/
theorem exists_isGaussTuple (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : Algebra.trdeg k F ≤ ℵ₀) {N : ℕ}
    (c : Fin N → ℝ≥0) (hc : ∀ i, 0 < c i) :
    ∃ ω : Fin N → κ, IsGaussTuple F (fun i => HahnSeries.single (-Real.log (c i)) (ω i)) c := by
  obtain ⟨ω, hω⟩ := exists_algebraicIndependent_leadingCoeffSet h0 h1 hF N
  exact ⟨ω, isGaussTuple_single F ω hω c hc⟩

/-- A subfield of `Ω` with an affine model is finitely generated over `k`: the generators of the model generate it as a field. -/
theorem IsAffineModelIn.fg {L : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn L A) : L.FG := by
  obtain ⟨s, hs⟩ := hA.1
  have hAs : A ≤ (IntermediateField.adjoin k (s : Set (HahnSeries ℝ κ))).toSubalgebra := by
    rw [← hs]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
  refine ⟨s, le_antisymm ?_ fun f hf => ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact hA.2.1 (show x ∈ A by rw [← hs]; exact Algebra.subset_adjoin hx)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.2.1 f hf
    exact div_mem (hAs ha) (hAs hb)

/-- **Gauss elements of all radii.** Over every subfield `F ⊆ Ω` finitely generated over `k` and for every `ρ > 0` there is a Gauss element `b` of radius `ρ` over `F`. Theorem 5.2.6 gives them when `trdeg_k κ` exceeds `ℵ₀` and `#k` (`Charts.hasGaussElements_of_trdeg`). -/
def HasGaussElements (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ] : Prop :=
  ∀ F : IntermediateField k (HahnSeries ℝ κ), F.FG → ∀ ρ : ℝ≥0, 0 < ρ →
    ∃ b : HahnSeries ℝ κ, IsGaussTuple F (fun _ : Fin 1 => b) fun _ => ρ

/-- Theorem 5.2.6 for one entry: if `trdeg_k κ` exceeds `ℵ₀` and `#k`, there are Gauss elements of all radii. -/
theorem hasGaussElements_of_trdeg (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) :
    HasGaussElements k κ := by
  intro F hF ρ hρ
  have : Algebra.EssFiniteType k F := IntermediateField.essFiniteType_iff.2 hF
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1 (trdeg_lt_aleph0 k F).le
    (fun _ : Fin 1 => ρ) fun _ => hρ
  refine ⟨HahnSeries.single (-Real.log ρ) (ω 0), ?_⟩
  have e : (fun _ : Fin 1 => HahnSeries.single (-Real.log ρ) (ω 0)) =
      fun i => HahnSeries.single (-Real.log ((fun _ : Fin 1 => ρ) i)) (ω i) :=
    funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [e]
  exact hω

end Singularity.Charts
