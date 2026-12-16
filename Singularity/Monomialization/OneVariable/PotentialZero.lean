/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.ToricAdjunction
import Singularity.Monomialization.Induction.GaussNorm
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.Recentre

/-!
# Potential zero

Theorem 15.2.3 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed and `k` perfect: let `(l, U)` be a state with `|U| < 1`, let `ψ ∈ l[Y]` be non-zero with `pot(l, U, ψ) = 0`, and assume that `l` has LM. Then for every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there is a resolving chart for `(l, U, ψ; A, Ψ)`.

The proof is the book's. Each zero `τ` of `ψ` lies outside the disc `B_l(U)`, so some `c_τ ∈ l` has `|U - c_τ| ≤ |U - τ|` (Step 1). If every `c_τ` has `|U - c_τ| ≥ |U|`, put `c = 0`; otherwise let `c` be a `c_τ` with `|U - c_τ|` least (Step 2). With `u = U - c` and `φ = ψ(Y + c)`, every zero `σ` of `φ` has `|u| ≤ |u - σ|`, so `|u - σ| = max(|u|, |σ|)` and Proposition 14.1.4 (H10) gives `|φ(u)| = max_i |φ_i| |u|^i` (Step 3). LM of `l` gives a chart of `l` in which `Ψ` and the non-zero `φ_i` are adapted monomials (Step 4), and toric adjunction of `u`, Proposition 13.2.3 (`exists_adjChart`), a monomial chart of `l(u)` with monomial denominators over `A[u]` in which `u` and the `φ_i` are monomials (Step 5). One toric refinement, Proposition 13.2.2(b) (`exists_toricRefinement`), makes the terms `φ_i u^i`, their quotients of absolute value at most `1`, `u` and `Ψ` adapted, so `φ(u)` is a monomial (Step 6, `isMonomial_aeval_of_dominant`) and `β = u` serves in Definition 15.2.1(iv).

The book carries out Steps 7 and 8, the denominators over `A[U]` and the monomial `β`, for `c ≠ 0` inside the proof. Here they are Lemma 15.2.4 (`resolvingChart_recentre`), applied with `a = c` and `ρ = |U|`, whose proof is the same argument. The book applies toric adjunction to the exponents of the quotients `φ_i u^i / φ_{i_0} u^{i_0}` at once; here the toric refinement comes afterwards, as in the proof of Proposition 13.2.4 (`exists_chart_isMonomial_aeval_caseOne`).

## Main results

* `absVal_sub_eq_max_of_le`: if `|u| ≤ |u - σ|`, then `|u - σ| = max(|u|, |σ|)`.
* `exists_absVal_aeval_eq_of_le_absVal_sub`: Step 3, the Gauss norm computes `|φ(u)|`.
* `exists_resolvingChart_of_le_absVal_sub`: Steps 4 to 6 and 8 for `c = 0`.
* `exists_resolvingChart_of_potential_eq_zero`: Theorem 15.2.3.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {l : IntermediateField k (HahnSeries ℝ κ)}

/-- Step 3 of the proof of Theorem 15.2.3, the ultrametric inequality: if `|u| ≤ |u - σ|`, then `|u - σ| = max(|u|, |σ|)`. -/
theorem absVal_sub_eq_max_of_le {u σ : HahnSeries ℝ κ} (h : absVal u ≤ absVal (u - σ)) :
    absVal (u - σ) = max (absVal u) (absVal σ) := by
  refine le_antisymm (Valuation.map_sub _ _ _) (max_le h ?_)
  calc absVal σ = absVal (u - (u - σ)) := by rw [sub_sub_cancel]
    _ ≤ max (absVal u) (absVal (u - σ)) := Valuation.map_sub _ _ _
    _ = absVal (u - σ) := max_eq_right h

/-- Step 3 of the proof of Theorem 15.2.3, the Gauss norm computes `|φ(u)|`: if `u ≠ 0`, `φ ≠ 0` and every zero `σ` of `φ` in `Ω` has `|u| ≤ |u - σ|`, then some `φ_{i_0} ≠ 0` has `|φ(u)| = |φ_{i_0}| |u|^{i_0}`, and `|φ_i| |u|^i ≤ |φ(u)|` for every `i`. This is Proposition 14.1.4 (H10) (`valuation_eval_eq_gaussNorm`) for the factorization of `φ` over `Ω`. -/
theorem exists_absVal_aeval_eq_of_le_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)]
    {u : HahnSeries ℝ κ} (hu : u ≠ 0) {φ : l[X]} (hφ : φ ≠ 0)
    (hroots : ∀ σ, aeval σ φ = 0 → absVal u ≤ absVal (u - σ)) :
    ∃ i₀, φ.coeff i₀ ≠ 0 ∧
      absVal (aeval u φ) = absVal (φ.coeff i₀ : HahnSeries ℝ κ) * absVal u ^ i₀ ∧
      ∀ i, absVal (φ.coeff i : HahnSeries ℝ κ) * absVal u ^ i ≤ absVal (aeval u φ) := by
  set P := φ.map (algebraMap l (HahnSeries ℝ κ)) with hPdef
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap l _).injective).2 hφ
  have hsplit : C P.leadingCoeff * (P.roots.map fun τ => X - C τ).prod = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hgauss := valuation_eval_eq_gaussNorm (v := absVal) (leadingCoeff_ne_zero.2 hP0) hu
    P.roots fun τ hτ => absVal_sub_eq_max_of_le (hroots τ (by
      rw [aeval_def, ← eval_map, ← hPdef]
      exact (mem_roots hP0).1 hτ))
  rw [hsplit] at hgauss
  have heval : absVal (aeval u φ) = gaussNorm absVal (absVal u) P := by
    rw [aeval_def, ← eval_map, ← hPdef, hgauss]
  have hcoeff : ∀ i, P.coeff i = (φ.coeff i : HahnSeries ℝ κ) := fun i => by
    rw [hPdef, coeff_map, IntermediateField.algebraMap_apply]
  obtain ⟨j, hj⟩ := exists_eq_gaussNorm (v := absVal) (r := absVal u) P
  refine ⟨j, fun h0 => ?_, ?_, fun i => ?_⟩
  · have hpos := gaussNorm_pos (v := absVal) (r := absVal u) ((Valuation.pos_iff absVal).2 hu) hP0
    rw [← hj, hcoeff, h0, ZeroMemClass.coe_zero, map_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · rw [heval, ← hj, hcoeff]
  · rw [heval, ← hcoeff]
    exact le_gaussNorm P i

/-- Theorem 15.2.3 for `c = 0`, Steps 4 to 6 and 8 of its proof: let `k` be perfect and `Ω` algebraically closed, let `l` have LM, let `u` be transcendental over `l` with `|u| < 1`, `rr(l(u)) = rr(l)` and `s(l(u)) = s(l)`, and let `φ ∈ l[Y]` be non-zero with `|u| ≤ |u - σ|` for every zero `σ` of `φ` in `Ω`. Then for every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there is a resolving chart for `(l, u, φ; A, Ψ)`.

LM of `l` gives a chart `S` of `l` with monomial denominators over `A` in which `Ψ` and the non-zero coefficients `φ_i` are adapted monomials (Step 4). Toric adjunction of `u` to `S` (`exists_adjChart`) gives a monomial chart `C'` of `l(u)` with monomial denominators over `A[u]` in which `u` and the monomials of `S` are monomials (Step 5). A toric refinement of `C'` (`exists_toricRefinement`) makes `u`, `Ψ` and the terms `φ_i u^i` adapted, with their quotients of absolute value at most `1` in the ring, so `φ(u)` is a monomial by Step 3 and `isMonomial_aeval_of_dominant` (Step 6), and `β = u` gives (iv). -/
theorem exists_resolvingChart_of_le_absVal_sub [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    (hl : HasLM l) {u : HahnSeries ℝ κ} (hut : Transcendental l u) (hu1 : absVal u < 1)
    (hrr : ratRank (adjoinOne l u) = ratRank l)
    (hs : residueTrdeg (adjoinOne l u) = residueTrdeg l) {φ : l[X]} (hφ : φ ≠ 0)
    (hroots : ∀ σ, aeval σ φ = 0 → absVal u ≤ absVal (u - σ))
    (A : Subalgebra k (HahnSeries ℝ κ)) (hA : IsAffineModelIn l A)
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ C : Chart k κ, IsResolvingChart l u φ A Ψ C := by
  classical
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hut isAlgebraic_zero
  obtain ⟨i₀, hi₀, habs, hle⟩ := exists_absVal_aeval_eq_of_le_absVal_sub hu0 hφ hroots
  -- Step 4: a chart of `l` in which `Ψ` and the non-zero coefficients of `φ` are adapted.
  let Ψ₀ : Finset (HahnSeries ℝ κ) := Ψ ∪ φ.support.image fun i => (φ.coeff i : HahnSeries ℝ κ)
  have hΨ₀ : ∀ f ∈ Ψ₀, f ∈ l ∧ f ≠ 0 := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · exact hΨ f hf
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨(φ.coeff i).2, by simpa using mem_support_iff.1 hi⟩
  obtain ⟨S, hS, hSA, hSΨ⟩ := hl A hA Ψ₀ hΨ₀
  -- Step 5: toric adjunction of `u`.
  obtain ⟨C', hC', hmonU, hmonS, hmd⟩ : ∃ C' : Chart k κ, IsMonomialChart (adjoinOne l u) C' ∧
      (∀ e, IsMonomial C' (adjMonomial S u e)) ∧ (∀ d, IsMonomial S d → IsMonomial C' d) ∧
      HasMonomialDenominators C' (Algebra.adjoin k (insert u (A : Set (HahnSeries ℝ κ)))) := by
    obtain ⟨-, _, _, _, _, -, -, -, -, -, hC', -, -, -, -, -, hmonU, hmonS, hmd⟩ :=
      exists_adjChart hS hut hu1 hrr hs ∅ (by simp)
    exact ⟨_, hC', hmonU, hmonS, hmd A hSA⟩
  have hz' := hC'.z_ne_zero
  have huC' : IsMonomial C' u := by
    simpa [adjMonomial, zMonomial_zero] using hmonU (1, 0)
  -- Step 6: one toric refinement for `u`, `Ψ` and the terms `φ_i u^i`.
  let Ψ' : Finset (HahnSeries ℝ κ) :=
    insert u (Ψ ∪ φ.support.image fun i => (φ.coeff i : HahnSeries ℝ κ) * u ^ i)
  have hmem : ∀ i, φ.coeff i ≠ 0 → (φ.coeff i : HahnSeries ℝ κ) * u ^ i ∈ Ψ' := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (mem_support_iff.2 hi)))
  have hΨ'mon : ∀ f ∈ Ψ', IsMonomial C' f := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact huC'
    rcases Finset.mem_union.1 hf with hf | hf
    · exact hmonS f (hSΨ f (Finset.mem_union_left _ hf)).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
      exact isMonomial_mul hz' (hmonS _ (hSΨ _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hi))).1) (isMonomial_pow hz' huC' i)
  obtain ⟨b, hT, -, -, -, -, hmdT, hadT, hdivT⟩ := exists_toricRefinement hC' Ψ' hΨ'mon
  refine ⟨toricChart C' b, ⟨hT, hmdT (Algebra.adjoin k (insert u (A : Set (HahnSeries ℝ κ)))).toSubring
    hmd, fun f hf => hadT f (Finset.mem_insert_of_mem (Finset.mem_union_left _ hf)),
    isMonomial_aeval_of_dominant hu0 hT.model.2.2.2 hT.z_ne_zero hi₀ habs hle
      (fun i hi => (hadT _ (hmem i hi)).1)
      (fun i hi h => (hdivT _ (hmem i hi) _ (hmem i₀ hi₀) h).2.1 h), fun _ => ⟨u,
    (hadT u (Finset.mem_insert_self _ _)).1, rfl, by rw [div_self hu0]; exact one_mem _⟩⟩⟩

/-- **Theorem 15.2.3**, potential zero, in the big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed and `k` perfect: let `(l, U)` be a state with `|U| < 1`, let `ψ ∈ l[Y]` be non-zero with `pot(l, U, ψ) = 0`, and assume that `l` has LM. Then for every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there is a resolving chart for `(l, U, ψ; A, Ψ)`.

Each zero `τ` of `ψ` is outside `B_l(U)`, so some `c_τ ∈ l` has `|U - c_τ| ≤ |U - τ|` (Step 1). If all `c_τ` have `|U - c_τ| ≥ |U|`, then `|U| ≤ |U - τ|` for every zero and `exists_resolvingChart_of_le_absVal_sub` applies to `U` and `ψ`. Otherwise a `c = c_τ` with `|U - c_τ|` least has `|U - c| < |U|` (Step 2), every zero `σ = τ - c` of `ψ(Y + c)` has `|U - c| ≤ |U - c_τ| ≤ |(U - c) - σ|`, `exists_resolvingChart_of_le_absVal_sub` applies to `U - c` and `ψ(Y + c)`, and Lemma 15.2.4 (`resolvingChart_recentre`) with `ρ = |U|` brings the charts back to `U`. -/
theorem exists_resolvingChart_of_potential_eq_zero [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    {U : HahnSeries ℝ κ} (hsU : IsState l U) (hU1 : absVal U < 1) {ψ : l[X]} (hψ : ψ ≠ 0)
    (hπ : pot l U ψ = 0) (hl : HasLM l) (A : Subalgebra k (HahnSeries ℝ κ))
    (hA : IsAffineModelIn l A) (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C := by
  classical
  set R := (ψ.map (algebraMap l (HahnSeries ℝ κ))).roots.toFinset with hRdef
  have hroot : ∀ τ, aeval τ ψ = 0 → τ ∈ R := fun τ hτ => by
    rw [hRdef, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hψ), IsRoot.def, eval_map,
      ← aeval_def]
    exact hτ
  -- Step 1: each zero `τ` of `ψ` has `c_τ ∈ l` with `|U - c_τ| ≤ |U - τ|`.
  have hsep : ∀ τ ∈ R, ∃ c : l, absVal (U - (c : HahnSeries ℝ κ)) ≤ absVal (U - τ) := by
    intro τ hτ
    unfold pot at hπ
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at hπ
    have hnd := hπ τ (Multiset.mem_toFinset.1 hτ)
    simp only [disc, Set.mem_ofPred_eq, not_forall, not_lt] at hnd
    obtain ⟨c, hc, h⟩ := hnd
    exact ⟨⟨c, hc⟩, h⟩
  choose! cf hcf using hsep
  by_cases hfar : ∀ τ ∈ R, absVal U ≤ absVal (U - (cf τ : HahnSeries ℝ κ))
  · exact exists_resolvingChart_of_le_absVal_sub hl hsU.transcendental hU1 hsU.ratRank_eq
      hsU.residueTrdeg_eq hψ (fun σ hσ => (hfar σ (hroot σ hσ)).trans (hcf σ (hroot σ hσ)))
      A hA Ψ hΨ
  -- Step 2: the translation by a nearest `c_τ`.
  push Not at hfar
  obtain ⟨τ₁, hτ₁, hlt⟩ := hfar
  obtain ⟨τ₀, hτ₀, hmin⟩ := R.exists_min_image (fun τ => absVal (U - (cf τ : HahnSeries ℝ κ)))
    ⟨τ₁, hτ₁⟩
  set c := cf τ₀
  have hcU : absVal (U - (c : HahnSeries ℝ κ)) < absVal U := (hmin τ₁ hτ₁).trans_lt hlt
  have hct : Transcendental l (U - (c : HahnSeries ℝ κ)) := fun h => by
    have h' := h.add (isAlgebraic_algebraMap (R := l) c)
    rw [IntermediateField.algebraMap_apply, sub_add_cancel] at h'
    exact hsU.transcendental h'
  have hcomp : aeval (U - (c : HahnSeries ℝ κ)) (ψ.comp (X + C c)) = aeval U ψ := by
    rw [aeval_comp, map_add, aeval_X, aeval_C, IntermediateField.algebraMap_apply, sub_add_cancel]
  have hres : ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
        ∃ D : Chart k κ, IsResolvingChart l (U - (c : HahnSeries ℝ κ)) (ψ.comp (X + C c)) A Ψ D := by
    intro A hA Ψ hΨ
    refine exists_resolvingChart_of_le_absVal_sub hl hct (hcU.trans hU1)
      (by rw [adjoinOne_sub_eq c.2]; exact hsU.ratRank_eq)
      (by rw [adjoinOne_sub_eq c.2]; exact hsU.residueTrdeg_eq)
      (fun h0 => hsU.transcendental ⟨ψ, hψ, by rw [← hcomp, h0, map_zero]⟩) (fun σ hσ => ?_)
      A hA Ψ hΨ
    have hτ : aeval (σ + (c : HahnSeries ℝ κ)) ψ = 0 := by
      rw [aeval_comp, map_add, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at hσ
      exact hσ
    have hτR := hroot _ hτ
    calc absVal (U - (c : HahnSeries ℝ κ))
        ≤ absVal (U - (cf (σ + (c : HahnSeries ℝ κ)) : HahnSeries ℝ κ)) := hmin _ hτR
      _ ≤ absVal (U - (σ + (c : HahnSeries ℝ κ))) := hcf _ hτR
      _ = absVal (U - (c : HahnSeries ℝ κ) - σ) := by rw [sub_sub, add_comm σ]
  obtain ⟨C, hC, -⟩ := resolvingChart_recentre hsU.transcendental ψ c hcU le_rfl hU1.le hres
    A hA Ψ hΨ
  exact ⟨C, hC⟩

end Singularity.Monomialization
