/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.HenselRootExists
import Singularity.Monomialization.Wild.ExchangedFieldOut
import Singularity.Monomialization.Wild.HenselDatumOut

/-!
# The field and the Hensel constant of the charts up and down

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case. Let `C` be a regular local chart of `l` with standard étale
presentation `(z, θ, G)`, let `θ_1` be the residue section, a simple root of the specialization
`G₀`, let `l' = k(θ_1, x', x_2, …, x_r, y, W)` be the exchanged field and `ζ = u^e x^{-g}` the
unit monomial at `u = U - c_0`.

The chart over `l'(ζ)` is lifted along `θ` (`isMonomialChart_rootChart_of_residueSection`) to a
chart of `l'(ζ)(θ)`, and the descent along the Hensel root `θ_1 - θ`
(`exists_isResolvingChart_of_henselDescent_of_chart`) needs a chart of `l(U)(θ_1)`. These are
the same field. The descent also asks that the constant term `H(0) = m(θ)` of the Hensel
polynomial `H = m(X + θ)`, with `m` the minimal polynomial of `θ_1` over `l`, be a combination of
small monomials. It is `∑ x_i r_i` with `r_i ∈ R`: the specialization satisfies
`G₀(θ) = G₀(θ) - G(θ) ∈ (x_1, …, x_r) R`, and `G₀ = m q` with `q(θ)` a unit of `R`.

## Main results

* `adjoinOne_adjoinOne_exchangedFieldOut`: `l(U)(θ_1) = l'(ζ)(θ)`.
* `IsRegularLocalChart.exists_eval_minpoly_comp_eq_sum`: `m(X + θ)` at `0` is `∑ x_i r_i` with
  `r_i ∈ R`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The field of the charts up and down of the outside case: `l(U)(θ_1) = l'(ζ)(θ)`, where `C`
is a regular local chart of `l` whose ring is the local ring of `k[θ, x, y, W]`, and `l'` and
`ζ` are the exchanged field and the unit monomial at `U - c_0`. -/
theorem adjoinOne_adjoinOne_exchangedFieldOut {l : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} {U c₀ θ θ₁ : HahnSeries ℝ κ} {g : Fin C.r → ℤ} {e : ℕ} {m : Fin C.r}
    (hC : IsRegularLocalChart l C) (hc₀ : c₀ ∈ l) (hu : U - c₀ ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (hθR : θ ∈ C.ring)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))) :
    adjoinOne (adjoinOne l U) θ₁ =
      adjoinOne (adjoinOne (exchangedFieldOut C (U - c₀) g e m θ₁)
        (adjMonomial C (U - c₀) ((e : ℤ), -g))) θ := by
  set u := U - c₀ with hu_def
  set ζ := adjMonomial C u ((e : ℤ), -g) with hζ
  set l' := exchangedFieldOut C u g e m θ₁ with hl'
  set M := adjoinOne (adjoinOne l U) θ₁ with hM
  set N := adjoinOne (adjoinOne l' ζ) θ with hN
  have hKeq := adjoin_insert_exchangedCoord hC.z_ne_zero (U := u) (c₀ := 0)
    (by rwa [sub_zero]) (zero_mem _) hAB
  simp only [sub_zero] at hKeq
  -- `l(U)(θ_1) ⊆ l'(ζ)(θ)`.
  have hl'N : adjoinOne l' ζ ≤ N := le_adjoinOne _ _
  have hθN : θ ∈ N := mem_adjoinOne_self
  have hKN : IntermediateField.adjoin k (insert u (Set.range C.coord)) ≤ N := by
    rw [← hKeq]
    refine IntermediateField.adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨hl'N mem_adjoinOne_self, ?_⟩)
    rintro _ ⟨i, rfl⟩
    exact hl'N (le_adjoinOne l' ζ (exchangedCoord_mem_exchangedFieldOut i))
  have huN : u ∈ N := hKN (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hcoordN : ∀ i, C.coord i ∈ N := fun i =>
    hKN (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hB : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ N.toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθN, by
      rintro _ ⟨i, rfl⟩
      exact hcoordN i⟩)
  have hmodel : ∀ y ∈ C.model, y ∈ N := fun y hy => by
    have hy' : y ∈ C.ring := mem_localRing_of_mem hy
    rw [hring] at hy'
    obtain ⟨a, ha, s, hs, -, rfl⟩ := hy'
    exact div_mem (hB ha) (hB hs)
  have hlN : l ≤ N := fun x hx => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 x hx
    exact div_mem (hmodel a ha) (hmodel b hb)
  have hUN : U ∈ N := by
    rw [show U = u + c₀ by rw [hu_def, sub_add_cancel]]
    exact add_mem huN (hlN hc₀)
  have hθ₁N : θ₁ ∈ N := hl'N (le_adjoinOne l' ζ self_mem_exchangedFieldOut)
  -- `l'(ζ)(θ) ⊆ l(U)(θ_1)`.
  have hlUM : adjoinOne l U ≤ M := le_adjoinOne _ _
  have hlM : l ≤ M := (le_adjoinOne l U).trans hlUM
  have huM : u ∈ M := sub_mem (hlUM mem_adjoinOne_self) (hlM hc₀)
  have hKM : IntermediateField.adjoin k (insert u (Set.range C.coord)) ≤ M :=
    IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨huM, by
      rintro _ ⟨i, rfl⟩
      exact hlM (hC.coord_mem i)⟩)
  rw [← hKeq] at hKM
  have hl'M : l' ≤ M := IntermediateField.adjoin_le_iff.2
    (Set.insert_subset_iff.2 ⟨mem_adjoinOne_self, by
      rintro _ ⟨i, rfl⟩
      exact hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩)
  have hθM : θ ∈ M := hlM (hC.model.localRing_subset hθR)
  exact le_antisymm (adjoinOne_le (adjoinOne_le hlN hUN) hθ₁N)
    (adjoinOne_le (adjoinOne_le hl'M
      (hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))) hθM)

namespace IsRegularLocalChart

variable {F : IntermediateField k (HahnSeries ℝ κ)} {S : Chart k κ}

/-- **The Hensel constant of the descent** (part of the fourth claim after Statement 16.5.6).
Let `R` be the ring of a regular local chart of `F` and `θ ∈ R` a root of `G`. Let `θ₁` be a root
of a monic `G₀` over `R` with `|G₀'(θ₁)| = 1` and `|θ₁ - θ| < 1`, where `G - G₀` has coefficients
in `(x_1, …, x_r) R`. With `m` the minimal polynomial of `θ₁` over `F`, the constant term of
`m(X + θ)` is `∑ x_i r_i` with `r_i ∈ R`. -/
theorem exists_eval_minpoly_comp_eq_sum (hC : IsRegularLocalChart F S)
    {G G₀ : (HahnSeries ℝ κ)[X]} (hG₀m : G₀.Monic) (hG₀ : ∀ n, G₀.coeff n ∈ S.ring)
    {θ θ₁ : HahnSeries ℝ κ} (hG₀θ₁ : G₀.eval θ₁ = 0) (hG₀' : absVal (G₀.derivative.eval θ₁) = 1)
    (hθ : θ ∈ S.ring) (hθθ₁ : absVal (θ₁ - θ) < 1) (hGθ : G.eval θ = 0)
    (hdiff : ∀ n, ∃ h : Fin S.r → HahnSeries ℝ κ, (∀ i, h i ∈ S.ring) ∧
      G.coeff n - G₀.coeff n = ∑ i, S.z i * h i) :
    ∃ r : Fin S.r → HahnSeries ℝ κ, (∀ i, r i ∈ S.ring) ∧
      (((minpoly F θ₁).map (algebraMap F (HahnSeries ℝ κ))).comp (X + C θ)).eval 0 =
        ∑ i, S.z i * r i := by
  classical
  have := isIntegrallyClosed hC
  have hR1 : ∀ a ∈ S.ring, absVal a ≤ 1 := fun _ ha =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 ha
  have hθ1 := hR1 _ hθ
  have hθ₁1 : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = (θ₁ - θ) + θ by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hθθ₁.le hθ1)
  have hint : IsIntegral S.ring θ₁ :=
    isIntegral_of_monic_of_coeff_mem_range hG₀m (fun n => ⟨⟨_, hG₀ n⟩, rfl⟩) hG₀θ₁
  set m := (minpoly F θ₁).map (algebraMap F (HahnSeries ℝ κ)) with hm
  have hmR : m = (minpoly S.ring θ₁).map (algebraMap S.ring (HahnSeries ℝ κ)) :=
    minpoly_map_eq hC hint
  -- `G₀ = m q` with `q` over `R`.
  obtain ⟨GR, hGR⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts G₀).2 fun n =>
    (⟨⟨_, hG₀ n⟩, rfl⟩ : G₀.coeff n ∈ Set.range (algebraMap S.ring (HahnSeries ℝ κ))))
  have hGR0 : aeval θ₁ GR = 0 := by rw [← eval_map_algebraMap, hGR, hG₀θ₁]
  obtain ⟨n, hn⟩ := minpoly.isIntegrallyClosed_dvd hint hGR0
  set q := n.map (algebraMap S.ring (HahnSeries ℝ κ)) with hq
  have hG2 : G₀ = m * q := by rw [← hGR, hn, Polynomial.map_mul, hmR]
  -- `q(θ₁)` and `q(θ)` have absolute value `1`.
  have hqθ₁ : absVal (q.eval θ₁) = 1 := by
    have hd := congrArg (fun p => (derivative p).eval θ₁) hG2
    have hmθ₁ : m.eval θ₁ = 0 := by rw [hm, eval_map_algebraMap, minpoly.aeval]
    simp only [derivative_mul, eval_add, eval_mul, hmθ₁, zero_mul, add_zero] at hd
    have hq1 : absVal (q.eval θ₁) ≤ 1 := by
      rw [hq, eval_map_algebraMap]
      exact absVal_aeval_le_one_localRing hC.model.2.2.2 hθ₁1 n
    have hm1 : absVal (m.derivative.eval θ₁) ≤ 1 := by
      rw [hmR, derivative_map, eval_map_algebraMap]
      exact absVal_aeval_le_one_localRing hC.model.2.2.2 hθ₁1 _
    refine le_antisymm hq1 ?_
    have h1 := congrArg absVal hd
    rw [hG₀', map_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) hm1
  have hqint : ∀ i, q.coeff i ∈ (absVal (κ := κ)).integer := fun i => by
    rw [hq, coeff_map]
    exact (Valuation.mem_integer_iff _ _).2 (hR1 _ (n.coeff i).2)
  have hqθ : absVal (q.eval θ) = 1 := by
    have hlt : absVal (q.eval θ - q.eval θ₁) < absVal (q.eval θ₁) := by
      rw [hqθ₁]
      exact (absVal_eval_sub_eval_le q hqint hθ1 hθ₁1).trans_lt
        (by rwa [Valuation.map_sub_swap])
    rw [show q.eval θ = q.eval θ₁ + (q.eval θ - q.eval θ₁) by ring,
      Valuation.map_add_eq_of_lt_left _ hlt, hqθ₁]
  have hqR : q.eval θ ∈ S.ring := by
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (by rw [hq, coeff_map]; exact (n.coeff i).2) (pow_mem hθ i)
  have hu : IsUnitIn S.ring (q.eval θ) :=
    (isUnitIn_localRing_iff hC.model.2.2.2).2 ⟨hqR, hqθ⟩
  -- `G₀(θ) = G₀(θ) - G(θ) ∈ (x_1, …, x_r) R`.
  choose h hhR hh using hdiff
  set N := max G.natDegree G₀.natDegree + 1 with hN
  have hG0θ : G₀.eval θ = ∑ i, S.z i * -(∑ j ∈ Finset.range N, h j i * θ ^ j) := by
    have e1 : G₀.eval θ = G₀.eval θ - G.eval θ := by rw [hGθ, sub_zero]
    rw [e1, eval_eq_sum_range' (n := N) (by omega), eval_eq_sum_range' (n := N) (by omega),
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun j _ => by
      rw [← sub_mul, show G₀.coeff j - G.coeff j = -(G.coeff j - G₀.coeff j) by ring, hh j]]
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
  refine ⟨fun i => -(∑ j ∈ Finset.range N, h j i * θ ^ j) * (q.eval θ)⁻¹,
    fun i => mul_mem (neg_mem (sum_mem fun j _ => mul_mem (hhR j i) (pow_mem hθ j))) hu.2.2, ?_⟩
  have hmθ : m.eval θ = G₀.eval θ * (q.eval θ)⁻¹ := by
    rw [hG2, eval_mul, mul_assoc, mul_inv_cancel₀ hu.2.1, mul_one]
  rw [eval_comp, eval_add, eval_X, eval_C, zero_add, hmθ, hG0θ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end IsRegularLocalChart

end Singularity.Monomialization
