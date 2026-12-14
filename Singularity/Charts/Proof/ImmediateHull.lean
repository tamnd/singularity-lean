/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ColumnRank
import Singularity.Monomialization.Chart.Gauss

/-!
# The algebraic hull of a non-tight step is immediate

The valuation input of item R2 of the discharge of the witness hypothesis (H0) in the tight block of Lemma AB, in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `x` be at a distance from `G^alg` that is not attained. Then `G^alg(x)` and its algebraic hull are immediate over `G^alg`, in the form used in `Ω`: every non-zero element algebraic over `G^alg(x)` has a point of `G^alg` closer to it than its own absolute value. This is the half of the Kaplansky dichotomy "non-tight implies immediate" for one transcendental step over an algebraically closed base.

## Main results

* `Charts.absVal_coeff_prod_X_sub_C_mul_pow_le`: the coefficient of `X^i` in `∏ (X - a)` times `μ^i` is at most `∏ max(μ, |a|)`.
* `Charts.exists_absVal_aeval_sub_lt`: a polynomial `Q ≠ 0` over `G^alg` has `|Q(x) - Q(x₁)| < |Q(x)|` for `x₁ ∈ G^alg` close enough to `x`.
* `Charts.exists_absVal_sub_lt_of_mem_adjoinOne`: `G^alg(x)` is immediate over `G^alg`.
* `Charts.exists_absVal_sub_lt_of_isAlgebraic_of_immediate`: an element algebraic over a subfield that is immediate over `G^alg` is approximated from `G^alg`.
* `Charts.exists_absVal_sub_lt_of_isAlgebraic_adjoinOne`: `G^alg(x)^alg` is immediate over `G^alg`.

## The proofs

Factor `Q = c ∏ (X - r_i)` over `Ω`. The roots lie in `G^alg`, so some `x₀ ∈ G^alg` is closer to `x` than every root, and then each factor `x₁ - r_i` differs from `x - r_i` by less than `|x - r_i|`. A quotient `P(x)/Q(x)` is then approximated by `P(x₁)/Q(x₁)`.

Let `z ≠ 0` satisfy `Σ a_i z^i = 0` with the `a_i` in an immediate subfield, and let `m = max |a_i| |z|^i`. Approximate each `a_i ≠ 0` by `c_i ∈ G^alg` with `|a_i - c_i| < |a_i|`. Then `g = Σ c_i X^i` has `|g(z)| = |Σ (c_i - a_i) z^i| < m`. If every root `r` of `g` had `|z - r| ≥ |z|`, then `|z - r| ≥ max(|z|, |r|)`, and the coefficient bound would give `m ≤ |g(z)|`. So some root `r ∈ G^alg` has `|z - r| < |z|`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The coefficient bound with `max`.** The coefficient of `X^i` in `∏ (X - a)` times `μ^i` is at most `∏ max(μ, |a|)`. -/
theorem absVal_coeff_prod_X_sub_C_mul_pow_le (s : Multiset (HahnSeries ℝ κ)) (μ : ℝ≥0) :
    ∀ i, absVal ((s.map fun a => X - C a).prod.coeff i) * μ ^ i ≤
      (s.map fun a => max μ (absVal a)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rcases i with _ | i
    · simp
    · simp [coeff_one]
  | cons a s ih =>
    intro i
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set g := (s.map fun a => X - C a).prod
    set P := (s.map fun a => max μ (absVal a)).prod
    have h2 : absVal (a * g.coeff i) * μ ^ i ≤ max μ (absVal a) * P := by
      rw [map_mul, mul_assoc]
      exact mul_le_mul' (le_max_right _ _) (ih i)
    have h1 : absVal ((X * g).coeff i) * μ ^ i ≤ max μ (absVal a) * P := by
      rcases i with _ | n
      · simp
      · rw [coeff_X_mul, pow_succ, ← mul_assoc, mul_comm]
        exact mul_le_mul' (le_max_left _ _) (ih n)
    rw [sub_mul, coeff_sub, coeff_C_mul]
    refine (mul_le_mul' (Valuation.map_sub _ _ _) le_rfl).trans ?_
    rcases le_total (absVal ((X * g).coeff i)) (absVal (a * g.coeff i)) with h | h
    · rw [max_eq_right h]
      exact h2
    · rw [max_eq_left h]
      exact h1

/-- **Polynomials barely move near a non-tight axis.** Let `x` be at a distance from `G^alg` that is not attained. For every non-zero `Q` over `G^alg` there is `x₀ ∈ G^alg` such that every `x₁ ∈ G^alg` with `|x - x₁| ≤ |x - x₀|` has `|Q(x) - Q(x₁)| < |Q(x)|`. -/
theorem exists_absVal_aeval_sub_lt [IsAlgClosed κ] {G : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    {Q : Polynomial (algHull G)} (hQ : Q ≠ 0) :
    ∃ x₀ ∈ algHull G, ∀ x₁ ∈ algHull G, absVal (x - x₁) ≤ absVal (x - x₀) →
      absVal (aeval x Q - aeval x₁ Q) < absVal (aeval x Q) := by
  classical
  set QΩ := Q.map (algebraMap (algHull G) (HahnSeries ℝ κ)) with hQΩ
  have hQΩ0 : QΩ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (algHull G) _).injective).2 hQ
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := QΩ))
  have hroot : ∀ r ∈ QΩ.roots, r ∈ algHull G := fun r hr => mem_algHull_of_isAlgebraic
    ⟨Q, hQ, by rw [aeval_def, ← eval_map, ← hQΩ]; exact (mem_roots hQΩ0).1 hr⟩
  have hev : ∀ z, aeval z Q = QΩ.leadingCoeff * (QΩ.roots.map fun r => z - r).prod := by
    intro z
    have h := congrArg (eval z) hsplit
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h
    rw [aeval_def, ← eval_map, ← hQΩ, ← h]
    simp
  have hfar : ∀ r ∈ QΩ.roots, distance (algHull G) x < absVal (x - r) := fun r hr => hna r (hroot r hr)
  obtain ⟨x₀, hx₀, hx₀r⟩ : ∃ x₀ ∈ algHull G, ∀ r ∈ QΩ.roots, absVal (x - x₀) < absVal (x - r) := by
    rcases QΩ.roots.toFinset.eq_empty_or_nonempty with h | h
    · refine ⟨0, zero_mem (algHull G), fun r hr => ?_⟩
      have hr' : r ∈ QΩ.roots.toFinset := Multiset.mem_toFinset.2 hr
      rw [h] at hr'
      exact absurd hr' (Finset.notMem_empty r)
    · obtain ⟨r₀, hr₀, hmin⟩ := Finset.exists_min_image _ (fun r => absVal (x - r)) h
      obtain ⟨c, hc, hcx⟩ := exists_lt_of_distance_lt (hfar r₀ (Multiset.mem_toFinset.1 hr₀))
      exact ⟨c, hc, fun r hr => hcx.trans_le (hmin r (Multiset.mem_toFinset.2 hr))⟩
  refine ⟨x₀, hx₀, fun x₁ _ hle => ?_⟩
  have key : ∀ m : Multiset (HahnSeries ℝ κ), (∀ r ∈ m, absVal (x - x₁) < absVal (x - r)) →
      absVal ((m.map fun r => x - r).prod - (m.map fun r => x₁ - r).prod) <
        absVal (m.map fun r => x - r).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons r m ih =>
      intro hm
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hr := hm r (Multiset.mem_cons_self r m)
      have ih' := ih fun r' hr' => hm r' (Multiset.mem_cons_of_mem hr')
      set B := (m.map fun r => x - r).prod
      set B' := (m.map fun r => x₁ - r).prod
      have hB : 0 < absVal B := lt_of_le_of_lt zero_le ih'
      have hB' : absVal B' = absVal B := by
        have e : B' = B - (B - B') := by ring
        rw [e, absVal.map_sub_eq_of_lt_left ih']
      have e : (x - r) * B - (x₁ - r) * B' = (x - r) * (B - B') + (x - x₁) * B' := by ring
      rw [e, map_mul absVal (x - r) B]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]
        exact mul_lt_mul_of_pos_left ih' (lt_of_le_of_lt zero_le hr)
      · rw [map_mul, hB']
        exact mul_lt_mul_of_pos_right hr hB
  rw [hev x, hev x₁, ← mul_sub, map_mul, map_mul]
  exact mul_lt_mul_of_pos_left (key _ fun r hr => hle.trans_lt (hx₀r r hr))
    (absVal.pos_iff.2 (leadingCoeff_ne_zero.2 hQΩ0))

/-- **`G^alg(x)` is immediate over `G^alg`.** If the distance of `x` from `G^alg` is not attained, every non-zero `y ∈ G^alg(x)` has some `c ∈ G^alg` with `|y - c| < |y|`. -/
theorem exists_absVal_sub_lt_of_mem_adjoinOne [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    {y : HahnSeries ℝ κ} (hy : y ∈ adjoinOne (algHull G) x) (hy0 : y ≠ 0) :
    ∃ c ∈ algHull G, absVal (y - c) < absVal y := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_div_of_mem_adjoinOne hy
  have hp : aeval x P ≠ 0 := fun h => hy0 (by rw [h, zero_div])
  have hq : aeval x Q ≠ 0 := fun h => hy0 (by rw [h, div_zero])
  obtain ⟨xP, hxP, hP'⟩ := exists_absVal_aeval_sub_lt (Q := P) hna fun h => hp (by rw [h, map_zero])
  obtain ⟨xQ, hxQ, hQ'⟩ := exists_absVal_aeval_sub_lt (Q := Q) hna fun h => hq (by rw [h, map_zero])
  obtain ⟨x₁, hx₁, h1P, h1Q⟩ : ∃ x₁ ∈ algHull G,
      absVal (x - x₁) ≤ absVal (x - xP) ∧ absVal (x - x₁) ≤ absVal (x - xQ) := by
    rcases le_total (absVal (x - xP)) (absVal (x - xQ)) with h | h
    · exact ⟨xP, hxP, le_rfl, h⟩
    · exact ⟨xQ, hxQ, h, le_rfl⟩
  have lp := hP' x₁ hx₁ h1P
  have lq := hQ' x₁ hx₁ h1Q
  have hmem : ∀ R : Polynomial (algHull G), aeval x₁ R ∈ algHull G := fun R => by
    rw [show x₁ = algebraMap (algHull G) (HahnSeries ℝ κ) ⟨x₁, hx₁⟩ from rfl,
      aeval_algebraMap_apply]
    exact (aeval (⟨x₁, hx₁⟩ : algHull G) R).2
  set p := aeval x P
  set p' := aeval x₁ P
  set q := aeval x Q
  set q' := aeval x₁ Q
  have hq'q : absVal q' = absVal q := by
    have e : q' = q - (q - q') := by ring
    rw [e, absVal.map_sub_eq_of_lt_left lq]
  have hq0 : 0 < absVal q := absVal.pos_iff.2 hq
  have hq'0 : q' ≠ 0 := fun h => hq ((Valuation.zero_iff absVal).1 (by rw [← hq'q, h, map_zero]))
  refine ⟨p' / q', div_mem (hmem P) (hmem Q), ?_⟩
  have e : p * q' - q * p' = p * (q' - q) + (p - p') * q := by ring
  rw [div_sub_div _ _ hq hq'0, e, map_div₀, map_div₀, map_mul, hq'q,
    div_lt_div_iff₀ (mul_pos hq0 hq0) hq0]
  have hnum : absVal (p * (q' - q) + (p - p') * q) < absVal p * absVal q := by
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left (by rwa [Valuation.map_sub_swap])
        (absVal.pos_iff.2 hp)
    · rw [map_mul]
      exact mul_lt_mul_of_pos_right lp hq0
  calc absVal (p * (q' - q) + (p - p') * q) * absVal q < absVal p * absVal q * absVal q :=
        mul_lt_mul_of_pos_right hnum hq0
    _ = absVal p * (absVal q * absVal q) := mul_assoc _ _ _

/-- **Algebraic elements over an immediate subfield.** Let every non-zero element of `K` be approximated from `G^alg` strictly better than its absolute value. Then so is every non-zero `z` algebraic over `K`. -/
theorem exists_absVal_sub_lt_of_isAlgebraic_of_immediate [IsAlgClosed κ]
    {G K : IntermediateField k (HahnSeries ℝ κ)}
    (hK : ∀ y ∈ K, y ≠ 0 → ∃ c ∈ algHull G, absVal (y - c) < absVal y)
    {z : HahnSeries ℝ κ} (hz : IsAlgebraic K z) (hz0 : z ≠ 0) :
    ∃ c ∈ algHull G, absVal (z - c) < absVal z := by
  classical
  obtain ⟨F, hF0, hFz⟩ := hz
  have hc : ∀ i, ∃ c : algHull G, (F.coeff i = 0 → c = 0) ∧ (F.coeff i ≠ 0 →
      absVal ((F.coeff i : HahnSeries ℝ κ) - (c : HahnSeries ℝ κ)) <
        absVal (F.coeff i : HahnSeries ℝ κ)) := by
    intro i
    by_cases h : F.coeff i = 0
    · exact ⟨0, fun _ => rfl, fun h' => absurd h h'⟩
    · obtain ⟨c, hcG, hlt⟩ := hK _ (F.coeff i).2 fun h0 => h (by exact_mod_cast h0)
      exact ⟨⟨c, hcG⟩, fun h' => absurd h' h, fun _ => hlt⟩
  choose c hc0 hc1 using hc
  have habs : ∀ i, absVal (c i : HahnSeries ℝ κ) = absVal (F.coeff i : HahnSeries ℝ κ) := by
    intro i
    by_cases ha : F.coeff i = 0
    · simp [hc0 i ha, ha]
    · have e : (c i : HahnSeries ℝ κ) =
          F.coeff i - ((F.coeff i : HahnSeries ℝ κ) - (c i : HahnSeries ℝ κ)) := by ring
      rw [e, absVal.map_sub_eq_of_lt_left (hc1 i ha)]
  have hlead : (F.coeff F.natDegree : HahnSeries ℝ κ) ≠ 0 := by
    have h : F.coeff F.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hF0
    exact fun h0 => h (by exact_mod_cast h0)
  have hz0' : 0 < absVal z := absVal.pos_iff.2 hz0
  set Gp : Polynomial (algHull G) :=
    ∑ i ∈ Finset.range (F.natDegree + 1), monomial i (c i) with hGpdef
  have hGc : ∀ i, Gp.coeff i = c i := by
    intro i
    simp only [Gp, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (hc0 i (coeff_eq_zero_of_natDegree_lt (by omega))).symm
  have hGp : Gp ≠ 0 := by
    intro h
    apply hlead
    rw [← absVal.zero_iff, ← habs, ← hGc, h, coeff_zero]
    simp
  obtain ⟨i₀, hi₀, hmax⟩ := (Finset.range (F.natDegree + 1)).exists_max_image
    (fun i => absVal (F.coeff i : HahnSeries ℝ κ) * absVal z ^ i) ⟨0, by simp⟩
  have hm0 : 0 < absVal (F.coeff i₀ : HahnSeries ℝ κ) * absVal z ^ i₀ :=
    lt_of_lt_of_le (mul_pos (absVal.pos_iff.2 hlead) (pow_pos hz0' _)) (hmax _ (by simp))
  have hGz : aeval z Gp = ∑ i ∈ Finset.range (F.natDegree + 1),
      ((c i : HahnSeries ℝ κ) - (F.coeff i : HahnSeries ℝ κ)) * z ^ i := by
    have hF : ∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i : HahnSeries ℝ κ) * z ^ i = 0 := by
      rw [aeval_eq_sum_range] at hFz
      simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hFz
    simp only [Gp, map_sum, aeval_monomial, IntermediateField.algebraMap_apply, sub_mul,
      Finset.sum_sub_distrib, hF, sub_zero]
  have hlt : absVal (aeval z Gp) < absVal (F.coeff i₀ : HahnSeries ℝ κ) * absVal z ^ i₀ := by
    rw [hGz]
    refine absVal.map_sum_lt hm0.ne' fun i hi => ?_
    rw [map_mul, map_pow]
    by_cases ha : F.coeff i = 0
    · simpa [hc0 i ha, ha] using hm0
    · calc absVal ((c i : HahnSeries ℝ κ) - (F.coeff i : HahnSeries ℝ κ)) * absVal z ^ i <
            absVal (F.coeff i : HahnSeries ℝ κ) * absVal z ^ i :=
          mul_lt_mul_of_pos_right (by rw [Valuation.map_sub_swap]; exact hc1 i ha)
            (pow_pos hz0' i)
        _ ≤ _ := hmax i hi
  set GΩ := Gp.map (algebraMap (algHull G) (HahnSeries ℝ κ)) with hGΩ
  have hGΩ0 : GΩ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (algHull G) _).injective).2 hGp
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := GΩ))
  have hroot : ∀ r ∈ GΩ.roots, r ∈ algHull G := fun r hr => mem_algHull_of_isAlgebraic
    ⟨Gp, hGp, by rw [aeval_def, ← eval_map, ← hGΩ]; exact (mem_roots hGΩ0).1 hr⟩
  have hev : aeval z Gp = GΩ.leadingCoeff * (GΩ.roots.map fun r => z - r).prod := by
    have h := congrArg (eval z) hsplit
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h
    rw [aeval_def, ← eval_map, ← hGΩ, ← h]
    simp
  by_contra hcon
  push Not at hcon
  have hle : ∀ m : Multiset (HahnSeries ℝ κ), (∀ r ∈ m, absVal z ≤ absVal (z - r)) →
      (m.map fun r => max (absVal z) (absVal r)).prod ≤ (m.map fun r => absVal (z - r)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons r m ih =>
      intro hm
      simp only [Multiset.map_cons, Multiset.prod_cons]
      refine mul_le_mul' ?_ (ih fun r' hr' => hm r' (Multiset.mem_cons_of_mem hr'))
      have h := hm r (Multiset.mem_cons_self r m)
      refine max_le h ?_
      calc absVal r = absVal (z - (z - r)) := by rw [sub_sub_cancel]
        _ ≤ max (absVal z) (absVal (z - r)) := Valuation.map_sub _ _ _
        _ ≤ absVal (z - r) := max_le h le_rfl
  have hcoef : (c i₀ : HahnSeries ℝ κ) =
      GΩ.leadingCoeff * (GΩ.roots.map fun a => X - C a).prod.coeff i₀ := by
    have h1 : GΩ.coeff i₀ = c i₀ := by
      rw [hGΩ, coeff_map, hGc, IntermediateField.algebraMap_apply]
    rw [← h1]
    conv_lhs => rw [← hsplit]
    rw [coeff_C_mul]
  refine lt_irrefl (absVal (F.coeff i₀ : HahnSeries ℝ κ) * absVal z ^ i₀) ?_
  calc absVal (F.coeff i₀ : HahnSeries ℝ κ) * absVal z ^ i₀
      = absVal GΩ.leadingCoeff *
          (absVal ((GΩ.roots.map fun a => X - C a).prod.coeff i₀) * absVal z ^ i₀) := by
        rw [← habs, hcoef, map_mul, mul_assoc]
    _ ≤ absVal GΩ.leadingCoeff * (GΩ.roots.map fun r => max (absVal z) (absVal r)).prod :=
        mul_le_mul' le_rfl (absVal_coeff_prod_X_sub_C_mul_pow_le _ _ _)
    _ ≤ absVal GΩ.leadingCoeff * (GΩ.roots.map fun r => absVal (z - r)).prod :=
        mul_le_mul' le_rfl (hle _ fun r hr => hcon r (hroot r hr))
    _ = absVal (aeval z Gp) := by
        rw [hev]
        simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def]
    _ < _ := hlt

/-- **`G^alg(x)^alg` is immediate over `G^alg`.** If the distance of `x` from `G^alg` is not attained, every non-zero `z` algebraic over `G^alg(x)` has some `c ∈ G^alg` with `|z - c| < |z|`. -/
theorem exists_absVal_sub_lt_of_isAlgebraic_adjoinOne [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    {z : HahnSeries ℝ κ} (hz : IsAlgebraic (adjoinOne (algHull G) x) z) (hz0 : z ≠ 0) :
    ∃ c ∈ algHull G, absVal (z - c) < absVal z :=
  exists_absVal_sub_lt_of_isAlgebraic_of_immediate (fun _ hy hy0 =>
    exists_absVal_sub_lt_of_mem_adjoinOne hna hy hy0) hz hz0

end Singularity.Charts
