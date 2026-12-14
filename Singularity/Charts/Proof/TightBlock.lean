/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Taylor
import Singularity.Charts.Proof.ColumnRank

/-!
# The block lemma: edges from a non-tight axis into a tight one are strict

Item BL of the tight block of Lemma AB in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `G` be a subfield of `Ω` and `x` an axis whose distance `ρ = dist(x, G^alg)` is not attained in `G^alg`. A letter `W` moves an element `w ∈ G^alg` by `W(w) - w = P(x)`, with `P` a polynomial over `G^alg`. If `b` is a centre of `w` whose image `W(b)` is closer to `G^alg` than `|w - b|`, then every Hasse derivative of order `j ≥ 1` of `P`, at a point `x₁ ∈ G^alg` close to `x`, satisfies `|P^{[j]}(x₁)| ρ^j < |w - b|`. For a tight witness `b` of `w` this says that every edge `x → w` of the expansion of `W(w) - w` in powers of `x - x₁` is strictly below the separation radius `ρ_w = |w - b|`.

## Main results

* `Charts.absVal_coeff_prod_X_add_C_mul_pow`: if `μ < |a|` for every `a` in a multiset `s`, then the coefficient of `X^j` in `∏ (X + a)` times `μ^j` is at most `∏ |a|`, and strictly less for `j ≥ 1`.
* `Charts.exists_absVal_hasseDeriv_mul_lt`: the root bound. For `Q ≠ 0` over `G^alg` and `x₁ ∈ G^alg` close enough to `x`, `|Q^{[j]}(x₁)| ρ^j < |Q(x)|` for `j ≥ 1`. This is the strict Hasse derivative form of Lemma 17.1.4 (`Monomialization.distance_mul_absVal_aeval_derivative_le`).
* `Charts.absVal_hasseDeriv_mul_lt_of_tight_target`: the block lemma.
* `Charts.map_mem_algHull_of_forall`: if `W` maps `E` into `G^alg`, it maps `E^alg` into `G^alg`. With `W(α) E ⊆ E(α)^{h,perf}` (the stability of `E`) this gives the hypothesis on `W(b)` of the block lemma, with distance `0`, for every witness `b ∈ E^alg`.

## The proofs

For the root bound, factor `Q = c ∏ (X - r_i)` over `Ω`. Each root is algebraic over `G^alg`, so it lies in `G^alg` and `|x - r_i| > ρ`. Since `ρ` is an infimum, some `x₀ ∈ G^alg` is closer to `x` than every root, and then `|x₁ - r_i| = |x - r_i|` for every `x₁` with `|x - x₁| ≤ |x - x₀|`. The Taylor expansion of `Q` at `x₁` is `c ∏ (X + (x₁ - r_i))`, whose coefficient of `X^j` is `Q^{[j]}(x₁)`, and the coefficient bound applies with `μ = ρ`. The right side is `|c| ∏ |x₁ - r_i| = |c| ∏ |x - r_i| = |Q(x)|`.

For the block lemma, pick `b' ∈ G^alg` with `|W(b) - b'| < |w - b|` and put `Q = P + (w - b')`. Then `Q(x) = W(w - b) + (W(b) - b')`, so `|Q(x)| = |w - b|` since `W` is isometric, and `Q^{[j]} = P^{[j]}` for `j ≥ 1`.

## The choices

The block lemma asks only that `W(b)` be within `|w - b|` of `G^alg`, not that `W` fix `b`: letters need not fix `E` pointwise. A witness `b` that lies only in the completion of `E^alg` also qualifies, since then `W(b)` is a limit of elements of `G^alg`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The coefficient bound.** If `μ < |a|` for every `a` in the multiset `s`, then `∏ |a| > 0`, and the coefficient of `X^j` in `∏ (X + a)` times `μ^j` is at most `∏ |a|`, strictly less for `j ≥ 1`. -/
theorem absVal_coeff_prod_X_add_C_mul_pow (s : Multiset (HahnSeries ℝ κ)) {μ : ℝ≥0}
    (hs : ∀ a ∈ s, μ < absVal a) :
    0 < (s.map fun a => absVal a).prod ∧ ∀ j,
      absVal ((s.map fun a => X + C a).prod.coeff j) * μ ^ j ≤ (s.map fun a => absVal a).prod ∧
      (0 < j → absVal ((s.map fun a => X + C a).prod.coeff j) * μ ^ j <
        (s.map fun a => absVal a).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun j => ?_⟩
    rcases j with _ | j
    · simp
    · simp [coeff_one]
  | cons a s ih =>
    have ha : μ < absVal a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨hP, hj⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    set P := (s.map fun a => absVal a).prod
    set g := (s.map fun a => X + C a).prod
    have ha0 : 0 < absVal a := lt_of_le_of_lt zero_le ha
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have key : ∀ n, absVal (((X + C a) * g).coeff (n + 1)) * μ ^ (n + 1) < absVal a * P := by
      intro n
      have hc : ((X + C a) * g).coeff (n + 1) = g.coeff n + a * g.coeff (n + 1) := by
        rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
      rw [hc]
      refine lt_of_le_of_lt (mul_le_mul_left (Valuation.map_add _ _ _) _) ?_
      rcases le_total (absVal (g.coeff n)) (absVal (a * g.coeff (n + 1))) with h | h
      · rw [max_eq_right h, map_mul, mul_assoc]
        exact mul_lt_mul_of_pos_left ((hj (n + 1)).2 n.succ_pos) ha0
      · rw [max_eq_left h, pow_succ, ← mul_assoc]
        calc absVal (g.coeff n) * μ ^ n * μ ≤ P * μ := mul_le_mul_left (hj n).1 _
          _ < P * absVal a := mul_lt_mul_of_pos_left ha hP
          _ = absVal a * P := mul_comm _ _
    refine ⟨mul_pos ha0 hP, fun j => ?_⟩
    rcases j with _ | n
    · refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
      rw [pow_zero, mul_one, add_mul, coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul, map_mul]
      exact mul_le_mul_right (by simpa using (hj 0).1) _
    · exact ⟨(key n).le, fun _ => key n⟩

/-- **The root bound**, the strict Hasse derivative form of Lemma 17.1.4. Let `x` be at a distance `ρ` from `G^alg` that is not attained. For every non-zero polynomial `Q` over `G^alg` there is `x₀ ∈ G^alg` such that every `x₁ ∈ G^alg` with `|x - x₁| ≤ |x - x₀|` has `|Q^{[j]}(x₁)| ρ^j < |Q(x)|` for every `j ≥ 1`. -/
theorem exists_absVal_hasseDeriv_mul_lt [IsAlgClosed κ] {G : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    {Q : Polynomial (algHull G)} (hQ : Q ≠ 0) :
    ∃ x₀ ∈ algHull G, ∀ x₁ ∈ algHull G, absVal (x - x₁) ≤ absVal (x - x₀) → ∀ j, 0 < j →
      absVal (aeval x₁ (hasseDeriv j Q)) * distance (algHull G) x ^ j < absVal (aeval x Q) := by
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
  refine ⟨x₀, hx₀, fun x₁ hx₁ hle j hj => ?_⟩
  have hx₁r : ∀ r ∈ QΩ.roots, absVal (x₁ - r) = absVal (x - r) := by
    intro r hr
    have e : x₁ - r = (x - r) - (x - x₁) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left]
    exact hle.trans_lt (hx₀r r hr)
  set s := QΩ.roots.map fun r => x₁ - r
  have hs : ∀ a ∈ s, distance (algHull G) x < absVal a := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
    rw [hx₁r r hr]
    exact hfar r hr
  have hlin : ∀ r : HahnSeries ℝ κ, taylor x₁ (X - C r) = X + C (x₁ - r) := fun r => by
    rw [map_sub, taylor_X, taylor_C, C_sub]
    ring
  have hprod : ∀ m : Multiset (Polynomial (HahnSeries ℝ κ)),
      taylor x₁ m.prod = (m.map (taylor x₁)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons p m ih => rw [Multiset.prod_cons, taylor_mul, ih, Multiset.map_cons, Multiset.prod_cons]
  have htaylor : taylor x₁ QΩ = C QΩ.leadingCoeff * (s.map fun a => X + C a).prod := by
    conv_lhs => rw [← hsplit]
    rw [taylor_mul, taylor_C, hprod]
    simp only [s, Multiset.map_map]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => hlin r)
  have hcoeff : aeval x₁ (hasseDeriv j Q) =
      QΩ.leadingCoeff * (s.map fun a => X + C a).prod.coeff j := by
    rw [aeval_def, ← eval_map, ← hasseDeriv_map, ← hQΩ, ← taylor_coeff, htaylor, coeff_C_mul]
  have hval : absVal (aeval x Q) = absVal QΩ.leadingCoeff * (s.map fun a => absVal a).prod := by
    rw [hev, map_mul, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => (hx₁r r hr).symm)
  have hlc : 0 < absVal QΩ.leadingCoeff :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 (leadingCoeff_ne_zero.2 hQΩ0))
  rw [hcoeff, hval, map_mul, mul_assoc]
  exact mul_lt_mul_of_pos_left (((absVal_coeff_prod_X_add_C_mul_pow s hs).2 j).2 hj) hlc

/-- **The block lemma.** Let `x` be at a distance `ρ` from `G^alg` that is not attained, `w ∈ G^alg`, `b ≠ w`, and `W` an isometric automorphism of `Ω` with `W(b)` closer to `G^alg` than `|w - b|`. If `W(w) - w = P(x)` with `P` over `G^alg`, then for `x₁ ∈ G^alg` close enough to `x`, `|P^{[j]}(x₁)| ρ^j < |w - b|` for every `j ≥ 1`. -/
theorem absVal_hasseDeriv_mul_lt_of_tight_target [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {x w b : HahnSeries ℝ κ}
    (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    (hw : w ∈ algHull G) (hwb : w ≠ b) {W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hW : IsIsometric W) (hWb : distance (algHull G) (W b) < absVal (w - b))
    {P : Polynomial (algHull G)} (hP : W w - w = aeval x P) :
    ∃ x₀ ∈ algHull G, ∀ x₁ ∈ algHull G, absVal (x - x₁) ≤ absVal (x - x₀) → ∀ j, 0 < j →
      absVal (aeval x₁ (hasseDeriv j P)) * distance (algHull G) x ^ j < absVal (w - b) := by
  obtain ⟨b', hb', hWb'⟩ := exists_lt_of_distance_lt hWb
  set c : algHull G := ⟨w - b', sub_mem hw hb'⟩
  have hQx : aeval x (P + C c) = W (w - b) + (W b - b') := by
    rw [map_add, aeval_C, ← hP, map_sub, IntermediateField.algebraMap_apply]
    change W w - w + (w - b') = W w - W b + (W b - b')
    ring
  have hQabs : absVal (aeval x (P + C c)) = absVal (w - b) := by
    rw [hQx, Valuation.map_add_eq_of_lt_left, hW]
    rw [hW]
    exact hWb'
  have hwb0 : 0 < absVal (w - b) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 (sub_ne_zero.2 hwb))
  have hQ0 : P + C c ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hQabs
    exact hwb0.ne' hQabs.symm
  obtain ⟨x₀, hx₀, h⟩ := exists_absVal_hasseDeriv_mul_lt hna hQ0
  refine ⟨x₀, hx₀, fun x₁ hx₁ hle j hj => ?_⟩
  have h0 : hasseDeriv j (C c : Polynomial (algHull G)) = 0 := hasseDeriv_C j c hj
  have := h x₁ hx₁ hle j hj
  rwa [map_add, h0, add_zero, hQabs] at this

/-- **The witness condition.** If `W` maps the subfield `E` into `G^alg`, it maps `E^alg` into `G^alg`. -/
theorem map_mem_algHull_of_forall {E G : IntermediateField k (HahnSeries ℝ κ)}
    {W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hW : ∀ f ∈ E, W f ∈ algHull G)
    {b : HahnSeries ℝ κ} (hb : b ∈ algHull E) : W b ∈ algHull G := by
  obtain ⟨p, hp0, hpb⟩ := mem_algHull.1 hb
  set φ : E →+* algHull G :=
    ((W : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (algebraMap E (HahnSeries ℝ κ))).codRestrict
      (algHull G) fun f => hW f f.2
  have hφ : (algebraMap (algHull G) (HahnSeries ℝ κ)).comp φ =
      (W : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (algebraMap E (HahnSeries ℝ κ)) := by
    ext f
    rfl
  refine mem_algHull_of_isAlgebraic ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map, hφ, show W b = (W : HahnSeries ℝ κ →+* HahnSeries ℝ κ) b from rfl,
    ← hom_eval₂, ← aeval_def, hpb, map_zero]

end Singularity.Charts
