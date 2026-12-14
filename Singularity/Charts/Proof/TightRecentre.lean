/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightBlock

/-!
# Re-centring a tight axis at its witness

Item R1(a) and the polynomial case of item R2 of the discharge of the witness hypothesis (H0) in the tight block of Lemma AB, in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let `w` be a tight axis over `G`: some `b ∈ G^alg` is a closest point of `G^alg` to `w`. Replace `w` by `w' = Π(w)`, for a polynomial `Π` over `G^alg` with `Π(b) = 0`, such as the key polynomial of `b`. Then `0` is a closest point of `G^alg` to `w'`, so the witness of `w'` lies in every algebraic hull and (H0) holds for `w'`. The block lemma then applies to `w'` with the witness `0`, whose image under every letter is `0`.

## Main results

* `Charts.absVal_aeval_le_of_isClosest`: if `b ∈ G^alg` is a closest point of `G^alg` to `w`, then `|Q(b)| ≤ |Q(w)|` for every polynomial `Q` over `G^alg`.
* `Charts.absVal_aeval_sub_eq_max_of_isClosest`: R1(a). If moreover `Π(b) = 0`, then `|Π(w) - c| = max(|c|, |Π(w)|)` for every `c ∈ G^alg`.
* `Charts.absVal_aeval_le_absVal_aeval_sub`: so `0` is a closest point of `G^alg` to `Π(w)`.
* `Charts.absVal_hasseDeriv_mul_lt_of_witness_zero`: R2 in the polynomial case, the block lemma for a tight axis with witness `0`.

## The proofs

Factor `Q = c ∏ (X - r_i)` over `Ω`. Each root lies in `G^alg`, and `|b - r_i| ≤ max(|b - w|, |w - r_i|) = |w - r_i|` since `b` is closest. Taking products gives `|Q(b)| ≤ |Q(w)|`. Applied to `Π - c` this gives `|c| ≤ |Π(w) - c|`, and then `|Π(w)| ≤ max(|Π(w) - c|, |c|) ≤ |Π(w) - c|`. For R2, `W(0) = 0` lies in `G^alg`, at distance `0`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **A closest point does not increase polynomials.** If `b` is at least as close to `w` as every point of `G^alg`, then `|Q(b)| ≤ |Q(w)|` for every polynomial `Q` over `G^alg`. -/
theorem absVal_aeval_le_of_isClosest [IsAlgClosed κ] {G : IntermediateField k (HahnSeries ℝ κ)}
    {w b : HahnSeries ℝ κ}
    (hwb : ∀ c ∈ algHull G, absVal (w - b) ≤ absVal (w - c)) (Q : Polynomial (algHull G)) :
    absVal (aeval b Q) ≤ absVal (aeval w Q) := by
  classical
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  set QΩ := Q.map (algebraMap (algHull G) (HahnSeries ℝ κ)) with hQΩ
  have hQΩ0 : QΩ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (algHull G) _).injective).2 hQ
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := QΩ))
  have hroot : ∀ r ∈ QΩ.roots, r ∈ algHull G := fun r hr => mem_algHull_of_isAlgebraic
    ⟨Q, hQ, by rw [aeval_def, ← eval_map, ← hQΩ]; exact (mem_roots hQΩ0).1 hr⟩
  have hev0 : ∀ z, aeval z Q = QΩ.leadingCoeff * (QΩ.roots.map fun r => z - r).prod := by
    intro z
    have h := congrArg (eval z) hsplit
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h
    rw [aeval_def, ← eval_map, ← hQΩ, ← h]
    simp
  have hev : ∀ z, absVal (aeval z Q) =
      absVal QΩ.leadingCoeff * (QΩ.roots.map fun r => absVal (z - r)).prod := by
    intro z
    rw [hev0]
    simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def]
  have hle : ∀ m : Multiset (HahnSeries ℝ κ), (∀ r ∈ m, r ∈ algHull G) →
      (m.map fun r => absVal (b - r)).prod ≤ (m.map fun r => absVal (w - r)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      intro hm
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha : absVal (b - a) ≤ absVal (w - a) := by
        have e : b - a = (w - a) - (w - b) := by ring
        rw [e]
        exact (Valuation.map_sub _ _ _).trans
          (max_le le_rfl (hwb a (hm a (Multiset.mem_cons_self a m))))
      exact mul_le_mul' ha (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr))
  rw [hev, hev]
  exact mul_le_mul' le_rfl (hle _ hroot)

/-- **R1(a), re-centring at a witness.** If `b ∈ G^alg` is a closest point of `G^alg` to `w` and `Π(b) = 0`, then `|Π(w) - c| = max(|c|, |Π(w)|)` for every `c ∈ G^alg`. -/
theorem absVal_aeval_sub_eq_max_of_isClosest [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {w b : HahnSeries ℝ κ}
    (hwb : ∀ c ∈ algHull G, absVal (w - b) ≤ absVal (w - c)) {q : Polynomial (algHull G)}
    (hq : aeval b q = 0) {c : HahnSeries ℝ κ} (hc : c ∈ algHull G) :
    absVal (aeval w q - c) = max (absVal c) (absVal (aeval w q)) := by
  have h0 : aeval b (q - C ⟨c, hc⟩) = -c := by
    rw [map_sub, aeval_C, hq, zero_sub, IntermediateField.algebraMap_apply]
  have h1 : aeval w (q - C ⟨c, hc⟩) = aeval w q - c := by
    rw [map_sub, aeval_C, IntermediateField.algebraMap_apply]
  have h := absVal_aeval_le_of_isClosest hwb (q - C ⟨c, hc⟩)
  rw [h0, h1, Valuation.map_neg] at h
  refine le_antisymm ((Valuation.map_sub _ _ _).trans (max_comm _ _).le) (max_le h ?_)
  calc absVal (aeval w q) = absVal ((aeval w q - c) + c) := by rw [sub_add_cancel]
    _ ≤ max (absVal (aeval w q - c)) (absVal c) := Valuation.map_add _ _ _
    _ = absVal (aeval w q - c) := max_eq_left h

/-- **The re-centred axis has witness `0`.** Under the hypotheses of R1(a), `0` is a closest point of `G^alg` to `Π(w)`. -/
theorem absVal_aeval_le_absVal_aeval_sub [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {w b : HahnSeries ℝ κ}
    (hwb : ∀ c ∈ algHull G, absVal (w - b) ≤ absVal (w - c)) {q : Polynomial (algHull G)}
    (hq : aeval b q = 0) {c : HahnSeries ℝ κ} (hc : c ∈ algHull G) :
    absVal (aeval w q - 0) ≤ absVal (aeval w q - c) := by
  rw [sub_zero, absVal_aeval_sub_eq_max_of_isClosest hwb hq hc]
  exact le_max_right _ _

/-- **R2, the polynomial case.** The block lemma for an element `w ∈ G^alg` with witness `0`: if `x` is at an unattained distance `ρ` from `G^alg`, `w ≠ 0`, `W` is isometric and `W(w) - w = P(x)` with `P` over `G^alg`, then `|P^{[j]}(x₁)| ρ^j < |w|` for every `j ≥ 1` and every `x₁ ∈ G^alg` close enough to `x`. -/
theorem absVal_hasseDeriv_mul_lt_of_witness_zero [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {x w : HahnSeries ℝ κ}
    (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    (hw : w ∈ algHull G) (hw0 : w ≠ 0) {W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hW : IsIsometric W) {P : Polynomial (algHull G)} (hP : W w - w = aeval x P) :
    ∃ x₀ ∈ algHull G, ∀ x₁ ∈ algHull G, absVal (x - x₁) ≤ absVal (x - x₀) → ∀ j, 0 < j →
      absVal (aeval x₁ (hasseDeriv j P)) * distance (algHull G) x ^ j < absVal w := by
  have hWb : distance (algHull G) (W 0) < absVal (w - 0) := by
    rw [map_zero, distance_eq_zero_of_mem (zero_mem _), sub_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hw0)
  simpa only [sub_zero] using
    absVal_hasseDeriv_mul_lt_of_tight_target hna hw (b := 0) hw0 hW hWb hP

end Singularity.Charts
