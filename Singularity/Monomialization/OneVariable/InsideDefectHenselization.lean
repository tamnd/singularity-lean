/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.InsideDefectExchangePoint

/-!
# The new potential of the dependent defect example for `p = 2`

Example 16.6.5 of Volume 10 of the handbook, the state `D^∞`, step 13, in the setting of `OneVariable/InsideDefectState.lean`, for `Ω` algebraically closed and `ν(χ) ≥ 2`.

* The zeros of `ψ' = Φ_u` are simple, so each is separable over every subfield `E` of `Ω` containing `U` (`isSeparable_root_defectExchangePoly`).
* Krasner's lemma. For a root `Y_0` of `Y^{p-1} = U^p`, the zero `τ` of `ψ'` with `ν(Y_0 - τ) = 3 - 1/p` of step 12 is closer to `Y_0` than to every other zero of `ψ'`, so `τ` lies in the henselization of `k(U, Y_0)` (`mem_henselizationIn_root_exchangePoint_defectExample`).
* For `p = 2` the exchange point is `w_0 = U^2 ∈ k(U)`, so the zero `τ_0` of step 10 lies in `k(U)^h` (`mem_henselizationIn_adjoin_defectExample`). The henselization lies in the closure, so some `c ∈ F` is closer to `τ_0` than `u` is, for every subfield `F` containing `U`, and `τ_0` is not in the disc `B_F(u)`. So `pot(F, u, ψ') = 0` (`pot_defectExchangePoly_eq_zero`), in particular for `l' = k(w, U)` (`pot_adjoin_defectExchangePoly_eq_zero`), and the first measure entry is `0` (`fst_measure_defectExchangePoly_eq_zero`).

## Main results

* `isSeparable_root_defectExchangePoly`: the zeros of `ψ'` are separable.
* `mem_henselizationIn_root_exchangePoint_defectExample`: the zero near `Y_0` lies in `k(U, Y_0)^h`.
* `mem_henselizationIn_adjoin_defectExample`: for `p = 2`, `τ_0 ∈ k(U)^h`.
* `pot_defectExchangePoly_eq_zero`, `pot_adjoin_defectExchangePoly_eq_zero` and `fst_measure_defectExchangePoly_eq_zero`: for `p = 2` the new potential is `0`.

## Choices

As in `OneVariable/InsideDefectState.lean`, the facts about `s` from Example 16.1.5 are hypotheses, and `ν(χ) ≥ 2` as in step 10. The membership `τ_0 ∈ k(U)^h` comes from Krasner's lemma (Proposition 14.1.4 (H4)) at the exchange point, and `pot = 0` from Proposition 13.3.2 (H1), `l^h` lies in the closure of `l`.

## What is not proved

For `p ≥ 3`, whether `pot(l', u, ψ')` is `0` or `1`, which the book leaves open (Exercise 16.8.15).
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP κ p] {u s χ U : HahnSeries ℝ κ}

omit [Fact p.Prime] [CharP κ p] in
private theorem map_defectExchangePoly_of_mem {E : IntermediateField k (HahnSeries ℝ κ)}
    (hUE : U ∈ E) : (defectExchangePoly (⟨U, hUE⟩ : E) p).map (algebraMap E (HahnSeries ℝ κ)) =
      defectExchangePoly U p := by
  simp [defectExchangePoly]

omit [CharP κ p] in
private theorem mem_roots_of_aeval_minpoly {E : IntermediateField k (HahnSeries ℝ κ)}
    (hUE : U ∈ E) (hU0 : U ≠ 0) {τ α : HahnSeries ℝ κ} (hτ : τ ∈ (defectExchangePoly U p).roots)
    (hα : aeval α (minpoly E τ) = 0) : α ∈ (defectExchangePoly U p).roots := by
  have hd : minpoly E τ ∣ defectExchangePoly (⟨U, hUE⟩ : E) p := minpoly.dvd E τ (by
    rw [aeval_def, eval₂_eq_eval_map, map_defectExchangePoly_of_mem hUE]
    exact (mem_roots (defectExchangePoly_ne_zero hU0)).1 hτ)
  obtain ⟨q, hq⟩ := hd
  rw [mem_roots (defectExchangePoly_ne_zero hU0), IsRoot.def, ← map_defectExchangePoly_of_mem hUE,
    eval_map, ← aeval_def, hq, map_mul, hα, zero_mul]

/-- Example 16.6.5 of Volume 10, step 13: for `U ≠ 0`, every zero of `ψ' = Φ_u` is separable over every subfield `E` of `Ω` containing `U`, since the zeros of `Φ_u` are simple. -/
theorem isSeparable_root_defectExchangePoly [IsAlgClosed (HahnSeries ℝ κ)]
    {E : IntermediateField k (HahnSeries ℝ κ)} (hUE : U ∈ E) (hU0 : U ≠ 0) {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ (defectExchangePoly U p).roots) : IsSeparable E τ := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hsep : (defectExchangePoly (⟨U, hUE⟩ : E) p).Separable := by
    rw [← separable_map (algebraMap E (HahnSeries ℝ κ)), map_defectExchangePoly_of_mem hUE]
    exact (nodup_roots_iff_of_splits (defectExchangePoly_ne_zero hU0)
      (IsAlgClosed.splits _)).1 (nodup_roots_defectExchangePoly hU0)
  refine hsep.of_dvd (minpoly.dvd E τ ?_)
  rw [aeval_def, eval₂_eq_eval_map, map_defectExchangePoly_of_mem hUE]
  exact (mem_roots (defectExchangePoly_ne_zero hU0)).1 hτ

/-- **Example 16.6.5 of Volume 10, step 13, Krasner's lemma at an exchange point.** For a root `Y_0` of `Y^{p-1} = U^p`, a zero `τ` of `ψ'` with `ν(Y_0 - τ) > 1`, that is the zero at value `3 - 1/p` from `Y_0` of step 12, lies in the henselization of `k(U, Y_0)`: every other zero `τ'` has `ν(Y_0 - τ') ≤ 1`, so `τ` is closer to `Y_0` than to its other conjugates. -/
theorem mem_henselizationIn_root_exchangePoint_defectExample [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hso : s.order = -(p : ℝ)⁻¹) (hU : U = u * (s + χ))
    (hχ : 0 < χ.order) {Y₀ : HahnSeries ℝ κ} (hY : Y₀ ^ (p - 1) = U ^ p) {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ (defectExchangePoly U p).roots) (hτY : absVal (Y₀ - τ) < absVal u) :
    τ ∈ henselizationIn (IntermediateField.adjoin k {U} ⊔ IntermediateField.adjoin k {Y₀}) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hupos : 0 < absVal u := (Valuation.pos_iff _).2 hu0
  have hu1 : absVal u < 1 :=
    absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)
  have hU1 : absVal U < 1 := absVal_lt_one_defectExample hu hso hU hχ
  have hUu := absVal_pow_eq_defectExample hu hso hU hχ
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.out.ne_zero] at hUu
    exact (pow_pos hupos _).ne' hUu.symm
  obtain ⟨τ₁, -, -, h2⟩ :=
    exists_root_absVal_sub_exchangePoint_defectExchangePoly absVal hUu hupos hu1 hY
  have hge : ∀ τ' ∈ (defectExchangePoly U p).roots, τ' ≠ τ₁ → absVal u ≤ absVal (Y₀ - τ') :=
    fun τ' hτ' hne => by
      rcases h2 τ' hτ' hne with h | h
      · exact h.ge
      · refine not_lt.1 fun hlt => ?_
        exact ((mul_le_of_le_one_left zero_le hU1.le).trans_lt (hlt.trans hu1)).ne h
  obtain rfl : τ = τ₁ := by
    by_contra hne
    exact (hge τ hτ hne).not_gt hτY
  have hUE : U ∈ IntermediateField.adjoin k {U} :=
    IntermediateField.subset_adjoin k _ (Set.mem_singleton U)
  refine mem_henselizationIn_of_absVal_sub_lt _ (isSeparable_root_defectExchangePoly hUE hU0 hτ)
    fun α' hα' hne => ?_
  have hlt : absVal (Y₀ - τ) < absVal (Y₀ - α') :=
    hτY.trans_le (hge α' (mem_roots_of_aeval_minpoly hUE hU0 hτ hα') hne)
  rw [show τ - α' = (Y₀ - α') + -(Y₀ - τ) by ring,
    absVal.map_add_eq_of_lt_left (by rwa [Valuation.map_neg])]
  exact hlt

/-- **Example 16.6.5 of Volume 10, step 13, for `p = 2`.** For `ν(χ) ≥ 2`, the zero `τ_0` of `ψ'` with `ν(u - τ_0) > 1` (step 10) lies in the henselization of `k(U)`: it is the zero near the exchange point `w_0`, and `w_0 = U^2 ∈ k(U)`. -/
theorem mem_henselizationIn_adjoin_defectExample [IsAlgClosed (HahnSeries ℝ κ)] (hp2 : p = 2)
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) {τ₀ : HahnSeries ℝ κ}
    (hτ₀ : τ₀ ∈ (defectExchangePoly U p).roots) (hτ₀u : absVal (u - τ₀) < absVal u) :
    τ₀ ∈ henselizationIn (IntermediateField.adjoin k {U}) := by
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hupos : 0 < absVal u := (Valuation.pos_iff _).2 hu0
  have hu1 : absVal u < 1 :=
    absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)
  have hχ0 : 0 < χ.order := by linarith
  have hU1 : absVal U < 1 := absVal_lt_one_defectExample hu hso hU hχ0
  obtain ⟨w₀, hw₀, -, -, τ₁, hτ₁, hτ₁u, hτ₁w⟩ := exists_exchangePoint_defectExample hu hs hso hU hχ
  obtain ⟨τ₂, -, -, h2⟩ := exists_root_absVal_sub_defectExample hu hs hso hU hχ
  have e0 : τ₀ = τ₂ := by
    by_contra hne
    exact (h2 τ₀ hτ₀ hne).not_gt hτ₀u
  have e1 : τ₁ = τ₂ := by
    by_contra hne
    refine (h2 τ₁ hτ₁ hne).not_gt ?_
    rw [hτ₁u]
    calc absVal u ^ 3 * absVal χ ≤ absVal u ^ 3 :=
          mul_le_of_le_one_right zero_le (absVal_lt_one_of_order_pos hχ0).le
      _ < absVal u := pow_lt_self_of_lt_one₀ hupos hu1 (by norm_num)
  rw [e0, ← e1]
  have hwτ : absVal (w₀ - τ₁) < absVal u := by
    rw [Valuation.map_sub_swap, hτ₁w, ← absVal_mul_sq_defectExample hu hso hU hχ0]
    calc absVal U * absVal u ^ 2 ≤ absVal u ^ 2 := mul_le_of_le_one_left zero_le hU1.le
      _ < absVal u := pow_lt_self_of_lt_one₀ hupos hu1 (by norm_num)
  have hmem := mem_henselizationIn_root_exchangePoint_defectExample (k := k) hu hso hU hχ0 hw₀ hτ₁
    hwτ
  subst hp2
  rw [eq_sq_defectExample hw₀] at hmem
  refine henselizationIn_mono (sup_le le_rfl ?_) hmem
  exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2
    (pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton U)) 2))

/-- **Example 16.6.5 of Volume 10, step 13, the new potential for `p = 2`.** For `ν(χ) ≥ 2` and every intermediate field `F` containing `U`, `pot(F, u, ψ') = 0`: the only candidate `τ_0` lies in `k(U)^h ⊆ F^h`, so some `c ∈ F` has `|τ_0 - c| < |u - τ_0|`, and then `|u - c| ≤ |u - τ_0|`. -/
theorem pot_defectExchangePoly_eq_zero [IsAlgClosed (HahnSeries ℝ κ)] (hp2 : p = 2)
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hUF : U ∈ F) : pot F u (defectExchangePoly (⟨U, hUF⟩ : F) p) = 0 := by
  classical
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hχ0 : χ ≠ 0 := by
    rintro rfl
    rw [order_zero] at hχ
    norm_num at hχ
  have hev := absVal_eval_defectExchangePoly hu hs hU hχ
  rw [pot, map_defectExchangePoly_of_mem hUF]
  refine Multiset.card_eq_zero.2 (Multiset.filter_eq_nil.2 fun z hz hdisc => ?_)
  have hzu : absVal (u - z) < absVal u := by
    have h := hdisc 0 (zero_mem F)
    rwa [sub_zero] at h
  have hzF : z ∈ henselizationIn F :=
    henselizationIn_mono (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hUF))
      (mem_henselizationIn_adjoin_defectExample hp2 hu hs hso hU hχ hz hzu)
  have hpos : 0 < absVal (u - z) := by
    refine (Valuation.pos_iff _).2 (sub_ne_zero.2 fun h => ?_)
    have hr := isRoot_of_mem_roots hz
    rw [← h, IsRoot.def] at hr
    rw [hr, map_zero] at hev
    exact (mul_pos (pow_pos ((Valuation.pos_iff _).2 hu0) _)
      ((Valuation.pos_iff _).2 hχ0)).ne' hev.symm
  obtain ⟨c, hc, hzc⟩ := exists_absVal_sub_lt_of_mem_henselizationIn hzF hpos
  have hle : absVal (u - c) ≤ absVal (u - z) := by
    rw [show u - c = (u - z) + (z - c) by ring]
    exact absVal.map_add_le le_rfl hzc.le
  exact lt_irrefl _ ((hdisc c hc).trans_le hle)

/-- **Example 16.6.5 of Volume 10, step 13, for `l' = k(w, U)` and `p = 2`.** For `ν(χ) ≥ 2`, `pot(l', u, ψ') = 0`. -/
theorem pot_adjoin_defectExchangePoly_eq_zero [CharP k p] [PerfectRing k p]
    [IsAlgClosed (HahnSeries ℝ κ)] (hp2 : p = 2)
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) :
    pot (IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (kuhlmannW k p), U}) u
      (defectExchangePoly (⟨U, IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ rfl)⟩ :
          IntermediateField.adjoin k {mapCoeff (algebraMap k κ) (kuhlmannW k p), U}) p) = 0 :=
  pot_defectExchangePoly_eq_zero hp2 hu hs hso hU hχ _

/-- Example 16.6.5 of Volume 10, step 13: for `p = 2`, `ν(χ) ≥ 2` and every intermediate field `F` containing `U`, the first measure entry of `(F, u, ψ')` is `0`. -/
theorem fst_measure_defectExchangePoly_eq_zero [IsAlgClosed (HahnSeries ℝ κ)] (hp2 : p = 2)
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) {F : IntermediateField k (HahnSeries ℝ κ)}
    (hUF : U ∈ F) : (ofLex (measure F u (defectExchangePoly (⟨U, hUF⟩ : F) p))).1 = 0 := by
  have hu1 : absVal u ≠ 1 :=
    (absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)).ne
  simp [measure, pot_defectExchangePoly_eq_zero hp2 hu hs hso hU hχ hUF, hu1]

end Singularity.Monomialization
