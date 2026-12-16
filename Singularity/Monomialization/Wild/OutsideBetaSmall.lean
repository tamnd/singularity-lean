/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.HenselRoot
import Singularity.Monomialization.Chart.Monomial
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# The quotient `γ / β₀` is small for the lifted chart

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case. There `γ = U^q - a = β₀ (v ζ^n - α)` with `β₀` a monomial of the chart
`S` of `l`, `v, α ∈ R_S` and `|v ζ^n - α| < 1`, where `ζ` is the exchanged unit and `R_S` is the
local ring of `k[x, y, W, θ]`. The lemmas of this file show that the property `RC` over the
exchanged field `l'`, applied to one small integral polynomial `h`, makes `v ζ^n - α` small for
the chart `D = rootChart C' (θ - θ_1)`, with no further input.

Write `v = P_v / Q_v` and `α = P_a / Q_a` with `|Q_v| = |Q_a| = 1`, and
`F = P_v Q_a ζ^n - P_a Q_v = Q_v Q_a (v ζ^n - α)`. Replacing `θ` by `θ_1` changes `F` by a
multiple of `θ - θ_1`, and the result `F_1` lies in `k[ζ, ζ⁻¹, T]` for the coordinates `T` of
`l'`, so `ζ^N F_1 = h(ζ - c')` for a polynomial `h` over `l'` with coefficients of absolute value
at most `1`. Then `|h(ζ - c')| < 1`, and `v ζ^n - α` is a multiple of `M` in any ring in which
`h(ζ - c')` and `θ - θ_1` are. The root `θ_1 - θ` of a unit Hensel datum `H` lies in `H(0) R`,
and the monomials of the exchanged coordinates are multiples of `M` when the coordinates are.

## Main results

* `exists_eval_sub_eq_pow_mul_of_mem_adjoin`: clearing the powers of `ζ⁻¹`.
* `exists_sub_eq_mul_of_mem_adjoin_insert`: `P(θ) - P(θ_1) ∈ (θ - θ_1)`.
* `exists_eq_eval_zero_mul_of_isUnitHenselDatumRoot`: the root of a unit Hensel datum lies in
  `H(0) R`.
* `zpow_mul_prod_pow_div_mem`: a monomial `ζ^m w^a` with `|ζ| = 1` and `|ζ^m w^a| < 1` is a
  multiple of `M` when the `w_j` are.
* `exists_isSmallIntegral_div_mem`: the small integral polynomial `h` over `l'` for which
  smallness of `h(ζ - c')` and of `θ - θ_1` gives smallness of `v ζ^n - α`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Clearing the powers of `ζ⁻¹`: every `f ∈ k[ζ, ζ⁻¹, T]` has `ζ^N f = h(ζ - c)` for some `N`
and some polynomial `h` with coefficients in any `k`-algebra `R` containing `c` and `T`. -/
theorem exists_eval_sub_eq_pow_mul_of_mem_adjoin {R : Subalgebra k (HahnSeries ℝ κ)}
    {T : Set (HahnSeries ℝ κ)} (hT : T ⊆ R) {ζ c : HahnSeries ℝ κ} (hc : c ∈ R) (hζ : ζ ≠ 0)
    {f : HahnSeries ℝ κ} (hf : f ∈ Algebra.adjoin k (insert ζ (insert ζ⁻¹ T))) :
    ∃ (N : ℕ) (h : (HahnSeries ℝ κ)[X]), (∀ i, h.coeff i ∈ R) ∧ h.eval (ζ - c) = ζ ^ N * f := by
  set L := lifts (algebraMap R (HahnSeries ℝ κ)) with hL
  have hC : ∀ x ∈ R, C x ∈ L := fun x hx => C_mem_lifts (algebraMap R (HahnSeries ℝ κ)) ⟨x, hx⟩
  have hXc : X + C c ∈ L := L.add_mem (X_mem_lifts _) (hC c hc)
  have hev : (X + C c).eval (ζ - c) = ζ := by
    rw [eval_add, eval_X, eval_C, sub_add_cancel]
  suffices ∃ (N : ℕ) (h : (HahnSeries ℝ κ)[X]), h ∈ L ∧ h.eval (ζ - c) = ζ ^ N * f by
    obtain ⟨N, h, hh, he⟩ := this
    refine ⟨N, h, fun i => ?_, he⟩
    obtain ⟨b, hb⟩ := (lifts_iff_coeff_lifts h).1 hh i
    rw [← hb]
    exact b.2
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx | hx
    · rw [hx]
      exact ⟨0, X + C c, hXc, by rw [hev, pow_zero, one_mul]⟩
    · rw [hx]
      exact ⟨1, 1, L.one_mem, by rw [eval_one, pow_one, mul_inv_cancel₀ hζ]⟩
    · exact ⟨0, C x, hC x (hT hx), by rw [eval_C, pow_zero, one_mul]⟩
  | algebraMap a =>
    exact ⟨0, C (algebraMap k _ a), hC _ (R.algebraMap_mem a), by rw [eval_C, pow_zero, one_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁, hh₁, he₁⟩ := hx
    obtain ⟨N₂, h₂, hh₂, he₂⟩ := hy
    refine ⟨N₁ + N₂, h₁ * (X + C c) ^ N₂ + h₂ * (X + C c) ^ N₁,
      L.add_mem (L.mul_mem hh₁ (L.pow_mem hXc _)) (L.mul_mem hh₂ (L.pow_mem hXc _)), ?_⟩
    rw [eval_add, eval_mul, eval_mul, eval_pow, eval_pow, hev, he₁, he₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨N₁, h₁, hh₁, he₁⟩ := hx
    obtain ⟨N₂, h₂, hh₂, he₂⟩ := hy
    refine ⟨N₁ + N₂, h₁ * h₂, L.mul_mem hh₁ hh₂, ?_⟩
    rw [eval_mul, he₁, he₂]
    ring

/-- Replacing `θ` by `θ_1`: every `P ∈ k[θ, s]` is `P_1 + (θ - θ_1) Q` with `P_1 ∈ k[θ_1, s]` and
`Q ∈ k[θ, θ_1, s]`. -/
theorem exists_sub_eq_mul_of_mem_adjoin_insert {s : Set (HahnSeries ℝ κ)}
    {θ θ₁ P : HahnSeries ℝ κ} (hP : P ∈ Algebra.adjoin k (insert θ s)) :
    ∃ P₁ ∈ Algebra.adjoin k (insert θ₁ s), ∃ Q ∈ Algebra.adjoin k (insert θ (insert θ₁ s)),
      P - P₁ = (θ - θ₁) * Q := by
  have h₁ : Algebra.adjoin k (insert θ₁ s) ≤ Algebra.adjoin k (insert θ (insert θ₁ s)) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  have h₀ : Algebra.adjoin k (insert θ s) ≤ Algebra.adjoin k (insert θ (insert θ₁ s)) :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.subset_insert _ _))
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨θ₁, Algebra.subset_adjoin (Set.mem_insert _ _), 1, one_mem _, by rw [hx, mul_one]⟩
    · exact ⟨x, Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx), 0, zero_mem _,
        by rw [sub_self, mul_zero]⟩
  | algebraMap a =>
    exact ⟨algebraMap k _ a, Subalgebra.algebraMap_mem _ a, 0, zero_mem _,
      by rw [sub_self, mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x₁, hx₁, a, ha, hxa⟩ := hx
    obtain ⟨y₁, hy₁, b, hb, hyb⟩ := hy
    exact ⟨x₁ + y₁, add_mem hx₁ hy₁, a + b, add_mem ha hb, by linear_combination hxa + hyb⟩
  | mul x y _ hy' hx hy =>
    obtain ⟨x₁, hx₁, a, ha, hxa⟩ := hx
    obtain ⟨y₁, hy₁, b, hb, hyb⟩ := hy
    exact ⟨x₁ * y₁, mul_mem hx₁ hy₁, a * y + x₁ * b,
      add_mem (mul_mem ha (h₀ hy')) (mul_mem (h₁ hx₁) hb),
      by linear_combination y * hxa + x₁ * hyb⟩

/-- The root of a unit Hensel datum lies in `H(0) R`: if `|A| ≤ 1`, `B ⊆ R_A` and `Z ∈ R_A` is the
root of a unit Hensel datum `H` over `B`, then `Z = H(0) s` with `s ∈ R_A`. Indeed
`H(X) = H(0) + X K(X)`, and `K(Z) ∈ R_A` has `|K(Z)| = |H'(0)| = 1`, so it is a unit of `R_A`
(Lemma 13.1.8(b)). -/
theorem exists_eq_eval_zero_mul_of_isUnitHenselDatumRoot {A B : Subalgebra k (HahnSeries ℝ κ)}
    (hA : ∀ a ∈ A, absVal a ≤ 1) (hB : B ≤ localRing A) {H : (HahnSeries ℝ κ)[X]}
    {Z : HahnSeries ℝ κ} (hH : IsUnitHenselDatumRoot B H Z) (hZ : Z ∈ localRing A) :
    ∃ s ∈ localRing A, Z = H.eval 0 * s := by
  obtain ⟨⟨hcoeff, -, hd⟩, hHZ, hZ1⟩ := hH
  have hevR : ∀ p : (HahnSeries ℝ κ)[X], (∀ i, p.coeff i ∈ localRing A) →
      p.eval Z ∈ localRing A := fun p hp => by
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hZ i)
  have hdivR : ∀ i, (divX H).coeff i ∈ localRing A := fun i => by
    rw [coeff_divX]
    exact hB (hcoeff _)
  have hdiv2R : ∀ i, (divX (divX H)).coeff i ∈ localRing A := fun i => by
    rw [coeff_divX, coeff_divX]
    exact hB (hcoeff _)
  set K := (divX H).eval Z with hK
  have hK1 : K = H.coeff 1 + (divX (divX H)).eval Z * Z := by
    rw [hK]
    conv_lhs => rw [← divX_mul_X_add (divX H)]
    rw [eval_add, eval_mul, eval_X, eval_C, coeff_divX, add_comm]
  have hc1 : absVal (H.coeff 1) = 1 := by
    rw [← hd, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  have hKabs : absVal K = 1 := by
    rw [hK1, absVal.map_add_eq_of_lt_left, hc1]
    rw [map_mul, hc1]
    exact (mul_le_of_le_one_left' (absVal_le_one_of_mem_localRing hA (hevR _ hdiv2R))).trans_lt hZ1
  obtain ⟨-, hK0, hKi⟩ := (isUnitIn_localRing_iff hA).2 ⟨hevR _ hdivR, hKabs⟩
  have h0 : K * Z + H.eval 0 = 0 := by
    have h := hHZ
    rw [← divX_mul_X_add H, eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at h
    rw [hK]
    exact h
  refine ⟨-K⁻¹, neg_mem hKi, ?_⟩
  rw [mul_neg, ← neg_mul, eq_mul_inv_iff_mul_eq₀ hK0]
  linear_combination h0

/-- A monomial `ζ^m w_1^{a_1} ⋯ w_s^{a_s}` in a unit `ζ` with `|ζ| = 1` and elements `w_j ∈ R`
with `w_j / M ∈ R` is itself a multiple of `M` when its absolute value is less than `1`: some
`a_j` is positive. -/
theorem zpow_mul_prod_pow_div_mem {R : Subalgebra k (HahnSeries ℝ κ)} {ζ M : HahnSeries ℝ κ}
    (hζ : IsUnitIn R ζ) (hζ1 : absVal ζ = 1) {ι : Type*} [Fintype ι] {w : ι → HahnSeries ℝ κ}
    (hw : ∀ j, w j ∈ R) (hwM : ∀ j, w j / M ∈ R) (m : ℤ) (a : ι → ℕ)
    (h1 : absVal (ζ ^ m * ∏ j, w j ^ a j) < 1) : (ζ ^ m * ∏ j, w j ^ a j) / M ∈ R := by
  classical
  have hζm : ζ ^ m ∈ R := by
    rcases m with m | m
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem hζ.1 m
    · rw [zpow_negSucc, ← inv_pow]
      exact pow_mem hζ.2.2 _
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra hne
    simp only [not_exists, ne_eq, not_not] at hne
    apply h1.ne
    simp [hne, hζ1]
  have haj : a j = (a j - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj)).symm
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), haj, pow_succ,
    show ζ ^ m * (w j ^ (a j - 1) * w j * ∏ i ∈ Finset.univ.erase j, w i ^ a i) / M =
      ζ ^ m * (w j ^ (a j - 1) * (w j / M) * ∏ i ∈ Finset.univ.erase j, w i ^ a i) by ring]
  exact mul_mem hζm (mul_mem (mul_mem (pow_mem (hw j) _) (hwM j))
    (prod_mem fun i _ => pow_mem (hw i) _))

set_option maxHeartbeats 400000 in
/-- The small integral polynomial of O6β, for the fourth claim after Statement 16.5.6 of
Volume 10. Let `|θ| ≤ 1`, `|s| ≤ 1`, `|θ - θ_1| < 1`, `|ζ| = 1`, and let every element of `s` lie in
`k[ζ, ζ⁻¹, T]` for a set `T ⊆ l'` with `|T| ≤ 1`, with `θ_1 ∈ l'` and `c' ∈ l'` with `|c'| ≤ 1`.
Let `v, α` lie in the local ring of `k[θ, s]` with `|v ζ^n - α| < 1`. Then there is `h ∈ l'[X]`,
small integral at `ζ - c'`, such that in every `k`-algebra `R` containing that local ring, `θ_1`,
`ζ` and `ζ⁻¹`, `v ζ^n - α` is a multiple of any `M` of which `θ - θ_1` and `h(ζ - c')` are
multiples. Applied to the resolving chart `C'` given by `RC(l', ζ - c', ψ')` for `h` and to
`R = R_D` with `D = rootChart C' (θ - θ_1)` and `M = z_1 ⋯ z_r`, this makes `v ζ^n - α` small for
`D`. -/
theorem exists_isSmallIntegral_div_mem {l' : IntermediateField k (HahnSeries ℝ κ)}
    {T s : Set (HahnSeries ℝ κ)} (hTl : T ⊆ l') (hT1 : ∀ t ∈ T, absVal t ≤ 1)
    {θ θ₁ ζ : HahnSeries ℝ κ} (hθ1 : absVal θ ≤ 1) (hs1 : ∀ x ∈ s, absVal x ≤ 1)
    (hθ₁l : θ₁ ∈ l') (hθθ₁ : absVal (θ - θ₁) < 1) (hζ0 : ζ ≠ 0) (hζ1 : absVal ζ = 1)
    (hs : s ⊆ Algebra.adjoin k (insert ζ (insert ζ⁻¹ T))) {c' : l'}
    (hc'1 : absVal (c' : HahnSeries ℝ κ) ≤ 1) {v α : HahnSeries ℝ κ}
    (hv : v ∈ localRing (Algebra.adjoin k (insert θ s)))
    (hα : α ∈ localRing (Algebra.adjoin k (insert θ s))) {n : ℕ}
    (hγ : absVal (v * ζ ^ n - α) < 1) :
    ∃ h : l'[X], IsSmallIntegral l' (ζ - c') h ∧
      ∀ R : Subalgebra k (HahnSeries ℝ κ), localRing (Algebra.adjoin k (insert θ s)) ≤ R →
        θ₁ ∈ R → ζ ∈ R → ζ⁻¹ ∈ R → ∀ M : HahnSeries ℝ κ, (θ - θ₁) / M ∈ R →
          aeval (ζ - c') h / M ∈ R → (v * ζ ^ n - α) / M ∈ R := by
  have hθ₁1 : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = θ - (θ - θ₁) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hθ1 hθθ₁.le)
  set A₀ := Algebra.adjoin k (insert θ s) with hA₀
  obtain ⟨Pv, hPv, Qv, hQv, hQv1, rfl⟩ := hv
  obtain ⟨Pa, hPa, Qa, hQa, hQa1, rfl⟩ := hα
  have hQv0 : Qv ≠ 0 := fun h => by simp [h] at hQv1
  have hQa0 : Qa ≠ 0 := fun h => by simp [h] at hQa1
  set F := Pv * Qa * ζ ^ n - Pa * Qv with hFdef
  have hF : F = Qv * Qa * (Pv / Qv * ζ ^ n - Pa / Qa) := by
    rw [hFdef]
    field_simp
  have hF1 : absVal F < 1 := by
    rw [hF, map_mul, map_mul, hQv1, hQa1, one_mul, one_mul]
    exact hγ
  -- `F ∈ k[θ, ζ, s]`, and `F = F_1 + (θ - θ_1) Q` with `F_1 ∈ k[θ_1, ζ, s]`.
  have hA₀F : A₀ ≤ Algebra.adjoin k (insert θ (insert ζ s)) :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.subset_insert _ _))
  have hζF : ζ ∈ Algebra.adjoin k (insert θ (insert ζ s)) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hFm : F ∈ Algebra.adjoin k (insert θ (insert ζ s)) :=
    sub_mem (mul_mem (mul_mem (hA₀F hPv) (hA₀F hQa)) (pow_mem hζF n))
      (mul_mem (hA₀F hPa) (hA₀F hQv))
  obtain ⟨F₁, hF₁, Q, hQ, hFQ⟩ := exists_sub_eq_mul_of_mem_adjoin_insert (θ₁ := θ₁) hFm
  -- `F_1 ∈ k[ζ, ζ⁻¹, θ_1, T]`.
  have hF₁' : F₁ ∈ Algebra.adjoin k (insert ζ (insert ζ⁻¹ (insert θ₁ T))) := by
    refine Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨Algebra.subset_adjoin
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
      Set.insert_subset_iff.2 ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun x hx => ?_⟩⟩) hF₁
    exact Algebra.adjoin_mono (Set.insert_subset_insert (Set.insert_subset_insert
      (Set.subset_insert _ _))) (hs hx)
  -- Clearing the powers of `ζ⁻¹`.
  set B := Algebra.adjoin k (insert (c' : HahnSeries ℝ κ) (insert θ₁ T)) with hB
  have hBT : insert θ₁ T ⊆ B := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  obtain ⟨N, h₁, hh₁, he₁⟩ := exists_eval_sub_eq_pow_mul_of_mem_adjoin hBT
    (Algebra.subset_adjoin (Set.mem_insert _ _)) hζ0 hF₁'
  have hBl : B ≤ l'.toSubalgebra := Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨c'.2,
    Set.insert_subset_iff.2 ⟨hθ₁l, hTl⟩⟩)
  have hB1 : ∀ b ∈ B, absVal b ≤ 1 := fun b hb => absVal_le_one_of_mem_adjoin (fun x hx => by
    rcases hx with hx | hx | hx
    · rw [hx]
      exact hc'1
    · rw [hx]
      exact hθ₁1
    · exact hT1 x hx) hb
  obtain ⟨h, hmap⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts h₁).2 fun i =>
    ⟨⟨h₁.coeff i, hBl (hh₁ i)⟩, rfl⟩ : h₁ ∈ lifts (algebraMap l' (HahnSeries ℝ κ)))
  have haev : aeval (ζ - c') h = ζ ^ N * F₁ := by
    rw [aeval_def, ← eval_map, hmap, he₁]
  have hcoeff : ∀ i, (h.coeff i : HahnSeries ℝ κ) = h₁.coeff i := fun i => by
    rw [← hmap, coeff_map]
    rfl
  -- The bound `|Q| ≤ 1`.
  have hQ1 : absVal Q ≤ 1 := absVal_le_one_of_mem_adjoin (fun x hx => by
    rcases hx with hx | hx | hx | hx
    · rw [hx]
      exact hθ1
    · rw [hx]
      exact hθ₁1
    · rw [hx]
      exact hζ1.le
    · exact hs1 x hx) hQ
  refine ⟨h, ⟨fun i => by rw [hcoeff]; exact hB1 _ (hh₁ i), ?_⟩, ?_⟩
  · rw [haev, map_mul, map_pow, hζ1, one_pow, one_mul,
      show F₁ = F - (θ - θ₁) * Q by rw [← hFQ]; ring]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt hF1 ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right' hQ1).trans_lt hθθ₁
  · intro R hR hθ₁R hζR hζiR M hM hhM
    have hsR : ∀ x ∈ insert θ s, x ∈ R := fun x hx =>
      hR (mem_localRing_of_mem (Algebra.subset_adjoin hx))
    have hQR : Q ∈ R := Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hsR _ (Set.mem_insert _ _),
      Set.insert_subset_iff.2 ⟨hθ₁R, Set.insert_subset_iff.2 ⟨hζR,
        fun x hx => hsR x (Set.mem_insert_of_mem _ hx)⟩⟩⟩) hQ
    have hQviR : Qv⁻¹ ∈ R := hR (inv_mem_localRing (mem_localRing_of_mem hQv) hQv1)
    have hQaiR : Qa⁻¹ ∈ R := hR (inv_mem_localRing (mem_localRing_of_mem hQa) hQa1)
    have hkey : (Pv / Qv * ζ ^ n - Pa / Qa) / M =
        Qv⁻¹ * Qa⁻¹ * ((ζ⁻¹) ^ N * (aeval (ζ - c') h / M) + (θ - θ₁) / M * Q) := by
      have hFF : Pv / Qv * ζ ^ n - Pa / Qa = Qv⁻¹ * Qa⁻¹ * F := by
        rw [hF]
        field_simp
      have hζN : ζ⁻¹ ^ N * ζ ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
      rw [hFF, haev, show F = F₁ + (θ - θ₁) * Q by rw [← hFQ]; ring]
      linear_combination (-(Qv⁻¹ * Qa⁻¹ * F₁ / M)) * hζN
    rw [hkey]
    exact mul_mem (mul_mem hQviR hQaiR)
      (add_mem (mul_mem (pow_mem hζiR N) hhM) (mul_mem hM hQR))

end Singularity.Monomialization
