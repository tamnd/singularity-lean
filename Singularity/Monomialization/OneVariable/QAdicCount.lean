/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.NewtonPolygon
import Singularity.Monomialization.OneVariable.Krasner
import Singularity.Monomialization.OneVariable.QAdic

/-!
# The q-adic count

Theorem 16.3.2 and Corollary 16.3.3 of Volume 10 of the handbook, with Proposition 15.3.7(1). Let `F ⊆ Ω` be a subfield over a field `k` of characteristic `p`, `a ∈ F`, `q = p^j` and `b_0 ∈ Ω` with `b_0^q = a`. Let `ψ = ∑_k P_k (X^q - a)^k` be the `q`-adic expansion of a non-zero `ψ ∈ F[X]` (Definition 16.3.1). If every root `τ` of every `P_k` has `|τ - b_0| > r`, then `ψ` has `q m(ψ, a, r)` roots in the closed disc `D(b_0, r)`, counted with multiplicity, where `m` is the MacLane degree. Also `P_k(b_0)^q` lies in `F`.

For a minimal power approximation `(a, j)` of `U` over `F` with `j ≥ 1` and `ρ = dist(U, F)`, the roots of the `P_k` have degree less than `q` over `F^h`, so they satisfy `|U - τ| ≥ ρ` by Proposition 15.3.7(1), and the theorem applies to every `r` with `|U^q - a| ≤ r^q` and `r < ρ` (Corollary 16.3.3(a)). For `r` close to `ρ` the count is the number of roots in the open disc `D^-(U, ρ)`, and when `ρ` is attained this is the potential `pot(F, U, ψ)` (Corollary 16.3.3(b)).

## Main definitions

* `qAdicShift a q b₀ ψ k`: the shifted coefficient `P_k(b_0 + Z)`.

## Main results

* `map_comp_X_add_C_eq_sum`: `ψ(b_0 + Z) = ∑_k P_k(b_0 + Z) Z^{qk}` in characteristic `p`.
* `coeff_map_comp_X_add_C`: the coefficient of `Z^{qk + i}`, `i < q`, in `ψ(b_0 + Z)` is that of `Z^i` in `P_k(b_0 + Z)`.
* `macLaneDegree_X_pow_sub_C`: the example after Definition 16.3.1, `m(X^q - a, a, r) = 1`.
* `card_roots_filter_absVal_sub_le`: Theorem 16.3.2, the count `q m(ψ, a, r)`.
* `exists_aeval_pow_eq`: Theorem 16.3.2, last claim, `P(b_0)^q ∈ F` for every `P ∈ F[X]`.
* `IsMinimalPowerApproximation.le_absVal_sub`: Proposition 15.3.7(1), `|U - τ| ≥ ρ` when `[F^h(τ) : F^h] < q`.
* `IsMinimalPowerApproximation.card_roots_filter_le_eq`: Corollary 16.3.3(a).
* `IsMinimalPowerApproximation.exists_card_roots_filter_lt_eq` and `IsMinimalPowerApproximation.exists_pot_eq`: Corollary 16.3.3(b).

## Choices

The `q`-th root `b_0` of `a` is a parameter with `b_0^q = a`. The hypothesis of Theorem 16.3.2 is asked for the roots in `Ω` of every `P_k`, and the zero polynomial has no roots. The range `|U^q - a|^{1/q} ≤ r` of Corollary 16.3.3 is written `|U^q - a| ≤ r^q`. The MacLane degree is defined for `r > 0` (Definition 16.3.1), so Theorem 16.3.2 and Corollary 16.3.3(a) assume `r > 0`, and the `r_0` of Corollary 16.3.3(b) is positive. The potential `pot(F, U, ψ)` is defined for every pair `(F, U)`, so the last claim of Corollary 16.3.3(b) does not ask that `(F, U)` be a state.

## Proof

The proof is the book's. In characteristic `p`, `(b_0 + Z)^q - a = Z^q`, so `ψ(b_0 + Z) = ∑_k P_k(b_0 + Z) Z^{qk}`, and since `deg P_k < q` the coefficient of `Z^{qk + i}` is the coefficient `π_{k,i}` of `Z^i` in `P_k(b_0 + Z)`. The roots of `P_k(b_0 + Z)` lie outside `D(0, r)`, so by Theorem 5.3.3(b) (`card_roots_filter_le`) the index `ι_r` of `P_k(b_0 + Z)` is `0`, that is `|π_{k,i}| r^i < |P_k(b_0)|` for `i ≥ 1`. So the terms `|π_{k,i}| r^{qk + i}` with `i ≥ 1` never reach the Gauss norm of `ψ(b_0 + Z)`, which is the largest weight `|P_k(b_0)| r^{qk}`, and the index `ι_r` of `ψ(b_0 + Z)` is `q m(ψ, a, r)`. Theorem 5.3.3(b) turns it into the count.

For Proposition 15.3.7(1), let `|U - τ| < ρ` and let `g` be the minimal polynomial of `τ` over `F^h`. Then `|τ^q - a| < ρ^q`. Some `τ^{p^e}` is separable over `F^h`, and a root `y` of `g` gives a conjugate `y^{p^e}` of `τ^{p^e}`; the conjugates have the same absolute values over `F^h` by (H3), applied to `X^q - a^{p^e}`, so `|y^q - a| < ρ^q` and `|U - y| < ρ`. So `g` is an open disc witness over `F^h`, of degree `p^i m'` with `p ∤ m'` and `i < j`. Theorem 15.3.5 gives a level `i` approximant in `F^h` at radius `dist(U, F^h) = ρ`, and by (H1) one in `F`, against the minimality of `(a, j)`.

## What is not proved

Everything stated is proved; Proposition 15.3.7(1) and Corollary 16.3.3 use Theorem 15.3.5 (`exists_frobeniusBarycentre`). The closed disc count of Remark 16.3.4 is open in the book and is not stated. The worked example and Figure 16.3.1 are not formalized.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {a : F} {p j q : ℕ} {b₀ : HahnSeries ℝ κ}

/-- The coefficients `P_k` of the `q`-adic expansion vanish for `k > deg ψ`. -/
theorem qAdicCoeff_eq_zero {K : Type*} [Field K] {c : K} (hq : 0 < q) (ψ : K[X]) {n : ℕ}
    (hn : ψ.natDegree < n) : qAdicCoeff c q n ψ = 0 := by
  rw [qAdicCoeff, qAdicQuotient_eq_zero hq ψ hn, zero_modByMonic]

/-- The shifted coefficient `P_k(b_0 + Z)` of the `q`-adic expansion of `ψ` at `a`, read in `Ω[Z]`. -/
noncomputable def qAdicShift (a : F) (q : ℕ) (b₀ : HahnSeries ℝ κ) (ψ : Polynomial F) (n : ℕ) :
    Polynomial (HahnSeries ℝ κ) :=
  ((qAdicCoeff a q n ψ).map (algebraMap F (HahnSeries ℝ κ))).comp (X + C b₀)

theorem natDegree_qAdicShift_lt (hq : 0 < q) (ψ : Polynomial F) (n : ℕ) :
    (qAdicShift a q b₀ ψ n).natDegree < q := by
  rw [qAdicShift, natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map]
  by_cases hP : qAdicCoeff a q n ψ = 0
  · rw [hP, natDegree_zero]
    exact hq
  · exact (natDegree_lt_iff_degree_lt hP).2 (qAdicCoeff_degree_lt hq n ψ)

/-- The constant coefficient of `P_k(b_0 + Z)` is `P_k(b_0)`. -/
theorem coeff_zero_qAdicShift (ψ : Polynomial F) (n : ℕ) :
    (qAdicShift a q b₀ ψ n).coeff 0 = aeval b₀ (qAdicCoeff a q n ψ) := by
  rw [qAdicShift, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
    eval_map_algebraMap]

theorem qAdicShift_eq_zero (hq : 0 < q) (ψ : Polynomial F) {n : ℕ} (hn : ψ.natDegree < n) :
    qAdicShift a q b₀ ψ n = 0 := by
  rw [qAdicShift, qAdicCoeff_eq_zero hq ψ hn, Polynomial.map_zero, zero_comp]

/-- The proof of Theorem 16.3.2, the substitution `X = b_0 + Z`: in characteristic `p`, `(b_0 + Z)^q - a = Z^q`, so `ψ(b_0 + Z) = ∑_k P_k(b_0 + Z) Z^{qk}`. -/
theorem map_comp_X_add_C_eq_sum [Fact p.Prime] [CharP k p] (hb : b₀ ^ p ^ j = a)
    (ψ : Polynomial F) :
    (ψ.map (algebraMap F (HahnSeries ℝ κ))).comp (X + C b₀) =
      ∑ n ∈ Finset.range (ψ.natDegree + 1), qAdicShift a (p ^ j) b₀ ψ n * X ^ (p ^ j * n) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  have hX : ((X : Polynomial (HahnSeries ℝ κ)) ^ p ^ j -
      C (algebraMap F (HahnSeries ℝ κ) a)).comp (X + C b₀) = X ^ p ^ j := by
    rw [sub_comp, X_pow_comp, C_comp, add_pow_char_pow, ← C_pow, hb,
      IntermediateField.algebraMap_apply, add_sub_cancel_right]
  conv_lhs => rw [eq_sum_qAdicCoeff (a := a) hq ψ]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, sum_comp, mul_comp, pow_comp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hX, ← pow_mul, qAdicShift]

/-- The proof of Theorem 16.3.2: for `i < q`, the coefficient of `Z^{qk + i}` in `ψ(b_0 + Z)` is the coefficient `π_{k,i}` of `Z^i` in `P_k(b_0 + Z)`. -/
theorem coeff_map_comp_X_add_C [Fact p.Prime] [CharP k p] (hb : b₀ ^ p ^ j = a)
    (ψ : Polynomial F) (n : ℕ) {i : ℕ} (hi : i < p ^ j) :
    ((ψ.map (algebraMap F (HahnSeries ℝ κ))).comp (X + C b₀)).coeff (p ^ j * n + i) =
      (qAdicShift a (p ^ j) b₀ ψ n).coeff i := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  rw [map_comp_X_add_C_eq_sum hb, finsetSum_coeff]
  have hz : ∀ m, m ≠ n →
      (qAdicShift a (p ^ j) b₀ ψ m * X ^ (p ^ j * m)).coeff (p ^ j * n + i) = 0 := by
    intro m hm
    rw [coeff_mul_X_pow']
    split_ifs with h
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_qAdicShift_lt hq ψ m).trans_le ?_)
      have hmn : m < n := by
        refine lt_of_le_of_ne (le_of_not_gt fun hnm => ?_) hm
        have := Nat.mul_le_mul_left (p ^ j) (Nat.succ_le_of_lt hnm)
        rw [Nat.mul_succ] at this
        omega
      have := Nat.mul_le_mul_left (p ^ j) (Nat.succ_le_of_lt hmn)
      rw [Nat.mul_succ] at this
      omega
    · rfl
  by_cases hn : n ∈ Finset.range (ψ.natDegree + 1)
  · rw [Finset.sum_eq_single n (fun m _ hm => hz m hm) (fun h => absurd hn h), add_comm,
      coeff_mul_X_pow]
  · rw [Finset.sum_eq_zero fun m hm => hz m fun h => hn (h ▸ hm),
      qAdicShift_eq_zero hq ψ (by simpa using hn), coeff_zero]

/-- The proof of Theorem 16.3.2: if the roots `τ` of `P_k ≠ 0` in `Ω` have `|τ - b_0| > r`, then `|π_{k,i}| r^i < |P_k(b_0)|` for `i ≥ 1`. The roots of `P_k(b_0 + Z)` lie outside `D(0, r)`, so its index `ι_r` is `0` by Theorem 5.3.3(b). -/
theorem absVal_coeff_qAdicShift_mul_lt [IsAlgClosed (HahnSeries ℝ κ)] {ψ : Polynomial F}
    {n : ℕ} (hP : qAdicCoeff a q n ψ ≠ 0) {r : ℝ≥0} (hr : 0 < r)
    (hroot : ∀ τ ∈ ((qAdicCoeff a q n ψ).map (algebraMap F (HahnSeries ℝ κ))).roots,
      r < absVal (τ - b₀)) {i : ℕ} (hi : 0 < i) :
    absVal ((qAdicShift a q b₀ ψ n).coeff i) * r ^ i < absVal (aeval b₀ (qAdicCoeff a q n ψ)) := by
  have hP' := Polynomial.map_ne_zero (f := algebraMap F (HahnSeries ℝ κ)) hP
  have hπ : qAdicShift a q b₀ ψ n ≠ 0 := comp_X_add_C_ne_zero_iff.2 hP'
  have h0 : gaussIndex absVal r (qAdicShift a q b₀ ψ n) = 0 := by
    rw [← card_roots_filter_le hπ (IsAlgClosed.splits _) hr, Multiset.card_eq_zero,
      Multiset.filter_eq_nil]
    intro z hz hzr
    have hz' : z + b₀ ∈ ((qAdicCoeff a q n ψ).map (algebraMap F (HahnSeries ℝ κ))).roots := by
      rw [mem_roots hP']
      have := (mem_roots hπ).1 hz
      rwa [IsRoot, qAdicShift, eval_comp, eval_add, eval_X, eval_C] at this
    have := hroot _ hz'
    rw [add_sub_cancel_right] at this
    exact not_le.2 this hzr
  obtain ⟨h1, h2⟩ := gaussIndex_spec (v := absVal) hr hπ
  rw [h0, pow_zero, mul_one, coeff_zero_qAdicShift] at h1
  exact h1 ▸ h2 i (h0 ▸ hi)

variable (a q b₀) in
/-- The weights of the MacLane degree are at most the weight at `m(ψ, a, r)`, and strictly below it after `m(ψ, a, r)` when it is positive. -/
theorem macLaneWeight_le_macLaneDegree (hq : 0 < q) (r : ℝ≥0) (ψ : Polynomial F) :
    (∀ n, macLaneWeight a q b₀ r ψ n ≤ macLaneWeight a q b₀ r ψ (macLaneDegree a q b₀ r ψ)) ∧
      (0 < macLaneWeight a q b₀ r ψ (macLaneDegree a q b₀ r ψ) → ∀ n,
        macLaneDegree a q b₀ r ψ < n →
          macLaneWeight a q b₀ r ψ n < macLaneWeight a q b₀ r ψ (macLaneDegree a q b₀ r ψ)) := by
  set w := macLaneWeight a q b₀ r ψ
  set R := Finset.range (ψ.natDegree + 1)
  set S := R.filter fun n => ∀ i ∈ R, w i ≤ w n
  have hout : ∀ n, n ∉ R → w n = 0 := fun n hn => by
    simp only [w, macLaneWeight, qAdicCoeff_eq_zero hq ψ (by simpa [R] using hn), map_zero,
      zero_mul]
  have hS : S.Nonempty := by
    obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image R w ⟨0, by simp [R]⟩
    exact ⟨n, Finset.mem_filter.2 ⟨hn, hmax⟩⟩
  obtain ⟨m, hmS, hm⟩ := Finset.exists_mem_eq_sup S hS id
  have hmd : macLaneDegree a q b₀ r ψ = m := by
    unfold macLaneDegree
    convert hm
    rfl
  rw [hmd]
  obtain ⟨hmR, hmax⟩ := Finset.mem_filter.1 hmS
  have hle : ∀ n, w n ≤ w m := fun n => by
    by_cases hn : n ∈ R
    · exact hmax n hn
    · rw [hout n hn]
      exact zero_le
  refine ⟨hle, fun hpos n hmn => ?_⟩
  by_cases hn : n ∈ R
  · refine lt_of_le_of_ne (hle n) fun hw => ?_
    have : n ∈ S := Finset.mem_filter.2 ⟨hn, fun i hi => hw ▸ hmax i hi⟩
    have := Finset.le_sup (f := id) this
    rw [hm] at this
    exact absurd this (not_le.2 hmn)
  · rw [hout n hn]
    exact hpos

/-- Definition 16.3.1, the example after it (E2 of Chapter 15 with `q = p`): `m(X^q - a, a, r) = 1` for every `r > 0`, since `P_1 = 1` is the only non-zero coefficient. -/
theorem macLaneDegree_X_pow_sub_C (a : F) (hq : 0 < q) (b₀ : HahnSeries ℝ κ) {r : ℝ≥0}
    (hr : 0 < r) : macLaneDegree a q b₀ r (X ^ q - C a) = 1 := by
  have hw (n : ℕ) : macLaneWeight a q b₀ r (X ^ q - C a) n = if n = 1 then r ^ q else 0 := by
    rw [macLaneWeight, qAdicCoeff_X_pow_sub_C hq]
    split_ifs with h <;> simp [h]
  have h1 := (macLaneWeight_le_macLaneDegree a q b₀ hq r (X ^ q - C a)).1 1
  simp only [hw, ↓reduceIte] at h1
  by_contra h
  simp only [h, ↓reduceIte] at h1
  exact not_le.2 (pow_pos hr q) h1

/-- **Theorem 16.3.2** (the `q`-adic count): let `k` have characteristic `p`, `q = p^j`, `b_0^q = a`, and `ψ ∈ F[X]` non-zero with `q`-adic expansion `∑_k P_k (X^q - a)^k`. If every root `τ` of every `P_k` has `|τ - b_0| > r > 0`, then `ψ` has `q m(ψ, a, r)` roots in the closed disc `D(b_0, r)`, counted with multiplicity. -/
theorem card_roots_filter_absVal_sub_le [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime]
    [CharP k p] (hb : b₀ ^ p ^ j = a) {ψ : Polynomial F} (hψ : ψ ≠ 0) {r : ℝ≥0} (hr : 0 < r)
    (hroot : ∀ n, ∀ τ ∈ ((qAdicCoeff a (p ^ j) n ψ).map (algebraMap F (HahnSeries ℝ κ))).roots,
      r < absVal (τ - b₀)) :
    Multiset.card ((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots.filter
      fun z => absVal (z - b₀) ≤ r) = p ^ j * macLaneDegree a (p ^ j) b₀ r ψ := by
  set q := p ^ j with hqdef
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos j
  set Ψ := ψ.map (algebraMap F (HahnSeries ℝ κ))
  have hΨ : Ψ ≠ 0 := Polynomial.map_ne_zero hψ
  set h := Ψ.comp (X + C b₀)
  have hh : h ≠ 0 := comp_X_add_C_ne_zero_iff.2 hΨ
  have hcount : Multiset.card (Ψ.roots.filter fun z => absVal (z - b₀) ≤ r) =
      Multiset.card (h.roots.filter fun z => absVal z ≤ r) := by
    have h1 : Ψ.comp (C 1 * X + C b₀) = h := by simp [h]
    conv_lhs => rw [← map_roots_comp_C_mul_X_add_C Ψ 1 b₀ isUnit_one, h1]
    rw [Multiset.filter_map, Multiset.card_map]
    congr 2
    funext z
    simp
  rw [hcount, card_roots_filter_le hh (IsAlgClosed.splits _) hr]
  set m := macLaneDegree a q b₀ r ψ
  set w := macLaneWeight a q b₀ r ψ
  obtain ⟨hmax, hgt⟩ := macLaneWeight_le_macLaneDegree a q b₀ hq r ψ
  have hcoeff := coeff_map_comp_X_add_C (a := a) hb ψ
  have hsplit : ∀ N, q * (N / q) + N % q = N := fun N => Nat.div_add_mod N q
  have hterm : ∀ N, absVal (h.coeff N) * r ^ N ≤ w (N / q) ∧
      (0 < N % q → absVal (h.coeff N) * r ^ N < w (N / q) ∨
        absVal (h.coeff N) * r ^ N = 0) := by
    intro N
    have hN : absVal (h.coeff N) * r ^ N =
        absVal ((qAdicShift a q b₀ ψ (N / q)).coeff (N % q)) * r ^ (N % q) *
          r ^ (q * (N / q)) := by
      conv_lhs => rw [← hsplit N]
      rw [hcoeff (N / q) (Nat.mod_lt N hq), pow_add]
      ring
    have hw : w (N / q) = absVal (aeval b₀ (qAdicCoeff a q (N / q) ψ)) * r ^ (q * (N / q)) :=
      rfl
    rcases Nat.eq_zero_or_pos (N % q) with hi | hi
    · rw [hN, hw, hi, pow_zero, mul_one, coeff_zero_qAdicShift]
      exact ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · by_cases hP : qAdicCoeff a q (N / q) ψ = 0
      · have : qAdicShift a q b₀ ψ (N / q) = 0 := by
          rw [qAdicShift, hP, Polynomial.map_zero, zero_comp]
        rw [hN, this, coeff_zero, map_zero, zero_mul, zero_mul]
        exact ⟨zero_le, fun _ => Or.inr rfl⟩
      · have hlt := absVal_coeff_qAdicShift_mul_lt hP hr (hroot (N / q)) hi
        have hlt' := mul_lt_mul_of_pos_right hlt (pow_pos hr (q * (N / q)))
        rw [hN, hw]
        exact ⟨hlt'.le, fun _ => Or.inl hlt'⟩
  have hm : absVal (h.coeff (q * m)) * r ^ (q * m) = w m := by
    have := hcoeff m hq
    rw [add_zero] at this
    rw [this, coeff_zero_qAdicShift]
    rfl
  have hnorm : gaussNorm absVal r h = w m :=
    gaussNorm_eq_of (fun N => (hterm N).1.trans (hmax _)) hm
  have hpos : 0 < w m := hnorm ▸ gaussNorm_pos hr hh
  refine gaussIndex_eq_of hr hh (hnorm ▸ hm) fun N hN => ?_
  rw [hnorm]
  rcases Nat.eq_zero_or_pos (N % q) with hi | hi
  · have hmN : m < N / q := by
      have := hsplit N
      rw [hi, add_zero] at this
      rw [← this] at hN
      exact Nat.lt_of_mul_lt_mul_left hN
    exact (hterm N).1.trans_lt (hgt hpos _ hmN)
  · have hmN : m ≤ N / q := (Nat.le_div_iff_mul_le hq).2 (by rw [mul_comm]; omega)
    rcases (hterm N).2 hi with h' | h'
    · exact h'.trans_le (hmax _)
    · exact h' ▸ hpos

/-- **Theorem 16.3.2**, last claim: in characteristic `p`, for `q = p^j`, `b_0^q = a ∈ F` and `P ∈ F[X]`, the power `P(b_0)^q` lies in `F`. It is the constant term `n_k` of `P^q` as a polynomial in `X^q - a`, so `|P(b_0)| = |n_k|^{1/q}`. -/
theorem exists_aeval_pow_eq [Fact p.Prime] [CharP k p] (hb : b₀ ^ p ^ j = a)
    (P : Polynomial F) : ∃ n : F, aeval b₀ P ^ p ^ j = n := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨n, hn⟩ := hP
    obtain ⟨n', hn'⟩ := hQ
    exact ⟨n + n', by rw [map_add, add_pow_char_pow, hn, hn', IntermediateField.coe_add]⟩
  | monomial i c =>
    refine ⟨c ^ p ^ j * a ^ i, ?_⟩
    rw [aeval_monomial, mul_pow, ← pow_mul, mul_comm i, pow_mul, hb,
      IntermediateField.algebraMap_apply]
    push_cast
    rfl

variable {U : HahnSeries ℝ κ}

/-- **Proposition 15.3.7(1)**: let `Ω` be algebraically closed and `k` of characteristic `p`. Let `(a, j)` be a minimal power approximation of `U` over `F` at radius `ρ = dist(U, F)`, with `q = p^j`. Then every `τ` algebraic over `F^h` with `[F^h(τ) : F^h] < q` has `|U - τ| ≥ ρ`. -/
theorem IsMinimalPowerApproximation.le_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime]
    [CharP k p] {a : HahnSeries ℝ κ}
    (ha : IsMinimalPowerApproximation p F U (distance F U) a j) {τ : HahnSeries ℝ κ}
    (hτ : IsIntegral (henselizationIn F) τ)
    (hdeg : (minpoly (henselizationIn F) τ).natDegree < p ^ j) : distance F U ≤ absVal (U - τ) := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have : ExpChar (HahnSeries ℝ κ) p :=
    expChar_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have : ExpChar (henselizationIn F) p :=
    expChar_of_injective_algebraMap (algebraMap k (henselizationIn F)).injective p
  set E := henselizationIn F
  set ρ := distance F U
  have hρE : distance E U = ρ := distance_henselizationIn
  have haE : a ∈ E := le_henselizationIn F ha.2.1.1
  by_contra hlt
  push Not at hlt
  -- `|τ^q - a| < ρ^q`
  have hτa : absVal (τ ^ p ^ j - a) < ρ ^ p ^ j := by
    have h1 := (absVal_pow_sub_pow_lt_iff (k := k) p U τ j ρ).2 hlt
    rw [Valuation.map_sub_swap absVal] at h1
    exact absVal_sub_lt_of_lt h1 ha.2.1.2
  -- every root of the minimal polynomial is close to `U`
  set g := minpoly E τ
  obtain ⟨e, he⟩ := exists_isSeparable_pow p hτ
  have hroots : ∀ y ∈ (g.map (algebraMap E (HahnSeries ℝ κ))).roots, absVal (U - y) < ρ := by
    intro y hy
    have hg0 : g.map (algebraMap E (HahnSeries ℝ κ)) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hτ)
    have hgy : aeval y g = 0 := by
      have := (mem_roots hg0).1 hy
      rwa [IsRoot, eval_map_algebraMap] at this
    have hconj : IsConjRoot E (τ ^ p ^ e) (y ^ p ^ e) := by
      refine isConjRoot_of_aeval_eq_zero he.isIntegral ?_
      have hdvd : g ∣ expand E (p ^ e) (minpoly E (τ ^ p ^ e)) :=
        minpoly.dvd E τ (by rw [expand_aeval, minpoly.aeval])
      obtain ⟨f, hf⟩ := hdvd
      have := congrArg (aeval y) hf
      rwa [expand_aeval, map_mul, hgy, zero_mul] at this
    have hval := absVal_aeval_eq_of_isConjRoot_henselizationIn F he hconj
      (X ^ p ^ j - C ⟨a ^ p ^ e, pow_mem haE _⟩)
    simp only [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at hval
    have hpow : ∀ x : HahnSeries ℝ κ, (x ^ p ^ e) ^ p ^ j - a ^ p ^ e = (x ^ p ^ j - a) ^ p ^ e :=
      fun x => by rw [sub_pow_expChar_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [hpow, hpow, map_pow, map_pow] at hval
    have hya : absVal (y ^ p ^ j - a) < ρ ^ p ^ j := by
      have hpe : p ^ e ≠ 0 := (pow_pos (expChar_pos k p) e).ne'
      rw [← (pow_left_inj₀ zero_le zero_le hpe).1 hval] at hτa
      exact hτa
    rw [← absVal_pow_sub_pow_lt_iff (k := k) p U y j ρ]
    exact absVal_sub_lt_of_lt ha.2.1.2 (by rwa [Valuation.map_sub_swap absVal] at hya)
  -- `g` is an open disc witness over `F^h`
  have hwit : IsOpenDiscWitness E U g :=
    ⟨hρE ▸ ha.1, minpoly.monic hτ, minpoly.natDegree_pos hτ, fun y hy => hρE ▸ hroots y hy⟩
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  obtain ⟨i, m, hm, hgm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (minpoly.natDegree_pos hτ).ne' p hp1
  have hij : i < j := by
    have : p ^ i ≤ g.natDegree := hgm ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero
      fun h0 => hm (h0 ▸ dvd_zero p))
    exact (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).1 (this.trans_lt hdeg)
  obtain ⟨c, hcE, hc⟩ := exists_frobeniusBarycentre p hwit hgm hm
  rw [hρE] at hc
  obtain ⟨c', hc'F, hcc'⟩ := exists_absVal_sub_lt_of_mem_henselizationIn hcE
    (pow_pos ha.1 (p ^ i))
  exact ha.2.2 i hij c' ⟨hc'F, absVal_sub_lt_of_lt hc hcc'⟩

/-- A root `τ ∈ Ω` of a non-zero `P ∈ F[X]` with `deg P < q` has `[F^h(τ) : F^h] < q`. -/
theorem natDegree_minpoly_henselizationIn_lt {P : Polynomial F} (hP : P ≠ 0)
    (hPq : P.natDegree < q) {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots) :
    IsIntegral (henselizationIn F) τ ∧ (minpoly (henselizationIn F) τ).natDegree < q := by
  set P' := P.map (IntermediateField.inclusion (le_henselizationIn F)).toRingHom
  have hP' : P' ≠ 0 := Polynomial.map_ne_zero hP
  have hτP : aeval τ P' = 0 := by
    have := (mem_roots (Polynomial.map_ne_zero hP)).1 hτ
    rw [IsRoot, eval_map_algebraMap] at this
    rw [aeval_def, eval₂_map]
    exact this
  have hint : IsIntegral (henselizationIn F) τ := ⟨_, (monic_mul_leadingCoeff_inv hP'),
    by rw [eval₂_mul, ← aeval_def, hτP, zero_mul]⟩
  refine ⟨hint, ((natDegree_le_of_dvd (minpoly.dvd _ τ hτP) hP').trans ?_).trans_lt hPq⟩
  rw [natDegree_map]

/-- **Corollary 16.3.3(a)**: let `Ω` be algebraically closed and `k` of characteristic `p`. Let `(a, j)` be a minimal power approximation of `U` over `F` at radius `ρ = dist(U, F)`, `q = p^j`, `b_0^q = a`, and `ψ ∈ F[X]` non-zero. For every `r > 0` with `|U^q - a| ≤ r^q` and `r < ρ`, `D(U, r) = D(b_0, r)` and `ψ` has `q m(ψ, a, r)` roots in this disc. -/
theorem IsMinimalPowerApproximation.card_roots_filter_le_eq [IsAlgClosed (HahnSeries ℝ κ)]
    [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U (distance F U) (a : HahnSeries ℝ κ) j)
    (hb : b₀ ^ p ^ j = a) {ψ : Polynomial F} (hψ : ψ ≠ 0) {r : ℝ≥0} (hr : 0 < r)
    (hUr : absVal (U ^ p ^ j - (a : HahnSeries ℝ κ)) ≤ r ^ p ^ j) (hrρ : r < distance F U) :
    (∀ z, absVal (U - z) ≤ r ↔ absVal (z - b₀) ≤ r) ∧
      Multiset.card ((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots.filter
        fun z => absVal (U - z) ≤ r) = p ^ j * macLaneDegree a (p ^ j) b₀ r ψ := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  have hUb : absVal (U - b₀) ≤ r := by
    rw [← hb, absVal_pow_sub_pow (k := k) p] at hUr
    exact (pow_le_pow_iff_left₀ zero_le zero_le hq.ne').1 hUr
  have hdisc : ∀ z, absVal (U - z) ≤ r ↔ absVal (z - b₀) ≤ r := fun z => by
    have h1 := Valuation.map_add absVal (z - U) (U - b₀)
    have h2 := Valuation.map_add absVal (U - b₀) (b₀ - z)
    rw [sub_add_sub_cancel, Valuation.map_sub_swap absVal z U] at h1
    rw [sub_add_sub_cancel, Valuation.map_sub_swap absVal b₀ z] at h2
    exact ⟨fun hz => h1.trans (max_le hz hUb), fun hz => h2.trans (max_le hUb hz)⟩
  refine ⟨hdisc, ?_⟩
  rw [Multiset.filter_congr fun z _ => hdisc z]
  refine card_roots_filter_absVal_sub_le hb hψ hr fun n τ hτ => ?_
  have hP : qAdicCoeff a (p ^ j) n ψ ≠ 0 := by
    rintro hP
    rw [hP, Polynomial.map_zero, roots_zero] at hτ
    exact Multiset.notMem_zero τ hτ
  have hPq : (qAdicCoeff a (p ^ j) n ψ).natDegree < p ^ j :=
    (natDegree_lt_iff_degree_lt hP).2 (qAdicCoeff_degree_lt hq n ψ)
  obtain ⟨hint, hdeg⟩ := natDegree_minpoly_henselizationIn_lt hP hPq hτ
  have hτU : r < absVal (U - τ) := hrρ.trans_le (ha.le_absVal_sub hint hdeg)
  exact lt_of_not_ge fun h => not_le.2 hτU ((hdisc τ).2 h)

/-- **Corollary 16.3.3(b)**: under the hypotheses of Corollary 16.3.3(a), there is `r_0 < ρ` such that for every `r` with `r_0 ≤ r`, `|U^q - a| ≤ r^q` and `r < ρ`, the polynomial `ψ` has `q m(ψ, a, r)` roots in the open disc `D^-(U, ρ)`, counted with multiplicity. -/
theorem IsMinimalPowerApproximation.exists_card_roots_filter_lt_eq [IsAlgClosed (HahnSeries ℝ κ)]
    [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U (distance F U) (a : HahnSeries ℝ κ) j)
    (hb : b₀ ^ p ^ j = a) {ψ : Polynomial F} (hψ : ψ ≠ 0) :
    ∃ r₀ < distance F U, ∀ r, r₀ ≤ r → absVal (U ^ p ^ j - (a : HahnSeries ℝ κ)) ≤ r ^ p ^ j →
      r < distance F U →
      Multiset.card ((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots.filter
        fun z => absVal (U - z) < distance F U) = p ^ j * macLaneDegree a (p ^ j) b₀ r ψ := by
  set ρ := distance F U
  set R := (ψ.map (algebraMap F (HahnSeries ℝ κ))).roots
  have hρ : 0 < ρ := ha.1
  set s := ((R.filter fun z => absVal (U - z) < ρ).map fun z => absVal (U - z)).toFinset
  have hs : s.sup id < ρ := (Finset.sup_lt_iff (by simpa using hρ)).2 fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hx)
    exact (Multiset.mem_filter.1 hz).2
  refine ⟨max (s.sup id) (ρ / 2), max_lt hs (half_lt_self hρ), fun r hr₀ hUr hrρ => ?_⟩
  have hr : 0 < r := (half_pos hρ).trans_le ((le_max_right _ _).trans hr₀)
  rw [← (ha.card_roots_filter_le_eq hb hψ hr hUr hrρ).2]
  refine congrArg _ (Multiset.filter_congr fun z hz => ⟨fun h => ?_, fun h => h.trans_lt hrρ⟩)
  exact (Finset.le_sup (f := id) (Multiset.mem_toFinset.2 (Multiset.mem_map.2
    ⟨z, Multiset.mem_filter.2 ⟨hz, h⟩, rfl⟩))).trans ((le_max_left _ _).trans hr₀)

/-- **Corollary 16.3.3(b)**, last claim: if moreover `ρ` is attained, then `pot(F, U, ψ) = q m(ψ, a, r)` for these `r`, since the disc of `(F, U)` is `D^-(U, ρ)` (Lemma 15.1.3(d)). -/
theorem IsMinimalPowerApproximation.exists_pot_eq [IsAlgClosed (HahnSeries ℝ κ)]
    [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U (distance F U) (a : HahnSeries ℝ κ) j)
    (hb : b₀ ^ p ^ j = a) {ψ : Polynomial F} (hψ : ψ ≠ 0)
    (hatt : ∃ c ∈ F, absVal (U - c) = distance F U) :
    ∃ r₀ < distance F U, ∀ r, r₀ ≤ r → absVal (U ^ p ^ j - (a : HahnSeries ℝ κ)) ≤ r ^ p ^ j →
      r < distance F U →
      pot F U ψ = p ^ j * macLaneDegree a (p ^ j) b₀ r ψ := by
  obtain ⟨r₀, hr₀, h⟩ := ha.exists_card_roots_filter_lt_eq hb hψ
  refine ⟨r₀, hr₀, fun r h1 h2 h3 => ?_⟩
  rw [← h r h1 h2 h3, pot, disc_eq_of_attained hatt]
  exact congrArg _ (Multiset.filter_congr fun z _ => Iff.rfl)

end Singularity.Monomialization
