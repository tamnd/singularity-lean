/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoReduction

/-!
# Target T5, Part T5-R: Theorem 9.31.2 and the Artin-Schreier part of Corollary 9.31.7

This module is part of Target T5 (issue #678). It proves Theorem 9.31.2, part 1, of the handbook
for all expansions with coefficients in `K_Δ`, and it reduces Corollary 9.31.7 (`AlgMaxStatement`)
to one open statement, `AlgMaxReductionStatement`.

**Theorem 9.31.2, part 1.** Let `Δ` be of odd index, `μ > λ^{M+1}` and
`c' = ∑_{t ≤ d} c'_t Ψ_M^t` with all `c'_t ∈ K_Δ`. Let `i` be odd with `3 ≤ i ≤ d`, let the
coefficient of `c'_i` at `0` be nonzero, and let `h ≥ (t - i)μ` for each term `u^h Ψ_M^t` with
`t ≥ 1`. Then `c' ∉ φ(H_Δ)`. Here the condition `h ≤ 0` of
`Singularity.T5TestTwoGeneric.not_mem_phi_of_minimizer_zero` is not needed. The proof uses the
point `g = -λ^{n_*} - ∑_l 2ˡ λ^{n_l}` of that theorem. The number `n_*` is now also chosen outside
the finite sets of Lemma 9.31.1 (`finite_coincidences_of_weights`), and this excludes the terms
with `h > 0`, as in Step 3 of the proof in the handbook. Part 2 of Theorem 9.31.2 is about the
reduction loop of Section 9.23, which is not in Lean. The Lean proof of Corollary 9.31.3 in
`Singularity.Valuation.T5TestTwoReduction` does not need it.

**The Artin-Schreier part of Corollary 9.31.7.** For `Γ₀ ⊆ Δ`, the removal lemma
`φ(H_Δ) ∩ B_Δ = φ(B_Δ) + O_{B_Δ}` (Theorem 9.31.6) holds if and only if the closure of `B_Δ` in
`H_Δ` is closed under the roots of `X² + X - c` (`ArtinSchreierClosed`). So each `y ∈ H` with
`φ(y) ∈ B` lies in the closure of `B`: this is item 5 of Theorem 9.21.16 for the roots of the
Artin-Schreier polynomials over `B`.

## Main results

* `not_mem_phi_of_deeper_level_finite`: Theorem 9.31.2, part 1, for finite `c'_t`.
* `not_mem_phi_of_deeper_level`: Theorem 9.31.2, part 1, for `c'_t ∈ K_Δ`.
* `artinSchreierClosed_of_removalLemma` and `removalLemma_of_artinSchreierClosed`: the removal
  lemma on `B_Δ` is the same as `ArtinSchreierClosed k Δ`.
* `artinSchreierClosed`: `ArtinSchreierClosed k Δ` for each `Δ` of odd index.
* `isInClosure_of_phi_mem_BD`: each `y ∈ H` with `φ(y) ∈ B` lies in the closure of `B`.
* `algMaxStatement_of_reduction`: Corollary 9.31.7 (`AlgMaxStatement`) from the open statement
  `AlgMaxReductionStatement`. That statement is the passage from Theorem 9.31.6 for all `Δ` of odd
  index to item 5 of Theorem 9.21.16. It is Proposition 9.22.7, part 6, with Theorem 9.21.16, and it
  needs henselizations, Krasner's lemma and the defect theory of Section 9.21, which are not in
  Mathlib.

Target T5 is not proved.
-/

namespace Singularity.T5TestTwoAlgMax

open Set HahnSeries Pointwise
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoRemoval
  Singularity.T5TestTwoBlock Singularity.T5TestTwoGeneric Singularity.T5TestTwoReduction

/-- The group `Γ₀` has odd index in itself. -/
theorem isOddIndex_gamma0 : IsOddIndex Gamma0 :=
  ⟨le_rfl, by rw [AddSubgroup.relIndex_self]; exact odd_one⟩

section Hahn

variable {k : Type*} [Field k]

/-! ### Valuations of sums and powers -/

theorem le_orderTop_of_support {x : HahnSeries ℝ k} {a : ℝ} (h : ∀ g ∈ x.support, a ≤ g) :
    (a : WithTop ℝ) ≤ x.orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← order_eq_orderTop_of_ne_zero hx]
  exact_mod_cast h _ (order_mem_support hx)

theorem le_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℝ k) (a : WithTop ℝ)
    (h : ∀ j ∈ s, a ≤ (f j).orderTop) : a ≤ (∑ j ∈ s, f j).orderTop :=
  Finset.sum_induction f (fun z => a ≤ z.orderTop)
    (fun _ _ hx hy => (le_min hx hy).trans min_orderTop_le_orderTop_add) (by simp) h

theorem orderTop_le_orderTop_pow {z : HahnSeries ℝ k} (hz : 0 ≤ z.orderTop) {n : ℕ} (hn : n ≠ 0) :
    z.orderTop ≤ (z ^ n).orderTop := by
  by_cases hz0 : z = 0
  · simp [hz0, zero_pow hn]
  have hne : z ^ n ≠ 0 := pow_ne_zero _ hz0
  have h0 : 0 ≤ z.order := by
    rw [← order_eq_orderTop_of_ne_zero hz0] at hz
    exact_mod_cast hz
  rw [← order_eq_orderTop_of_ne_zero hz0, ← order_eq_orderTop_of_ne_zero hne, order_pow,
    nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h2 : z.order ≤ n * z.order := by nlinarith
  exact_mod_cast h2

theorem exists_lt_orderTop_pow_two_pow {z : HahnSeries ℝ k} (hz : 0 < z.orderTop) (R : ℝ) :
    ∃ N : ℕ, (R : WithTop ℝ) < (z ^ (2 ^ N)).orderTop := by
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0]⟩
  have hzo : 0 < z.order := by
    rw [← order_eq_orderTop_of_ne_zero hz0] at hz
    exact_mod_cast hz
  obtain ⟨N, hN⟩ := exists_lt_nsmul hzo R
  refine ⟨N, ?_⟩
  have hne : z ^ (2 ^ N) ≠ 0 := pow_ne_zero _ hz0
  rw [← order_eq_orderTop_of_ne_zero hne, order_pow, nsmul_eq_mul]
  rw [nsmul_eq_mul] at hN
  have h2 : (N : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : R < ((2 ^ N : ℕ) : ℝ) * z.order := by nlinarith [mul_le_mul_of_nonneg_right h2 hzo.le]
  exact_mod_cast h3

/-! ### The Artin-Schreier map in characteristic `2` -/

theorem add_pow_two_pow [CharP k 2] (x y : HahnSeries ℝ k) (N : ℕ) :
    (x + y) ^ (2 ^ N) = x ^ (2 ^ N) + y ^ (2 ^ N) := by
  have h2 : ∀ a b : HahnSeries ℝ k, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    linear_combination (a * b) * (two_eq_zero_hahn (k := k))
  induction N with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, h2]

/-- `x = ∑_{j < N} φ(x)^{2^j} + x^{2^N}` in characteristic `2`. -/
theorem eq_sum_phi_pow [CharP k 2] (x : HahnSeries ℝ k) (N : ℕ) :
    x = ∑ j ∈ Finset.range N, phi x ^ (2 ^ j) + x ^ (2 ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hp : phi x ^ (2 ^ n) = x ^ (2 ^ (n + 1)) + x ^ (2 ^ n) := by
      rw [phi, add_pow_two_pow, ← pow_mul, ← pow_succ']
    rw [Finset.sum_range_succ, hp]
    linear_combination ih - x ^ (2 ^ (n + 1)) * (two_eq_zero_hahn (k := k))

theorem orderTop_phi_nonneg [CharP k 2] {z : HahnSeries ℝ k} (hz : 0 ≤ z.orderTop) :
    0 ≤ (phi z).orderTop :=
  (le_min (hz.trans (orderTop_le_orderTop_pow hz two_ne_zero)) hz).trans
    min_orderTop_le_orderTop_add

/-! ### The removal lemma and the closure of `B_Δ` -/

variable (k) in
/-- **The closure of `B_Δ` is closed under Artin-Schreier roots.** If `y ∈ H_Δ` and `φ(y)` lies in
the closure of `B_Δ`, then `y` lies in the closure of `B_Δ`. This is the closure form of
Proposition 9.22.7, part 5, and of item 4 of Theorem 9.21.16. -/
def ArtinSchreierClosed (Δ : AddSubgroup ℝ) : Prop :=
  ∀ y ∈ HD k Δ, IsInClosure (BD k Δ) (phi y) → IsInClosure (BD k Δ) y

/-- **The removal lemma gives Artin-Schreier closure.** Let `ν(φ(y) - b₁) > R` with `b₁ ∈ B_Δ`.
Then `b₁ ∈ φ(H_Δ) ∩ B_Δ`, so `b₁ = φ(b') + o'`. The element `x = y - b'` has `ν(φ(x)) ≥ 0`, so
`ν(x) ≥ 0`, and `x' = x - x₀` has `ν(x') > 0`. Then `x' = ∑_{j < N} φ(x')^{2^j} + x'^{2^N}` gives an
element of `B_Δ` near `y`. -/
theorem artinSchreierClosed_of_removalLemma [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ)
    (h : RemovalLemma k Δ) : ArtinSchreierClosed k Δ := by
  intro y hy hcl R
  obtain ⟨b1, hb1, hR⟩ := hcl (max R 0)
  obtain ⟨o, ho⟩ : ∃ o, o = phi y - b1 := ⟨_, rfl⟩
  rw [← ho] at hR
  have hoH : o ∈ HD k Δ := by rw [ho]; exact sub_mem (phi_mem hy) (BD_le_HD hΔ hb1)
  have ho0 : 0 < o.orderTop :=
    lt_of_le_of_lt (by exact_mod_cast le_max_right R 0) hR
  have hoR : (R : WithTop ℝ) < o.orderTop :=
    lt_of_le_of_lt (by exact_mod_cast le_max_left R 0) hR
  obtain ⟨z, hz, hzo⟩ := exists_phi_eq_of_orderTop_pos hoH ho0
  have hb1phi : b1 ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k)) ∩ (BD k Δ : Set (HahnSeries ℝ k)) :=
    ⟨⟨y - z, sub_mem hy hz, by rw [phi_sub]; linear_combination -hzo - ho⟩, hb1⟩
  obtain ⟨_, ⟨b', hb', rfl⟩, o', ⟨ho'B, ho'0⟩, hsum⟩ := h.subset hb1phi
  have hsum' : phi b' + o' = b1 := hsum
  obtain ⟨x, hx⟩ : ∃ x, x = y - b' := ⟨_, rfl⟩
  have hphix : phi x = o + o' := by
    rw [hx, phi_sub]
    linear_combination -hsum' - ho
  have hphi0 : 0 ≤ (phi x).orderTop := by
    rw [hphix]
    exact (le_min ho0.le ho'0).trans min_orderTop_le_orderTop_add
  have hx0 : 0 ≤ x.orderTop := by
    by_contra hneg
    push_neg at hneg
    have hxne : x ≠ 0 := by
      rintro rfl
      rw [orderTop_zero] at hneg
      exact absurd hneg (not_lt.2 le_top)
    have hord : x.order < 0 := by
      rw [← order_eq_orderTop_of_ne_zero hxne] at hneg
      exact_mod_cast hneg
    rw [orderTop_phi_of_neg hxne hord] at hphi0
    have : (0 : ℝ) ≤ 2 * x.order := by exact_mod_cast hphi0
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = x.coeff 0 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = x - C a := ⟨_, rfl⟩
  have hx'pos : 0 < x'.orderTop := by rw [hx', ha]; exact orderTop_sub_C_pos hx0
  have hCB : ∀ c : k, C c ∈ BD k Δ := fun c => KD_le_BD Δ (C_mem_KD c)
  obtain ⟨q, hq⟩ : ∃ q, q = o' - C (a ^ 2 + a) := ⟨_, rfl⟩
  have hqB : q ∈ BD k Δ := by rw [hq]; exact sub_mem ho'B (hCB _)
  have hphix' : phi x' = o + q := by
    rw [hx', phi_sub, hphix, hq, phi, map_add, map_pow]
    ring
  obtain ⟨N, hN⟩ := exists_lt_orderTop_pow_two_pow hx'pos R
  refine ⟨b' + C a + ∑ j ∈ Finset.range N, q ^ (2 ^ j),
    add_mem (add_mem hb' (hCB a)) (sum_mem fun j _ => pow_mem hqB _), ?_⟩
  have e := eq_sum_phi_pow x' N
  rw [hphix'] at e
  simp only [add_pow_two_pow, Finset.sum_add_distrib] at e
  have hid : y - (b' + C a + ∑ j ∈ Finset.range N, q ^ (2 ^ j)) =
      ∑ j ∈ Finset.range N, o ^ (2 ^ j) + x' ^ (2 ^ N) := by
    linear_combination e - hx' - hx
  rw [hid]
  have hS : o.orderTop ≤ (∑ j ∈ Finset.range N, o ^ (2 ^ j)).orderTop :=
    le_orderTop_sum _ _ _ fun j _ => orderTop_le_orderTop_pow ho0.le (pow_ne_zero j two_ne_zero)
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le hoR hS) hN) min_orderTop_le_orderTop_add

/-- **Artin-Schreier closure gives the removal lemma.** Let `c = φ(y) ∈ B_Δ` and `b ∈ B_Δ` with
`ν(y - b) > 0`. Then `c = φ(b) + φ(y - b)` with `ν(φ(y - b)) ≥ 0`. -/
theorem removalLemma_of_artinSchreierClosed [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    (hΔ : Gamma0 ≤ Δ) (h : ArtinSchreierClosed k Δ) : RemovalLemma k Δ := by
  refine Set.Subset.antisymm ?_ (removal_supset hΔ)
  rintro _ ⟨⟨y, hy, rfl⟩, hc⟩
  obtain ⟨b, hb, hR⟩ := h y hy (isInClosure_of_mem hc) 0
  refine ⟨phi b, ⟨b, hb, rfl⟩, phi y - phi b, ⟨sub_mem hc (phi_mem hb), ?_⟩, ?_⟩
  · rw [← phi_sub]
    exact orderTop_phi_nonneg (by exact_mod_cast hR.le)
  · show phi b + (phi y - phi b) = phi y
    ring

/-- **Theorem 9.31.6 in closure form.** For `k` algebraically closed of characteristic `2` and
`Γ₀ ⊆ Δ`, the removal lemma on `B_Δ` holds if and only if the closure of `B_Δ` is closed under
Artin-Schreier roots in `H_Δ`. -/
theorem removalLemma_iff_artinSchreierClosed [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    (hΔ : Gamma0 ≤ Δ) : RemovalLemma k Δ ↔ ArtinSchreierClosed k Δ :=
  ⟨artinSchreierClosed_of_removalLemma hΔ, removalLemma_of_artinSchreierClosed hΔ⟩

/-- `ArtinSchreierClosed k Δ` for each `Δ` of odd index, from Theorem 9.31.6. -/
theorem artinSchreierClosed [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) :
    ArtinSchreierClosed k Δ :=
  artinSchreierClosed_of_removalLemma hΔ.1 (removalLemma_of_poly hΔ.1 (removalLemmaPoly hΔ))

/-- **Item 5 of Theorem 9.21.16 for Artin-Schreier roots.** For `k` algebraically closed of
characteristic `2`, each `y ∈ H` with `φ(y) ∈ B` lies in the closure of `B`. -/
theorem isInClosure_of_phi_mem_BD [CharP k 2] [IsAlgClosed k] {y : HahnSeries ℝ k}
    (hy : y ∈ HD k Gamma0) (hφ : phi y ∈ BD k Gamma0) : IsInClosure (BD k Gamma0) y :=
  artinSchreierClosed isOddIndex_gamma0 y hy (isInClosure_of_mem hφ)

/-! ### The open step of Corollary 9.31.7 -/

variable (k) in
/-- **The open step of Corollary 9.31.7.** If Theorem 9.31.6 holds for all `Δ` of odd index, then
each element of `H` that is algebraic over `B` lies in the closure of `B` (item 5 of
Theorem 9.21.16). By `removalLemma_iff_artinSchreierClosed`, the hypothesis is the same as
`ArtinSchreierClosed k Δ` for all `Δ` of odd index, so what stays open is the passage from the
Artin-Schreier roots to all algebraic elements. In the handbook this is Proposition 9.22.7, parts 3,
5 and 6, with the equivalence of items 1, 3 and 5 of Theorem 9.21.16. Its proof needs the
henselization of `B` in `H`, Krasner's lemma, Theorem 9.21.9 (no immediate purely inseparable
extension), Corollary 9.21.10 and Propositions 9.21.11 to 9.21.15 (the odd degree part, the
reduction to an Artin-Schreier step and the defect). These are not in Mathlib, so this statement is
not proved here. -/
def AlgMaxReduction : Prop :=
  RemovalLemmaAllOdd k → AlgMaxItemFive k

/-- **The open step of Corollary 9.31.7, the full statement.** `AlgMaxReduction k` for each
algebraically closed field `k` of characteristic `2`. This is not proved here. -/
def AlgMaxReductionStatement : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k], AlgMaxReduction k

/-- Item 5 of Theorem 9.21.16 for one `k`, from `AlgMaxReduction k` and Theorem 9.31.6. -/
theorem algMaxItemFive_of_reduction [CharP k 2] [IsAlgClosed k] (h : AlgMaxReduction k) :
    AlgMaxItemFive k :=
  h fun _ hΔ => removalLemma_of_poly hΔ.1 (removalLemmaPoly hΔ)

/-- **Corollary 9.31.7 from its open step.** `AlgMaxStatement` follows from
`AlgMaxReductionStatement`, since Theorem 9.31.6 (`removalLemmaStatement`) is proved. -/
theorem algMaxStatement_of_reduction (h : AlgMaxReductionStatement) : AlgMaxStatement := by
  intro k _ _ _
  exact algMaxItemFive_of_reduction (h k)

/-! ### Theorem 9.31.2, part 1 -/

/-- **Theorem 9.31.2, part 1, for finite coefficients.** Let `Δ` be of odd index, `μ > λ^{M+1}` and
`c = ∑_{t ≤ d} E_t Ψ_M^t` with each `E_t` a finite sum of terms `u^h` with `h ∈ Δ`. Let `i ≥ 3` be
odd with `i ≤ d`, let `E_i` have a nonzero coefficient at `0`, and let `h - tμ ≥ -iμ` for each term
`u^h Ψ_M^t` with `t ≥ 1` (the condition (F-a)). Then `c ∉ φ(H_Δ)`. Unlike
`not_mem_phi_of_minimizer_zero`, the terms may have `h > 0`. The number `n_*` also avoids the
finite sets of Lemma 9.31.1, and this excludes the terms with `h > 0` at the point `g`. -/
theorem not_mem_phi_of_deeper_level_finite [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (E : ℕ → HahnSeries ℝ k) (hE : ∀ t, (E t).support.Finite) (hEΔ : ∀ t, (E t).support ⊆ Δ)
    (d M : ℕ) {μ : ℝ} (hμ : lam ^ (M + 1) < μ) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d)
    (hodd : Odd i) (hh0 : (E i).coeff 0 ≠ 0)
    (hmin : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E t).support, -(i * μ) ≤ h - t * μ) :
    expVal k E d M ∉ phi '' (HD k Δ : Set (HahnSeries ℝ k)) := by
  classical
  have hlamM : 0 < lam ^ (M + 1) := lam_pow_pos _
  have hμpos : 0 < μ := hlamM.trans hμ
  set N := Gamma0.relIndex Δ with hNdef
  have hN : 0 < N := relIndex_pos hΔ
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set H := allSupp E hE d with hH
  -- The finite sets of Lemma 9.31.1, one for each set `J` of binary digits.
  set Ebad : Set ℕ := ⋃ J ∈ ((Finset.range (d + 1)).powerset : Set (Finset ℕ)),
      {n : ℕ | ∃ h ∈ {h : ℝ | h ∈ H ∧
          (((∑ t : J, 2 ^ (t : ℕ) : ℕ) : ℝ) - 1) * lam ^ (M + 1) < h},
        ∃ m : J → ℕ, (∀ t, M < m t) ∧
          h + lam ^ n = ∑ t : J, ((2 ^ (t : ℕ) : ℕ) : ℝ) * lam ^ m t} with hEbad
  have hEbadfin : Ebad.Finite := by
    rw [hEbad]
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun J _ => ?_
    exact finite_coincidences_of_weights (fun t : J => 2 ^ (t : ℕ))
      (fun _ => Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ two_ne_zero)) M
      (fun _ => H.finite_toSet.subset fun _ hh => hh.1.1) (fun _ hh => hh.2)
  -- The choice of `n_*`.
  have hfin : {n : ℕ | -lam ^ n ∈ (H : Set ℝ)}.Finite :=
    Set.Finite.preimage (fun a _ b _ hab => lam_pow_injective (neg_inj.1 hab)) H.finite_toSet
  obtain ⟨ns, hns⟩ := ((hfin.union (Set.finite_le_nat M)).union hEbadfin).exists_notMem
  have hnsH : -lam ^ ns ∉ H := fun hc => hns (Or.inl (Or.inl hc))
  have hnsM : M < ns := by
    by_contra hc
    exact hns (Or.inl (Or.inr (not_lt.1 hc)))
  have hnsE : ns ∉ Ebad := fun hc => hns (Or.inr hc)
  have hlamΔ : lam ^ ns ∈ Δ := hΔ.1 (lam_pow_mem_gamma0 ns)
  set B : ℝ := d + ∑ x ∈ H, |x| with hB
  obtain ⟨J0, hJ0⟩ := pow_unbounded_of_one_lt (B / lam ^ ns) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ (lam_pow_pos ns)] at hJ0
  have hη : ∀ (h : ℝ) (j : ℕ), ∃ z : ℤ√2, h ∈ Δ → toR z = N * (h + 2 ^ j * lam ^ ns) := by
    intro h j
    by_cases hh : h ∈ Δ
    · obtain ⟨z, hz⟩ := mem_gamma0.1
        (IsOddIndex.natCast_mul_mem (Δ.add_mem hh (two_pow_mul_mem hlamΔ j)))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose η hηE using hη
  set C : ℝ := ∑ x ∈ H, ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)| with hC
  have hCb : ∀ x ∈ H, ∀ j ≤ J0, |conjR (η x j)| ≤ C := by
    intro x hx j hj
    calc |conjR (η x j)| ≤ ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)| :=
          Finset.single_le_sum (f := fun j => |conjR (η x j)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      _ ≤ C := Finset.single_le_sum (f := fun x => ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
  obtain ⟨R, hR⟩ := exists_block_bound N d J0 C
  set R1 := R + M + 1 with hR1
  have h0i : 0 ∈ digits i := (odd_iff_zero_mem_digits i).1 hodd
  set L := (digits i).erase 0 with hL
  have hLd : ∀ l ∈ L, l ≤ d := fun l hl => (le_of_mem_digits (Finset.mem_of_mem_erase hl)).trans hid
  have hLsum : ∑ l ∈ L, 2 ^ l = i - 1 := sum_erase_zero_digits hodd
  set n : ℕ → ℕ := fun l => 2 * (R1 * (l + 1)) with hn
  have hnR : ∀ l, R ≤ n l ∧ M < n l := fun l => by
    have : R1 ≤ R1 * (l + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos l)
    simp only [hn]
    omega
  have hngap : ∀ l ∈ L, ∀ l' ∈ L, l < l' → n l + R ≤ n l' := by
    intro l _ l' _ hll
    have : R1 * (l + 1) + R1 ≤ R1 * (l' + 1) := by
      calc R1 * (l + 1) + R1 = R1 * (l + 2) := by ring
        _ ≤ R1 * (l' + 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [hn]
    omega
  set nt : ℕ → ℕ := fun b => if b = 0 then ns else n b with hnt
  set T : ℝ := ∑ l ∈ L, 2 ^ l * lam ^ n l with hT
  set g := -lam ^ ns - T with hg
  have hTnn : 0 ≤ T := sum_tuple_nonneg L n
  have hgneg : g < 0 := by have := lam_pow_pos ns; linarith
  have hg2 : g ∉ two Δ := by
    intro hmem
    have h2 : T ∈ two Δ := two_mono hΔ.1
      (sum_two_pow_mem_two (Finset.notMem_erase 0 _) _ fun l _ => lam_pow_mem_gamma0 _)
    exact hΔ.lam_pow_not_mem_two ns (by simpa [hg] using (two Δ).neg_mem ((two Δ).add_mem hmem h2))
  -- The key claim.
  have hkey : ∀ (j : ℕ), ∀ t ≤ d, ∀ h ∈ (E t).support, ∀ m,
      IsTuple M (digits t) m (2 ^ j * g - h) →
      j = 0 ∧ t = i ∧ h = 0 ∧ ∀ b ∈ digits t, m b = nt b := by
    intro j t ht h hh m hm
    have hhΔ : h ∈ Δ := hEΔ t hh
    have hhB : |h| ≤ ∑ x ∈ H, |x| := abs_le_sum_allSupp ht hh
    have hsumS := sum_tuple_le (digits t) m
    rw [sum_digits] at hsumS
    have htd : (t : ℝ) ≤ d := by exact_mod_cast ht
    have hrelR : ∑ b ∈ digits t, (2 : ℝ) ^ b * lam ^ m b = h - 2 ^ j * g := by linarith [hm.2]
    have hjJ : j ≤ J0 := by
      by_contra hj
      push Not at hj
      have h2 : (2 : ℝ) ^ J0 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj.le
      have h3 : 2 ^ j * g ≤ -(2 ^ j * lam ^ ns) := by
        have : g ≤ -lam ^ ns := by linarith
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      have h5 : B < 2 ^ j * lam ^ ns :=
        lt_of_lt_of_le hJ0 (mul_le_mul_of_nonneg_right h2 (lam_pow_pos ns).le)
      have h6 := neg_abs_le h
      linarith
    have hrelZ : ∑ b ∈ digits t, ((N * 2 ^ b : ℕ) : ℤ√2) * lamZ ^ m b -
        ∑ l ∈ L, ((N * 2 ^ (l + j) : ℕ) : ℤ√2) * lamZ ^ n l = η h j := by
      apply toR_injective
      rw [hηE h j hhΔ, map_sub, toR_tuple N (digits t) m (fun b => b),
        toR_tuple N L n (fun l => l + j)]
      have : ∑ l ∈ L, (2 : ℝ) ^ (l + j) * lam ^ n l = 2 ^ j * T := by
        rw [hT, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, hrelR, hg]
      ring
    obtain ⟨J', hJ'S, hJ'sum, hJ'le, hJ'eq⟩ := hR L n hLd (fun l _ => (hnR l).1)
      hngap (digits t) m j (η h j) hN (fun b hb => (le_of_mem_digits hb).trans ht) hjJ
      (hCb h (mem_allSupp ht hh) j hjJ) hrelZ
    rw [sum_digits, hLsum] at hJ'le hJ'eq
    set σ := ∑ b ∈ J', 2 ^ b with hσ
    have hJ'R : ∑ b ∈ J', (2 : ℝ) ^ b * lam ^ m b = h + 2 ^ j * lam ^ ns := by
      have := congrArg toR hJ'sum
      rw [toR_tuple N J' m (fun b => b), hηE h j hhΔ] at this
      exact mul_left_cancel₀ hNR.ne' this
    have hJ'up : ∑ b ∈ J', (2 : ℝ) ^ b * lam ^ m b ≤ (σ : ℝ) * lam ^ (M + 1) :=
      sum_tuple_le_mul M J' m fun b hb => hm.1 b (hJ'S hb)
    have hσt : (σ : ℝ) + 2 ^ j * ((i : ℝ) - 1) ≤ t := by
      have h1 : ((σ + 2 ^ j * (i - 1) : ℕ) : ℝ) ≤ t := by exact_mod_cast hJ'le
      push_cast [Nat.cast_sub (show 1 ≤ i by omega)] at h1
      linarith
    have hi3R : (3 : ℝ) ≤ i := by exact_mod_cast hi3
    -- `1 ≤ t`.
    have ht1 : 1 ≤ t := by
      have : 1 ≤ 2 ^ j * (i - 1) := Nat.one_le_iff_ne_zero.2 (by
        apply mul_ne_zero (by positivity); omega)
      omega
    have hmin' := hmin t ht1 ht h hh
    -- `j = 0`: otherwise `h ≥ (σ + 1)μ` is too large.
    have hj0 : j = 0 := by
      by_contra hj
      have h2 : (2 : ℝ) ≤ 2 ^ j := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 hj)
      have h3 : (σ : ℝ) + 1 ≤ t - i := by
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ (i : ℝ) - 1)]
      have h4 : ((σ : ℝ) + 1) * μ ≤ h := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hμpos.le]
      have h5 : ((σ : ℝ) + 1) * lam ^ (M + 1) < ((σ : ℝ) + 1) * μ :=
        mul_lt_mul_of_pos_left hμ (by positivity)
      have h6 : 0 < (2 : ℝ) ^ j * lam ^ ns := mul_pos (by positivity) (lam_pow_pos ns)
      linarith
    subst hj0
    simp only [pow_zero, one_mul] at hJ'R hJ'le hJ'eq hσt
    -- `h ≥ (σ - 1)μ`.
    have hσh : ((σ : ℝ) - 1) * μ ≤ h := by
      have h3 : (σ : ℝ) - 1 ≤ t - i := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h3 hμpos.le]
    rcases Nat.eq_zero_or_pos σ with hσz | hσpos
    · -- `σ = 0` gives `h = -λ^{n_*}`, which is not an exponent.
      exfalso
      have hJ'e : J' = ∅ := by
        by_contra hne
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hne
        have : 2 ^ b ≤ σ :=
          Finset.single_le_sum (f := fun b => 2 ^ b) (fun _ _ => Nat.zero_le _) hb
        have : 0 < 2 ^ b := pow_pos (by norm_num) b
        omega
      rw [hJ'e, Finset.sum_empty] at hJ'R
      exact hnsH (by rw [show -lam ^ ns = h by linarith]; exact mem_allSupp ht hh)
    by_cases hhpos : 0 < h
    · -- `h > 0` puts `n_*` in one of the finite sets of Lemma 9.31.1.
      exfalso
      apply hnsE
      have hJ'mem : J' ∈ ((Finset.range (d + 1)).powerset : Set (Finset ℕ)) :=
        Finset.mem_coe.2 (Finset.mem_powerset.2 fun b hb =>
          Finset.mem_range.2 (Nat.lt_succ_of_le ((le_of_mem_digits (hJ'S hb)).trans ht)))
      have hs : (∑ t : J', 2 ^ (t : ℕ)) = σ := Finset.sum_coe_sort J' (fun b => 2 ^ b)
      have hlt : (((∑ t : J', 2 ^ (t : ℕ) : ℕ) : ℝ) - 1) * lam ^ (M + 1) < h := by
        rw [hs]
        rcases Nat.lt_or_ge σ 2 with hlt2 | hge2
        · have h1 : σ = 1 := by omega
          rw [h1]
          push_cast
          linarith
        · have hσ2 : (2 : ℝ) ≤ σ := by exact_mod_cast hge2
          have := mul_lt_mul_of_pos_left hμ (by linarith : (0 : ℝ) < σ - 1)
          linarith
      have heq : h + lam ^ ns = ∑ t : J', ((2 ^ (t : ℕ) : ℕ) : ℝ) * lam ^ m t := by
        have e : ∑ t : J', ((2 ^ (t : ℕ) : ℕ) : ℝ) * lam ^ m t =
            ∑ b ∈ J', ((2 ^ b : ℕ) : ℝ) * lam ^ m b :=
          Finset.sum_coe_sort J' (fun b => ((2 ^ b : ℕ) : ℝ) * lam ^ m b)
        rw [e]
        push_cast
        linarith
      rw [hEbad]
      exact Set.mem_iUnion₂.2 ⟨J', hJ'mem, h, ⟨mem_allSupp ht hh, hlt⟩, fun b => m b,
        fun b => hm.1 b (hJ'S b.2), heq⟩
    · -- `h ≤ 0` forces `σ = 1`, `t = i`, `h = 0`, `J' = {0}` and the tuple `nt`.
      push_neg at hhpos
      have hσo : σ = 1 := by
        by_contra hne
        have hσ2 : (2 : ℝ) ≤ σ := by exact_mod_cast (by omega : 2 ≤ σ)
        nlinarith [mul_le_mul_of_nonneg_right hσ2 hμpos.le]
      have htI : t = i := by
        have h1 : (t : ℝ) ≤ i := by
          by_contra hc
          push_neg at hc
          have := mul_pos (sub_pos.2 hc) hμpos
          nlinarith
        have h2 : t ≤ i := by exact_mod_cast h1
        omega
      have hh0' : h = 0 := by
        rw [htI] at hmin'
        linarith
      have hJ'e : J' = {0} := by
        have := digits_sum J'
        rw [← hσ, hσo] at this
        rw [← this]
        simpa using digits_sum {0}
      rw [hJ'e, Finset.sum_singleton, pow_zero, one_mul, hh0', zero_add] at hJ'R
      have hm0 : m 0 = ns := lam_pow_injective hJ'R
      refine ⟨rfl, htI, hh0', fun b hb => ?_⟩
      by_cases hb0 : b = 0
      · rw [hb0, hm0]
        simp [hnt]
      · have heq : σ + (i - 1) = t := by omega
        obtain ⟨l, hl, hbl, hml⟩ := hJ'eq heq b hb (by rw [hJ'e, Finset.mem_singleton]; exact hb0)
        rw [add_zero] at hbl
        rw [hml, ← hbl]
        simp [hnt, hb0]
  have htup : IsTuple M (digits i) nt (g - 0) := by
    refine ⟨fun b _ => ?_, ?_⟩
    · by_cases hb0 : b = 0
      · simp [hnt, hb0, hnsM]
      · simp only [hnt, hb0, if_false]
        exact (hnR b).2
    · rw [sub_zero, hg, hT, ← Finset.add_sum_erase (digits i) _ h0i]
      simp only [hnt, if_true, pow_zero, one_mul]
      rw [neg_add, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_neg (Finset.ne_of_mem_erase hl)]
  refine not_mem_phi_HD_of_ray hgneg hg2 ?_ fun j => ?_
  · rw [coeff_expVal_eq E hE d M g hid nt htup fun t ht h hh m hm => ?_]
    · exact hh0
    · have := hkey 0 t ht h hh m (by simpa using hm)
      exact this.2
  · refine coeff_expVal_eq_zero E hE d M _ fun t ht h hh m hm => ?_
    exact absurd (hkey (j + 1) t ht h hh m hm).1 (Nat.succ_ne_zero j)

/-- **Theorem 9.31.2, part 1 (the deeper level).** Let `Δ` be of odd index, `μ > λ^{M+1}` and
`c' = ∑_{t ≤ d} c'_t Ψ_M^t` with all `c'_t ∈ K_Δ`. Let `i ≥ 3` be odd with `i ≤ d`, let the
coefficient of `c'_i` at `0` be nonzero, and let `h ≥ (t - i)μ` for each term `u^h Ψ_M^t` with
`t ≥ 1` (the condition (F-a)). Then `c' ∉ φ(H_Δ)`. The terms of the `c'_t` at the points
`h ≥ d + 1` give an element of `H_Δ` of positive value, which lies in `φ(H_Δ)`, and the rest is
`not_mem_phi_of_deeper_level_finite`. -/
theorem not_mem_phi_of_deeper_level [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (E : ℕ → HahnSeries ℝ k) (hEK : ∀ t, E t ∈ KD k Δ) (d M : ℕ) {μ : ℝ}
    (hμ : lam ^ (M + 1) < μ) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d) (hodd : Odd i)
    (hh0 : (E i).coeff 0 ≠ 0)
    (hmin : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E t).support, -(i * μ) ≤ h - t * μ) :
    expVal k E d M ∉ phi '' (HD k Δ : Set (HahnSeries ℝ k)) := by
  have hfin : ∀ t, ((E t).support ∩ Iio ((d : ℝ) + 1)).Finite :=
    fun t => isLocFin_support_of_mem_KD (hEK t) _
  set E' : ℕ → HahnSeries ℝ k := fun t => fset _ (hfin t) (E t).coeff with hE'
  have hE'sub : ∀ t, (E' t).support ⊆ (E t).support := fun t =>
    (support_fset_subset _ _).trans inter_subset_left
  have hcoeff : ∀ t g, g < (d : ℝ) + 1 → (E' t).coeff g = (E t).coeff g := by
    intro t g hg
    by_cases hgs : g ∈ (E t).support
    · exact coeff_fset_of_mem _ _ ⟨hgs, hg⟩
    · have h0 : (E t).coeff g = 0 := not_not.1 fun hc => hgs ((mem_support _ _).2 hc)
      rw [h0]
      exact coeff_fset_of_not_mem _ _ fun hc => hgs hc.1
  have hE'fin : ∀ t, (E' t).support.Finite := fun t => (hfin t).subset (support_fset_subset _ _)
  have hE'Δ : ∀ t, (E' t).support ⊆ Δ := fun t =>
    (hE'sub t).trans (mem_HD.1 (KD_le_HD Δ (hEK t)))
  have hh0' : (E' i).coeff 0 ≠ 0 := by
    rw [hcoeff i 0 (by positivity)]
    exact hh0
  have hmin' : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E' t).support, -(i * μ) ≤ h - t * μ :=
    fun t ht1 htd h hh => hmin t ht1 htd h (hE'sub t hh)
  have hfinite := not_mem_phi_of_deeper_level_finite hΔ E' hE'fin hE'Δ d M hμ hi3 hid hodd hh0'
    hmin'
  -- The difference has positive value.
  have hPsiH : Psi k M ∈ HD k Δ := BD_le_HD hΔ.1 (Psi_mem_BD hΔ.1 M)
  have hEH : ∀ t, E t ∈ HD k Δ := fun t => KD_le_HD Δ (hEK t)
  have hE'H : ∀ t, E' t ∈ HD k Δ := fun t => mem_HD.2 (hE'Δ t)
  have hdiff : expVal k E d M - expVal k E' d M =
      ∑ t ∈ Finset.range (d + 1), (E t - E' t) * Psi k M ^ t := by
    simp only [expVal, ← Finset.sum_sub_distrib, sub_mul]
  have hdH : expVal k E d M - expVal k E' d M ∈ HD k Δ := by
    rw [hdiff]
    exact sum_mem fun t _ => mul_mem (sub_mem (hEH t) (hE'H t)) (pow_mem hPsiH _)
  have hd0 : 0 < (expVal k E d M - expVal k E' d M).orderTop := by
    rw [hdiff]
    refine lt_of_lt_of_le
      (by exact_mod_cast (zero_lt_one : (0 : ℝ) < 1) : (0 : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ))
      (le_orderTop_sum _ _ _ fun t ht => le_orderTop_of_support fun g hg => ?_)
    have htd : (t : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hg
    have ha' : (d : ℝ) + 1 ≤ a := by
      by_contra hlt
      push_neg at hlt
      exact (mem_support _ _).1 ha (by rw [coeff_sub, hcoeff t a hlt, sub_self])
    have hb' : (t : ℝ) * -lam ^ (M + 1) ≤ b :=
      sumPow_subset_Ici (support_Psi_subset M) t (support_pow_subset _ t hb)
    have hl1 : lam ^ (M + 1) ≤ 1 := pow_le_one₀ lam_pos.le lam_lt_one.le
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith [mul_le_mul_of_nonneg_left hl1 ht0]
  rintro ⟨y, hy, hyc⟩
  obtain ⟨z, hz, hzd⟩ := exists_phi_eq_of_orderTop_pos hdH hd0
  refine hfinite ⟨y - z, sub_mem hy hz, ?_⟩
  rw [phi_sub, hyc, hzd]
  ring

end Hahn

end Singularity.T5TestTwoAlgMax
