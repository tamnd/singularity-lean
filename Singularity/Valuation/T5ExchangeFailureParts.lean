/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailureHahn

/-!
# Parts of Theorem 9.71.8 for the field `F_ex`, for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). The file `Singularity.Valuation.T5ExchangeFailureHahn` reduces the existence of the field `F_ex` of Setting 9.71.6 to six named statements. This file proves one of them, and parts of a second one.

## Main results

* `exists_lim_of_le`: a sequence of Hahn series whose differences `aᵢ₊₁ - aᵢ` have orders at least `bᵢ`, for an increasing sequence `bᵢ`, has a limit `t` with `ν(t - aᵢ) ≥ bᵢ`.
* `exists_add_map_eq`: if an additive map `L` raises the order of each element of order at least `β` by at least `δ > 0`, then `y + L y = y₀` has a solution with `ν(y - y₀) ≥ β + δ`.
* `FexData.orderTop_Bop`: the map `Bₙ,ⱼ = Aₙ₋ⱼ₊₁ ∘ ⋯ ∘ Aₙ` raises the order of an element of order `c > κₙ` by exactly `j`, for `Aᵢ(X) = X^{qᵢ} - zX`.
* `FexSetting.reverseApproximation_of` and `reverseApproximation_holds`: **Theorem 9.71.8, part 6.** For `n ≥ 1` there is `bₙ` algebraic over `U = k(x, t₂)` with `ν(t₁ - bₙ) = n + θₙ + σₙ₊₁`. This discharges the named statement `ReverseApproximation`.

## The proof of part 6

This is Step 8 of the proof of Theorem 9.71.8. We do not compute the polynomials `Dₙ`, `Rₙ` and `Sₙ,ⱼ` of the handbook. We use only that each `Aᵢ` is additive, since `qᵢ` is a power of `p`.

* Let `Pⱼ` be the polynomial over `U` with `Pⱼ(sₙ) = sₙ₋ⱼ` (`FexData.SP`), so `P₀ = X` and `Pⱼ₊₁ = Aₙ₋ⱼ(Pⱼ) + cₙ₋ⱼ`. Then `Pⱼ(y + w) = Pⱼ(y) + Bₙ,ⱼ(w)`.
* Let `R = ∑_{j<n} mⱼ Pₙ₋₁₋ⱼ`, so `R(sₙ) = aₙ`. The map `D(w) = R(sₙ + w) - aₙ` is additive. Its linear part is `mₙ₋₁ w`, and the other terms raise the order by more.
* By `exists_add_map_eq` there is `v` with `D(v) = t₂ - aₙ` and `ν(v) = ν(t₂ - aₙ) - ν(mₙ₋₁) = θₙ + σₙ₊₁`. So `r = sₙ + v` is a root of `R - t₂`, a non-zero polynomial over `U`, and `bₙ = Pₙ(r)` is algebraic over `U`.
* `t₁ - bₙ = Pₙ(sₙ) - Pₙ(r) = -Bₙ,ₙ(v)` has order `ν(v) + n`.

## References

* The handbook, Volume 9, Section 9.71 (Setting 9.71.6 and Theorem 9.71.8).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure

universe u

/-! ### Limits and fixed points in the Hahn field -/

section Limit

variable {k : Type*} [Field k]

theorem eq_zero_of_forall_le_orderTop {x : HahnSeries ℝ k}
    (h : ∀ R : ℝ, (R : WithTop ℝ) ≤ x.orderTop) : x = 0 := by
  by_contra hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hx)
  have h1 := h (r + 1)
  rw [← hr, WithTop.coe_le_coe] at h1
  linarith

theorem le_orderTop_finset_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℝ k) {a : WithTop ℝ}
    (h : ∀ i ∈ s, a ≤ (f i).orderTop) : a ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (le_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) min_orderTop_le_orderTop_add

theorem le_orderTop_of_sub {x y : HahnSeries ℝ k} {a : WithTop ℝ} (h1 : a ≤ (x - y).orderTop)
    (h2 : a ≤ y.orderTop) : a ≤ x.orderTop := by
  rw [← sub_add_cancel x y]
  exact le_trans (le_min h1 h2) min_orderTop_le_orderTop_add

/-- **A limit in the Hahn field.** If `ν(aᵢ₊₁ - aᵢ) ≥ bᵢ` for an increasing sequence `bᵢ`, then there is `t` with `ν(t - aᵢ) ≥ bᵢ` for each `i`. Below `bᵢ` the limit agrees with `aᵢ`. -/
theorem exists_lim_of_le (a : ℕ → HahnSeries ℝ k) (b : ℕ → ℝ) (hb : Monotone b)
    (h : ∀ i, (b i : WithTop ℝ) ≤ (a (i + 1) - a i).orderTop) :
    ∃ t : HahnSeries ℝ k, ∀ i, (b i : WithTop ℝ) ≤ (t - a i).orderTop := by
  classical
  have hst : ∀ n m : ℕ, n ≤ m → ∀ e : ℝ, e < b n → (a m).coeff e = (a n).coeff e := by
    intro n m hnm e he
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have h0 : (a (m + 1) - a m).coeff e = 0 :=
        coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 (he.trans_le (hb hm))).trans_le (h m))
      rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
      rw [h0, ih]
  let cf : ℝ → k := fun e => if hx : ∃ n, e < b n then (a (Nat.find hx)).coeff e else 0
  have hcf : ∀ (n : ℕ) (e : ℝ), e < b n → cf e = (a n).coeff e := by
    intro n e he
    have hx : ∃ n, e < b n := ⟨n, he⟩
    simp only [cf, dite_eq_left hx]
    exact (hst _ _ (Nat.find_min' hx he) e (Nat.find_spec hx)).symm
  have hcf0 : ∀ e : ℝ, (¬ ∃ n, e < b n) → cf e = 0 := fun e he => by simp only [cf, dite_eq_right he]
  refine ⟨{ coeff := cf, isPWO_support' := ?_ }, fun i => ?_⟩
  · refine Set.IsWF.isPWO ?_
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    by_cases hex : ∃ n, f 0 < b n
    · obtain ⟨n, hn⟩ := hex
      have hall : ∀ i, f i ∈ (a n).support := fun i => by
        have hi : cf (f i) ≠ 0 := hmem i
        rwa [hcf n (f i) ((hf.antitone (Nat.zero_le i)).trans_lt hn)] at hi
      exact (Set.isWF_iff_no_descending_seq.1 (a n).isWF_support) f hf hall
    · exact (hmem 0) (hcf0 _ hex)
  · rw [le_orderTop_iff_forall]
    intro j hj
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    exact hcf i j (WithTop.coe_lt_coe.1 hj)

/-- **A fixed point.** If the additive map `L` sends each `w` with `ν(w) ≥ c ≥ β` to an element of order at least `c + δ`, with `δ > 0`, then for `ν(y₀) ≥ β` there is `y` with `y + L y = y₀` and `ν(y - y₀) ≥ β + δ`. We take the limit of `y₀, y₀ - L y₀, y₀ - L(y₀ - L y₀), …`. -/
theorem exists_add_map_eq (L : HahnSeries ℝ k →+ HahnSeries ℝ k) {β δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ (w : HahnSeries ℝ k) (c : ℝ), β ≤ c → (c : WithTop ℝ) ≤ w.orderTop →
      ((c + δ : ℝ) : WithTop ℝ) ≤ (L w).orderTop)
    (y₀ : HahnSeries ℝ k) (hy₀ : (β : WithTop ℝ) ≤ y₀.orderTop) :
    ∃ y, y + L y = y₀ ∧ ((β + δ : ℝ) : WithTop ℝ) ≤ (y - y₀).orderTop := by
  obtain ⟨y, hy0, hys⟩ : ∃ y : ℕ → HahnSeries ℝ k, y 0 = y₀ ∧ ∀ i, y (i + 1) = y₀ - L (y i) :=
    ⟨fun i => Nat.rec y₀ (fun _ z => y₀ - L z) i, rfl, fun _ => rfl⟩
  have hb : Monotone fun i : ℕ => β + (i + 1) * δ := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp only
    nlinarith
  have hβ : ∀ i : ℕ, β ≤ β + (i + 1) * δ := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have hd : ∀ i : ℕ, ((β + (i + 1) * δ : ℝ) : WithTop ℝ) ≤ (y (i + 1) - y i).orderTop := by
    intro i
    induction i with
    | zero =>
      rw [hys, hy0, sub_sub_cancel_left, orderTop_neg]
      simpa using hL y₀ β le_rfl hy₀
    | succ i ih =>
      have he : y (i + 1 + 1) - y (i + 1) = -L (y (i + 1) - y i) := by
        simp only [hys, map_sub]
        abel
      rw [he, orderTop_neg]
      refine le_trans (le_of_eq ?_) (hL _ _ (hβ i) ih)
      rw [WithTop.coe_eq_coe]
      push_cast
      ring
  obtain ⟨t, ht⟩ := exists_lim_of_le y _ hb hd
  have hlim : t + L t - y₀ = 0 := by
    apply eq_zero_of_forall_le_orderTop
    intro R
    obtain ⟨i, hi⟩ := exists_nat_ge ((R - β) / δ)
    have hRi : R ≤ β + (i + 1) * δ := by
      rw [div_le_iff₀ hδ] at hi
      nlinarith
    have he : t + L t - y₀ = (t - y (i + 1)) + L (t - y i) := by
      rw [hys, map_sub]
      abel
    rw [he]
    refine le_trans (le_min ?_ ?_) min_orderTop_le_orderTop_add
    · refine le_trans (WithTop.coe_le_coe.2 ?_) (ht (i + 1))
      push_cast
      linarith
    · refine le_trans (WithTop.coe_le_coe.2 ?_) (hL _ _ (hβ i) (ht i))
      linarith
  refine ⟨t, sub_eq_zero.1 hlim, ?_⟩
  have h0 := ht 0
  rw [hy0] at h0
  simpa using h0

end Limit

/-! ### Monomials with exponents in `Γ` -/

section Monomials

variable {k : Type*} [Field k]

/-- An intermediate field that contains `x₁ = t` and `x₂ = t^{√2}` contains `t^g` for each `g ∈ Γ`. -/
theorem single_mem_of_mem_gam (E : IntermediateField k (HahnSeries ℝ k)) (h0 : xM k 0 ∈ E)
    (h1 : xM k 1 ∈ E) {g : ℝ} (hg : g ∈ gam) : single g (1 : k) ∈ E := by
  induction hg using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simpa [xM, gamma] using h1
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simpa [xM, gamma] using h0
  | zero =>
    rw [single_zero_one]
    exact one_mem E
  | add x y _ _ hx hy =>
    have h := mul_mem hx hy
    rwa [single_mul_single, mul_one] at h
  | neg x _ hx =>
    rw [single_neg_one']
    exact inv_mem hx

end Monomials

/-! ### The maps `Aᵢ` and `Bₙ,ⱼ` and the polynomials `Pⱼ` -/

namespace FexData

variable {p : ℕ} {k : Type u} [Field k] [CharP k p] (D : FexData p k)

omit [CharP k p] in
theorem qn_eq_pow (i : ℕ) : qn D.q₁ i = p ^ (D.r * 2 ^ (i - 1)) := by
  rw [qn, D.q₁_eq, ← pow_mul]

theorem charP_hahn : CharP (HahnSeries ℝ k) p :=
  charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective p

omit [CharP k p] in
theorem two_le_qn (i : ℕ) : 2 ≤ qn D.q₁ i := le_trans (by norm_num) (D.le_q₁.trans (le_qn _ i))

/-- The power `y ↦ y^{qᵢ}` is additive, since `qᵢ` is a power of `p`. -/
theorem frob_add (i : ℕ) (y w : HahnSeries ℝ k) :
    (y + w) ^ qn D.q₁ i = y ^ qn D.q₁ i + w ^ qn D.q₁ i := by
  have : Fact p.Prime := ⟨D.prime_of⟩
  have : CharP (HahnSeries ℝ k) p := charP_hahn
  rw [D.qn_eq_pow, add_pow_char_pow]

/-- The additive map `Aᵢ(y) = y^{qᵢ} - zy` of Setting 9.71.6, (c). -/
noncomputable def Aop (i : ℕ) : HahnSeries ℝ k →+ HahnSeries ℝ k where
  toFun y := y ^ qn D.q₁ i - xM k 0 * y
  map_zero' := by
    rw [zero_pow (by have := D.two_le_qn i; omega), mul_zero, sub_zero]
  map_add' y w := by
    rw [D.frob_add]
    ring

theorem Aop_apply (i : ℕ) (y : HahnSeries ℝ k) : D.Aop i y = y ^ qn D.q₁ i - xM k 0 * y := rfl

/-- The additive map `Bₙ,ⱼ = Aₙ₋ⱼ₊₁ ∘ ⋯ ∘ Aₙ`, with `Bₙ,₀ = id`. -/
noncomputable def Bop (n : ℕ) : ℕ → (HahnSeries ℝ k →+ HahnSeries ℝ k)
  | 0 => AddMonoidHom.id _
  | j + 1 => (D.Aop (n - j)).comp (Bop n j)

theorem Bop_zero (n : ℕ) (w : HahnSeries ℝ k) : D.Bop n 0 w = w := rfl

theorem Bop_succ (n j : ℕ) (w : HahnSeries ℝ k) : D.Bop n (j + 1) w = D.Aop (n - j) (D.Bop n j w) :=
  rfl

omit [CharP k p] in
theorem orderTop_neg_z : (-xM k 0 : HahnSeries ℝ k).orderTop = ((1 : ℝ) : WithTop ℝ) := by
  rw [orderTop_neg, orderTop_xM_zero]

omit [CharP k p] in
theorem le_orderTop_z_pow_mul {w : HahnSeries ℝ k} {c : ℝ} (hw : (c : WithTop ℝ) ≤ w.orderTop)
    (j : ℕ) : ((c + j : ℝ) : WithTop ℝ) ≤ ((-xM k 0) ^ j * w).orderTop := by
  rw [orderTop_mul, orderTop_pow_of_eq orderTop_neg_z j, mul_one, add_comm c, WithTop.coe_add]
  exact add_le_add le_rfl hw

/-- **The error of the linear part.** If `ν(w) ≥ c > 0` and `(qₙ - 1)c ≥ 1 + d` with `0 < d ≤ c`, then `ν(Bₙ,ⱼ(w) - (-z)^j w) ≥ c + j + d`. -/
theorem le_orderTop_Bop_sub (n : ℕ) {w : HahnSeries ℝ k} {c d : ℝ} (hd : 0 < d) (hdc : d ≤ c)
    (hq : 1 + d ≤ ((qn D.q₁ n : ℝ) - 1) * c) (hw : (c : WithTop ℝ) ≤ w.orderTop) (j : ℕ) :
    ((c + j + d : ℝ) : WithTop ℝ) ≤ (D.Bop n j w - (-xM k 0) ^ j * w).orderTop := by
  induction j with
  | zero =>
    rw [Bop_zero, pow_zero, one_mul, sub_self, orderTop_zero]
    exact le_top
  | succ j ih =>
    have hid : D.Bop n (j + 1) w - (-xM k 0) ^ (j + 1) * w =
        D.Bop n j w ^ qn D.q₁ (n - j) - xM k 0 * (D.Bop n j w - (-xM k 0) ^ j * w) := by
      rw [Bop_succ, Aop_apply]
      ring
    have hB : ((c + j : ℝ) : WithTop ℝ) ≤ (D.Bop n j w).orderTop :=
      le_orderTop_of_sub (le_trans (WithTop.coe_le_coe.2 (by linarith)) ih)
        (le_orderTop_z_pow_mul hw j)
    rw [hid]
    refine le_trans (le_min ?_ ?_) min_orderTop_le_orderTop_sub
    · refine le_trans ?_ (le_orderTop_pow hB (le_trans (by norm_num) (D.two_le_qn _)))
      rw [WithTop.coe_le_coe]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Nat.sub_zero, Nat.cast_zero, add_zero, zero_add, Nat.cast_one]
        nlinarith
      · have h2 : (2 : ℝ) ≤ qn D.q₁ (n - j) := by exact_mod_cast D.two_le_qn _
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have h3 : 0 ≤ ((qn D.q₁ (n - j) : ℝ) - 2) * (c + j) :=
          mul_nonneg (by linarith) (by linarith)
        push_cast
        nlinarith
    · rw [orderTop_mul, orderTop_xM_zero]
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl ih)
      rw [← WithTop.coe_add, WithTop.coe_eq_coe]
      push_cast
      ring

theorem le_orderTop_Bop (n : ℕ) {w : HahnSeries ℝ k} {c d : ℝ} (hd : 0 < d) (hdc : d ≤ c)
    (hq : 1 + d ≤ ((qn D.q₁ n : ℝ) - 1) * c) (hw : (c : WithTop ℝ) ≤ w.orderTop) (j : ℕ) :
    ((c + j : ℝ) : WithTop ℝ) ≤ (D.Bop n j w).orderTop :=
  le_orderTop_of_sub (le_trans (WithTop.coe_le_coe.2 (by linarith))
    (D.le_orderTop_Bop_sub n hd hdc hq hw j)) (le_orderTop_z_pow_mul hw j)

/-- **`Bₙ,ⱼ` raises the order by `j`**: if `ν(w) = c` with `(qₙ - 1)c > 1`, that is `c > κₙ`, then `ν(Bₙ,ⱼ(w)) = c + j`. -/
theorem orderTop_Bop (n : ℕ) {w : HahnSeries ℝ k} {c : ℝ} (hc : 1 < ((qn D.q₁ n : ℝ) - 1) * c)
    (hc0 : 0 < c) (hw : w.orderTop = c) (j : ℕ) :
    (D.Bop n j w).orderTop = ((c + j : ℝ) : WithTop ℝ) := by
  have hd : 0 < min c (((qn D.q₁ n : ℝ) - 1) * c - 1) := lt_min hc0 (by linarith)
  have h := D.le_orderTop_Bop_sub n hd (min_le_left _ _)
    (by linarith [min_le_right c (((qn D.q₁ n : ℝ) - 1) * c - 1)]) hw.ge j
  have hzw : ((-xM k 0) ^ j * w).orderTop = ((c + j : ℝ) : WithTop ℝ) := by
    rw [orderTop_mul, orderTop_pow_of_eq orderTop_neg_z j, hw, ← WithTop.coe_add, mul_one,
      add_comm]
  have hlt : ((-xM k 0) ^ j * w).orderTop < (D.Bop n j w - (-xM k 0) ^ j * w).orderTop := by
    rw [hzw]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) h
  rw [← sub_add_cancel (D.Bop n j w) ((-xM k 0) ^ j * w), add_comm, orderTop_add_eq_left hlt, hzw]

omit [CharP k p] in
theorem θ_le_half {i : ℕ} (hi : 1 ≤ i) : D.θ i ≤ 1 / 2 := by
  have h := D.θ_lt i hi
  have hq := D.sixteen_le_qn i
  have h1 : kap D.q₁ i ≤ 1 / 15 := by
    rw [kap]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 1 / (qn D.q₁ i : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hq
  linarith

omit [CharP k p] in
theorem orderTop_mn (θ : ℕ → ℝ) (j : ℕ) :
    (mn k θ j).orderTop = ((∑ i ∈ Finset.range j, θ (i + 1) : ℝ) : WithTop ℝ) := by
  rw [mn]
  exact orderTop_single_one _

/-- The non-linear part `N(w) = ∑_{j < n-1} mⱼ Bₙ,ₙ₋₁₋ⱼ(w)` of the map `D`. -/
noncomputable def Nop (n : ℕ) : HahnSeries ℝ k →+ HahnSeries ℝ k :=
  ∑ j ∈ Finset.range (n - 1), (AddMonoidHom.mulLeft (mn k D.θ j)).comp (D.Bop n (n - 1 - j))

theorem Nop_apply (n : ℕ) (w : HahnSeries ℝ k) :
    D.Nop n w = ∑ j ∈ Finset.range (n - 1), mn k D.θ j * D.Bop n (n - 1 - j) w := by
  simp [Nop]

/-- **The non-linear part is small**: if `ν(w) ≥ c > κₙ`, then `ν(N(w)) ≥ θ₁ + ⋯ + θₙ₋₁ + c + 1/2`. -/
theorem le_orderTop_Nop (n : ℕ) {w : HahnSeries ℝ k} {c : ℝ}
    (hc : 1 < ((qn D.q₁ n : ℝ) - 1) * c) (hc0 : 0 < c) (hw : (c : WithTop ℝ) ≤ w.orderTop) :
    (((∑ i ∈ Finset.range (n - 1), D.θ (i + 1)) + c + 1 / 2 : ℝ) : WithTop ℝ) ≤
      (D.Nop n w).orderTop := by
  have hd : 0 < min c (((qn D.q₁ n : ℝ) - 1) * c - 1) := lt_min hc0 (by linarith)
  rw [Nop_apply]
  refine le_orderTop_finset_sum _ _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hl : 1 ≤ n - 1 - j := by omega
  have hB := D.le_orderTop_Bop n hd (min_le_left _ _)
    (by linarith [min_le_right c (((qn D.q₁ n : ℝ) - 1) * c - 1)]) hw (n - 1 - j)
  have hsum : ∑ i ∈ Finset.range (n - 1), D.θ (i + 1) ≤
      (∑ i ∈ Finset.range j, D.θ (i + 1)) + ((n - 1 - j : ℕ) : ℝ) / 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ n - 1 by omega)]
    have h := Finset.sum_le_card_nsmul (Finset.Ico j (n - 1)) (fun i => D.θ (i + 1)) (1 / 2)
      (fun i _ => D.θ_le_half (by omega))
    rw [Nat.card_Ico, nsmul_eq_mul] at h
    linarith
  have hl' : (1 : ℝ) ≤ ((n - 1 - j : ℕ) : ℝ) := by exact_mod_cast hl
  rw [orderTop_mul, orderTop_mn]
  refine le_trans ?_ (add_le_add le_rfl hB)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  linarith

variable (K : IntermediateField k (HahnSeries ℝ k)) (hz : xM k 0 ∈ K)
  (hc : ∀ i, cn k D.q₁ D.ε i ∈ K)

/-- The polynomials `Pⱼ` over `K` with `Pⱼ(sₙ) = sₙ₋ⱼ`: `P₀ = X` and `Pⱼ₊₁ = Pⱼ^{qₙ₋ⱼ} - zPⱼ + cₙ₋ⱼ`. -/
noncomputable def SP (n : ℕ) : ℕ → K[X]
  | 0 => X
  | j + 1 => SP n j ^ qn D.q₁ (n - j) - Polynomial.C ⟨xM k 0, hz⟩ * SP n j + Polynomial.C ⟨cn k D.q₁ D.ε (n - j), hc _⟩

theorem aeval_SP_add (n j : ℕ) (y w : HahnSeries ℝ k) :
    aeval (y + w) (D.SP K hz hc n j) = aeval y (D.SP K hz hc n j) + D.Bop n j w := by
  induction j with
  | zero => simp [SP, Bop_zero]
  | succ j ih =>
    simp only [SP, map_add, map_sub, map_mul, map_pow, aeval_C, ih, Bop_succ, Aop_apply,
      IntermediateField.algebraMap_apply]
    rw [D.frob_add]
    ring

omit [CharP k p] in
theorem aeval_SP_s (n j : ℕ) (hj : j ≤ n) : aeval (D.s n) (D.SP K hz hc n j) = D.s (n - j) := by
  induction j with
  | zero => simp [SP]
  | succ j ih =>
    have hr := D.s_root (n - j) (by omega)
    simp only [SP, map_add, map_sub, map_mul, map_pow, aeval_C, ih (by omega),
      IntermediateField.algebraMap_apply]
    rw [hr, show n - j - 1 = n - (j + 1) by omega, sub_add_cancel]

end FexData

/-! ### The field `U = k(x, t₂)` and Theorem 9.71.8, part 6 -/

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-- The field `U = k(x, t₂)` inside `HahnSeries ℝ k`. -/
noncomputable def U : IntermediateField k (HahnSeries ℝ k) :=
  adjoin k (insert S.t₂ (Set.range (xM k)))

theorem xM_mem_U (i : Fin 2) : xM k i ∈ S.U := subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem t₂_mem_U : S.t₂ ∈ S.U := subset_adjoin k _ (Set.mem_insert _ _)

theorem single_mem_U {g : ℝ} (hg : g ∈ gam) : single g (1 : k) ∈ S.U :=
  single_mem_of_mem_gam _ (S.xM_mem_U 0) (S.xM_mem_U 1) hg

theorem cn_mem_U (i : ℕ) : cn k S.q₁ S.ε i ∈ S.U := S.single_mem_U (S.ε_div_mem (i - 1))

theorem mn_mem_U (j : ℕ) : mn k S.θ j ∈ S.U :=
  S.single_mem_U (AddSubgroup.sum_mem _ fun i _ => S.θ_mem (i + 1) (by omega))

theorem U_le_F : S.U ≤ S.F :=
  adjoin_le_iff.2 ((Set.insert_subset_insert (Set.subset_insert _ _)).trans (subset_adjoin k S.gens))

/-- An element of `HahnSeries ℝ k` algebraic over `U` gives an element of `Ω` algebraic over the field `k(x, t₂)` of `Ω`. -/
theorem exists_isAlgebraic_baseIn {b : HahnSeries ℝ k} (hb : IsAlgebraic S.U b) :
    ∃ b' : S.Om, (b' : HahnSeries ℝ k) = b ∧ IsAlgebraic (baseIn k S.Om S.x S.u₂) b' := by
  have hbF : IsAlgebraic S.F b := T1Perturbation.isAlgebraic_of_le S.U_le_F hb
  have hmem : b ∈ S.Om := mem_algebraicClosure_iff.2 hbF
  refine ⟨⟨b, hmem⟩, rfl, ?_⟩
  let ψ : S.Om →ₐ[k] HahnSeries ℝ k := (S.Om.val).restrictScalars k
  have hle : S.U ≤ (baseIn k S.Om S.x S.u₂).map ψ := by
    rw [U, adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (mem_map _).2 ⟨algebraMap S.F S.Om S.u₂,
        S.mem_baseIn S.u₂ (subset_adjoin k _ (Set.mem_insert _ _)), rfl⟩
    · exact (mem_map _).2 ⟨algebraMap S.F S.Om (S.x i),
        S.mem_baseIn S.u₂ (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)), rfl⟩
  have h2 : IsAlgebraic ((baseIn k S.Om S.x S.u₂).map ψ)
      (algebraMap S.Om (HahnSeries ℝ k) ⟨b, hmem⟩) := T1Perturbation.isAlgebraic_of_le hle hb
  exact h2.of_ringHom_of_comp_eq ((baseIn k S.Om S.x S.u₂).equivMap ψ).toRingHom
    (algebraMap S.Om (HahnSeries ℝ k)) (AlgEquiv.surjective _)
    (algebraMap S.Om (HahnSeries ℝ k)).injective (RingHom.ext fun _ => rfl)

variable [CharP k p]

/-- **Theorem 9.71.8, part 6** (Step 8 of its proof). For `n ≥ 1` there is `bₙ ∈ Ω` algebraic over `U = k(x, t₂)` with `ν(t₁ - bₙ) = n + θₙ + σₙ₊₁`. -/
theorem reverseApproximation_of (n : ℕ) (hn : 1 ≤ n) :
    ∃ b : S.Om, IsAlgebraic (baseIn k S.Om S.x S.u₂) b ∧
      ((algebraMap S.F S.Om S.u₁ - b : S.Om) : HahnSeries ℝ k).orderTop =
        ((n + S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, ∑ i ∈ Finset.range (n - 1), S.θ (i + 1) = μ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, S.θ n + sig S.q₁ S.ε (n + 1) = β := ⟨_, rfl⟩
  have hq16 := S.sixteen_le_qn n
  have hκ := S.kap_lt_θ n hn
  have hσ := S.sig_pos (n + 1)
  have hβκ : 1 < ((qn S.q₁ n : ℝ) - 1) * β := by
    have hne : (qn S.q₁ n : ℝ) - 1 ≠ 0 := by linarith
    have h1 : ((qn S.q₁ n : ℝ) - 1) * kap S.q₁ n = 1 := by
      rw [kap]
      field_simp
    have h2 := mul_lt_mul_of_pos_left (show kap S.q₁ n < β by linarith)
      (show (0 : ℝ) < (qn S.q₁ n : ℝ) - 1 by linarith)
    linarith
  have hβ0 : 0 < β := by linarith [S.kap_pos n]
  -- The value of `t₂ - aₙ` is `ρₙ = μ + β`.
  have hsplit := Finset.sum_range_succ (fun i => S.θ (i + 1)) (n - 1)
  rw [Nat.sub_add_cancel hn, hμ] at hsplit
  have hT : (S.t₂ - an k S.θ S.s n).orderTop = ((μ + β : ℝ) : WithTop ℝ) := by
    rw [S.t₂_lim, S.toFexData.orderTop_an_succ_sub n, hsplit, ← hβ]
    congr 1
    ring
  -- The map `L = m⁻¹ N`, with `m = mₙ₋₁ = t^μ`.
  have hm : mn k S.θ (n - 1) = single μ (1 : k) := by
    rw [mn, hμ]
  have hmm : mn k S.θ (n - 1) * single (-μ) (1 : k) = 1 := by
    rw [hm, single_mul_single, add_neg_cancel, mul_one, single_zero_one]
  let L : HahnSeries ℝ k →+ HahnSeries ℝ k :=
    (AddMonoidHom.mulLeft (single (-μ) (1 : k))).comp (S.toFexData.Nop n)
  have hL : ∀ (w : HahnSeries ℝ k) (c : ℝ), β ≤ c → (c : WithTop ℝ) ≤ w.orderTop →
      ((c + 1 / 2 : ℝ) : WithTop ℝ) ≤ (L w).orderTop := by
    intro w c hc hw
    have hc1 : 1 < ((qn S.q₁ n : ℝ) - 1) * c := by nlinarith
    have h := S.toFexData.le_orderTop_Nop n hc1 (by linarith) hw
    rw [hμ] at h
    change _ ≤ (single (-μ) (1 : k) * S.toFexData.Nop n w).orderTop
    rw [orderTop_mul, orderTop_single_one]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl h)
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]
    ring
  -- The solution `v` of `D v = t₂ - aₙ`.
  have hy₀ : (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop = (β : WithTop ℝ) := by
    rw [orderTop_mul, orderTop_single_one, hT, ← WithTop.coe_add, WithTop.coe_eq_coe]
    ring
  obtain ⟨v, hv, hvy⟩ := exists_add_map_eq L (by norm_num : (0 : ℝ) < 1 / 2) hL _ hy₀.ge
  have hvval : v.orderTop = (β : WithTop ℝ) := by
    have hlt : (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop <
        (v - single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop := by
      rw [hy₀]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) hvy
    rw [← add_sub_cancel (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)) v,
      orderTop_add_eq_left hlt, hy₀]
  have hDv : ∑ j ∈ Finset.range n, mn k S.θ j * S.toFexData.Bop n (n - 1 - j) v =
      S.t₂ - an k S.θ S.s n := by
    have h1 : ∑ j ∈ Finset.range n, mn k S.θ j * S.toFexData.Bop n (n - 1 - j) v =
        S.toFexData.Nop n v + mn k S.θ (n - 1) * v := by
      rw [FexData.Nop_apply]
      have h := Finset.sum_range_succ (fun j => mn k S.θ j * S.toFexData.Bop n (n - 1 - j) v)
        (n - 1)
      rw [Nat.sub_add_cancel hn] at h
      rw [h, Nat.sub_self, FexData.Bop_zero]
    have h2 : v + single (-μ) (1 : k) * S.toFexData.Nop n v =
        single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n) := hv
    rw [h1]
    calc S.toFexData.Nop n v + mn k S.θ (n - 1) * v
        = mn k S.θ (n - 1) * (v + single (-μ) (1 : k) * S.toFexData.Nop n v) := by
          rw [mul_add, ← mul_assoc, hmm, one_mul, add_comm]
      _ = S.t₂ - an k S.θ S.s n := by rw [h2, ← mul_assoc, hmm, one_mul]
  -- The polynomial `R - t₂` over `U` and its root `r = sₙ + v`.
  have hz := S.xM_mem_U 0
  have hc := S.cn_mem_U
  let RP : S.U[X] := ∑ j ∈ Finset.range n, Polynomial.C (⟨mn k S.θ j, S.mn_mem_U j⟩ : S.U) *
      S.toFexData.SP S.U hz hc n (n - 1 - j) - Polynomial.C (⟨S.t₂, S.t₂_mem_U⟩ : S.U)
  have haeval : ∀ w, aeval (S.s n + w) RP = an k S.θ S.s n +
      ∑ j ∈ Finset.range n, mn k S.θ j * S.toFexData.Bop n (n - 1 - j) w - S.t₂ := by
    intro w
    simp only [RP, map_sub, map_sum, map_mul, aeval_C, IntermediateField.algebraMap_apply,
      FexData.aeval_SP_add]
    rw [an, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [FexData.aeval_SP_s _ _ _ _ _ _ (by omega), show n - (n - 1 - j) = j + 1 by omega, mul_add]
  have hRP0 : aeval (S.s n) RP ≠ 0 := by
    have h := haeval 0
    simp only [add_zero, map_zero, mul_zero, Finset.sum_const_zero] at h
    rw [h]
    intro h0
    rw [sub_eq_zero] at h0
    rw [← h0, sub_self, orderTop_zero] at hT
    exact WithTop.top_ne_coe hT
  have hRPne : RP ≠ 0 := fun h => hRP0 (by rw [h, map_zero])
  have hr : IsAlgebraic S.U (S.s n + v) := ⟨RP, hRPne, by rw [haeval, hDv]; abel⟩
  -- The element `bₙ = Pₙ(r)`.
  have hbM : aeval (S.s n + v) (S.toFexData.SP S.U hz hc n n) = S.t₁ + S.toFexData.Bop n n v := by
    rw [FexData.aeval_SP_add, FexData.aeval_SP_s _ _ _ _ _ _ le_rfl, Nat.sub_self, S.s_zero]
    rfl
  have hbalg : IsAlgebraic S.U (aeval (S.s n + v) (S.toFexData.SP S.U hz hc n n)) := by
    have hrm : S.s n + v ∈ algebraicClosure S.U (HahnSeries ℝ k) := mem_algebraicClosure_iff.2 hr
    have hle : Algebra.adjoin S.U {S.s n + v} ≤
        (algebraicClosure S.U (HahnSeries ℝ k)).toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hrm)
    exact mem_algebraicClosure_iff.1 (hle (aeval_mem_adjoin_singleton _ _))
  obtain ⟨b', hb', hbalg'⟩ := S.exists_isAlgebraic_baseIn hbalg
  refine ⟨b', hbalg', ?_⟩
  have hcoe : ((algebraMap S.F S.Om S.u₁ - b' : S.Om) : HahnSeries ℝ k) =
      S.t₁ - (S.t₁ + S.toFexData.Bop n n v) := by
    rw [← hbM, ← hb']
    rfl
  rw [hcoe, sub_add_cancel_left, orderTop_neg, S.toFexData.orderTop_Bop n hβκ hβ0 hvval n, ← hβ,
    WithTop.coe_eq_coe]
  ring

end FexSetting

/-- **Theorem 9.71.8, part 6, holds for each setting.** This discharges the named statement `ReverseApproximation`. -/
theorem reverseApproximation_holds (p : ℕ) : ReverseApproximation.{u} p := by
  intro k _ _ _ _ S n hn
  exact S.reverseApproximation_of n hn

end T5ExchangeFailureHahn

end Singularity
