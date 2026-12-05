/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AlgMaxSplit
import Singularity.Valuation.T5FrobeniusTranscendence

/-!
# Target T5: distances over admissible groups (Lemma 9.41.1)

This module is part of Target T5 (issue #678), Part T5-R. It formalizes Part A of Section 9.41 of the handbook (Lemma 9.41.1, facts on distances), which the proof of Case B for every prime (Theorem 9.41.4) uses. The steps of the proof of Case B are in `Singularity.T5CaseBEveryPrime`, and the proof itself is in `Singularity.T5CaseBProof`.

We work in `HahnSeries ℝ k` with the valuation `ν = HahnSeries.orderTop`. The field `F` is an arbitrary subfield. In the handbook `F = L_Δ`, the henselization of `B_Δ = K_Δ(Y)`. For `f` a series and `D` a real number, we write

* `DistGE F f D` for `D(f) ≥ D`: for every `r < D` some `d ∈ F` has `ν(f - d) > r`;
* `DistNA F f D` for `D(f) = D`, not attained: also `ν(f - d) < D` for every `d ∈ F`.

## Main definitions

* `IsAdmissible Γ₀ p Δ`: `Δ` contains `Γ₀`, and `nΔ ⊆ Γ₀` for some `n ≥ 1` prime to `p` (the Setting of Section 9.41).
* `DistGE F f D` and `DistNA F f D`: the distance to `F`, as above.

## Main results

* `IsAdmissible.mem_of_mul_mem` and `IsAdmissible.div_not_mem`: **Lemma 9.41.1, part 1.** `Δ ∩ (1/p)Γ₀ = Γ₀`, so `g/p ∉ Δ` for `g ∈ Γ₀ \ pΓ₀`.
* `orderTop_sum_shift`, `orderTop_sum_shift_le`, `exists_orderTop_sum_shift`, `eq_zero_of_sum_shift_eq_zero` and `orderTop_sum_shift_not_mem`: **Lemma 9.41.1, part 2.** If the shifts `a_i` lie in pairwise different cosets of `Δ` and `f_i ∈ H_Δ`, then `ν(∑ u^{a_i} f_i) = min_i (a_i + ν(f_i))`, and the decomposition is unique.
* `orderTop_add_sub_eq_min`: **formula (33.7).**
* `distNA_of_mem_HD`: **Lemma 9.41.1, part 4.** For `K_Δ ⊆ F ⊆ H_Δ` and `f ∈ H_Δ`, a finite distance `D(f)` is not attained.
* `DistNA.mul`, `DistNA.add_mem` and `DistGE.add`: **Lemma 9.41.1, part 5.**
* `DistNA.add_distGE`: **Lemma 9.41.1, part 6** (Lemma 9.34.14).
* `distNA_seqSeries`: **Lemma 9.41.1, part 7** (Lemma 9.33.27 without (H0)). A class series whose exponents in `Δ` increase to `α ∉ Δ` has the distance `α` to every `F` between `K_Δ` and the good series, and it is not attained.
* `LD Δ Y`: the field `L_Δ`, the henselization of `B_Δ = K_Δ(Y)`.
* `henselization_le_goodSub`: `L_Δ` lies in the field of good series when `Y` has a good support.
* `exists_orderTop_eq_of_distGE`: the last step of Theorem 9.41.4 (Step 5 with formula (33.7)).

## What is not proved

* Lemma 9.41.1, part 3 (the field `L'_Δ` is a direct sum and henselian) and part 8 are not in this file. Part 3 is in `Singularity.T5CaseBField`, except the degree `[L'_Δ : L_Δ] = p^r`. Part 8 is `comp_zero_mem_HD` and `distGE_comp_zero` in `Singularity.T5CaseBProof`.
* Target T5 is not proved.

## References

* The handbook, Section 9.41 (Lemma 9.41.1), Section 9.33 (Lemma 9.33.1, Lemma 9.33.27, formula (33.7)) and Section 9.34 (Lemma 9.34.14).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5CaseBDistances

open Set Filter Topology HahnSeries
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn Singularity.T5RegimeANonempty
  Singularity.T5HenselInClosure Singularity.T5FrobeniusTranscendence

variable {k : Type*} [Field k]

/-! ### Admissible groups (Lemma 9.41.1, part 1) -/

section Admissible

/-- **Admissible groups** (the Setting of Section 9.41). `Δ` contains `Γ₀`, and `nΔ ⊆ Γ₀` for some `n ≥ 1` prime to `p`. For a group `Γ₀` free of finite rank this says that `Δ/Γ₀` is finite of order prime to `p`. -/
def IsAdmissible (Γ₀ : AddSubgroup ℝ) (p : ℕ) (Δ : AddSubgroup ℝ) : Prop :=
  Γ₀ ≤ Δ ∧ ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ∀ g ∈ Δ, (n : ℝ) * g ∈ Γ₀

variable {Γ₀ Δ : AddSubgroup ℝ} {p : ℕ}

/-- **Lemma 9.41.1, part 1, the main step.** If `x ∈ Δ` and `px ∈ Γ₀`, then `x ∈ Γ₀`. Indeed `nx ∈ Γ₀` and `px ∈ Γ₀` with `n` prime to `p`, and `x` is an integer combination of `nx` and `px`. -/
theorem IsAdmissible.mem_of_mul_mem (hΔ : IsAdmissible Γ₀ p Δ) {x : ℝ} (hx : x ∈ Δ)
    (hpx : (p : ℝ) * x ∈ Γ₀) : x ∈ Γ₀ := by
  obtain ⟨-, n, -, hnp, hn⟩ := hΔ
  have hnx := hn x hx
  have h1 : ((Nat.gcd n p : ℕ) : ℤ) = n * Nat.gcdA n p + p * Nat.gcdB n p := Nat.gcd_eq_gcd_ab n p
  rw [hnp.gcd_eq_one, Nat.cast_one] at h1
  have h1' : (1 : ℝ) = (n : ℝ) * (Nat.gcdA n p : ℝ) + (p : ℝ) * (Nat.gcdB n p : ℝ) := by
    exact_mod_cast h1
  have h2 : x = (Nat.gcdA n p : ℤ) • ((n : ℝ) * x) + (Nat.gcdB n p : ℤ) • ((p : ℝ) * x) := by
    simp only [zsmul_eq_mul]
    linear_combination x * h1'
  rw [h2]
  exact add_mem (zsmul_mem hnx _) (zsmul_mem hpx _)

/-- **Lemma 9.41.1, part 1.** `Δ ∩ (1/p)Γ₀ = Γ₀`. So for `g ∈ Γ₀` outside `pΓ₀` the number `g/p` is not in `Δ`. For two classes `σ ≠ σ'` of `Γ₀/pΓ₀` with box representatives `g_σ` and `g_σ'`, this shows that `g_σ/p` and `g_σ'/p` lie in different cosets of `Δ`. -/
theorem IsAdmissible.div_not_mem (hΔ : IsAdmissible Γ₀ p Δ) (hp : 0 < p) {g : ℝ} (hg : g ∈ Γ₀)
    (hgp : g ∉ pPow p 1 Γ₀) : g / p ∉ Δ := by
  intro h
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpg : (p : ℝ) * (g / p) = g := mul_div_cancel₀ g hp0
  have hgΓ : g / p ∈ Γ₀ := hΔ.mem_of_mul_mem h (by rw [hpg]; exact hg)
  exact hgp (mem_pPow.2 ⟨g / p, hgΓ, by rw [pow_one, hpg]⟩)

end Admissible

/-! ### Values of sums over different cosets (Lemma 9.41.1, part 2) -/

section Cosets

theorem orderTop_eq_order {t : HahnSeries ℝ k} (ht : t ≠ 0) :
    t.orderTop = (t.order : WithTop ℝ) :=
  (order_eq_orderTop_of_ne_zero ht).symm

theorem order_mem_of_mem_HD {Δ : AddSubgroup ℝ} {f : HahnSeries ℝ k} (hf : f ∈ HD k Δ)
    (hf0 : f ≠ 0) : f.order ∈ Δ :=
  mem_HD.1 hf (order_mem_support hf0)

/-- A value in `Δ`: if `f ∈ H_Δ` and `ν(f) = m`, then `m ∈ Δ`. -/
theorem mem_of_orderTop_eq {Δ : AddSubgroup ℝ} {f : HahnSeries ℝ k} (hf : f ∈ HD k Δ) {m : ℝ}
    (hm : f.orderTop = m) : m ∈ Δ := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [orderTop_zero] at hm
    exact WithTop.top_ne_coe hm
  rw [orderTop_eq_order hf0] at hm
  rw [← WithTop.coe_injective hm]
  exact order_mem_of_mem_HD hf hf0

theorem coe_add_lt_coe_add {g : ℝ} {x y : WithTop ℝ} (h : x < y) :
    (g : WithTop ℝ) + x < g + y :=
  WithTop.add_lt_add_left WithTop.coe_ne_top h

theorem orderTop_add_eq_min {x y : HahnSeries ℝ k} (h : x.orderTop ≠ y.orderTop) :
    (x + y).orderTop = min x.orderTop y.orderTop := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [orderTop_add_eq_left h, min_eq_left h.le]
  · rw [orderTop_add_eq_right h, min_eq_right h.le]

/-- The value of a finite sum whose nonzero terms have pairwise different values is the least value of a term. -/
theorem orderTop_sum_eq_inf {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → HahnSeries ℝ k)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ≠ 0 → (x i).orderTop ≠ (x j).orderTop) :
    (∑ i ∈ s, x i).orderTop = s.inf fun i => (x i).orderTop := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.inf_insert]
    have ih' := ih fun i hi j hj hij hxi =>
      h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij hxi
    by_cases hxa : x a = 0
    · rw [hxa, zero_add, orderTop_zero, top_inf_eq, ih']
    have hne : (x a).orderTop ≠ (∑ i ∈ s, x i).orderTop := by
      rw [ih']
      by_cases hs : (s.inf fun i => (x i).orderTop) = ⊤
      · rw [hs]
        exact orderTop_ne_top.2 hxa
      · have hsne : s.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          rintro rfl
          exact hs Finset.inf_empty
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf s hsne fun i => (x i).orderTop
        rw [hjeq]
        exact h a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (fun haj => ha (haj ▸ hj)) hxa
    rw [orderTop_add_eq_min hne, ih']

theorem orderTop_single_mul {a : ℝ} {f : HahnSeries ℝ k} (hf : f ≠ 0) :
    (single a (1 : k) * f).orderTop = ((a + f.order : ℝ) : WithTop ℝ) := by
  rw [orderTop_mul, orderTop_single one_ne_zero, orderTop_eq_order hf, WithTop.coe_add]

variable {ι : Type*} [DecidableEq ι] {Δ : AddSubgroup ℝ}

/-- **Lemma 9.41.1, part 2.** Let the shifts `a_i` lie in pairwise different cosets of `Δ`, and let `f_i ∈ H_Δ`. Then the value of `∑ u^{a_i} f_i` is the least value `a_i + ν(f_i)` of a term. -/
theorem orderTop_sum_shift (s : Finset ι) (a : ι → ℝ) (f : ι → HahnSeries ℝ k)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ∉ Δ) (hf : ∀ i ∈ s, f i ∈ HD k Δ) :
    (∑ i ∈ s, single (a i) (1 : k) * f i).orderTop =
      s.inf fun i => (single (a i) (1 : k) * f i).orderTop := by
  refine orderTop_sum_eq_inf s _ fun i hi j hj hij hxi => ?_
  have hfi : f i ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hxi
    exact hxi rfl
  by_cases hfj : f j = 0
  · rw [hfj, mul_zero, orderTop_zero, orderTop_single_mul hfi]
    exact WithTop.coe_ne_top
  rw [orderTop_single_mul hfi, orderTop_single_mul hfj]
  intro heq
  have heq' : a i + (f i).order = a j + (f j).order := WithTop.coe_injective heq
  apply ha i hi j hj hij
  have : a i - a j = (f j).order - (f i).order := by linarith
  rw [this]
  exact sub_mem (order_mem_of_mem_HD (hf j hj) hfj) (order_mem_of_mem_HD (hf i hi) hfi)

/-- **Lemma 9.41.1, part 2, the bound.** Each term has a value at least the value of the sum. -/
theorem orderTop_sum_shift_le (s : Finset ι) (a : ι → ℝ) (f : ι → HahnSeries ℝ k)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ∉ Δ) (hf : ∀ i ∈ s, f i ∈ HD k Δ) {i : ι}
    (hi : i ∈ s) :
    (∑ i ∈ s, single (a i) (1 : k) * f i).orderTop ≤ (single (a i) (1 : k) * f i).orderTop := by
  rw [orderTop_sum_shift s a f ha hf]
  exact Finset.inf_le (f := fun i => (single (a i) (1 : k) * f i).orderTop) hi

/-- **Lemma 9.41.1, part 2, the least term.** A nonzero sum has the value `a_i + ν(f_i)` of some term with `f_i ≠ 0`. -/
theorem exists_orderTop_sum_shift (s : Finset ι) (a : ι → ℝ) (f : ι → HahnSeries ℝ k)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ∉ Δ) (hf : ∀ i ∈ s, f i ∈ HD k Δ)
    (h0 : ∑ i ∈ s, single (a i) (1 : k) * f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧
      (∑ i ∈ s, single (a i) (1 : k) * f i).orderTop = ((a i + (f i).order : ℝ) : WithTop ℝ) := by
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h0 (by simp)
  obtain ⟨i, hi, heq⟩ :=
    Finset.exists_mem_eq_inf s hs fun i => (single (a i) (1 : k) * f i).orderTop
  have hfi : f i ≠ 0 := by
    intro hfi0
    apply h0
    rw [← orderTop_eq_top, orderTop_sum_shift s a f ha hf, heq, hfi0, mul_zero, orderTop_zero]
  exact ⟨i, hi, hfi, by rw [orderTop_sum_shift s a f ha hf, heq, orderTop_single_mul hfi]⟩

/-- **Lemma 9.41.1, part 2, the uniqueness.** If `∑ u^{a_i} f_i = 0`, then every `f_i` is `0`. -/
theorem eq_zero_of_sum_shift_eq_zero (s : Finset ι) (a : ι → ℝ) (f : ι → HahnSeries ℝ k)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ∉ Δ) (hf : ∀ i ∈ s, f i ∈ HD k Δ)
    (h0 : ∑ i ∈ s, single (a i) (1 : k) * f i = 0) : ∀ i ∈ s, f i = 0 := by
  intro i hi
  by_contra hfi
  have h := orderTop_sum_shift_le s a f ha hf hi
  rw [h0, orderTop_zero, orderTop_single_mul hfi] at h
  exact WithTop.not_top_le_coe _ h

/-- If no shift lies in `Δ`, then the value of a nonzero sum is a real number outside `Δ`. -/
theorem orderTop_sum_shift_not_mem (s : Finset ι) (a : ι → ℝ) (f : ι → HahnSeries ℝ k)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i - a j ∉ Δ) (hf : ∀ i ∈ s, f i ∈ HD k Δ)
    (hs0 : ∀ i ∈ s, a i ∉ Δ) (h0 : ∑ i ∈ s, single (a i) (1 : k) * f i ≠ 0) :
    ∃ m : ℝ, m ∉ Δ ∧ (∑ i ∈ s, single (a i) (1 : k) * f i).orderTop = m := by
  obtain ⟨i, hi, hfi, heq⟩ := exists_orderTop_sum_shift s a f ha hf h0
  refine ⟨a i + (f i).order, fun hm => hs0 i hi ?_, heq⟩
  have := sub_mem hm (order_mem_of_mem_HD (hf i hi) hfi)
  rwa [add_sub_cancel_right] at this

/-- **Formula (33.7).** If `x₀ - d ∈ H_Δ` and `ν(r) = m ∉ Δ`, then `ν(x₀ + r - d) = min(ν(x₀ - d), m)`. -/
theorem orderTop_add_sub_eq_min {x0 r d : HahnSeries ℝ k} (h : x0 - d ∈ HD k Δ) {m : ℝ}
    (hm : m ∉ Δ) (hr : r.orderTop = m) :
    (x0 + r - d).orderTop = min (x0 - d).orderTop (m : WithTop ℝ) := by
  have hne : (x0 - d).orderTop ≠ r.orderTop := by
    rw [hr]
    intro heq
    exact hm (mem_of_orderTop_eq h heq)
  have : x0 + r - d = (x0 - d) + r := by abel
  rw [this, orderTop_add_eq_min hne, hr]

end Cosets

/-! ### Distances (Lemma 9.41.1, parts 4 to 6) -/

section Distances

variable {F : Subfield (HahnSeries ℝ k)}

variable (F) in
/-- `D(f) ≥ D`: for every `r < D` some `d ∈ F` has `ν(f - d) > r`. -/
def DistGE (f : HahnSeries ℝ k) (D : ℝ) : Prop :=
  ∀ r : ℝ, r < D → ∃ d ∈ F, (r : WithTop ℝ) < (f - d).orderTop

variable (F) in
/-- `D(f) = D`, and the distance is not attained: `ν(f - d) < D` for every `d ∈ F`, and `D(f) ≥ D`. -/
def DistNA (f : HahnSeries ℝ k) (D : ℝ) : Prop :=
  (∀ d ∈ F, (f - d).orderTop < D) ∧ DistGE F f D

theorem DistNA.distGE {f : HahnSeries ℝ k} {D : ℝ} (h : DistNA F f D) : DistGE F f D := h.2

theorem DistGE.mono {f : HahnSeries ℝ k} {D D' : ℝ} (h : DistGE F f D) (hD : D' ≤ D) :
    DistGE F f D' :=
  fun r hr => h r (lt_of_lt_of_le hr hD)

/-- An element of `F` has every distance. -/
theorem distGE_of_mem {f : HahnSeries ℝ k} (hf : f ∈ F) (D : ℝ) : DistGE F f D :=
  fun r _ => ⟨f, hf, by rw [sub_self, orderTop_zero]; exact WithTop.coe_lt_top r⟩

/-- Since `0 ∈ F`, `D(f) ≥ ν(f)`. -/
theorem distGE_of_le_orderTop {f : HahnSeries ℝ k} {D : ℝ} (h : (D : WithTop ℝ) ≤ f.orderTop) :
    DistGE F f D :=
  fun r hr => ⟨0, zero_mem F, by rw [sub_zero]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hr) h⟩

/-- **Lemma 9.41.1, part 5, the inequality.** `D(a + b) ≥ min(D(a), D(b))`. -/
theorem DistGE.add {a b : HahnSeries ℝ k} {D : ℝ} (ha : DistGE F a D) (hb : DistGE F b D) :
    DistGE F (a + b) D := by
  intro r hr
  obtain ⟨d, hd, had⟩ := ha r hr
  obtain ⟨d', hd', hbd⟩ := hb r hr
  refine ⟨d + d', add_mem hd hd', ?_⟩
  have : a + b - (d + d') = (a - d) + (b - d') := by abel
  rw [this]
  exact lt_orderTop_add had hbd

theorem distGE_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℝ k) {D : ℝ}
    (h : ∀ i ∈ s, DistGE F (f i) D) : DistGE F (∑ i ∈ s, f i) D :=
  Finset.sum_induction f (fun z => DistGE F z D) (fun _ _ ha hb => ha.add hb)
    (distGE_of_mem (zero_mem F) D) h

theorem DistNA.orderTop_lt {a : HahnSeries ℝ k} {D : ℝ} (ha : DistNA F a D) :
    a.orderTop < D := by
  simpa using ha.1 0 (zero_mem F)

theorem DistNA.ne_zero {a : HahnSeries ℝ k} {D : ℝ} (ha : DistNA F a D) : a ≠ 0 := by
  rintro rfl
  have h := ha.orderTop_lt
  rw [orderTop_zero] at h
  exact not_top_lt h

/-- **Lemma 9.41.1, part 4, the last claim.** An element with a distance that is not attained is not in `F`. -/
theorem DistNA.not_mem {a : HahnSeries ℝ k} {D : ℝ} (ha : DistNA F a D) : a ∉ F := fun h => by
  have h1 := ha.1 a h
  rw [sub_self, orderTop_zero] at h1
  exact not_top_lt h1

/-- **Lemma 9.41.1, part 6 (Lemma 9.34.14).** If `D(a) = D` is not attained and `D(b) ≥ D' > D`, then `D(a + b) = D`, and it is not attained. -/
theorem DistNA.add_distGE {a b : HahnSeries ℝ k} {D D' : ℝ} (ha : DistNA F a D)
    (hb : DistGE F b D') (hD : D < D') : DistNA F (a + b) D := by
  refine ⟨fun d hd => ?_, ha.2.add (hb.mono hD.le)⟩
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨d', hd', hbd⟩ := hb D hD
  have h1 : a - (d - d') = (a + b - d) + -(b - d') := by abel
  have h2 : (D : WithTop ℝ) ≤ (a - (d - d')).orderTop := by
    rw [h1]
    exact le_orderTop_add hle (by rw [orderTop_neg]; exact hbd.le)
  exact absurd (ha.1 _ (sub_mem hd hd')) (not_lt.2 h2)

/-- **Lemma 9.41.1, part 5, the translation.** `D(a + s) = D(a)` for `s ∈ F`. -/
theorem DistNA.add_mem {a s : HahnSeries ℝ k} {D : ℝ} (ha : DistNA F a D) (hs : s ∈ F) :
    DistNA F (a + s) D :=
  ha.add_distGE (distGE_of_mem hs (D + 1)) (by linarith)

/-- **Lemma 9.41.1, part 5, the scaling.** `D(ta) = ν(t) + D(a)` for `t ∈ F^×`, and it is not attained when `D(a)` is not attained. -/
theorem DistNA.mul {a t : HahnSeries ℝ k} {D : ℝ} (ha : DistNA F a D) (ht : t ∈ F)
    (ht0 : t ≠ 0) : DistNA F (t * a) (t.order + D) := by
  have key : ∀ d, t * a - d = t * (a - t⁻¹ * d) := fun d => by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  have hv : ∀ y : HahnSeries ℝ k, (t * y).orderTop = (t.order : WithTop ℝ) + y.orderTop :=
    fun y => by rw [orderTop_mul, orderTop_eq_order ht0]
  refine ⟨fun d hd => ?_, fun r hr => ?_⟩
  · rw [key, hv, WithTop.coe_add]
    exact coe_add_lt_coe_add (ha.1 _ (mul_mem (inv_mem ht) hd))
  · obtain ⟨d, hd, hlt⟩ := ha.2 (r - t.order) (by linarith)
    refine ⟨t * d, mul_mem ht hd, ?_⟩
    rw [← mul_sub, hv]
    have : (r : WithTop ℝ) = (t.order : WithTop ℝ) + ((r - t.order : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_add]
      congr 1
      ring
    rw [this]
    exact coe_add_lt_coe_add hlt

/-- **Lemma 9.41.1, part 4, the main step.** Let `K_Δ ⊆ F ⊆ H_Δ`, `f ∈ H_Δ` and `d ∈ F` with `f ≠ d`. Then some `d' ∈ F` is closer to `f`: add the leading monomial of `f - d`, which lies in `K_Δ`. -/
theorem exists_better {Δ : AddSubgroup ℝ} (hK : KD k Δ ≤ F) (hH : F ≤ HD k Δ)
    {f d : HahnSeries ℝ k} (hf : f ∈ HD k Δ) (hd : d ∈ F) (hfd : f - d ≠ 0) :
    ∃ d' ∈ F, (f - d).orderTop < (f - d').orderTop := by
  have hmem : (f - d).order ∈ Δ := order_mem_of_mem_HD (sub_mem hf (hH hd)) hfd
  refine ⟨d + single (f - d).order ((f - d).coeff (f - d).order),
    add_mem hd (hK (single_mem_KD hmem _)), ?_⟩
  rw [orderTop_eq_order hfd, sub_add_eq_sub_sub]
  exact T5AlgMaxSplit.lt_orderTop_sub_single hfd

/-- **Lemma 9.41.1, part 4.** Let `K_Δ ⊆ F ⊆ H_Δ` and `f ∈ H_Δ`. If `D(f) = D` is finite, then it is not attained. -/
theorem distNA_of_mem_HD {Δ : AddSubgroup ℝ} (hK : KD k Δ ≤ F) (hH : F ≤ HD k Δ)
    {f : HahnSeries ℝ k} (hf : f ∈ HD k Δ) {D : ℝ} (hge : DistGE F f D)
    (hle : ∀ d ∈ F, (f - d).orderTop ≤ D) : DistNA F f D := by
  refine ⟨fun d hd => (hle d hd).lt_of_ne fun heq => ?_, hge⟩
  have hfd : f - d ≠ 0 := by
    intro h0
    rw [h0, orderTop_zero] at heq
    exact WithTop.top_ne_coe heq
  obtain ⟨d', hd', hlt⟩ := exists_better hK hH hf hd hfd
  exact absurd (hle d' hd') (not_le.2 (by rw [← heq]; exact hlt))

/-- **Step 5 of the proof of Theorem 9.41.4, with formula (33.7).** If `ν(r) = m` and `D(x₀) > m`, then some `d ∈ F` has `ν(x₀ + r - d) = m`. -/
theorem exists_orderTop_eq_of_distGE {x0 r : HahnSeries ℝ k} {m D : ℝ} (hr : r.orderTop = m)
    (hge : DistGE F x0 D) (hmD : m < D) : ∃ d ∈ F, (x0 + r - d).orderTop = m := by
  obtain ⟨d, hd, hlt⟩ := hge m hmD
  refine ⟨d, hd, ?_⟩
  have : x0 + r - d = r + (x0 - d) := by abel
  rw [this, orderTop_add_eq_left (by rw [hr]; exact hlt), hr]

end Distances

/-! ### Class series (Lemma 9.41.1, part 7) -/

section ClassSeries

variable {F : Subfield (HahnSeries ℝ k)}

theorem coe_le_orderTop_of_coeff {x : HahnSeries ℝ k} {c : ℝ} (h : ∀ g < c, x.coeff g = 0) :
    (c : WithTop ℝ) ≤ x.orderTop :=
  T5TestTwoAlgMax.le_orderTop_of_support fun g hg => not_lt.1 fun hgc => by
    rw [mem_support] at hg
    exact hg (h g hgc)

/-- **Lemma 9.41.1, part 7 (Lemma 9.33.27 without (H0)).** Let the exponents `e_n ∈ Δ` increase strictly to `α ∉ Δ`, and let all coefficients `a_n` be nonzero. Let `F` contain `K_Δ`, and let every element of `F` have a good support (the proof of Lemma 9.21.6). Then the class series `V = ∑ a_n u^{e_n}` has `D(V) = α`, and this distance is not attained. For `V = u^{-g_ρ/p} W_ρ` this is Lemma 9.33.27, and with `DistNA.mul` and `DistNA.add_mem` it gives the formula for `t u^e W_ρ` and for `W_ρ` minus a partial sum. -/
theorem distNA_seqSeries {Δ : AddSubgroup ℝ} (hK : KD k Δ ≤ F) (hG : F ≤ goodSub k Δ)
    {e : ℕ → ℝ} (he : StrictMono e) (heΔ : ∀ n, e n ∈ Δ) {α : ℝ}
    (hα : Tendsto e atTop (𝓝 α)) (hαΔ : α ∉ Δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) :
    DistNA F (seqSeries e he a) α := by
  refine ⟨fun d hd => ?_, fun r hr => ?_⟩
  · rw [← not_le]
    intro hle
    have hsupp : ∀ n, e n ∈ d.support := by
      intro n
      have hlt : e n < α :=
        lt_of_lt_of_le (he (Nat.lt_succ_self n)) (he.monotone.ge_of_tendsto hα (n + 1))
      have h0 : (seqSeries e he a - d).coeff (e n) = 0 :=
        coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hlt) hle)
      rw [coeff_sub, coeff_seqSeries, sub_eq_zero] at h0
      rw [mem_support, ← h0]
      exact ha n
    exact hαΔ (mem_of_good_of_monotone ((isSupportClass_good Δ).mem_subfield.1 (hG hd))
      he.monotone hsupp hα)
  · obtain ⟨N, hN⟩ := (hα.eventually (lt_mem_nhds hr)).exists
    refine ⟨headSum e a N, hK (headSum_mem_KD heΔ a N), ?_⟩
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hN)
      (coe_le_orderTop_of_coeff fun g hg => coeff_sub_headSum he a N hg)

/-- The field `L_Δ = h(K_Δ(Y))`, the henselization of `B_Δ` in `HahnSeries ℝ k`. -/
noncomputable abbrev LD (Δ : AddSubgroup ℝ) (Y : HahnSeries ℝ k) : Subfield (HahnSeries ℝ k) :=
  T5RegimeANonempty.henselization (baseField Δ Y)

/-- If `Y` has a good support, then every element of `L_Δ = h(K_Δ(Y))` has a good support: `L_Δ` lies in the completion of `B_Δ` (Lemma 3.57.1), and good supports pass to the completion (Lemma 9.21.6). -/
theorem henselization_le_goodSub {Δ : AddSubgroup ℝ} {Y : HahnSeries ℝ k}
    (hY : Y ∈ goodSub k Δ) : LD Δ Y ≤ goodSub k Δ := fun x hx =>
  (isSupportClass_good Δ).mem_subfield.2 ((isSupportClass_good Δ).of_isInClosure
    (baseField_le_goodSub hY) (henselizationInClosure k _ x hx))

theorem KD_le_henselization {Δ : AddSubgroup ℝ} {Y : HahnSeries ℝ k} :
    KD k Δ ≤ LD Δ Y :=
  KD_le_baseField.trans (le_henselization _)

/-- **Lemma 9.41.1, part 7, for `L_Δ`.** If `Y` has a good support, then a class series with exponents in `Δ` increasing to `α ∉ Δ` has the distance `α` to `L_Δ`, and it is not attained. -/
theorem distNA_seqSeries_henselization {Δ : AddSubgroup ℝ} {Y : HahnSeries ℝ k}
    (hY : Y ∈ goodSub k Δ) {e : ℕ → ℝ} (he : StrictMono e) (heΔ : ∀ n, e n ∈ Δ) {α : ℝ}
    (hα : Tendsto e atTop (𝓝 α)) (hαΔ : α ∉ Δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) :
    DistNA (LD Δ Y) (seqSeries e he a) α :=
  distNA_seqSeries KD_le_henselization (henselization_le_goodSub hY) he heΔ hα hαΔ ha

end ClassSeries

end Singularity.T5CaseBDistances
