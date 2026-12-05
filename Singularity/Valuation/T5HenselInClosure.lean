/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5RegimeANonempty
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Subring

/-!
# The henselization lies in the completion

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Part T5-R. It proves Lemma 3.57.1, part 1, of the handbook inside the Hahn field `HahnSeries ℝ k`: the closure of a subfield `B` is a subfield, it is complete and henselian, so the henselization `h(B)` lies in the closure of `B`. This is the statement `HenselizationInClosure k` of `Singularity.T5RegimeANonempty`, which was open there. So Corollary 9.37.17 holds with no hypothesis.

As in `Singularity.T5RegimeANonempty`, the valuation `ν` is `HahnSeries.orderTop`, the completion of a subfield `F` is its closure, and `IsInClosure F e` says that `e` lies in it.

## Main definitions

* `closureField B` is the closure of the subfield `B` of `HahnSeries ℝ k`, as a subfield.
* `intRing C` is the valuation ring `{x ∈ C | ν(x) ≥ 0}` of a subfield `C`.

## Main results

* `exists_limit`: `HahnSeries ℝ k` is complete. If `ν(xₙ - xₘ) ≥ rₘ` for `m ≤ n` and `rₘ` is not bounded above, then there is `L` with `ν(L - xₙ) ≥ rₙ` for all `n`.
* `isAdicComplete_intRing`: let `C` be a closed subfield and let `π ∈ C` have `0 < ν(π) < ∞`. Then the valuation ring of `C` is `π`-adically complete.
* `isHenselian_of_closed`: a closed subfield is henselian. The proof uses `IsAdicComplete.henselianRing` of Mathlib (Newton iteration).
* **Lemma 3.57.1, part 1.** `isHenselian_closureField` and `henselizationInClosure`: the closure of `B` is henselian, so `h(B)` lies in the closure of `B`.
* **Corollary 9.37.17, with no hypothesis.** `corollary_9_37_17'` and `corollary_9_37_17_series'`.

## What is not proved

* Target T5 is not proved, and this file closes no field of (O2).
* Parts 2 to 4 of Lemma 3.57.1 are not stated in Lean.

## References

* The handbook, Section 3.57 (Lemma 3.57.1, closures) and Section 9.37 (Corollary 9.37.17).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5HenselInClosure

open Set Filter HahnSeries Polynomial Module
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn Singularity.T5RegimeANonempty

variable {k : Type*} [Field k]

/-! ### Estimates for the valuation -/

section Estimates

theorem le_orderTop_add {r : WithTop ℝ} {x y : HahnSeries ℝ k} (hx : r ≤ x.orderTop)
    (hy : r ≤ y.orderTop) : r ≤ (x + y).orderTop :=
  (le_min hx hy).trans min_orderTop_le_orderTop_add

theorem lt_orderTop_add {r : WithTop ℝ} {x y : HahnSeries ℝ k} (hx : r < x.orderTop)
    (hy : r < y.orderTop) : r < (x + y).orderTop :=
  (lt_min hx hy).trans_le min_orderTop_le_orderTop_add

theorem lt_orderTop_sub {r : WithTop ℝ} {x y : HahnSeries ℝ k} (hx : r < x.orderTop)
    (hy : r < y.orderTop) : r < (x - y).orderTop := by
  rw [sub_eq_add_neg]
  exact lt_orderTop_add hx (by rwa [orderTop_neg])

theorem orderTop_sub_comm (x y : HahnSeries ℝ k) : (x - y).orderTop = (y - x).orderTop := by
  rw [← orderTop_neg, neg_sub]

theorem exists_coe_le_orderTop (x : HahnSeries ℝ k) : ∃ m : ℝ, (m : WithTop ℝ) ≤ x.orderTop := by
  induction x.orderTop with
  | top => exact ⟨0, le_top⟩
  | coe g => exact ⟨g, le_rfl⟩

theorem coe_lt_orderTop_mul {x y : HahnSeries ℝ k} {a b : ℝ} (hx : (a : WithTop ℝ) ≤ x.orderTop)
    (hy : (b : WithTop ℝ) < y.orderTop) : ((a + b : ℝ) : WithTop ℝ) < (x * y).orderTop := by
  rw [orderTop_mul]
  generalize x.orderTop = u at *
  generalize y.orderTop = v at *
  induction u with
  | top => simp
  | coe u =>
    induction v with
    | top => simp
    | coe v =>
      norm_cast at *
      linarith

theorem coe_le_orderTop_mul {x y : HahnSeries ℝ k} {a b : ℝ} (hx : (a : WithTop ℝ) ≤ x.orderTop)
    (hy : (b : WithTop ℝ) ≤ y.orderTop) : ((a + b : ℝ) : WithTop ℝ) ≤ (x * y).orderTop := by
  rw [orderTop_mul, WithTop.coe_add]
  exact add_le_add hx hy

theorem orderTop_inv {x : HahnSeries ℝ k} {g : ℝ} (hx : x.orderTop = g) :
    x⁻¹.orderTop = ((-g : ℝ) : WithTop ℝ) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h : x.orderTop + x⁻¹.orderTop = 0 := by
    rw [← orderTop_mul, mul_inv_cancel₀ hx0, orderTop_one]
  rw [hx] at h
  generalize x⁻¹.orderTop = v at *
  induction v with
  | top => simp at h
  | coe v =>
    norm_cast at *
    linarith

theorem orderTop_pow {x : HahnSeries ℝ k} {c : ℝ} (hx : x.orderTop = c) (n : ℕ) :
    (x ^ n).orderTop = ((n * c : ℝ) : WithTop ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, orderTop_mul, ih, hx, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

end Estimates

/-! ### The closure of a subfield -/

section Closure

/-- The closure of a subfield `B` of `HahnSeries ℝ k`, as a subfield. This is Lemma 3.57.1, part 1: sums, products and inverses of limits of elements of `B` are limits of elements of `B`. -/
noncomputable def closureField (B : Subfield (HahnSeries ℝ k)) : Subfield (HahnSeries ℝ k) where
  carrier := {x | IsInClosure B x}
  zero_mem' := isInClosure_of_mem B.zero_mem
  one_mem' := isInClosure_of_mem B.one_mem
  add_mem' {x y} hx hy R := by
    obtain ⟨b, hb, hxb⟩ := hx R
    obtain ⟨b', hb', hyb'⟩ := hy R
    refine ⟨b + b', B.add_mem hb hb', ?_⟩
    have h : x + y - (b + b') = (x - b) + (y - b') := by abel
    rw [h]
    exact lt_orderTop_add hxb hyb'
  neg_mem' {x} hx R := by
    obtain ⟨b, hb, hxb⟩ := hx R
    refine ⟨-b, B.neg_mem hb, ?_⟩
    rwa [neg_sub_neg, orderTop_sub_comm]
  mul_mem' {x y} hx hy R := by
    obtain ⟨mx, hmx⟩ := exists_coe_le_orderTop x
    obtain ⟨my, hmy⟩ := exists_coe_le_orderTop y
    set S : ℝ := max (max (R - mx) (R - my)) (max R 0)
    obtain ⟨b, hb, hxb⟩ := hx S
    obtain ⟨b', hb', hyb'⟩ := hy S
    refine ⟨b * b', B.mul_mem hb hb', ?_⟩
    have h : x * y - b * b' = (x * (y - b') + (x - b) * y) - (x - b) * (y - b') := by ring
    rw [h]
    have hS1 : R - mx ≤ S := (le_max_left _ _).trans (le_max_left _ _)
    have hS2 : R - my ≤ S := (le_max_right _ _).trans (le_max_left _ _)
    have hS3 : R ≤ S := (le_max_left _ _).trans (le_max_right _ _)
    have hS4 : 0 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
    refine lt_orderTop_sub (lt_orderTop_add ?_ ?_) ?_
    · have := coe_lt_orderTop_mul hmx hyb'
      exact lt_of_le_of_lt (by exact_mod_cast (by linarith : R ≤ mx + S)) this
    · have := coe_lt_orderTop_mul hmy hxb
      rw [mul_comm] at this
      exact lt_of_le_of_lt (by exact_mod_cast (by linarith : R ≤ my + S)) this
    · have := coe_lt_orderTop_mul (le_of_lt hxb) hyb'
      exact lt_of_le_of_lt (by exact_mod_cast (by linarith : R ≤ S + S)) this
  inv_mem' x hx R := by
    by_cases hx0 : x = 0
    · simp only [hx0, inv_zero]
      exact isInClosure_of_mem B.zero_mem R
    obtain ⟨g, hg⟩ : ∃ g : ℝ, x.orderTop = g := by
      have := orderTop_ne_top.2 hx0
      induction h : x.orderTop with
      | top => exact absurd h this
      | coe g => exact ⟨g, rfl⟩
    obtain ⟨b, hb, hxb⟩ := hx (max g (R + 2 * g))
    have hxb1 : (g : WithTop ℝ) < (x - b).orderTop :=
      lt_of_le_of_lt (by exact_mod_cast le_max_left _ _) hxb
    have hxb2 : ((R + 2 * g : ℝ) : WithTop ℝ) < (x - b).orderTop :=
      lt_of_le_of_lt (by exact_mod_cast le_max_right _ _) hxb
    have hbg : b.orderTop = g := by
      have h : b = x - (x - b) := by abel
      rw [h, orderTop_sub (hg ▸ hxb1), hg]
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hbg
    refine ⟨b⁻¹, B.inv_mem hb, ?_⟩
    have h : x⁻¹ - b⁻¹ = (x⁻¹ * b⁻¹) * (b - x) := by
      field_simp
    rw [h]
    rw [orderTop_sub_comm] at hxb2
    have hxi := orderTop_inv hg
    have hbi := orderTop_inv hbg
    have h1 : (((-g) + (-g) : ℝ) : WithTop ℝ) ≤ (x⁻¹ * b⁻¹).orderTop :=
      coe_le_orderTop_mul hxi.ge hbi.ge
    have := coe_lt_orderTop_mul h1 hxb2
    exact lt_of_le_of_lt (by exact_mod_cast (by linarith : R ≤ -g + -g + (R + 2 * g))) this

theorem mem_closureField {B : Subfield (HahnSeries ℝ k)} {x : HahnSeries ℝ k} :
    x ∈ closureField B ↔ IsInClosure B x :=
  Iff.rfl

theorem le_closureField (B : Subfield (HahnSeries ℝ k)) : B ≤ closureField B :=
  fun _ hx => isInClosure_of_mem hx

/-- The closure of `B` is closed: a limit of elements of the closure lies in the closure. -/
theorem mem_closureField_of_isInClosure {B : Subfield (HahnSeries ℝ k)} {x : HahnSeries ℝ k}
    (hx : IsInClosure (closureField B) x) : x ∈ closureField B := by
  intro R
  obtain ⟨c, hc, hxc⟩ := hx R
  obtain ⟨b, hb, hcb⟩ := hc R
  refine ⟨b, hb, ?_⟩
  have h : x - b = (x - c) + (c - b) := by abel
  rw [h]
  exact lt_orderTop_add hxc hcb

end Closure

/-! ### `HahnSeries ℝ k` is complete -/

section Complete

theorem coeff_eq_of_le {x : ℕ → HahnSeries ℝ k} {r : ℕ → ℝ}
    (hx : ∀ m n, m ≤ n → (r m : WithTop ℝ) ≤ (x n - x m).orderTop) {m n : ℕ} (hmn : m ≤ n)
    {g : ℝ} (hg : g < r m) : (x n).coeff g = (x m).coeff g := by
  have h := coeff_eq_zero_of_lt_orderTop
    (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hg) (hx m n hmn))
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at h

theorem coeff_eq_of_lt {x : ℕ → HahnSeries ℝ k} {r : ℕ → ℝ}
    (hx : ∀ m n, m ≤ n → (r m : WithTop ℝ) ≤ (x n - x m).orderTop) {m n : ℕ} {g : ℝ}
    (hm : g < r m) (hn : g < r n) : (x n).coeff g = (x m).coeff g := by
  rcases le_total m n with h | h
  · exact coeff_eq_of_le hx h hm
  · exact (coeff_eq_of_le hx h hn).symm

/-- **`HahnSeries ℝ k` is complete.** Let `ν(xₙ - xₘ) ≥ rₘ` for `m ≤ n`, with `rₘ` not bounded above. Then there is a limit `L` with `ν(L - xₙ) ≥ rₙ` for every `n`. -/
theorem exists_limit (x : ℕ → HahnSeries ℝ k) (r : ℕ → ℝ) (hr : ∀ g : ℝ, ∃ n, g < r n)
    (hx : ∀ m n, m ≤ n → (r m : WithTop ℝ) ≤ (x n - x m).orderTop) :
    ∃ L : HahnSeries ℝ k, ∀ n, (r n : WithTop ℝ) ≤ (L - x n).orderTop := by
  choose N hN using hr
  have hsub : ∀ R g, g < R → g ∈ Function.support (fun g => (x (N g)).coeff g) →
      g ∈ (x (N R)).support := by
    intro R g hgR hg
    simp only [Function.mem_support] at hg
    rwa [mem_support, coeff_eq_of_lt hx (hN g) (hgR.trans (hN R))]
  have hwf : (Function.support fun g => (x (N g)).coeff g).IsWF := by
    rw [isWF_iff_no_descending_seq]
    intro f hf hmem
    have h := (x (N (f 0 + 1))).isWF_support
    rw [isWF_iff_no_descending_seq] at h
    refine h (fun n => f (n + 1)) (fun a b hab => hf (Nat.succ_lt_succ hab)) fun n => ?_
    refine hsub _ _ ?_ (hmem (n + 1))
    have := hf (Nat.succ_pos n)
    linarith
  refine ⟨⟨fun g => (x (N g)).coeff g, hwf.isPWO⟩, fun n => ?_⟩
  rw [le_orderTop_iff_forall]
  intro j hj
  have hj' : j < r n := by exact_mod_cast hj
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  exact coeff_eq_of_lt hx hj' (hN j)

end Complete

/-! ### The valuation ring of a closed subfield is complete -/

section Adic

/-- The valuation ring `{x ∈ C | ν(x) ≥ 0}` of a subfield `C`. -/
noncomputable def intRing (C : Subfield (HahnSeries ℝ k)) : Subring (HahnSeries ℝ k) where
  carrier := {x | x ∈ C ∧ 0 ≤ x.orderTop}
  zero_mem' := ⟨C.zero_mem, by simp⟩
  one_mem' := ⟨C.one_mem, by rw [orderTop_one]⟩
  add_mem' hx hy := ⟨C.add_mem hx.1 hy.1, le_orderTop_add hx.2 hy.2⟩
  neg_mem' hx := ⟨C.neg_mem hx.1, by rw [orderTop_neg]; exact hx.2⟩
  mul_mem' hx hy := ⟨C.mul_mem hx.1 hy.1, by rw [orderTop_mul]; exact add_nonneg hx.2 hy.2⟩

theorem mem_intRing {C : Subfield (HahnSeries ℝ k)} {x : HahnSeries ℝ k} :
    x ∈ intRing C ↔ x ∈ C ∧ 0 ≤ x.orderTop :=
  Iff.rfl

variable {C : Subfield (HahnSeries ℝ k)} {π : intRing C} {c : ℝ}

theorem mem_span_pow_iff (hπ : (π : HahnSeries ℝ k).orderTop = c) (n : ℕ) (y : intRing C) :
    y ∈ Ideal.span {π} ^ n ↔ ((n * c : ℝ) : WithTop ℝ) ≤ (y : HahnSeries ℝ k).orderTop := by
  have hπn := orderTop_pow hπ n
  have hπ0 : (π : HahnSeries ℝ k) ^ n ≠ 0 := by
    intro h
    rw [h, orderTop_zero] at hπn
    exact WithTop.top_ne_coe hπn
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    have h := coe_le_orderTop_mul (x := (a : HahnSeries ℝ k)) (y := (π : HahnSeries ℝ k) ^ n)
      (a := 0) (b := n * c) (by exact_mod_cast a.2.2) hπn.ge
    simpa using h
  · intro hy
    have ha : (y : HahnSeries ℝ k) / (π : HahnSeries ℝ k) ^ n ∈ intRing C := by
      refine ⟨C.div_mem y.2.1 (C.pow_mem π.2.1 n), ?_⟩
      have h : (y : HahnSeries ℝ k) = (y / (π : HahnSeries ℝ k) ^ n) * (π : HahnSeries ℝ k) ^ n := by
        rw [div_mul_cancel₀ _ hπ0]
      rw [h, orderTop_mul, hπn] at hy
      generalize ((y : HahnSeries ℝ k) / (π : HahnSeries ℝ k) ^ n).orderTop = v at *
      induction v with
      | top => exact le_top
      | coe v =>
        norm_cast at *
        linarith
    refine ⟨⟨_, ha⟩, Subtype.ext ?_⟩
    simp [div_mul_cancel₀ _ hπ0]

theorem smodEq_iff (hπ : (π : HahnSeries ℝ k).orderTop = c) (n : ℕ) (y z : intRing C) :
    y ≡ z [SMOD (Ideal.span {π} ^ n • ⊤ : Submodule (intRing C) (intRing C))] ↔
      ((n * c : ℝ) : WithTop ℝ) ≤ ((y : HahnSeries ℝ k) - z).orderTop := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_pow_iff hπ]
  rfl

/-- Let `C` be a closed subfield and let `π` be in the valuation ring of `C`, with `0 < ν(π) < ∞`. Then the valuation ring of `C` is `π`-adically complete. -/
theorem isAdicComplete_intRing (hC : ∀ x, IsInClosure C x → x ∈ C)
    (hπ : (π : HahnSeries ℝ k).orderTop = c) (hc : 0 < c) :
    IsAdicComplete (Ideal.span {π}) (intRing C) := by
  have h1 : IsHausdorff (Ideal.span {π}) (intRing C) := by
    refine ⟨fun y hy => ?_⟩
    simp only [smodEq_iff hπ, ZeroMemClass.coe_zero, sub_zero] at hy
    by_contra hy0
    have hy0' : (y : HahnSeries ℝ k) ≠ 0 := fun h => hy0 (Subtype.ext h)
    obtain ⟨g, hg⟩ : ∃ g : ℝ, (y : HahnSeries ℝ k).orderTop = g := by
      have := orderTop_ne_top.2 hy0'
      induction h : (y : HahnSeries ℝ k).orderTop with
      | top => exact absurd h this
      | coe g => exact ⟨g, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (g / c)
    have := hy n
    rw [hg, WithTop.coe_le_coe] at this
    rw [div_lt_iff₀ hc] at hn
    linarith
  have h2 : IsPrecomplete (Ideal.span {π}) (intRing C) := by
    refine ⟨fun f hf => ?_⟩
    simp only [smodEq_iff hπ] at hf
    have hr : ∀ g : ℝ, ∃ n : ℕ, g < n * c := by
      intro g
      obtain ⟨n, hn⟩ := exists_nat_gt (g / c)
      exact ⟨n, by rwa [div_lt_iff₀ hc] at hn⟩
    obtain ⟨L, hL⟩ := exists_limit (fun n => (f n : HahnSeries ℝ k)) (fun n => n * c) hr
      fun m n hmn => by rw [orderTop_sub_comm]; exact hf hmn
    have hLC : L ∈ C := by
      refine hC L fun R => ?_
      obtain ⟨n, hn⟩ := hr R
      exact ⟨f n, (f n).2.1, lt_of_lt_of_le (by exact_mod_cast hn) (hL n)⟩
    have hL0 : 0 ≤ L.orderTop := by
      have h : L = (L - f 0) + f 0 := by abel
      rw [h]
      refine le_orderTop_add ?_ (f 0).2.2
      simpa using hL 0
    refine ⟨⟨L, hLC, hL0⟩, fun n => ?_⟩
    rw [smodEq_iff hπ, orderTop_sub_comm]
    exact hL n
  exact { toIsHausdorff := h1, toIsPrecomplete := h2 }

end Adic

/-! ### Closed subfields are henselian -/

section Hensel

/-- **A closed subfield is henselian.** Let `C` be a subfield of `HahnSeries ℝ k` that contains every limit of its elements. Then Hensel's lemma for simple roots holds in `C`. The proof applies `IsAdicComplete.henselianRing` of Mathlib to the valuation ring of `C` and the ideal generated by `f(a)`. -/
theorem isHenselian_of_closed {C : Subfield (HahnSeries ℝ k)}
    (hC : ∀ x, IsInClosure C x → x ∈ C) : IsHenselian C := by
  intro f hf hcoeff a ha ha0 hfa hf'a
  by_cases h0 : f.eval a = 0
  · exact ⟨a, ha, h0, by simp⟩
  have hsub : (↑f.coeffs : Set (HahnSeries ℝ k)) ⊆ intRing C := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact hcoeff n
  set g := f.toSubring (intRing C) hsub
  have hg : g.map (intRing C).subtype = f := map_toSubring f _ hsub
  have hgm : g.Monic := (monic_toSubring f _ hsub).2 hf
  set a' : intRing C := ⟨a, ha, ha0⟩
  have heval : ∀ (p : (intRing C)[X]) (y : intRing C), ((p.eval y : intRing C) : HahnSeries ℝ k) =
      (p.map (intRing C).subtype).eval (y : HahnSeries ℝ k) := by
    intro p y
    rw [eval_map]
    exact (eval₂_at_apply (p := p) (intRing C).subtype y).symm
  have hπ : ((g.eval a' : intRing C) : HahnSeries ℝ k) = f.eval a := by rw [heval, hg]
  have hd : ((g.derivative.eval a' : intRing C) : HahnSeries ℝ k) = f.derivative.eval a := by
    rw [heval, ← derivative_map, hg]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (f.eval a).orderTop = c := by
    have := orderTop_ne_top.2 h0
    induction h : (f.eval a).orderTop with
    | top => exact absurd h this
    | coe g => exact ⟨g, rfl⟩
  have hc0 : 0 < c := by
    rw [hc] at hfa
    exact_mod_cast hfa
  have hπc : ((g.eval a' : intRing C) : HahnSeries ℝ k).orderTop = c := by rw [hπ, hc]
  have := isAdicComplete_intRing hC hπc hc0
  have hunit : IsUnit (g.derivative.eval a') := by
    have hd0 : f.derivative.eval a ≠ 0 := by
      intro h
      rw [h] at hf'a
      simp at hf'a
    have hdC : f.derivative.eval a ∈ C := by rw [← hd]; exact (g.derivative.eval a').2.1
    have hinv : (f.derivative.eval a)⁻¹ ∈ intRing C := by
      refine ⟨C.inv_mem hdC, ?_⟩
      have h := orderTop_inv (g := 0) (by rw [hf'a]; rfl)
      rw [h]
      simp
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
    simp only [Subring.coe_mul, hd, OneMemClass.coe_one]
    exact mul_inv_cancel₀ hd0
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian g hgm a'
    (Ideal.subset_span (Set.mem_singleton _)) (hunit.map _)
  refine ⟨b, b.2.1, ?_, ?_⟩
  · have h := congrArg (fun y : intRing C => (y : HahnSeries ℝ k)) hb.eq_zero
    simp only [ZeroMemClass.coe_zero] at h
    rw [heval, hg] at h
    exact h
  · rw [← pow_one (Ideal.span {g.eval a'}), mem_span_pow_iff hπc] at hba
    refine lt_of_lt_of_le ?_ hba
    simpa using hc0

end Hensel

/-! ### Lemma 3.57.1, part 1, and Corollary 9.37.17 -/

section Lemma57

/-- **Lemma 3.57.1, part 1.** The closure of a subfield `B` of `HahnSeries ℝ k` is henselian. -/
theorem isHenselian_closureField (B : Subfield (HahnSeries ℝ k)) :
    IsHenselian (closureField B) :=
  isHenselian_of_closed fun _ hx => mem_closureField_of_isInClosure hx

/-- The henselization of `B` lies in the closure of `B`. -/
theorem henselization_le_closureField (B : Subfield (HahnSeries ℝ k)) :
    henselization B ≤ closureField B :=
  sInf_le ⟨le_closureField B, isHenselian_closureField B⟩

variable (k) in
/-- **Lemma 3.57.1, part 1, inside `HahnSeries ℝ k`.** The henselization of a subfield `B` lies in the completion of `B`. This proves the statement `HenselizationInClosure k`. -/
theorem henselizationInClosure : HenselizationInClosure k :=
  fun B _ hx => henselization_le_closureField B hx

variable {Γ₀ : AddSubgroup ℝ} {p : ℕ} {δ : ℕ → ℝ}

/-- **Corollary 9.37.17, with no hypothesis.** Let `Γ₀` have a finite basis, let `p` be a prime, let `(δₙ)` be an exponent sequence in `Γ₀` with `R = {0}`, let `Y` have its support in `{-δₘ}`, and let `Z` have a nonzero coefficient at `-δₙ/p` for every `n`. Then no `c` in the completion of `L = h(K₀(Y))` has `ν(Z - c) > 0`. So `Z` is not in the completion of `L`, and `Z ∉ L`. -/
theorem corollary_9_37_17' {ι : Type*} [Finite ι] (bΓ : Basis ι ℤ Γ₀) (hp : p.Prime)
    (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) {Y Z : HahnSeries ℝ k}
    (hY : Y.support ⊆ range fun m => -δ m) (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0) :
    (∀ c, IsInClosure (henselization (baseField Γ₀ Y)) c → ¬0 < (Z - c).orderTop) ∧
      ¬IsInClosure (henselization (baseField Γ₀ Y)) Z ∧ Z ∉ henselization (baseField Γ₀ Y) :=
  corollary_9_37_17 (henselizationInClosure k) bΓ hp hδ hR hY hZ

/-- **Corollary 9.37.17 for `Z = ∑ₙ aₙ u^{-δₙ/p}`, with no hypothesis.** Let `k` have characteristic `p`, let `Γ₀` have a finite basis, let `(δₙ)` be an exponent sequence in `Γ₀` with `R = {0}`, and let every `aₙ` be nonzero. Put `Y = ∑ₙ aₙ^p u^{-δₙ}` and `L = h(K₀(Y))`. Then `Z^p = Y`, `Z` is not in the completion of `L`, `Z ∉ L`, and `[L(Z) : L] = p`. -/
theorem corollary_9_37_17_series' [hpF : Fact p.Prime] [CharP k p] {ι : Type*} [Finite ι]
    (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) {a : ℕ → k}
    (ha : ∀ n, a n ≠ 0) :
    rootSeries hδ hpF.out.pos a ^ p = ySeries p hδ a ∧
      ¬IsInClosure (henselization (baseField Γ₀ (ySeries p hδ a))) (rootSeries hδ hpF.out.pos a) ∧
      rootSeries hδ hpF.out.pos a ∉ henselization (baseField Γ₀ (ySeries p hδ a)) ∧
      finrank (henselization (baseField Γ₀ (ySeries p hδ a)))
        (IntermediateField.adjoin (henselization (baseField Γ₀ (ySeries p hδ a)))
          {rootSeries hδ hpF.out.pos a}) = p :=
  corollary_9_37_17_series (henselizationInClosure k) bΓ hδ hR ha

end Lemma57

end Singularity.T5HenselInClosure
