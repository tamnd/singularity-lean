/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.EtaleExchange.HasseBound

/-!
# The derivation of a completion: Lemma 9.10.1, part 1

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Volume 9, Section 9.10 of the handbook. It proves the named statement `CompletionDerivation` of `Singularity.Valuation.EtaleExchange.Basic`, that is Lemma 9.10.1, part 1, for an arbitrary subfield `K` of the big field `𝕄 = HahnSeries ℝ k`, with `𝕄` algebraically closed.

## Main definitions

* `IsPreDerivation B Λ d`: the map `d` sends the subfield `B` into `B`, is additive and satisfies the Leibniz rule on `B`, and has `ν(d b) ≥ ν(b) - Λ` on `B`.
* `extDeriv B Λ d`: the continuous extension of `d` to the closure of `B`.
* `ratDeriv K V`: the derivative `d/dV` on `K(V)`, given by `(A/C)' = (A' C - A C')/C²`.

## Main results

* `IsPreDerivation.isBoundedDerivation`: the continuous extension of a bounded derivation of `K(V)` with `d K = 0` and `d V = 1` is a bounded derivation of `L_V`.
* `isPreDerivation_ratDeriv`: `d/dV` is a bounded derivation of `K(V)`. The bound is Lemma 9.4.2 with `j = 1`.
* **Lemma 9.10.1, part 1.** `completionDerivation_holds : CompletionDerivation`.

## The proof

The element `V` is transcendental over `K`, so the quotient rule gives a well defined derivation `d/dV` of `K(V)`. Lemma 9.4.2 gives `ν(A'(V)) ≥ ν(A(V)) - Λ`, and from this `ν(d y) ≥ ν(y) - Λ` on `K(V)`. Then `d` maps Cauchy sequences to Cauchy sequences, and `𝕄` is complete (`T5HenselInClosure.exists_limit`). The extension `D y` is the limit of `d bₙ` for `bₙ → y`. It is characterized by the property `ν(D y - d b) ≥ ν(y - b) - Λ` for all `b ∈ K(V)`, and the sum and the Leibniz rule pass to the limit.

## What is not proved

* Target T5 is not proved.
* The uniqueness of `∂` in Lemma 9.10.1, part 1, is not stated in Lean.

## References

* The handbook, Volume 9, Section 9.10 (Lemma 9.10.1) and Section 9.4 (Lemma 9.4.2).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5EtaleExchange

open Polynomial HahnSeries IntermediateField
open Singularity.T5TestTwoHahn Singularity.T5HenselInClosure

universe u

variable {k : Type*} [Field k]

/-! ### The continuous extension of a bounded derivation -/

section Extension

/-- The map `d` is a bounded derivation of the subfield `B`: it maps `B` into `B`, it is additive and satisfies the Leibniz rule on `B`, and `ν(d b) ≥ ν(b) - Λ` for `b ∈ B`. -/
structure IsPreDerivation (B : Subfield (HahnSeries ℝ k)) (Λ : ℝ)
    (d : HahnSeries ℝ k → HahnSeries ℝ k) : Prop where
  map_mem : ∀ b ∈ B, d b ∈ B
  map_add : ∀ b ∈ B, ∀ c ∈ B, d (b + c) = d b + d c
  map_mul : ∀ b ∈ B, ∀ c ∈ B, d (b * c) = b * d c + c * d b
  bound : ∀ b ∈ B, ∀ R : ℝ, (R : WithTop ℝ) ≤ b.orderTop →
    ((R - Λ : ℝ) : WithTop ℝ) ≤ (d b).orderTop

/-- The element `z` is a value at `y` of the continuous extension of `d`: `ν(z - d b) ≥ ν(y - b) - Λ` for each `b ∈ B`. -/
def IsLimitDeriv (B : Subfield (HahnSeries ℝ k)) (Λ : ℝ) (d : HahnSeries ℝ k → HahnSeries ℝ k)
    (y z : HahnSeries ℝ k) : Prop :=
  ∀ R : ℝ, ∀ b ∈ B, (R : WithTop ℝ) ≤ (y - b).orderTop →
    ((R - Λ : ℝ) : WithTop ℝ) ≤ (z - d b).orderTop

open Classical in
/-- **The continuous extension of `d`** to the closure of `B`. At `y` it is the value `z` with `IsLimitDeriv B Λ d y z`, if there is one. -/
noncomputable def extDeriv (B : Subfield (HahnSeries ℝ k)) (Λ : ℝ)
    (d : HahnSeries ℝ k → HahnSeries ℝ k) (y : HahnSeries ℝ k) : HahnSeries ℝ k :=
  if h : ∃ z, IsLimitDeriv B Λ d y z then h.choose else 0

namespace IsPreDerivation

variable {B : Subfield (HahnSeries ℝ k)} {Λ : ℝ} {d : HahnSeries ℝ k → HahnSeries ℝ k}
  (hd : IsPreDerivation B Λ d)
include hd

theorem map_zero : d 0 = 0 := by
  have h := hd.map_add 0 B.zero_mem 0 B.zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem map_sub {b c : HahnSeries ℝ k} (hb : b ∈ B) (hc : c ∈ B) : d (b - c) = d b - d c := by
  have h := hd.map_add (b - c) (sub_mem hb hc) c hc
  rw [sub_add_cancel] at h
  linear_combination -h

theorem bound_sub {b c : HahnSeries ℝ k} (hb : b ∈ B) (hc : c ∈ B) {R : ℝ}
    (h : (R : WithTop ℝ) ≤ (b - c).orderTop) :
    ((R - Λ : ℝ) : WithTop ℝ) ≤ (d b - d c).orderTop := by
  rw [← hd.map_sub hb hc]
  exact hd.bound _ (sub_mem hb hc) R h

/-- **Existence of the extension.** If `y` is a limit of elements of `B`, then the limit of `d bₙ` for `bₙ → y` is a value of the extension at `y`. This uses the completeness of `HahnSeries ℝ k`. -/
theorem exists_limitDeriv {y : HahnSeries ℝ k} (hy : IsInClosure B y) :
    ∃ z, IsLimitDeriv B Λ d y z := by
  choose b hb hyb using fun n : ℕ => hy n
  have hdiff : ∀ m n : ℕ, m ≤ n → ((m : ℝ) : WithTop ℝ) ≤ (b n - b m).orderTop := by
    intro m n hmn
    have h1 : b n - b m = (y - b m) - (y - b n) := by ring
    have hmn' : ((m : ℝ) : WithTop ℝ) ≤ ((n : ℝ) : WithTop ℝ) :=
      WithTop.coe_le_coe.2 (Nat.cast_le.2 hmn)
    rw [h1]
    exact le_orderTop_sub (hyb m).le (hmn'.trans (hyb n).le)
  obtain ⟨L, hL⟩ := exists_limit (fun n => d (b n)) (fun n => (n : ℝ) - Λ)
    (fun g => by
      obtain ⟨n, hn⟩ := exists_nat_gt (g + Λ)
      exact ⟨n, by linarith⟩)
    (fun m n hmn => hd.bound_sub (hb n) (hb m) (hdiff m n hmn))
  refine ⟨L, fun R c hc hR => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hLn : (((n : ℝ) - Λ : ℝ) : WithTop ℝ) ≤ (L - d (b n)).orderTop := hL n
  have h1 : L - d c = (L - d (b n)) + (d (b n) - d c) := by ring
  have h2 : b n - c = (y - c) - (y - b n) := by ring
  rw [h1]
  refine le_orderTop_add (coe_le_of_le hLn (by linarith)) (hd.bound_sub (hb n) hc ?_)
  rw [h2]
  exact le_orderTop_sub hR ((WithTop.coe_le_coe.2 hn).trans (hyb n).le)

omit hd in
/-- **Uniqueness of the extension.** A value `z` of the extension at `y` is equal to each `w` that is approximated by the values `d b`. -/
theorem eq_of_limitDeriv {y z w : HahnSeries ℝ k} (hz : IsLimitDeriv B Λ d y z)
    (hw : ∀ R : ℝ, ∃ b ∈ B, (R : WithTop ℝ) ≤ (y - b).orderTop ∧
      ((R - Λ : ℝ) : WithTop ℝ) ≤ (w - d b).orderTop) : z = w := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_le fun R => ?_
  obtain ⟨b, hb, h1, h2⟩ := hw (R + Λ)
  have h3 := hz (R + Λ) b hb h1
  rw [add_sub_cancel_right] at h2 h3
  have h4 : z - w = (z - d b) - (w - d b) := by ring
  rw [h4]
  exact le_orderTop_sub h3 h2

theorem limitDeriv_extDeriv {y : HahnSeries ℝ k} (hy : IsInClosure B y) :
    IsLimitDeriv B Λ d y (extDeriv B Λ d y) := by
  have h := hd.exists_limitDeriv hy
  rw [extDeriv, dite_eq_left h]
  exact h.choose_spec

theorem extDeriv_eq {y w : HahnSeries ℝ k} (hy : IsInClosure B y)
    (hw : ∀ R : ℝ, ∃ b ∈ B, (R : WithTop ℝ) ≤ (y - b).orderTop ∧
      ((R - Λ : ℝ) : WithTop ℝ) ≤ (w - d b).orderTop) : extDeriv B Λ d y = w :=
  eq_of_limitDeriv (hd.limitDeriv_extDeriv hy) hw

theorem exists_approx {y : HahnSeries ℝ k} (hy : IsInClosure B y) (S : ℝ) :
    ∃ b ∈ B, (S : WithTop ℝ) < (y - b).orderTop ∧
      ((S - Λ : ℝ) : WithTop ℝ) ≤ (extDeriv B Λ d y - d b).orderTop := by
  obtain ⟨b, hb, h⟩ := hy S
  exact ⟨b, hb, h, hd.limitDeriv_extDeriv hy S b hb h.le⟩

/-- The extension agrees with `d` on `B`. -/
theorem extDeriv_of_mem {b : HahnSeries ℝ k} (hb : b ∈ B) : extDeriv B Λ d b = d b := by
  refine hd.extDeriv_eq (isInClosure_of_mem hb) fun R => ⟨b, hb, ?_, ?_⟩ <;>
    rw [sub_self, orderTop_zero] <;> exact le_top

theorem extDeriv_mem {y : HahnSeries ℝ k} (hy : y ∈ closureField B) :
    extDeriv B Λ d y ∈ closureField B := by
  refine mem_closureField.2 fun R => ?_
  obtain ⟨b, hb, _, h⟩ := hd.exists_approx (mem_closureField.1 hy) (R + Λ + 1)
  refine ⟨d b, hd.map_mem b hb, lt_of_lt_of_le ?_ h⟩
  rw [WithTop.coe_lt_coe]
  linarith

theorem extDeriv_add {y z : HahnSeries ℝ k} (hy : y ∈ closureField B) (hz : z ∈ closureField B) :
    extDeriv B Λ d (y + z) = extDeriv B Λ d y + extDeriv B Λ d z := by
  refine hd.extDeriv_eq (mem_closureField.1 (add_mem hy hz)) fun R => ?_
  obtain ⟨b1, hb1, h1, h1'⟩ := hd.exists_approx (mem_closureField.1 hy) R
  obtain ⟨b2, hb2, h2, h2'⟩ := hd.exists_approx (mem_closureField.1 hz) R
  refine ⟨b1 + b2, add_mem hb1 hb2, ?_, ?_⟩
  · have e : y + z - (b1 + b2) = (y - b1) + (z - b2) := by ring
    rw [e]
    exact le_orderTop_add h1.le h2.le
  · rw [hd.map_add b1 hb1 b2 hb2]
    have e : extDeriv B Λ d y + extDeriv B Λ d z - (d b1 + d b2) =
        (extDeriv B Λ d y - d b1) + (extDeriv B Λ d z - d b2) := by ring
    rw [e]
    exact le_orderTop_add h1' h2'

theorem extDeriv_mul {y z : HahnSeries ℝ k} (hy : y ∈ closureField B) (hz : z ∈ closureField B) :
    extDeriv B Λ d (y * z) = y * extDeriv B Λ d z + z * extDeriv B Λ d y := by
  set Dy := extDeriv B Λ d y with hDy
  set Dz := extDeriv B Λ d z with hDz
  refine hd.extDeriv_eq (mem_closureField.1 (mul_mem hy hz)) fun R => ?_
  obtain ⟨m1, hm1⟩ := exists_coe_le_orderTop y
  obtain ⟨m2, hm2⟩ := exists_coe_le_orderTop z
  obtain ⟨m3, hm3⟩ := exists_coe_le_orderTop Dy
  obtain ⟨m4, hm4⟩ := exists_coe_le_orderTop Dz
  obtain ⟨m, hmm1, hmm2, hmm3, hmm4⟩ : ∃ m : ℝ, m ≤ m1 ∧ m ≤ m2 ∧ m ≤ m3 ∧ m ≤ m4 :=
    ⟨min (min m1 m2) (min m3 m4), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hy' : (m : WithTop ℝ) ≤ y.orderTop := coe_le_of_le hm1 hmm1
  have hz' : (m : WithTop ℝ) ≤ z.orderTop := coe_le_of_le hm2 hmm2
  have hDy' : (m : WithTop ℝ) ≤ Dy.orderTop := coe_le_of_le hm3 hmm3
  have hDz' : (m : WithTop ℝ) ≤ Dz.orderTop := coe_le_of_le hm4 hmm4
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ :
      ∃ S : ℝ, R - m ≤ S ∧ R - Λ - m ≤ S ∧ m ≤ S ∧ m + Λ ≤ S :=
    ⟨max (max (R - m) (R - Λ - m)) (max m (m + Λ)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨b1, hb1, h1, h1'⟩ := hd.exists_approx (mem_closureField.1 hy) S
  obtain ⟨b2, hb2, h2, h2'⟩ := hd.exists_approx (mem_closureField.1 hz) S
  have hb2v : (m : WithTop ℝ) ≤ b2.orderTop := by
    have e : b2 = z - (z - b2) := by ring
    rw [e]
    exact le_orderTop_sub hz' (coe_le_of_le h2.le hS3)
  have hdb1 : (m : WithTop ℝ) ≤ (d b1).orderTop := by
    have e : d b1 = Dy - (Dy - d b1) := by ring
    rw [e]
    exact le_orderTop_sub hDy' (coe_le_of_le h1' (by linarith))
  have hdb2 : (m : WithTop ℝ) ≤ (d b2).orderTop := by
    have e : d b2 = Dz - (Dz - d b2) := by ring
    rw [e]
    exact le_orderTop_sub hDz' (coe_le_of_le h2' (by linarith))
  refine ⟨b1 * b2, mul_mem hb1 hb2, ?_, ?_⟩
  · have e : y * z - b1 * b2 = y * (z - b2) + b2 * (y - b1) := by ring
    rw [e]
    exact le_orderTop_add (coe_le_of_le (coe_le_orderTop_mul hy' h2.le) (by linarith))
      (coe_le_of_le (coe_le_orderTop_mul hb2v h1.le) (by linarith))
  · rw [hd.map_mul b1 hb1 b2 hb2]
    have e : y * Dz + z * Dy - (b1 * d b2 + b2 * d b1) =
        (y * (Dz - d b2) + (y - b1) * d b2) + (z * (Dy - d b1) + (z - b2) * d b1) := by ring
    rw [e]
    refine le_orderTop_add (le_orderTop_add ?_ ?_) (le_orderTop_add ?_ ?_)
    · exact coe_le_of_le (coe_le_orderTop_mul hy' h2') (by linarith)
    · exact coe_le_of_le (coe_le_orderTop_mul h1.le hdb2) (by linarith)
    · exact coe_le_of_le (coe_le_orderTop_mul hz' h1') (by linarith)
    · exact coe_le_of_le (coe_le_orderTop_mul h2.le hdb1) (by linarith)

theorem extDeriv_bound {y : HahnSeries ℝ k} (hy : y ∈ closureField B) {R : ℝ}
    (hR : (R : WithTop ℝ) ≤ y.orderTop) :
    ((R - Λ : ℝ) : WithTop ℝ) ≤ (extDeriv B Λ d y).orderTop := by
  have h := hd.limitDeriv_extDeriv (mem_closureField.1 hy) R 0 B.zero_mem (by rwa [sub_zero])
  rwa [hd.map_zero, sub_zero] at h

end IsPreDerivation

/-- **The extension to `L_V`.** Let `d` be a bounded derivation of `K(V)` with `d K = 0` and `d V = 1`. Then its continuous extension is a bounded derivation of `L_V` in the sense of `IsBoundedDerivation`. -/
theorem IsPreDerivation.isBoundedDerivation {K : Subfield (HahnSeries ℝ k)}
    {V : HahnSeries ℝ k} {Λ : ℝ} {d : HahnSeries ℝ k → HahnSeries ℝ k}
    (hd : IsPreDerivation (KV K V) Λ d) (hK : ∀ c ∈ K, d c = 0) (hV : d V = 1) :
    IsBoundedDerivation K V Λ (extDeriv (KV K V) Λ d) where
  map_mem _ hy := hd.extDeriv_mem hy
  map_add _ hy _ hz := hd.extDeriv_add hy hz
  map_mul _ hy _ hz := hd.extDeriv_mul hy hz
  map_of_mem c hc := by rw [hd.extDeriv_of_mem (le_KV K V hc), hK c hc]
  map_self := by rw [hd.extDeriv_of_mem (mem_KV_self K V), hV]
  bound _ hy _ hR := hd.extDeriv_bound hy hR

end Extension

/-! ### The derivative `d/dV` on `K(V)` -/

section Rational

open Classical in
/-- **The derivative `d/dV` on `K(V)`.** For `y = A(V)/C(V)` with `A, C ∈ K[X]` and `C(V) ≠ 0`, it is `(A'(V) - y C'(V))/C(V)`, for a chosen pair `(A, C)`. It is `0` outside `K(V)`. -/
noncomputable def ratDeriv (K : Subfield (HahnSeries ℝ k)) (V y : HahnSeries ℝ k) :
    HahnSeries ℝ k :=
  if h : ∃ AQ : K[X] × K[X], aeval V AQ.2 ≠ 0 ∧ y = aeval V AQ.1 / aeval V AQ.2 then
    (aeval V (derivative h.choose.1) - y * aeval V (derivative h.choose.2)) / aeval V h.choose.2
  else 0

variable {K : Subfield (HahnSeries ℝ k)} {V : HahnSeries ℝ k}

/-- **The quotient rule.** If `V` is transcendental over `K`, then `ratDeriv K V y` does not depend on the choice of the pair `(A, C)`. -/
theorem ratDeriv_eq (hT : Transcendental K V) {y : HahnSeries ℝ k} {A Q : K[X]}
    (hQ : aeval V Q ≠ 0) (hy : y = aeval V A / aeval V Q) :
    ratDeriv K V y = (aeval V (derivative A) - y * aeval V (derivative Q)) / aeval V Q := by
  have h : ∃ AQ : K[X] × K[X], aeval V AQ.2 ≠ 0 ∧ y = aeval V AQ.1 / aeval V AQ.2 :=
    ⟨(A, Q), hQ, hy⟩
  rw [ratDeriv, dite_eq_left h]
  obtain ⟨hQ0, hy0⟩ := h.choose_spec
  set A0 := h.choose.1
  set Q0 := h.choose.2
  have hc : aeval V A0 / aeval V Q0 = aeval V A / aeval V Q := hy0.symm.trans hy
  rw [div_eq_div_iff hQ0 hQ] at hc
  have hpoly : A0 * Q = A * Q0 := by
    apply transcendental_iff_injective.1 hT
    rw [_root_.map_mul, _root_.map_mul]
    exact hc
  have hder := congrArg (fun P => aeval V (derivative P)) hpoly
  simp only [derivative_mul, _root_.map_add, _root_.map_mul] at hder
  have ha0 : aeval V A0 = y * aeval V Q0 := by rw [hy0, div_mul_cancel₀ _ hQ0]
  have ha : aeval V A = y * aeval V Q := by rw [hy, div_mul_cancel₀ _ hQ]
  rw [div_eq_div_iff hQ0 hQ]
  linear_combination hder - aeval V (derivative Q) * ha0 + aeval V (derivative Q0) * ha

variable [IsAlgClosed (HahnSeries ℝ k)] {Λ : ℝ}

/-- **`d/dV` is a bounded derivation of `K(V)`** (Lemma 9.10.1, part 1, on `K(V)`). The bound `ν(d y) ≥ ν(y) - Λ` is Lemma 9.4.2 with `j = 1`. -/
theorem isPreDerivation_ratDeriv
    (hΛ : ∀ a : HahnSeries ℝ k, IsAlgebraic K a → (V - a).orderTop ≤ (Λ : WithTop ℝ)) :
    IsPreDerivation (KV K V) Λ (ratDeriv K V) := by
  have hT := transcendental_of_bound hΛ
  refine ⟨fun y hy => ?_, fun y hy z hz => ?_, fun y hy z hz => ?_, fun y hy R hR => ?_⟩
  · obtain ⟨A, Q, hQ, hyA⟩ := exists_rep hy
    rw [ratDeriv_eq hT hQ hyA]
    exact div_mem (sub_mem (aeval_mem_KV K V _) (mul_mem hy (aeval_mem_KV K V _)))
      (aeval_mem_KV K V _)
  · obtain ⟨A, Q, hQ, hyA⟩ := exists_rep hy
    obtain ⟨B, R, hR, hzB⟩ := exists_rep hz
    have hQR : aeval V (Q * R) ≠ 0 := by
      rw [_root_.map_mul]
      exact mul_ne_zero hQ hR
    have hsum : y + z = aeval V (A * R + Q * B) / aeval V (Q * R) := by
      rw [hyA, hzB, div_add_div _ _ hQ hR]
      simp only [_root_.map_add, _root_.map_mul]
    rw [ratDeriv_eq hT hQR hsum, ratDeriv_eq hT hQ hyA, ratDeriv_eq hT hR hzB]
    simp only [derivative_mul, _root_.map_add, _root_.map_mul]
    rw [hyA, hzB]
    field_simp
    ring
  · obtain ⟨A, Q, hQ, hyA⟩ := exists_rep hy
    obtain ⟨B, R, hR, hzB⟩ := exists_rep hz
    have hQR : aeval V (Q * R) ≠ 0 := by
      rw [_root_.map_mul]
      exact mul_ne_zero hQ hR
    have hprod : y * z = aeval V (A * B) / aeval V (Q * R) := by
      rw [hyA, hzB, div_mul_div_comm]
      simp only [_root_.map_mul]
    rw [ratDeriv_eq hT hQR hprod, ratDeriv_eq hT hQ hyA, ratDeriv_eq hT hR hzB]
    simp only [derivative_mul, _root_.map_add, _root_.map_mul]
    rw [hyA, hzB]
    field_simp
    ring
  · obtain ⟨A, Q, hQ, hyA⟩ := exists_rep hy
    obtain ⟨g, hg⟩ := exists_orderTop_eq hQ
    rw [ratDeriv_eq hT hQ hyA]
    have ha : ((R + g : ℝ) : WithTop ℝ) ≤ (aeval V A).orderTop :=
      coe_add_le_of_div hQ hg (by rw [← hyA]; exact hR)
    have ha' := derivative_bound_aeval hΛ A _ ha
    have hq' := derivative_bound_aeval hΛ Q g hg.ge
    have hnum : ((R + g - Λ : ℝ) : WithTop ℝ) ≤
        (aeval V (derivative A) - y * aeval V (derivative Q)).orderTop :=
      le_orderTop_sub ha' (coe_le_of_le (coe_le_orderTop_mul hR hq') (by linarith))
    exact coe_le_of_le (coe_sub_le_orderTop_div hnum hg) (by linarith)

omit [IsAlgClosed (HahnSeries ℝ k)] in
theorem ratDeriv_of_mem (hT : Transcendental K V) {c : HahnSeries ℝ k} (hc : c ∈ K) :
    ratDeriv K V c = 0 := by
  have hc' : c = aeval V (Polynomial.C (⟨c, hc⟩ : K)) / aeval V (1 : K[X]) := by
    rw [aeval_C, _root_.map_one, div_one]
    rfl
  rw [ratDeriv_eq hT (by rw [_root_.map_one]; exact one_ne_zero) hc']
  simp

omit [IsAlgClosed (HahnSeries ℝ k)] in
theorem ratDeriv_self (hT : Transcendental K V) : ratDeriv K V V = 1 := by
  have hV : V = aeval V (X : K[X]) / aeval V (1 : K[X]) := by
    rw [aeval_X, _root_.map_one, div_one]
  rw [ratDeriv_eq hT (by rw [_root_.map_one]; exact one_ne_zero) hV]
  simp

/-- **Lemma 9.10.1, part 1, with an explicit derivation.** The continuous extension of `d/dV` to `L_V` is a bounded derivation of `L_V`. -/
theorem isBoundedDerivation_extDeriv_ratDeriv
    (hΛ : ∀ a : HahnSeries ℝ k, IsAlgebraic K a → (V - a).orderTop ≤ (Λ : WithTop ℝ)) :
    IsBoundedDerivation K V Λ (extDeriv (KV K V) Λ (ratDeriv K V)) :=
  (isPreDerivation_ratDeriv hΛ).isBoundedDerivation
    (fun _ hc => ratDeriv_of_mem (transcendental_of_bound hΛ) hc)
    (ratDeriv_self (transcendental_of_bound hΛ))

end Rational

/-- **Lemma 9.10.1, part 1** (Volume 9 of the handbook). Let `𝕄 = HahnSeries ℝ k` be algebraically closed, let `K` be a subfield of `𝕄`, and let `ν(V - a) ≤ Λ` for each `a` algebraic over `K`. Then `L_V` has a derivation `∂` over `K` with `∂ V = 1` and `ν(∂ y) ≥ ν(y) - Λ`. -/
theorem completionDerivation_holds : CompletionDerivation.{u} := by
  intro k _ _ K V Λ hΛ
  exact ⟨_, isBoundedDerivation_extDeriv_ratDeriv hΛ⟩

end Singularity.T5EtaleExchange
