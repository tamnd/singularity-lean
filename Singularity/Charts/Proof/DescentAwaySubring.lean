/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallStable

/-!
# Rings away from a product of coordinates

Item: the descent chart passes to toric refinements (C-S11, step N5a, generic part, first file).

For a subring `R` of a field and `ζ ∈ R`, the ring `R[1/ζ]` of elements `x` with `x ζ^n ∈ R`,
and the extension of a ring hom `π` of `R` with `π(ζ) ≠ 0` to it. These are the tools for
`Singularity.Charts.Proof.DescentRefineBall`, where `ζ` is the product of the coordinates of a
chart.

## Main results

* `Charts.awaySubring`, `Charts.awayHom`: the ring `R[1/ζ]` of elements `x` with `x ζ^n ∈ R`,
  and the extension `x ↦ π(x ζ^n) / π(ζ)^n` of a ring hom `π` of `R` with `π(ζ) ≠ 0`.
* `Charts.mem_awaySubring_of_mul_prod`: `x z^n ∈ R` gives `x ∈ R[1/ζ]` for `ζ = z_1 ⋯ z_r`.
* `Charts.absVal_sub_lt_of_mul_sub_lt`: `|XQ - xq| < |xq|` and `|Q - q| < |q|` give `|X - x| < |x|`.
* `Charts.IsBallPoint.absVal_map_prod_pow_sub_lt`: a ball point moves a monomial in the
  coordinates by less than its absolute value.

## The proofs

The value `π(x ζ^n) / π(ζ)^n` does not depend on `n`, since `π(x ζ^m) π(ζ)^n = π(x ζ^n) π(ζ)^m`
in `R`. Additivity and multiplicativity follow by taking a common power of `ζ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

section Away

variable {K : Type*} [Field K]

/-- The elements `x` of `K` with `x ζ^n ∈ R` for some `n`. -/
def awaySubring (R : Subring K) (ζ : K) (hζ : ζ ∈ R) : Subring K where
  carrier := {x | ∃ n : ℕ, x * ζ ^ n ∈ R}
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have e : x * y * ζ ^ (m + n) = x * ζ ^ m * (y * ζ ^ n) := by ring
    rw [e]
    exact R.mul_mem hm hn
  one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact R.one_mem⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have e : (x + y) * ζ ^ (m + n) = x * ζ ^ m * ζ ^ n + y * ζ ^ n * ζ ^ m := by ring
    rw [e]
    exact R.add_mem (R.mul_mem hm (R.pow_mem hζ n)) (R.mul_mem hn (R.pow_mem hζ m))
  zero_mem' := ⟨0, by rw [zero_mul]; exact R.zero_mem⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [neg_mul]; exact R.neg_mem hn⟩

theorem mem_awaySubring {R : Subring K} {ζ : K} (hζ : ζ ∈ R) {x : K} :
    x ∈ awaySubring R ζ hζ ↔ ∃ n : ℕ, x * ζ ^ n ∈ R :=
  Iff.rfl

theorem le_awaySubring {R : Subring K} {ζ : K} (hζ : ζ ∈ R) : R ≤ awaySubring R ζ hζ :=
  fun x hx => (mem_awaySubring hζ).2 ⟨0, by rwa [pow_zero, mul_one]⟩

/-- An element `x` with `x z^n ∈ R` lies in `R[1/ζ]` for `ζ = z_1 ⋯ z_r`. -/
theorem mem_awaySubring_of_mul_prod {R : Subring K} {r : ℕ} {z : Fin r → K} (hz : ∀ i, z i ∈ R)
    {x : K} (n : Fin r → ℕ) (hx : x * ∏ i, z i ^ n i ∈ R) :
    x ∈ awaySubring R (∏ i, z i) (prod_mem fun i _ => hz i) := by
  refine (mem_awaySubring _).2 ⟨∑ i, n i, ?_⟩
  have e : x * (∏ i, z i) ^ ∑ i, n i =
      (x * ∏ i, z i ^ n i) * ∏ i, z i ^ (∑ j, n j - n i) := by
    rw [← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul_pow_sub _
      (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i))).symm
  rw [e]
  exact R.mul_mem hx (prod_mem fun i _ => pow_mem (hz i) _)

theorem map_mul_pow_eq {R : Subring K} {ζ : K} (hζ : ζ ∈ R) (π : R →+* K) (x : K) {m n : ℕ}
    (r s : R) (hr : (r : K) = x * ζ ^ m) (hs : (s : K) = x * ζ ^ n) :
    π r * π ⟨ζ, hζ⟩ ^ n = π s * π ⟨ζ, hζ⟩ ^ m := by
  have h : r * ⟨ζ, hζ⟩ ^ n = s * ⟨ζ, hζ⟩ ^ m :=
    Subtype.ext (by rw [Subring.coe_mul, Subring.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_pow, hr, hs]; ring)
  simpa only [map_mul, map_pow] using congrArg π h

/-- The value `π(x ζ^n) / π(ζ)^n` at `x ∈ R[1/ζ]`. -/
noncomputable def awayFun {R : Subring K} {ζ : K} (hζ : ζ ∈ R) (π : R →+* K)
    (x : awaySubring R ζ hζ) : K :=
  π ⟨x * ζ ^ ((mem_awaySubring hζ).1 x.2).choose, ((mem_awaySubring hζ).1 x.2).choose_spec⟩ /
    π ⟨ζ, hζ⟩ ^ ((mem_awaySubring hζ).1 x.2).choose

theorem awayFun_eq {R : Subring K} {ζ : K} (hζ : ζ ∈ R) {π : R →+* K} (hπ : π ⟨ζ, hζ⟩ ≠ 0)
    (x : awaySubring R ζ hζ) {n : ℕ} (r : R) (hr : (r : K) = x * ζ ^ n) :
    awayFun hζ π x = π r / π ⟨ζ, hζ⟩ ^ n := by
  unfold awayFun
  rw [div_eq_div_iff (pow_ne_zero _ hπ) (pow_ne_zero _ hπ)]
  exact map_mul_pow_eq hζ π x _ r rfl hr

/-- The extension of `π` to `R[1/ζ]`. -/
noncomputable def awayHom {R : Subring K} {ζ : K} (hζ : ζ ∈ R) {π : R →+* K}
    (hπ : π ⟨ζ, hζ⟩ ≠ 0) : awaySubring R ζ hζ →+* K where
  toFun := awayFun hζ π
  map_one' := by
    rw [awayFun_eq hζ hπ 1 (n := 0) 1 (by simp), map_one, pow_zero, div_one]
  map_zero' := by
    rw [awayFun_eq hζ hπ 0 (n := 0) 0 (by simp), map_zero, zero_div]
  map_mul' x y := by
    obtain ⟨m, hm⟩ := (mem_awaySubring hζ).1 x.2
    obtain ⟨n, hn⟩ := (mem_awaySubring hζ).1 y.2
    rw [awayFun_eq hζ hπ (x * y) (n := m + n) (⟨_, hm⟩ * ⟨_, hn⟩) (by push_cast; ring),
      awayFun_eq hζ hπ x ⟨_, hm⟩ rfl, awayFun_eq hζ hπ y ⟨_, hn⟩ rfl, map_mul, pow_add,
      div_mul_div_comm]
  map_add' x y := by
    obtain ⟨m, hm⟩ := (mem_awaySubring hζ).1 x.2
    obtain ⟨n, hn⟩ := (mem_awaySubring hζ).1 y.2
    rw [awayFun_eq hζ hπ (x + y) (n := m + n)
        (⟨_, hm⟩ * ⟨ζ, hζ⟩ ^ n + ⟨_, hn⟩ * ⟨ζ, hζ⟩ ^ m) (by push_cast; ring),
      awayFun_eq hζ hπ x ⟨_, hm⟩ rfl, awayFun_eq hζ hπ y ⟨_, hn⟩ rfl,
      div_add_div _ _ (pow_ne_zero _ hπ) (pow_ne_zero _ hπ), map_add, map_mul, map_mul, map_pow,
      map_pow, pow_add]
    ring

theorem awayHom_of_mem {R : Subring K} {ζ : K} (hζ : ζ ∈ R) {π : R →+* K} (hπ : π ⟨ζ, hζ⟩ ≠ 0)
    (x : K) (hx : x ∈ R) : awayHom hζ hπ ⟨x, le_awaySubring hζ hx⟩ = π ⟨x, hx⟩ := by
  change awayFun hζ π _ = _
  rw [awayFun_eq hζ hπ _ (n := 0) ⟨x, hx⟩ (by simp), pow_zero, div_one]

end Away

/-- `|XQ - xq| < |xq|` and `|Q - q| < |q|` give `|X - x| < |x|`. -/
theorem absVal_sub_lt_of_mul_sub_lt {X x Q q : Ω} (hP : absVal (X * Q - x * q) < absVal (x * q))
    (hQ : absVal (Q - q) < absVal q) : absVal (X - x) < absVal x := by
  have hQq : absVal Q = absVal q := Valuation.map_eq_of_sub_lt _ hQ
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hP
  have h : absVal ((X - x) * Q) < absVal (x * q) := by
    rw [show (X - x) * Q = (X * Q - x * q) + -(x * (Q - q)) by ring]
    refine Valuation.map_add_lt _ hP ?_
    rw [Valuation.map_neg, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hQ ((Valuation.pos_iff _).2 hx)
  rw [map_mul, map_mul, hQq] at h
  exact lt_of_mul_lt_mul_right h zero_le

/-- A ball point moves a monomial in the coordinates by less than its absolute value. -/
theorem IsBallPoint.absVal_map_prod_pow_sub_lt {S : Subring Ω} {r : ℕ} {z : Fin r → Ω}
    {η : ℝ≥0} {π : S →+* Ω} (hπ : IsBallPoint k S z η π) (hz : ∀ i, z i ∈ S) (n : Fin r → ℕ)
    (h : ∏ i, z i ^ n i ∈ S) :
    absVal (π ⟨∏ i, z i ^ n i, h⟩ - ∏ i, z i ^ n i) < absVal (∏ i, z i ^ n i) := by
  have e : (⟨∏ i, z i ^ n i, h⟩ : S) = ∏ i, (⟨z i, hz i⟩ : S) ^ n i := Subtype.ext (by simp)
  rw [e, map_prod]
  simp only [map_pow]
  exact absVal_prod_pow_sub_prod_pow_lt _ _ fun i _ => hπ.coord i (hz i)

end Singularity.Charts
