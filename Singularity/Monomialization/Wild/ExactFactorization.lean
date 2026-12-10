/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Singularity.Monomialization.Chart.Monomial

/-!
# The exact reduced factorization

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook. The second claim
asks for `ψ(U)` to be a monomial times `ψ'(ζ)` up to a factor that is a unit in every chart in
which `ψ'(ζ)` is a monomial. An error that is only small in absolute value does not give this in
several variables: `x_2^n` is small for large `n` without being a multiple of `x_1`. The form
that works is an error in the ideal `(x_1, ..., x_r)^N` for every `N`:

`ψ(U) ζ^L = P (ψ'(ζ) + ζ^L ∑_{|α| = N} s_α x^α)`

with the `s_α` in a fixed ring `R`. This file names that form as a Prop and proves the step of
the charts up and down that uses it: in a chart `D` with `R ⊆ R_D`, in which `ζ` is a unit, `P`
and `ψ'(ζ)` are monomials and each `x_i` is an adapted monomial with `|x_i| < 1`, the element
`ψ(U)` is a monomial. The order `N` is chosen after `D`, larger than the exponents of `ψ'(ζ)`.

## Main definitions

* `HasExactReducedFactorization R x ψU P ψ'ζ ζ L`: for every `N` there are `s_α ∈ R` with
  `ψU ζ^L = P (ψ'ζ + ζ^L ∑_{|α| = N} s_α x^α)`.

## Main results

* `isMonomial_of_eq_mul_add`: if `ψU ζ^L = P (β + E)` with `ζ` a unit, `P` and `β` monomials and
  `E / β` in the maximal ideal of `R_D`, then `ψU` is a monomial.
* `exists_div_mem_absVal_lt_one`: for adapted monomials `x_i` with `|x_i| < 1` and a monomial `β`
  there is `N` with `x^α / β` in the maximal ideal of `R_D` for every `|α| = N`.
* `isMonomial_of_hasExactReducedFactorization`: the step above.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The exact reduced factorization of the outside case, the form the charts up and down use
(the fourth claim after Statement 16.5.6). For every `N` there are `s_α ∈ R`, for `α ∈ ℕ^n` with
`|α| = N`, such that `ψU ζ^L = P (ψ'ζ + ζ^L ∑_{|α| = N} s_α x^α)`. The error lies in the ideal
`(x_1, ..., x_n)^N` of `R`; the ideal `(x_1 ⋯ x_n)^N` would be too small. -/
def HasExactReducedFactorization (R : Subalgebra k (HahnSeries ℝ κ)) {n : ℕ}
    (x : Fin n → HahnSeries ℝ κ) (ψU P ψ'ζ ζ : HahnSeries ℝ κ) (L : ℕ) : Prop :=
  ∀ N : ℕ, ∃ s : (Fin n → ℕ) → HahnSeries ℝ κ, (∀ α, s α ∈ R) ∧
    ψU * ζ ^ L = P * (ψ'ζ + ζ ^ L * ∑ α ∈ Finset.Nat.antidiagonalTuple n N,
      s α * ∏ i, x i ^ α i)

variable {F : IntermediateField k (HahnSeries ℝ κ)} {D : Chart k κ}

/-- A monomial of a chart with non-zero monomial coordinates is non-zero. -/
theorem ne_zero_of_isMonomial (hz : ∀ i, D.z i ≠ 0) {β : HahnSeries ℝ κ}
    (hβ : IsMonomial D β) : β ≠ 0 := by
  obtain ⟨e, he, m, rfl⟩ := hβ
  exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz i))

/-- If `ψU ζ^L = P (β + E)` in a regular local chart `D`, with `ζ` a unit of `R_D`, `P` and `β`
monomials, `E / β ∈ R_D` and `|E / β| < 1`, then `ψU` is a monomial of `D`: it is
`P β (1 + E / β) ζ^{-L}`, and `1 + E / β` is a unit. -/
theorem isMonomial_of_eq_mul_add (hD : IsRegularLocalChart F D) {ψU P β ζ E : HahnSeries ℝ κ}
    {L : ℕ} (hfac : ψU * ζ ^ L = P * (β + E)) (hζ : IsUnitIn D.ring ζ) (hP : IsMonomial D P)
    (hβ : IsMonomial D β) (hE : E / β ∈ D.ring) (hE1 : absVal (E / β) < 1) :
    IsMonomial D ψU := by
  have hz := hD.z_ne_zero
  have hβ0 := ne_zero_of_isMonomial hz hβ
  have hζL : ζ ^ L ≠ 0 := pow_ne_zero _ hζ.2.1
  have heq : ψU = P * β * (1 + E / β) * (ζ ^ L)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hζL, hfac]
    field_simp
  have hu : IsUnitIn D.ring (1 + E / β) :=
    (isUnitIn_localRing_iff hD.model.2.2.2).2
      ⟨add_mem (one_mem _) hE, Valuation.map_one_add_of_lt _ hE1⟩
  rw [heq]
  exact isMonomial_mul hz (isMonomial_mul hz (isMonomial_mul hz hP hβ) (isMonomial_of_isUnitIn hu))
    (isMonomial_inv (isMonomial_pow hz (isMonomial_of_isUnitIn hζ) L))

/-- A product `x^α` with `|α| ≥ 1` of elements of absolute value less than `1` has absolute
value less than `1`. -/
theorem absVal_prod_pow_lt_one {n N : ℕ} {x : Fin n → HahnSeries ℝ κ}
    (hx : ∀ i, absVal (x i) < 1) {α : Fin n → ℕ} (hα : ∑ i, α i = N) (hN : 1 ≤ N) :
    absVal (∏ i, x i ^ α i) < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hα
    omega
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_pow]
  exact (mul_le_of_le_one_right' (Finset.prod_le_one fun j _ => by
    rw [map_pow]; exact pow_le_one₀ zero_le (hx j).le)).trans_lt (pow_lt_one₀ zero_le (hx i) hi)

/-- The full monomial `z_1 ⋯ z_r` of a chart, raised to a large power and divided by a monomial
`β`, is a product `e^{-1} ∏ z_j^{t_j}` with all `t_j ≥ 1`; so it lies in the maximal ideal of
`R_D` when `r ≥ 1`. -/
theorem exists_pow_prod_div_mem (hD : IsRegularLocalChart F D) (hr : 0 < D.r)
    {β : HahnSeries ℝ κ} (hβ : IsMonomial D β) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → (∏ j, D.z j) ^ N / β ∈ D.ring ∧
      absVal ((∏ j, D.z j) ^ N / β) < 1 := by
  obtain ⟨e, he, m, rfl⟩ := hβ
  refine ⟨∑ j, (m j).toNat + 1, fun N hN => ?_⟩
  have hmN : ∀ j, m j < N := fun j => by
    have h1 : (m j).toNat ≤ ∑ j, (m j).toNat :=
      Finset.single_le_sum (f := fun j => (m j).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 := Int.self_le_toNat (m j)
    omega
  set t : Fin D.r → ℕ := fun j => ((N : ℤ) - m j).toNat
  have ht : ∀ j, ((t j : ℕ) : ℤ) = N - m j := fun j => Int.toNat_of_nonneg (by linarith [hmN j])
  have ht1 : ∀ j, t j ≠ 0 := fun j h => by
    have := ht j
    rw [h, Nat.cast_zero] at this
    linarith [hmN j]
  have heq : (∏ j, D.z j) ^ N / (e * ∏ j, D.z j ^ m j) = e⁻¹ * ∏ j, D.z j ^ t j := by
    rw [div_eq_mul_inv, mul_inv, ← Finset.prod_pow, ← Finset.prod_inv_distrib, mul_comm,
      mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast (D.z j) (t j), ht, zpow_sub₀ (hD.z_ne_zero j), zpow_natCast,
      div_eq_mul_inv, mul_comm]
  rw [heq]
  have hA := hD.model.2.2.2
  refine ⟨mul_mem he.2.2 (prod_mem fun j _ => pow_mem (hD.z_mem j) _), ?_⟩
  have i : Fin D.r := ⟨0, hr⟩
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_pow]
  refine (mul_le_of_le_one_left zero_le (absVal_le_one_of_mem_localRing hA he.2.2)).trans_lt
    ((mul_le_of_le_one_right' (Finset.prod_le_one fun j _ => by
      rw [map_pow]
      exact pow_le_one₀ zero_le (hD.absVal_z_lt_one j).le)).trans_lt
      (pow_lt_one₀ zero_le (hD.absVal_z_lt_one i) (ht1 i)))

/-- For adapted monomials `x_1, ..., x_n` of a regular local chart `D` with `|x_i| < 1` and a
monomial `β` there is an order `N` such that `x^α / β ∈ R_D` and `|x^α / β| < 1` for every
`α` with `|α| = N`. Each `x_i` is a multiple of the full monomial `z_1 ⋯ z_r`, so `x^α` is a
multiple of its `N`-th power. -/
theorem exists_div_mem_absVal_lt_one (hD : IsRegularLocalChart F D) {n : ℕ}
    {x : Fin n → HahnSeries ℝ κ} (hx : ∀ i, IsAdapted D (x i) ∧ absVal (x i) < 1)
    {β : HahnSeries ℝ κ} (hβ : IsMonomial D β) :
    ∃ N : ℕ, ∀ α ∈ Finset.Nat.antidiagonalTuple n N,
      (∏ i, x i ^ α i) / β ∈ D.ring ∧ absVal ((∏ i, x i ^ α i) / β) < 1 := by
  have hA := hD.model.2.2.2
  have hβ0 := ne_zero_of_isMonomial hD.z_ne_zero hβ
  have hxR : ∀ i, x i ∈ D.ring := fun i => (hx i).1.2.1 (hx i).2.le
  by_cases hr : D.r = 0
  · -- no monomial coordinates: `β` is a unit and `N = 1` works
    obtain ⟨e, he, m, hβe⟩ := hβ
    have h1 : ∏ j, D.z j ^ m j = 1 := by
      have : IsEmpty (Fin D.r) := by rw [hr]; infer_instance
      exact Finset.prod_of_isEmpty _
    rw [h1, mul_one] at hβe
    subst hβe
    refine ⟨1, fun α hα => ⟨?_, ?_⟩⟩
    · rw [div_eq_mul_inv]
      exact mul_mem (prod_mem fun i _ => pow_mem (hxR i) _) he.2.2
    · rw [map_div₀, ((isUnitIn_localRing_iff hA).1 he).2, div_one]
      exact absVal_prod_pow_lt_one (fun i => (hx i).2)
        (Finset.Nat.mem_antidiagonalTuple.1 hα) le_rfl
  · obtain ⟨N₀, hN₀⟩ := exists_pow_prod_div_mem hD (Nat.pos_of_ne_zero hr) hβ
    obtain ⟨hZ, hZ1⟩ := hN₀ N₀ le_rfl
    refine ⟨N₀, fun α hα => ?_⟩
    have hsum := Finset.Nat.mem_antidiagonalTuple.1 hα
    set Z := ∏ j, D.z j
    have hZ0 : Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hD.z_ne_zero j
    have hy : ∀ i, x i / Z ∈ D.ring := fun i => (hx i).1.2.2 (hx i).2
    have heq : (∏ i, x i ^ α i) / β = (∏ i, (x i / Z) ^ α i) * (Z ^ N₀ / β) := by
      rw [← hsum, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc', ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, div_mul_cancel₀ _ hZ0]
    rw [heq]
    refine ⟨mul_mem (prod_mem fun i _ => pow_mem (hy i) _) hZ, ?_⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (absVal_le_one_of_mem_localRing hA
      (prod_mem fun i _ => pow_mem (hy i) _))).trans_lt hZ1

/-- **The monomial step of the charts up and down** (the fourth claim after Statement 16.5.6).
Let `D` be a regular local chart and assume the exact reduced factorization
`ψU ζ^L = P (ψ'ζ + ζ^L ∑_{|α| = N} s_α x^α)` with `s_α ∈ R` for every `N`. If `R ⊆ R_D`, `ζ` is
a unit of `R_D`, `P` and `ψ'ζ` are monomials of `D` and each `x_i` is an adapted monomial of `D`
with `|x_i| < 1`, then `ψU` is a monomial of `D`. -/
theorem isMonomial_of_hasExactReducedFactorization (hD : IsRegularLocalChart F D)
    {R : Subalgebra k (HahnSeries ℝ κ)} {n : ℕ} {x : Fin n → HahnSeries ℝ κ}
    {ψU P ψ'ζ ζ : HahnSeries ℝ κ} {L : ℕ}
    (hfac : HasExactReducedFactorization R x ψU P ψ'ζ ζ L) (hR : R ≤ D.ring)
    (hx : ∀ i, IsAdapted D (x i) ∧ absVal (x i) < 1) (hζ : IsUnitIn D.ring ζ)
    (hP : IsMonomial D P) (hβ : IsMonomial D ψ'ζ) : IsMonomial D ψU := by
  have hA := hD.model.2.2.2
  obtain ⟨N, hN⟩ := exists_div_mem_absVal_lt_one hD hx hβ
  obtain ⟨s, hs, heq⟩ := hfac N
  have hβ0 := ne_zero_of_isMonomial hD.z_ne_zero hβ
  have hdiv : ζ ^ L * ∑ α ∈ Finset.Nat.antidiagonalTuple n N, s α * ∏ i, x i ^ α i =
      ψ'ζ * (ζ ^ L * ∑ α ∈ Finset.Nat.antidiagonalTuple n N,
        s α * ((∏ i, x i ^ α i) / ψ'ζ)) := by
    have hα : ∀ α, s α * ∏ i, x i ^ α i = ψ'ζ * (s α * ((∏ i, x i ^ α i) / ψ'ζ)) := fun α => by
      field_simp
    rw [Finset.sum_congr rfl fun α _ => hα α, ← Finset.mul_sum]
    ring
  rw [hdiv] at heq
  refine isMonomial_of_eq_mul_add hD heq hζ hP hβ (by
    rw [mul_div_cancel_left₀ _ hβ0]
    exact mul_mem (pow_mem hζ.1 _) (sum_mem fun α hα => mul_mem (hR (hs α)) (hN α hα).1)) ?_
  rw [mul_div_cancel_left₀ _ hβ0, map_mul, map_pow, ((isUnitIn_localRing_iff hA).1 hζ).2, one_pow,
    one_mul]
  exact Valuation.map_sum_lt _ one_ne_zero fun α hα => by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (absVal_le_one_of_mem_localRing hA (hR (hs α)))).trans_lt
      (hN α hα).2

end Singularity.Monomialization
