/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Example.CleanBlowupExamples
import Singularity.Example.CleanBlowupExample436
import Singularity.Invariant.OriginChartIota
import Singularity.Threefold.Polyhedron.CossartPiltantOmegaBounds
import Singularity.Invariant.LogJacobianDirectrix

/-!
# The invariants `ω` and `ι` of Examples 4.3.3, 4.3.5 and 4.3.6

This file computes the invariants `ω` and `ι` of three examples of Volume 6, Section 4.3 of the
handbook from the definitions `cpOmega` and `cpIota`. The files `CleanBlowupExamples` and
`CleanBlowupExample436` give the polynomial computations: the orders, the residual factors, the
residual orders `ε` and the charts. This file adds the values of `ω` and `ι` on top of them. The
variables `x_1, x_2, x_3, x_4` are `X 0, X 1, X 2, X 3` of `k[X 0, X 1, X 2, X 3]` over a field `k`,
and the divisor `E = div(∏_{i ∈ Δ} x_i)` is given by a finset `Δ` of indices.

## Main results

* Example 4.3.3, `p = 2`. At `x`, all four coordinates are in `E`, so `ω(x) = ε(x) = 2` and
  `ι(x) = (2, 2, 2)` (`example_4_3_3_cpOmega`, `example_4_3_3_cpIota`). At `x'`, with
  `E' = div(x_2 x_4)`, the initial form of `F'` has the derivative `x_2^2 x_4^2 ≠ 0` in the free
  coordinate `x_1`, so `ω(x') = ε(x') - 1 = 2` and `ι(x') = (2, 2, 2)`
  (`example_4_3_3_cpOmega'`, `example_4_3_3_cpIota'`).
* Example 4.3.5, `p = 2`. At the origin of each of the four charts all coordinates are in
  `E' = E`, so `ω(x') = ε(x')`. The values are `ω = 2, 0, 2, 2` and
  `ι = (2, 2, 2), (2, 0, 1), (2, 2, 2), (2, 2, 2)` (`example_4_3_5_cpOmega_0` to
  `example_4_3_5_cpOmega_3`, `example_4_3_5_cpIota_0` to `example_4_3_5_cpIota_3`).
* Example 4.3.6, `p = 3`. At `x`, `ω(x) = ε(x) = 3` and `ι(x) = (3, 3, 2)`
  (`example_4_3_6_cpOmega`, `example_4_3_6_cpIota`). At `x'`, with `E' = div(x_1 x_3 x_4)`, the
  initial form of the residual factor is `x_2^4`, its derivative in the free coordinate `x_2` is
  `x_2^3 ≠ 0` in characteristic `3`, so `ω(x') = ε(x') - 1 = 3` and `ι(x') = (3, 3, 2)`
  (`example_4_3_6_cpOmega'`, `example_4_3_6_cpIota'`).

The value `2` of `κ` stands for `κ ≥ 2`, as in `cpKappa`.

## What is not proved

The appeal to Lemma 4.3.1, condition (E) as a property of the triple `(S, h, E)`, the blowups as
schemes, and the count of the 40 points of Example 4.3.6. The series ring is replaced by the
polynomial ring.

## References

* Volume 6, Section 4.3 of the handbook: Examples 4.3.3, 4.3.5 and 4.3.6.
* Volume 6, Section 3.2 of the handbook: Definition 3.2.5 of `ω` and `ι`.
-/

open MvPolynomial Finsupp

namespace Singularity.Examples

/-! ### General facts -/

section General

variable {k : Type*} [Field k]

private theorem cbo_eq_of_add_one {w : ℕ∞} {n : ℕ} (h : w + 1 = ((n + 1 : ℕ) : ℕ∞)) : w = n := by
  cases w using ENat.recTopCoe with
  | top => rw [top_add] at h; exact absurd h (ENat.top_ne_natCast _)
  | coe m =>
    have hm : m + 1 = n + 1 := by exact_mod_cast h
    exact_mod_cast (by omega : m = n)

private theorem cbo_le_ord {A : MvPolynomial (Fin 4) k} {a b : ℕ} (h : ord A = a) (hab : b ≤ a) :
    (b : ℕ∞) ≤ ord A := by
  rw [h]
  exact_mod_cast hab

private theorem cbo_hc_add {A B : MvPolynomial (Fin 4) k} {n m : ℕ} (hA : A.IsHomogeneous n)
    (hB : (m : ℕ∞) ≤ ord B) (hnm : n < m) : homogeneousComponent n (A + B) = A := by
  have h : (n : ℕ∞) < ord B := lt_of_lt_of_le (by exact_mod_cast hnm) hB
  rw [map_add, homogeneousComponent_eq_self hA, homogeneousComponent_eq_zero_of_lt_ord h, add_zero]

/-- The first case of Definition 3.2.5, read on the initial form of `g`: if `ε = d + 1` and
`∂_j in(g) ≠ 0` for a free `j`, then `ω = d`. -/
private theorem cbo_cpOmega_of_exists {Δ : Finset (Fin 4)} {g : MvPolynomial (Fin 4) k}
    {d e : ℕ} (he : e = d + 1) (hd : ord (residualFactor Δ g) = e)
    (h : ∃ j ∉ Δ, pderiv j (homogeneousComponent (ord g).toNat g) ≠ 0) : cpOmega Δ g = d := by
  subst he
  have h1 := cpOmega_add_one_of_exists h
  rw [hd] at h1
  exact cbo_eq_of_add_one h1

/-- The first case of Definition 3.2.5, read on the residual factor: if `ε = d + 1` and
`∂_j in(G) ≠ 0` for a free `j`, then `ω = d`. -/
private theorem cbo_cpOmega_of_pderiv_ne {Δ : Finset (Fin 4)} {g G : MvPolynomial (Fin 4) k}
    {d e : ℕ} (hG : residualFactor Δ g = G) (he : e = d + 1) (hd : ord G = e) {j : Fin 4}
    (hj : j ∉ Δ) (hne : pderiv j (homogeneousComponent e G) ≠ 0) : cpOmega Δ g = d := by
  subst he
  have hd' : ord (residualFactor Δ g) = ((d + 1 : ℕ) : ℕ∞) := by rw [hG, hd]
  have hex := (exists_pderiv_initialForm_ne_zero_iff hd').mpr ⟨j, hj, by rw [hG]; exact hne⟩
  have h1 := cpOmega_add_one_of_exists hex
  rw [hd'] at h1
  exact cbo_eq_of_add_one h1

private theorem cbo_cpIota_zero {p : ℕ} {Δ : Finset (Fin 4)} {g : MvPolynomial (Fin 4) k}
    (hm : (p : ℕ∞) ≤ ord g) (hω : cpOmega Δ g = 0) :
    cpIota p Δ g = toLex ((p : ℕ∞), toLex ((0 : ℕ∞), 1)) := by
  have hκ : cpKappa p Δ g = 1 := cpKappa_eq_one_iff.mpr (by rw [cpOmegaAt_of_le Δ hm, hω])
  rw [cpIota, cpMult_of_le hm, cpOmegaAt_of_le Δ hm, hω, hκ]

private theorem cbo_cpIota_ne {p w : ℕ} {Δ : Finset (Fin 4)} {g : MvPolynomial (Fin 4) k}
    (hm : (p : ℕ∞) ≤ ord g) (hω : cpOmega Δ g = w) (hw : w ≠ 0) :
    cpIota p Δ g = toLex ((p : ℕ∞), toLex ((w : ℕ∞), 2)) := by
  have h0 : cpOmegaAt p Δ g ≠ 0 := by
    rw [cpOmegaAt_of_le Δ hm, hω]
    exact fun h => hw (by exact_mod_cast h)
  have hκ : cpKappa p Δ g = 2 := by
    unfold cpKappa
    exact if_neg h0
  rw [cpIota, cpMult_of_le hm, cpOmegaAt_of_le Δ hm, hω, hκ]

end General

/-! ### Example 4.3.3 -/

section Example433

variable {k : Type*} [Field k]

/-- At `x`, all four coordinates are in `E`, so `ω(x) = ε(x) = 2`. Volume 6, Example 4.3.3 of the
handbook. -/
theorem example_4_3_3_cpOmega :
    cpOmega Finset.univ
      (X 0 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 2 ^ 3 + X 0 ^ 2 * X 2 * X 3 ^ 2 :
        MvPolynomial (Fin 4) k) = 2 := by
  rw [cpOmega_eq_of_forall_mem Finset.mem_univ]
  exact example_4_3_3_epsilon

private theorem cbo_433_ord :
    ord (X 0 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 2 ^ 3 + X 0 ^ 2 * X 2 * X 3 ^ 2 :
      MvPolynomial (Fin 4) k) = ((4 : ℕ) : ℕ∞) := by
  exact_mod_cast example_4_3_3_ord

/-- `ι(x) = (2, 2, κ)` with `κ ≥ 2`. The value `2` of `cpKappa` stands for `κ ≥ 2`. Volume 6,
Example 4.3.3 of the handbook. -/
theorem example_4_3_3_cpIota :
    cpIota 2 Finset.univ
      (X 0 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 2 ^ 3 + X 0 ^ 2 * X 2 * X 3 ^ 2 :
        MvPolynomial (Fin 4) k) = toLex ((2 : ℕ∞), toLex ((2 : ℕ∞), 2)) :=
  cbo_cpIota_ne (w := 2) (cbo_le_ord cbo_433_ord (by norm_num)) example_4_3_3_cpOmega
    (by norm_num)

/-- The derivative in the free coordinate `x_1` of the initial form of `F'` is `x_2^2 x_4^2`. -/
private theorem cbo_433'_pderiv :
    pderiv 0 (X 0 * X 1 ^ 2 * X 3 ^ 2 + X 1 ^ 2 * X 2 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 3 :
      MvPolynomial (Fin 4) k) = X 1 ^ 2 * X 3 ^ 2 := by
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X] <;> ring

/-- At `x'`, with `E' = div(x_2 x_4)`, the coordinate `x_1` is free and the derivative of the
initial form `x_1 x_2^2 x_4^2 + x_2^2 x_3 x_4^2 + x_3^2 x_4^3` in `x_1` is `x_2^2 x_4^2 ≠ 0`. So
`ω(x') = ε(x') - 1 = 2`. This is the appeal to Lemma 4.3.1 of the handbook, done here directly with
Definition 3.2.5. Volume 6, Example 4.3.3 of the handbook. -/
theorem example_4_3_3_cpOmega' :
    cpOmega {1, 3}
      (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 * X 1 ^ 2 * X 3 ^ 2 + X 1 ^ 2 * X 2 * X 3 ^ 2 +
        X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 + X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 3 + X 2 ^ 3 * X 3 ^ 3 +
        X 2 ^ 2 * X 3 ^ 3 : MvPolynomial (Fin 4) k) = 2 := by
  have hε : ord (residualFactor {1, 3}
      (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 * X 1 ^ 2 * X 3 ^ 2 + X 1 ^ 2 * X 2 * X 3 ^ 2 +
        X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 + X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 3 + X 2 ^ 3 * X 3 ^ 3 +
        X 2 ^ 2 * X 3 ^ 3 : MvPolynomial (Fin 4) k)) = ((3 : ℕ) : ℕ∞) := by
    exact_mod_cast example_4_3_3_epsilon'
  have h5 : (ord (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 * X 1 ^ 2 * X 3 ^ 2 +
      X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 + X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 3 +
      X 2 ^ 3 * X 3 ^ 3 + X 2 ^ 2 * X 3 ^ 3 : MvPolynomial (Fin 4) k)).toNat = 5 := by
    rw [example_4_3_3_ord', ENat.toNat_ofNat]
  refine cbo_cpOmega_of_exists (d := 2) (e := 3) rfl hε ⟨0, by simp, ?_⟩
  rw [h5, example_4_3_3_initialForm', cbo_433'_pderiv]
  exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

private theorem cbo_433'_ord :
    ord (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 * X 1 ^ 2 * X 3 ^ 2 + X 1 ^ 2 * X 2 * X 3 ^ 2 +
      X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 + X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 3 + X 2 ^ 3 * X 3 ^ 3 +
      X 2 ^ 2 * X 3 ^ 3 : MvPolynomial (Fin 4) k) = ((5 : ℕ) : ℕ∞) := by
  exact_mod_cast example_4_3_3_ord'

/-- `ι(x') = (2, 2, κ)` with `κ ≥ 2`, so `ι(x') = ι(x)` while `ε` goes up. Volume 6,
Example 4.3.3 of the handbook. -/
theorem example_4_3_3_cpIota' :
    cpIota 2 {1, 3}
      (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 * X 1 ^ 2 * X 3 ^ 2 + X 1 ^ 2 * X 2 * X 3 ^ 2 +
        X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 + X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 3 + X 2 ^ 3 * X 3 ^ 3 +
        X 2 ^ 2 * X 3 ^ 3 : MvPolynomial (Fin 4) k) = toLex ((2 : ℕ∞), toLex ((2 : ℕ∞), 2)) :=
  cbo_cpIota_ne (w := 2) (cbo_le_ord cbo_433'_ord (by norm_num)) example_4_3_3_cpOmega'
    (by norm_num)

end Example433

/-! ### Example 4.3.5 -/

section Example435

variable {k : Type*} [Field k]

/-- In the `x_1`-chart, `ω(x') = ε(x') = 2`. Volume 6, Example 4.3.5 of the handbook. -/
theorem example_4_3_5_cpOmega_0 :
    cpOmega Finset.univ (X 0 ^ 2 * X 1 ^ 2 * X 2 + X 0 ^ 3 * X 2 ^ 3 + X 0 ^ 3 * X 2 * X 3 ^ 2 :
      MvPolynomial (Fin 4) k) = 2 := by
  rw [cpOmega_eq_of_forall_mem Finset.mem_univ]
  exact (example_4_3_5_ord_0 (k := k)).2

/-- In the `x_2`-chart, `ω(x') = ε(x') = 0`. Volume 6, Example 4.3.5 of the handbook. -/
theorem example_4_3_5_cpOmega_1 :
    cpOmega Finset.univ
      (X 0 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 1 ^ 3 * X 2 ^ 3 + X 0 ^ 2 * X 1 ^ 3 * X 2 * X 3 ^ 2 :
        MvPolynomial (Fin 4) k) = 0 := by
  rw [cpOmega_eq_of_forall_mem Finset.mem_univ]
  exact (example_4_3_5_ord_1 (k := k)).2

/-- In the `x_3`-chart, `ω(x') = ε(x') = 2`. Volume 6, Example 4.3.5 of the handbook. -/
theorem example_4_3_5_cpOmega_2 :
    cpOmega Finset.univ
      (X 0 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 3 + X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 2 :
        MvPolynomial (Fin 4) k) = 2 := by
  rw [cpOmega_eq_of_forall_mem Finset.mem_univ]
  exact (example_4_3_5_ord_2 (k := k)).2

/-- In the `x_4`-chart, `ω(x') = ε(x') = 2`. Volume 6, Example 4.3.5 of the handbook. -/
theorem example_4_3_5_cpOmega_3 :
    cpOmega Finset.univ
      (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 + X 0 ^ 2 * X 2 * X 3 ^ 3 :
        MvPolynomial (Fin 4) k) = 2 := by
  rw [cpOmega_eq_of_forall_mem Finset.mem_univ]
  exact (example_4_3_5_ord_3 (k := k)).2

/-- In the `x_1`-chart, `ι(x') = (2, 2, κ)` with `κ ≥ 2`. Volume 6, Example 4.3.5 of the
handbook. -/
theorem example_4_3_5_cpIota_0 :
    cpIota 2 Finset.univ (X 0 ^ 2 * X 1 ^ 2 * X 2 + X 0 ^ 3 * X 2 ^ 3 + X 0 ^ 3 * X 2 * X 3 ^ 2 :
      MvPolynomial (Fin 4) k) = toLex ((2 : ℕ∞), toLex ((2 : ℕ∞), 2)) := by
  have h : ord (X 0 ^ 2 * X 1 ^ 2 * X 2 + X 0 ^ 3 * X 2 ^ 3 + X 0 ^ 3 * X 2 * X 3 ^ 2 :
      MvPolynomial (Fin 4) k) = ((5 : ℕ) : ℕ∞) := by
    exact_mod_cast (example_4_3_5_ord_0 (k := k)).1
  exact cbo_cpIota_ne (w := 2) (cbo_le_ord h (by norm_num)) example_4_3_5_cpOmega_0
    (by norm_num)

/-- In the `x_2`-chart, `ι(x') = (2, 0, 1)`. Volume 6, Example 4.3.5 of the handbook. -/
theorem example_4_3_5_cpIota_1 :
    cpIota 2 Finset.univ
      (X 0 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 1 ^ 3 * X 2 ^ 3 + X 0 ^ 2 * X 1 ^ 3 * X 2 * X 3 ^ 2 :
        MvPolynomial (Fin 4) k) = toLex ((2 : ℕ∞), toLex ((0 : ℕ∞), 1)) := by
  have h : ord
      (X 0 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 1 ^ 3 * X 2 ^ 3 + X 0 ^ 2 * X 1 ^ 3 * X 2 * X 3 ^ 2 :
        MvPolynomial (Fin 4) k) = ((4 : ℕ) : ℕ∞) := by
    exact_mod_cast (example_4_3_5_ord_1 (k := k)).1
  exact cbo_cpIota_zero (cbo_le_ord h (by norm_num)) example_4_3_5_cpOmega_1

/-- In the `x_3`-chart, `ι(x') = (2, 2, κ)` with `κ ≥ 2`. Volume 6, Example 4.3.5 of the
handbook. -/
theorem example_4_3_5_cpIota_2 :
    cpIota 2 Finset.univ
      (X 0 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 3 + X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 2 :
        MvPolynomial (Fin 4) k) = toLex ((2 : ℕ∞), toLex ((2 : ℕ∞), 2)) := by
  have h : ord (X 0 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 3 + X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 2 :
      MvPolynomial (Fin 4) k) = ((5 : ℕ) : ℕ∞) := by
    exact_mod_cast (example_4_3_5_ord_2 (k := k)).1
  exact cbo_cpIota_ne (w := 2) (cbo_le_ord h (by norm_num)) example_4_3_5_cpOmega_2
    (by norm_num)

/-- In the `x_4`-chart, `ι(x') = (2, 2, κ)` with `κ ≥ 2`. Volume 6, Example 4.3.5 of the
handbook. -/
theorem example_4_3_5_cpIota_3 :
    cpIota 2 Finset.univ
      (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 + X 0 ^ 2 * X 2 * X 3 ^ 3 :
        MvPolynomial (Fin 4) k) = toLex ((2 : ℕ∞), toLex ((2 : ℕ∞), 2)) := by
  have h : ord (X 0 * X 1 ^ 2 * X 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 3 * X 3 ^ 3 +
      X 0 ^ 2 * X 2 * X 3 ^ 3 : MvPolynomial (Fin 4) k) = ((6 : ℕ) : ℕ∞) := by
    exact_mod_cast (example_4_3_5_ord_3 (k := k)).1
  exact cbo_cpIota_ne (w := 2) (cbo_le_ord h (by norm_num)) example_4_3_5_cpOmega_3
    (by norm_num)

end Example435

/-! ### Example 4.3.6 -/

section Example436

variable {k : Type*} [Field k]

/-- At `x`, all four coordinates are in `E`, so `ω(x) = ε(x) = 3`. Volume 6, Example 4.3.6 of the
handbook. -/
theorem example_4_3_6_cpOmega :
    cpOmega Finset.univ
      (X 0 ^ 2 * X 1 ^ 4 - X 0 ^ 5 * X 1 + X 0 ^ 2 * X 1 * X 2 ^ 4 + X 0 ^ 2 * X 1 * X 3 ^ 4 :
        MvPolynomial (Fin 4) k) = 3 := by
  rw [cpOmega_eq_of_forall_mem Finset.mem_univ]
  exact example_4_3_6_epsilon

private theorem cbo_436_ord :
    ord (X 0 ^ 2 * X 1 ^ 4 - X 0 ^ 5 * X 1 + X 0 ^ 2 * X 1 * X 2 ^ 4 +
      X 0 ^ 2 * X 1 * X 3 ^ 4 : MvPolynomial (Fin 4) k) = ((6 : ℕ) : ℕ∞) := by
  exact_mod_cast example_4_3_6_ord

/-- `ι(x) = (3, 3, κ)` with `κ ≥ 2`. The value `2` of `cpKappa` stands for `κ ≥ 2`. Volume 6,
Example 4.3.6 of the handbook. -/
theorem example_4_3_6_cpIota :
    cpIota 3 Finset.univ
      (X 0 ^ 2 * X 1 ^ 4 - X 0 ^ 5 * X 1 + X 0 ^ 2 * X 1 * X 2 ^ 4 + X 0 ^ 2 * X 1 * X 3 ^ 4 :
        MvPolynomial (Fin 4) k) = toLex ((3 : ℕ∞), toLex ((3 : ℕ∞), 2)) :=
  cbo_cpIota_ne (w := 3) (cbo_le_ord cbo_436_ord (by norm_num)) example_4_3_6_cpOmega
    (by norm_num)

private theorem cbo_436'_B : ((5 : ℕ) : ℕ∞) ≤ ord (X 0 * X 1 * X 2 ^ 4 + (X 0 * X 1 * X 3 ^ 4 +
    (X 0 * X 2 ^ 4 + X 0 * X 3 ^ 4)) : MvPolynomial (Fin 4) k) := by
  refine le_ord_add ?_ (le_ord_add ?_ (le_ord_add ?_ ?_)) <;>
    (simp only [ord_mul, ord_X_pow, ord_X]; norm_num)

private theorem cbo_436'_G_ord :
    ord (X 1 ^ 4 + X 0 * X 1 * X 2 ^ 4 + X 0 * X 1 * X 3 ^ 4 + X 0 * X 2 ^ 4 + X 0 * X 3 ^ 4 :
      MvPolynomial (Fin 4) k) = ((4 : ℕ) : ℕ∞) := by
  rw [add_assoc, add_assoc, add_assoc]
  have h : ord (X 1 ^ 4 : MvPolynomial (Fin 4) k) < ord (X 0 * X 1 * X 2 ^ 4 +
      (X 0 * X 1 * X 3 ^ 4 + (X 0 * X 2 ^ 4 + X 0 * X 3 ^ 4)) : MvPolynomial (Fin 4) k) := by
    rw [ord_X_pow]
    exact lt_of_lt_of_le (by exact_mod_cast (by norm_num : 4 < 5)) cbo_436'_B
  rw [ord_add_of_lt h, ord_X_pow]

private theorem cbo_436'_G_hc :
    homogeneousComponent 4
      (X 1 ^ 4 + X 0 * X 1 * X 2 ^ 4 + X 0 * X 1 * X 3 ^ 4 + X 0 * X 2 ^ 4 + X 0 * X 3 ^ 4 :
        MvPolynomial (Fin 4) k) = X 1 ^ 4 := by
  rw [add_assoc, add_assoc, add_assoc]
  exact cbo_hc_add (n := 4) (m := 5) (isHomogeneous_X_pow 1 4) cbo_436'_B (by norm_num)

/-- In characteristic `3`, `ω(x') = ε(x') - 1 = 3`, since `x_2` is not in `E' = div(x_1 x_3 x_4)`
and the derivative of the initial form `x_2^4` of the residual factor in `x_2` is `x_2^3 ≠ 0`.
Volume 6, Example 4.3.6 of the handbook. -/
theorem example_4_3_6_cpOmega' [CharP k 3] :
    cpOmega {0, 2, 3}
      (X 0 ^ 3 * X 1 ^ 4 + X 0 ^ 4 * X 1 * X 2 ^ 4 + X 0 ^ 4 * X 1 * X 3 ^ 4 +
        X 0 ^ 4 * X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 : MvPolynomial (Fin 4) k) = 3 := by
  refine cbo_cpOmega_of_pderiv_ne (d := 3) (e := 4) example_4_3_6_residualFactor' rfl
    cbo_436'_G_ord (j := 1) (by simp) ?_
  rw [cbo_436'_G_hc]
  have h3 : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
  have h4 : (4 : k) = 1 := by linear_combination h3
  rw [X_pow_eq_monomial, pderiv_monomial, ne_eq, monomial_eq_zero]
  simp [h4]

private theorem cbo_436'_ord :
    ord (X 0 ^ 3 * X 1 ^ 4 + X 0 ^ 4 * X 1 * X 2 ^ 4 + X 0 ^ 4 * X 1 * X 3 ^ 4 +
      X 0 ^ 4 * X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 : MvPolynomial (Fin 4) k) = ((7 : ℕ) : ℕ∞) := by
  exact_mod_cast example_4_3_6_ord'

/-- In characteristic `3`, `ι(x') = (3, 3, κ)` with `κ ≥ 2`, so `ω` stays `3` while `ε` goes up
from `3` to `4`. Volume 6, Example 4.3.6 of the handbook. -/
theorem example_4_3_6_cpIota' [CharP k 3] :
    cpIota 3 {0, 2, 3}
      (X 0 ^ 3 * X 1 ^ 4 + X 0 ^ 4 * X 1 * X 2 ^ 4 + X 0 ^ 4 * X 1 * X 3 ^ 4 +
        X 0 ^ 4 * X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 : MvPolynomial (Fin 4) k) =
      toLex ((3 : ℕ∞), toLex ((3 : ℕ∞), 2)) :=
  cbo_cpIota_ne (w := 3) (cbo_le_ord cbo_436'_ord (by norm_num)) example_4_3_6_cpOmega'
    (by norm_num)

end Example436

end Singularity.Examples
