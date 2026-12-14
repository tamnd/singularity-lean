/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.Polyhedron.Examples
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# The Weierstrass form `z ^ p + g` of an equation of degree `p`

In the reduction of Cossart and Piltant (Volume 6, Proposition 2.2.1 of the handbook, [CP19, Proposition 4.10]), the equation of a purely inseparable step of degree `p` is written over a complete local ring `A`, for example `A = k[[x, y, w]]`, as `z ^ p + g` with `g ∈ A`. This is case 1 of Volume 6, Theorem 1.2.6: the coefficients `f_1, ..., f_{p-1}` of `h = z ^ p + f_1 z ^ (p - 1) + ... + f_p` are `0`. This file proves the algebra that puts an equation in this form, in characteristic `p`.

## Main results

* `Singularity.isUnit_natCast_of_pos_of_lt`: in a ring of characteristic `p`, each integer `n` with `0 < n < p` is a unit.
* `Singularity.derivative_eq_zero_iff_eq_X_pow_add_C`: a monic polynomial `h` of degree `p` over a ring of characteristic `p` has `h' = 0` if and only if `h = X ^ p + h(0)`. So condition 1 of Theorem 1.2.6 says exactly that the equation is inseparable.
* `Singularity.coeff_pred_taylor_eq_of_charP`: in characteristic `p`, the coefficient of `z ^ (p - 1)` of a monic `h` of degree `p` does not change under a translation `z ↦ z + θ`. So the Tschirnhausen step of characteristic `0` (Volume 6, Corollary 3.1.6) cannot remove it.
* `Singularity.derivative_mem_span_iff_eq_X_pow_add_C`: let `A` be a local ring of characteristic `p` that is Hausdorff for its maximal ideal, and let `G = f u` be a Weierstrass factorization in `A[[z]]`, with `f` a distinguished polynomial of degree `p` and `u` a unit. Then `∂G/∂z` lies in the ideal `(G)` if and only if `f = z ^ p + f(0)`.
* `Singularity.exists_weierstrass_X_pow_add_C`: let `A` be a complete local ring of characteristic `p`, and let `G ∈ A[[z]]` have order `p` modulo the maximal ideal of `A`. If `∂G/∂z ∈ (G)`, then `G = (z ^ p + c) u` with `c` in the maximal ideal of `A` and `u` a unit. So `A[[z]]/(G) ≅ A[z]/(z ^ p + c)` by the Weierstrass preparation theorem of Mathlib.

## What is not proved

* Theorem 1.2.6 of Volume 6 [CP19, Theorem 1.5] itself.
* The choice of the regular local ring `S` of dimension 3 (Noether normalization of a complete local domain, [Mat, Theorem 29.4]) and the passage from `S` to its completion. This file starts from a complete local ring `A` and a power series `G` with the stated properties. It does not show that `A` is regular, and it does not compare the singularities of `A[z]/(z ^ p + c)` and of the original scheme. The Noether normalization of a complete local ring with a coefficient field (Volume 6, Theorem 2.2.4) is in `Singularity.Threefold.InseparableStep.CompleteNoether`.
* The order of `c`, the patching, and the Galois case 2 of Theorem 1.2.6.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [Mat] H. Matsumura, *Commutative ring theory*, Cambridge University Press (1986).
-/

open Polynomial

namespace Singularity

section CharP

variable {R : Type*} [CommRing R]

/-- In a ring of characteristic `p`, each integer `n` with `0 < n < p` is a unit. It is the image of the nonzero element `n` of the field `ZMod p`. -/
theorem isUnit_natCast_of_pos_of_lt (p : ℕ) [Fact p.Prime] [CharP R p] {n : ℕ} (h0 : 0 < n)
    (hn : n < p) : IsUnit (n : R) := by
  have hz : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 hn
  have hu : IsUnit ((ZMod.castHom (dvd_refl p) R) (n : ZMod p)) := (Ne.isUnit hz).map _
  rwa [map_natCast] at hu

/-- **Condition 1 of Volume 6, Theorem 1.2.6, is inseparability.** Let `h` be monic of degree `p` over a ring of characteristic `p`. Then `h' = 0` if and only if `h = X ^ p + h(0)`, that is, if and only if the coefficients `f_1, ..., f_{p-1}` are `0`. The coefficient of `X ^ (i - 1)` in `h'` is `i` times the coefficient of `X ^ i` in `h`, and `i` is a unit for `0 < i < p`. -/
theorem derivative_eq_zero_iff_eq_X_pow_add_C {p : ℕ} [Fact p.Prime] [CharP R p] {f : R[X]}
    (hf : f.Monic) (hd : f.natDegree = p) :
    derivative f = 0 ↔ f = X ^ p + C (f.coeff 0) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro h0
    ext n
    rw [coeff_add, coeff_X_pow, coeff_C]
    rcases Nat.lt_trichotomy n p with hlt | heq | hgt
    · rcases n with _ | m
      · rw [if_neg (Ne.symm (Nat.Prime.ne_zero hp)), if_pos rfl, zero_add]
      · have hc : (derivative f).coeff m = 0 := by rw [h0, coeff_zero]
        rw [coeff_derivative] at hc
        have hu : IsUnit ((m : R) + 1) := by
          have h1 := isUnit_natCast_of_pos_of_lt (R := R) p (Nat.succ_pos m) hlt
          rwa [Nat.cast_succ] at h1
        rw [if_neg (show m + 1 ≠ p by omega), if_neg (show m + 1 ≠ 0 by omega), add_zero]
        exact (hu.mul_left_eq_zero).mp hc
    · rw [heq, if_pos rfl, if_neg (Nat.Prime.ne_zero hp), add_zero]
      have h1 := hf.coeff_natDegree
      rwa [hd] at h1
    · rw [if_neg (show n ≠ p by omega), if_neg (show n ≠ 0 by omega), add_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h
    rw [h, derivative_add, derivative_X_pow, derivative_C, CharP.cast_eq_zero R p, map_zero,
      zero_mul, add_zero]

/-- **The Tschirnhausen step fails in characteristic `p`.** For `h` monic of degree `p` over a ring of characteristic `p`, the coefficient of `X ^ (p - 1)` in `h(X + θ)` is the coefficient of `X ^ (p - 1)` in `h`, for each `θ`. In characteristic `0` the translation `θ = -f_1 / p` makes it `0` (Volume 6, Corollary 3.1.6), but here it changes by `p θ = 0`. -/
theorem coeff_pred_taylor_eq_of_charP {p : ℕ} [Fact p.Prime] [CharP R p] {f : R[X]}
    (hf : f.Monic) (hd : f.natDegree = p) (θ : R) :
    (taylor θ f).coeff (p - 1) = f.coeff (p - 1) := by
  have hp : p.Prime := Fact.out
  have h := coeff_pred_taylor_of_monic hf (by rw [hd]; exact (Nat.Prime.one_lt hp).le) θ
  rw [hd, CharP.cast_eq_zero R p, zero_mul, add_zero] at h
  exact h

end CharP

section Weierstrass

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [CharP A p]

/-- **The Weierstrass polynomial of an inseparable equation.** Let `A` be a local ring of characteristic `p` that is Hausdorff for its maximal ideal. Let `G = f u` in `A[[z]]`, with `f` a distinguished polynomial of degree `p` and `u` a unit. Then the derivation `∂/∂z` maps `G` into the ideal `(G)` if and only if `f = z ^ p + f(0)`.

If `f' = 0`, then `∂G/∂z = f ∂u/∂z = G u⁻¹ ∂u/∂z`. Conversely, if `∂G/∂z = q G`, then `f' = G w` for a power series `w`. So `f' = G w + 0` and `f' = G 0 + f'` are two Weierstrass divisions of `f'` by `G`, since `f'` has degree less than `p`. By the uniqueness of the Weierstrass division, `f' = 0`. -/
theorem derivative_mem_span_iff_eq_X_pow_add_C [IsHausdorff (IsLocalRing.maximalIdeal A) A]
    {g u : PowerSeries A} {f : A[X]} (H : g.IsWeierstrassFactorization f u)
    (hd : f.natDegree = p) :
    PowerSeries.derivative (R := A) g ∈ Ideal.span {g} ↔ f = X ^ p + C (f.coeff 0) := by
  have hf : f.Monic := H.isDistinguishedAt.monic
  have hg : g.map (IsLocalRing.residue A) ≠ 0 := H.map_ne_zero
  have hdeg : f.natDegree = (g.map (IsLocalRing.residue A)).order.toNat :=
    H.natDegree_eq_toNat_order_map
  have e4 : g = (f : PowerSeries A) * u := H.eq_mul
  obtain ⟨v, rfl⟩ := H.isUnit
  have e1 : (↑v⁻¹ : PowerSeries A) * (v : PowerSeries A) = 1 := Units.inv_mul v
  have hD : PowerSeries.derivative (R := A) g =
      (f : PowerSeries A) * PowerSeries.derivative (R := A) (v : PowerSeries A) +
        (v : PowerSeries A) * ((derivative f : A[X]) : PowerSeries A) := by
    rw [e4, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul]
  rw [← derivative_eq_zero_iff_eq_X_pow_add_C hf hd]
  constructor
  · intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hmem
    have key : ((derivative f : A[X]) : PowerSeries A) =
        g * ((↑v⁻¹ : PowerSeries A) * (↑v⁻¹ : PowerSeries A) *
          (q * (v : PowerSeries A) - PowerSeries.derivative (R := A) (v : PowerSeries A))) := by
      linear_combination
        (-((↑v⁻¹ : PowerSeries A) * (↑v⁻¹ : PowerSeries A) *
            (q * (v : PowerSeries A) - PowerSeries.derivative (R := A) (v : PowerSeries A))) +
          (↑v⁻¹ : PowerSeries A) * q) * e4 +
        (-((f : PowerSeries A) * (↑v⁻¹ : PowerSeries A) *
            (q * (v : PowerSeries A) - PowerSeries.derivative (R := A) (v : PowerSeries A))) -
          ((derivative f : A[X]) : PowerSeries A)) * e1 -
        (↑v⁻¹ : PowerSeries A) * hq - (↑v⁻¹ : PowerSeries A) * hD
    have hlt : (derivative f).degree <
        ((g.map (IsLocalRing.residue A)).order.toNat : WithBot ℕ) := by
      rw [← hdeg, ← degree_eq_natDegree hf.ne_zero]
      exact degree_derivative_lt hf.ne_zero
    have H1 : PowerSeries.IsWeierstrassDivision ((derivative f : A[X]) : PowerSeries A) g
        ((↑v⁻¹ : PowerSeries A) * (↑v⁻¹ : PowerSeries A) *
          (q * (v : PowerSeries A) - PowerSeries.derivative (R := A) (v : PowerSeries A))) 0 :=
      ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _,
        by rw [Polynomial.coe_zero, add_zero]; exact key⟩
    have H2 : PowerSeries.IsWeierstrassDivision ((derivative f : A[X]) : PowerSeries A) g 0
        (derivative f) :=
      ⟨hlt, by rw [mul_zero, zero_add]⟩
    exact (PowerSeries.IsWeierstrassDivision.elim hg H1 H2).2.symm
  · intro h0
    rw [h0, Polynomial.coe_zero, mul_zero, add_zero] at hD
    refine Ideal.mem_span_singleton'.mpr
      ⟨(↑v⁻¹ : PowerSeries A) * PowerSeries.derivative (R := A) (v : PowerSeries A), ?_⟩
    linear_combination
      ((↑v⁻¹ : PowerSeries A) * PowerSeries.derivative (R := A) (v : PowerSeries A)) * e4 +
        (PowerSeries.derivative (R := A) (v : PowerSeries A) * (f : PowerSeries A)) * e1 - hD

/-- **The form `z ^ p + g` after the Weierstrass preparation.** Let `A` be a complete local ring of characteristic `p`, for example `k[[x, y, w]]` with `k` a field of characteristic `p`. Let `G ∈ A[[z]]` have order `p` modulo the maximal ideal of `A`, and assume that `∂G/∂z ∈ (G)`. Then `G = (z ^ p + c) u` with `c` in the maximal ideal of `A` and `u` a unit of `A[[z]]`. -/
theorem exists_weierstrass_X_pow_add_C [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {g : PowerSeries A} (hg : (g.map (IsLocalRing.residue A)).order = p)
    (hD : PowerSeries.derivative (R := A) g ∈ Ideal.span {g}) :
    ∃ c ∈ IsLocalRing.maximalIdeal A, ∃ u : PowerSeries A, IsUnit u ∧
      g = ((X ^ p + C c : A[X]) : PowerSeries A) * u := by
  have hp : p.Prime := Fact.out
  have hg0 : g.map (IsLocalRing.residue A) ≠ 0 := by
    intro h0
    rw [h0, PowerSeries.order_zero] at hg
    exact ENat.top_ne_natCast p hg
  obtain ⟨f, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg0
  have hd : f.natDegree = p := by
    rw [H.natDegree_eq_toNat_order_map, hg, ENat.toNat_natCast]
  have hf := (derivative_mem_span_iff_eq_X_pow_add_C H hd).mp hD
  refine ⟨f.coeff 0, H.isDistinguishedAt.mem (by rw [hd]; exact Nat.Prime.pos hp), u,
    H.isUnit, ?_⟩
  rw [← hf]
  exact H.eq_mul

end Weierstrass

end Singularity
