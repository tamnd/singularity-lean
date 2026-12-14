/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Inside
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierDegree
import Singularity.Monomialization.OneVariable.RootExampleState

/-!
# The degree of the zero and the measure of the `p`-th root example

Example 15.3.8 of Volume 10 of the handbook, the rest. Let `κ` have characteristic `p`, `Ω = κ((t^ℝ))` be algebraically closed, `x = t`, `l = k(x)`, `U = x^{1/p}(1 + f)` with `f` of positive order and `ψ = Y^p - x = (Y - x^{1/p})^p`.

* The zero `x^{1/p}` has degree `p` over `l^h`. Its minimal polynomial `g` over `l^h` divides `ψ`, so over `Ω` it is `(Y - x^{1/p})^d` with `d = deg g`. The constant term `(-x^{1/p})^d` of `g` lies in `l^h` and has order `d/p`, while the elements of `l^h` have integer order (`exists_order_eq_intCast_of_mem_henselizationIn`). So `p` divides `d ≤ p`, and `d = p`.
* So `ψ` is the minimal polynomial of `x^{1/p}` over `l^h` and is irreducible over `l^h`, `rds(l, ψ) = p · p = p^2`, and with `pot(l, U, ψ) = p` and `|U| < 1`, `μ(l, U, ψ) = (2p, p^2)`.
* The consequences at the end of the example, for `k` of characteristic `p`: by Proposition 15.3.7(2), `|x - b^p| ≥ |x|` for every `b ∈ l`, and by Proposition 15.3.7(1), every `τ` of degree less than `p` over `l^h` has `|U - τ| ≥ δ`.

## Main results

* `natDegree_minpoly_rootExample`: `x^{1/p}` has degree `p` over `l^h`.
* `minpoly_rootExample` and `irreducible_rootExample`: `ψ` is the minimal polynomial of `x^{1/p}` over `l^h`, so it is irreducible over `l^h`.
* `rootDegreeSum_rootExample` and `measure_rootExample`: `rds(l, ψ) = p^2` and `μ(l, U, ψ) = (2p, p^2)`.
* `absVal_le_absVal_sub_pow_rootExample` and `distance_le_absVal_sub_rootExample`: the consequences of Proposition 15.3.7.

## Choices

The book argues with the value `|x|^{1/p} ∉ |(l^h)^×|` of the zero. Here the same value group argument is made with the constant term of the minimal polynomial, as in `OneVariable/OutsideArtinSchreierDegree.lean` for Example 16.5.5. That `l^h` has the value group of `l` is (H1) of Proposition 13.3.2, which asks that `Ω` be algebraically closed.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts

attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- The field `l = k(x)` of Example 15.3.8. -/
local notation "𝓁" => adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x

/-- The inclusion `l ⊆ l^h`. -/
local notation "ιₕ" =>
  (IntermediateField.inclusion (le_henselizationIn 𝓁) : 𝓁 →+* henselizationIn 𝓁)

variable [hp : Fact p.Prime] [CharP κ p]

/-- Example 15.3.8 of Volume 10: `ψ = Y^p - x` over `l^h`, read in `Ω[Y]`, is `(Y - x^{1/p})^p`. -/
theorem map_map_inclusion_rootExample (hx : x = single 1 1) :
    ((X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)).map ιₕ).map
        (algebraMap (henselizationIn 𝓁) (HahnSeries ℝ κ)) =
      (X - Polynomial.C (single ((p : ℝ)⁻¹) (1 : κ))) ^ p := by
  rw [Polynomial.map_map]
  exact map_rootExample (k := k) hx

omit [CharP κ p] in
/-- Example 15.3.8 of Volume 10: `ψ` over `l^h` is monic of degree `p`. -/
theorem monic_inclusion_rootExample :
    ((X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)).map ιₕ).Monic ∧
      ((X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)).map ιₕ).natDegree = p :=
  ⟨(monic_X_pow_sub_C _ hp.out.ne_zero).map _, by rw [natDegree_map, natDegree_X_pow_sub_C]⟩

/-- Example 15.3.8 of Volume 10: `x^{1/p}` is a zero of `ψ` over `l^h`. -/
theorem aeval_inclusion_rootExample (hx : x = single 1 1) :
    aeval (single ((p : ℝ)⁻¹) (1 : κ))
      ((X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)).map ιₕ) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_map_inclusion_rootExample (k := k) hx, eval_pow, eval_sub, eval_X,
    eval_C, sub_self, zero_pow hp.out.ne_zero]

/-- Example 15.3.8 of Volume 10: `x^{1/p}` is integral over `l^h`. -/
theorem isIntegral_rootExample (hx : x = single 1 1) :
    IsIntegral (henselizationIn 𝓁) (single ((p : ℝ)⁻¹) (1 : κ)) :=
  ⟨_, (monic_inclusion_rootExample (k := k)).1, by
    rw [← aeval_def]; exact aeval_inclusion_rootExample (k := k) hx⟩

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Example 15.3.8 of Volume 10, the degree.** The zero `x^{1/p}` of `ψ` has degree `p` over `l^h`. Its minimal polynomial `g` over `l^h` divides `ψ`, so over `Ω` it is `(Y - x^{1/p})^d` with `d = deg g`, and its constant term `(-x^{1/p})^d ∈ l^h` has order `d/p`, an integer. So `p` divides `d ≤ p`. -/
theorem natDegree_minpoly_rootExample (hx : x = single 1 1) :
    (minpoly (henselizationIn 𝓁) (single ((p : ℝ)⁻¹) (1 : κ))).natDegree = p := by
  set L := henselizationIn 𝓁
  set τ : HahnSeries ℝ κ := single ((p : ℝ)⁻¹) (1 : κ) with hτ
  obtain ⟨hmon, hdeg⟩ := monic_inclusion_rootExample (k := k) (κ := κ) (x := x) (p := p)
  have hroot := aeval_inclusion_rootExample (k := k) hx
  have hint : IsIntegral L τ := isIntegral_rootExample hx
  set g := minpoly L τ
  set G := g.map (algebraMap L (HahnSeries ℝ κ)) with hG
  have hle : g.natDegree ≤ p := by
    rw [← hdeg]
    exact natDegree_le_natDegree (minpoly.min L τ hmon hroot)
  have hGm : G.Monic := (minpoly.monic hint).map _
  have hdvd : G ∣ (X - Polynomial.C τ) ^ p := by
    rw [← map_map_inclusion_rootExample (k := k) hx]
    exact Polynomial.map_dvd _ (minpoly.dvd L τ hroot)
  have hcard : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
  -- every zero of `g` in `Ω` is a zero of `(Y - x^{1/p})^p`
  have hrep : G.roots = Multiset.replicate g.natDegree τ := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [hcard, natDegree_map], fun z hz => ?_⟩
    have hGz : G.IsRoot z := (mem_roots hGm.ne_zero).1 hz
    obtain ⟨r, hr⟩ := hdvd
    have h0 : (z - τ) ^ p = 0 := by
      have h := congrArg (eval z) hr
      rwa [eval_mul, hGz.eq_zero, zero_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    exact sub_eq_zero.1 ((pow_eq_zero_iff hp.out.ne_zero).1 h0)
  have hGeq : G = (X - Polynomial.C τ) ^ g.natDegree := by
    have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGm hcard
    rw [hrep, Multiset.map_replicate, Multiset.prod_replicate] at h
    exact h.symm
  -- the constant term `(-x^{1/p})^d` of `g` lies in `l^h` and has order `d/p`
  have hc : G.coeff 0 = (-τ) ^ g.natDegree := by
    rw [hGeq, coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_X, eval_C, zero_sub]
  have hτ0 : τ ≠ 0 := single_ne_zero one_ne_zero
  have hc0 : G.coeff 0 ≠ 0 := by
    rw [hc]
    exact pow_ne_zero _ (neg_ne_zero.2 hτ0)
  have hmem : G.coeff 0 ∈ L := by
    rw [hG, coeff_map]
    exact (g.coeff 0).2
  obtain ⟨m, hm⟩ := exists_order_eq_intCast_of_mem_henselizationIn hx hmem hc0
  have hs0 : single ((g.natDegree : ℝ) * (p : ℝ)⁻¹) (1 : κ) ≠ 0 :=
    single_ne_zero one_ne_zero
  have habs :
      absVal (G.coeff 0) = absVal (single ((g.natDegree : ℝ) * (p : ℝ)⁻¹) (1 : κ)) := by
    rw [hc, map_pow, Valuation.map_neg, ← map_pow, hτ, single_pow, one_pow, nsmul_eq_mul]
  have hord := order_eq_of_absVal_eq hc0 hs0 habs
  rw [hm, order_single one_ne_zero] at hord
  -- so `p` divides `d`
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hR : (g.natDegree : ℝ) = (m : ℝ) * p := by
    rw [hord]
    field_simp
  have hZ : (g.natDegree : ℤ) = m * p := by exact_mod_cast hR
  have hdvdp : (p : ℤ) ∣ (g.natDegree : ℤ) := ⟨m, by rw [hZ, mul_comm]⟩
  exact le_antisymm hle
    (Nat.le_of_dvd (minpoly.natDegree_pos hint) (Int.natCast_dvd_natCast.1 hdvdp))

/-- Example 15.3.8 of Volume 10: `ψ` is the minimal polynomial of `x^{1/p}` over `l^h`. -/
theorem minpoly_rootExample (hx : x = single 1 1) :
    minpoly (henselizationIn 𝓁) (single ((p : ℝ)⁻¹) (1 : κ)) =
      (X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)).map ιₕ := by
  obtain ⟨hmon, hdeg⟩ := monic_inclusion_rootExample (k := k) (κ := κ) (x := x) (p := p)
  have hint := isIntegral_rootExample (k := k) hx
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon
    (minpoly.dvd _ _ (aeval_inclusion_rootExample (k := k) hx))
    (by rw [hdeg, natDegree_minpoly_rootExample (k := k) hx])).symm

/-- **Example 15.3.8 of Volume 10, the irreducibility.** `ψ = Y^p - x` is irreducible over `l^h`. -/
theorem irreducible_rootExample (hx : x = single 1 1) :
    Irreducible ((X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)).map ιₕ) := by
  rw [← minpoly_rootExample (k := k) hx]
  exact minpoly.irreducible (isIntegral_rootExample (k := k) hx)

/-- **Example 15.3.8 of Volume 10, the root degree sum.** `rds(l, ψ) = p^2`: `ψ` has the single zero `x^{1/p}`, of multiplicity `p` and of degree `p` over `l^h`. -/
theorem rootDegreeSum_rootExample (hx : x = single 1 1) :
    rootDegreeSum 𝓁 (X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)) = p ^ 2 := by
  rw [rootDegreeSum, map_rootExample (k := k) hx, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.map_replicate, natDegree_minpoly_rootExample (k := k) hx, Multiset.sum_replicate, smul_eq_mul,
    sq]

/-- **Example 15.3.8 of Volume 10, the measure.** `μ(l, U, ψ) = (2p, p^2)`, as `pot(l, U, ψ) = p`, `|U| < 1` and `rds(l, ψ) = p^2`. -/
theorem measure_rootExample (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (hf : 0 < f.order) :
    measure 𝓁 U (X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ : 𝓁)) =
      toLex (2 * p, p ^ 2) := by
  rw [measure, pot_rootExample (k := k) hx hU hf, rootDegreeSum_rootExample (k := k) hx]
  simp only [(absVal_lt_one_rootExample hU hf).ne, ↓reduceIte, add_zero]

omit [IsAlgClosed (HahnSeries ℝ κ)] in
/-- **Example 15.3.8 of Volume 10, Proposition 15.3.7(2).** For `k` of characteristic `p`, `|x - b^p| ≥ |x|` for every `b ∈ l`. -/
theorem absVal_le_absVal_sub_pow_rootExample [CharP k p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) {b : HahnSeries ℝ κ}
    (hb : b ∈ 𝓁) : absVal x ≤ absVal (x - b ^ p) := by
  have h := (isMinimalPowerApproximation_rootExample (k := k) hx hU hf).le_absVal_sub_pow le_rfl hb
  rwa [pow_one, distance_pow_rootExample (k := k) hx hU hf] at h

/-- **Example 15.3.8 of Volume 10, Proposition 15.3.7(1).** For `k` of characteristic `p`, no `τ` of degree less than `p` over `l^h` lies in the open disc `D^-(U, δ)`: `|U - τ| ≥ δ`. -/
theorem distance_le_absVal_sub_rootExample [CharP k p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) {τ : HahnSeries ℝ κ}
    (hτ : IsIntegral (henselizationIn 𝓁) τ)
    (hdeg : (minpoly (henselizationIn 𝓁) τ).natDegree < p) :
    distance 𝓁 U ≤ absVal (U - τ) :=
  (isMinimalPowerApproximation_rootExample (k := k) hx hU hf).le_absVal_sub hτ
    (by rwa [pow_one])

end Singularity.Monomialization
