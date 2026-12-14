/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Vieta
import Singularity.Monomialization.OneVariable.Barycentre
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierCount
import Singularity.Monomialization.OneVariable.QAdicCount

/-!
# The Frobenius barycentre and the count of the ramified Artin-Schreier example

Example 16.5.5 of Volume 10 of the handbook, steps 3 and 4. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)`, `τ = ∑_{n ≥ 1} x^{-1/p^n}`, `f ∈ Ω` of positive order, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`.

* Step 3, the barycentre. The zeros of `ψ` are the `p` elements `x(τ + n)`, `0 ≤ n < p`, and `ψ` is monic of degree `p`. So the Frobenius barycentre of the zeros with `c = 0` and `q = p` is `binom(p, p)⁻¹ e_p(τ_1, …, τ_p) = e_p(τ_1, …, τ_p)`, the product of the zeros. By Vieta's formula it is `(-1)^p ψ(0) = (-1)^{p+1} x^{p-1}`, and `(-1)^p = -1` in characteristic `p`, so it is `x^{p-1}`, the approximant of step 3.
* Step 4, the count. All `p` zeros satisfy `|U - x(τ + n)| = |x (f - n)| ≤ |x|`, so for `|x| ≤ r` the closed disc `D(U, r)` contains all of them. By Corollary 16.3.3(a) for the minimal power approximation `(x^{p-1}, 1)` this count is `p m(ψ, x^{p-1}, r)` for every `r` with `|U^p - x^{p-1}| ≤ r^p` and `r < δ`, so the MacLane degree near `δ` is `1`, and `pot(l, U, ψ) = p = p m(ψ, x^{p-1}, r)`, as Corollary 16.3.3(b) says.

## Main results

* `map_artinSchreierExamplePoly` and `natDegree_artinSchreierExamplePoly`: `ψ` read in `Ω[Y]`, and `deg ψ = p`.
* `frobeniusBarycentre_artinSchreierExample`: the Frobenius barycentre of the zeros of `ψ` with `c = 0` and `q = p` is `x^{p-1}`.
* `card_roots_filter_le_artinSchreierExample`: for `|x| ≤ r` all `p` zeros of `ψ` lie in `D(U, r)`.
* `macLaneDegree_artinSchreierExample` and `exists_macLaneDegree_eq_one_artinSchreierExample`: the MacLane degree `m(ψ, x^{p-1}, r)` is `1` for `|x| ≤ r`, `|U^p - x^{p-1}| ≤ r^p` and `r < δ`, so for every `r` near `δ` in the range of Corollary 16.3.3.
* `pot_eq_mul_macLaneDegree_artinSchreierExample`: the count `pot(l, U, ψ) = p m(ψ, x^{p-1}, r) = p`.

## Choices

The book computes the MacLane degree from the `p`-adic expansion `ψ = (Y^p - x^{p-1}) - x^{p-1} Y` at `a = x^{p-1}`. Here the degree is read off from Corollary 16.3.3(a), as in `OneVariable/InsideDefectCount.lean`, since the `p` zeros are known. The base field `k` gets characteristic `p` from `κ`.

## What is not proved

Nothing of steps 3 and 4. The rest of step 2, that each zero has degree `p` over `l^h`, `rds = p^2` and `μ = (2p, p^2)`, is in `OneVariable/OutsideArtinSchreierDegree.lean`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts HahnSeries

attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

variable [hp : Fact p.Prime]

omit hp in
/-- Example 16.5.5 of Volume 10: `ψ` read in `Ω[Y]` is `Y^p - (x^{p-1} Y + x^{p-1})`. -/
theorem map_artinSchreierExamplePoly :
    (artinSchreierExamplePoly k x p).map
        (algebraMap (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C (x ^ (p - 1)) * X + Polynomial.C (x ^ (p - 1))) := by
  rw [artinSchreierExamplePoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
  rfl

/-- Example 16.5.5 of Volume 10: `ψ` has degree `p`. -/
theorem natDegree_artinSchreierExamplePoly : (artinSchreierExamplePoly k x p).natDegree = p := by
  rw [← natDegree_map (algebraMap (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x)
    (HahnSeries ℝ κ)), map_artinSchreierExamplePoly, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow p
  · rw [natDegree_X_pow]
    exact natDegree_linear_le.trans_lt hp.out.one_lt

variable [CharP κ p]

/-- **Example 16.5.5 of Volume 10, step 3, the Frobenius barycentre.** The Frobenius barycentre of the zeros of `ψ` with `c = 0` and `q = p` is the elementary symmetric function `e_p` of the zeros, their product `(-1)^p ψ(0) = (-1)^{p+1} x^{p-1} = x^{p-1}`. So it is the approximant `x^{p-1}` of step 3. -/
theorem frobeniusBarycentre_artinSchreierExample (hx : x = single 1 1) :
    frobeniusBarycentre (artinSchreierExamplePoly k x p) 0 p = x ^ (p - 1) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hmap := map_artinSchreierExamplePoly (k := k) (x := x) (p := p)
  have hdeg' : ((artinSchreierExamplePoly k x p).map (algebraMap
      (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ))).natDegree = p := by
    rw [natDegree_map]
    exact natDegree_artinSchreierExamplePoly
  have hcard : Multiset.card ((artinSchreierExamplePoly k x p).map (algebraMap
      (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ))).roots =
      ((artinSchreierExamplePoly k x p).map (algebraMap
        (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ))).natDegree := by
    rw [hdeg', hmap, roots_artinSchreierExample hx, Multiset.card_map, Multiset.card_range]
  have h0 := coeff_eq_esymm_roots_of_card hcard (Nat.zero_le _)
  have hlead : ((artinSchreierExamplePoly k x p).map (algebraMap
      (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ))).leadingCoeff = 1 := by
    rw [hmap]
    exact monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt))
  have hc0 : ((artinSchreierExamplePoly k x p).map (algebraMap
      (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ))).coeff 0 =
      -x ^ (p - 1) := by
    rw [hmap, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow,
      ite_eq_right (Nat.pos_iff_ne_zero.1 hp.out.pos).symm]
    ring
  rw [hlead, hdeg', Nat.sub_zero, one_mul, hc0, neg_one_pow_char (HahnSeries ℝ κ) p] at h0
  rw [frobeniusBarycentre, natDegree_artinSchreierExamplePoly, Nat.choose_self, Nat.cast_one,
    inv_one, one_mul, zero_pow hp.out.ne_zero, add_zero]
  simp only [sub_zero, Multiset.map_id']
  linear_combination h0

/-- Example 16.5.5 of Volume 10, step 4: for `|x| ≤ r` all `p` zeros `x(τ + n)` of `ψ` lie in the closed disc `D(U, r)`, since `|U - x(τ + n)| = |x(f - n)| ≤ |x|`. -/
theorem card_roots_filter_le_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) {r : ℝ≥0}
    (hxr : absVal x ≤ r) :
    Multiset.card (((artinSchreierExamplePoly k x p).map (algebraMap
      (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ))).roots.filter
        fun z => absVal (U - z) ≤ r) = p := by
  rw [map_artinSchreierExamplePoly, roots_artinSchreierExample hx, Multiset.filter_eq_self.2,
    Multiset.card_map, Multiset.card_range]
  intro z hz
  obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hz
  refine le_trans ?_ hxr
  rw [sub_mul_add_eq_mul_sub hU, map_mul]
  refine mul_le_of_le_one_right zero_le ((absVal.map_sub _ _).trans
    (max_le (absVal_lt_one_of_order_pos hf).le ?_))
  rw [← map_natCast HahnSeries.C n]
  exact absVal_C_le_one _

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Example 16.5.5 of Volume 10, step 4, the MacLane degree.** For `b_0^p = x^{p-1}` and every `r` with `|x| ≤ r`, `|U^p - x^{p-1}| ≤ r^p` and `r < δ = |U|`, the MacLane degree `m(ψ, x^{p-1}, r)` is `1`: Corollary 16.3.3(a) for the minimal power approximation `(x^{p-1}, 1)` counts `p m(ψ, x^{p-1}, r)` zeros in `D(U, r)`, and all `p` zeros lie there. -/
theorem macLaneDegree_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) {b₀ : HahnSeries ℝ κ}
    (hb : b₀ ^ p = x ^ (p - 1)) {r : ℝ≥0} (hxr : absVal x ≤ r)
    (hUr : absVal (U ^ p - x ^ (p - 1)) ≤ r ^ p) (hrU : r < absVal U) :
    macLaneDegree (⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) p b₀ r
        (artinSchreierExamplePoly k x p) = 1 := by
  have : CharP k p := (algebraMap k κ).charP (algebraMap k κ).injective p
  have ha : x ^ (p - 1) ∈ adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x :=
    pow_mem mem_adjoinOne_self _
  have hM := isMinimalPowerApproximation_artinSchreierExample (k := k) hx hU hf
  rw [le_antisymm (adjoinOne_le le_rfl ha) (le_adjoinOne _ _)] at hM
  have hδ := distance_artinSchreierExample (k := k) hx hU hf
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hr : 0 < r := lt_of_lt_of_le ((Valuation.pos_iff _).2 hx0) hxr
  have h := (hM.card_roots_filter_le_eq (p := p) (a := ⟨_, ha⟩) (j := 1)
    (ψ := artinSchreierExamplePoly k x p) (by rwa [pow_one])
    artinSchreierExamplePoly_ne_zero hr (by rw [pow_one]; exact hUr)
    (by rw [hδ]; exact hrU)).2
  try simp only [pow_one] at h
  rw [card_roots_filter_le_artinSchreierExample hx hU hf hxr] at h
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos (h.symm.trans (mul_one p).symm)

/-- **Example 16.5.5 of Volume 10, step 4, near `δ`.** There is `r_0 = |x| < δ` such that the MacLane degree `m(ψ, x^{p-1}, r)` is `1` for every `r` with `r_0 ≤ r`, `|U^p - x^{p-1}| ≤ r^p` and `r < δ`, the range of Corollary 16.3.3(b). -/
theorem exists_macLaneDegree_eq_one_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) {b₀ : HahnSeries ℝ κ}
    (hb : b₀ ^ p = x ^ (p - 1)) :
    ∃ r₀ < distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U, ∀ r, r₀ ≤ r →
      absVal (U ^ p - x ^ (p - 1)) ≤ r ^ p →
        r < distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U →
        macLaneDegree (⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ :
          adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) p b₀ r
            (artinSchreierExamplePoly k x p) = 1 := by
  have hδ := distance_artinSchreierExample (k := k) hx hU hf
  refine ⟨absVal x, hδ ▸ absVal_x_lt_artinSchreierExample hx hU hf, fun r hxr hUr hrδ => ?_⟩
  exact macLaneDegree_artinSchreierExample hx hU hf hb hxr hUr (hδ ▸ hrδ)

/-- **Example 16.5.5 of Volume 10, step 4, the count.** In the range of Corollary 16.3.3 near `δ`, `pot(l, U, ψ) = p m(ψ, x^{p-1}, r)`, and both sides are `p`. -/
theorem pot_eq_mul_macLaneDegree_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) {b₀ : HahnSeries ℝ κ}
    (hb : b₀ ^ p = x ^ (p - 1)) {r : ℝ≥0} (hxr : absVal x ≤ r)
    (hUr : absVal (U ^ p - x ^ (p - 1)) ≤ r ^ p) (hrU : r < absVal U) :
    pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
        (artinSchreierExamplePoly k x p) =
      p * macLaneDegree (⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ :
        adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) p b₀ r
          (artinSchreierExamplePoly k x p) := by
  rw [macLaneDegree_artinSchreierExample hx hU hf hb hxr hUr hrU, mul_one]
  exact pot_artinSchreierExample hx hU hf

end Singularity.Monomialization
