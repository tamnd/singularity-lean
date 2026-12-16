/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.HullDefs

/-!
# Orthogonality over `P₀` and near fixed points of ring maps

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step TRF-a of
Route E. It holds the two valuation facts that step TRF-a uses.

* Orthogonality. For an orthonormal `p`-basis `z` and a polynomial `f` whose coefficients are
  `p^N`-th powers for every `N`, the value of `f(z)` is the largest value of a coefficient
  (`Singularity.IsOrthonormalPBasis.valuation_eval`). For a tangent setting `T`, every element of
  the perfect field `P₀` is such a power, so for an orthonormal `p`-basis of `K'` and a polynomial
  over `P₀` the value of `f(z)` is the largest value of a coefficient
  (`Singularity.Hull.TangentSetting.valuation_eval₂_eq_sup`).
* Near fixed points. For a ring map `φ` and a valuation `ν`, if `φ` moves the constants by less
  than a bound `B` and moves elements `y_i` of value at most `1` by less than `1`, then it moves
  `f(y)` by less than `B` (`Singularity.valuation_eval₂_sub_lt`).

## Main results

* `Singularity.IsOrthonormalPBasis.valuation_eval`: values of polynomials with perfect
  coefficients in an orthonormal `p`-basis.
* `Singularity.valuation_eval₂_sub_lt`: near fixed points of a ring map.
* `Singularity.Hull.TangentSetting.valuation_eval₂_eq_sup`: orthogonality over `P₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

noncomputable section

namespace Singularity

section Orthonormal

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [ExpChar K p] {v : Valuation K ℝ≥0}
  {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Values of polynomials in an orthonormal `p`-basis.** If every coefficient of `f` is a
`p^N`-th power for every `N`, then the value of `f(τ)` is the largest value of a coefficient.
Taking `p^N` above every exponent of `f`, the polynomial `f(τ)` is a combination
`∑_F b_F^(p^N) τ^F` with exponents `F` below `p^N`. -/
theorem IsOrthonormalPBasis.valuation_eval {τ : σ → K} (h : IsOrthonormalPBasis p v τ)
    (f : MvPolynomial σ K) (hf : ∀ d N, ∃ b, b ^ p ^ N = f.coeff d) :
    v (MvPolynomial.eval τ f) = f.support.sup fun d => v (f.coeff d) := by
  classical
  have hp := (Fact.out : p.Prime)
  set N := f.support.sup fun d : σ →₀ ℕ => d.support.sup d with hN
  have hlt : ∀ d ∈ f.support, ∀ i, d i < p ^ N := fun d hd i => by
    refine lt_of_le_of_lt ?_ (Nat.lt_pow_self hp.one_lt)
    by_cases hi : i ∈ d.support
    · exact (Finset.le_sup (f := fun i => d i) hi).trans
        (Finset.le_sup (f := fun d : σ →₀ ℕ => d.support.sup d) hd)
    · rw [Finsupp.mem_support_iff, not_not] at hi
      rw [hi]
      exact Nat.zero_le _
  let emb : (σ → Fin (p ^ N)) → σ →₀ ℕ := fun F => Finsupp.equivFunOnFinite.symm fun i => F i
  have hemb : ∀ F i, emb F i = F i := fun _ _ => rfl
  have hinj : Function.Injective emb := fun F F' hF =>
    funext fun i => Fin.ext (by rw [← hemb, ← hemb, hF])
  have hsupp : f.support ⊆ Finset.univ.image emb := fun d hd =>
    Finset.mem_image.2 ⟨fun i => ⟨d i, hlt d hd i⟩, Finset.mem_univ _, Finsupp.ext fun i => rfl⟩
  choose b hb using fun d => hf d N
  have heval : MvPolynomial.eval τ f = ∑ F, b (emb F) ^ p ^ N * ∏ i, τ i ^ (F i : ℕ) := by
    rw [MvPolynomial.eval_eq', Finset.sum_subset hsupp fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.1 hd, zero_mul],
      Finset.sum_image fun F _ F' _ h => hinj h]
    exact Finset.sum_congr rfl fun F _ => by rw [hb]; simp only [hemb]
  rw [heval, h.valuation_sum_pow N]
  simp only [← map_pow, hb]
  refine le_antisymm (Finset.sup_le fun F _ => ?_) (Finset.sup_le fun d hd => ?_)
  · by_cases hF : emb F ∈ f.support
    · exact Finset.le_sup (f := fun d => v (f.coeff d)) hF
    · rw [MvPolynomial.notMem_support_iff.1 hF, map_zero]
      exact zero_le
  · obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 (hsupp hd)
    exact Finset.le_sup (f := fun F => v (f.coeff (emb F))) (Finset.mem_univ F)

end Orthonormal

section Near

variable {R L σ ι : Type*} [CommRing R] [CommRing L] (ν : Valuation R ℝ≥0)

/-- Two pairs of elements of value at most `1` at distance less than `1` have products at
distance less than `1`. -/
theorem valuation_mul_sub_mul_lt_one {x x' y y' : R}
    (hx : ν x ≤ 1 ∧ ν x' ≤ 1 ∧ ν (x - x') < 1) (hy : ν y ≤ 1 ∧ ν y' ≤ 1 ∧ ν (y - y') < 1) :
    ν (x * y) ≤ 1 ∧ ν (x' * y') ≤ 1 ∧ ν (x * y - x' * y') < 1 := by
  refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1,
    by rw [map_mul]; exact mul_le_one' hx.2.1 hy.2.1, ?_⟩
  rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
  refine ν.map_add_lt ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left (zero_le) hx.1).trans_lt hy.2.2
  · rw [map_mul]
    exact (mul_le_of_le_one_right (zero_le) hy.2.1).trans_lt hx.2.2

/-- Products of powers of pairs of elements of value at most `1` at distance less than `1` are
at distance less than `1`. -/
theorem valuation_prod_pow_sub_lt_one (s : Finset ι) (a b : ι → R) (e : ι → ℕ)
    (h : ∀ i, ν (a i) ≤ 1 ∧ ν (b i) ≤ 1 ∧ ν (a i - b i) < 1) :
    ν (∏ i ∈ s, a i ^ e i) ≤ 1 ∧ ν (∏ i ∈ s, b i ^ e i) ≤ 1 ∧
      ν (∏ i ∈ s, a i ^ e i - ∏ i ∈ s, b i ^ e i) < 1 := by
  classical
  have hpow : ∀ i m, ν (a i ^ m) ≤ 1 ∧ ν (b i ^ m) ≤ 1 ∧ ν (a i ^ m - b i ^ m) < 1 := by
    intro i n
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ, pow_succ]
      exact valuation_mul_sub_mul_lt_one ν hn (h i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact valuation_mul_sub_mul_lt_one ν (hpow i (e i)) ih

/-- **Near fixed points of a ring map.** Let `ν` be a valuation and `φ` a ring map. If `φ` moves
the elements `y_i` of value at most `1` by less than `1`, and moves each coefficient `a` of `f`
by less than `B` with `ν(a) ≤ B`, then `φ` moves `f(y)` by less than `B`. -/
theorem valuation_eval₂_sub_lt (φ : R →+* R) (ι' : L →+* R) (y : σ → R)
    (hy : ∀ i, ν (y i) ≤ 1) (hφy : ∀ i, ν (φ (y i) - y i) < 1) (f : MvPolynomial σ L) {B : ℝ≥0}
    (hB : 0 < B)
    (hf : ∀ d ∈ f.support, ν (ι' (f.coeff d)) ≤ B ∧ ν (φ (ι' (f.coeff d)) - ι' (f.coeff d)) < B) :
    ν (φ (f.eval₂ ι' y) - f.eval₂ ι' y) < B := by
  have hnear : ∀ i, ν (φ (y i)) ≤ 1 ∧ ν (y i) ≤ 1 ∧ ν (φ (y i) - y i) < 1 := fun i => by
    refine ⟨?_, hy i, hφy i⟩
    have := ν.map_add (φ (y i) - y i) (y i)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hφy i).le (hy i))
  have key : ∀ a a' P P' : R, a' * P' - a * P = (a' - a) * P' + a * (P' - P) := fun _ _ _ _ => by
    ring
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    ← Finset.sum_sub_distrib]
  refine ν.map_sum_lt hB.ne' fun d hd => ?_
  obtain ⟨h1, h2⟩ := hf d hd
  obtain ⟨hP', -, hPP⟩ := valuation_prod_pow_sub_lt_one ν d.support (fun i => φ (y i)) y d hnear
  simp only [RingHom.comp_apply, Function.comp_apply]
  rw [key]
  refine ν.map_add_lt ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_right (zero_le) hP').trans_lt h2
  · rw [map_mul]
    calc ν (ι' (f.coeff d)) * ν (∏ i ∈ d.support, φ (y i) ^ d i - ∏ i ∈ d.support, y i ^ d i)
        ≤ B * ν (∏ i ∈ d.support, φ (y i) ^ d i - ∏ i ∈ d.support, y i ^ d i) :=
          mul_le_mul_left h1 _
      _ < B := mul_lt_of_lt_one_right hB hPP

end Near

namespace Hull

namespace TangentSetting

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- Every element of `P₀` is a `p^e`-th power in `P₀`. -/
theorem exists_pow_pow_eq_of_mem_P₀ (e : ℕ) : ∀ a ∈ T.P₀, ∃ b ∈ T.P₀, b ^ p ^ e = a := by
  induction e with
  | zero => exact fun a ha => ⟨a, ha, by rw [pow_zero, pow_one]⟩
  | succ e ih =>
    intro a ha
    obtain ⟨b, hb, rfl⟩ := ih a ha
    obtain ⟨c, hc, rfl⟩ := T.exists_pow_eq b hb
    exact ⟨c, hc, by rw [← pow_mul, pow_succ']⟩

variable [Fact p.Prime]

/-- **Orthogonality over `P₀`.** For an orthonormal `p`-basis `z` of `K'` and a polynomial `f` over
`P₀`, the value of `f(z)` is the largest value of a coefficient of `f`. -/
theorem valuation_eval₂_eq_sup {σ : Type*} [Fintype σ] [DecidableEq σ] {z : σ → T.K'}
    (hzo : IsOrthonormalPBasis p (w.comap T.K'.subtype) z) (f : MvPolynomial σ T.P₀) :
    w ((f.eval₂ (Subfield.inclusion T.P₀_le) z : T.K') : P) =
      f.support.sup fun d => w (f.coeff d : P) := by
  have h1 := hzo.valuation_eval (MvPolynomial.map (Subfield.inclusion T.P₀_le) f)
    fun d N => by
      obtain ⟨b, hb, hbe⟩ := T.exists_pow_pow_eq_of_mem_P₀ N _ (f.coeff d).2
      exact ⟨⟨b, T.P₀_le hb⟩, Subtype.ext (by
        rw [MvPolynomial.coeff_map]
        exact (SubmonoidClass.coe_pow _ _).trans hbe)⟩
  rw [MvPolynomial.eval_map, MvPolynomial.support_map_of_injective _
    (Subfield.inclusion T.P₀_le).injective] at h1
  exact h1

end TangentSetting

end Hull

end Singularity
