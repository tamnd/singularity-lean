/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1TieAdditive
import Singularity.Valuation.T1TieUniformGain

/-!
# The auxiliary Artin-Schreier root and the tie theorem

This file proves Step 4 of the tie theorem of the proof of Target T1 (A9.10 of the transcript, Theorem 4.4.2 of Volume 9 of the handbook), and it proves the tie theorem `β_J ∈ pΓ` from an explicit hypothesis for Steps 5 and 6.

Let `N` be a field of characteristic `p` with a valuation `w` whose valuation ring is henselian, and let `k` be an algebraically closed field with a section `ι : k →+* N` of the residue map. Let `f ∈ N[X]` have degree at most `d`, and let the tie coefficients `tieCoeff f Λ m t j` of `Singularity/Valuation/T1TieUniformGain.lean` have value at most `1`. The set `M` is the set of `j` with value `1`. Assume that `1 ∈ M`, that each `j ∈ M` is a power of `p`, and that some `J ∈ M` has `J > 1`.

Step 4 (`exists_auxiliary_root_of_tie`). There are `c ∈ k` with `c ≠ 0` and one `η₀ < 1` with this property. For each `a ∈ N` that is close to `t` with a constant `δ`, and with `max δ η₀ * max 1 (w z) ^ d < 1` for `z = (t - a) / Λ`, there is `X ∈ N` with

`X ^ p - X = κ (f(t) - f(a))`, with `κ = (m ι(c))⁻¹`.

The proof uses the residues `e_j` of the uniform gain. The polynomial `A = ∑_j e_j Z ^ j` is additive and separable, so `A = c' (G ^ p - b ^ (p - 1) G)`. With `Y = G(z) / ι(b)` this gives `Y ^ p - Y = κ (f(t) - f(a)) - E` with `w E < 1`, and the Hensel step corrects `Y`.

Steps 5 and 6 (`tie_value_mem_pGroup`). The handbook writes `f(t) = θ ^ p - θ`, puts `θ` in a Hahn field (A9.5, A9.7), and uses the exact distance theorem A9.4 and the Artin-Schreier support theorem A9.9. The result is that the equation `X ^ p - X = κ (f(t) - f(a))` has no root in `N` when `w m` is not a `p`-th power of a value. This file takes that result as the hypothesis `TieObstruction`. With it, the root of Step 4 gives `w m = w y ^ p` for some `y`. Since `J` is a power `p ^ i` with `i ≥ 1`, the value `w ((D^[J] f)(t)) = w m / w Λ ^ J` is also a `p`-th power of a value. This is `β_J ∈ pΓ`.

## Main results

* `Singularity.tieAdditive`: the additive polynomial `A = ∑_{1 ≤ j ≤ d} e_j Z ^ j`.
* `Singularity.exists_auxiliary_root_of_tie`: Step 4, the auxiliary Artin-Schreier root.
* `Singularity.TieObstruction`: the hypothesis for Steps 5 and 6.
* `Singularity.tie_value_mem_pGroup`: the tie theorem `β_J ∈ pΓ` from `TieObstruction`.

## What is not proved

* Step 1 of the handbook, the tame base change that makes `λ ∈ Γ`, is not in this file. The elements `Λ` and `m` with the values `λ` and `μ` are given.
* The facts that `1 ∈ M` and that each element of `M` is a power of `p` come from the Lucas theorem for Hasse derivatives and the dominant index theorem. They are hypotheses here.
* The approximants `a` that are close to `t` come from the transcendental type of the pseudo-Cauchy sequence. They are a hypothesis of `tie_value_mem_pGroup`.
* Steps 5 and 6 are the hypothesis `TieObstruction`. Their proof needs the Hahn representative with local finiteness (A9.5, A9.7), the exact distance theorem A9.4 and the Artin-Schreier support theorem A9.9.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4, Lemma 4.4.1 and Theorem 4.4.2.
-/

open Finset Polynomial

namespace Singularity

section Tie

variable {k N Γ₀ : Type*} [Field k] [Field N] [LinearOrderedCommGroupWithZero Γ₀]

/-- The additive polynomial of Step 4 of Theorem 4.4.2 of Volume 9 of the handbook: `A = ∑_{1 ≤ j ≤ d} e_j Z ^ j`. -/
noncomputable def tieAdditive (e : ℕ → k) (d : ℕ) : k[X] :=
  ∑ j ∈ Icc 1 d, C (e j) * X ^ j

theorem coeff_tieAdditive (e : ℕ → k) (d n : ℕ) :
    (tieAdditive e d).coeff n = if n ∈ Icc 1 d then e n else 0 := by
  rw [tieAdditive, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  exact sum_ite_eq (Icc 1 d) n e

theorem eval₂_tieAdditive (ι : k →+* N) (e : ℕ → k) (d : ℕ) (z : N) :
    (tieAdditive e d).eval₂ ι z = ∑ j ∈ Icc 1 d, ι (e j) * z ^ j := by
  simp only [tieAdditive, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]

variable {w : Valuation N Γ₀} {p : ℕ} [Fact p.Prime] [CharP k p] [CharP N p]

/-- **exists_auxiliary_root_of_tie.** Step 4 of Theorem 4.4.2 of Volume 9 of the handbook, the auxiliary Artin-Schreier root. Let `k` be algebraically closed with a section `ι : k →+* N` of the residue map, and let the valuation ring of `w` be henselian. Let `w (tieCoeff f Λ m t j) ≤ 1` for `1 ≤ j ≤ d`, let the value be `1` for `j = 1` and for some `J` with `1 < J ≤ d`, and let each `j` with value `1` be a power of `p`. Then there are `c ≠ 0` in `k` and `η₀ < 1` with this property. For each `a` close to `t` with a constant `δ` and with `max δ η₀ * max 1 (w z) ^ d < 1` for `z = (t - a) / Λ`, some `X ∈ N` has `X ^ p - X = (m ι(c))⁻¹ (f(t) - f(a))`. -/
theorem exists_auxiliary_root_of_tie [IsAlgClosed k] [HenselianLocalRing w.valuationSubring]
    (f : N[X]) {d : ℕ} (hd : f.natDegree ≤ d) {Λ m t : N} (hΛ : Λ ≠ 0) (ι : k →+* N)
    (hι : ∀ e : k, e ≠ 0 → w (ι e) = 1) (hres : ∀ y : N, w y ≤ 1 → ∃ e : k, w (y - ι e) < 1)
    (hdom : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) = 1 → ∃ i, j = p ^ i)
    (h1 : w (tieCoeff f Λ m t 1) = 1) {J : ℕ} (hJ1 : 1 < J) (hJd : J ≤ d)
    (hJ : w (tieCoeff f Λ m t J) = 1) :
    ∃ c : k, c ≠ 0 ∧ ∃ η₀ < 1, ∀ (δ : Γ₀) (a : N), (∀ j ∈ Icc 1 d,
      w ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤ δ * w ((hasseDeriv j f).eval t)) →
      max δ η₀ * max 1 (w ((t - a) * Λ⁻¹)) ^ d < 1 →
      ∃ X : N, X ^ p - X = (m * ι c)⁻¹ * (f.eval t - f.eval a) := by
  classical
  obtain ⟨e, η₀, hη₀, hiff, hgain⟩ := exists_uniform_gain f hd hΛ ι hι hres hdom
  set A := tieAdditive e d with hAdef
  have hcoeff : ∀ n, A.coeff n ≠ 0 → n ∈ Icc 1 d ∧ e n ≠ 0 := by
    intro n hn
    rw [hAdef, coeff_tieAdditive] at hn
    by_cases hmem : n ∈ Icc 1 d
    · rw [ite_eq_left hmem] at hn
      exact ⟨hmem, hn⟩
    · rw [ite_eq_right hmem] at hn
      exact absurd rfl hn
  have hApow : ∀ n, A.coeff n ≠ 0 → ∃ i, n = p ^ i := by
    intro n hn
    obtain ⟨hmem, hne⟩ := hcoeff n hn
    exact hpow n hmem ((hiff n hmem).1 hne)
  have hmem1 : 1 ∈ Icc 1 d := mem_Icc.2 ⟨le_rfl, by omega⟩
  have hmemJ : J ∈ Icc 1 d := mem_Icc.2 ⟨by omega, hJd⟩
  have he1 : e 1 ≠ 0 := (hiff 1 hmem1).2 h1
  have heJ : e J ≠ 0 := (hiff J hmemJ).2 hJ
  have hadd := eval_add_of_coeff_ne_zero hApow
  have hder : derivative A = C (e 1) := by
    rw [derivative_eq_C_coeff_one hApow, hAdef, coeff_tieAdditive, ite_eq_left hmem1]
  -- the degree of `A` is the largest index `D` with `e D ≠ 0`
  set s := (Icc 1 d).filter fun j => e j ≠ 0 with hs
  have hJs : J ∈ s := mem_filter.2 ⟨hmemJ, heJ⟩
  set D := s.max' ⟨J, hJs⟩ with hD
  have hDs : D ∈ s := s.max'_mem _
  have hDmem : D ∈ Icc 1 d := (mem_filter.1 hDs).1
  have heD : e D ≠ 0 := (mem_filter.1 hDs).2
  have hJD : J ≤ D := s.le_max' J hJs
  have hdegA : A.natDegree = D := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      by_contra hne
      obtain ⟨hmem, hen⟩ := hcoeff n hne
      have hle := s.le_max' n (mem_filter.2 ⟨hmem, hen⟩)
      exact absurd hn (not_lt.2 hle)
    · rw [hAdef, coeff_tieAdditive, ite_eq_left hDmem]
      exact heD
  obtain ⟨r, hr⟩ := hpow D hDmem ((hiff D hDmem).1 heD)
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · rw [pow_zero] at hr
      omega
    · exact h
  rw [hr] at hdegA
  obtain ⟨G, b, hb, hfac⟩ := exists_eq_C_mul_pow_sub_C_mul hadd he1 hder hdegA hr1
  have hA0 : A ≠ 0 := by
    intro h0
    have h := hder
    rw [h0, derivative_zero] at h
    exact he1 (C_eq_zero.1 h.symm)
  have hL : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hA0
  refine ⟨A.leadingCoeff * b ^ p, mul_ne_zero hL (pow_ne_zero p hb), η₀, hη₀,
    fun δ a hclose hlt => ?_⟩
  set z := (t - a) * Λ⁻¹ with hz
  set Y := G.eval₂ ι z * (ι b)⁻¹ with hY
  set S := ∑ j ∈ Icc 1 d, ι (e j) * z ^ j with hS
  have hAS : A.eval₂ ι z = S := by rw [hS, hAdef, eval₂_tieAdditive]
  have hYeq := pow_sub_self_eq_of_eq_C_mul ι hb hL hfac z
  rw [← hY, hAS] at hYeq
  set err := m⁻¹ * (f.eval t - f.eval a) - S with herr
  have hcι : w (ι (A.leadingCoeff * b ^ p)) = 1 :=
    hι _ (mul_ne_zero hL (pow_ne_zero p hb))
  have hE : w ((ι (A.leadingCoeff * b ^ p))⁻¹ * err) < 1 := by
    rw [map_mul, map_inv₀, hcι, inv_one, one_mul]
    exact (hgain δ a hclose).trans_lt hlt
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one (p := p) w hE
  refine ⟨Y + y, ?_⟩
  have hsplit : (Y + y) ^ p - (Y + y) = (Y ^ p - Y) + (y ^ p - y) := by
    rw [add_pow_char]
    ring
  have hSerr : S = m⁻¹ * (f.eval t - f.eval a) - err := by
    rw [herr, sub_sub_cancel]
  rw [hsplit, hYeq, hy, hSerr, mul_inv]
  ring

/-- The hypothesis for Steps 5 and 6 of Theorem 4.4.2 of Volume 9 of the handbook. If `w m` is not a `p`-th power of a value, then for each `c ≠ 0` in `k` and each `a ∈ S`, the equation `X ^ p - X = (m ι(c))⁻¹ (f(t) - f(a))` has no root in `N`. The handbook proves this from `f(t) = θ ^ p - θ`, the Hahn representative of `θ` with local finiteness (A9.5, A9.7), the exact distance theorem A9.4 and the Artin-Schreier support theorem A9.9. -/
def TieObstruction (w : Valuation N Γ₀) (ι : k →+* N) (p : ℕ) (f : N[X]) (t m : N)
    (S : Set N) : Prop :=
  (∀ y : N, w m ≠ w y ^ p) →
    ∀ c : k, c ≠ 0 → ∀ a ∈ S, ∀ X : N, X ^ p - X ≠ (m * ι c)⁻¹ * (f.eval t - f.eval a)

/-- **tie_value_mem_pGroup.** The tie theorem of Theorem 4.4.2 of Volume 9 of the handbook, `β_J ∈ pΓ`, from the hypothesis `TieObstruction` for Steps 5 and 6. Use the hypotheses of `exists_auxiliary_root_of_tie`, and let `m ≠ 0`. Let the set `S` contain approximants of `t` that are as close as necessary: for each `η₀ < 1` some `a ∈ S` is close to `t` with a constant `δ` and has `max δ η₀ * max 1 (w z) ^ d < 1` for `z = (t - a) / Λ`. Then `w ((D^[J] f)(t))` is a `p`-th power of a value of `N`. -/
theorem tie_value_mem_pGroup [IsAlgClosed k] [HenselianLocalRing w.valuationSubring]
    (f : N[X]) {d : ℕ} (hd : f.natDegree ≤ d) {Λ m t : N} (hΛ : Λ ≠ 0) (hm : m ≠ 0)
    (ι : k →+* N) (hι : ∀ e : k, e ≠ 0 → w (ι e) = 1)
    (hres : ∀ y : N, w y ≤ 1 → ∃ e : k, w (y - ι e) < 1)
    (hdom : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) = 1 → ∃ i, j = p ^ i)
    (h1 : w (tieCoeff f Λ m t 1) = 1) {J : ℕ} (hJ1 : 1 < J) (hJd : J ≤ d)
    (hJ : w (tieCoeff f Λ m t J) = 1) {S : Set N}
    (happrox : ∀ η₀ : Γ₀, η₀ < 1 → ∃ a ∈ S, ∃ δ : Γ₀, (∀ j ∈ Icc 1 d,
      w ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤ δ * w ((hasseDeriv j f).eval t)) ∧
      max δ η₀ * max 1 (w ((t - a) * Λ⁻¹)) ^ d < 1)
    (hobs : TieObstruction w ι p f t m S) :
    ∃ y : N, w ((hasseDeriv J f).eval t) = w y ^ p := by
  obtain ⟨c, hc, η₀, hη₀, hroot⟩ :=
    exists_auxiliary_root_of_tie f hd hΛ ι hι hres hdom hpow h1 hJ1 hJd hJ
  obtain ⟨a, haS, δ, hclose, hlt⟩ := happrox η₀ hη₀
  obtain ⟨X, hX⟩ := hroot δ a hclose hlt
  by_contra hne
  push Not at hne
  refine hobs (fun y hy => ?_) c hc a haS X hX
  -- `w m = w y ^ p` and `J = p ^ i` with `i ≥ 1` give a `p`-th power for `D^[J] f (t)`
  obtain ⟨i, hi⟩ := hpow J (mem_Icc.2 ⟨by omega, hJd⟩) hJ
  have hi1 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hi
    omega
  set q := p ^ (i - 1) with hq
  have hJq : Λ ^ J = (Λ ^ q) ^ p := by
    rw [← pow_mul, hi, hq, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi1)]
  have hDt : (hasseDeriv J f).eval t = tieCoeff f Λ m t J * m * (Λ ^ J)⁻¹ := by
    rw [tieCoeff]
    calc (hasseDeriv J f).eval t
        = (hasseDeriv J f).eval t * (Λ ^ J * (Λ ^ J)⁻¹) * (m * m⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero J hΛ), mul_inv_cancel₀ hm, mul_one, mul_one]
      _ = Λ ^ J * m⁻¹ * (hasseDeriv J f).eval t * m * (Λ ^ J)⁻¹ := by ring
  refine hne (y * (Λ ^ q)⁻¹) ?_
  calc w ((hasseDeriv J f).eval t)
      = w (tieCoeff f Λ m t J) * w m * w ((Λ ^ J)⁻¹) := by rw [hDt, map_mul, map_mul]
    _ = w (y ^ p) * w ((Λ ^ J)⁻¹) := by rw [hJ, one_mul, hy, map_pow]
    _ = w ((y * (Λ ^ q)⁻¹) ^ p) := by rw [← map_mul, mul_pow, inv_pow, hJq]
    _ = w (y * (Λ ^ q)⁻¹) ^ p := map_pow _ _ _

end Tie

end Singularity
