/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ArtinSchreierReducedForm
import Singularity.Valuation.ArtinSchreierValue
import Singularity.Valuation.ArtinSchreier
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The distance of an Artin-Schreier generator

Let `K` be a ring with a valuation `v`, let `L` be a ring of characteristic `p` with a valuation `w` that extends `v`, and let `θ ∈ L` with `℘(θ) = θ^p - θ = a ∈ K`. This file relates the values `w(θ - c)` for `c ∈ K` to the values `v(a - ℘(c))`, and it proves two identities for the invariant `Ψ_{n,A}` of `Singularity.Valuation.ArtinSchreierReducedForm`. This is a part of the Artin-Schreier step and of the reduced form over the roots of the base in the handbook, Volume 5, Chapter 4, Sections 4.7 and 4.9.

The valuations are multiplicative, as in the other files of the repository. A negative additive value is a multiplicative value `> 1`. So the equality `v(a - ℘(c)) = p v(θ - c)` of Cutkosky, Kuhlmann and Rzepka is `v(a - ℘(c)) = w(θ - c)^p` here, and a largest additive value is a least multiplicative value.

## Main results

* `Singularity.valuation_pow_sub_self_of_lt_one`: if `v(z) < 1` and `p ≥ 2`, then `v(z^p - z) = v(z)`. The cases `v(z) > 1` and `v(z) ≤ 1` are `Singularity.valuation_pow_sub_self_of_one_lt` and `Singularity.valuation_pow_sub_self_le_one` in `Singularity.Valuation.ArtinSchreierValue`.
* `Singularity.one_lt_valuation_of_one_lt_valuation_pow_sub_self`: if `v(z^p - z) > 1`, then `v(z) > 1`.
* `Singularity.algebraMap_sub_pow_sub_self`: `℘(θ - c) = a - ℘(c)` for `c ∈ K`.
* `Singularity.valuation_sub_pow_sub_self_eq_pow`: if `w(θ - c) > 1`, then `v(a - ℘(c)) = w(θ - c)^p`.
* `Singularity.one_lt_valuation_sub_algebraMap`: if each `u ∈ K` with `v(u) ≤ 1` is in `℘(K)` and `θ ∉ K`, then `w(θ - c) > 1` for each `c ∈ K`.
* `Singularity.valuation_sub_pow_sub_self_eq_pow_of_forall` and `Singularity.not_exists_min_valuation_sub_pow_sub_self_iff`: under the same hypotheses, `v(a - ℘(c)) = w(θ - c)^p` for each `c ∈ K`, so the map `c ↦ v(a - ℘(c))` has no least value if and only if the map `c ↦ w(θ - c)` has no least value.
* `Singularity.eval_artinSchreierInvariant`: `Ψ_{n,A}(h)(c) = ∑_{0 ≤ a ≤ A} (h_{p^a n}(c))^{p^{A-a}}`.
* `Singularity.sum_pow_eq_eval_artinSchreierInvariant`: if `s_a^{p^a} = h_{p^a n}(c)` for each `a ≤ A`, then `(∑_{0 ≤ a ≤ A} s_a)^{p^A} = Ψ_{n,A}(h)(c)`. This is the formula `B_n(c)^q = Ψ_n(c)` with `q = p^A`.
* `Singularity.choose_pow_char_pow_mul_modEq`: `binom(p^a n, p^a) ≡ n` modulo `p`.
* `Singularity.hasseDeriv_artinSchreierInvariant_one`: for `n ≥ 1`, the Hasse derivative of order `p^A (n - 1)` of `Ψ_{1,A}(h)` is `n Ψ_{n,A}(h)`.

## The proof

If `v(z) < 1`, then `v(z^p) < v(z)` or `v(z) = 0`, and the value of the difference is `v(z)`. In characteristic `p` the map `x ↦ x^p` is additive (`sub_pow_char`), so `℘(θ - c) = ℘(θ) - ℘(c) = a - ℘(c)`. If `w(θ - c) > 1`, then the value of `℘(θ - c)` is `w(θ - c)^p`, and `w` extends `v`. For the lower bound, assume `w(θ - c) ≤ 1`. Then `v(a - ℘(c)) ≤ 1`, so `a - ℘(c) = ℘(r)` with `r ∈ K`. The element `t = θ - c - r` has `t^p = t`. The roots of `X^p - X` in the field `L` are the `p` elements `0, 1, ..., p - 1` (`Singularity.artinSchreierPoly_roots_toFinset`), so `t = m` for a natural number `m`, and `θ = c + r + m ∈ K`. This is a contradiction. The map `x ↦ x^p` is strictly monotone on `Γ₀` (`pow_le_pow_iff_left₀`), so the two maps have the same points of least value.

The formula for `Ψ_{n,A}(h)(c)` is `Polynomial.eval_finsetSum`. For the sum of the roots, `(∑ s_a)^{p^A} = ∑ s_a^{p^A}` (`sum_pow_char_pow`) and `s_a^{p^A} = (s_a^{p^a})^{p^{A-a}}`. For the Hasse derivative, write `p^A (n - 1) = p^{A-a} p^a (n - 1)`. Then `Singularity.hasseDeriv_pow_mul_pow_char_pow` takes the derivative inside the power `p^{A-a}`, and `Polynomial.hasseDeriv_comp` gives `(h_{p^a})_{p^a (n-1)} = binom(p^a n, p^a) h_{p^a n}`. The theorem of Lucas (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) and an induction on `a` give `binom(p^a n, p^a) ≡ n` modulo `p`, and a natural number is fixed by `x ↦ x^{p^b}`. The hypothesis `p ∤ n` is not necessary.

## What is not proved

* The hypothesis `hAS` of `one_lt_valuation_sub_algebraMap` is a named hypothesis: each `u ∈ K` with `v(u) ≤ 1` is `r^p - r` for some `r ∈ K`. It holds for a henselian field with an algebraically closed residue field. The file does not prove this.
* The file does not prove that `w` exists or that it is unique, and it does not prove that `θ ∉ K` when `X^p - X - a` is irreducible. These facts are hypotheses (`hw`, `hθK`).
* The file does not prove the classification of Artin-Schreier defect extensions of Kuhlmann, and it does not prove that the extension `K(θ) | K` is immediate or has defect `p`.
* The reduced form of Section 4.9 over the roots of the base is not proved in full. The file proves only the identities for `Ψ_{n,A}` above.
* Local uniformization in characteristic `p` in dimension 4 or more is open. Resolution of singularities in characteristic `p` in dimension 4 or more is open. This file does not prove them, and it does not prove a part of a proof of them.

## References

* The handbook, Volume 5, Chapter 4, Section 4.7 (the Artin-Schreier step) and Section 4.9 (the reduced form over the roots of the base).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
* S. D. Cutkosky, F.-V. Kuhlmann and A. Rzepka, On the computation of Kähler differentials and characterizations of Galois extensions with independent defect, Math. Nachr. 298 (2025), Theorem 1.7.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Finset Polynomial

namespace Singularity

section Operator

variable {K Γ₀ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- If `v(z) < 1` and `p ≥ 2`, then `v(z^p - z) = v(z)`. -/
theorem valuation_pow_sub_self_of_lt_one {p : ℕ} (hp : 2 ≤ p) {z : K} (h : v z < 1) :
    v (z ^ p - z) = v z := by
  by_cases hz : v z = 0
  · have h1 : v (z ^ p) = 0 := by rw [map_pow, hz, zero_pow (by omega)]
    have h2 := v.map_sub (z ^ p) z
    rw [h1, hz, max_self] at h2
    rw [hz]
    exact le_antisymm h2 zero_le
  · have h2 : v (z ^ p) < v z := by
      rw [map_pow]
      exact pow_lt_self_of_lt_one₀ (zero_lt_iff.mpr hz) h (by omega)
    exact v.map_sub_eq_of_lt_right h2

/-- If `v(z^p - z) > 1`, then `v(z) > 1`. -/
theorem one_lt_valuation_of_one_lt_valuation_pow_sub_self {p : ℕ} {z : K}
    (h : 1 < v (z ^ p - z)) : 1 < v z := by
  by_contra hle
  exact absurd h (not_lt.mpr (valuation_pow_sub_self_le_one v (not_lt.mp hle)))

end Operator

section Distance

variable {K L Γ₀ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}
  [Fact p.Prime]

/-- The Artin-Schreier operator commutes with a translation by an element of `K`: if `θ^p - θ = a`, then `℘(θ - c) = a - ℘(c)`. -/
theorem algebraMap_sub_pow_sub_self [CommRing L] [Algebra K L] [CharP L p] {θ : L} {a : K}
    (hθ : θ ^ p - θ = algebraMap K L a) (c : K) :
    (θ - algebraMap K L c) ^ p - (θ - algebraMap K L c) =
      algebraMap K L (a - (c ^ p - c)) := by
  rw [sub_pow_char, map_sub, map_sub, map_pow, ← hθ]
  ring

/-- **The distance and the Artin-Schreier operator.** If `θ^p - θ = a`, `w` extends `v` and `w(θ - c) > 1`, then `v(a - ℘(c)) = w(θ - c)^p`. -/
theorem valuation_sub_pow_sub_self_eq_pow [CommRing L] [Algebra K L] [CharP L p]
    (v : Valuation K Γ₀) (w : Valuation L Γ₀) (hw : ∀ x : K, w (algebraMap K L x) = v x)
    {θ : L} {a : K} (hθ : θ ^ p - θ = algebraMap K L a) {c : K}
    (hc : 1 < w (θ - algebraMap K L c)) :
    v (a - (c ^ p - c)) = w (θ - algebraMap K L c) ^ p := by
  rw [← hw, ← algebraMap_sub_pow_sub_self hθ c,
    valuation_pow_sub_self_of_one_lt w (Fact.out : p.Prime).two_le hc]

/-- **Each approximation of an Artin-Schreier generator is far.** Assume that each `u ∈ K` with `v(u) ≤ 1` is `r^p - r` for some `r ∈ K`, and that `θ ∉ K`. Then `w(θ - c) > 1` for each `c ∈ K`. -/
theorem one_lt_valuation_sub_algebraMap [Field L] [Algebra K L] [CharP L p]
    (v : Valuation K Γ₀) (w : Valuation L Γ₀) (hw : ∀ x : K, w (algebraMap K L x) = v x)
    {θ : L} {a : K} (hθ : θ ^ p - θ = algebraMap K L a)
    (hAS : ∀ u : K, v u ≤ 1 → ∃ r : K, r ^ p - r = u)
    (hθK : ∀ c : K, θ ≠ algebraMap K L c) (c : K) : 1 < w (θ - algebraMap K L c) := by
  classical
  by_contra hle
  have h1 : v (a - (c ^ p - c)) ≤ 1 := by
    rw [← hw, ← algebraMap_sub_pow_sub_self hθ c]
    exact valuation_pow_sub_self_le_one w (not_lt.mp hle)
  obtain ⟨r, hr⟩ := hAS _ h1
  have h2 := algebraMap_sub_pow_sub_self hθ c
  rw [← hr, map_sub, map_pow] at h2
  have ht : (θ - algebraMap K L c - algebraMap K L r) ^ p -
      (θ - algebraMap K L c - algebraMap K L r) - 0 = 0 := by
    rw [sub_pow_char]
    linear_combination h2
  have h0 : (0 : L) ^ p - 0 - 0 = 0 := by
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    ring
  have hmem : θ - algebraMap K L c - algebraMap K L r ∈
      (artinSchreierPoly p (0 : L)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (artinSchreierPoly_monic p (0 : L)).ne_zero, IsRoot.def,
      eval_artinSchreierPoly]
    exact ht
  rw [artinSchreierPoly_roots_toFinset p h0] at hmem
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hmem
  apply hθK (c + r + m)
  rw [map_add, map_add, map_natCast]
  linear_combination -hm

/-- Under the hypotheses of `one_lt_valuation_sub_algebraMap`, `v(a - ℘(c)) = w(θ - c)^p` for each `c ∈ K`. -/
theorem valuation_sub_pow_sub_self_eq_pow_of_forall [Field L] [Algebra K L] [CharP L p]
    (v : Valuation K Γ₀) (w : Valuation L Γ₀) (hw : ∀ x : K, w (algebraMap K L x) = v x)
    {θ : L} {a : K} (hθ : θ ^ p - θ = algebraMap K L a)
    (hAS : ∀ u : K, v u ≤ 1 → ∃ r : K, r ^ p - r = u)
    (hθK : ∀ c : K, θ ≠ algebraMap K L c) (c : K) :
    v (a - (c ^ p - c)) = w (θ - algebraMap K L c) ^ p :=
  valuation_sub_pow_sub_self_eq_pow v w hw hθ
    (one_lt_valuation_sub_algebraMap v w hw hθ hAS hθK c)

/-- **No least value.** Under the hypotheses of `one_lt_valuation_sub_algebraMap`, the map `c ↦ v(a - ℘(c))` has no least value if and only if the map `c ↦ w(θ - c)` has no least value. -/
theorem not_exists_min_valuation_sub_pow_sub_self_iff [Field L] [Algebra K L] [CharP L p]
    (v : Valuation K Γ₀) (w : Valuation L Γ₀) (hw : ∀ x : K, w (algebraMap K L x) = v x)
    {θ : L} {a : K} (hθ : θ ^ p - θ = algebraMap K L a)
    (hAS : ∀ u : K, v u ≤ 1 → ∃ r : K, r ^ p - r = u)
    (hθK : ∀ c : K, θ ≠ algebraMap K L c) :
    (¬ ∃ c : K, ∀ c' : K, v (a - (c ^ p - c)) ≤ v (a - (c' ^ p - c'))) ↔
      ¬ ∃ c : K, ∀ c' : K, w (θ - algebraMap K L c) ≤ w (θ - algebraMap K L c') := by
  simp only [valuation_sub_pow_sub_self_eq_pow_of_forall v w hw hθ hAS hθK,
    pow_le_pow_iff_left₀ zero_le zero_le (Fact.out : p.Prime).ne_zero]

end Distance

section Invariant

variable {R : Type*} [CommRing R]

/-- The value of the invariant at `c`: `Ψ_{n,A}(h)(c) = ∑_{0 ≤ a ≤ A} (h_{p^a n}(c))^{p^{A-a}}`. -/
theorem eval_artinSchreierInvariant (p n A : ℕ) (h : R[X]) (c : R) :
    (artinSchreierInvariant p n A h).eval c =
      ∑ a ∈ range (A + 1), ((hasseDeriv (p ^ a * n) h).eval c) ^ p ^ (A - a) := by
  simp only [artinSchreierInvariant, eval_finsetSum, eval_pow]

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **The invariant and the coefficient of the reduced form.** If `s_a^{p^a} = h_{p^a n}(c)` for each `a ≤ A`, then `(∑_{0 ≤ a ≤ A} s_a)^{p^A} = Ψ_{n,A}(h)(c)`. -/
theorem sum_pow_eq_eval_artinSchreierInvariant (n A : ℕ) (h : R[X]) (c : R) (s : ℕ → R)
    (hs : ∀ a ≤ A, s a ^ p ^ a = (hasseDeriv (p ^ a * n) h).eval c) :
    (∑ a ∈ range (A + 1), s a) ^ p ^ A = (artinSchreierInvariant p n A h).eval c := by
  rw [sum_pow_char_pow, eval_artinSchreierInvariant]
  refine sum_congr rfl fun a ha => ?_
  have ha : a ≤ A := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← hs a ha, ← pow_mul, ← pow_add, Nat.add_sub_cancel' ha]

omit [CharP R p] in
/-- A case of the theorem of Lucas: `binom(p^a n, p^a) ≡ n` modulo `p`. The same fact is `Singularity.Translations.choose_pow_mul_pow_modEq`, in a module that this file does not import. -/
theorem choose_pow_char_pow_mul_modEq (a n : ℕ) : (p ^ a * n).choose (p ^ a) ≡ n [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h1 : p ^ (a + 1) * n = p * (p ^ a * n) := by ring
    have h2 : p ^ (a + 1) = p * p ^ a := by ring
    rw [h1, h2]
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp,
      Nat.mul_div_cancel_left _ hp, Nat.choose_self, one_mul]
    exact ih

/-- The natural numbers are fixed by the map `x ↦ x^{p^b}` in characteristic `p`. -/
theorem natCast_pow_char_pow {S : Type*} [CommRing S] [CharP S p] (m b : ℕ) :
    (m : S) ^ p ^ b = m := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, pow_mul, ih, natCast_pow_char p m]

/-- **The Hasse derivatives of `Ψ_{1,A}`.** For `n ≥ 1`, the Hasse derivative of order `p^A (n - 1)` of `Ψ_{1,A}(h)` is `n Ψ_{n,A}(h)`. -/
theorem hasseDeriv_artinSchreierInvariant_one {n : ℕ} (hn : 1 ≤ n) (A : ℕ) (h : R[X]) :
    hasseDeriv (p ^ A * (n - 1)) (artinSchreierInvariant p 1 A h) =
      (n : R[X]) * artinSchreierInvariant p n A h := by
  rw [artinSchreierInvariant, artinSchreierInvariant, map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha : a ≤ A := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have h1 : p ^ A * (n - 1) = p ^ (A - a) * (p ^ a * (n - 1)) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
  have h2 : p ^ a * (n - 1) + p ^ a * 1 = p ^ a * n := by
    rw [← mul_add, Nat.sub_add_cancel hn]
  have h3 : hasseDeriv (p ^ a * (n - 1)) (hasseDeriv (p ^ a * 1) h) =
      ((p ^ a * n).choose (p ^ a) : R[X]) * hasseDeriv (p ^ a * n) h := by
    have := LinearMap.congr_fun (hasseDeriv_comp (R := R) (p ^ a * (n - 1)) (p ^ a * 1)) h
    rw [LinearMap.comp_apply, LinearMap.smul_apply, h2, nsmul_eq_mul,
      Nat.choose_symm_of_eq_add (b := p ^ a) (by rw [← h2, mul_one])] at this
    exact this
  rw [h1, hasseDeriv_pow_mul_pow_char_pow, h3, mul_pow, natCast_pow_char_pow,
    CharP.natCast_eq_natCast' R[X] p (choose_pow_char_pow_mul_modEq a n)]

end Invariant

end Singularity
