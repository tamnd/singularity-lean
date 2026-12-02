/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Singularity.Valuation.ValueCosets
import Singularity.Valuation.T1ApproximationType
import Singularity.Valuation.T1TieLink

/-!
# The tame base change of the tie theorem of Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It proves Step 1 of A9.10 of the proof of T1, the tame base change that gives the endpoint `Λ`. The tie theorem of `Singularity.Valuation.T1TieLink` takes an element `Λ` whose value is the greatest lower bound of the values `w (t - a)` with `a ∈ K` (the hypothesis `IsGLB`). By `Singularity.ImmediateOver.exists_isGLB_iff`, this element exists over `K` only if the real endpoint `E` is the image of a value of `K`, and this is false in general. Step 1 adjoins a Kummer root `y` with `y ^ d ∈ K` and `p ∤ d`, so that `E` is the image of the value of `y`. This file proves that the base change does not change the endpoint, that `y` is the element `Λ` over `K' = K(y)`, and that the tie theorem over `K'` gives the tie theorem over `K`.

## The setting

Let `K ⊆ L` be fields, let `W` be a valuation subring of `L`, and let `w` be its valuation. A smaller value means nearer. Let `F` be an intermediate field that contains `t` and is an immediate extension of `K`. In Target T1, `K = B^h`, `F = K(t)^h`, and `L = F(y)` is the compositum `F K'`. Let `φ` be an order embedding of the value group with zero into `ℝ≥0`, and let `E` be the real endpoint of the values `w (t - a)` with `a ∈ K` (`Singularity.realEndpoint`).

## The case split for the endpoint

In additive notation, `E = exp (-δ)` with the distance `δ` of `t` from `K`. The notes ask for `Λ` in two cases.

* If no positive power `E ^ n` is the image of a value of `K` (in additive notation, `δ ∉ ℚ ⊗ Γ`), then no finite extension of `K` makes `E` the image of a value, because the value group of a finite extension is a torsion extension of the value group of `K` (`Singularity.realEndpoint_ne_of_forall_pow_ne`). But in this case there is no tie between two different indices (Corollary A2.12.1 of the proof of T1, `Singularity.no_tie_of_forall_pow_ne`). So the tie theorem is vacuous, and no `Λ` is necessary.
* In the tie case, with a tie at `1` and at `J = p ^ r`, `r ≥ 1`, the tie gives `E ^ (J - 1) = φ (β₁ / β_J)` (`Singularity.eq_pow_sub_of_tie`). So `E` is rational over the value group, and the least `d > 0` with `E ^ d` the image of a value divides `J - 1` and is prime to `p` (`Singularity.dvd_sub_one_and_coprime_of_tie`). This is the tame base change of Step 1.

So the correct statement of Step 1 is: if `E ≠ 0` and some `E ^ n` with `n > 0` is the image of a value of `K`, then `Λ` exists over the tame extension `K(y)`. In the tie case the hypothesis holds and `d` is prime to `p`.

## Main results

* `Singularity.no_tie_of_forall_pow_ne`: no tie if no positive power of `E` is the image of a value (Corollary A2.12.1).
* `Singularity.realEndpoint_ne_of_forall_pow_ne`: then no element with a torsion value over `K` has the real value `E`.
* `Singularity.exists_least_pow` and `Singularity.dvd_of_eq_pow`: the least exponent `d`, and `d` divides each exponent `n` with `E ^ n` the image of a value.
* `Singularity.dvd_sub_one_and_coprime_of_tie`: in the tie case `d ∣ J - 1` and `d` is prime to `p`.
* `Singularity.exists_eq_of_pow_eq_of_coprime`: the descent of a value with `p`-th and `d`-th powers in the value group of `K`, for `p` and `d` coprime.
* `Singularity.exists_sum_smul_pow_eq_of_mem_adjoin`: each element of `M(y)` with `y ^ d ∈ M` is `∑_{i < d} a_i y ^ i`.
* `Singularity.exists_valuation_sub_le_of_mem_adjoin`: for each `z ∈ K(y)` there is `a ∈ K` with `w (t - a) ≤ w (t - z)`. So `K(y)` gives no better approximations of `t` than `K`.
* `Singularity.lowerBounds_range_adjoin_eq`, `Singularity.isGLB_range_adjoin_iff` and `Singularity.realEndpoint_range_adjoin`: the endpoint over `K(y)` is the endpoint over `K`, in the form `IsGLB` and in the real form.
* `Singularity.not_mem_range_adjoin`: `t` is not in `K(y)`.
* `Singularity.immediateOver_adjoin`: if `L = F(y)`, then `L` is an immediate extension of `K(y)`.
* `Singularity.isGLB_adjoin_kummerRoot` and `Singularity.exists_kummerRoot_isGLB`: the element `Λ = y`. If `E ≠ 0` and some `E ^ n` with `n > 0` is the image of a value, then a root `y` of `X ^ d - c₀` with `φ (w c₀) = E ^ d` has `φ (w y) = E`, and `w y` is the greatest lower bound of the values `w (t - a)` with `a ∈ K(y)`.
* `Singularity.tie_value_mem_pGroup_of_tameBaseChange`: the tie theorem of `Singularity.Valuation.T1TieLink` over `K(y)`, with the hypothesis `IsGLB` produced from the data over `K`. The conclusion is `β_J ∈ pΓ_K`.

## The proof

The grading. Let `d` be the least exponent, so that `w y ^ i` is not a value of `K` for `0 < i < d`. Since `F` is immediate over `K`, these powers are not values of `F` either. So for `b_i ∈ F` the value of `∑_{i < d} b_i y ^ i` is the largest value `w (b_i) w (y) ^ i` (`Singularity.valuation_sum_smul_pow_eq_sup'`). For `z = ∑ a_i y ^ i ∈ K(y)`, the element `t - z` has the coefficient `t - a_0 ∈ F` at `i = 0`. So `w (t - z) ≥ w (t - a_0)`. This is the repair R4 of the audit of A9.10: the coset grading gives `Δ_{K'}(t) = Δ_K(t)`.

The immediate extension. Let `z = ∑ b_i y ^ i ∈ L` with `b_i ∈ F`. The value of `z` is `w (b_k) w (y) ^ k = w (a y ^ k)` for some `k` and some `a ∈ K`. If `w z = 1`, then `k = 0`, the other terms have values less than `1`, and the residue of `b_0` is the residue of an element of `K`.

The endpoint. Since `φ (w y) ^ d = φ (w c₀) = E ^ d`, the value `φ (w y)` is `E`. Then `w y` is the greatest lower bound of the values over `K`, and so of the values over `K(y)`.

The tie theorem. Over `K(y)`, `t` is the limit of a pseudo Cauchy sequence of transcendental type (`Singularity.ImmediateOver.exists_isTranscendentalPseudoLimit`), with the hypothesis `Singularity.PseudoCauchyTranscendental` over `K(y)`. Put `Λ = y` and `m = f_1(t) y`. The tie in real form over `K` gives the tie in the value group, and the tie theorem gives `β_J = w (z) ^ p` for some `z`. Since `L` is immediate over `K(y)`, `w (z) ^ d` is a value of `K`. Also `β_J` is a value of `K`, and `d` is prime to `p`. So `w z` is a value of `K`.

## What is not proved

* The field `L = F(y)` with the root `y` and the valuation `W` is given. In Target T1 it is the compositum of `K(t)^h` with the Kummer extension `K(x^λ)`, with the unique extension of the henselian valuation.
* `Singularity.PseudoCauchyTranscendental` over `K(y)` is a hypothesis. It is Theorem 3 of Kaplansky for `K(y)`, which follows from the generalized stability theorem (Level 4 of the Lean plan).
* The hypotheses of the tie theorem itself: `TieObstruction` (Steps 5 and 6, A9.5 and A9.9), the henselian valuation ring, the residue section `ι` and the algebraically closed residue field.
* The value group has rank one (`MulArchimedean`).

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The proof of T1, Corollary A2.12.1 and A9.10, Step 1, and the audit of A9.10, repair R4.
* The handbook, Volume 9, Chapter 4, Lemma 4.9.1 (the same transfer for a purely inseparable base change) and Theorem 4.4.2.
-/

open Finset Polynomial IntermediateField

open scoped NNReal

namespace Singularity

section Rational

variable {K G Fn : Type*} [Field K] [CommGroupWithZero G] [FunLike Fn K G]
  [MonoidWithZeroHomClass Fn K G] (g : Fn)

/-- **A tie gives a rational endpoint.** If `g (bᵢ) x ^ i = g (bⱼ) x ^ j` with `i ≤ j`, `x ≠ 0` and `g (bⱼ) ≠ 0`, then `x ^ (j - i) = g (bᵢ / bⱼ)`. In additive notation, a tie `βᵢ + iδ = βⱼ + jδ` gives `(j - i) δ = βᵢ - βⱼ`. -/
theorem eq_pow_sub_of_tie {x : G} (hx : x ≠ 0) {i j : ℕ} (hij : i ≤ j) {bi bj : K}
    (hbj : g bj ≠ 0) (h : g bi * x ^ i = g bj * x ^ j) : g (bi / bj) = x ^ (j - i) := by
  rw [map_div₀, div_eq_iff hbj]
  apply mul_right_cancel₀ (pow_ne_zero i hx)
  rw [h, mul_comm (x ^ (j - i)), mul_assoc, ← pow_add, Nat.sub_add_cancel hij]

/-- **No tie without a rational endpoint** (Corollary A2.12.1 of the proof of T1). If no positive power of `x` is the image of an element, then two different indices never tie. -/
theorem no_tie_of_forall_pow_ne {x : G} (hx : ∀ n : ℕ, 0 < n → ∀ b : K, g b ≠ x ^ n) {i j : ℕ}
    (hij : i < j) (bi bj : K) (hbj : g bj ≠ 0) : g bi * x ^ i ≠ g bj * x ^ j := by
  intro h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx 1 one_pos 0 (by rw [map_zero, pow_one])
  exact hx (j - i) (Nat.sub_pos_of_lt hij) _ (eq_pow_sub_of_tie g hx0 hij.le hbj h)

omit [Field K] [MonoidWithZeroHomClass Fn K G] in
/-- **The least exponent.** If some positive power of `x` is the image of an element, then there is a least such exponent `d`. -/
theorem exists_least_pow {x : G} (h : ∃ n : ℕ, 0 < n ∧ ∃ b : K, g b = x ^ n) :
    ∃ d : ℕ, 0 < d ∧ (∃ c₀ : K, g c₀ = x ^ d) ∧ ∀ i : ℕ, 0 < i → i < d → ∀ b : K, g b ≠ x ^ i := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun i hi hid b hb => Nat.find_min h hid ⟨hi, b, hb⟩⟩

/-- **The least exponent divides each exponent.** Let `d > 0` be the least exponent with `x ^ d` the image of an element. If `x ^ n` is the image of an element, then `d ∣ n`. -/
theorem dvd_of_eq_pow {x : G} {d : ℕ} (hd : 0 < d)
    (hmin : ∀ i : ℕ, 0 < i → i < d → ∀ b : K, g b ≠ x ^ i) {c₀ : K} (hc₀ : g c₀ = x ^ d)
    {n : ℕ} {b : K} (hb : g b = x ^ n) : d ∣ n := by
  rcases Nat.lt_or_ge 1 d with h1 | h1
  · have hx : x ≠ 0 := fun hx => hmin 1 one_pos h1 0 (by rw [map_zero, hx, pow_one])
    refine Nat.dvd_of_mod_eq_zero (by_contra fun hr => hmin (n % d) (Nat.pos_of_ne_zero hr)
      (Nat.mod_lt n hd) (b / c₀ ^ (n / d)) ?_)
    rw [map_div₀, map_pow, hb, hc₀, div_eq_iff (pow_ne_zero _ (pow_ne_zero d hx)), ← pow_mul,
      ← pow_add, Nat.mod_add_div]
  · obtain rfl : d = 1 := by omega
    exact one_dvd n

/-- If `d ∣ p ^ r - 1` with `p` prime and `r ≠ 0`, then `d` is prime to `p`. -/
theorem coprime_of_dvd_pow_sub_one {p d r : ℕ} (hp : p.Prime) (hr : r ≠ 0) (hd : d ∣ p ^ r - 1) :
    Nat.Coprime d p := by
  refine Nat.Coprime.coprime_dvd_left hd ?_
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h2 := Nat.dvd_sub (dvd_pow_self p hr) h
  have h3 : p ^ r - (p ^ r - 1) = 1 := by
    have := pow_pos hp.pos r
    omega
  rw [h3] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

/-- **The tie case is tame** (A9.10, Step 1). Let `d > 0` be the least exponent with `x ^ d` the image of an element. A tie `g (b₁) x = g (b_J) x ^ J` at the indices `1` and `J = p ^ r` with `r ≠ 0` gives `d ∣ J - 1`, so `d` is prime to `p`. -/
theorem dvd_sub_one_and_coprime_of_tie {x : G} {d : ℕ} (hd : 0 < d)
    (hmin : ∀ i : ℕ, 0 < i → i < d → ∀ b : K, g b ≠ x ^ i) {c₀ : K} (hc₀ : g c₀ = x ^ d)
    {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) {b₁ bJ : K} (hbJ : g bJ ≠ 0)
    (h : g b₁ * x = g bJ * x ^ (p ^ r)) : d ∣ p ^ r - 1 ∧ Nat.Coprime d p := by
  rcases Nat.lt_or_ge 1 d with h1 | h1
  · have hx : x ≠ 0 := fun hx => hmin 1 one_pos h1 0 (by rw [map_zero, hx, pow_one])
    have hdvd := dvd_of_eq_pow g hd hmin hc₀ (eq_pow_sub_of_tie g hx
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero r hp.ne_zero)) hbJ (by rwa [pow_one]))
    exact ⟨hdvd, coprime_of_dvd_pow_sub_one hp hr hdvd⟩
  · obtain rfl : d = 1 := by omega
    exact ⟨one_dvd _, Nat.coprime_one_left p⟩

/-- **The prime-to-`p` descent of a value.** If `x ^ p` and `x ^ d` are images of elements and `p` and `d` are coprime, then `x` is the image of an element. -/
theorem exists_eq_of_pow_eq_of_coprime {x : G} {p d : ℕ} (hpd : Nat.Coprime p d) {b₁ b₂ : K}
    (h1 : x ^ p = g b₁) (h2 : x ^ d = g b₂) : ∃ b : K, x = g b := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [map_zero, hx]⟩
  refine ⟨b₁ ^ Nat.gcdA p d * b₂ ^ Nat.gcdB p d, ?_⟩
  have hgcd : (1 : ℤ) = p * Nat.gcdA p d + d * Nat.gcdB p d := by
    have := Nat.gcd_eq_gcd_ab p d
    rwa [hpd.gcd_eq_one, Nat.cast_one] at this
  rw [map_mul, map_zpow₀, map_zpow₀, ← h1, ← h2, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add₀ hx, ← hgcd, zpow_one]

end Rational

section Kummer

variable {M L : Type*} [Field M] [Field L] [Algebra M L]

/-- **The elements of `M(y)`.** If `y ^ d = c₀ ∈ M` with `d > 0`, then each element of `M(y)` is `∑_{i < d} a_i y ^ i` with `a_i ∈ M`. -/
theorem exists_sum_smul_pow_eq_of_mem_adjoin {y : L} {d : ℕ} (hd : 0 < d) {c₀ : M}
    (hy : y ^ d = algebraMap M L c₀) {z : L} (hz : z ∈ M⟮y⟯) :
    ∃ a : Fin d → M, ∑ i, a i • y ^ (i : ℕ) = z := by
  have hmon : (X ^ d - C c₀ : M[X]).Monic := monic_X_pow_sub_C c₀ hd.ne'
  have hroot : aeval y (X ^ d - C c₀ : M[X]) = 0 := by simp [hy]
  have hint : IsIntegral M y := ⟨_, hmon, by rwa [← aeval_def]⟩
  have hz' : z ∈ Algebra.adjoin M {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨g, rfl⟩ := hz'
  have hq1 : (X ^ d - C c₀ : M[X]) ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    omega
  have hdeg : (g %ₘ (X ^ d - C c₀)).natDegree < d := by
    have := natDegree_modByMonic_lt g hmon hq1
    rwa [natDegree_X_pow_sub_C] at this
  refine ⟨fun i => (g %ₘ (X ^ d - C c₀)).coeff i, ?_⟩
  calc ∑ i : Fin d, (g %ₘ (X ^ d - C c₀)).coeff i • y ^ (i : ℕ)
      = ∑ i ∈ range d, (g %ₘ (X ^ d - C c₀)).coeff i • y ^ i :=
        Fin.sum_univ_eq_sum_range (fun i => (g %ₘ (X ^ d - C c₀)).coeff i • y ^ i) d
    _ = aeval y (g %ₘ (X ^ d - C c₀)) := (aeval_eq_sum_range' hdeg y).symm
    _ = aeval y g := aeval_modByMonic_eq_self_of_root hroot

/-- **The term of degree `0`.** Let `b' i = 0` for `i = 0` and `b' i = b i` otherwise. Then `∑ b_i y ^ i = b_0 + ∑ b'_i y ^ i`. -/
theorem sum_smul_pow_eq_add {d : ℕ} (hd : 0 < d) (b b' : Fin d → M)
    (hb' : ∀ i : Fin d, b' i = if (i : ℕ) = 0 then 0 else b i) (y : L) :
    ∑ i, b i • y ^ (i : ℕ) = algebraMap M L (b ⟨0, hd⟩) + ∑ i, b' i • y ^ (i : ℕ) := by
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨0, hd⟩]
  · rw [hb']
    simp [Algebra.smul_def]
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [hb']
    simp only [this, ↓reduceIte, sub_self]
  · exact fun h => absurd (mem_univ _) h

end Kummer

section T1

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

/-- **The case `E ∉ ℚ ⊗ Γ`.** If no positive power of the real number `E` is the image of a value of `K`, then no element `z` whose value has a positive power in the value group of `K` has the real value `E`. The value group of a finite extension of `K` is of this kind, so no finite extension of `K` makes `E` the image of a value. -/
theorem realEndpoint_ne_of_forall_pow_ne {φ : W.ValueGroup →*₀ ℝ≥0} {E : ℝ≥0}
    (hE : ∀ n : ℕ, 0 < n → ∀ b : K, φ (W.valuation (algebraMap K L b)) ≠ E ^ n) {z : L}
    (hz : ∃ n : ℕ, 0 < n ∧ ∃ b : K, W.valuation z ^ n = W.valuation (algebraMap K L b)) :
    φ (W.valuation z) ≠ E := by
  obtain ⟨n, hn, b, hb⟩ := hz
  intro h
  exact hE n hn b (by rw [← hb, map_pow, h])

/-- **The real endpoint gives the greatest lower bound.** If `φ g` is the real endpoint of a nonempty set `S`, then `g` is the greatest lower bound of `S`. -/
theorem isGLB_of_eq_realEndpoint {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {φ : Γ₀ →*₀ ℝ≥0} (hφ : StrictMono φ) {S : Set Γ₀} (hS : S.Nonempty) {g : Γ₀}
    (hg : φ g = realEndpoint φ S) : IsGLB S g := by
  refine ⟨fun s hs => hφ.le_iff_le.mp (hg ▸ realEndpoint_le hs), fun h hh => ?_⟩
  by_contra hlt
  have hlt : g < h := not_le.mp hlt
  have : φ h ≤ realEndpoint φ S := le_realEndpoint hS fun s hs => hφ.monotone (hh hs)
  exact (not_le.mpr (hφ hlt)) (hg ▸ this)

variable {F : IntermediateField K L}
  (hF : ImmediateOver (W.valuation.comap (algebraMap K L)) (W.valuation.comap (algebraMap F L)))

include hF in
/-- **The grading over `F`.** If `w y ^ i` is not a value of `K` for `0 < i < d`, then it is not a value of the immediate extension `F` either. -/
theorem valuation_pow_ne_of_immediateOver {y : L} (hy0 : y ≠ 0) {d : ℕ}
    (hn : ∀ i : ℕ, 0 < i → i < d → ∀ b : K, W.valuation y ^ i ≠ W.valuation (algebraMap K L b)) :
    ∀ i : ℕ, 0 < i → i < d → ∀ c : F, W.valuation y ^ i ≠ W.valuation (algebraMap F L c) := by
  intro i hi hid c h
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero] at h
    exact pow_ne_zero i ((Valuation.ne_zero_iff _).mpr hy0) h
  · obtain ⟨b, hb⟩ := hF.exists_valuation_eq c hc
    rw [Valuation.comap_apply, Valuation.comap_apply] at hb
    exact hn i hi hid b (h.trans hb)

variable {t : L} (ht : t ∈ F) {y : L} (hy0 : y ≠ 0) {d : ℕ} (hd : 0 < d) {c₀ : K}
  (hy : y ^ d = algebraMap K L c₀)
  (hn : ∀ i : ℕ, 0 < i → i < d → ∀ b : K, W.valuation y ^ i ≠ W.valuation (algebraMap K L b))
include hF ht hy0 hd hy hn

/-- **No better approximation over `K(y)`** (A9.10, Step 1, repair R4 of the audit). For each `z ∈ K(y)` there is `a ∈ K` with `w (t - a) ≤ w (t - z)`. In additive notation, `Δ_{K(y)}(t) = Δ_K(t)`. -/
theorem exists_valuation_sub_le_of_mem_adjoin {z : L} (hz : z ∈ K⟮y⟯) :
    ∃ a : K, W.valuation (t - algebraMap K L a) ≤ W.valuation (t - z) := by
  obtain ⟨a, rfl⟩ := exists_sum_smul_pow_eq_of_mem_adjoin hd hy hz
  refine ⟨a ⟨0, hd⟩, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin d → F,
      ∀ i, b i = (if (i : ℕ) = 0 then ⟨t, ht⟩ else 0) - algebraMap K F (a i) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∑ i, b i • y ^ (i : ℕ) = t - ∑ i, a i • y ^ (i : ℕ) := by
    simp only [hb, sub_smul, Finset.sum_sub_distrib, algebraMap_smul]
    congr 1
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [Algebra.smul_def]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · exact fun h => absurd (mem_univ _) h
  have hb0 : algebraMap F L (b ⟨0, hd⟩) = t - algebraMap K L (a ⟨0, hd⟩) := by
    rw [hb]
    simp only [↓reduceIte]
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [← hsum, valuation_sum_smul_pow_eq_sup' hy0 (valuation_pow_ne_of_immediateOver hF hy0 hn)
    ⟨⟨0, hd⟩, mem_univ _⟩ b]
  refine le_trans ?_ (Finset.le_sup' _ (mem_univ ⟨0, hd⟩))
  rw [hb0]
  simp

/-- **The lower bounds over `K(y)` and over `K` are the same.** -/
theorem lowerBounds_range_adjoin_eq :
    lowerBounds (Set.range fun a : K⟮y⟯ => W.valuation (t - algebraMap K⟮y⟯ L a)) =
      lowerBounds (Set.range fun a : K => W.valuation (t - algebraMap K L a)) := by
  ext g
  simp only [mem_lowerBounds, Set.forall_mem_range]
  constructor
  · intro h a
    have := h (algebraMap K K⟮y⟯ a)
    rwa [← IsScalarTower.algebraMap_apply] at this
  · intro h z
    obtain ⟨a, ha⟩ := exists_valuation_sub_le_of_mem_adjoin hF ht hy0 hd hy hn z.2
    exact (h a).trans ha

/-- **The endpoint over `K(y)` is the endpoint over `K`, in the form `IsGLB`.** A value is the greatest lower bound of the values `w (t - a)` with `a ∈ K(y)` if and only if it is the greatest lower bound of the values with `a ∈ K`. -/
theorem isGLB_range_adjoin_iff (g : W.ValueGroup) :
    IsGLB (Set.range fun a : K⟮y⟯ => W.valuation (t - algebraMap K⟮y⟯ L a)) g ↔
      IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K L a)) g := by
  rw [IsGLB, IsGLB, lowerBounds_range_adjoin_eq hF ht hy0 hd hy hn]

/-- **The endpoint over `K(y)` is the endpoint over `K`, in the real form.** -/
theorem realEndpoint_range_adjoin {φ : W.ValueGroup →*₀ ℝ≥0} (hφ : Monotone φ) :
    realEndpoint φ (Set.range fun a : K⟮y⟯ => W.valuation (t - algebraMap K⟮y⟯ L a)) =
      realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K L a)) := by
  apply le_antisymm
  · refine le_realEndpoint (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    refine realEndpoint_le ⟨algebraMap K K⟮y⟯ a, ?_⟩
    show W.valuation (t - algebraMap K⟮y⟯ L (algebraMap K K⟮y⟯ a)) = _
    rw [← IsScalarTower.algebraMap_apply]
  · refine le_realEndpoint (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha⟩ := exists_valuation_sub_le_of_mem_adjoin hF ht hy0 hd hy hn z.2
    exact le_trans (realEndpoint_le ⟨a, rfl⟩) (hφ ha)

/-- **`t` is not in `K(y)`.** -/
theorem not_mem_range_adjoin (htK : t ∉ Set.range (algebraMap K L)) :
    t ∉ Set.range (algebraMap K⟮y⟯ L) := by
  rintro ⟨z, hz⟩
  obtain ⟨a, ha⟩ := exists_valuation_sub_le_of_mem_adjoin hF ht hy0 hd hy hn z.2
  have h0 : t - (z : L) = 0 := sub_eq_zero.mpr hz.symm
  rw [h0, map_zero] at ha
  have ha0 := (Valuation.zero_iff _).mp (le_antisymm ha zero_le)
  exact htK ⟨a, (sub_eq_zero.mp ha0).symm⟩

omit hF ht in
/-- **The values of `K(y)`.** For each `z ∈ K(y)`, the value `w (z) ^ d` is a value of `K`. -/
theorem exists_valuation_pow_eq_of_mem_adjoin_tame {z : L} (hz : z ∈ K⟮y⟯) :
    ∃ b : K, W.valuation z ^ d = W.valuation (algebraMap K L b) := by
  obtain ⟨a, rfl⟩ := exists_sum_smul_pow_eq_of_mem_adjoin hd hy hz
  have hs : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
  rw [valuation_sum_smul_pow_eq_sup' hy0 hn hs a]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hs
    fun i => W.valuation (algebraMap K L (a i)) * W.valuation y ^ (i : ℕ)
  refine ⟨a k ^ d * c₀ ^ (k : ℕ), ?_⟩
  have h : W.valuation (algebraMap K L (a k ^ d * c₀ ^ (k : ℕ))) =
      W.valuation (algebraMap K L (a k)) ^ d * (W.valuation y ^ d) ^ (k : ℕ) := by
    rw [map_mul, map_pow, map_pow, ← hy, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow]
  rw [hk, h, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k : ℕ) d]

omit ht in
/-- **The immediate extension over `K(y)`** (A9.10, Step 1). If `L = F(y)`, then `L` is an immediate extension of `K(y)`. -/
theorem immediateOver_adjoin (hFy : IntermediateField.adjoin F {y} = ⊤) :
    ImmediateOver (W.valuation.comap (algebraMap K⟮y⟯ L)) W.valuation where
  valuation_algebraMap _ := rfl
  exists_valuation_eq z hz := by
    have hyF : y ^ d = algebraMap F L (algebraMap K F c₀) := by
      rw [hy, IsScalarTower.algebraMap_apply K F L]
    have hzF : z ∈ IntermediateField.adjoin F {y} := hFy ▸ IntermediateField.mem_top
    obtain ⟨b, rfl⟩ := exists_sum_smul_pow_eq_of_mem_adjoin hd hyF hzF
    have hs : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
    have hz' := (Valuation.ne_zero_iff W.valuation).mpr hz
    rw [valuation_sum_smul_pow_eq_sup' hy0 (valuation_pow_ne_of_immediateOver hF hy0 hn) hs b]
      at hz' ⊢
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hs
      fun i => W.valuation (algebraMap F L (b i)) * W.valuation y ^ (i : ℕ)
    rw [hk] at hz' ⊢
    have hbk : b k ≠ 0 := by
      rintro h
      rw [h, map_zero, map_zero, zero_mul] at hz'
      exact hz' rfl
    obtain ⟨a, ha⟩ := hF.exists_valuation_eq (b k) hbk
    rw [Valuation.comap_apply, Valuation.comap_apply] at ha
    refine ⟨algebraMap K K⟮y⟯ a * AdjoinSimple.gen K y ^ (k : ℕ), ?_⟩
    rw [Valuation.comap_apply, map_mul, map_pow, ← IsScalarTower.algebraMap_apply,
      AdjoinSimple.algebraMap_gen, Valuation.map_mul, Valuation.map_pow, ha]
  exists_valuation_sub_lt_one z hz := by
    have hyF : y ^ d = algebraMap F L (algebraMap K F c₀) := by
      rw [hy, IsScalarTower.algebraMap_apply K F L]
    have hzF : z ∈ IntermediateField.adjoin F {y} := hFy ▸ IntermediateField.mem_top
    obtain ⟨b, rfl⟩ := exists_sum_smul_pow_eq_of_mem_adjoin hd hyF hzF
    have hnF := valuation_pow_ne_of_immediateOver hF hy0 hn
    have hs : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
    have hle : ∀ i : Fin d, W.valuation (algebraMap F L (b i)) * W.valuation y ^ (i : ℕ) ≤ 1 := by
      intro i
      rw [← hz, valuation_sum_smul_pow_eq_sup' hy0 hnF hs b]
      exact Finset.le_sup' (fun i => W.valuation (algebraMap F L (b i)) * W.valuation y ^ (i : ℕ))
        (mem_univ i)
    have hlt : ∀ i : Fin d, (i : ℕ) ≠ 0 →
        W.valuation (algebraMap F L (b i)) * W.valuation y ^ (i : ℕ) < 1 := by
      intro i hi
      refine lt_of_le_of_ne (hle i) fun h => ?_
      have hbi : b i ≠ 0 := by
        rintro hb
        rw [hb, map_zero, map_zero, zero_mul] at h
        exact zero_ne_one h
      obtain ⟨a, ha⟩ := hF.exists_valuation_eq (b i) hbi
      rw [Valuation.comap_apply, Valuation.comap_apply] at ha
      apply hn i (Nat.pos_of_ne_zero hi) i.2 a⁻¹
      rw [map_inv₀, map_inv₀, ← ha]
      exact eq_inv_of_mul_eq_one_right h
    obtain ⟨b', hb'⟩ : ∃ b' : Fin d → F, ∀ i, b' i = if (i : ℕ) = 0 then 0 else b i :=
      ⟨_, fun _ => rfl⟩
    have hsplit := sum_smul_pow_eq_add hd b b' hb' y
    have h' : W.valuation (∑ i, b' i • y ^ (i : ℕ)) < 1 := by
      rw [valuation_sum_smul_pow_eq_sup' hy0 hnF hs b', Finset.sup'_lt_iff]
      intro i _
      by_cases hi : (i : ℕ) = 0
      · rw [hb']
        simp only [hi, ↓reduceIte, map_zero, zero_mul]
        exact zero_lt_one
      · rw [hb']
        simp only [hi, ↓reduceIte]
        exact hlt i hi
    have hlt' : W.valuation (∑ i, b' i • y ^ (i : ℕ)) <
        W.valuation (∑ i, b i • y ^ (i : ℕ)) := by
      rw [hz]
      exact h'
    have h0 : (W.valuation.comap (algebraMap F L)) (b ⟨0, hd⟩) = 1 := by
      have hA : algebraMap F L (b ⟨0, hd⟩) =
          (∑ i, b i • y ^ (i : ℕ)) - ∑ i, b' i • y ^ (i : ℕ) := by
        rw [hsplit, add_sub_cancel_right]
      rw [Valuation.comap_apply, hA, Valuation.map_sub_eq_of_lt_left _ hlt', hz]
    obtain ⟨a, ha⟩ := hF.exists_valuation_sub_lt_one _ h0
    rw [Valuation.comap_apply, map_sub, ← IsScalarTower.algebraMap_apply] at ha
    refine ⟨algebraMap K K⟮y⟯ a, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, hsplit,
      show ∀ A T c : L, A + T - c = (A - c) + T from fun _ _ _ => by ring]
    exact Valuation.map_add_lt _ ha h'

end T1

section Endpoint

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}
  {F : IntermediateField K L}
  (hF : ImmediateOver (W.valuation.comap (algebraMap K L)) (W.valuation.comap (algebraMap F L)))
  {t : L} (ht : t ∈ F) {φ : W.ValueGroup →*₀ ℝ≥0} (hφ : StrictMono φ) {E : ℝ≥0}
  (hE : realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K L a)) = E)
  (hE0 : E ≠ 0)

/-- The value of a Kummer root. If `y ^ d = c₀` with `d ≠ 0` and `φ (w c₀) = E ^ d`, then `φ (w y) = E`. -/
theorem map_valuation_eq_of_pow_eq {y : L} {d : ℕ} (hd : 0 < d) {c₀ : K}
    (hy : y ^ d = algebraMap K L c₀) (hc₀ : φ (W.valuation (algebraMap K L c₀)) = E ^ d) :
    φ (W.valuation y) = E := by
  rw [← pow_left_inj₀ zero_le zero_le hd.ne', ← map_pow, ← map_pow, hy, hc₀]

include hF ht hφ hE hE0

/-- **The element `Λ`** (A9.10, Step 1). Let `E ≠ 0` be the real endpoint over `K`. Let `d > 0` be the least exponent such that `E ^ d` is the image of a value of `K`, let `φ (w c₀) = E ^ d`, and let `y ^ d = c₀`. Then `y ≠ 0`, `φ (w y) = E`, the value `w y` is the greatest lower bound of the values `w (t - a)` with `a ∈ K(y)`, and the real endpoint over `K(y)` is `E`. So `Λ = y ∈ K(y)` satisfies the hypothesis `IsGLB` of `Singularity.Valuation.T1TieLink` over `K(y)`. -/
theorem isGLB_adjoin_kummerRoot {y : L} {d : ℕ} (hd : 0 < d) {c₀ : K}
    (hy : y ^ d = algebraMap K L c₀) (hc₀ : φ (W.valuation (algebraMap K L c₀)) = E ^ d)
    (hmin : ∀ i : ℕ, 0 < i → i < d → ∀ b : K, φ (W.valuation (algebraMap K L b)) ≠ E ^ i) :
    y ≠ 0 ∧ φ (W.valuation y) = E ∧
      IsGLB (Set.range fun a : K⟮y⟯ => W.valuation (t - algebraMap K⟮y⟯ L a)) (W.valuation y) ∧
      realEndpoint φ (Set.range fun a : K⟮y⟯ => W.valuation (t - algebraMap K⟮y⟯ L a)) = E := by
  have hyE := map_valuation_eq_of_pow_eq hd hy hc₀
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hyE
    exact hE0 hyE.symm
  have hn : ∀ i : ℕ, 0 < i → i < d → ∀ b : K,
      W.valuation y ^ i ≠ W.valuation (algebraMap K L b) :=
    fun i hi hid b h => hmin i hi hid b (by rw [← h, map_pow, hyE])
  refine ⟨hy0, hyE, (isGLB_range_adjoin_iff hF ht hy0 hd hy hn _).mpr
    (isGLB_of_eq_realEndpoint hφ (Set.range_nonempty _) (hyE.trans hE.symm)), ?_⟩
  rw [realEndpoint_range_adjoin hF ht hy0 hd hy hn hφ.monotone, hE]

/-- **`Λ` exists if `E ∈ φ (ℚ ⊗ Γ)`** (A9.10, Step 1). Let `E ≠ 0` be the real endpoint over `K`, and let some `E ^ n` with `n > 0` be the image of a value of `K`. Let `L` contain the roots of the polynomials `X ^ d - c` with `c ∈ K`. Then there are `d > 0`, `c₀ ∈ K` and `y` with `y ^ d = c₀` such that `w y` is the greatest lower bound of the values `w (t - a)` with `a ∈ K(y)`. Also `d` divides each `n` with `E ^ n` the image of a value of `K`. -/
theorem exists_kummerRoot_isGLB (hQ : ∃ n : ℕ, 0 < n ∧ ∃ b : K, φ (W.valuation (algebraMap K L b)) = E ^ n)
    (hroot : ∀ (n : ℕ) (c : K), ∃ y : L, y ^ n = algebraMap K L c) :
    ∃ d : ℕ, 0 < d ∧ ∃ c₀ : K, ∃ y : L, y ^ d = algebraMap K L c₀ ∧ y ≠ 0 ∧
      IsGLB (Set.range fun a : K⟮y⟯ => W.valuation (t - algebraMap K⟮y⟯ L a)) (W.valuation y) ∧
      realEndpoint φ (Set.range fun a : K⟮y⟯ => W.valuation (t - algebraMap K⟮y⟯ L a)) = E ∧
      ∀ n : ℕ, ∀ b : K, φ (W.valuation (algebraMap K L b)) = E ^ n → d ∣ n := by
  let g : K →*₀ ℝ≥0 := φ.comp (W.valuation.comap (algebraMap K L)).toMonoidWithZeroHom
  obtain ⟨d, hd, ⟨c₀, hc₀⟩, hmin⟩ := exists_least_pow g hQ
  obtain ⟨y, hy⟩ := hroot d c₀
  obtain ⟨hy0, -, hglb, hend⟩ := isGLB_adjoin_kummerRoot hF ht hφ hE hE0 hd hy hc₀ hmin
  exact ⟨d, hd, c₀, y, hy, hy0, hglb, hend, fun n b hb => dvd_of_eq_pow g hd hmin hc₀ hb⟩

end Endpoint

section Corollary

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

/-- **The tie theorem after the tame base change** (A9.10, Steps 1 to 4). Let `F` be an immediate extension of `K` that contains `t ∉ K`, let the value group have rank one, and let `E ≠ 0` be the real endpoint of the values `w (t - a)` with `a ∈ K`. Let `d > 0` be the least exponent such that `E ^ d` is the image of a value of `K`, let `φ (w c₀) = E ^ d`, let `y ^ d = c₀`, and let `L = F(y)`. Let `f ∈ K[X]` have a tie at `1` and at `J > 1` in real form over `K`: `φ (β_j) E ^ j ≤ φ (β_1) E` for each `j` and `φ (β_J) E ^ J = φ (β_1) E`. Let Kaplansky's theorem hold over `K(y)` (`Singularity.PseudoCauchyTranscendental`), and let `TieObstruction` hold over `K(y)` with `m = f_1(t) y`. Then `β_J = w (b) ^ p` for some `b ∈ K`. In additive notation, `β_J ∈ pΓ_K`. -/
theorem tie_value_mem_pGroup_of_tameBaseChange [MulArchimedean W.ValueGroup] {k : Type*}
    [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP k p]
    [HenselianLocalRing W] {F : IntermediateField K L}
    (hF : ImmediateOver (W.valuation.comap (algebraMap K L)) (W.valuation.comap (algebraMap F L)))
    {t : L} (ht : t ∈ F) (htK : t ∉ Set.range (algebraMap K L))
    {φ : W.ValueGroup →*₀ ℝ≥0} (hφ : StrictMono φ) {E : ℝ≥0}
    (hE : realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K L a)) = E)
    (hE0 : E ≠ 0) {y : L} {d : ℕ} (hd : 0 < d) {c₀ : K} (hy : y ^ d = algebraMap K L c₀)
    (hc₀ : φ (W.valuation (algebraMap K L c₀)) = E ^ d)
    (hmin : ∀ i : ℕ, 0 < i → i < d → ∀ b : K, φ (W.valuation (algebraMap K L b)) ≠ E ^ i)
    (hFy : IntermediateField.adjoin F {y} = ⊤)
    (hK' : PseudoCauchyTranscendental (W.valuation.comap (algebraMap K⟮y⟯ L))) (f : K[X])
    (hμ : ∀ j ∈ Icc 1 f.natDegree, φ (W.valuation (aeval t (hasseDeriv j f))) * E ^ j ≤
      φ (W.valuation (aeval t (hasseDeriv 1 f))) * E)
    {J : ℕ} (hJ1 : 1 < J) (hJd : J ≤ f.natDegree)
    (hJ : φ (W.valuation (aeval t (hasseDeriv J f))) * E ^ J =
      φ (W.valuation (aeval t (hasseDeriv 1 f))) * E)
    (ι : k →+* L) (hι : ∀ e : k, e ≠ 0 → W.valuation (ι e) = 1)
    (hres : ∀ x : L, W.valuation x ≤ 1 → ∃ e : k, W.valuation (x - ι e) < 1)
    (hobs : TieObstruction W.valuation ι p (f.map (algebraMap K L)) t
      (aeval t (hasseDeriv 1 f) * y) (K⟮y⟯ : Set L)) :
    ∃ b : K, W.valuation (aeval t (hasseDeriv J f)) = W.valuation (algebraMap K L b) ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨hy0, hyE, hglb, -⟩ := isGLB_adjoin_kummerRoot hF ht hφ hE hE0 hd hy hc₀ hmin
  have hn : ∀ i : ℕ, 0 < i → i < d → ∀ b : K,
      W.valuation y ^ i ≠ W.valuation (algebraMap K L b) :=
    fun i hi hid b h => hmin i hi hid b (by rw [← h, map_pow, hyE])
  -- the values `β_j` are values of `K`, since `F` is immediate over `K`
  have hval : ∀ g : K[X], ∃ b : K, W.valuation (aeval t g) = W.valuation (algebraMap K L b) := by
    intro g
    have hg : aeval t g = algebraMap F L (aeval (⟨t, ht⟩ : F) g) := by
      rw [← aeval_algebraMap_apply]
      rfl
    by_cases h0 : aeval (⟨t, ht⟩ : F) g = 0
    · exact ⟨0, by simp only [hg, h0, map_zero]⟩
    · obtain ⟨b, hb⟩ := hF.exists_valuation_eq _ h0
      rw [Valuation.comap_apply, Valuation.comap_apply] at hb
      exact ⟨b, by rw [hg, hb]⟩
  by_cases hβJ : W.valuation (aeval t (hasseDeriv J f)) = 0
  · exact ⟨0, by rw [hβJ, map_zero, map_zero, zero_pow hp.ne_zero]⟩
  obtain ⟨bJ, hbJ⟩ := hval (hasseDeriv J f)
  obtain ⟨b₁, hb₁⟩ := hval (hasseDeriv 1 f)
  -- the tie in the value group, with `Λ = y` and `m = f_1(t) y`
  set m : L := aeval t (hasseDeriv 1 f) * y
  have hm : W.valuation m = W.valuation (aeval t (hasseDeriv 1 f)) * W.valuation y :=
    map_mul _ _ _
  have hreal : ∀ (β : L) (j : ℕ),
      φ (W.valuation β * W.valuation y ^ j) = φ (W.valuation β) * E ^ j :=
    fun β j => by rw [map_mul, map_pow, hyE]
  have hμ' : ∀ j ∈ Icc 1 f.natDegree,
      W.valuation (aeval t (hasseDeriv j f)) * W.valuation y ^ j ≤ W.valuation m := by
    intro j hj
    rw [hm]
    apply hφ.le_iff_le.mp
    rw [hreal, map_mul, hyE]
    exact hμ j hj
  have hJ' : W.valuation (aeval t (hasseDeriv J f)) * W.valuation y ^ J = W.valuation m := by
    rw [hm]
    apply hφ.injective
    rw [hreal, map_mul, hyE]
    exact hJ
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hJ'
    exact mul_ne_zero hβJ (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hy0)) hJ'
  -- the base change to `K(y)`
  have hImm := immediateOver_adjoin hF hy0 hd hy hn hFy
  have htK' := not_mem_range_adjoin hF ht hy0 hd hy hn htK
  have : CharP K⟮y⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮y⟯).injective p
  obtain ⟨c, hc, -⟩ := hImm.exists_isTranscendentalPseudoLimit htK' hK'
  have hD : ∀ j, aeval t (hasseDeriv j (f.map (algebraMap K K⟮y⟯))) =
      aeval t (hasseDeriv j f) := fun j => by rw [hasseDeriv_map, aeval_map_algebraMap]
  have hdeg : (f.map (algebraMap K K⟮y⟯)).natDegree = f.natDegree := natDegree_map _
  have hL : ∀ a : K⟮y⟯, W.valuation y ≤ W.valuation (t - algebraMap K⟮y⟯ L a) :=
    fun a => hglb.1 ⟨a, rfl⟩
  have hμ'' : ∀ j ∈ Icc 1 (f.map (algebraMap K K⟮y⟯)).natDegree,
      W.valuation (aeval t (hasseDeriv j (f.map (algebraMap K K⟮y⟯)))) * W.valuation y ^ j ≤
        W.valuation m := fun j hj => by
    rw [hD]
    rw [hdeg] at hj
    exact hμ' j hj
  have h1'' : W.valuation (aeval t (hasseDeriv 1 (f.map (algebraMap K K⟮y⟯)))) *
      W.valuation y = W.valuation m := by
    rw [hD, hm]
  have hJ'' : W.valuation (aeval t (hasseDeriv J (f.map (algebraMap K K⟮y⟯)))) *
      W.valuation y ^ J = W.valuation m := by
    rw [hD]
    exact hJ'
  have hJd' : J ≤ (f.map (algebraMap K K⟮y⟯)).natDegree := by
    rw [hdeg]
    exact hJd
  -- `J` is a power of `p`, so `d` is prime to `p`
  obtain ⟨r, hr⟩ := hc.tie_index_eq_pow hp (f.map (algebraMap K K⟮y⟯)) hy0 hm0 hL
    (fun j hj => (valuation_tieCoeff_map_le_one_iff _ y hm0 j).mpr (hμ'' j hj)) J
    (mem_Icc.mpr ⟨hJ1.le, hJd'⟩) ((valuation_tieCoeff_map_eq_one_iff _ y hm0 J).mpr hJ'')
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hr
    omega
  have htie : (W.valuation.comap (algebraMap K L)) b₁ * W.valuation y =
      (W.valuation.comap (algebraMap K L)) bJ * W.valuation y ^ (p ^ r) := by
    rw [Valuation.comap_apply, Valuation.comap_apply, ← hb₁, ← hbJ, ← hr, hJ', hm]
  have hbJ0 : (W.valuation.comap (algebraMap K L)) bJ ≠ 0 := by
    rw [Valuation.comap_apply, ← hbJ]
    exact hβJ
  obtain ⟨-, hcop⟩ := dvd_sub_one_and_coprime_of_tie (W.valuation.comap (algebraMap K L))
    (x := W.valuation y) hd
    (fun i hi hid b h => hn i hi hid b h.symm) (by rw [Valuation.comap_apply, ← hy, map_pow]) hp
    hr0 hbJ0 htie
  -- the tie theorem over `K(y)`
  obtain ⟨z, hz⟩ := hc.tie_value_mem_pGroup (k := k) (p := p) (f.map (algebraMap K K⟮y⟯)) hy0
    hglb hμ'' h1'' hJ1 hJd' hJ'' ι hι hres (S := (K⟮y⟯ : Set L)) (fun n => (c n).2)
    (by rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq])
  rw [hD] at hz
  -- the prime-to-`p` descent from `K(y)` to `K`
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.ne_zero] at hz
    exact hβJ hz
  obtain ⟨z', hz'⟩ := hImm.exists_valuation_eq z hz0
  have hz'' : W.valuation z = W.valuation (z' : L) := hz'
  obtain ⟨b₂, hb₂⟩ := exists_valuation_pow_eq_of_mem_adjoin_tame hy0 hd hy hn z'.2
  obtain ⟨b, hb⟩ := exists_eq_of_pow_eq_of_coprime (W.valuation.comap (algebraMap K L))
    hcop.symm (x := W.valuation z) (b₁ := bJ) (b₂ := b₂)
    (by rw [Valuation.comap_apply, ← hbJ, hz]) (by rw [Valuation.comap_apply, hz'', hb₂])
  exact ⟨b, by rw [hz, hb, Valuation.comap_apply]⟩

end Corollary

end Singularity
