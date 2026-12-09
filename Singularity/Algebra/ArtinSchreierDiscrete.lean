/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.PrincipalIdealDomain
import Singularity.Algebra.ArtinSchreierGalois
import Singularity.Charts.RealExtension
import Singularity.Valuation.ArtinSchreierValue

/-!
# Artin-Schreier extensions of a discretely valued field

Let `p` be a prime and let `K` be a field of characteristic `p` with a discrete valuation `v`. This file proves Proposition 3.6.4 of Volume 10 of the handbook.

Valuations are written multiplicatively with values in `ℚᵐ⁰`, so the additive value `n` of the handbook is `exp (-n)` here. The valuation `v` is discrete: every nonzero value is `exp n` for an integer `n`, and a uniformizer `π` has `v π = exp (-1)`.

1. Part (a). Let `v a = exp m` with `m > 0` not divisible by `p`, so `a` has a pole of order `m` prime to `p`, and let `θ^p - θ = a` in a field `L`. Then `X^p - X - a` is irreducible and `[K(θ) : K] = p` (`irreducible_artinSchreierPoly_of_valuation`, `finrank_adjoin_artinSchreier_of_valuation`). The valuation `v` extends to a valuation `w` of `K(θ)` with values in `ℚᵐ⁰` (`exists_valuation_rat_extension`, for every algebraic extension). For every valuation `w` extending `v`, `w θ = exp (m / p)` (`valuation_artinSchreier_root`), every nonzero element of `K(θ)` has value `exp (n / p)` for an integer `n` (`exists_valuation_eq_of_mem_adjoin_artinSchreier`), some element of `K(θ)` has value `exp (-1 / p)` (`exists_valuation_eq_inv_of_adjoin_artinSchreier`), and every element of `K(θ)` of value at most `1` is congruent modulo the maximal ideal to an element of `K` of value at most `1` (`exists_valuation_sub_lt_one_of_mem_adjoin_artinSchreier`). So the value group of `K(θ)` is `(1/p)ℤ`, `e = p` and `f = 1`. The theorem `exists_valuation_adjoin_artinSchreier` collects these facts for the extension of `v` to `K(θ)` that exists.
2. Part (b). If the residue field of `v` is perfect, every `a ∈ K` is congruent modulo `℘(K)` to an element of value at most `1` or of value `exp m` with `m > 0` prime to `p` (`exists_artinSchreier_reduction`).

The proofs follow the handbook. A root `c ∈ K` of `X^p - X - a` would have `v c > 1` and `v a = v c ^ p`, whose exponent is divisible by `p`, so the polynomial is irreducible. The extension of `v` comes from the real extension of `Charts.exists_comap_eq_of_isAlgebraic`: each of its values has a power in the value group of `v`, so it is `e^q` with `q` rational. For the values in (a), write an element of `K(θ)` as `∑ c_j θ^j` with `j < p`. The nonzero terms have values `exp (n_j + j m / p)` with distinct classes modulo `ℤ`, so the value of the sum is the largest of them (`exists_valuation_sum_artinSchreier`). The handbook uses `θ^(-rj)` for the same argument; the powers `θ^j` give the same classes. For (b), one step replaces `a` by `a - ℘(c π^(-m'))` when `v a = exp (p m')`, which lowers the value (`exists_valuation_sub_artinSchreier_lt_of_perfect`), and induction on the value finishes the proof.
-/

open Polynomial IntermediateField Module WithZero

namespace Singularity

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

section Extension

open NNReal

/-- The homomorphism `Multiplicative ℚ → ℝ≥0` sending `q` to `e^q`. -/
noncomputable def expRatHom : Multiplicative ℚ →* ℝ≥0 where
  toFun q := ⟨Real.exp (Multiplicative.toAdd q : ℚ), (Real.exp_pos _).le⟩
  map_one' := NNReal.eq (by simp only [toAdd_one, Rat.cast_zero, Real.exp_zero]; rfl)
  map_mul' x y := NNReal.eq (by simp only [toAdd_mul, Rat.cast_add, Real.exp_add]; rfl)

/-- The extension of `expRatHom` to `ℚᵐ⁰` sends `exp q` to `e^q`. -/
theorem coe_lift_expRatHom_exp (q : ℚ) :
    ((WithZero.lift' expRatHom (exp q) : ℝ≥0) : ℝ) = Real.exp (q : ℝ) :=
  rfl

/-- The map `ℚᵐ⁰ → ℝ≥0` sending `exp q` to `e^q` and `0` to `0` is strictly monotone. -/
theorem strictMono_lift_expRatHom : StrictMono (WithZero.lift' expRatHom) := by
  intro x y hxy
  have hy : y ≠ 0 := (zero_le.trans_lt hxy).ne'
  rw [← exp_log hy]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, ← NNReal.coe_lt_coe, coe_lift_expRatHom_exp, NNReal.coe_zero]
    exact Real.exp_pos _
  · rw [← exp_log hx, ← exp_log hy, exp_lt_exp] at hxy
    rw [← exp_log hx, ← NNReal.coe_lt_coe, coe_lift_expRatHom_exp, coe_lift_expRatHom_exp,
      Real.exp_lt_exp]
    exact_mod_cast hxy

/-- The order embedding `ℚᵐ⁰ → ℝ≥0` sending `exp q` to `e^q`. -/
noncomputable def expRatEmbedding : ℚᵐ⁰ →*₀o ℝ≥0 :=
  { WithZero.lift' expRatHom with monotone' := strictMono_lift_expRatHom.monotone }

/-- The embedding `expRatEmbedding` is strictly monotone. -/
theorem strictMono_expRatEmbedding : StrictMono expRatEmbedding :=
  strictMono_lift_expRatHom

/-- A valuation whose values lie in the image of a strictly monotone homomorphism `g` comes from a valuation with values in the source of `g`. -/
theorem exists_valuation_comp_eq_of_strictMono {R Γ₀ Γ'₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ'₀] (g : Γ₀ →*₀o Γ'₀)
    (hg : StrictMono g) (w' : Valuation R Γ'₀) (h : ∀ x, w' x ∈ Set.range g) :
    ∃ w : Valuation R Γ₀, ∀ x, g (w x) = w' x := by
  choose f hf using h
  refine ⟨{ toFun := f
            map_zero' := hg.injective ?_
            map_one' := hg.injective ?_
            map_mul' := fun x y => hg.injective ?_
            map_add_le_max' := fun x y => hg.le_iff_le.mp ?_ }, hf⟩
  · rw [hf, map_zero, map_zero]
  · rw [hf, map_one, map_one]
  · rw [hf, map_mul w', map_mul g, hf, hf]
  · rw [hf, hg.monotone.map_max, hf, hf]
    exact w'.map_add x y

variable (L) in
/-- A valuation of `K` with values in `ℚᵐ⁰` extends to a valuation with values in `ℚᵐ⁰` of every algebraic extension `L` of `K`. The proof extends `v` to a real valuation (`Charts.exists_comap_eq_of_isAlgebraic`); each of its values has a power in the value group of `v` (`Charts.exists_pow_valuation_eq_of_isAlgebraic`), so it is `e^q` with `q` rational. -/
theorem exists_valuation_rat_extension (v : Valuation K ℚᵐ⁰) [Algebra.IsAlgebraic K L] :
    ∃ w : Valuation L ℚᵐ⁰, ∀ c : K, w (algebraMap K L c) = v c := by
  obtain ⟨w', hw'⟩ := Charts.exists_comap_eq_of_isAlgebraic (K := K) L (v.map expRatEmbedding)
  have hc : ∀ c : K, w' (algebraMap K L c) = expRatEmbedding (v c) := fun c => by
    rw [← Valuation.comap_apply, hw', Valuation.map_apply]
  have hrange : ∀ x : L, w' x ∈ Set.range expRatEmbedding := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by rw [map_zero, map_zero]⟩
    obtain ⟨n, hn, c, hc0, h⟩ := Charts.exists_pow_valuation_eq_of_isAlgebraic w'
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x) hx0
    have hvc : v c ≠ 0 := (Valuation.ne_zero_iff v).mpr hc0
    rw [map_pow, hc] at h
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨exp (log (v c) / n), (pow_left_inj₀ (by simp) (by simp) hn.ne').mp ?_⟩
    rw [h, ← map_pow, ← exp_nsmul, nsmul_eq_mul,
      show (n : ℚ) * (log (v c) / n) = log (v c) by field_simp, exp_log hvc]
  obtain ⟨w, hw⟩ := exists_valuation_comp_eq_of_strictMono expRatEmbedding
    strictMono_expRatEmbedding w' hrange
  exact ⟨w, fun c => strictMono_expRatEmbedding.injective (by rw [hw, hc])⟩

end Extension

section Ramification

omit [CharP K p] in
/-- If `θ^p - θ = a` and `v a = exp m` with `m > 0`, then `w θ = exp (m / p)` (Volume 10, proof of Proposition 3.6.4 (a) of the handbook). -/
theorem valuation_artinSchreier_root {v : Valuation K ℚᵐ⁰} {w : Valuation L ℚᵐ⁰}
    (hw : ∀ c : K, w (algebraMap K L c) = v c) {a : K} {m : ℤ} (hm : 0 < m)
    (hva : v a = exp (m : ℚ)) {θ : L} (hθ : θ ^ p - θ - algebraMap K L a = 0) :
    w θ = exp ((m : ℚ) / p) := by
  have h1 : θ ^ p - θ = algebraMap K L a := sub_eq_zero.mp hθ
  have hgt : 1 < w (θ ^ p - θ) := by
    rw [h1, hw, hva, one_lt_exp_iff]
    exact_mod_cast hm
  have hpow := valuation_pow_eq_of_one_lt_valuation_pow_sub_self w hp.out.two_le hgt
  rw [h1, hw, hva] at hpow
  have hne : w θ ≠ 0 := by
    intro h
    rw [h, zero_pow hp.out.ne_zero] at hpow
    exact exp_ne_zero hpow.symm
  rw [← exp_log hne, ← exp_nsmul, exp_inj, nsmul_eq_mul] at hpow
  rw [← exp_log hne, exp_inj, eq_div_iff (by exact_mod_cast hp.out.ne_zero)]
  linarith

omit [CharP K p] in
/-- The value of a term `c θ^j` with `c ≠ 0` is `exp (n + j m / p)` for an integer `n`. -/
theorem valuation_term_artinSchreier {v : Valuation K ℚᵐ⁰} {w : Valuation L ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) (hw : ∀ c : K, w (algebraMap K L c) = v c)
    {a : K} {m : ℤ} (hm : 0 < m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) {c : K} (hc : c ≠ 0) (j : ℕ) :
    ∃ n : ℤ, w (algebraMap K L c * θ ^ j) = exp ((n : ℚ) + j * ((m : ℚ) / p)) := by
  obtain ⟨n, hn⟩ := hv c hc
  refine ⟨n, ?_⟩
  rw [map_mul, hw, map_pow, valuation_artinSchreier_root p hw hm hva hθ, hn, ← exp_nsmul,
    ← exp_add, nsmul_eq_mul]

omit hp in
/-- If `x + j (m / p) = 0` for an integer `x` and `0 < j < p`, then `p` divides `m`. -/
theorem dvd_of_add_mul_div_eq (hp : p.Prime) {m n : ℤ} {j : ℕ} (hj0 : j ≠ 0) (hjp : j < p)
    (h : (n : ℚ) + j * ((m : ℚ) / p) = 0) : (p : ℤ) ∣ m := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (n : ℚ) * p + j * m = 0 := by
    rw [← div_mul_cancel₀ (m : ℚ) hp0, ← mul_assoc, ← add_mul, h, zero_mul]
  have h2 : (n * p + j * m : ℤ) = 0 := by exact_mod_cast h1
  have hdvd : (p : ℤ) ∣ (j : ℤ) * m := ⟨-n, by linear_combination h2⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h3 | h3
  · have h4 : p ∣ j := by exact_mod_cast h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h4) (not_le.mpr hjp)
  · exact h3

omit [CharP K p] in
/-- Two nonzero terms `c θ^j` and `c' θ^k` with `j, k < p` of equal value have `j = k` (Volume 10, proof of Proposition 3.6.4 (a) of the handbook). -/
theorem eq_of_valuation_term_eq {v : Valuation K ℚᵐ⁰} {w : Valuation L ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) (hw : ∀ c : K, w (algebraMap K L c) = v c)
    {a : K} {m : ℤ} (hm : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) {j k : ℕ}
    (hj : j < p) (hk : k < p)
    (h : w (algebraMap K L c * θ ^ j) = w (algebraMap K L c' * θ ^ k)) : j = k := by
  obtain ⟨n, hn⟩ := valuation_term_artinSchreier p hv hw hm hva hθ hc j
  obtain ⟨n', hn'⟩ := valuation_term_artinSchreier p hv hw hm hva hθ hc' k
  rw [hn, hn', exp_inj] at h
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · refine absurd (dvd_of_add_mul_div_eq p hp.out (j := k - j) (n := n' - n) (by omega) (by omega)
      ?_) hpm
    push_cast [hjk.le]
    linear_combination -h
  · exact hjk
  · refine absurd (dvd_of_add_mul_div_eq p hp.out (j := j - k) (n := n - n') (by omega) (by omega)
      ?_) hpm
    push_cast [hjk.le]
    linear_combination h

omit [CharP K p] in
/-- If some `c_i` with `i < p` is nonzero, the value of `∑_{j < p} c_j θ^j` is the value of its largest term, which is strictly larger than the values of the other terms (Volume 10, proof of Proposition 3.6.4 (a) of the handbook). -/
theorem exists_valuation_sum_artinSchreier {v : Valuation K ℚᵐ⁰} {w : Valuation L ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) (hw : ∀ c : K, w (algebraMap K L c) = v c)
    {a : K} {m : ℤ} (hm : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) (c : ℕ → K) (hc : ∃ i < p, c i ≠ 0) :
    ∃ i < p, c i ≠ 0 ∧
      w (∑ j ∈ Finset.range p, algebraMap K L (c j) * θ ^ j) =
        w (algebraMap K L (c i) * θ ^ i) ∧
      w (algebraMap K L (c i) * θ ^ i) ≠ 0 ∧
      ∀ j < p, j ≠ i → w (algebraMap K L (c j) * θ ^ j) < w (algebraMap K L (c i) * θ ^ i) := by
  classical
  obtain ⟨i0, hi0, hci0⟩ := hc
  have hθ0 : θ ≠ 0 := by
    intro h
    have h1 := valuation_artinSchreier_root p hw hm hva hθ
    rw [h, map_zero] at h1
    exact exp_ne_zero h1.symm
  have hpos : ∀ j, c j ≠ 0 → w (algebraMap K L (c j) * θ ^ j) ≠ 0 := fun j hj => by
    rw [map_mul, hw, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff v).mpr hj)
      (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hθ0))
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range p)
    (fun j => w (algebraMap K L (c j) * θ ^ j)) ⟨i0, Finset.mem_range.mpr hi0⟩
  have hci : c i ≠ 0 := by
    intro h
    have h1 := hmax i0 (Finset.mem_range.mpr hi0)
    rw [h, map_zero, zero_mul, map_zero] at h1
    exact hpos i0 hci0 (le_antisymm h1 zero_le)
  have hstrict : ∀ j < p, j ≠ i →
      w (algebraMap K L (c j) * θ ^ j) < w (algebraMap K L (c i) * θ ^ i) := by
    intro j hj hji
    rcases eq_or_ne (c j) 0 with h | h
    · rw [h, map_zero, zero_mul, map_zero]
      exact zero_lt_iff.mpr (hpos i hci)
    · exact lt_of_le_of_ne (hmax j (Finset.mem_range.mpr hj)) fun he =>
        hji (eq_of_valuation_term_eq p hv hw hm hpm hva hθ h hci hj (Finset.mem_range.mp hi) he)
  refine ⟨i, Finset.mem_range.mp hi, hci, ?_, hpos i hci, hstrict⟩
  refine w.map_sum_eq_of_lt hi fun j hj => ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range] at hj
  exact hstrict j hj.1 hj.2

/-- Every element of `K(θ)` is `∑_{j < p} c_j θ^j` with `c_j ∈ K`, where `θ^p - θ = a`. -/
theorem exists_sum_of_mem_adjoin_artinSchreier {a : K} {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) {x : L} (hx : x ∈ K⟮θ⟯) :
    ∃ c : ℕ → K, x = ∑ j ∈ Finset.range p, algebraMap K L (c j) * θ ^ j := by
  have hint := artinSchreier_isIntegral p hθ
  rw [← IntermediateField.mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).mp hx
  have hroot : aeval θ (artinSchreierPoly p a) = 0 := by rw [aeval_artinSchreierPoly, hθ]
  have hmon := artinSchreierPoly_monic p a
  have hdeg : (f %ₘ artinSchreierPoly p a).natDegree < p := by
    have h1 := natDegree_modByMonic_lt f hmon fun h => by
      have h2 := artinSchreierPoly_natDegree p a
      rw [h, natDegree_one] at h2
      exact hp.out.ne_zero h2.symm
    rwa [artinSchreierPoly_natDegree] at h1
  refine ⟨(f %ₘ artinSchreierPoly p a).coeff, ?_⟩
  rw [← aeval_modByMonic_eq_self_of_root hroot, aeval_eq_sum_range' hdeg]
  simp only [Algebra.smul_def]

/-- If `v a = exp m` with `m > 0` prime to `p`, then `X^p - X - a` is irreducible (Volume 10, Proposition 3.6.4 (a) of the handbook). A root `c ∈ K` would have `v c > 1`, since `v (c^p - c) > 1`, and then `v a = v c ^ p` has an exponent divisible by `p`. -/
theorem irreducible_artinSchreierPoly_of_valuation {v : Valuation K ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) {a : K} {m : ℤ} (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) : Irreducible (artinSchreierPoly p a) := by
  refine artinSchreierPoly_irreducible p fun x hx => ?_
  have hx' : x ^ p - x - algebraMap K K a = 0 := by simpa using hx
  have hroot := valuation_artinSchreier_root (L := K) (w := v) p (fun c => by simp) hm hva hx'
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hroot
    exact exp_ne_zero hroot.symm
  obtain ⟨n, hn⟩ := hv x hx0
  rw [hn, exp_inj, eq_div_iff (by exact_mod_cast hp.out.ne_zero)] at hroot
  exact hpm ⟨n, by exact_mod_cast (by linarith : (m : ℚ) = p * n)⟩

/-- If `v a = exp m` with `m > 0` prime to `p`, then `X^p - X - a` is the minimal polynomial of each of its roots `θ` (Volume 10, Proposition 3.6.4 (a) of the handbook). -/
theorem minpoly_artinSchreier_of_valuation {v : Valuation K ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) {a : K} {m : ℤ} (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) : minpoly K θ = artinSchreierPoly p a :=
  minpoly_artinSchreier p hθ (irreducible_artinSchreierPoly_of_valuation p hv hm hpm hva)

/-- If `v a = exp m` with `m > 0` prime to `p`, then `[K(θ) : K] = p` (Volume 10, Proposition 3.6.4 (a) of the handbook). -/
theorem finrank_adjoin_artinSchreier_of_valuation {v : Valuation K ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) {a : K} {m : ℤ} (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) : finrank K K⟮θ⟯ = p :=
  finrank_adjoin_artinSchreier p hθ (irreducible_artinSchreierPoly_of_valuation p hv hm hpm hva)

/-- If `v a = exp m` with `m > 0` prime to `p`, every nonzero element of `K(θ)` has value `exp (n / p)` for an integer `n`, so the value group of `K(θ)` lies in `(1/p)ℤ` (Volume 10, Proposition 3.6.4 (a) of the handbook). -/
theorem exists_valuation_eq_of_mem_adjoin_artinSchreier {v : Valuation K ℚᵐ⁰}
    {w : Valuation L ℚᵐ⁰} (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ))
    (hw : ∀ c : K, w (algebraMap K L c) = v c) {a : K} {m : ℤ} (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) {x : L} (hx : x ∈ K⟮θ⟯) (hx0 : x ≠ 0) :
    ∃ n : ℤ, w x = exp ((n : ℚ) / p) := by
  obtain ⟨c, rfl⟩ := exists_sum_of_mem_adjoin_artinSchreier p hθ hx
  have hc : ∃ i < p, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (Finset.sum_eq_zero fun j hj => by
      rw [h j (Finset.mem_range.mp hj), map_zero, zero_mul])
  obtain ⟨i, -, hci, hval, -, -⟩ := exists_valuation_sum_artinSchreier p hv hw hm hpm hva hθ c hc
  obtain ⟨n, hn⟩ := valuation_term_artinSchreier p hv hw hm hva hθ hci i
  refine ⟨n * p + i * m, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [hval, hn, exp_inj]
  push_cast
  rw [add_div, mul_div_cancel_right₀ _ hp0, mul_div_assoc]

omit [CharP K p] in
/-- If `v a = exp m` with `m > 0` prime to `p` and `π` is a uniformizer of `v`, some element of `K(θ)` has value `exp (-1 / p)`. With `exists_valuation_eq_of_mem_adjoin_artinSchreier`, the value group of `K(θ)` is `(1/p)ℤ` and `e = p` (Volume 10, Proposition 3.6.4 (a) of the handbook). -/
theorem exists_valuation_eq_inv_of_adjoin_artinSchreier {v : Valuation K ℚᵐ⁰}
    {w : Valuation L ℚᵐ⁰} (hw : ∀ c : K, w (algebraMap K L c) = v c) {a : K} {m : ℤ} (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) {π : K} (hπ : v π = exp (-1)) :
    ∃ x ∈ K⟮θ⟯, w x = exp (-(1 / (p : ℚ))) := by
  obtain ⟨r, s, hrs⟩ := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hpm
  refine ⟨θ ^ (-s) * algebraMap K L π ^ r,
    mul_mem (K⟮θ⟯.pow_mem (mem_adjoin_simple_self K θ) _)
      (K⟮θ⟯.pow_mem (IntermediateField.algebraMap_mem _ π) _), ?_⟩
  rw [map_mul, map_zpow₀, map_zpow₀, valuation_artinSchreier_root p hw hm hva hθ, hw, hπ,
    ← exp_zsmul, ← exp_zsmul, ← exp_add, exp_inj, zsmul_eq_mul, zsmul_eq_mul]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h : (r : ℚ) * p + s * m = 1 := by exact_mod_cast hrs
  push_cast
  field_simp
  linarith

/-- If `v a = exp m` with `m > 0` prime to `p`, every element of `K(θ)` of value at most `1` is congruent modulo the maximal ideal of `w` to an element of `K` of value at most `1`. So the residue field does not grow and `f = 1` (Volume 10, Proposition 3.6.4 (a) of the handbook). -/
theorem exists_valuation_sub_lt_one_of_mem_adjoin_artinSchreier {v : Valuation K ℚᵐ⁰}
    {w : Valuation L ℚᵐ⁰} (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ))
    (hw : ∀ c : K, w (algebraMap K L c) = v c) {a : K} {m : ℤ} (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) {x : L} (hx : x ∈ K⟮θ⟯) (hx1 : w x ≤ 1) :
    ∃ c : K, v c ≤ 1 ∧ w (x - algebraMap K L c) < 1 := by
  obtain ⟨c, rfl⟩ := exists_sum_of_mem_adjoin_artinSchreier p hθ hx
  by_cases hc : ∃ i < p, c i ≠ 0
  swap
  · push Not at hc
    refine ⟨0, by rw [map_zero]; exact zero_le, ?_⟩
    rw [Finset.sum_eq_zero fun j hj => by rw [hc j (Finset.mem_range.mp hj), map_zero, zero_mul],
      map_zero, sub_zero, map_zero]
    exact zero_lt_one
  obtain ⟨i, -, -, hval, -, hlt⟩ := exists_valuation_sum_artinSchreier p hv hw hm hpm hva hθ c hc
  have hle : ∀ j < p, w (algebraMap K L (c j) * θ ^ j) ≤ 1 := fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    · rw [← hval]
      exact hx1
    · exact ((hlt j hj hji).trans_eq hval.symm).le.trans hx1
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
  refine ⟨c 0, ?_, ?_⟩
  · have h1 := hle 0 hp.out.pos
    rwa [pow_zero, mul_one, hw] at h1
  · rw [← Finset.add_sum_erase _ _ h0, pow_zero, mul_one, add_sub_cancel_left]
    refine w.map_sum_lt one_ne_zero fun j hj => lt_of_le_of_ne
      (hle j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))) fun he => ?_
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    have hjp : j < p := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    have hcj : c j ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul, map_zero] at he
      exact zero_ne_one he
    obtain ⟨n, hn⟩ := valuation_term_artinSchreier p hv hw hm hva hθ hcj j
    rw [hn, exp_eq_one] at he
    exact hpm (dvd_of_add_mul_div_eq p hp.out hj0 hjp he)

/-- Proposition 3.6.4 (a) of Volume 10 of the handbook for the extension of `v` that exists. If `v a = exp m` with `m > 0` prime to `p` and `θ^p - θ = a`, then `v` extends to a valuation `w` of `K(θ)` with values in `ℚᵐ⁰` (`exists_valuation_rat_extension`). For it, `w θ = exp (m / p)`, every nonzero value is `exp (n / p)` for an integer `n`, the value `exp (-1 / p)` occurs when `v` has a uniformizer, so `e = p`, and every element of value at most `1` is congruent modulo the maximal ideal to an element of `K`, so `f = 1`. The theorems above show the same for every extension of `v`. -/
theorem exists_valuation_adjoin_artinSchreier {v : Valuation K ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) {a : K} {m : ℤ} (hm : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) (hva : v a = exp (m : ℚ)) {θ : L}
    (hθ : θ ^ p - θ - algebraMap K L a = 0) :
    ∃ w : Valuation K⟮θ⟯ ℚᵐ⁰, (∀ c : K, w (algebraMap K K⟮θ⟯ c) = v c) ∧
      w (AdjoinSimple.gen K θ) = exp ((m : ℚ) / p) ∧
      (∀ x : K⟮θ⟯, x ≠ 0 → ∃ n : ℤ, w x = exp ((n : ℚ) / p)) ∧
      (∀ π : K, v π = exp (-1) → ∃ x : K⟮θ⟯, w x = exp (-(1 / (p : ℚ)))) ∧
      ∀ x : K⟮θ⟯, w x ≤ 1 → ∃ c : K, v c ≤ 1 ∧ w (x - algebraMap K K⟮θ⟯ c) < 1 := by
  have hint := artinSchreier_isIntegral p hθ
  have := adjoin.finiteDimensional hint
  obtain ⟨w, hw⟩ := exists_valuation_rat_extension K⟮θ⟯ v
  have hθ' : AdjoinSimple.gen K θ ^ p - AdjoinSimple.gen K θ - algebraMap K K⟮θ⟯ a = 0 :=
    (algebraMap K⟮θ⟯ L).injective (by
      simp only [map_sub, map_pow, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
        map_zero]
      exact hθ)
  have hmem : ∀ x : K⟮θ⟯, x ∈ K⟮AdjoinSimple.gen K θ⟯ := fun x => by
    obtain ⟨c, hc⟩ := exists_sum_of_mem_adjoin_artinSchreier p hθ x.2
    have hx : x = ∑ j ∈ Finset.range p, algebraMap K K⟮θ⟯ (c j) * AdjoinSimple.gen K θ ^ j :=
      (algebraMap K⟮θ⟯ L).injective (by
        simp only [map_sum, map_mul, map_pow, AdjoinSimple.algebraMap_gen,
          ← IsScalarTower.algebraMap_apply]
        exact hc)
    rw [hx]
    exact sum_mem fun j _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (pow_mem (mem_adjoin_simple_self K _) _)
  refine ⟨w, hw, valuation_artinSchreier_root p hw hm hva hθ',
    fun x hx0 => exists_valuation_eq_of_mem_adjoin_artinSchreier p hv hw hm hpm hva hθ' (hmem x) hx0,
    fun π hπ => ?_, fun x hx1 =>
      exists_valuation_sub_lt_one_of_mem_adjoin_artinSchreier p hv hw hm hpm hva hθ' (hmem x) hx1⟩
  obtain ⟨x, -, hx⟩ := exists_valuation_eq_inv_of_adjoin_artinSchreier p hw hm hpm hva hθ' hπ
  exact ⟨x, hx⟩

end Ramification

section Reduction

omit [CharP K p] in
/-- Let `v` be discrete with uniformizer `π` and perfect residue field. If `v a = exp (p k)` with `k > 0`, there is `b` with `v (a - (b^p - b)) < v a` (Volume 10, proof of Proposition 3.6.4 (b) of the handbook). -/
theorem exists_valuation_sub_artinSchreier_lt_of_perfect {v : Valuation K ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) {π : K} (hπ : v π = exp (-1))
    (hperf : ∀ u : K, v u = 1 → ∃ c : K, v (u - c ^ p) < 1) {a : K} {k : ℕ} (hk : 0 < k)
    (ha : v a = exp ((p * k : ℕ) : ℚ)) : ∃ b : K, v (a - (b ^ p - b)) < v a := by
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact exp_ne_zero hπ.symm
  obtain ⟨t, ht⟩ : ∃ t : K, t = (π ^ k)⁻¹ := ⟨_, rfl⟩
  have hvt : v t = exp (k : ℚ) := by
    rw [ht, map_inv₀, map_pow, hπ, ← exp_nsmul, ← exp_neg, exp_inj, nsmul_eq_mul]
    ring
  obtain ⟨u, hu_def⟩ : ∃ u : K, u = a * (π ^ k) ^ p := ⟨_, rfl⟩
  have hau : a = u * t ^ p := by
    rw [hu_def, ht, mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hπ0), one_pow, mul_one]
  have hu : v u = 1 := by
    rw [hu_def, map_mul, map_pow, map_pow, hπ, ha, ← exp_nsmul, ← exp_nsmul, ← exp_add,
      exp_eq_one, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨c, hc⟩ := hperf u hu
  have hvc : v c = 1 := by
    have h1 : v (c ^ p) = v u := v.map_eq_of_sub_lt (by rw [v.map_sub_swap, hu]; exact hc)
    rw [hu, map_pow] at h1
    have hc0 : v c ≠ 0 := by
      intro h
      rw [h, zero_pow hp.out.ne_zero] at h1
      exact zero_ne_one h1
    rw [← exp_log hc0, ← exp_nsmul, exp_eq_one, nsmul_eq_mul] at h1
    rw [← exp_log hc0, exp_eq_one]
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.out.ne_zero)
  refine ⟨c * t, ?_⟩
  have heq : a - ((c * t) ^ p - c * t) = (u - c ^ p) * t ^ p + c * t := by
    rw [hau]
    ring
  rw [heq]
  apply v.map_add_lt
  · rcases eq_or_ne (u - c ^ p) 0 with h0 | h0
    · rw [h0, zero_mul, map_zero, ha]
      exact exp_pos
    · obtain ⟨n, hn⟩ := hv _ h0
      have hn0 : (n : ℚ) < 0 := by
        have h1 := hc
        rwa [hn, exp_lt_one_iff] at h1
      rw [map_mul, map_pow, hn, hvt, ha, ← exp_nsmul, ← exp_add, exp_lt_exp, nsmul_eq_mul]
      push_cast
      linarith
  · rw [map_mul, hvc, one_mul, hvt, ha, exp_lt_exp]
    push_cast
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    nlinarith

/-- Let `v` be discrete with uniformizer `π` and perfect residue field. Every `a ∈ K` is congruent modulo `℘(K)` to an element of value at most `1`, or of value `exp m` with `m > 0` prime to `p` (Volume 10, Proposition 3.6.4 (b) of the handbook). -/
theorem exists_artinSchreier_reduction {v : Valuation K ℚᵐ⁰}
    (hv : ∀ c : K, c ≠ 0 → ∃ n : ℤ, v c = exp (n : ℚ)) {π : K} (hπ : v π = exp (-1))
    (hperf : ∀ u : K, v u = 1 → ∃ c : K, v (u - c ^ p) < 1) (a : K) :
    ∃ b : K, v (a - (b ^ p - b)) ≤ 1 ∨
      ∃ m : ℤ, 0 < m ∧ ¬ (p : ℤ) ∣ m ∧ v (a - (b ^ p - b)) = exp (m : ℚ) := by
  suffices H : ∀ N : ℕ, ∀ a : K, v a ≤ exp (N : ℚ) → ∃ b : K, v (a - (b ^ p - b)) ≤ 1 ∨
      ∃ m : ℤ, 0 < m ∧ ¬ (p : ℤ) ∣ m ∧ v (a - (b ^ p - b)) = exp (m : ℚ) by
    rcases eq_or_ne a 0 with rfl | ha
    · refine ⟨0, Or.inl ?_⟩
      rw [zero_pow hp.out.ne_zero, sub_zero, sub_zero, map_zero]
      exact zero_le
    · obtain ⟨n, hn⟩ := hv a ha
      refine H n.toNat a ?_
      rw [hn, exp_le_exp]
      exact_mod_cast Int.self_le_toNat n
  intro N
  induction N with
  | zero =>
    intro a ha
    refine ⟨0, Or.inl ?_⟩
    rw [zero_pow hp.out.ne_zero, sub_zero, sub_zero]
    simpa using ha
  | succ N ih =>
    intro a ha
    by_cases hle : v a ≤ exp (N : ℚ)
    · exact ih a hle
    push Not at hle
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hle
      exact absurd hle (not_lt.mpr zero_le)
    obtain ⟨n, hn⟩ := hv a ha0
    have hnN : n = N + 1 := by
      rw [hn, exp_lt_exp] at hle
      rw [hn, exp_le_exp] at ha
      have h1 : (N : ℤ) < n := by exact_mod_cast hle
      have h2 : n ≤ ((N + 1 : ℕ) : ℤ) := by exact_mod_cast ha
      omega
    by_cases hd : (p : ℤ) ∣ n
    · obtain ⟨k, hk⟩ : p ∣ N + 1 := by
        rw [hnN] at hd
        exact_mod_cast hd
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, mul_zero] at hk
          omega
        · exact h
      obtain ⟨b₁, hb₁⟩ := exists_valuation_sub_artinSchreier_lt_of_perfect p hv hπ hperf hk0
        (by rw [hn, hnN, ← hk]; norm_cast)
      have ha₁ : v (a - (b₁ ^ p - b₁)) ≤ exp (N : ℚ) := by
        rcases eq_or_ne (a - (b₁ ^ p - b₁)) 0 with h0 | h0
        · rw [h0, map_zero]
          exact zero_le
        · obtain ⟨k₁, hk₁⟩ := hv _ h0
          rw [hk₁, hn, hnN, exp_lt_exp] at hb₁
          rw [hk₁, exp_le_exp]
          have h1 : k₁ < (N : ℤ) + 1 := by exact_mod_cast hb₁
          have h2 : k₁ ≤ N := by omega
          exact_mod_cast h2
      obtain ⟨b₂, hb₂⟩ := ih _ ha₁
      refine ⟨b₁ + b₂, ?_⟩
      have heq : a - ((b₁ + b₂) ^ p - (b₁ + b₂)) = a - (b₁ ^ p - b₁) - (b₂ ^ p - b₂) := by
        rw [add_pow_char]
        ring
      rw [heq]
      exact hb₂
    · exact ⟨0, Or.inr ⟨n, by omega, hd, by rw [zero_pow hp.out.ne_zero, sub_zero, sub_zero, hn]⟩⟩

end Reduction

end Singularity
