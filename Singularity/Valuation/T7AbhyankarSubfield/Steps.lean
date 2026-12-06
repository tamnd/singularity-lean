/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7AbhyankarSubfield.Leading
import Singularity.Valuation.T7LineField
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Module

/-!
# Steps over the field `E'` with Abhyankar subfields (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes the lattice, toric and differential parts of Theorem 11.54.2, part 3, Corollary 11.54.5, Proposition 11.54.6, Example 11.54.7, Proposition 11.54.8, and Exercises 1, 2 and 5 of Volume 9 of the handbook, Section 11.54, "Abhyankar subfields and the tie line".

The exponents of the Laurent monomials `z ^ e = x₂ ^ (e 0) x₃ ^ (e 1)` are vectors `e : Fin 2 → ℤ`. A line `ℓ = ℚ l` with `l ∈ ℤ ²`, `l ≠ 0`, contains `v` if and only if `det(l, v) = 0` (`det2_eq_zero_iff`).

## Main results

* `det2`, `exists_det2_eq_one`, `exists_det2_eq_one_not_mem_line`: Theorem 11.54.2, part 3. A primitive `n` has a partner `n'` with `det(n, n') = 1` and `n' ∉ ℓ`.
* `eq_zsmul_of_det2_eq_zero`, `eq_det2_smul_add`, `det2_add_zsmul`: the coordinates `e = a(e) n + β(e) n'`, and `β` is constant on `e₀ + ℤ n`.
* `zmon`, `zmon_eq_regroup`, `adjoin_zmon_eq`: `z ^ e = (z ^ n) ^ (a(e)) (z ^ (n')) ^ (β(e))`, and `F(x₂, x₃) = F(z ^ n, z ^ (n'))`, so `E' = K_n(y)`.
* `sum_regroup`, `laurent_ne_zero`, `corollary5_part2`: Corollary 11.54.5, part 2. A sum with support on `e₀ + ℤ n` is `(z ^ (n')) ^ β h` with `h ∈ K_n`, and `h ≠ 0`.
* `exists_primitive_line`, `det2_eq_zero_of_mem_line`, `b2_support_det`, `b3_support_det`: Exercise 5, part 2, and Exercise 2. Two points lie on a line `e₀ + ℤ n` with `n` primitive, and the supports of `b₂` and `b₃` do not lie on a line.
* `b1_forms`, `derivation_b1`, `b1_not_pow`, `exercise1`: Corollary 11.54.5, part 3, and Exercise 1.
* `proposition6`, `dvd_index_of_dvd_last`: Proposition 11.54.6, parts 1, 2 and 4.
* `b2_identity`, `b2_identity_theta`, `b2_x2_eq`, `b2_adjoin`, `derivation_b2`, `derivation_b2_g`, `b2_not_pow`: Example 11.54.7.
* `theta_pow`, `derivation_b3`, `b3_not_pow`, `derivation_eq_zero_of_poly`, `dvd_of_derivation_zpow`, `proposition8_dvd`, `coeff_compare`, `three_ne_zero_of_five_le`, `cubic_separable`, `fermat_cubic_smooth`: Proposition 11.54.8, parts 1 and 3, and the algebraic steps of part 2. `dvd_of_derivation_zpow` is also Exercise 5, part 1.

## What is not proved

The valuations, the value groups of the fields `K_n`, Lemma 11.53.1, Corollary 11.54.4 for the step, Corollary 11.53.6, and the good rings are not used here. The differentials enter through derivations. The existence of derivations with given values on `U`, `V`, `y` (for example the derivation `∂/∂y` of `E' = K(y)` over `K`) is a hypothesis. So `b1_not_pow`, `b2_not_pow` and `b3_not_pow` assume a derivation `D` with prescribed values, and `proposition8_dvd` assumes a `K`-derivation `∂` of `E'` with `∂y = 1`. The facts that `z ^ n` is transcendental over `F'₁`, that `K` is algebraically closed in `K(y)`, the base change to an algebraic closure, and the genus of a smooth plane cubic [Har] are not in Lean. So the final contradiction of Proposition 11.54.8, part 2, is not proved. We prove its algebraic steps: `p ∣ β`, the comparison of coefficients that gives `θ ^ p = b / a`, and the smoothness of the cubic `X ^ 3 + x₂ ^ 3 = θ Z ^ 3` for `p ≥ 5` and `θ ≠ 0`.

We found no flaw in the handbook argument.

## References

* Volume 9 of the handbook, Section 11.54, "Abhyankar subfields and the tie line".
-/

open Polynomial

namespace Singularity

namespace T7AbhyankarSubfield

/-! ### Lattice vectors in `ℤ ²` (Theorem 11.54.2, part 3) -/

section Lattice

/-- The determinant `det(u, v) = u₀ v₁ - u₁ v₀` of two vectors of `ℤ ²`. -/
def det2 (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

/-- The identity `det(a, b) c = det(c, b) a + det(a, c) b`. -/
theorem det2_identity (a b c : Fin 2 → ℤ) : det2 a b • c = det2 c b • a + det2 a c • b := by
  funext i
  fin_cases i <;> simp [det2] <;> ring

theorem det2_add_zsmul (n e : Fin 2 → ℤ) (j : ℤ) : det2 n (e + j • n) = det2 n e := by
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 11.54.2, part 3, the partner** (Volume 9 of the handbook). A primitive vector `n` has a partner `n'` with `det(n, n') = 1`. -/
theorem exists_det2_eq_one {n : Fin 2 → ℤ} (hn : Int.gcd (n 0) (n 1) = 1) :
    ∃ n', det2 n n' = 1 := by
  refine ⟨![-Int.gcdB (n 0) (n 1), Int.gcdA (n 0) (n 1)], ?_⟩
  have h := Int.gcd_eq_gcd_ab (n 0) (n 1)
  rw [hn] at h
  simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast at h
  linarith

/-- **The line `ℓ = ℚ l`** (Volume 9 of the handbook, Section 11.54). For `l ≠ 0`, the vector `v` lies on `ℚ l` if and only if `det(l, v) = 0`. -/
theorem det2_eq_zero_iff {l : Fin 2 → ℤ} (hl : l ≠ 0) (v : Fin 2 → ℤ) :
    det2 l v = 0 ↔ ∃ t : ℚ, ∀ i, (v i : ℚ) = t * l i := by
  constructor
  · intro h
    have h' : (l 0 : ℚ) * v 1 = l 1 * v 0 := by
      have : ((det2 l v : ℤ) : ℚ) = 0 := by exact_mod_cast h
      simp only [det2, Int.cast_sub, Int.cast_mul] at this
      linarith
    by_cases h0 : l 0 = 0
    · have h1 : l 1 ≠ 0 := by
        intro h1
        apply hl
        funext i
        fin_cases i
        · exact h0
        · exact h1
      have h1' : (l 1 : ℚ) ≠ 0 := by exact_mod_cast h1
      have hv0 : (v 0 : ℚ) = 0 := by
        rw [h0, Int.cast_zero, zero_mul] at h'
        exact (mul_eq_zero.1 h'.symm).resolve_left h1'
      refine ⟨v 1 / l 1, fun i => ?_⟩
      fin_cases i
      · simp [hv0, h0]
      · simp [div_mul_cancel₀ _ h1']
    · have h0' : (l 0 : ℚ) ≠ 0 := by exact_mod_cast h0
      refine ⟨v 0 / l 0, fun i => ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ h0']
      · simp only [Fin.mk_one, Fin.isValue]
        field_simp
        linarith
  · rintro ⟨t, ht⟩
    have : ((det2 l v : ℤ) : ℚ) = 0 := by
      simp only [det2, Int.cast_sub, Int.cast_mul, ht 0, ht 1]
      ring
    exact_mod_cast this

/-- **Theorem 11.54.2, part 3, `n' ∉ ℓ`** (Volume 9 of the handbook). Let `n` be primitive and let `ℓ = ℚ l` with `l ≠ 0`. Then there is `n'` with `det(n, n') = 1` and `n' ∉ ℓ`, that is, `det(l, n') ≠ 0`. If the first partner `n''` lies on `ℓ`, then `n'' + n` does not. -/
theorem exists_det2_eq_one_not_mem_line {n l : Fin 2 → ℤ} (hn : Int.gcd (n 0) (n 1) = 1)
    (hl : l ≠ 0) : ∃ n', det2 n n' = 1 ∧ det2 l n' ≠ 0 := by
  obtain ⟨n'', h⟩ := exists_det2_eq_one hn
  by_cases h1 : det2 l n'' = 0
  · refine ⟨n'' + n, ?_, fun h2 => hl ?_⟩
    · simp only [det2, Pi.add_apply] at h ⊢
      linarith
    · have h3 : det2 n l = 0 := by
        simp only [det2, Pi.add_apply] at h1 h2 ⊢
        linarith
      have key := det2_identity n n'' l
      rw [h, one_smul, h1, h3, zero_smul, zero_smul, add_zero] at key
      exact key
  · exact ⟨n'', h, h1⟩

/-- **Proposition 11.54.6, part 1, `r_z ∈ ℤ n₀`** (Volume 9 of the handbook). If `n` is primitive and `r` lies on the line `ℚ n`, then `r ∈ ℤ n`. -/
theorem eq_zsmul_of_det2_eq_zero {n r : Fin 2 → ℤ} (hn : Int.gcd (n 0) (n 1) = 1)
    (h : det2 n r = 0) : ∃ j : ℤ, r = j • n := by
  have hg := Int.gcd_eq_gcd_ab (n 0) (n 1)
  rw [hn] at hg
  push_cast at hg
  simp only [det2] at h
  refine ⟨Int.gcdA (n 0) (n 1) * r 0 + Int.gcdB (n 0) (n 1) * r 1, ?_⟩
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    linear_combination (r 0) * hg - Int.gcdB (n 0) (n 1) * h
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    linear_combination (r 1) * hg + Int.gcdA (n 0) (n 1) * h

/-- **Theorem 11.54.2, part 3, the coordinates** (Volume 9 of the handbook). If `det(n, n') = ± 1`, then `e = det(n, n') (a(e) n + β(e) n')` with `a(e) = det(e, n')` and `β(e) = det(n, e)`. -/
theorem eq_det2_smul_add {n n' : Fin 2 → ℤ} (hd : det2 n n' * det2 n n' = 1) (e : Fin 2 → ℤ) :
    e = det2 n n' • (det2 e n' • n + det2 n e • n') := by
  rw [← det2_identity, smul_smul, hd, one_smul]

/-- **Exercise 5, part 2** (Volume 9 of the handbook). Two points `e, e'` of `ℤ ²` lie on a line `e + ℤ n` with `n` primitive. -/
theorem exists_primitive_line (e e' : Fin 2 → ℤ) :
    ∃ n : Fin 2 → ℤ, Int.gcd (n 0) (n 1) = 1 ∧ ∃ s : ℤ, e' - e = s • n := by
  set v := e' - e with hv
  by_cases hg : Int.gcd (v 0) (v 1) = 0
  · obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.1 hg
    refine ⟨![1, 0], by simp, 0, ?_⟩
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · have hpos : 0 < Int.gcd (v 0) (v 1) := Nat.pos_of_ne_zero hg
    refine ⟨fun i => v i / Int.gcd (v 0) (v 1), Int.gcd_div_gcd_div_gcd hpos,
      Int.gcd (v 0) (v 1), ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm

/-- **Exercise 5, part 2, three points** (Volume 9 of the handbook). If three points lie on a line `e₀ + ℤ n`, then `det(b - a, c - a) = 0`. -/
theorem det2_eq_zero_of_mem_line {a b c e₀ n : Fin 2 → ℤ} (ha : ∃ j : ℤ, a = e₀ + j • n)
    (hb : ∃ j : ℤ, b = e₀ + j • n) (hc : ∃ j : ℤ, c = e₀ + j • n) : det2 (b - a) (c - a) = 0 := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨l, rfl⟩ := hc
  simp only [det2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Example 11.54.7 and Exercise 2, the support of `b₂`** (Volume 9 of the handbook). For the support `{(p, 0), (0, p), (p, p)}` the determinant is `-p ^ 2`. So for `p ≠ 0` the support does not lie on a line. -/
theorem b2_support_det (p : ℤ) : det2 (![0, p] - ![p, 0]) (![p, p] - ![p, 0]) = -p ^ 2 := by
  simp [det2]
  ring

/-- **Proposition 11.54.8, part 3, the support of `b₃`** (Volume 9 of the handbook). For the support `{(0, 0), (3p, 0), (0, 3p)}` the determinant is `9 p ^ 2`. So for `p ≠ 0` the support does not lie on a line. -/
theorem b3_support_det (p : ℤ) : det2 (![3 * p, 0] - ![0, 0]) (![0, 3 * p] - ![0, 0]) = 9 * p ^ 2 := by
  simp [det2]
  ring

/-- A set of three points with `det(b - a, c - a) ≠ 0` does not lie on a line `e₀ + ℤ n`. -/
theorem not_mem_line_of_det2_ne_zero {a b c : Fin 2 → ℤ} (h : det2 (b - a) (c - a) ≠ 0)
    (e₀ n : Fin 2 → ℤ) :
    ¬ ((∃ j : ℤ, a = e₀ + j • n) ∧ (∃ j : ℤ, b = e₀ + j • n) ∧ (∃ j : ℤ, c = e₀ + j • n)) :=
  fun ⟨ha, hb, hc⟩ => h (det2_eq_zero_of_mem_line ha hb hc)

end Lattice

/-! ### Laurent monomials in `x₂, x₃` (Theorem 11.54.2, part 3, and Corollary 11.54.5, part 2) -/

section Monomials

variable {E : Type*} [Field E]

/-- The Laurent monomial `z ^ e = z₀ ^ (e 0) z₁ ^ (e 1)`. -/
def zmon (z : Fin 2 → E) (e : Fin 2 → ℤ) : E := z 0 ^ e 0 * z 1 ^ e 1

variable {z : Fin 2 → E}

theorem zmon_add (hz : ∀ i, z i ≠ 0) (e e' : Fin 2 → ℤ) : zmon z (e + e') = zmon z e * zmon z e' := by
  simp only [zmon, Pi.add_apply, zpow_add₀ (hz 0), zpow_add₀ (hz 1)]
  ring

theorem zmon_zsmul (j : ℤ) (e : Fin 2 → ℤ) : zmon z (j • e) = zmon z e ^ j := by
  simp only [zmon, Pi.smul_apply, smul_eq_mul, mul_zpow]
  rw [mul_comm j (e 0), mul_comm j (e 1), zpow_mul, zpow_mul]

/-- **Theorem 11.54.2, part 3, the regrouping** (Volume 9 of the handbook). If `det(n, n') = ± 1`, then `z ^ e = ((z ^ n) ^ (a(e)) (z ^ (n')) ^ (β(e))) ^ (det(n, n'))`. -/
theorem zmon_eq_regroup (hz : ∀ i, z i ≠ 0) {n n' : Fin 2 → ℤ} (hd : det2 n n' * det2 n n' = 1)
    (e : Fin 2 → ℤ) :
    zmon z e = (zmon z n ^ det2 e n' * zmon z n' ^ det2 n e) ^ det2 n n' := by
  conv_lhs => rw [eq_det2_smul_add hd e]
  rw [zmon_zsmul, zmon_add hz, zmon_zsmul, zmon_zsmul]

/-- **Theorem 11.54.2, part 3, `E' = K_n(y)`** (Volume 9 of the handbook). If `det(n, n') = ± 1`, then `F(z₀, z₁) = F(z ^ n, z ^ (n'))`. With `z = (x₂, x₃)`, `F = F'₁` and `y = z ^ (± n')`, this is `E' = K_n(y)` for `K_n = F'₁(z ^ n)`. -/
theorem adjoin_zmon_eq {F : Type*} [Field F] [Algebra F E] (hz : ∀ i, z i ≠ 0)
    {n n' : Fin 2 → ℤ} (hd : det2 n n' * det2 n n' = 1) :
    IntermediateField.adjoin F {z 0, z 1} = IntermediateField.adjoin F {zmon z n, zmon z n'} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hmem : ∀ e, zmon z e ∈ IntermediateField.adjoin F {zmon z n, zmon z n'} := by
      intro e
      rw [zmon_eq_regroup hz hd e]
      refine zpow_mem (mul_mem (zpow_mem ?_ _) (zpow_mem ?_ _)) _
      · exact IntermediateField.subset_adjoin F _ (by simp)
      · exact IntermediateField.subset_adjoin F _ (by simp)
    rintro x (rfl | rfl)
    · simpa [zmon] using hmem ![1, 0]
    · simpa [zmon] using hmem ![0, 1]
  · rw [IntermediateField.adjoin_le_iff]
    have hmem : ∀ e, zmon z e ∈ IntermediateField.adjoin F {z 0, z 1} := fun e =>
      mul_mem (zpow_mem (IntermediateField.subset_adjoin F _ (by simp)) _)
        (zpow_mem (IntermediateField.subset_adjoin F _ (by simp)) _)
    rintro x (rfl | rfl)
    · exact hmem n
    · exact hmem n'

/-- **Corollary 11.54.5, part 2, the regrouping** (Volume 9 of the handbook). Let `det(n, n') = 1`, and let each `e ∈ N` be `e₀ + j_e n`. Then `∑_(e ∈ N) g_e z ^ e = (z ^ (n')) ^ (β(e₀)) ∑_(e ∈ N) g_e (z ^ n) ^ (a(e₀) + j_e)`. -/
theorem sum_regroup (hz : ∀ i, z i ≠ 0) {n n' : Fin 2 → ℤ} (hd : det2 n n' = 1)
    {ι : Type*} (N : Finset ι) (g : ι → E) (pt : ι → Fin 2 → ℤ) (e₀ : Fin 2 → ℤ) (j : ι → ℤ)
    (hN : ∀ i ∈ N, pt i = e₀ + j i • n) :
    ∑ i ∈ N, g i * zmon z (pt i) =
      zmon z n' ^ det2 n e₀ * ∑ i ∈ N, g i * zmon z n ^ (det2 e₀ n' + j i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd' : det2 n n' * det2 n n' = 1 := by rw [hd, one_mul]
  rw [zmon_eq_regroup hz hd' (pt i), hd, zpow_one, hN i hi, det2_add_zsmul]
  have h1 : det2 (e₀ + j i • n) n' = det2 e₀ n' + j i := by
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
    linear_combination (j i) * hd
  rw [h1]
  ring

/-- **Corollary 11.54.5, part 2, `h ≠ 0`** (Volume 9 of the handbook). Let `t` be transcendental over `F`, let `g_i ∈ F` be nonzero, and let the integers `k_i` be distinct. Then `∑_i g_i t ^ (k_i) ≠ 0`. With `t = z ^ n`, which is transcendental over `F'₁` (a fact not proved here), this gives `h ≠ 0`. -/
theorem laurent_ne_zero {F : Type*} [Field F] [Algebra F E] {t : E} (ht : Transcendental F t)
    {ι : Type*} (N : Finset ι) (g : ι → F) (k : ι → ℤ) (hk : Set.InjOn k N)
    (hg : ∀ i ∈ N, g i ≠ 0) (hN : N.Nonempty) : ∑ i ∈ N, algebraMap F E (g i) * t ^ k i ≠ 0 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (isAlgebraic_zero)
  set M : ℤ := ∑ i ∈ N, |k i| with hM
  have hkM : ∀ i ∈ N, 0 ≤ k i + M := by
    intro i hi
    have : |k i| ≤ M := Finset.single_le_sum (f := fun i => |k i|) (fun _ _ => abs_nonneg _) hi
    linarith [neg_abs_le (k i)]
  set P : F[X] := ∑ i ∈ N, C (g i) * X ^ (k i + M).toNat with hP
  have hPeval : aeval t P = t ^ M * ∑ i ∈ N, algebraMap F E (g i) * t ^ k i := by
    rw [hP, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, ← zpow_natCast, Int.toNat_of_nonneg (hkM i hi),
      zpow_add₀ ht0]
    ring
  obtain ⟨i₀, hi₀⟩ := hN
  have hP0 : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun Q => coeff Q (k i₀ + M).toNat) h0
    simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single i₀] at hc
    · simp only [ite_true] at hc
      exact hg i₀ hi₀ hc
    · intro i hi hne
      rw [ite_eq_right_iff]
      intro h
      exfalso
      apply hne
      apply hk hi hi₀
      have h' := congrArg (fun x : ℕ => (x : ℤ)) h
      simp only [Int.toNat_of_nonneg (hkM i hi), Int.toNat_of_nonneg (hkM i₀ hi₀)] at h'
      linarith
    · intro h; exact absurd hi₀ h
  intro hsum
  apply ht
  refine ⟨P, hP0, ?_⟩
  rw [hPeval, hsum, mul_zero]

/-- **Corollary 11.54.5, part 2** (Volume 9 of the handbook). Let `n` be primitive, let `det(n, n') = 1`, let `t = z ^ n` be transcendental over `F`, and let `b = ∑_(i ∈ N) g_i z ^ (e_i)` with distinct exponents `e_i ∈ e₀ + ℤ n` and nonzero `g_i ∈ F`. Then `b = (z ^ (n')) ^ β h` with `β = det(n, e₀)` and `0 ≠ h ∈ F(z ^ n)`. So `b ∈ y ^ ℤ K_n ^ ×` for `y = z ^ (± n')`. -/
theorem corollary5_part2 {F : Type*} [Field F] [Algebra F E] (hz : ∀ i, z i ≠ 0)
    {n n' : Fin 2 → ℤ} (hd : det2 n n' = 1) (ht : Transcendental F (zmon z n))
    {ι : Type*} (N : Finset ι) (hN : N.Nonempty) (g : ι → F) (hg : ∀ i ∈ N, g i ≠ 0)
    (pt : ι → Fin 2 → ℤ) (hpt : Set.InjOn pt N) (e₀ : Fin 2 → ℤ) (j : ι → ℤ)
    (hj : ∀ i ∈ N, pt i = e₀ + j i • n) :
    ∃ h ∈ IntermediateField.adjoin F {zmon z n}, h ≠ 0 ∧
      ∑ i ∈ N, algebraMap F E (g i) * zmon z (pt i) = zmon z n' ^ det2 n e₀ * h := by
  refine ⟨∑ i ∈ N, algebraMap F E (g i) * zmon z n ^ (det2 e₀ n' + j i), ?_, ?_,
    sum_regroup hz hd N _ pt e₀ j hj⟩
  · exact sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (zpow_mem (IntermediateField.mem_adjoin_simple_self F _) _)
  · refine laurent_ne_zero ht N g _ (fun i hi i' hi' h => hpt hi hi' ?_) hg hN
    have h' : j i = j i' := add_left_cancel h
    rw [hj i hi, hj i' hi', h']

end Monomials

/-! ### The element `b₁` (Corollary 11.54.5, part 3, and Exercise 1) -/

section B1

variable {E : Type*} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]

omit hp [CharP E p] in
/-- **Corollary 11.54.5, part 3, and Exercise 1, the two forms** (Volume 9 of the handbook). With `ξ = x₂ / x₃`, `b₁ = x₂ ^ p U W + x₃ ^ p V = x₃ ^ p (ξ ^ p U W + V) = x₂ ^ p (U W + ξ ^ (-p) V)`. -/
theorem b1_forms {U V W x₂ x₃ : E} (h2 : x₂ ≠ 0) (h3 : x₃ ≠ 0) :
    x₂ ^ p * U * W + x₃ ^ p * V = x₃ ^ p * ((x₂ / x₃) ^ p * U * W + V) ∧
      x₂ ^ p * U * W + x₃ ^ p * V = x₂ ^ p * (U * W + (x₂ / x₃)⁻¹ ^ p * V) := by
  constructor
  · rw [div_pow]
    field_simp
  · rw [inv_div, div_pow]
    field_simp

variable {R M : Type*} [CommRing R] [Algebra R E] [AddCommGroup M] [Module E M] [Module R M]

omit hp in
/-- **Corollary 11.54.5, part 3, `db₁`** (Volume 9 of the handbook). If `W ^ p + W = U ^ p V + U V ^ p`, then `db₁ = x₂ ^ p (W + U V ^ p) dU + (x₂ ^ p U ^ (p + 1) + x₃ ^ p) dV`. -/
theorem derivation_b1 (D : Derivation R E M) {U V W x₂ x₃ : E}
    (hW : W ^ p + W = U ^ p * V + U * V ^ p) :
    D (x₂ ^ p * U * W + x₃ ^ p * V) =
      (x₂ ^ p * (W + U * V ^ p)) • D U + (x₂ ^ p * U ^ (p + 1) + x₃ ^ p) • D V := by
  have hDW := T7LineField.derivation_W D hW
  simp only [map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero,
    add_zero, hDW]
  module

omit hp in
/-- **Corollary 11.54.5, part 3, `b₁ ∉ E' ^ p`** (Volume 9 of the handbook). Let `D` be a derivation with `D U = 0` and `D V = 1` (for example `∂/∂V`, whose existence is a hypothesis). If `x₃ ^ p + x₂ ^ p U ^ (p + 1) ≠ 0` (this is `T7GoodRings.b1_coeff_ne_zero` when `U, x₂, x₃` are algebraically independent), then `b₁` is not a `p`-th power. -/
theorem b1_not_pow (D : Derivation R E E) {U V W x₂ x₃ : E} (hU : D U = 0) (hV : D V = 1)
    (hW : W ^ p + W = U ^ p * V + U * V ^ p) (hcoeff : x₃ ^ p + x₂ ^ p * U ^ (p + 1) ≠ 0)
    (c : E) : c ^ p ≠ x₂ ^ p * U * W + x₃ ^ p * V := by
  intro hc
  have h := derivation_b1 D (x₂ := x₂) (x₃ := x₃) hW
  rw [← hc, T7RationalFields.derivation_pow_eq_zero, hU, hV, smul_zero, zero_add, smul_eq_mul,
    mul_one] at h
  exact hcoeff (by linear_combination -h)

/-- **Exercise 1** (Volume 9 of the handbook). Let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`, and let `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃`. Then `γ₂` and `γ₃` do not both lie in `Q₁ = ℚ γ₁ + ℚ τ`. That is, at most one of `(1, 0)` and `(0, 1)` lies on the tie line `ℓ`. -/
theorem exercise1 {γ₁ γ₂ γ₃ τ : ℝ} {c₁ c₂ c₃ : ℚ} (hγ : LinearIndependent ℚ ![γ₁, γ₂, γ₃])
    (hτ : τ = c₁ * γ₁ + c₂ * γ₂ + c₃ * γ₃) :
    ¬ ((∃ α β : ℚ, γ₂ = α * γ₁ + β * τ) ∧ (∃ α β : ℚ, γ₃ = α * γ₁ + β * τ)) := by
  rintro ⟨⟨α, β, h2⟩, ⟨α', β', h3⟩⟩
  obtain ⟨b, hb1, hb2⟩ := (T7GoodRings.tie_line_iff hγ hτ 1 0).1 ⟨α, β, by simpa using h2⟩
  obtain ⟨b', -, hb2'⟩ := (T7GoodRings.tie_line_iff hγ hτ 0 1).1 ⟨α', β', by simpa using h3⟩
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hc3 : c₃ = 0 := (mul_eq_zero.1 hb2.symm).resolve_left hb
  rw [hc3, mul_zero] at hb2'
  exact one_ne_zero hb2'

end B1

/-! ### The ties of Section 11.53 over `K_(n₀)` (Proposition 11.54.6) -/

section Ties

variable {E : Type*} [Field E] {z : Fin 2 → E}

/-- **Proposition 11.54.6, parts 1 and 2** (Volume 9 of the handbook). Let `n₀` be primitive, let `det(n₀, n') = 1`, and let `r_z` lie on the line `ℚ n₀`. Then `r_z = j n₀` for some `j ∈ ℤ`, the monomial `z ^ (r_z) = (z ^ (n₀)) ^ j` lies in `K_(n₀)`, and for each `e ∈ e* + ℤ r_z` the coordinate `β(e) = det(n₀, e)` is `β(e*)`. So all the terms of `T` lie in one coefficient `g_(β(e*))`. -/
theorem proposition6 {n₀ r : Fin 2 → ℤ} (hn : Int.gcd (n₀ 0) (n₀ 1) = 1) (hr : det2 n₀ r = 0)
    (es : Fin 2 → ℤ) :
    ∃ j : ℤ, r = j • n₀ ∧ zmon z r = zmon z n₀ ^ j ∧ ∀ i : ℤ, det2 n₀ (es + i • r) = det2 n₀ es := by
  obtain ⟨j, rfl⟩ := eq_zsmul_of_det2_eq_zero hn hr
  refine ⟨j, rfl, zmon_zsmul j n₀, fun i => ?_⟩
  rw [smul_smul, det2_add_zsmul]

/-- **Proposition 11.54.6, part 4, and Theorem 11.54.3, part 4, the index modulo `p`** (Volume 9 of the handbook). Let `g = c* + n_g r₀` with `r₀` of last coordinate `d ≥ 1`. If the last coordinates of `g` and `c*` are congruent modulo `p d`, then `p ∣ n_g`. -/
theorem dvd_index_of_dvd_last {m : ℕ} {q : Fin m → ℤ} {d p : ℕ} (hd : 0 < d)
    {g c : Option (Fin m) → ℤ} {n : ℤ} (hg : g = c + n • r0 q d)
    (hpd : ((p * d : ℕ) : ℤ) ∣ g none - c none) : (p : ℤ) ∣ n := by
  have h1 : g none - c none = n * d := by
    rw [hg]
    simp
  rw [h1] at hpd
  push_cast at hpd
  exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hd.ne') hpd

end Ties

/-! ### The element `b₂` (Example 11.54.7 and Exercise 2) -/

section B2

variable {E : Type*} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p] {U V W x₂ x₃ : E}

/-- **Example 11.54.7, part 1, and Exercise 2** (Volume 9 of the handbook). If `W ^ p + W = U ^ p V + U V ^ p`, then `b₂ + (x₂ x₃ W) ^ p = U A ^ p + V B ^ p` with `A = x₂ (1 + x₃ V)` and `B = x₃ (1 + x₂ U)`. -/
theorem b2_identity (hW : W ^ p + W = U ^ p * V + U * V ^ p) :
    (x₂ ^ p * U + x₃ ^ p * V + (x₂ * x₃) ^ p * W) + (x₂ * x₃ * W) ^ p =
      U * (x₂ * (1 + x₃ * V)) ^ p + V * (x₃ * (1 + x₂ * U)) ^ p := by
  simp only [mul_pow, add_pow_char, one_pow]
  linear_combination x₂ ^ p * x₃ ^ p * hW

/-- **Example 11.54.7, part 1, with `θ`** (Volume 9 of the handbook). With `θ = A / B` and `B ≠ 0`, `b₂ + (x₂ x₃ W) ^ p = B ^ p (U θ ^ p + V)`, and with `θ' = B / A` and `A ≠ 0`, it is `A ^ p (U + V θ' ^ p)`. -/
theorem b2_identity_theta (hW : W ^ p + W = U ^ p * V + U * V ^ p) :
    (x₃ * (1 + x₂ * U) ≠ 0 →
      (x₂ ^ p * U + x₃ ^ p * V + (x₂ * x₃) ^ p * W) + (x₂ * x₃ * W) ^ p =
        (x₃ * (1 + x₂ * U)) ^ p * (U * (x₂ * (1 + x₃ * V) / (x₃ * (1 + x₂ * U))) ^ p + V)) ∧
    (x₂ * (1 + x₃ * V) ≠ 0 →
      (x₂ ^ p * U + x₃ ^ p * V + (x₂ * x₃) ^ p * W) + (x₂ * x₃ * W) ^ p =
        (x₂ * (1 + x₃ * V)) ^ p * (U + V * (x₃ * (1 + x₂ * U) / (x₂ * (1 + x₃ * V))) ^ p)) := by
  rw [b2_identity hW]
  refine ⟨fun hB => ?_, fun hA => ?_⟩
  · rw [div_pow]
    have h : (x₃ * (1 + x₂ * U)) ^ p ≠ 0 := pow_ne_zero _ hB
    have key : (x₃ * (1 + x₂ * U)) ^ p * ((x₂ * (1 + x₃ * V)) ^ p / (x₃ * (1 + x₂ * U)) ^ p) =
        (x₂ * (1 + x₃ * V)) ^ p := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ h]
    linear_combination (-U) * key
  · rw [div_pow]
    have h : (x₂ * (1 + x₃ * V)) ^ p ≠ 0 := pow_ne_zero _ hA
    have key : (x₂ * (1 + x₃ * V)) ^ p * ((x₃ * (1 + x₂ * U)) ^ p / (x₂ * (1 + x₃ * V)) ^ p) =
        (x₃ * (1 + x₂ * U)) ^ p := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ h]
    linear_combination (-V) * key

omit hp [CharP E p] in
/-- **Example 11.54.7, part 2, and Exercise 2** (Volume 9 of the handbook). Let `θ B = A`. Then `x₂ (1 + x₃ V - θ x₃ U) = θ x₃`. If `θ x₃ ≠ 0`, the factor is not `0`, and `x₂ = θ x₃ / (1 + x₃ V - θ x₃ U)`. -/
theorem b2_x2_eq {θ : E} (hθ : θ * (x₃ * (1 + x₂ * U)) = x₂ * (1 + x₃ * V)) :
    x₂ * (1 + x₃ * V - θ * x₃ * U) = θ * x₃ ∧
      (θ * x₃ ≠ 0 → x₂ = θ * x₃ / (1 + x₃ * V - θ * x₃ * U)) := by
  have h1 : x₂ * (1 + x₃ * V - θ * x₃ * U) = θ * x₃ := by linear_combination -hθ
  refine ⟨h1, fun h0 => ?_⟩
  have hne : 1 + x₃ * V - θ * x₃ * U ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact h0 h1.symm
  rw [eq_div_iff hne, h1]

omit hp [CharP E p] in
/-- **Example 11.54.7, part 2, `E' = F'₁(θ, x₃)`** (Volume 9 of the handbook). Let `U, V ∈ F`, `A = x₂ (1 + x₃ V) ≠ 0`, `B = x₃ (1 + x₂ U) ≠ 0` and `θ = A / B`. Then `F(x₂, x₃) = F(θ, x₃)`. -/
theorem b2_adjoin {F : Type*} [Field F] [Algebra F E] (hU : U ∈ Set.range (algebraMap F E))
    (hV : V ∈ Set.range (algebraMap F E)) (hA : x₂ * (1 + x₃ * V) ≠ 0)
    (hB : x₃ * (1 + x₂ * U) ≠ 0) :
    IntermediateField.adjoin F {x₂, x₃} =
      IntermediateField.adjoin F {x₂ * (1 + x₃ * V) / (x₃ * (1 + x₂ * U)), x₃} := by
  set θ := x₂ * (1 + x₃ * V) / (x₃ * (1 + x₂ * U)) with hθdef
  have hθ : θ * (x₃ * (1 + x₂ * U)) = x₂ * (1 + x₃ * V) := div_mul_cancel₀ _ hB
  have hx3 : x₃ ≠ 0 := left_ne_zero_of_mul hB
  have hθ0 : θ ≠ 0 := div_ne_zero hA hB
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hθm : θ ∈ IntermediateField.adjoin F {θ, x₃} := IntermediateField.subset_adjoin F _ (by simp)
    have hx3m : x₃ ∈ IntermediateField.adjoin F {θ, x₃} := IntermediateField.subset_adjoin F _ (by simp)
    have hUm := IntermediateField.algebraMap_mem (IntermediateField.adjoin F {θ, x₃}) u
    have hVm := IntermediateField.algebraMap_mem (IntermediateField.adjoin F {θ, x₃}) v
    rintro x (rfl | rfl)
    · rw [(b2_x2_eq hθ).2 (mul_ne_zero hθ0 hx3)]
      exact div_mem (mul_mem hθm hx3m)
        (sub_mem (add_mem (one_mem _) (mul_mem hx3m hVm)) (mul_mem (mul_mem hθm hx3m) hUm))
    · exact hx3m
  · rw [IntermediateField.adjoin_le_iff]
    have hx2m : x₂ ∈ IntermediateField.adjoin F {x₂, x₃} := IntermediateField.subset_adjoin F _ (by simp)
    have hx3m : x₃ ∈ IntermediateField.adjoin F {x₂, x₃} := IntermediateField.subset_adjoin F _ (by simp)
    have hUm := IntermediateField.algebraMap_mem (IntermediateField.adjoin F {x₂, x₃}) u
    have hVm := IntermediateField.algebraMap_mem (IntermediateField.adjoin F {x₂, x₃}) v
    rintro x (rfl | rfl)
    · exact div_mem (mul_mem hx2m (add_mem (one_mem _) (mul_mem hx3m hVm)))
        (mul_mem hx3m (add_mem (one_mem _) (mul_mem hx2m hUm)))
    · exact hx3m

variable {R M : Type*} [CommRing R] [Algebra R E] [AddCommGroup M] [Module E M] [Module R M]

/-- **Example 11.54.7, part 3, `db₂`** (Volume 9 of the handbook). If `W ^ p + W = U ^ p V + U V ^ p`, then `db₂ = A ^ p dU + B ^ p dV`. -/
theorem derivation_b2 (D : Derivation R E M) (hW : W ^ p + W = U ^ p * V + U * V ^ p) :
    D (x₂ ^ p * U + x₃ ^ p * V + (x₂ * x₃) ^ p * W) =
      (x₂ * (1 + x₃ * V)) ^ p • D U + (x₃ * (1 + x₂ * U)) ^ p • D V := by
  have hDW := T7LineField.derivation_W D hW
  simp only [map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero,
    add_zero, hDW, mul_pow, add_pow_char, one_pow]
  module

omit hp in
/-- **Example 11.54.7, part 3, `dg`** (Volume 9 of the handbook). For `g = U θ ^ p + V`, `dg = θ ^ p dU + dV`, and for `g' = U + V θ' ^ p`, `dg' = dU + θ' ^ p dV`. -/
theorem derivation_b2_g (D : Derivation R E M) (θ θ' : E) :
    D (U * θ ^ p + V) = θ ^ p • D U + D V ∧ D (U + V * θ' ^ p) = D U + θ' ^ p • D V := by
  constructor
  · rw [map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero, zero_add]
  · rw [map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero, zero_add]

/-- **Example 11.54.7, part 3, `b₂ ∉ E' ^ p` and `g ∉ E' ^ p`** (Volume 9 of the handbook). Let `D` be a derivation with `D U = 1` and `D V = 0`, and let `D'` be a derivation with `D' U = 0` and `D' V = 1` (their existence is a hypothesis). If `A ≠ 0`, then `b₂` is not a `p`-th power, and `g = U θ ^ p + V` is not a `p`-th power. -/
theorem b2_not_pow (D D' : Derivation R E E) (hDU : D U = 1) (hDV : D V = 0) (hD'U : D' U = 0)
    (hD'V : D' V = 1) (hW : W ^ p + W = U ^ p * V + U * V ^ p) (hA : x₂ * (1 + x₃ * V) ≠ 0)
    (θ c : E) :
    c ^ p ≠ x₂ ^ p * U + x₃ ^ p * V + (x₂ * x₃) ^ p * W ∧ c ^ p ≠ U * θ ^ p + V := by
  constructor
  · intro hc
    have h := derivation_b2 D (x₂ := x₂) (x₃ := x₃) hW
    rw [← hc, T7RationalFields.derivation_pow_eq_zero, hDU, hDV, smul_zero, add_zero,
      smul_eq_mul, mul_one] at h
    exact pow_ne_zero p hA h.symm
  · intro hc
    have h := (derivation_b2_g D' (U := U) (V := V) θ θ).1
    rw [← hc, T7RationalFields.derivation_pow_eq_zero, hD'U, hD'V, smul_zero, zero_add] at h
    exact zero_ne_one h

end B2

/-! ### The element `b₃` (Proposition 11.54.8) -/

section B3

variable {E : Type*} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]

/-- **Proposition 11.54.8, parts 1 and 3** (Volume 9 of the handbook). `θ ^ p = x₂ ^ (3p) + x₃ ^ (3p)` for `θ = x₂ ^ 3 + x₃ ^ 3`. -/
theorem theta_pow (x₂ x₃ : E) : (x₂ ^ 3 + x₃ ^ 3) ^ p = x₂ ^ (3 * p) + x₃ ^ (3 * p) := by
  rw [add_pow_char, ← pow_mul, ← pow_mul]

variable {R M : Type*} [CommRing R] [Algebra R E] [AddCommGroup M] [Module E M] [Module R M]

omit hp in
/-- **Proposition 11.54.8, part 1, `db₃`** (Volume 9 of the handbook). `db₃ = dU + θ ^ p dV`. -/
theorem derivation_b3 (D : Derivation R E M) (U V θ : E) :
    D (U + θ ^ p * V) = D U + θ ^ p • D V := by
  rw [map_add, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero, add_zero]

omit hp in
/-- **Proposition 11.54.8, part 1, `b₃ ∉ E' ^ p`** (Volume 9 of the handbook). Let `D` be a derivation with `D U = 1` and `D V = 0` (its existence is a hypothesis). Then `b₃ = U + θ ^ p V` is not a `p`-th power. -/
theorem b3_not_pow (D : Derivation R E E) {U V : E} (hU : D U = 1) (hV : D V = 0) (θ c : E) :
    c ^ p ≠ U + θ ^ p * V := by
  intro hc
  have h := derivation_b3 D U V θ
  rw [← hc, T7RationalFields.derivation_pow_eq_zero, hU, hV, smul_zero, add_zero] at h
  exact zero_ne_one h

omit hp in
/-- A derivation that kills `b` kills each element `∑ c_i ^ p b ^ i` of `E' ^ p [b] = E' ^ p (b)`. -/
theorem derivation_eq_zero_of_poly (D : Derivation R E M) {b : E} (hb : D b = 0) (s : Finset ℕ)
    (c : ℕ → E) : D (∑ i ∈ s, c i ^ p * b ^ i) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hb, T7RationalFields.derivation_pow_eq_zero]
  simp

/-- **Proposition 11.54.8, part 2, and Exercise 5, part 1, `p ∣ β`** (Volume 9 of the handbook). Let `∂` be a `K`-derivation of `E` with `∂ y = 1`, let `y ≠ 0`, `0 ≠ g ∈ K` and `β ∈ ℤ`. If `∂ (g y ^ β) = 0`, then `p ∣ β`. -/
theorem dvd_of_derivation_zpow {K : Type*} [Field K] [Algebra K E] (D : Derivation K E E) {y : E}
    (hy : D y = 1) (hy0 : y ≠ 0) {g : K} (hg : g ≠ 0) {β : ℤ}
    (h : D (algebraMap K E g * y ^ β) = 0) : (p : ℤ) ∣ β := by
  obtain ⟨j', hj'⟩ := corollary4_shift β hp.out.one_lt.le
  set n := (β + p * j').toNat with hn_def
  have hn : ((n : ℕ) : ℤ) = β + p * j' := Int.toNat_of_nonneg hj'
  have hprod : algebraMap K E g * y ^ β * (y ^ j') ^ p = algebraMap K E g * y ^ n := by
    have h1 : (y ^ j') ^ p = y ^ ((p * j' : ℕ) : ℤ) := by
      rw [zpow_natCast, ← pow_mul, mul_comm]
    rw [h1, mul_assoc, ← zpow_add₀ hy0, ← zpow_natCast y n, hn]
    push_cast
    rfl
  have hD : D (algebraMap K E g * y ^ n) = 0 := by
    rw [← hprod, Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, h, smul_zero,
      smul_zero, add_zero]
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, Derivation.leibniz_pow,
    hy, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, mul_one] at hD
  have hg' : algebraMap K E g ≠ 0 := (_root_.map_ne_zero _).2 hg
  have hn0 : (n : E) = 0 := by
    rcases mul_eq_zero.1 hD with h | h
    · exact absurd h hg'
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ hy0)
  have hpn : p ∣ n := (CharP.cast_eq_zero_iff E p n).1 hn0
  have : (p : ℤ) ∣ β + p * j' := by
    rw [← hn]
    exact Int.natCast_dvd_natCast.2 hpn
  exact (dvd_add_left (dvd_mul_right (p : ℤ) j')).1 this

/-- **Proposition 11.54.8, part 2, `p ∣ β`** (Volume 9 of the handbook). Let `U, V ∈ K`, and let `∂` be a `K`-derivation of `E' = K(y)` with `∂ y = 1` (the derivation `∂/∂y`, whose existence is a hypothesis). Let `f = ∑ c_i ^ p b₃ ^ i ∈ E' ^ p (b₃)` be `g y ^ β` with `0 ≠ g ∈ K`. Then `p ∣ β`. -/
theorem proposition8_dvd {K : Type*} [Field K] [Algebra K E] (D : Derivation K E E) {y : E}
    (hy : D y = 1) (hy0 : y ≠ 0) {U V : E} (hU : U ∈ Set.range (algebraMap K E))
    (hV : V ∈ Set.range (algebraMap K E)) (θ : E) (s : Finset ℕ) (c : ℕ → E) {g : K} (hg : g ≠ 0)
    {β : ℤ} (hf : ∑ i ∈ s, c i ^ p * (U + θ ^ p * V) ^ i = algebraMap K E g * y ^ β) :
    (p : ℤ) ∣ β := by
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  have hb : D (algebraMap K E u + θ ^ p * algebraMap K E v) = 0 := by
    rw [derivation_b3, Derivation.map_algebraMap, Derivation.map_algebraMap, smul_zero, add_zero]
  refine dvd_of_derivation_zpow D hy hy0 hg ?_
  rw [← hf]
  exact derivation_eq_zero_of_poly D hb s c

omit [CharP E p] hp in
/-- **Proposition 11.54.8, part 2, the comparison of coefficients** (Volume 9 of the handbook). Let `v₀, v₁, v₂` (the forms `dU, dV, ω`) be linearly independent, and let `a v₀ + b v₁ + c v₂ = λ (v₀ + t v₁)` with `λ ≠ 0` (this is `dg = λ y ^ (-β) db₃` with `t = θ ^ p`). Then `a ≠ 0`, `t = b / a` and `c = 0`. -/
theorem coeff_compare {M' : Type*} [AddCommGroup M'] [Module E M'] {v : Fin 3 → M'}
    (hv : LinearIndependent E v) {a b c l t : E} (hl : l ≠ 0)
    (h : a • v 0 + b • v 1 + c • v 2 = l • (v 0 + t • v 1)) : a ≠ 0 ∧ t = b / a ∧ c = 0 := by
  have hsum : ∑ i, ![a - l, b - l * t, c] i • v i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    calc (a - l) • v 0 + (b - l * t) • v 1 + c • v 2
        = a • v 0 + b • v 1 + c • v 2 - l • (v 0 + t • v 1) := by module
      _ = 0 := sub_eq_zero.2 h
  have h' := Fintype.linearIndependent_iff.1 hv _ hsum
  have ha : a = l := sub_eq_zero.1 (by simpa using h' 0)
  have hb : b = l * t := sub_eq_zero.1 (by simpa using h' 1)
  have hc : c = 0 := by simpa using h' 2
  refine ⟨ha ▸ hl, ?_, hc⟩
  rw [ha, hb, mul_div_cancel_left₀ _ hl]

omit hp in
/-- **Proposition 11.54.8, `3 ≠ 0`** (Volume 9 of the handbook). In characteristic `p ≥ 5`, `3 ≠ 0`. -/
theorem three_ne_zero_of_five_le (hp5 : 5 ≤ p) : (3 : E) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : E) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff E p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

omit hp in
/-- **Proposition 11.54.8, part 2, three distinct roots** (Volume 9 of the handbook). For `p ≥ 5` and `θ ≠ 0` the polynomial `X ^ 3 - θ` is separable, so `θ - x₂ ^ 3` has three distinct roots and is not a cube in `L(x₂)`. -/
theorem cubic_separable (hp5 : 5 ≤ p) {θ : E} (hθ : θ ≠ 0) : (X ^ 3 - C θ : E[X]).Separable :=
  separable_X_pow_sub_C θ (by exact_mod_cast three_ne_zero_of_five_le hp5) hθ

omit [CharP E p] hp in
/-- **Proposition 11.54.8, part 2, the cubic is smooth** (Volume 9 of the handbook). If `3 ≠ 0` and `θ ≠ 0`, the partial derivatives `3 X ^ 2`, `3 x₂ ^ 2` and `-3 θ Z ^ 2` of `X ^ 3 + x₂ ^ 3 - θ Z ^ 3` have no common zero other than `0`. So the projective curve `X ^ 3 + x₂ ^ 3 = θ Z ^ 3` is smooth. Its genus `1` and the contradiction with `L(C) ≅ L(y)` are not in Lean. -/
theorem fermat_cubic_smooth (h3 : (3 : E) ≠ 0) {θ : E} (hθ : θ ≠ 0) {X Y Z : E}
    (hX : 3 * X ^ 2 = 0) (hY : 3 * Y ^ 2 = 0) (hZ : -3 * θ * Z ^ 2 = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have h3' : (-3 : E) * θ ≠ 0 := mul_ne_zero (neg_ne_zero.2 h3) hθ
  exact ⟨pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 hX).resolve_left h3),
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 hY).resolve_left h3),
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 hZ).resolve_left h3')⟩

end B3

end T7AbhyankarSubfield

end Singularity
