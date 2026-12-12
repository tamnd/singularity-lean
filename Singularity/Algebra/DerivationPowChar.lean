/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationGradings
import Singularity.Algebra.DerivationCompletion
import Singularity.Invariant.LogJacobianCriterion

/-!
# The scaled `p`-th power of a derivation in characteristic `p`

Let `A` be a commutative ring of characteristic `p`, with `p` prime, and let `D` be a derivation of `A` with `D^p = 0`. This file proves the case of the scaling rule for `p`-th powers that the kernel coordinates of a line flow use: if `D y` is a unit, then `((D y)⁻¹ D)^p = 0`. It uses that `D^p` is a derivation in characteristic `p` (`Singularity.powCharDerivation`).

## Main results

* `Singularity.derivation_smul_pow_apply`: `(c D)^n = c^n D^n` when `D c = 0`.
* `Singularity.derivation_eq_smul_of_constants`: let `δ^p = 0` and `δ y = 1` on a field. A derivation `E` that kills the constants of `δ` is `E y • δ`.
* `Singularity.derivation_inv_smul_pow_char_eq_zero`: on a field, `D^p = 0` and `D y ≠ 0` give `((D y)⁻¹ D)^p = 0`.
* `Singularity.derivation_smul_pow_char_eq_zero`: on a domain, `D^p = 0` and `g D y = 1` give `(g D)^p = 0`.

## The proof

On a field, let `D^p = 0` and `D y ≠ 0`. Some iterate `a = D^m y` has `D a ≠ 0` and `D (D a) = 0`. Then `δ = (D a)⁻¹ D` has `δ^p = (D a)^(-p) D^p = 0` and `δ a = 1`. The Taylor formula for `δ` (`Singularity.exists_taylor`) writes each element as `Σ_(i<p) a^i b_i` with `δ b_i = 0`, so a derivation `E` that kills the constants of `δ` is `E a • δ`. The derivation `E = W^p` with `W = (D y)⁻¹ D` kills the constants of `δ`, which are the constants of `D`, and `E y = W^(p-1) 1 = 0`. Since `δ y ≠ 0`, this gives `E a = 0` and `E = 0`. On a domain, the derivation extends to the field of fractions (`Singularity.Algebra.localizationDerivation`), and its `p`-th power, a derivation that kills `A`, is `0` there.

This is the special case of the formula `(g D)^p = g^p D^p + (g D)^(p-1)(g) D` that the kernel coordinates need. The general formula is not proved here.
-/

namespace Singularity

open Finset

section Scale

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

/-- If `D c = 0`, then `(c D)^n = c^n D^n`. -/
theorem derivation_smul_pow_apply {c : A} (hc : D c = 0) (n : ℕ) (a : A) :
    ((c • D).toLinearMap ^ n) a = c ^ n * (D.toLinearMap ^ n) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ' D.toLinearMap, Module.End.mul_apply]
    change (c • D) (c ^ n * (D.toLinearMap ^ n) a) = c ^ (n + 1) * D ((D.toLinearMap ^ n) a)
    rw [Derivation.smul_apply, D.leibniz, D.leibniz_pow, hc]
    simp only [smul_eq_mul]
    ring

end Scale

section Field

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **Derivations that kill the constants.** Let `δ^p = 0` and `δ y = 1` on a field `K`. A derivation `E` of `K` that kills every constant of `δ` is `E y • δ`. -/
theorem derivation_eq_smul_of_constants (δ E : Derivation R K K) (hδ : δ.toLinearMap ^ p = 0)
    {y : K} (hy : δ y = 1) (hE : ∀ a, δ a = 0 → E a = 0) : E = E y • δ := by
  have key : ∀ (F : Derivation R K K) (i : ℕ) (b : K), F b = 0 →
      F (y ^ i * b) = b * ((i : K) * y ^ (i - 1)) * F y := by
    intro F i b hb
    rw [F.leibniz, F.leibniz_pow, hb, smul_zero, zero_add, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    ring
  ext x
  obtain ⟨b, hb, rfl⟩ := exists_taylor δ p hδ hy x
  rw [Derivation.smul_apply, smul_eq_mul, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [key E i (b i) (hE _ (hb i)), key δ i (b i) (hb i), hy]
  ring

omit [CharP K p] in
/-- Some iterate `a = D^m y` of an element with `D y ≠ 0` has `D a ≠ 0` and `D (D a) = 0`, when `D^p = 0`. -/
theorem exists_derivation_ne_zero_of_pow_char (D : Derivation R K K) (hD : D.toLinearMap ^ p = 0)
    {y : K} (hy : D y ≠ 0) : ∃ a : K, D a ≠ 0 ∧ D (D a) = 0 := by
  classical
  have hp2 := hp.out.two_le
  have hex : ∃ n, (D.toLinearMap ^ (n + 2)) y = 0 :=
    ⟨p - 2, by rw [Nat.sub_add_cancel hp2, hD, LinearMap.zero_apply]⟩
  refine ⟨(D.toLinearMap ^ Nat.find hex) y, ?_, ?_⟩
  · intro h
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero, Module.End.one_apply] at h
      exact hy h
    · refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) ?_
      rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega, pow_succ', Module.End.mul_apply]
      exact h
  · have h := Nat.find_spec hex
    rwa [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply] at h

/-- **The scaled `p`-th power on a field.** If `D^p = 0` and `D y ≠ 0`, then `((D y)⁻¹ D)^p = 0`. -/
theorem derivation_inv_smul_pow_char_eq_zero (D : Derivation R K K) (hD : D.toLinearMap ^ p = 0)
    {y : K} (hy : D y ≠ 0) : ((D y)⁻¹ • D).toLinearMap ^ p = 0 := by
  have hp1 := hp.out.one_lt
  obtain ⟨a, ha, haa⟩ := exists_derivation_ne_zero_of_pow_char p D hD hy
  have hc : D (D a)⁻¹ = 0 := by rw [D.leibniz_inv, haa, smul_zero]
  set δ := (D a)⁻¹ • D with hδdef
  have hδ : δ.toLinearMap ^ p = 0 := by
    ext x
    rw [derivation_smul_pow_apply D hc, hD, LinearMap.zero_apply, mul_zero]
  have hδa : δ a = 1 := by
    rw [hδdef, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha]
  set W := (D y)⁻¹ • D with hWdef
  have hWconst : ∀ b, D b = 0 → W b = 0 := fun b hb => by
    rw [hWdef, Derivation.smul_apply, hb, smul_zero]
  set E := powCharDerivation p W
  have hE : ∀ b, δ b = 0 → E b = 0 := by
    intro b hb
    have hDb : D b = 0 := by
      rw [hδdef, Derivation.smul_apply, smul_eq_mul, mul_eq_zero] at hb
      exact hb.resolve_left (inv_ne_zero ha)
    exact derivation_pow_apply_of_eq_zero W (hWconst b hDb) (by omega)
  have hEy : E y = 0 := by
    have hWy : W y = 1 := by rw [hWdef, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy]
    change (W.toLinearMap ^ p) y = 0
    obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    rw [hm, pow_succ, Module.End.mul_apply]
    change (W.toLinearMap ^ (m + 1)) (W y) = 0
    rw [hWy, pow_succ, Module.End.mul_apply]
    change (W.toLinearMap ^ m) (W 1) = 0
    rw [W.map_one_eq_zero, map_zero]
  have hEq := derivation_eq_smul_of_constants p δ E hδ hδa hE
  have hEa : E a = 0 := by
    have h := congrArg (fun F : Derivation R K K => F y) hEq
    simp only [Derivation.smul_apply, smul_eq_mul, hEy] at h
    have hδy : δ y ≠ 0 := by
      rw [hδdef, Derivation.smul_apply, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero ha) hy
    exact (mul_eq_zero.mp h.symm).resolve_right hδy
  ext x
  change E x = 0
  rw [hEq, Derivation.smul_apply, hEa, zero_smul]

end Field

section Domain

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
  (p : ℕ) [hp : Fact p.Prime] [CharP A p]

/-- **The scaled `p`-th power on a domain.** If `D^p = 0` and `g D y = 1`, then `(g D)^p = 0`. -/
theorem derivation_smul_pow_char_eq_zero (D : Derivation R A A) (hD : D.toLinearMap ^ p = 0)
    {y g : A} (hg : g * D y = 1) : (g • D).toLinearMap ^ p = 0 := by
  let K := FractionRing A
  let ι := algebraMap A K
  have hι : Function.Injective ι := IsFractionRing.injective A K
  have : CharP K p := charP_of_injective_algebraMap hι p
  let DK : Derivation R K K := Algebra.localizationDerivation (nonZeroDivisors A) K D
  have hDK : ∀ a, DK (ι a) = ι (D a) := Algebra.localizationDerivation_algebraMap _ K D
  -- the iterates of `DK` and of `ι g • DK` extend those of `D` and of `g • D`
  have hpow : ∀ (c : A) (n : ℕ) (a : A),
      (((ι c) • DK).toLinearMap ^ n) (ι a) = ι (((c • D).toLinearMap ^ n) a) := by
    intro c n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      change (ι c • DK) (ι _) = ι ((c • D) _)
      rw [Derivation.smul_apply, Derivation.smul_apply, hDK, smul_eq_mul, smul_eq_mul, map_mul]
  -- `DK^p` is a derivation that kills `A`, so it is `0`
  have hDKp : DK.toLinearMap ^ p = 0 := by
    have h1 : ∀ a, powCharDerivation p DK (ι a) = 0 := fun a => by
      have h := hpow 1 p a
      simp only [map_one, one_smul] at h
      rw [powCharDerivation_apply, h, hD, LinearMap.zero_apply, map_zero]
    ext x
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
    have hs : ι s ≠ 0 := fun h => nonZeroDivisors.ne_zero s.2 (hι (h.trans (map_zero ι).symm))
    have h2 := congrArg (powCharDerivation p DK) (IsLocalization.mk'_spec K a s)
    rw [Derivation.leibniz, h1, h1, smul_zero, zero_add, smul_eq_mul] at h2
    show powCharDerivation p DK _ = 0
    exact (mul_eq_zero.mp h2).resolve_left hs
  have hDKy : DK (ι y) ≠ 0 := by
    intro h
    have := congrArg ι hg
    rw [map_mul, ← hDK, h, mul_zero, map_one] at this
    exact zero_ne_one this
  have hgK : ι g = (DK (ι y))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [hDK, ← map_mul, hg, map_one])
  have hK := derivation_inv_smul_pow_char_eq_zero p DK hDKp hDKy
  ext a
  apply hι
  rw [← hpow, hgK, hK, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end Domain

end Singularity
