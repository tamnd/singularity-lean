/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5NoImmediateSqrt

/-!
# Target T5, Part T5-R: the Artin-Schreier step of Proposition 9.21.12

This module is part of Target T5 (issue #678), Part T5-R. It splits the open statement
`Singularity.T5AlgMaxSplit.ArtinSchreierReduction k` (Proposition 9.21.12 of the handbook, with
Proposition 9.21.11 and Lemma 9.21.3) into a smaller open statement and a proved last step.

The proof of Proposition 9.21.12 has two parts. The first part uses a Sylow `2`-subgroup of a
Galois group and the tame extensions of odd degree (Proposition 9.21.11) to find an immediate Galois
extension of degree `2` of some `L_Γ`. The second part says that in characteristic `2` such an
extension is an Artin-Schreier extension: if `z² + p z + q = 0` with `p ≠ 0`, then `y = z / p` has
`φ(y) = y² + y = q / p²`. This module proves the second part for the fields `C_Δ`.

* `QuadraticReduction k` is the first part, for `C_Δ`: if `b ∈ H \ C_{Γ₀}` is separable over
  `C_{Γ₀}`, then for some `Δ` of odd index there are `p, q ∈ C_Δ` with `p ≠ 0` and an element `z`
  with `z² + p z + q = 0` and no best approximation in `C_Δ`. By Lemma 9.21.3, no best
  approximation is the same as an immediate extension `C_Δ(z)/C_Δ` of degree `2`. This statement is
  not proved here.

## Main results

* `noBestApprox_affine`: the property `NoBestApprox F z` is kept by `z ↦ a z + c` with `a, c ∈ F`
  and `a ≠ 0`.
* `exists_artinSchreier_of_quadratic`: **the last step of Proposition 9.21.12.** A root `z` of
  `X² + p X + q` with `p ≠ 0` and no best approximation in `F` gives `y = z / p` with `φ(y) ∈ F` and
  no best approximation in `F`.
* `exists_quadratic_of_natDegree_eq_two`: in characteristic `2`, an element that is separable of
  degree `2` over a subfield is a root of some `X² + p X + q` with `p ≠ 0`.
* `artinSchreier_of_natDegree_eq_two`: the conclusion of `ArtinSchreierReduction k` for each `b` of
  degree `2` over `C_{Γ₀}` (with `Δ = Γ₀`, so the Sylow argument is not needed).
* `artinSchreierReduction_of_quadraticReduction`: `ArtinSchreierReduction k` from
  `QuadraticReduction k`.
* `algMaxStatement_of_quadraticReduction`: Corollary 9.31.7 from the one open statement
  `QuadraticReduction`.

Target T5 is not proved.
-/

namespace Singularity.T5ArtinSchreierStep

open HahnSeries Polynomial
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoAlgMax
  Singularity.T5HenselInClosure Singularity.T5AlgMaxSplit Singularity.T5NoImmediateSqrt

variable {k : Type*} [Field k]

/-! ### The Artin-Schreier substitution -/

/-- If `ν(z - F)` has no largest element, then `ν(a z + c - F)` has no largest element, for
`a, c ∈ F` with `a ≠ 0`. The map `z ↦ a z + c` adds `ν(a)` to the values. -/
theorem noBestApprox_affine {F : Subfield (HahnSeries ℝ k)} {z a c : HahnSeries ℝ k}
    (ha : a ∈ F) (ha0 : a ≠ 0) (hc : c ∈ F) (hz : NoBestApprox F z) :
    NoBestApprox F (a * z + c) := by
  intro e he
  obtain ⟨e', he', hlt⟩ := hz (a⁻¹ * (e - c)) (mul_mem (inv_mem ha) (sub_mem he hc))
  refine ⟨a * e' + c, add_mem (mul_mem ha he') hc, ?_⟩
  have h1 : a * z + c - e = a * (z - a⁻¹ * (e - c)) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    ring
  have h2 : a * z + c - (a * e' + c) = a * (z - e') := by ring
  rw [h1, h2, orderTop_mul, orderTop_mul]
  exact WithTop.add_lt_add_left (orderTop_ne_top.2 ha0) hlt

/-- If `z² + p z + q = 0` with `p ≠ 0`, then `φ(z / p) = -q / p²`. -/
theorem phi_inv_mul {z p q : HahnSeries ℝ k} (hp0 : p ≠ 0) (hz : z ^ 2 + p * z + q = 0) :
    phi (p⁻¹ * z) = -(p⁻¹ * p⁻¹ * q) := by
  have hpp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp0
  unfold phi
  linear_combination (p⁻¹ * p⁻¹) * hz - (p⁻¹ * z) * hpp

/-- **The last step of Proposition 9.21.12.** Let `z² + p z + q = 0` with `p, q ∈ F` and `p ≠ 0`,
and let `ν(z - F)` have no largest element. Then `y = z / p` has `φ(y) ∈ F`, and `ν(y - F)` has no
largest element. -/
theorem exists_artinSchreier_of_quadratic {F : Subfield (HahnSeries ℝ k)}
    {z p q : HahnSeries ℝ k} (hp : p ∈ F) (hp0 : p ≠ 0) (hq : q ∈ F)
    (hz : z ^ 2 + p * z + q = 0) (hb : NoBestApprox F z) :
    ∃ y : HahnSeries ℝ k, phi y ∈ F ∧ NoBestApprox F y := by
  refine ⟨p⁻¹ * z, ?_, ?_⟩
  · rw [phi_inv_mul hp0 hz]
    exact neg_mem (mul_mem (mul_mem (inv_mem hp) (inv_mem hp)) hq)
  · have h := noBestApprox_affine (inv_mem hp) (inv_ne_zero hp0) (zero_mem F) hb
    rwa [add_zero] at h

/-! ### Separable elements of degree `2` -/

/-- In characteristic `2`, an element `b` that is separable over `F` with a minimal polynomial of
degree `2` is a root of `X² + p X + q` for some `p, q ∈ F` with `p ≠ 0`. If `p = 0`, the derivative
of the minimal polynomial is `2X = 0`, and the polynomial is not separable. -/
theorem exists_quadratic_of_natDegree_eq_two [CharP k 2] {F : Subfield (HahnSeries ℝ k)}
    {b : HahnSeries ℝ k} (hs : IsSeparable F b) (h2 : (minpoly F b).natDegree = 2) :
    ∃ p ∈ F, ∃ q ∈ F, p ≠ 0 ∧ b ^ 2 + p * b + q = 0 := by
  have : CharP (HahnSeries ℝ k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective 2
  have : CharP F 2 := F.subtype.charP Subtype.val_injective 2
  have hint : IsIntegral F b := hs.isIntegral
  set f := minpoly F b with hfdef
  have hm : f.Monic := minpoly.monic hint
  have hf : f = X ^ 2 + Polynomial.C (f.coeff 1) * X + Polynomial.C (f.coeff 0) := by
    have h := hm.as_sum
    rw [h2] at h
    refine h.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
      zero_add]
    ring
  refine ⟨(f.coeff 1 : HahnSeries ℝ k), (f.coeff 1).2, (f.coeff 0 : HahnSeries ℝ k),
    (f.coeff 0).2, ?_, ?_⟩
  · intro h0
    have h0' : f.coeff 1 = 0 := Subtype.ext h0
    have hd : derivative f ≠ 0 :=
      (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).1 hs
    apply hd
    rw [hf, h0', map_zero, zero_mul, add_zero, derivative_add, derivative_X_pow, derivative_C,
      add_zero, CharP.cast_eq_zero, map_zero, zero_mul]
  · have h := minpoly.aeval F b
    rw [← hfdef, hf] at h
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
    exact h

/-- **The degree `2` case of `ArtinSchreierReduction`.** Let `b ∈ H \ C_{Γ₀}` be separable over
`C_{Γ₀}` with a minimal polynomial of degree `2`. Then `Δ = Γ₀` and some `y` with `φ(y) ∈ C_{Γ₀}`
and no best approximation in `C_{Γ₀}` satisfy the conclusion of `ArtinSchreierReduction k`. The
element `b` has no best approximation, since `b ∈ H` (subtract the leading term). -/
theorem artinSchreier_of_natDegree_eq_two [CharP k 2] {b : HahnSeries ℝ k}
    (hb : b ∈ HD k Gamma0) (hs : IsSeparable (CD k Gamma0) b)
    (h2 : (minpoly (CD k Gamma0) b).natDegree = 2) (hbC : b ∉ CD k Gamma0) :
    ∃ Δ : AddSubgroup ℝ, IsOddIndex Δ ∧
      ∃ y : HahnSeries ℝ k, phi y ∈ CD k Δ ∧ NoBestApprox (CD k Δ) y := by
  obtain ⟨p, hp, q, hq, hp0, hz⟩ := exists_quadratic_of_natDegree_eq_two hs h2
  exact ⟨Gamma0, isOddIndex_gamma0,
    exists_artinSchreier_of_quadratic hp hp0 hq hz (noBestApprox_of_mem_HD le_rfl hb hbC)⟩

/-! ### The open part of Proposition 9.21.12 -/

variable (k) in
/-- **The Sylow part of Proposition 9.21.12 for `C_Δ`.** If `b ∈ H \ C_{Γ₀}` is separable over
`C_{Γ₀}`, then for some `Δ` of odd index there are `p, q ∈ C_Δ` with `p ≠ 0` and an element `z`
with `z² + p z + q = 0` such that `ν(z - C_Δ)` has no largest element. By Lemma 9.21.3 the last
condition says that `C_Δ(z)/C_Δ` is immediate. In the handbook this comes from a Sylow `2`-subgroup
of the Galois group of the normal closure, Proposition 9.21.11 for the fixed field, and a subgroup
of index `2`. This statement is not proved here.
`Singularity.T5OddDegreeExtension.quadraticReduction` proves it for each algebraically closed `k`
of characteristic `2`. -/
def QuadraticReduction : Prop :=
  ∀ b ∈ HD k Gamma0, IsSeparable (CD k Gamma0) b → b ∉ CD k Gamma0 →
    ∃ Δ : AddSubgroup ℝ, IsOddIndex Δ ∧
      ∃ z p q : HahnSeries ℝ k, p ∈ CD k Δ ∧ q ∈ CD k Δ ∧ p ≠ 0 ∧ z ^ 2 + p * z + q = 0 ∧
        NoBestApprox (CD k Δ) z

/-- `ArtinSchreierReduction k` from `QuadraticReduction k`, by the Artin-Schreier substitution. -/
theorem artinSchreierReduction_of_quadraticReduction (h : QuadraticReduction k) :
    ArtinSchreierReduction k := by
  intro b hb hs hbC
  obtain ⟨Δ, hΔ, z, p, q, hp, hq, hp0, hz, hzb⟩ := h b hb hs hbC
  exact ⟨Δ, hΔ, exists_artinSchreier_of_quadratic hp hp0 hq hz hzb⟩

/-- **Corollary 9.31.7 from one open statement.** If `QuadraticReduction k` holds for each
algebraically closed field `k` of characteristic `2`, then `AlgMaxStatement` holds. -/
theorem algMaxStatement_of_quadraticReduction
    (h : ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k], QuadraticReduction k) :
    AlgMaxStatement :=
  algMaxStatement_of_artinSchreierReduction fun k _ _ _ =>
    artinSchreierReduction_of_quadraticReduction (h k)

end Singularity.T5ArtinSchreierStep
