/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.LinearPart
import Singularity.General.G5DegreeP.TraceLemma
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

/-!
# Type (3,1) points: the linear part and the trace along the head curve

This file formalizes note 51, Lemma 1.1, and the trace analogue of note 51, Section 2.4 (Corollary 2.6) for flag adapted points of type `(3,1)`.

**Lemma 1.1.** Let `D` be `p`-closed at a singular point, with `D ^ p = g D`. The linear part `L` satisfies `L ^ p = g(0) L` (`linearPart_pow_mvPowerSeries` of `LinearPart.lean`). If `g(0) ≠ 0`, then `X ^ p - g(0) X` is separable and kills `L`, so `L` is semisimple. If `g(0) = 0`, then `L ^ p = 0`. A Jordan chain of length `r ≥ 2` for an eigenvalue `μ` forces `g(0) = 0`, `μ = 0` and `r ≤ p`. So type `(3,1)` means `L ≃ J₃(0) ⊕ J₁(0)`, and `p ≥ 3`. Lemma 1.1 does not use saturation, and this file does not use it.

**Corollary 2.6.** The setting is the formal setting of `TraceLemma.lean`: `k[[z₁, z₂, z₃, w]]` is `MvPowerSeries (Fin 4) k`, `z₁, z₂, z₃, w` are `X 0, X 1, X 2, X 3`, and the field is given by `F i = D(X i)`. A `(3,1)` flag (note 51, Definition 1.2) is `D(z₁) = a₁₁ z₁ + a₁₂ z₂ + a₁₃ z₃`, `D(z₂) = a₂₂ z₂ + a₂₃ z₃`, `D(z₃) = a₃₃ z₃`, `D(w) = b w` with `a₁₂(0) = a₂₃(0) = 1` (`IsFlagThreeOne`). Here `b` is `a 3 3`, so `flagPsi a i`, `flagOrder a`, `flagCoeff a i` and `traceLeading a` of `TraceLemma.lean` are `ψ_v(x, 0)`, `K`, `c_v` and `(K + 1) c₁ + c₂ + c₃ + c_w` along the head curve `C = V(z₂, z₃, w)`, the `z₁` axis. If `J ⊆ (x ^ K)` and `c ≠ 0` as in note 51, Theorem 2.4, then `K` is the order `flagOrder a` of the restrictions to `C`, and `c_v` is `flagCoeff a v`.

* Target: G5.2 (sub-target of G5).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.9 (the class B points).
* Status: proved, except Lemma 2.5 (see below). The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 51, Lemma 1.1, Definition 1.2, Theorem 2.4, Lemma 2.5 and Corollary 2.6; referee report 51a; note 47, Lemma 6.1; tracking issue #1236.

## Main results

* `isSemisimple_of_pow_eq_smul`, `isNilpotent_or_isSemisimple_of_pow_eq_smul`: an endomorphism with `L ^ p = c L` in characteristic `p` is semisimple if `c ≠ 0`, and nilpotent or semisimple in all cases.
* `eq_zero_of_jordanChain`: a Jordan chain of length `r ≥ 2` for the eigenvalue `μ` gives `c = 0`, `μ = 0`, `L ^ p = 0` and `r ≤ p`.
* `eq_zero_of_typeThreeOne`: a Jordan chain of length 3 for `μ` and an eigenvector for `ν` give `μ = ν = 0`, `L ^ p = 0` and `3 ≤ p`.
* `linearPart_isNilpotent_or_isSemisimple`, `linearPart_eq_zero_of_jordanChain`, `linearPart_eq_zero_of_typeThreeOne`: Lemma 1.1 for the linear part of a `p`-closed derivation of `k[[x₁, ..., x_n]]` on `I / m I`.
* `IsFlagThreeOne`: Definition 1.2 in the coordinates `X 0, X 1, X 2, X 3`.
* `restrictAxis_threeOne_zero`, `restrictAxis_threeOne_eq_zero`, `X_pow_dvd_restrictAxis_threeOne_zero`: along `C`, `D|_C = x ψ₁(x, 0) ∂_x`, the curve `C` is invariant, and `D|_C ∈ x ^ (K + 1) k[[x]] ∂_x` if `ψ₁(x, 0) ∈ (x ^ K)`.
* `coeff_restrictAxis_jacobianTrace_threeOne`: the coefficient of `x ^ n` in `div(D)|_C` is `(n + 1) [x ^ n] ψ₁ + [x ^ n] ψ₂ + [x ^ n] ψ₃ + [x ^ n] ψ_w`, for each `n`.
* `X_pow_dvd_restrictAxis_jacobianTrace_threeOne`, `X_pow_dvd_restrictAxis_jacobianTrace_threeOne_flagOrder`, `coeff_restrictAxis_jacobianTrace_threeOne_flagOrder`: Corollary 2.6. If all `ψ_v(x, 0) ∈ (x ^ K)`, then `div(D)|_C ≡ ((K + 1) c₁ + c₂ + c₃ + c_w) x ^ K` modulo `x ^ (K + 1)`.
* `IsTiePatternThreeOne`, `sum_eq_zero_of_isTiePatternThreeOne`, `not_isTiePatternThreeOne_of_coeff_ne_zero`, `not_isTiePatternThreeOne_of_order_eq`: in the patterns (i) and (ii) of Theorem 2.4 the coefficient is `0`. So if `ord_x div(D)|_C = K`, then `(K, c)` is not a tie pattern.

## Open parts

* Lemma 2.5 is in `DivergenceClass.lean` (`X_pow_dvd_restrictAxis_divergenceIn_sub`), in the sharp form of note 53, Section 5. Here `div` is computed in the parameters of the flag.
* Theorem 2.4 (the blowups) is not formalized. So the step from "not a tie pattern" to "the point ends after `2 + K` blowups" is not formalized.

## References

* Note 51, Sections 1 and 2.4; referee report 51a; note 47, Lemma 6.1.
-/

namespace Singularity.General.G5DegreeP

open Polynomial

/-! ### Lemma 1.1: linear algebra -/

section LinearAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : ℕ} [CharP K p]
  {L : Module.End K V} {c : K}

/-- If `L ^ p = c L` with `c ≠ 0` in characteristic `p`, then `L` is semisimple: `X ^ p - c X` is separable (its derivative is `-c`) and kills `L`. -/
theorem isSemisimple_of_pow_eq_smul (hL : L ^ p = c • L) (hc : c ≠ 0) : L.IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ p - C c * X) ?_ ?_
  · refine Separable.squarefree ?_
    rw [separable_def]
    have hd : derivative (X ^ p - C c * X : K[X]) = -C c := by
      simp [derivative_X_pow, CharP.cast_eq_zero]
    rw [hd]
    refine isCoprime_one_right.of_isCoprime_of_dvd_right ⟨-C c⁻¹, ?_⟩
    rw [neg_mul_neg, ← map_mul, mul_inv_cancel₀ hc, map_one]
  · rw [map_sub, map_pow, map_mul, aeval_X, aeval_C, hL, Algebra.smul_def, sub_self]

/-- **Note 51, Lemma 1.1, first part**: if `L ^ p = c L` in characteristic `p`, then `L` is nilpotent or semisimple. -/
theorem isNilpotent_or_isSemisimple_of_pow_eq_smul (hL : L ^ p = c • L) :
    IsNilpotent L ∨ L.IsSemisimple := by
  by_cases hc : c = 0
  · exact Or.inl ⟨p, by rw [hL, hc, zero_smul]⟩
  · exact Or.inr (isSemisimple_of_pow_eq_smul hL hc)

/-- **Note 51, Lemma 1.1, Jordan blocks**: let `L ^ p = c L` in characteristic `p`, and let `v` start a Jordan chain of length `r ≥ 2` for the eigenvalue `μ`: `(L - μ) ^ (r - 1) v ≠ 0` and `(L - μ) ^ r v = 0`. Then `c = 0`, `μ = 0`, `L ^ p = 0` and `r ≤ p`. -/
theorem eq_zero_of_jordanChain [hp : Fact p.Prime] (hL : L ^ p = c • L) {μ : K} {v : V} {r : ℕ}
    (hr : 2 ≤ r)
    (hv : ((L - algebraMap K (Module.End K V) μ) ^ (r - 1)) v ≠ 0)
    (hv' : ((L - algebraMap K (Module.End K V) μ) ^ r) v = 0) :
    c = 0 ∧ μ = 0 ∧ L ^ p = 0 ∧ r ≤ p := by
  set N := L - algebraMap K (Module.End K V) μ with hN
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have e : s + 2 - 1 = s + 1 := by omega
  rw [e] at hv
  have hNu : N ((N ^ s) v) ≠ 0 := by
    rwa [← Module.End.mul_apply, ← pow_succ']
  have hNNu : N (N ((N ^ s) v)) = 0 := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_two, ← pow_add,
      show 2 + s = s + 2 by ring]
    exact hv'
  set u := (N ^ s) v
  have : Nontrivial V := ⟨⟨_, 0, hNu⟩⟩
  have : CharP (Module.End K V) p :=
    charP_of_injective_algebraMap (algebraMap K (Module.End K V)).injective p
  have hp2 : 2 ≤ p := hp.out.two_le
  have hL' : L = N + algebraMap K (Module.End K V) μ := by rw [hN, sub_add_cancel]
  have hpow : L ^ p = N ^ p + algebraMap K (Module.End K V) (μ ^ p) := by
    rw [hL', add_pow_char_of_commute p (Algebra.commutes μ N).symm, map_pow]
  have hNp : (N ^ p) u = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, p = t + 2 := ⟨p - 2, by omega⟩
    rw [ht, pow_add, Module.End.mul_apply, pow_two, Module.End.mul_apply, hNNu, map_zero]
  -- `L ^ p u = c L u` gives `μ ^ p u = c N u + c μ u`
  have key : μ ^ p • u = c • N u + (c * μ) • u := by
    have h : (L ^ p) u = (c • L) u := by rw [hL]
    rw [hpow, LinearMap.add_apply, hNp, zero_add, Module.algebraMap_end_apply,
      LinearMap.smul_apply, hL', LinearMap.add_apply, Module.algebraMap_end_apply, smul_add,
      smul_smul] at h
    exact h
  -- apply `N`
  have key' : (μ ^ p - c * μ) • N u = 0 := by
    have h := congrArg N key
    rw [map_smul, map_add, map_smul, map_smul, hNNu, smul_zero, zero_add] at h
    rw [sub_smul, h, sub_self]
  have hμ : μ ^ p = c * μ := sub_eq_zero.mp ((smul_eq_zero.mp key').resolve_right hNu)
  have hc : c = 0 := by
    rw [hμ] at key
    have h := eq_sub_of_add_eq key.symm
    rw [sub_self] at h
    exact (smul_eq_zero.mp h).resolve_right hNu
  have hμ0 : μ = 0 := by
    rw [hc, zero_mul] at hμ
    exact (pow_eq_zero_iff hp.out.ne_zero).mp hμ
  have hLp : L ^ p = 0 := by rw [hL, hc, zero_smul]
  refine ⟨hc, hμ0, hLp, ?_⟩
  by_contra hlt
  have hN0 : N = L := by rw [hN, hμ0, map_zero, sub_zero]
  apply hv
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = t + p := ⟨s + 1 - p, by omega⟩
  rw [ht, pow_add, Module.End.mul_apply, hN0, hLp, LinearMap.zero_apply, map_zero]

/-- **Type `(3,1)`** (note 51, Lemma 1.1): let `L ^ p = c L` in characteristic `p`. If `L` has a Jordan block of size 3 for the eigenvalue `μ` (a vector `v` with `(L - μ) ^ 2 v ≠ 0` and `(L - μ) ^ 3 v = 0`) and an eigenvector `w` for the eigenvalue `ν`, then `μ = ν = 0`, `L ^ p = 0` and `p ≥ 3`. So `L ≃ J₃(0) ⊕ J₁(0)`. -/
theorem eq_zero_of_typeThreeOne [hp : Fact p.Prime] (hL : L ^ p = c • L) {μ ν : K} {v w : V}
    (hv : ((L - algebraMap K (Module.End K V) μ) ^ 2) v ≠ 0)
    (hv' : ((L - algebraMap K (Module.End K V) μ) ^ 3) v = 0) (hw : w ≠ 0)
    (hLw : L w = ν • w) :
    μ = 0 ∧ ν = 0 ∧ L ^ p = 0 ∧ 3 ≤ p := by
  obtain ⟨-, hμ, hLp, h3⟩ := eq_zero_of_jordanChain hL (r := 3) (by norm_num) hv hv'
  refine ⟨hμ, ?_, hLp, h3⟩
  have h : ∀ n : ℕ, (L ^ n) w = ν ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hLw, smul_smul, pow_succ]
  have h0 := h p
  rw [hLp, LinearMap.zero_apply] at h0
  exact (pow_eq_zero_iff hp.out.ne_zero).mp ((smul_eq_zero.mp h0.symm).resolve_right hw)

end LinearAlgebra

/-! ### Lemma 1.1 for the linear part of a `p`-closed derivation -/

section Derivation

variable {k σ : Type*} [Field k] {p : ℕ} [CharP k p]
  {D : Derivation k (MvPowerSeries σ k) (MvPowerSeries σ k)} {I : Ideal (MvPowerSeries σ k)}
  (hI : ∀ a ∈ I, D a ∈ I)
  (hm : ∀ a ∈ RingHom.ker (MvPowerSeries.constantCoeff (R := k) (σ := σ)),
    D a ∈ RingHom.ker (MvPowerSeries.constantCoeff (R := k) (σ := σ)))

include hI hm in
/-- **Note 51, Lemma 1.1** for `k[[x₁, ..., x_n]]` in characteristic `p`: the linear part `L` of a `p`-closed derivation `D` on `I / m I` (for `I = m` on `m / m ^ 2`) is nilpotent or semisimple. Saturation is not used. -/
theorem linearPart_isNilpotent_or_isSemisimple (hD : IsPClosedDerivation p D) :
    IsNilpotent (linearPart D I _ hI hm) ∨ (linearPart D I _ hI hm).IsSemisimple := by
  obtain ⟨c, hc⟩ := hD
  exact isNilpotent_or_isSemisimple_of_pow_eq_smul (linearPart_pow_mvPowerSeries hc hI hm)

include hI hm in
/-- **Note 51, Lemma 1.1, Jordan blocks**, for the linear part `L` of a `p`-closed derivation of `k[[x₁, ..., x_n]]`: a Jordan chain of length `r ≥ 2` for the eigenvalue `μ` gives `μ = 0`, `L ^ p = 0` and `r ≤ p`. -/
theorem linearPart_eq_zero_of_jordanChain [Fact p.Prime] (hD : IsPClosedDerivation p D) {μ : k}
    {v : conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff)} {r : ℕ} (hr : 2 ≤ r)
    (hv : ((linearPart D I _ hI hm -
      algebraMap k
        (Module.End k (conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff))) μ) ^ (r - 1)) v ≠ 0)
    (hv' : ((linearPart D I _ hI hm -
      algebraMap k
        (Module.End k (conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff))) μ) ^ r) v = 0) :
    μ = 0 ∧ linearPart D I _ hI hm ^ p = 0 ∧ r ≤ p := by
  obtain ⟨c, hc⟩ := hD
  obtain ⟨-, h⟩ := eq_zero_of_jordanChain (linearPart_pow_mvPowerSeries hc hI hm) hr hv hv'
  exact h

include hI hm in
/-- **Note 51, Lemma 1.1, type `(3,1)`**, for the linear part `L` of a `p`-closed derivation of `k[[x₁, ..., x_n]]`: if `L` has a Jordan block of size 3 for `μ` and an eigenvector for `ν`, then `μ = ν = 0`, `L ^ p = 0` and `p ≥ 3`. So type `(3,1)` means `L ≃ J₃(0) ⊕ J₁(0)` and `p ≥ 3`. -/
theorem linearPart_eq_zero_of_typeThreeOne [Fact p.Prime] (hD : IsPClosedDerivation p D) {μ ν : k}
    {v w : conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff)}
    (hv : ((linearPart D I _ hI hm -
      algebraMap k
        (Module.End k (conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff))) μ) ^ 2) v ≠ 0)
    (hv' : ((linearPart D I _ hI hm -
      algebraMap k
        (Module.End k (conormalSpace k I (RingHom.ker MvPowerSeries.constantCoeff))) μ) ^ 3) v = 0)
    (hw : w ≠ 0)
    (hLw : linearPart D I _ hI hm w = ν • w) :
    μ = 0 ∧ ν = 0 ∧ linearPart D I _ hI hm ^ p = 0 ∧ 3 ≤ p := by
  obtain ⟨c, hc⟩ := hD
  exact eq_zero_of_typeThreeOne (linearPart_pow_mvPowerSeries hc hI hm) hv hv' hw hLw

end Derivation

/-! ### Corollary 2.6: the trace along the head curve -/

section Trace

open MvPowerSeries Finsupp

variable {k : Type*} [Field k]

/-- **A `(3,1)` flag** (note 51, Definition 1.2) in the coordinates `z₁, z₂, z₃, w = X 0, X 1, X 2, X 3`, for the field with `D(X i) = F i`: `D(z₁) = a₁₁ z₁ + a₁₂ z₂ + a₁₃ z₃`, `D(z₂) = a₂₂ z₂ + a₂₃ z₃`, `D(z₃) = a₃₃ z₃`, `D(w) = b w` with `a₁₂(0) = a₂₃(0) = 1`. The index starts at `0`, and `b` is `a 3 3`. -/
structure IsFlagThreeOne (F : Fin 4 → MvPowerSeries (Fin 4) k)
    (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) : Prop where
  eq_zero : F 0 = a 0 0 * X 0 + a 0 1 * X 1 + a 0 2 * X 2
  eq_one : F 1 = a 1 1 * X 1 + a 1 2 * X 2
  eq_two : F 2 = a 2 2 * X 2
  eq_three : F 3 = a 3 3 * X 3
  unit_zero_one : constantCoeff (a 0 1) = 1
  unit_one_two : constantCoeff (a 1 2) = 1

private theorem coeff_single_zero_X_mul {j : Fin 4} (hj : j ≠ 0) (n : ℕ)
    (g : MvPowerSeries (Fin 4) k) : coeff (single 0 n) (X j * g) = 0 :=
  X_dvd_iff.mp (dvd_mul_right _ _) _ (by simp [hj])

private theorem coeff_single_zero_X_zero_mul (n : ℕ) (g : MvPowerSeries (Fin 4) k) :
    coeff (single 0 (n + 1)) (X 0 * g) = coeff (single 0 n) g := by
  rw [add_comm, single_add, X_def, coeff_add_monomial_mul, one_mul]

private theorem coeff_single_zero_zero_X_zero_mul (g : MvPowerSeries (Fin 4) k) :
    coeff (single 0 0) (X 0 * g) = 0 :=
  X_dvd_iff.mp (dvd_mul_right _ _) _ (by simp)

private theorem coeff_single_zero_X_zero_mul_pderiv (n : ℕ) (g : MvPowerSeries (Fin 4) k) :
    coeff (single 0 n) (X 0 * pderiv 0 g) = (n : k) * coeff (single 0 n) g := by
  cases n with
  | zero => rw [coeff_single_zero_zero_X_zero_mul, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [coeff_single_zero_X_zero_mul, coeff_pderiv, ← single_add, single_eq_same, mul_comm]
    push_cast
    ring

private theorem jacobianTrace_threeOne {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) :
    jacobianTrace F = a 0 0 + a 1 1 + a 2 2 + a 3 3 + X 0 * pderiv 0 (a 0 0) +
      X 1 * (pderiv 0 (a 0 1) + pderiv 1 (a 1 1)) +
      X 2 * (pderiv 0 (a 0 2) + pderiv 1 (a 1 2) + pderiv 2 (a 2 2)) +
      X 3 * pderiv 3 (a 3 3) := by
  have h01 : pderiv 0 (X 1 : MvPowerSeries (Fin 4) k) = 0 := pderiv_X_of_ne (by decide)
  have h02 : pderiv 0 (X 2 : MvPowerSeries (Fin 4) k) = 0 := pderiv_X_of_ne (by decide)
  have h12 : pderiv 1 (X 2 : MvPowerSeries (Fin 4) k) = 0 := pderiv_X_of_ne (by decide)
  simp only [jacobianTrace, Fin.sum_univ_four, hF.eq_zero, hF.eq_one, hF.eq_two, hF.eq_three,
    map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self, h01, h02, h12, mul_zero, mul_one]
  ring

/-- **The divergence along the head curve** (note 51, proof of Corollary 2.6). For a `(3,1)` flag the coefficient of `x ^ n` in `div(D)|_C`, with `C = V(z₂, z₃, w)` the `z₁` axis, is `(n + 1) [x ^ n] ψ₁ + [x ^ n] ψ₂ + [x ^ n] ψ₃ + [x ^ n] ψ_w`, with `ψ_v = flagPsi a v` the restriction of `a_vv` to `C`. -/
theorem coeff_restrictAxis_jacobianTrace_threeOne {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) (n : ℕ) :
    PowerSeries.coeff n (restrictAxis (jacobianTrace F)) =
      ((n : k) + 1) * PowerSeries.coeff n (flagPsi a 0) + PowerSeries.coeff n (flagPsi a 1) +
        PowerSeries.coeff n (flagPsi a 2) + PowerSeries.coeff n (flagPsi a 3) := by
  rw [restrictAxis, PowerSeries.coeff_mk, jacobianTrace_threeOne hF]
  simp only [map_add, coeff_single_zero_X_mul (j := 1) (by decide),
    coeff_single_zero_X_mul (j := 2) (by decide), coeff_single_zero_X_mul (j := 3) (by decide),
    coeff_single_zero_X_zero_mul_pderiv, coeff_flagPsi, add_zero]
  ring

/-- **`D|_C = x ψ₁(x, 0) ∂_x`** (note 51, Corollary 2.6): the restriction of `D(z₁)` to the head curve `C` is `x ψ₁`. -/
theorem restrictAxis_threeOne_zero {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) :
    restrictAxis (F 0) = PowerSeries.X * flagPsi a 0 := by
  ext n
  rw [restrictAxis, PowerSeries.coeff_mk, hF.eq_zero, mul_comm (a 0 0), mul_comm (a 0 1),
    mul_comm (a 0 2), map_add, map_add, coeff_single_zero_X_mul (j := 1) (by decide),
    coeff_single_zero_X_mul (j := 2) (by decide), add_zero, add_zero]
  cases n with
  | zero => rw [coeff_single_zero_zero_X_zero_mul, PowerSeries.coeff_zero_X_mul]
  | succ n => rw [coeff_single_zero_X_zero_mul, PowerSeries.coeff_succ_X_mul, coeff_flagPsi]

/-- **The head curve is invariant** (note 51, Definition 1.2): `D(z₂)`, `D(z₃)` and `D(w)` vanish on `C`. -/
theorem restrictAxis_threeOne_eq_zero {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) {i : Fin 4}
    (hi : i ≠ 0) : restrictAxis (F i) = 0 := by
  ext n
  rw [restrictAxis, PowerSeries.coeff_mk, map_zero]
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
  · rw [hF.eq_one, mul_comm (a 1 1), mul_comm (a 1 2), map_add,
      coeff_single_zero_X_mul (by decide), coeff_single_zero_X_mul (by decide), add_zero]
  · rw [hF.eq_two, mul_comm, coeff_single_zero_X_mul (by decide)]
  · rw [hF.eq_three, mul_comm, coeff_single_zero_X_mul (by decide)]

/-- If `ψ_v(x, 0) ∈ (x ^ K)` for all `v`, then `D|_C ∈ x ^ (K + 1) k[[x]] ∂_x` (note 51, Corollary 2.6, the hypothesis of Lemma 2.5). -/
theorem X_pow_dvd_restrictAxis_threeOne_zero {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) {K : ℕ}
    (hK : PowerSeries.X ^ K ∣ flagPsi a 0) : PowerSeries.X ^ (K + 1) ∣ restrictAxis (F 0) := by
  rw [restrictAxis_threeOne_zero hF, pow_succ']
  exact mul_dvd_mul_left _ hK

/-- **Note 51, Corollary 2.6, lower terms**: if `ψ_v(x, 0) ∈ (x ^ K)` for all `v`, then `div(D)|_C ∈ (x ^ K)`. -/
theorem X_pow_dvd_restrictAxis_jacobianTrace_threeOne {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) {K : ℕ}
    (hK : ∀ v, PowerSeries.X ^ K ∣ flagPsi a v) :
    PowerSeries.X ^ K ∣ restrictAxis (jacobianTrace F) := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun n hn => ?_
  rw [coeff_restrictAxis_jacobianTrace_threeOne hF]
  simp only [fun v => PowerSeries.X_pow_dvd_iff.mp (hK v) n hn, mul_zero, add_zero]

/-- **Note 51, Corollary 2.6, with `K = min_v ord ψ_v(x, 0)`**: the coefficient of `x ^ K` in `div(D)|_C` is `traceLeading a = (K + 1) c₁ + c₂ + c₃ + c_w`. -/
theorem coeff_restrictAxis_jacobianTrace_threeOne_flagOrder
    {F : Fin 4 → MvPowerSeries (Fin 4) k} {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k}
    (hF : IsFlagThreeOne F a) {K : ℕ} (hK : flagOrder a = K) :
    PowerSeries.coeff K (restrictAxis (jacobianTrace F)) = traceLeading a := by
  rw [coeff_restrictAxis_jacobianTrace_threeOne hF, traceLeading]
  simp only [flagCoeff, hK, ENat.toNat_natCast]

/-- **Note 51, Corollary 2.6, with `K = min_v ord ψ_v(x, 0)`, lower terms**: `div(D)|_C ∈ (x ^ K)`. -/
theorem X_pow_dvd_restrictAxis_jacobianTrace_threeOne_flagOrder
    {F : Fin 4 → MvPowerSeries (Fin 4) k} {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k}
    (hF : IsFlagThreeOne F a) {K : ℕ} (hK : flagOrder a = K) :
    PowerSeries.X ^ K ∣ restrictAxis (jacobianTrace F) :=
  X_pow_dvd_restrictAxis_jacobianTrace_threeOne hF fun v =>
    PowerSeries.X_pow_dvd_iff.mpr fun n hn => PowerSeries.coeff_of_lt_order _
      (lt_of_lt_of_le (by rw [hK]; exact_mod_cast hn) (flagOrder_le a v))

/-- **The tie patterns of note 51, Theorem 2.4**, for `(K mod p, c)` with `c = (c₁, c₂, c₃, c_w)` (index from `0`): `c₃ = c_w = 0`, `c₁ ≠ 0` and either (i) `K ≡ -1` and `c₂ = 0`, or (ii) `K ≡ -1/2` and `c₂ = -c₁/2`. The congruence of (ii) is multiplied by `2`. -/
def IsTiePatternThreeOne (K : ℕ) (c : Fin 4 → k) : Prop :=
  c 2 = 0 ∧ c 3 = 0 ∧ c 0 ≠ 0 ∧
    (((K : k) + 1 = 0 ∧ c 1 = 0) ∨ (2 * (K : k) + 1 = 0 ∧ 2 * c 1 + c 0 = 0))

/-- **Note 51, Corollary 2.6, the patterns**: in both patterns (i) and (ii), `(K + 1) c₁ + c₂ + c₃ + c_w = 0`. -/
theorem sum_eq_zero_of_isTiePatternThreeOne {K : ℕ} {c : Fin 4 → k}
    (h : IsTiePatternThreeOne K c) : ((K : k) + 1) * c 0 + c 1 + c 2 + c 3 = 0 := by
  obtain ⟨h2, h3, -, ⟨hK, h1⟩ | ⟨hK, h1⟩⟩ := h
  · exact sum_eq_zero_of_isExceptionalPattern ⟨h3, Or.inl ⟨hK, h1, h2⟩⟩
  · exact sum_eq_zero_of_isExceptionalPattern ⟨h3, Or.inr (Or.inl ⟨hK, h1, h2⟩)⟩

/-- **Note 51, Corollary 2.6, the test**: for a `(3,1)` flag, if the coefficient of `x ^ K` in `div(D)|_C` is not zero, then `(K, c)` with `c_v = [x ^ K] ψ_v(x, 0)` is not a tie pattern of Theorem 2.4. -/
theorem not_isTiePatternThreeOne_of_coeff_ne_zero {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) {K : ℕ}
    (ht : PowerSeries.coeff K (restrictAxis (jacobianTrace F)) ≠ 0) :
    ¬ IsTiePatternThreeOne K fun v => PowerSeries.coeff K (flagPsi a v) := by
  intro h
  rw [coeff_restrictAxis_jacobianTrace_threeOne hF] at ht
  exact ht (sum_eq_zero_of_isTiePatternThreeOne h)

/-- **Note 51, Corollary 2.6, the test, order form**: for a `(3,1)` flag, if `ord_x div(D)|_C = K`, then `(K, c)` with `c_v = [x ^ K] ψ_v(x, 0)` is not a tie pattern of Theorem 2.4. -/
theorem not_isTiePatternThreeOne_of_order_eq {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) {K : ℕ}
    (ht : (restrictAxis (jacobianTrace F)).order = K) :
    ¬ IsTiePatternThreeOne K fun v => PowerSeries.coeff K (flagPsi a v) :=
  not_isTiePatternThreeOne_of_coeff_ne_zero hF (PowerSeries.order_eq_nat.mp ht).1

end Trace

end Singularity.General.G5DegreeP
