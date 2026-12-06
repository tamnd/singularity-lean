/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Lagrange interpolation along a shifted line

This file is a step to Target T5 (milestone S13, issue #678). It proves the algebraic cores of Proposition 5.1, part 1, Lemma 6.1 and Proposition 6.2, part 1, of the note "tstar" (rational Krasner towers), with the repairs of its referee report. The results are general facts on polynomials over a field, with no valuation.

Let `s` be a finite set of points of a field `K`, let `b ∈ s` and let `π ∈ K`. Put `d_β = ∏_{γ ∈ s, γ ≠ β} (β - γ)` and `u(Y) = ∏_{γ ∈ s, γ ≠ b} (1 + (π/(b - γ)) Y)`.

## Main definitions

* `nodalDiff s β`: the number `d_β = ∏_{γ ∈ s, γ ≠ β} (β - γ)`. It is the value at `β` of the derivative of `∏_{γ ∈ s} (X - γ)`.
* `shiftProd t b π`: the polynomial `∏_{γ ∈ t} (1 + (π/(b - γ)) Y)`. For `t = s ∖ {b}` it is the polynomial `u(Y)` of Proposition 5.1 of the note.
* `integralLifts R K`: the polynomials over `K` whose coefficients are integral over `R`.

## Main results

* `prod_comp_shift`: **Proposition 5.1, part 1, of the note.** `∏_{γ ∈ s} (b + πY - γ) = π d_b Y u(Y)`.
* `lagrange_comp_shift`: **Lemma 6.1 of the note.** For a polynomial `H` of degree less than `|s|`, `H(b + πY) = H(b) u(Y) + Σ_{β ≠ b} H(β) (d_b/d_β) (π/(b - β)) Y ∏_{γ ≠ b, β} (1 + (π/(b - γ)) Y)`. The factor `d_b/d_β` is the factor `v/σ_β(v)` of the note, so the lemma needs no embeddings.
* `isIntegral_coeff_comp_shift`: **Proposition 6.2, part 1, of the note, the algebraic core.** If the values `H(β)`, the ratios `d_b/d_β` and the numbers `π/(b - γ)` are integral over `R`, then every coefficient of `H(b + πY)` is integral over `R`.
* `isIntegral_aeval_of_isIntegral_aeval`: the conjugates in the note without embeddings. Let `Φ` be monic and irreducible over `F` with the roots `b` and `β`. If `H(b)` is integral over `R`, then `H(β)` is integral over `R`.

## References

* The note "tstar" of the Target T5 research (rational Krasner towers): Proposition 5.1, Lemma 6.1 and Proposition 6.2, with its referee report.
-/

open Polynomial Finset

namespace Singularity.Algebra

section Shift

variable {K : Type*} [Field K] [DecidableEq K]

/-- **The number `d_β`.** The product `∏_{γ ∈ s, γ ≠ β} (β - γ)`. -/
def nodalDiff (s : Finset K) (β : K) : K :=
  ∏ γ ∈ s.erase β, (β - γ)

/-- **The polynomial `∏_{γ ∈ t} (1 + (π/(b - γ)) Y)`.** For `t = s ∖ {b}` it is the polynomial `u(Y)` of Proposition 5.1 of the note "tstar". -/
noncomputable def shiftProd (t : Finset K) (b π : K) : K[X] :=
  ∏ γ ∈ t, (1 + C (π / (b - γ)) * X)

omit [DecidableEq K] in
theorem eval_zero_shiftProd (t : Finset K) (b π : K) : (shiftProd t b π).eval 0 = 1 := by
  simp [shiftProd, eval_prod]

omit [DecidableEq K] in
theorem coeff_zero_shiftProd (t : Finset K) (b π : K) : (shiftProd t b π).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_shiftProd]

theorem nodalDiff_ne_zero {s : Finset K} {β : K} : nodalDiff s β ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hγ => sub_ne_zero.mpr (ne_of_mem_erase hγ).symm

omit [DecidableEq K] in
/-- One factor of the shift: `b + πY - γ = (b - γ)(1 + (π/(b - γ)) Y)` for `γ ≠ b`. -/
theorem shift_sub_eq {b γ : K} (π : K) (hγ : γ ≠ b) :
    C b + C π * X - C γ = C (b - γ) * (1 + C (π / (b - γ)) * X) := by
  have h : b - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ h, C_sub]
  ring

omit [DecidableEq K] in
/-- The product of the factors `b + πY - γ` over `γ ∈ t` with `b ∉ t`. -/
theorem prod_shift_sub_eq {t : Finset K} {b : K} (π : K) (hb : b ∉ t) :
    ∏ γ ∈ t, (C b + C π * X - C γ) = C (∏ γ ∈ t, (b - γ)) * shiftProd t b π := by
  rw [prod_congr rfl fun γ hγ => shift_sub_eq π (fun h => hb (by rw [← h]; exact hγ)),
    prod_mul_distrib, map_prod, shiftProd]

/-- **Proposition 5.1, part 1, of the note "tstar".** `∏_{γ ∈ s} (b + πY - γ) = π d_b Y u(Y)`. -/
theorem prod_comp_shift {s : Finset K} {b : K} (hb : b ∈ s) (π : K) :
    (∏ γ ∈ s, (X - C γ)).comp (C b + C π * X) =
      C (π * nodalDiff s b) * X * shiftProd (s.erase b) b π := by
  rw [Polynomial.prod_comp, ← mul_prod_erase s _ hb]
  simp only [sub_comp, X_comp, C_comp]
  rw [prod_shift_sub_eq π (notMem_erase b s), add_sub_cancel_left, nodalDiff, C_mul]
  ring

/-- The Lagrange basis polynomial at `b`, composed with the shift, is `u(Y)`. -/
theorem basis_self_comp_shift {s : Finset K} {b : K} (π : K) :
    (Lagrange.basis s id b).comp (C b + C π * X) = shiftProd (s.erase b) b π := by
  rw [Lagrange.basis, Polynomial.prod_comp, shiftProd]
  refine prod_congr rfl fun γ hγ => ?_
  have h : b - γ ≠ 0 := sub_ne_zero.mpr (ne_of_mem_erase hγ).symm
  rw [Lagrange.basisDivisor, mul_comp, C_comp, sub_comp, X_comp, C_comp, id, id,
    shift_sub_eq π (ne_of_mem_erase hγ), ← mul_assoc, ← C_mul, inv_mul_cancel₀ h, C_1, one_mul]

/-- The Lagrange basis polynomial at `β ≠ b`, composed with the shift. -/
theorem basis_comp_shift {s : Finset K} {b β : K} (hb : b ∈ s) (hβ : β ∈ s.erase b) (π : K) :
    (Lagrange.basis s id β).comp (C b + C π * X) =
      C ((nodalDiff s b / nodalDiff s β) * (π / (b - β))) * X *
        shiftProd ((s.erase b).erase β) b π := by
  have hβb : β ≠ b := ne_of_mem_erase hβ
  have hbβ : b ∈ s.erase β := mem_erase.mpr ⟨hβb.symm, hb⟩
  have hβs : β ∈ s := mem_of_mem_erase hβ
  set t := (s.erase b).erase β with ht
  have ht' : (s.erase β).erase b = t := erase_right_comm
  have hbt : b ∉ t := fun h => notMem_erase b s (mem_of_mem_erase h)
  rw [Lagrange.basis, Polynomial.prod_comp]
  simp only [Lagrange.basisDivisor, mul_comp, C_comp, sub_comp, X_comp, id]
  rw [← mul_prod_erase _ _ hbβ, ht', prod_mul_distrib, ← map_prod, prod_shift_sub_eq π hbt,
    add_sub_cancel_left]
  have hdb : nodalDiff s b = (b - β) * ∏ γ ∈ t, (b - γ) := by
    rw [nodalDiff, ← mul_prod_erase _ _ hβ]
  have hdβ : nodalDiff s β = (β - b) * ∏ γ ∈ t, (β - γ) := by
    rw [nodalDiff, ← mul_prod_erase _ _ hbβ, ht']
  have h1 : b - β ≠ 0 := sub_ne_zero.mpr hβb.symm
  have h2 : β - b ≠ 0 := sub_ne_zero.mpr hβb
  have h3 : ∏ γ ∈ t, (β - γ) ≠ 0 := prod_ne_zero_iff.mpr fun γ hγ =>
    sub_ne_zero.mpr (ne_of_mem_erase hγ).symm
  have key : (β - b)⁻¹ * π * ((∏ γ ∈ t, (β - γ)⁻¹) * ∏ γ ∈ t, (b - γ)) =
      (nodalDiff s b / nodalDiff s β) * (π / (b - β)) := by
    rw [hdb, hdβ, prod_inv_distrib]
    field_simp
  rw [← key]
  simp only [C_mul]
  ring

/-- **Lemma 6.1 of the note "tstar".** For a polynomial `H` of degree less than `|s|`, `H(b + πY) = H(b) u(Y) + Σ_{β ≠ b} H(β) (d_b/d_β) (π/(b - β)) Y ∏_{γ ≠ b, β} (1 + (π/(b - γ)) Y)`. -/
theorem lagrange_comp_shift {s : Finset K} {b : K} (hb : b ∈ s) (π : K) {H : K[X]}
    (hH : H.degree < s.card) :
    H.comp (C b + C π * X) = C (H.eval b) * shiftProd (s.erase b) b π +
      ∑ β ∈ s.erase b, C (H.eval β * ((nodalDiff s b / nodalDiff s β) * (π / (b - β)))) * X *
        shiftProd ((s.erase b).erase β) b π := by
  have hint := Lagrange.eq_interpolate (v := id) (s := s) (Set.injOn_id _) hH
  conv_lhs => rw [hint, Lagrange.interpolate_apply]
  rw [Polynomial.sum_comp, ← add_sum_erase s _ hb]
  congr 1
  · rw [mul_comp, C_comp, basis_self_comp_shift, id]
  · refine sum_congr rfl fun β hβ => ?_
    rw [mul_comp, C_comp, basis_comp_shift hb hβ, id]
    simp only [C_mul]
    ring

end Shift

section Integral

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]

/-- **The polynomials with integral coefficients.** The polynomials over `K` whose coefficients are integral over `R`, as a subsemiring of `K[X]`. -/
noncomputable def integralLifts : Subsemiring K[X] :=
  Polynomial.lifts (algebraMap (integralClosure R K) K)

variable {R K}

theorem mem_integralLifts {p : K[X]} : p ∈ integralLifts R K ↔ ∀ n, IsIntegral R (p.coeff n) := by
  rw [integralLifts, lifts_iff_coeff_lifts]
  refine forall_congr' fun n => ⟨?_, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rintro ⟨x, hx⟩
  rw [← hx]
  exact x.2

theorem C_mem_integralLifts {x : K} (hx : IsIntegral R x) : C x ∈ integralLifts R K := by
  rw [mem_integralLifts]
  intro n
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact isIntegral_zero

theorem X_mem_integralLifts : (X : K[X]) ∈ integralLifts R K :=
  X_mem_lifts _

theorem shiftProd_mem_integralLifts {t : Finset K} {b π : K}
    (ht : ∀ γ ∈ t, IsIntegral R (π / (b - γ))) : shiftProd t b π ∈ integralLifts R K :=
  prod_mem fun γ hγ => add_mem (one_mem _) (mul_mem (C_mem_integralLifts (ht γ hγ))
    X_mem_integralLifts)

/-- **Proposition 6.2, part 1, of the note "tstar", the algebraic core.** Let `H` have degree less than `|s|`. If the values `H(β)` for `β ∈ s`, the ratios `d_b/d_β` for `β ≠ b` and the numbers `π/(b - γ)` for `γ ≠ b` are integral over `R`, then the polynomial `H(b + πY)` has coefficients integral over `R`. -/
theorem comp_shift_mem_integralLifts [DecidableEq K] {s : Finset K} {b : K} (hb : b ∈ s) (π : K)
    {H : K[X]} (hH : H.degree < s.card) (hval : ∀ β ∈ s, IsIntegral R (H.eval β))
    (hd : ∀ β ∈ s.erase b, IsIntegral R (nodalDiff s b / nodalDiff s β))
    (hz : ∀ γ ∈ s.erase b, IsIntegral R (π / (b - γ))) :
    H.comp (C b + C π * X) ∈ integralLifts R K := by
  rw [lagrange_comp_shift hb π hH]
  refine add_mem (mul_mem (C_mem_integralLifts (hval b hb)) (shiftProd_mem_integralLifts hz))
    (sum_mem fun β hβ => mul_mem (mul_mem (C_mem_integralLifts ?_) X_mem_integralLifts)
      (shiftProd_mem_integralLifts fun γ hγ => hz γ (mem_of_mem_erase hγ)))
  exact (hval β (mem_of_mem_erase hβ)).mul ((hd β hβ).mul (hz β hβ))

/-- **Proposition 6.2, part 1, of the note "tstar", the coefficients.** Under the hypotheses of `comp_shift_mem_integralLifts`, every coefficient of `H(b + πY)` is integral over `R`. -/
theorem isIntegral_coeff_comp_shift [DecidableEq K] {s : Finset K} {b : K} (hb : b ∈ s) (π : K)
    {H : K[X]} (hH : H.degree < s.card) (hval : ∀ β ∈ s, IsIntegral R (H.eval β))
    (hd : ∀ β ∈ s.erase b, IsIntegral R (nodalDiff s b / nodalDiff s β))
    (hz : ∀ γ ∈ s.erase b, IsIntegral R (π / (b - γ))) (n : ℕ) :
    IsIntegral R ((H.comp (C b + C π * X)).coeff n) :=
  mem_integralLifts.mp (comp_shift_mem_integralLifts hb π hH hval hd hz) n

end Integral

section Conjugates

variable {R F Ω : Type*} [CommRing R] [Field F] [Field Ω] [Algebra R F] [Algebra F Ω]
  [Algebra R Ω] [IsScalarTower R F Ω]

/-- **The conjugates without embeddings.** Let `Φ` be a monic irreducible polynomial over `F` with the roots `b` and `β` in `Ω`, and let `H` be a polynomial over `F`. If `H(b)` is integral over `R`, then `H(β)` is integral over `R`. In the note "tstar" this is the step "σ_β(y) is integral over C₁" of the proof of Proposition 6.2. -/
theorem isIntegral_aeval_of_isIntegral_aeval {Φ : F[X]} (hmon : Φ.Monic) (hirr : Irreducible Φ)
    {b β : Ω} (hb : aeval b Φ = 0) (hβ : aeval β Φ = 0) {H : F[X]}
    (hH : IsIntegral R (aeval b H)) : IsIntegral R (aeval β H) := by
  obtain ⟨q, hq, hqb⟩ := hH
  refine ⟨q, hq, ?_⟩
  have hΦ : Φ = minpoly F b := minpoly.eq_of_irreducible_of_monic hirr hb hmon
  set Q : F[X] := (q.map (algebraMap R F)).comp H with hQ
  have hval : ∀ x : Ω, aeval x Q = eval₂ (algebraMap R Ω) (aeval x H) q := by
    intro x
    rw [hQ, aeval_comp, aeval_map_algebraMap, aeval_def]
  have hQb : aeval b Q = 0 := by rw [hval]; exact hqb
  obtain ⟨r, hr⟩ := minpoly.dvd F b hQb
  have hQβ : aeval β Q = 0 := by rw [hr, ← hΦ, map_mul, hβ, zero_mul]
  rw [← hval]
  exact hQβ

end Conjugates

end Singularity.Algebra
