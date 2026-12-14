/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Arcs of `z ^ p = f`

This file proves part (a) of target G11.3 (note 11, Section 3.6; note 20, Section 12) for a hypersurface `X = {z ^ p = f}` over a perfect field `k` of characteristic `p`. An arc of `X` is a pair `(x(t), z(t))` of power series in `k⟦t⟧` with `z(t) ^ p = f(x(t))`. The arcs of `X` are the arcs `x(t)` of the affine space with `d/dt f(x(t)) = 0`, and each such arc has exactly one lift `z(t)`.

The proof is by coefficients. In characteristic `p` the series `(∑ hᵢ tⁱ) ^ p` is `∑ hᵢ ^ p t^(p i)`. Its derivative is zero, because the coefficient `(n + 1) gₙ₊₁` of the derivative is zero when `p` divides `n + 1`. Conversely, if the derivative of `g = ∑ gᵢ tⁱ` is zero, then `gᵢ = 0` for each `i` that `p` does not divide, because `i` is then a unit in `k`. Since `k` is perfect, each `g_(p j)` has a `p`-th root, and `g = (∑ g_(p j) ^ (1/p) tʲ) ^ p`. The lift is unique, because `h ↦ h ^ p` is injective on `k⟦t⟧`: the coefficient of `t^(p j)` in `h ^ p` is `hⱼ ^ p`, and the Frobenius of a field is injective.

## Main results

* `Singularity.General.G11Arcs.coeff_pow_char`: the coefficients of `h ^ p` in characteristic `p`.
* `Singularity.General.G11Arcs.mem_range_frobenius_iff_derivative_eq_zero`: over a perfect field of characteristic `p`, a power series is a `p`-th power if and only if its formal derivative is zero.
* `Singularity.General.G11Arcs.pow_char_injective`: the map `h ↦ h ^ p` is injective on `k⟦t⟧`.
* `Singularity.General.G11Arcs.existsUnique_pow_eq_iff_derivative_eq_zero`: a power series has a unique `p`-th root if and only if its derivative is zero.
* `Singularity.General.G11Arcs.derivative_aeval`: the chain rule `d/dt f(x(t)) = ∑ᵢ (∂f/∂xᵢ)(x(t)) xᵢ'(t)` for a polynomial `f`.
* `Singularity.General.G11Arcs.arc_lift_iff`: an arc `x(t)` lifts to `z ^ p = f` if and only if `d/dt f(x(t)) = 0`, and the lift is unique. The form `arc_lift_iff_sum_pderiv` uses the chain rule, so the condition is `⟨df(x(t)), x'(t)⟩ = 0`.
* `Singularity.General.G11`: the statement G11.3(a) for hypersurfaces `z ^ p = f` in `n` variables, and its proof `Singularity.General.G11Arcs.g11`.

## What is not proved

The general form of G11.3(a), for a finite purely inseparable cover `X → Y` of degree `p` of a regular variety `Y` and the arcs of `Y` that are tangent to the `p`-closed foliation of the cover, is not stated. Parts (b) and (c) of G11.3 are not stated. The theorem `mem_range_frobenius_iff_derivative_eq_zero` holds for each power series `g`, so it also gives the lift criterion for `g = f(x(t))` with `f` a power series and `x(0) = 0`.

* Target: G11.3(a).
* Handbook: Volume 10, Chapter 11, and Proposition 24.4.2 of Volume 10 (map node SG0V102403), which is `arc_lift_iff`.
* Source: note 11, Section 3.6, and note 20, Section 12; tracking issue #1242.
-/

open PowerSeries

namespace Singularity.General.G11Arcs

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- The coefficients of `h ^ p` in characteristic `p`: the coefficient of `tⁿ` is `h_(n / p) ^ p` if `p` divides `n`, and `0` if not. -/
theorem coeff_pow_char (h : k⟦X⟧) (n : ℕ) :
    coeff n (h ^ p) = if p ∣ n then coeff (n / p) h ^ p else 0 := by
  rw [← map_frobenius_expand p hp.out.ne_zero (f := h), coeff_map, coeff_expand]
  split_ifs <;> simp [frobenius_def, hp.out.ne_zero]

/-- The coefficient of `t^(p j)` in `h ^ p` is `hⱼ ^ p`. -/
theorem coeff_pow_char_mul (h : k⟦X⟧) (j : ℕ) :
    coeff (p * j) (h ^ p) = coeff j h ^ p := by
  rw [coeff_pow_char p, Nat.mul_div_cancel_left j hp.out.pos]
  simp

omit hp in
/-- If the derivative of `g` is zero, then the coefficient of `tᵐ` in `g` is zero for each `m` that `p` does not divide. -/
theorem coeff_eq_zero_of_derivative_eq_zero {g : k⟦X⟧} (hg : d⁄dX g = 0) {m : ℕ}
    (hm : ¬ p ∣ m) : coeff m g = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
  have h := congrArg (coeff n) hg
  rw [coeff_derivative, map_zero] at h
  have hne : ((n + 1 : ℕ) : k) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff k p]
  push_cast at hne
  exact (mul_eq_zero.mp h).resolve_right hne

/-- The derivative of `h ^ p` is zero in characteristic `p`. -/
theorem derivative_pow_char (h : k⟦X⟧) : d⁄dX (h ^ p) = 0 := by
  ext n
  rw [coeff_derivative, map_zero, coeff_pow_char p]
  split_ifs with hd
  · have h0 : ((n + 1 : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k p _).mpr hd
    push_cast at h0
    rw [h0, mul_zero]
  · rw [zero_mul]

/-- G11.3(a), the power series lemma. Over a perfect field `k` of characteristic `p`, a power series `g` in `k⟦t⟧` is a `p`-th power if and only if its formal derivative is zero. -/
theorem mem_range_frobenius_iff_derivative_eq_zero [PerfectField k] (g : k⟦X⟧) :
    g ∈ Set.range (fun h : k⟦X⟧ => h ^ p) ↔ d⁄dX g = 0 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact derivative_pow_char p h
  · intro hg
    refine ⟨mk fun j => (frobeniusEquiv k p).symm (coeff (p * j) g), ?_⟩
    ext n
    simp only
    rw [coeff_pow_char p]
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := hd
      rw [coeff_mk, Nat.mul_div_cancel_left j hp.out.pos, frobeniusEquiv_symm_pow_p]
    · exact (coeff_eq_zero_of_derivative_eq_zero p hg hd).symm

/-- The map `h ↦ h ^ p` is injective on `k⟦t⟧` in characteristic `p`. -/
theorem pow_char_injective : Function.Injective (fun h : k⟦X⟧ => h ^ p) := by
  intro a b hab
  ext j
  have h := congrArg (coeff (p * j)) hab
  simp only [coeff_pow_char_mul] at h
  exact frobenius_inj k p (by simpa [frobenius_def] using h)

/-- Over a perfect field `k` of characteristic `p`, a power series `g` has exactly one `p`-th root in `k⟦t⟧` if its derivative is zero, and no `p`-th root if not. -/
theorem existsUnique_pow_eq_iff_derivative_eq_zero [PerfectField k] (g : k⟦X⟧) :
    (∃! z : k⟦X⟧, z ^ p = g) ↔ d⁄dX g = 0 := by
  rw [← mem_range_frobenius_iff_derivative_eq_zero p g, Set.mem_range]
  constructor
  · rintro ⟨z, hz, -⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, hz, fun w hw => pow_char_injective p (hw.trans hz.symm)⟩

omit hp [CharP k p] in
/-- The chain rule for a polynomial `f` in the variables `xᵢ` and an arc `x(t)`: `d/dt f(x(t)) = ∑ᵢ (∂f/∂xᵢ)(x(t)) xᵢ'(t)`. -/
theorem derivative_aeval {σ : Type*} [Fintype σ] (x : σ → k⟦X⟧) (f : MvPolynomial σ k) :
    d⁄dX (MvPolynomial.aeval x f) =
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * d⁄dX (x i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, Finset.sum_add_distrib, add_mul]
  | mul_X f j hf =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hf, smul_eq_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, map_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · simp [apply_ite]
    · exact Finset.sum_congr rfl fun i _ => by ring

/-- G11.3(a) for `z ^ p = f`. Let `k` be a perfect field of characteristic `p`, let `f` be a polynomial in the variables `xᵢ`, and let `x(t)` be an arc in `k⟦t⟧`. There is a power series `z(t)` with `z(t) ^ p = f(x(t))` if and only if `d/dt f(x(t)) = 0`, and then `z(t)` is unique. This is Proposition 24.4.2 of Volume 10 of the handbook. -/
theorem arc_lift_iff [PerfectField k] {σ : Type*} (f : MvPolynomial σ k) (x : σ → k⟦X⟧) :
    (∃! z : k⟦X⟧, z ^ p = MvPolynomial.aeval x f) ↔ d⁄dX (MvPolynomial.aeval x f) = 0 :=
  existsUnique_pow_eq_iff_derivative_eq_zero p _

/-- The form of `arc_lift_iff` with the chain rule: an arc `x(t)` lifts to `z ^ p = f`, with a unique lift, if and only if `⟨df(x(t)), x'(t)⟩ = ∑ᵢ (∂f/∂xᵢ)(x(t)) xᵢ'(t) = 0`. -/
theorem arc_lift_iff_sum_pderiv [PerfectField k] {σ : Type*} [Fintype σ] (f : MvPolynomial σ k)
    (x : σ → k⟦X⟧) :
    (∃! z : k⟦X⟧, z ^ p = MvPolynomial.aeval x f) ↔
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * d⁄dX (x i) = 0 := by
  rw [arc_lift_iff p, derivative_aeval]

end Singularity.General.G11Arcs

namespace Singularity.General

/-- Target G11 (arcs), in its present form: the statement G11.3(a) for hypersurfaces. For each prime `p`, each perfect field `k` of characteristic `p`, each polynomial `f` in `n` variables over `k` and each arc `x(t)` in `k⟦t⟧ⁿ`, there is a unique power series `z(t)` with `z(t) ^ p = f(x(t))` if and only if `d/dt f(x(t)) = 0`. So the arcs of `z ^ p = f` are the arcs `x(t)` of the affine space with `d/dt f(x(t)) = 0`. Later sub-targets of G11 will extend this statement. -/
def G11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [PerfectField k] [CharP k p] (n : ℕ)
    (f : MvPolynomial (Fin n) k) (x : Fin n → k⟦X⟧),
    (∃! z : k⟦X⟧, z ^ p = MvPolynomial.aeval x f) ↔ d⁄dX (MvPolynomial.aeval x f) = 0

/-- The statement `Singularity.General.G11` (G11.3(a) for `z ^ p = f`) holds. -/
theorem G11Arcs.g11 : G11 := fun p _ _ _ _ _ _ f x => G11Arcs.arc_lift_iff p f x

end Singularity.General
