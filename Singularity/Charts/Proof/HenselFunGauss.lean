/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFunRing
import Singularity.Algebra.Normalization

/-!
# The identity principle at an injective point of the polydisc

Let `R` be a subring of `L` in the closed unit ball. The identity principle
`HenselFun.IsHenselFun.eq_zero` asks for a normal domain, a prime ideal and an injective admissible
point. For the polynomial ring `R[X₁, …, X_e]` and its ideal of small constants, the first two hold
when `R` is integrally closed, and an isometric point at a tuple of the closed unit polydisc is
admissible. So a Henselian function that vanishes at one such point with injective evaluation
vanishes at every admissible point. A Gauss point gives an injective evaluation.

## Main results

* `HenselFun.IsIsometricPt.injective`, `HenselFun.IsGaussPt.injective_evalPt`: an isometric point
  is injective, and so is the evaluation at a Gauss point over an injective point.
* `HenselFun.isPrime_ballCIdeal`: the ideal of small constants is prime.
* `HenselFun.IsHenselFun.eq_zero_of_injective_evalPt`, `HenselFun.IsHenselFun.eq_of_injective_evalPt`:
  the identity principle at an isometric point of the closed polydisc with injective evaluation.
* `HenselFun.IsHenselFun.eq_zero_of_isGaussPt`: the same at a Gauss point.

## Proof outline

The elements of `R` of absolute value `< 1` form a prime ideal `m`, since the absolute value is
ultrametric and multiplicative and is at most `1` on `R`. The ideal of small constants is `m`
extended to `R[X₁, …, X_e]`, the kernel of the reduction to `(R / m)[X₁, …, X_e]`, a domain. If the
value at a Gauss point is `0`, every coefficient has absolute value `0`.

This is a helper of item B4.5c of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {R : Subring L} {e : ℕ}
  {P : R →+* HahnSeries ℝ κ} {s : Fin e → HahnSeries ℝ κ}

/-- An isometric point is injective: only `0` has absolute value `0`. -/
theorem IsIsometricPt.injective (hP : IsIsometricPt P) : Function.Injective P := by
  refine (injective_iff_map_eq_zero P).2 fun r hr => ?_
  have h : absVal ((r : L) : HahnSeries ℝ κ) = 0 := by rw [← hP r, hr, map_zero]
  exact Subtype.ext (Subtype.ext ((Valuation.zero_iff _).1 h))

/-- The evaluation at a Gauss point over an injective point is injective: if the value of `q` is
`0`, then so is the image of each coefficient of `q`. -/
theorem IsGaussPt.injective_evalPt (hs : IsGaussPt P s) (hP : Function.Injective P) :
    Function.Injective (evalPt P s) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => MvPolynomial.ext _ _ fun d => ?_
  have h := hs.2 q d
  rw [hq, map_zero] at h
  change _ = (0 : R)
  exact hP ((Valuation.zero_iff _).1 (nonpos_iff_eq_zero.1 h) |>.trans (map_zero P).symm)

/-- **The ideal of small constants is prime** when `R` lies in the closed unit ball: it is the
extension of the prime ideal of the elements of absolute value `< 1`. -/
theorem isPrime_ballCIdeal (hR : ∀ r : R, absVal ((r : L) : HahnSeries ℝ κ) ≤ 1) (e : ℕ) :
    (ballCIdeal R e).IsPrime := by
  have hmul : ∀ x y : R, absVal (((x * y : R) : L) : HahnSeries ℝ κ) =
      absVal ((x : L) : HahnSeries ℝ κ) * absVal ((y : L) : HahnSeries ℝ κ) :=
    fun x y => map_mul absVal ((x : L) : HahnSeries ℝ κ) ((y : L) : HahnSeries ℝ κ)
  let m : Ideal R :=
    { carrier := {r | absVal ((r : L) : HahnSeries ℝ κ) < 1}
      add_mem' := fun {x y} hx hy => show absVal (((x + y : R) : L) : HahnSeries ℝ κ) < 1 from
        (Valuation.map_add absVal ((x : L) : HahnSeries ℝ κ) ((y : L) : HahnSeries ℝ κ)).trans_lt
          (max_lt hx hy)
      zero_mem' := show absVal (((0 : R) : L) : HahnSeries ℝ κ) < 1 by
        rw [show (((0 : R) : L) : HahnSeries ℝ κ) = 0 from rfl, map_zero]
        exact zero_lt_one
      smul_mem' := fun c r hr => show absVal (((c * r : R) : L) : HahnSeries ℝ κ) < 1 by
        rw [hmul]
        exact (mul_le_of_le_one_left' (hR c)).trans_lt hr }
  have hm : m.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 : absVal (((1 : R) : L) : HahnSeries ℝ κ) < 1 := by
        have : (1 : R) ∈ m := by rw [h]; exact Submodule.mem_top
        exact this
      rw [show (((1 : R) : L) : HahnSeries ℝ κ) = 1 from rfl, map_one] at h1
      exact lt_irrefl _ h1
    · have hxy' : absVal (((x * y : R) : L) : HahnSeries ℝ κ) < 1 := hxy
      rw [hmul] at hxy'
      by_contra hn
      rw [not_or] at hn
      exact (one_le_mul_of_one_le_of_one_le (not_lt.1 hn.1) (not_lt.1 hn.2)).not_gt hxy'
  have hb : ballCIdeal R e = Ideal.map (MvPolynomial.C : R →+* MvPolynomial (Fin e) R) m := by
    unfold ballCIdeal Ideal.map
    congr 1
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, rfl⟩
  have := hm
  rw [hb, ← Ideal.mk_ker (I := m), ← MvPolynomial.ker_map]
  exact RingHom.ker_isPrime _

namespace IsHenselFun

variable {f g : (MvPolynomial (Fin e) R →+* HahnSeries ℝ κ) → HahnSeries ℝ κ}
  {a b : MvPolynomial (Fin e) R}

/-- **The identity principle at an injective point of the polydisc.** Over an integrally closed `R`
in the closed unit ball, a Henselian function for the small constants that vanishes at an
isometric point of the closed polydisc with injective evaluation vanishes at every admissible
point. -/
theorem eq_zero_of_injective_evalPt [IsIntegrallyClosed R]
    (hR : ∀ r : R, absVal ((r : L) : HahnSeries ℝ κ) ≤ 1) (hf : IsHenselFun (ballCIdeal R e) f a)
    (hP : IsIsometricPt P) (hs : ∀ i, absVal (s i) ≤ 1) (hinj : Function.Injective (evalPt P s))
    (h₀ : f (evalPt P s) = 0) {π : MvPolynomial (Fin e) R →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal R e) π) : f π = 0 := by
  have := Singularity.Algebra.isIntegrallyClosed_mvPolynomial_fin R e
  have := isPrime_ballCIdeal hR e
  exact hf.eq_zero (isAdmissiblePoint_evalPt hR hP hs) hinj h₀ hπ

/-- Two Henselian functions for the small constants that agree at an isometric point of the
closed polydisc with injective evaluation agree at every admissible point. -/
theorem eq_of_injective_evalPt [IsIntegrallyClosed R]
    (hR : ∀ r : R, absVal ((r : L) : HahnSeries ℝ κ) ≤ 1) (hf : IsHenselFun (ballCIdeal R e) f a)
    (hg : IsHenselFun (ballCIdeal R e) g b) (hP : IsIsometricPt P) (hs : ∀ i, absVal (s i) ≤ 1)
    (hinj : Function.Injective (evalPt P s)) (h₀ : f (evalPt P s) = g (evalPt P s))
    {π : MvPolynomial (Fin e) R →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal R e) π) : f π = g π := by
  have h := eq_zero_of_injective_evalPt hR (hf.add hg.neg) hP hs hinj
    (show f (evalPt P s) + -g (evalPt P s) = 0 by rw [h₀, add_neg_cancel]) hπ
  exact add_neg_eq_zero.1 h

/-- **The identity principle at a Gauss point.** Over an integrally closed `R` in the closed unit
ball, a Henselian function for the small constants that vanishes at a Gauss point over an
isometric point vanishes at every admissible point. -/
theorem eq_zero_of_isGaussPt [IsIntegrallyClosed R]
    (hR : ∀ r : R, absVal ((r : L) : HahnSeries ℝ κ) ≤ 1) (hf : IsHenselFun (ballCIdeal R e) f a)
    (hP : IsIsometricPt P) (hs : IsGaussPt P s) (h₀ : f (evalPt P s) = 0)
    {π : MvPolynomial (Fin e) R →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal R e) π) : f π = 0 :=
  eq_zero_of_injective_evalPt hR hf hP hs.1 (hs.injective_evalPt hP.injective) h₀ hπ

end IsHenselFun

end Singularity.Charts.HenselFun
