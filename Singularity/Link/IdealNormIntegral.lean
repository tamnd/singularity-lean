/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.IdealNorm
import Singularity.Scheme.IdealIntegralClosure
import Singularity.Scheme.IntegralClosureIdealSheaf

/-!
# Proposition 7.1.6(3) for the integral closure of an ideal sheaf

Proposition 7.1.6(3) of Volume 10: let `w` be a point of `X^beth` with centre `x` and `J` an ideal
sheaf. If `f ∈ 𝒪_{X,x}` is integral over the stalk `J_x`, then `|f|_w ≤ |J|_w`. Hence the integral
closure `J̄` of `J` has `|J̄|_w = |J|_w`.

The integral closure of an ideal sheaf is `Singularity.integralClosurePowSheaf J d`, the integral
closure of `J ^ d` (Definition 6.2.1), and the statement here is `|J ^ d closure|_w = |J|_w ^ d` for
every `d`; the case `d = 1` is the one of the book.

## The proof

The proof is the one of the book. Let `v` be a multiplicative seminorm bounded by `1`, so
ultrametric, and let `f ^ N + ∑ c_i f ^ (e_i) = 0` with `e_i < N` and `v c_i ≤ C ^ (N - e_i)`. If
`v f > C`, every term has value at most `C v(f) ^ (N - 1) < v(f) ^ N`, a contradiction
(`Singularity.seminorm_le_of_pow_add_sum_eq_zero`). This covers both the equations of
`Singularity.IsIntegralOverIdeal` and those of `Singularity.Algebra.integralClosurePow`. The
integral closure commutes with ring maps (`Singularity.Algebra.map_mem_integralClosurePow`), so the
stalk of the closure of `J ^ d` lies in the closure of `J_x ^ d`, and the reverse inequality comes
from `J ^ d` lying in its closure.

## Main results

* `Singularity.seminorm_le_seminormIdeal_of_isIntegralOverIdeal`: `v f ≤ |I|` for `f` integral
  over `I`.
* `Singularity.seminorm_le_seminormIdeal_pow_of_mem_integralClosurePow`: `v f ≤ |I| ^ d` for `f`
  integral over `I ^ d`.
* `Singularity.BethPoint.seminorm_le_idealNorm_of_isIntegralOverIdeal`: Proposition 7.1.6(3), first
  part.
* `Singularity.stalkIdeal_integralClosurePowSheaf`: the stalk of the integral closure of `J ^ d` is
  the integral closure of the `d`-th power of the stalk.
* `Singularity.BethPoint.idealNorm_integralClosurePowSheaf`: Proposition 7.1.6(3), second part.
-/

open AlgebraicGeometry

universe u

namespace Singularity

section Seminorm

variable {R : Type*} [CommRing R] {v : MulRingSeminorm R}

/-- Let `v` be a multiplicative seminorm bounded by `1`, and let `f ^ N + ∑ c_i f ^ (e_i) = 0` with
`e_i < N` and `v c_i ≤ C ^ (N - e_i)` for all `i`. Then `v f ≤ C`. -/
theorem seminorm_le_of_pow_add_sum_eq_zero (hv : ∀ x, v x ≤ 1) {ι : Type*} (s : Finset ι)
    {f : R} {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (c : ι → R) (e : ι → ℕ) (he : ∀ i ∈ s, e i < N)
    (hc : ∀ i ∈ s, v (c i) ≤ C ^ (N - e i)) (h : f ^ N + ∑ i ∈ s, c i * f ^ e i = 0) :
    v f ≤ C := by
  by_contra hlt
  push Not at hlt
  have hf0 : 0 ≤ v f := apply_nonneg v f
  have hterm : ∀ i ∈ s, v (c i * f ^ e i) ≤ C * v f ^ (N - 1) := by
    intro i hi
    have hlt' := he i hi
    rw [map_mul, map_pow]
    calc v (c i) * v f ^ e i ≤ C ^ (N - e i) * v f ^ e i :=
          mul_le_mul_of_nonneg_right (hc i hi) (pow_nonneg hf0 _)
      _ = C * (C ^ (N - e i - 1) * v f ^ e i) := by
          rw [← mul_assoc, ← pow_succ']
          congr 2
          omega
      _ ≤ C * (v f ^ (N - e i - 1) * v f ^ e i) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hlt.le _) (pow_nonneg hf0 _)) hC
      _ = C * v f ^ (N - 1) := by
          rw [← pow_add]
          congr 2
          omega
  have hsum : v (∑ i ∈ s, c i * f ^ e i) ≤ C * v f ^ (N - 1) :=
    Finset.sum_induction _ (fun x => v x ≤ C * v f ^ (N - 1))
      (fun x y hx hy => (seminorm_add_le_max v hv x y).trans (max_le hx hy))
      (by rw [map_zero]; exact mul_nonneg hC (pow_nonneg hf0 _)) hterm
  have hfN : v f ^ N ≤ C * v f ^ (N - 1) := by
    rw [← map_pow, eq_neg_of_add_eq_zero_left h, map_neg_eq_map]
    exact hsum
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hs : s = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi => absurd (he i hi) (Nat.not_lt_zero _)
    subst hs
    have h1 : (1 : R) = 0 := by simpa using h
    have : f = 0 := by rw [← mul_one f, h1, mul_zero]
    rw [this, map_zero] at hlt
    exact hlt.not_ge hC
  · have hle : v f * v f ^ (N - 1) ≤ C * v f ^ (N - 1) := by
      rwa [← pow_succ', Nat.sub_add_cancel hN]
    exact (le_of_mul_le_mul_right hle (pow_pos (hC.trans_lt hlt) _)).not_gt hlt

/-- **Proposition 7.1.6(3)** of Volume 10, for one ideal: if `f` is integral over `I`
(Definition 6.2.1), then `v f ≤ |I|` for a multiplicative seminorm `v` bounded by `1`. -/
theorem seminorm_le_seminormIdeal_of_isIntegralOverIdeal (hv : ∀ x, v x ≤ 1) {I : Ideal R}
    {f : R} (hf : IsIntegralOverIdeal I f) : v f ≤ seminormIdeal v I := by
  obtain ⟨N, hN, a, ha, h⟩ := hf
  refine seminorm_le_of_pow_add_sum_eq_zero hv _ (seminormIdeal_nonneg I) N (fun i => a (i + 1))
    (fun i => N - (i + 1)) (fun i hi => by have := Finset.mem_range.mp hi; omega)
    (fun i hi => ?_) h
  have hi := Finset.mem_range.mp hi
  rw [show N - (N - (i + 1)) = i + 1 by omega, ← seminormIdeal_pow hv]
  exact le_seminormIdeal hv (ha _)

/-- If `f` is integral over `I ^ d`, then `v f ≤ |I| ^ d` for a multiplicative seminorm `v` bounded
by `1`. -/
theorem seminorm_le_seminormIdeal_pow_of_mem_integralClosurePow (hv : ∀ x, v x ≤ 1)
    {I : Ideal R} {d : ℕ} {f : R} (hf : f ∈ Algebra.integralClosurePow I d) :
    v f ≤ seminormIdeal v I ^ d := by
  obtain ⟨N, c, hc, h⟩ := Algebra.exists_eq_zero_of_mem_integralClosurePow hf
  refine seminorm_le_of_pow_add_sum_eq_zero hv _ (pow_nonneg (seminormIdeal_nonneg I) d) N c id
    (fun i hi => Finset.mem_range.mp hi) (fun i _ => ?_) h
  rw [← pow_mul, ← seminormIdeal_pow hv]
  exact le_seminormIdeal hv (hc i)

end Seminorm

variable {X : Scheme.{u}}

/-- The stalk of the integral closure of `J ^ d` lies in the integral closure of the `d`-th power
of the stalk of `J`. -/
theorem stalkIdeal_integralClosurePowSheaf_le (J : X.IdealSheafData) (d : ℕ) (x : X) :
    stalkIdeal (integralClosurePowSheaf J d) x ≤
      Algebra.integralClosurePow (stalkIdeal J x) d := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [stalkIdeal_eq_map_germ (integralClosurePowSheaf J d) U hx, stalkIdeal_eq_map_germ J U hx,
    integralClosurePowSheaf_ideal]
  exact Ideal.map_le_iff_le_comap.mpr fun a ha => Algebra.map_mem_integralClosurePow _ ha

/-- The stalk of the integral closure of `J ^ d` is the integral closure of the `d`-th power of the
stalk of `J`, since the stalk is a localization of the ring of sections on an affine open set and the
integral closure commutes with localization. -/
theorem stalkIdeal_integralClosurePowSheaf (J : X.IdealSheafData) (d : ℕ) (x : X) :
    stalkIdeal (integralClosurePowSheaf J d) x = Algebra.integralClosurePow (stalkIdeal J x) d := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  rw [stalkIdeal_eq_map_germ (integralClosurePowSheaf J d) U hx, stalkIdeal_eq_map_germ J U hx,
    integralClosurePowSheaf_ideal]
  exact Algebra.map_integralClosurePow (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ _ d

/-- The `d`-th power of the stalk of `J` lies in the stalk of the integral closure of `J ^ d`. -/
theorem stalkIdeal_pow_le_integralClosurePowSheaf (J : X.IdealSheafData) (d : ℕ) (x : X) :
    stalkIdeal J x ^ d ≤ stalkIdeal (integralClosurePowSheaf J d) x := by
  obtain ⟨U, hx⟩ := exists_affineOpens_mem x
  rw [stalkIdeal_eq_map_germ (integralClosurePowSheaf J d) U hx, stalkIdeal_eq_map_germ J U hx,
    integralClosurePowSheaf_ideal, ← Ideal.map_pow]
  exact Ideal.map_mono (Algebra.pow_le_integralClosurePow _ d)

namespace BethPoint

variable (w : BethPoint X)

/-- **Proposition 7.1.6(3)** of Volume 10: if `f` in the local ring at the centre of `w` is
integral over the stalk of `J` there, then `|f|_w ≤ |J|_w`. -/
theorem seminorm_le_idealNorm_of_isIntegralOverIdeal {J : X.IdealSheafData}
    {f : X.presheaf.stalk w.centre} (hf : IsIntegralOverIdeal (stalkIdeal J w.centre) f) :
    w.seminorm f ≤ w.idealNorm J :=
  seminorm_le_seminormIdeal_of_isIntegralOverIdeal w.le_one hf

/-- **Proposition 7.1.6(3)** of Volume 10: the integral closure of `J ^ d` has norm `|J|_w ^ d`.
For `d = 1`, the integral closure of `J` has the norm of `J`. -/
theorem idealNorm_integralClosurePowSheaf (J : X.IdealSheafData) (d : ℕ) :
    w.idealNorm (integralClosurePowSheaf J d) = w.idealNorm J ^ d := by
  simp only [idealNorm, norm]
  refine le_antisymm (seminormIdeal_le fun f hf => ?_) ?_
  · exact seminorm_le_seminormIdeal_pow_of_mem_integralClosurePow w.le_one
      (stalkIdeal_integralClosurePowSheaf_le J d w.centre hf)
  · rw [← seminormIdeal_pow w.le_one]
    exact seminormIdeal_mono w.le_one (stalkIdeal_pow_le_integralClosurePowSheaf J d w.centre)

end BethPoint

end Singularity
