/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelStable
import Singularity.Charts.Proof.LevelStepStable

/-!
# The linear first level

Item LC2b of the proof of Statement C. The first level with `N = 1`, `ζ = z` and `h = X - l` adds `ϖ = u / z^ν` to the model of `C`, and `θ = u / z^ν - l` to the non-monomial coordinates. Since `l` lies in the ring of `C`, this chart has the ring of `C.exchangeBase θ θ`, the chart of Lemma TS in its pointwise form. So a displacement `(g(u) - u) / z^ν ∈ H(C, a)` gives stability at the first level, with neither `g(u) = u` nor `g(u) / u ∈ H(C, a)`.

## Main results

* `Charts.ring_exchangeChart_linear_eq_exchangeBase`: the first level and `C.exchangeBase θ θ` have the same ring.
* `Charts.isStableAt_exchangeChart_linear`: stability at the first level from the displacement of `u`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {u : HahnSeries ℝ κ}
  {ν : Fin C.r → ℤ}

/-- The first level with `N = 1`, `ζ = z` and `h = X - l` has the ring of `C.exchangeBase θ θ`, where `θ = u / z^ν - l`: the model `A[z, u / z^ν]` lies in the local ring of `A[θ]`, as `z_i` and `l` lie in the ring of `C`, and `A[θ]` lies in the local ring of `A[z, u / z^ν]`. -/
theorem ring_exchangeChart_linear_eq_exchangeBase (hC : IsMonomialChart L C)
    {l : HahnSeries ℝ κ} (hl : l ∈ C.ring) (w' : Fin C.s → HahnSeries ℝ κ) :
    (exchangeChart C u 1 ν (Polynomial.X - Polynomial.C l) C.z w').ring =
      (C.exchangeBase (u / zMonomial C ν - l) (u / zMonomial C ν - l)).ring := by
  have hϖ : exchangeUnit C u 1 ν = u / zMonomial C ν := by rw [exchangeUnit, pow_one]
  have hR := Chart.ring_le_exchangeBase (C := C) (ϖ := u / zMonomial C ν - l)
    (Y := u / zMonomial C ν - l)
  have hR' := ring_le_exchangeChart (C := C) (u := u) (N := 1) (ν := ν)
    (h := Polynomial.X - Polynomial.C l) (ζ := C.z) (w' := w')
  apply le_antisymm
  · refine localRing_le_localRing (Algebra.adjoin_le ?_)
    rintro x ((hx | ⟨i, rfl⟩) | hx)
    · exact hR (mem_localRing_of_mem hx)
    · exact hR (hC.z_mem i)
    · rw [Set.mem_singleton_iff.1 hx, hϖ]
      have hθ := add_mem (mem_localRing_of_mem (Chart.mem_exchangeBase_model (C := C)
        (ϖ := u / zMonomial C ν - l) (Y := u / zMonomial C ν - l))) (hR hl)
      rwa [sub_add_cancel] at hθ
  · refine localRing_le_localRing (Algebra.adjoin_le ?_)
    rintro x (hx | hx)
    · exact hR' (mem_localRing_of_mem hx)
    · rw [Set.mem_singleton_iff.1 hx, ← hϖ]
      exact sub_mem (mem_localRing_of_mem (exchangeUnit_mem_exchangeChart_model (C := C)
        (u := u) (N := 1) (ν := ν) (h := Polynomial.X - Polynomial.C l) (ζ := C.z) (w' := w')))
        (hR' hl)

/-- **The first level through Lemma TS.** If `g` is stable at the monomial chart `C` and the displacement `(g(u) - u) / z^ν` lies in `H(C, a)`, then `g` is stable at the first level `exchangeChart C u 1 ν (X - l) z w'`. This needs neither `g(u) = u` nor `g(u) / u ∈ H(C, a)`. -/
theorem isStableAt_exchangeChart_linear (hC : IsMonomialChart L C) {l : HahnSeries ℝ κ}
    (hl : l ∈ C.ring) (w' : Fin C.s → HahnSeries ℝ κ) {n : ℕ} {a : Fin n → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ i, g (a i) = a i) (hst : IsStableAt C a g)
    (hD : (g u - u) / zMonomial C ν ∈ chartHensel C a) :
    IsStableAt (exchangeChart C u 1 ν (Polynomial.X - Polynomial.C l) C.z w') a g :=
  isStableAt_of_ring_eq (ring_exchangeChart_linear_eq_exchangeBase hC hl w') rfl
    (isStableAt_exchangeBase_zMonomial_of_div_mem hg hk ha hst hC.z_ne_zero ν
      (le_hensClosure _ (Subring.subset_closure (Or.inl hl))) hD)

end Singularity.Charts
