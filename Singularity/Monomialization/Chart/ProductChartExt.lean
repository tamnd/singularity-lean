/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.ProductChart

/-!
# Algebra maps out of the ring of a product chart

Row 4 of route R1 for Statement C (issue #1435). Two `k`-algebra maps `R_B → Ω` out of the local
ring of an affine model `B` agree as soon as they agree on `B`. For the product chart `C × a`,
whose ring is the local ring of `k[A ∪ a]`, two `k`-algebra maps agree as soon as they agree on
the model `A` of `C` and on the `a_i`.

## Main results

* `Monomialization.localRing_algHom_ext`: maps out of `R_B` are determined on `B`.
* `Monomialization.productChart_algHom_ext`: maps out of the ring of `C × a` are determined on the
  model of `C` and on the `a_i`.

## The proof

An element of `R_B` is `b / s` with `b, s ∈ B` and `|s| = 1`, and `s⁻¹` lies in `R_B`. So
`φ (b / s) = φ b · φ (s⁻¹)`, and `φ (s⁻¹)` is the inverse of `φ s` because `s · s⁻¹ = 1`. For the
product chart, the maps agree on a `k`-subalgebra containing `A` and the `a_i`, so on `k[A ∪ a]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Two `k`-algebra maps out of the local ring `R_B` that agree on `B` are equal. -/
theorem localRing_algHom_ext {B : Subalgebra k (HahnSeries ℝ κ)}
    {φ ψ : localRing B →ₐ[k] HahnSeries ℝ κ}
    (h : ∀ x : localRing B, (x : HahnSeries ℝ κ) ∈ B → φ x = ψ x) : φ = ψ := by
  ext x
  obtain ⟨b, hb, s, hs, hs1, hx⟩ := x.2
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs1
  let b' : localRing B := ⟨b, mem_localRing_of_mem hb⟩
  let s' : localRing B := ⟨s, mem_localRing_of_mem hs⟩
  let t : localRing B := ⟨s⁻¹, inv_mem_localRing (mem_localRing_of_mem hs) hs1⟩
  have hst : s' * t = 1 := Subtype.ext (mul_inv_cancel₀ hs0)
  have hxt : x = b' * t := Subtype.ext (hx.trans (div_eq_mul_inv b s))
  have hφ : (φ s')⁻¹ = φ t := inv_eq_of_mul_eq_one_right (by rw [← map_mul, hst, map_one])
  have hψ : (ψ s')⁻¹ = ψ t := inv_eq_of_mul_eq_one_right (by rw [← map_mul, hst, map_one])
  rw [hxt, map_mul, map_mul, h b' hb, ← hφ, ← hψ, h s' hs]

/-- Two `k`-algebra maps out of the ring of the product chart `C × a` that agree on the model of
`C` and on the `a_i` are equal. -/
theorem productChart_algHom_ext {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {φ ψ : (productChart C a).ring →ₐ[k] HahnSeries ℝ κ}
    (hC : ∀ x : (productChart C a).ring, (x : HahnSeries ℝ κ) ∈ C.model → φ x = ψ x)
    (ha : ∀ i (x : (productChart C a).ring), (x : HahnSeries ℝ κ) = a i → φ x = ψ x) :
    φ = ψ := by
  have hle : Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤
      (AlgHom.equalizer φ ψ).map (productChart C a).ring.val := by
    refine Algebra.adjoin_le fun y hy => Subalgebra.mem_map.2 ?_
    have hyR : y ∈ (productChart C a).ring := mem_localRing_of_mem (Algebra.subset_adjoin hy)
    refine ⟨⟨y, hyR⟩, ?_, rfl⟩
    rcases hy with hy | ⟨i, rfl⟩
    exacts [hC _ hy, ha i _ rfl]
  refine localRing_algHom_ext (B := Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪
    Set.range a)) fun x hx => ?_
  obtain ⟨z, hz, hzx⟩ := Subalgebra.mem_map.1 (hle hx)
  rw [← Subtype.ext hzx]
  exact hz

end Singularity.Monomialization
