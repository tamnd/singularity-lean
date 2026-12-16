/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Point
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.DeltaHensel

/-!
# Centred points as local contractions

Two facts on centred points of a product chart, used to extend centred points to the Henselian
chart ring `H(C, a)` and to compare the extensions. The comparison rests on the nearness lemma
`Tower.IsLocalContraction.absVal_map_sub_map_le` for local contractions of a Hensel closure, which
lives in `Singularity/Charts/Proof/BallPointHensel.lean` next to its ball point form.

## Main results

* `Tower.IsCentredPt.isLocalContraction`: a centred point of the product chart of a regular local
  chart and a tuple of the closed unit ball is a local contraction of the product chart ring.
* `Tower.IsCentredPt.absVal_map_of_isMonomial`: a point centred at the monomial coordinates keeps
  the absolute value of every monomial of the chart that lies in its ring.

## The proofs

A monomial `b = e z^m` gives `b z^{m⁻} = e z^{m⁺}` in the product chart ring. A centred point keeps
`|z_i|`, and it keeps `|e| = 1` since `e` and `e⁻¹` lie in the chart ring, inside the closed unit
ball.

This is part S1a of block B4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Charts.Tower

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ### Centred points of a product chart -/

section Chart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

/-- **Centred points are local contractions.** A point of the product chart of a regular local
chart `C` and a tuple `a` with `|a| ≤ 1` that is centred for some tuple is a local contraction of
the ring of the product chart. -/
theorem IsCentredPt.isLocalContraction (hC : IsRegularLocalChart L C)
    (ha1 : ∀ i, absVal (a i) ≤ 1) {ι : Type*} {x : ι → (productChart C a).ring}
    {π : ChartPt C a} (hπ : IsCentredPt x π) :
    IsLocalContraction (S := (chartBaseRing C a).toSubring) π.toRingHom :=
  ⟨fun f => hπ.1 f (hC.chartBaseRing_le_integer ha1 f.2), fun f hf => hπ.2.1 f hf⟩

/-- **Monomials.** A point of the product chart of a regular local chart `C` and `a` that is
centred at the monomial coordinates of `C` followed by `a` keeps the absolute value of every
monomial of `C` that lies in the ring of `C`. -/
theorem IsCentredPt.absVal_map_of_isMonomial (hC : IsRegularLocalChart L C) {π : ChartPt C a}
    (hπ : IsCentredPt (ptTuple hC a) π) {b : HahnSeries ℝ κ} (hb : b ∈ C.ring)
    (hm : IsMonomial C b) : absVal (π ⟨b, ring_le_productChart hb⟩) = absVal b := by
  obtain ⟨e, ⟨he, he0, hei⟩, m, hbm⟩ := hm
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 hf
  have hu : ∀ {u v : HahnSeries ℝ κ}, absVal u ≤ 1 → absVal v ≤ 1 → u * v = 1 → absVal u = 1 :=
    fun {u v} h1 h2 huv => le_antisymm h1 (by
      calc (1 : ℝ≥0) = absVal u * absVal v := by rw [← map_mul, huv, map_one]
        _ ≤ absVal u * 1 := by gcongr
        _ = absVal u := mul_one _)
  have he1 : absVal e = 1 := hu (hR e he) (hR _ hei) (mul_inv_cancel₀ he0)
  have hee : (⟨e, ring_le_productChart he⟩ : (productChart C a).ring) *
      ⟨e⁻¹, ring_le_productChart hei⟩ = 1 := Subtype.ext (mul_inv_cancel₀ he0)
  have hE : absVal (π ⟨e, ring_le_productChart he⟩) = 1 :=
    hu (hπ.1 _ (hR e he)) (hπ.1 _ (hR _ hei)) (by rw [← map_mul, hee, map_one])
  have hzpow : ∀ i, C.z i ^ m i * C.z i ^ (-m i).toNat = C.z i ^ (m i).toNat := fun i => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hC.z_ne_zero i)]
    congr 1
    omega
  have key : b * ∏ i, C.z i ^ (-m i).toNat = e * ∏ i, C.z i ^ (m i).toNat := by
    rw [hbm, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [hzpow]
  have hkey : (⟨b, ring_le_productChart hb⟩ : (productChart C a).ring) *
      ∏ i, ptTuple hC a (Sum.inl i) ^ (-m i).toNat =
        ⟨e, ring_le_productChart he⟩ * ∏ i, ptTuple hC a (Sum.inl i) ^ (m i).toNat :=
    Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
        coe_ptTuple_inl]
      exact key)
  have hz : ∀ i, absVal (π (ptTuple hC a (Sum.inl i))) = absVal (C.z i) := fun i =>
    hπ.2.2 (Sum.inl i)
  have h1 := congrArg (fun f => absVal (π f)) hkey
  simp only [map_mul, map_prod, map_pow, hz, hE] at h1
  have h2 := congrArg absVal key
  simp only [map_mul, map_prod, map_pow, he1] at h2
  have h0 : ∏ i, absVal (C.z i) ^ (-m i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hC.z_ne_zero i))
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

end Chart

end Singularity.Charts.Tower
