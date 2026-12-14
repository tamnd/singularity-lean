/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.StableGenerators
import Singularity.Charts.Proof.Bridges
import Singularity.Charts.Proof.NearLiftBound

/-!
# Tight generators of a stable chart

Item TB of the tight block of Lemma AB in the proof of Statement C (Volume 10, Section 21.3, issue #1435). A chart is stable under a flow `g` once the images of its model generators are controlled. The non-tight generators are handled by `isStableAt_of_generators`. A tight generator `ω`, such as a residue coordinate or a scaled coordinate, needs less: its image only has to split as `q + ε`, with `q` in the local ring of `k[A ∪ a]` at its centre and `ε ∈ H(C, a)`. The first part covers the birational actions `w₁ ↦ w₁ + a_i / w₂` on residue coordinates.

## Main results

* `Charts.IsRegularLocalChart.absVal_w`: a residue coordinate has absolute value `1`.
* `Charts.IsRegularLocalChart.isUnitIn_w`: a residue coordinate is a unit of `R`.
* `Charts.localRing_adjoin_subset_chartHensel`: the local ring of `k[A ∪ a]` at its centre lies in `H(C, a)`.
* `Charts.ring_le_localRing_adjoin`: `R` lies in that local ring.
* `Charts.IsRegularLocalChart.map_w_mem_of_birational`: the birational test, `w₁ + a_i / w₂` lies in that local ring.
* `Charts.isStableAt_of_tight_split`: Lemma TB, stability from a split of the model generators into non-tight generators, tight generators and Hensel roots.

## The proofs

A residue coordinate `w_l` lies in `R`, so `|w_l| ≤ 1`, and its residue is transcendental over `k`, so it is non-zero and `|w_l| = 1`. Elements of `R` of absolute value `1` are inverted in `R` by the definition of `R` as a local ring. By `chartHensel_eq_hensClosure_localRing`, `H(C, a)` is the Hensel closure of the local ring of `k[A ∪ a]`, which gives the inclusion of that local ring in `H(C, a)`. Lemma TB then applies `isStableAt_of_generators` with the non-tight and the tight generators together.

## The choices

The tight hypothesis asks for a split `q + ε` and not for `g(ω) ∈ H(C, a)` outright, so that the residual `ε` can be supplied separately by the integrality of the tight rows. Lemma TB uses only `ω ∈ R` and `|ω| = 1` through the split, so it applies to scaled coordinates that are not residue coordinates of the chart.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- **A residue coordinate has absolute value `1`.** It lies in `R`, so `|w_l| ≤ 1`, and its residue is transcendental over `k`, so non-zero. -/
theorem IsRegularLocalChart.absVal_w (hC : IsRegularLocalChart L C) (l : Fin C.s) :
    absVal (C.w l) = 1 := by
  have hle := hC.absVal_le_one_of_mem_ring (hC.w_mem l)
  have hne : residue (C.w l) ≠ 0 := hC.residue_algebraicIndependent.ne_zero l
  exact le_antisymm hle (not_lt.1 fun hlt =>
    hne (Monomialization.residue_eq_zero_of_absVal_lt_one hlt))

/-- **A residue coordinate is a unit of `R`.** -/
theorem IsRegularLocalChart.isUnitIn_w (hC : IsRegularLocalChart L C) (l : Fin C.s) :
    IsUnitIn C.ring (C.w l) :=
  (isUnitIn_localRing_iff hC.model.2.2.2).2 ⟨hC.w_mem l, hC.absVal_w l⟩

/-- **The local ring of `k[A ∪ a]` lies in `H(C, a)`**: quotients of elements of `k[A ∪ a]` by denominators of absolute value `1` are in `H(C, a)`. -/
theorem localRing_adjoin_subset_chartHensel (C : Chart k κ) (a : Fin N → HahnSeries ℝ κ) :
    (localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) :
      Set (HahnSeries ℝ κ)) ⊆ chartHensel C a := by
  intro f hf
  rw [chartHensel_eq_hensClosure_localRing]
  exact le_hensClosure _ hf

/-- **`R` lies in the local ring of `k[A ∪ a]`.** -/
theorem ring_le_localRing_adjoin (C : Chart k κ) (a : Fin N → HahnSeries ℝ κ) :
    C.ring ≤ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) :=
  Monomialization.localRing_mono fun _ hf => Algebra.subset_adjoin (Or.inl hf)

/-- **The birational test.** If `g(w₁) = w₁ + a_i / w₂` on two residue coordinates, then `g(w₁)` lies in the local ring of `k[A ∪ a]`, hence in `H(C, a)`. -/
theorem IsRegularLocalChart.map_w_mem_of_birational (hC : IsRegularLocalChart L C)
    {l₁ l₂ : Fin C.s} {i : Fin N} (hgw : g (C.w l₁) = C.w l₁ + a i / C.w l₂) :
    g (C.w l₁) ∈ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) := by
  have hR := ring_le_localRing_adjoin C a
  have ha : a i ∈ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) :=
    Monomialization.mem_localRing_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  rw [hgw, div_eq_mul_inv]
  exact add_mem (hR (hC.w_mem l₁)) (mul_mem ha (hR (hC.isUnitIn_w l₂).2.2))

/-- **Lemma TB.** Let the model of `C` be `k[S ∪ T ∪ Θ]`, and let `g` be an isometric automorphism of `Ω` that fixes `k` and every `a_i`. Suppose that `g` and `g⁻¹` map the non-tight generators `S` into `H(C, a)`; that for each tight generator `ω ∈ T` the images `g(ω)` and `g⁻¹(ω)` are each `q + ε` with `q` in the local ring of `k[A ∪ a]` and `ε ∈ H(C, a)`; that `Θ` consists of Hensel roots over `k[S ∪ T]` whose images are within `1` of `H(C, a)`; and that `g(z_j) / z_j ∈ H(C, a)`. Then `g` is stable at `C`. -/
theorem isStableAt_of_tight_split (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ i, g (a i) = a i) {S T Θ : Set (HahnSeries ℝ κ)}
    (hA : C.model = Algebra.adjoin k (S ∪ T ∪ Θ))
    (hS : ∀ s ∈ S, g s ∈ chartHensel C a ∧ g.symm s ∈ chartHensel C a)
    (hT : ∀ ω ∈ T, ∃ q ∈ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪
      Set.range a)), g ω - q ∈ chartHensel C a)
    (hT' : ∀ ω ∈ T, ∃ q ∈ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪
      Set.range a)), g.symm ω - q ∈ chartHensel C a)
    (hΘ : ∀ θ ∈ Θ, ∃ P : Polynomial (HahnSeries ℝ κ), P.Monic ∧
      (∀ i, P.coeff i ∈ Algebra.adjoin k (S ∪ T)) ∧ P.eval θ = 0 ∧
      absVal (P.derivative.eval θ) = 1)
    (hnear : ∀ θ ∈ Θ, (∃ ϑ ∈ chartHensel C a, absVal (g θ - ϑ) < 1) ∧
      ∃ ϑ ∈ chartHensel C a, absVal (g.symm θ - ϑ) < 1)
    (hz : ∀ j, g (C.z j) / C.z j ∈ chartHensel C a) :
    IsStableAt C a g := by
  set H := hensClosure (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hsplit : ∀ y q : HahnSeries ℝ κ,
      q ∈ localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)) →
      y - q ∈ chartHensel C a → y ∈ chartHensel C a := by
    intro y q hq hy
    have hq' : q ∈ H := localRing_adjoin_subset_chartHensel C a hq
    have : y = (y - q) + q := by ring
    rw [this]
    exact H.add_mem hy hq'
  refine isStableAt_of_generators hg ha (S := S ∪ T) (Θ := Θ) hA hk ?_ hΘ hnear hz
  rintro s (hs | hs)
  · exact hS s hs
  · obtain ⟨q, hq, hgq⟩ := hT s hs
    obtain ⟨q', hq', hgq'⟩ := hT' s hs
    exact ⟨hsplit _ q hq hgq, hsplit _ q' hq' hgq'⟩

end Singularity.Charts
