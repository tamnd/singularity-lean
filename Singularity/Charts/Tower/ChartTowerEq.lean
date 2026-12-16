/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ChartTowerUp
import Singularity.Charts.Proof.ThetaPushBall
import Singularity.Charts.Proof.BallPointExtend
import Singularity.Charts.Letter.GaussFiber

/-!
# The clauses of a chart tower on a higher chart

Item B4.7 of block B4 of route R1 of Statement C (#1435) reads the clauses of a chart tower that
name its second chart `C₂` on the monomial charts `C'` above `C₂`. This file first gives the
points and the flows that this needs. The points of `H(C₂, a)` and of `H(C', a)` that extend a
point of the product chart are unique, so the one on `C'` restricts to the one on `C₂`. The flows
of the families map the product chart of `C₁` into `H(C₂, a)`.

## Main results

* `Tower.extendToHensel_eq`: a local contraction of `H(C, a)` that extends a point `π` of the
  product chart is the chosen extension of `π`.
* `Tower.extendToHensel_restrictChartPt`: when `π` has such an extension, the extension of the
  restriction of `π` is the restriction of the extension of `π`.
* `Tower.flow_mem_chartHenselSubring`: a flow that maps the ring of `C₁` into `H(C₂, a)` maps the
  ring of the product chart of `C₁` into `H(C₂, a)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

section Extend

variable {C C₂ C' : Chart k κ}

/-- A local contraction of `H(C, a)` that extends the point `π` of the product chart is the chosen
extension of `π`: the extension exists, and two local contractions out of a Hensel closure that
agree on the ring it closes are equal. -/
theorem extendToHensel_eq (π : ChartPt C a) (σ : chartHenselSubring C a →+* HahnSeries ℝ κ)
    (hσ : IsLocalContraction σ) (hσπ : ∀ f, σ (inclHens C a f) = π f) :
    extendToHensel π = σ := by
  have hex : ∃ π' : chartHenselSubring C a →+* HahnSeries ℝ κ, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C a f) = π f := ⟨σ, hσ, hσπ⟩
  rw [extendToHensel, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine ringHom_ext_hensClosure h1 hσ fun x hx => ?_
  have hxR : x ∈ (Monomialization.productChart C a).ring :=
    (Subring.closure_le (t := (chartBaseRing C a).toSubring)).2
      ring_union_range_subset_chartBaseRing hx
  exact (h2 ⟨x, hxR⟩).trans (hσπ ⟨x, hxR⟩).symm

/-- When the point `π` of the product chart has an extension to `H(C, a)` that is a local
contraction, the chosen extension is one. -/
theorem extendToHensel_spec {π : ChartPt C a}
    (hπ : ∃ π' : chartHenselSubring C a →+* HahnSeries ℝ κ, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C a f) = π f) :
    IsLocalContraction (extendToHensel π) ∧ ∀ f, extendToHensel π (inclHens C a f) = π f := by
  rw [extendToHensel, dite_eq_left hπ]
  exact hπ.choose_spec

/-- **Extensions restrict.** If the ring of `C₂` lies in the ring of `C'` and the point `π` of the
product chart of `C'` has an extension to `H(C', a)` that is a local contraction, then the chosen
extension of the restriction of `π` is the chosen extension of `π` on `H(C₂, a) ⊆ H(C', a)`. -/
theorem extendToHensel_restrictChartPt (h : C₂.ring ≤ C'.ring) {π : ChartPt C' a}
    (hπ : ∃ π' : chartHenselSubring C' a →+* HahnSeries ℝ κ, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C' a f) = π f) (f : chartHenselSubring C₂ a) :
    extendToHensel (restrictChartPt π h) f =
      extendToHensel π ⟨f, chartHenselSubring_mono (fun _ hx => h hx) a f.2⟩ := by
  obtain ⟨h1, h2⟩ := extendToHensel_spec hπ
  have hH := chartHenselSubring_mono (fun _ hx => h hx) a
  have hσ : IsLocalContraction ((extendToHensel π).comp (Subring.inclusion hH)) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [RingHom.comp_apply]
      exact h1.1 _
    · rw [RingHom.comp_apply]
      refine h1.2 _ ?_
      rw [Subring.coe_inclusion]
      exact hx
  have e := extendToHensel_eq (restrictChartPt π h) _ hσ fun g => by
    rw [RingHom.comp_apply, restrictChartPt_apply, ← h2]
    exact congrArg (extendToHensel π) (Subtype.ext rfl)
  exact (RingHom.congr_fun e f).trans
    ((RingHom.comp_apply _ _ f).trans (congrArg (extendToHensel π) (Subtype.ext rfl)))

end Extend

/-- **Flows of the product chart.** If a flow of the isometric family `Φ` maps the ring of `C₁`
into `H(C₂, a)`, it maps the ring of the product chart of `C₁` into `H(C₂, a)`: the flow fixes `k`
and `a`, so it maps the model of the product chart into `H(C₂, a)`, and it keeps the absolute
value, so the denominators of absolute value `1` go to units of the Hensel closed ring
`H(C₂, a)`. -/
theorem flow_mem_chartHenselSubring {K : IntermediateField k (HahnSeries ℝ κ)}
    (Φ : Bridge.IsometricFamily K a) (b : Bool) {C₁ C₂ : Chart k κ}
    (hg : ∀ f ∈ C₁.ring, Φ.flow b f ∈ chartHensel C₂ a) {f : HahnSeries ℝ κ}
    (hf : f ∈ (Monomialization.productChart C₁ a).ring) :
    Φ.flow b f ∈ chartHenselSubring C₂ a := by
  have hk : ∀ c : k, Φ.flow b (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (HahnSeries ℝ κ) c := by
    intro c
    cases b
    · exact Φ.g.symm_apply_eq.2 (Φ.fixesGround c).symm
    · exact Φ.fixesGround c
  have hA : ∀ x ∈ Algebra.adjoin k ((C₁.model : Set (HahnSeries ℝ κ)) ∪ Set.range a),
      Φ.flow b x ∈ chartHenselSubring C₂ a := by
    intro x hx
    have hx' :
        x ∈ (Algebra.adjoin k ((C₁.model : Set (HahnSeries ℝ κ)) ∪ Set.range a)).toSubring := hx
    rw [Algebra.adjoin_eq_ring_closure] at hx'
    refine (Subring.closure_le (t := (chartHenselSubring C₂ a).comap (Φ.flow b).toRingHom)).2 ?_
      hx'
    rintro g (⟨c, rfl⟩ | hg' | ⟨i, rfl⟩)
    · show Φ.flow b (algebraMap k (HahnSeries ℝ κ) c) ∈ chartHenselSubring C₂ a
      rw [hk]
      exact mem_chartHenselSubring_of_mem_ring (C₂.ring.algebraMap_mem c)
    · exact hg g (Monomialization.mem_localRing_of_mem hg')
    · show Φ.flow b (a i) ∈ chartHenselSubring C₂ a
      rw [Φ.flow_param]
      exact mem_chartHenselSubring_apply i
  exact map_mem_of_mem_localRing (Φ.isIsometric_flow b) (isHenselClosed_hensClosure _) hA hf

end Singularity.Charts.Tower
