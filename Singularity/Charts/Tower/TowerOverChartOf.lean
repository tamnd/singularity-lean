/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ExistsActionLift
import Singularity.Charts.Tower.OverChartBase
import Singularity.Charts.Tower.OverChartEventual
import Singularity.Charts.Tower.Overconvergent
import Singularity.Charts.Tower.StableTower
import Singularity.Charts.Tower.TowerLevels
import Singularity.Charts.Tower.TowerOfChartTower
import Singularity.Charts.Tower.ValueBetween

/-!
# The tower over a chart

This file derives the tower over a monomial chart (`Tower.ExistsTowerOverChart`) from the chart
tower over a chart with its eventual clauses (`Tower.ExistsChartTower`).

## Main results

* `Tower.existsTowerOverChart_of`: item B4.8 of route R1, from item B4.7.

## The proof

Each family has group-law data (`Bridge.IsometricFamily.nonempty_groupLawPick`); let `θ₁ < 1`
bound the floor `θ₀` and the nearness ratios of these data. The bottom chart `C₁` has monomial
denominators over `A`, has the elements of `S₁` and the non-zero twists of the data as adapted
monomials, and has `max θ₁ ϑ` below `logJacInf K C₁ ^ 4` (`Tower.exists_bottomChart`). The chart
tower `X` over `C₁` comes from `ExistsChartTower` with the floor `θ₁`.

The values of `K` are dense, so there are `ϖ ∈ K` with `θ₁ < |ϖ| < θ` and `ν₂ ∈ K` between the
threshold of the pushed letters and `ρ⁻¹`; the element `r` with `ρA |r| = 1` lies above the
threshold of the extra letters. Far enough up over the second chart of `X`, the lifts along `ν₂`
and `r`, the clauses that name the second chart, the images of that chart's ring under each `g`
and the coordinate quotients at `ϖ` are all available; a chart `C₂` there in which `ν₂`, `r`, `ϖ`,
the elements of `S₂` and the `d / r` are adapted is the second chart of the tower record. The upper
charts come from `Tower.exists_upperCharts`, and the record from `Tower.TowerData.ofChartTowerA`.
Its compatibility with the group laws is `Tower.TowerData.isGroupLawCompatible_of`, with the second
chart of `X` as the middle chart.

This is item B4.8 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Letter

/-- **Item B4.8.** The tower over a monomial chart, from the chart tower over a chart with its
eventual clauses. -/
theorem existsTowerOverChart_of (h7 : ExistsChartTower.{u}) : ExistsTowerOverChart.{u} := by
  classical
  have h4 : ExistsActionLift.{u} :=
    existsActionLift_of fun κ _ => HenselFun.overconvergentEvaluation κ
  intro k κ p _ _ _ _ _ _ _ h₀ h₁ K hK hLM hF hc hcyc N a ha n FF hgl P nA ℓA hℓA A hA S₁ hS₁
    θ₀ hθ₀
  have hdir := HasLM.directed hLM
  obtain ⟨G⟩ : Nonempty (∀ t, GroupLawPick (FF t)) := ⟨fun t =>
    (Bridge.IsometricFamily.nonempty_groupLawPick (p := p) h₀ h₁ hK ha (FF t) (hgl t)).some⟩
  -- The floor `θ₁` bounds `θ₀` and the nearness ratios of the group-law data.
  obtain ⟨θ₁, hθ₁, hθ₀₁, hϑ₁⟩ : ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ θ₀ ≤ θ₁ ∧ ∀ t, (G t).ϑ ≤ θ₁ :=
    ⟨max θ₀ (Finset.univ.sup fun t => (G t).ϑ),
      max_lt hθ₀ ((Finset.sup_lt_iff zero_lt_one).2 fun t _ => (G t).ϑ_lt), le_max_left _ _,
      fun t => (Finset.le_sup (f := fun t => (G t).ϑ) (Finset.mem_univ t)).trans
        (le_max_right _ _)⟩
  obtain ⟨ρ₀, hρ₀, ϑ, hϑ, H⟩ := h7 k κ p h₀ h₁ K hK hLM hF hc hcyc N a ha n FF P nA ℓA hℓA
  -- The bottom chart, with the non-zero twists of the group-law data adapted.
  set S₁' : Finset (HahnSeries ℝ κ) := S₁ ∪
    ((Finset.univ : Finset (Fin n × Fin N)).image fun x => (G x.1).c x.2).filter (· ≠ 0)
  have hS₁' : ∀ x ∈ S₁', x ∈ K ∧ x ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hS₁ x hx
    · obtain ⟨hx, hx0⟩ := Finset.mem_filter.1 hx
      obtain ⟨⟨t, i⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(G t).c_mem i, hx0⟩
  obtain ⟨C₁, hC₁, hden, hadS, hlog⟩ := exists_bottomChart hLM hF hA S₁' hS₁' (max_lt hθ₁ hϑ)
  have hcC : ∀ t i, (G t).c i ∈ C₁.ring := by
    intro t i
    by_cases h0 : (G t).c i = 0
    · rw [h0]
      exact zero_mem _
    · exact (hadS _ (Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩, h0⟩))).2.1 ((G t).c_le i)
  obtain ⟨ρ₁, hρ₁, H⟩ := H C₁ hC₁ θ₁ hlog
  refine ⟨C₁, hC₁, hden, fun x hx => hadS x (Finset.mem_union_left _ hx), min ρ₀ ρ₁,
    lt_min hρ₀ hρ₁, ?_⟩
  rintro ρA hρA hρA₁ ⟨r, hrK, hr⟩ Dn hDn S₂ hS₂
  obtain ⟨X, -, hXρA, hθX, -, ⟨ϱ₂, -, hϱ₂, E₂⟩, ⟨ϱA, -, hϱA, EA⟩, Etop⟩ := H ρA hρA hρA₁
  -- The values `ϖ`, `ν₂` and `r`.
  obtain ⟨ϖ, hϖK, hϖlo, hϖhi⟩ := exists_mem_absVal_between_of_not_isAddCyclic hcyc hθX
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    simp at hϖlo
  have hρX0 : X.ρ ≠ 0 := (zero_lt_one.trans X.one_lt_ρ).ne'
  obtain ⟨ν₂, hν₂K, hν₂lo, hν₂hi⟩ :=
    exists_mem_absVal_between_of_not_isAddCyclic hcyc ((NNReal.lt_inv_iff_mul_lt hρX0).2 hϱ₂)
  have hν₂0 : ν₂ ≠ 0 := by
    rintro rfl
    simp at hν₂lo
  have hν₂1 : absVal ν₂ < 1 := hν₂hi.trans (inv_lt_one_of_one_lt₀ X.one_lt_ρ)
  have hν₂ρ : X.ρ * absVal ν₂ ≤ 1 := by
    rw [mul_comm]
    exact ((NNReal.lt_inv_iff_mul_lt hρX0).1 hν₂hi).le
  have hr' : absVal r = ρA⁻¹ := eq_inv_of_mul_eq_one_right hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hr1 : absVal r < 1 := hr' ▸ inv_lt_one_of_one_lt₀ hρA
  have hrlo : ϱA < absVal r := by
    rw [hr', NNReal.lt_inv_iff_mul_lt (zero_lt_one.trans hρA).ne', ← hXρA]
    exact hϱA
  have hrρ : X.ρA * absVal r ≤ 1 := by rw [hXρA, hr]
  -- The second chart, far enough up over the second chart of `X`.
  have ev := ((((E₂ ⟨ν₂, hν₂K⟩ hν₂lo hν₂1 hν₂ρ).and hdir (EA ⟨r, hrK⟩ hrlo hr1 hrρ)).and hdir
    Etop).and hdir (EventuallyDom.forall_fintype hdir X.mono.2 fun t =>
      (FF t).eventuallyDom_map_ring hLM ha X.mono.2)).and hdir
    (EventuallyDom.forall_fintype hdir X.mono.2 fun t =>
      (G t).eventuallyDom_quot hLM hC₁ X.mono.2 hϖK ((hϑ₁ t).trans hϖlo.le))
  have hΦ : ∀ φ ∈ insert ν₂ (insert r (insert ϖ (S₂ ∪ Dn.image (· / r)))), φ ∈ K ∧ φ ≠ 0 := by
    intro φ hφ
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hφ
    rcases hφ with rfl | rfl | rfl | hφ | ⟨d, hd, rfl⟩
    · exact ⟨hν₂K, hν₂0⟩
    · exact ⟨hrK, hr0⟩
    · exact ⟨hϖK, hϖ0⟩
    · exact hS₂ φ hφ
    · exact ⟨K.div_mem (hDn d hd).1 hrK, div_ne_zero (hDn d hd).2.1 hr0⟩
  obtain ⟨C₂, hC₂, hd₂, had₂, ⟨⟨⟨P₂, PA⟩, Ptop⟩, Pg⟩, Pq⟩ := ev.exists_adapted hLM _ hΦ
  have hadν := had₂ ν₂ (Finset.mem_insert_self _ _)
  have hadr := had₂ r (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hadϖ := had₂ ϖ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_self _ _)))
  have hadT : ∀ x ∈ S₂ ∪ Dn.image (· / r), IsAdapted C₂ x := fun x hx =>
    had₂ x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
  have hle : C₁.ring ≤ C₂.ring := (hd₂.trans_of_isMonomialChart hC₂ (X.h₂ true).dom).ring_le
  obtain ⟨hν₂C, T₂, hT₂⟩ := P₂ hC₂ hadν
  obtain ⟨hrC, TA, hTA⟩ := PA hC₂ hadr
  -- The upper charts.
  obtain ⟨C₃, C₄, ν₃, ν₄, h₃, h₄, ρ, T₃, T₄, hρ, hρX, hC₃, hC₄, hν2, hν3, hν4, hr23, hr34, hT₃,
      hT₄⟩ := exists_upperCharts hLM (fun x y hxy _ => exists_mem_absVal_between_of_not_isAddCyclic
        hcyc hxy) P.Θ P.Θi (fun C hC b => by
          cases b
          · exact h4 k κ p h₀ h₁ K hK hLM hF C hC P.e P.Θi P.gr.2
          · exact h4 k κ p h₀ h₁ K hK hLM hF C hC P.e P.Θ P.gr.1) hC₂ ⟨ν₂, hν₂K⟩
      (fun h => hν₂0 (congrArg Subtype.val h)) hν₂1 X.one_lt_ρ
  refine ⟨TowerData.ofChartTowerA X hC₂ hle (Ptop hC₂ hle) ⟨⟨ν₂, hν₂K⟩, hν₂C⟩ T₂ hT₂
    ⟨⟨r, hrK⟩, hrC⟩ hadr.1 hrρ TA hTA hC₃ hC₄ ⟨ν₃, h₃⟩ ⟨ν₄, h₄⟩ hρ hρX ⟨hν2, hν3, hν4⟩
    ⟨hr23, hr34⟩ T₃ hT₃ T₄ hT₄, rfl, rfl, HEq.rfl, HEq.rfl, hXρA, hr,
    fun d hd => hadT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)),
    hθ₀₁.trans_lt hθX, fun x hx => hadT x (Finset.mem_union_left _ hx), ?_⟩
  -- The group laws, with the second chart of `X` as the middle chart.
  exact TowerData.isGroupLawCompatible_of G hcC (C := X.C₂) X.mono.2 (X.h₂ true).dom hd₂
    (fun t f hf => X.g_mem t true f hf) (fun t => (Pg t).1) (fun t => (Pg t).2) hadϖ.1 hϖhi.le Pq

end Singularity.Charts.Tower
