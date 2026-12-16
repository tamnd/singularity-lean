/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaAxis
import Singularity.Charts.Proof.CorankDrop

/-!
# The corank drops at the push point of the chart tower

The step of the proof of Statement C (Volume 10, Chapter 21, Section 21.3, Part 4) pushes a field `L` to
one of smaller corank (item Θ4-b of route Θ, with option (a) of Θ6). Here the push is read off a chart
tower `T` of `L` over any tuple `a`. Let `Q : L → Ω` be a `k`-embedding that agrees on `L ∩ H(C, a)`
with the tower over the inclusion at a parameter `s`, where `s` is a Gauss tuple of common radius
`t ≤ ρ` over `L(a)` and `-log t` is off the `ℚ`-span of the orders of `L(a)`.

* **Nearness, with no finite set.** The inclusion of `H(C', a)` is a ball point, so the tower at `s` is
  a ball point of `H(C, a)` (`ChartTowerθ.ballPoint`). Hence `Q` moves each monomial coordinate `z_i`
  of the chart by less than `|z_i|` and each residue coordinate `w_l` by less than `1`. On a monomial
  chart these coordinates carry the whole rational rank and residue transcendence degree, so this is
  the nearness `Charts.corank_lt_of_isMonomialChart` asks for.
* **The witness order.** If an element `g` of the ring of the chart has `|g| < |Q g|`, then the
  dominant term of the expansion of the tower at `s` is not the constant term, so the order of `Q g`
  is off the span of the orders of `L(a)` (`ChartTowerθ.order_eval_not_mem_span`), hence off that of
  `L`.

So `cork Q(L) < cork L`. An expanding tower supplies the witness at every Gauss tuple of radius in
`(ρ', ρ]`. In the push form the parameter is `s′ / u` for a Gauss tuple `(u, s′)` of radii
`(r, 1, …, 1)`, of radius `r⁻¹` (`Charts.isGaussTuple_div`).

## Main results

* `Charts.ChartTowerθ.corank_lt_of_eval`: the corank drops under an embedding that agrees with the
  tower at a Gauss tuple, given an element of the ring of the chart whose value the tower raises.
* `Charts.ChartTowerθ.exists_corank_lt`: for an expanding tower with expansions there is `ρ' ∈ (1, ρ)`
  such that every such embedding at a Gauss tuple of radius in `(ρ', ρ]` lowers the corank.
* `Charts.ChartTowerθ.exists_corank_lt_div`: the same at the push point `s′ / u`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {e : ℕ}
  {ϑ : ℝ≥0} {Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ)}

/-- **The corank drops at a Gauss point of the tower.** Let `Q` be a `k`-embedding of `L` that agrees
on `L ∩ H(C, a)` with the tower over the inclusion at a Gauss tuple `s` of common radius `t ≤ ρ` over
`L(a)`, with `-log t` off the `ℚ`-span of the orders of `L(a)`. If the tower raises the value of some
`g` in the ring of the chart, then `cork Q(L) < cork L`. -/
theorem ChartTowerθ.corank_lt_of_eval {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) (hL : L.FG)
    (Q : L →ₐ[k] Ω) {t : ℝ≥0} {s : Fin e → Ω} (hs : IsGaussTuple (adjoinTuple L a) s fun _ => t)
    (ht : t ≤ T.ρ)
    (hlog : -Real.log t ∉
      Submodule.span ℚ {x : ℝ | ∃ g ∈ adjoinTuple L a, g ≠ 0 ∧ g.order = x})
    (hQ : ∀ (f : chartHenselSubring T.H.C a) (hf : (f : Ω) ∈ L),
      Q ⟨f, hf⟩ = T.eval (chartHenselSubring T.H.C' a).subtype s f)
    {g : Ω} (hgR : g ∈ T.H.C.ring)
    (hlt : absVal g < absVal (T.eval (chartHenselSubring T.H.C' a).subtype s
      ⟨g, mem_chartHenselSubring_of_mem_ring hgR⟩)) :
    corank Q.fieldRange < corank L := by
  have hRL : ∀ f ∈ T.H.C.ring, f ∈ L := by
    rintro _ ⟨x, hx, y, hy, -, rfl⟩
    exact div_mem (T.H.chart.model.2.1 hx) (T.H.chart.model.2.1 hy)
  have hB : IsBallPoint k (chartHenselSubring T.H.C a) T.H.C.z 0
      (T.eval (chartHenselSubring T.H.C' a).subtype s) :=
    T.ballPoint _ (IsBallPoint.subtype _ T.H.chart'.z_ne_zero 0) s
      fun i => (hs.absVal_eq i).trans_le ht
  have hgH : g ∈ chartHenselSubring T.H.C a := mem_chartHenselSubring_of_mem_ring hgR
  have hQg : Q ⟨g, hRL g hgR⟩ = T.eval (chartHenselSubring T.H.C' a).subtype s ⟨g, hgH⟩ :=
    hQ ⟨g, hgH⟩ (hRL g hgR)
  refine corank_lt_of_isMonomialChart hL T.H.chart Q (fun i h => ?_) (fun l h => ?_)
    ⟨g, hRL g hgR⟩ ?_ ?_
  · have hm := mem_chartHenselSubring_of_mem_ring (a := a) (T.H.chart.z_mem i)
    exact (congrArg (fun x => absVal (x - T.H.C.z i)) (hQ ⟨_, hm⟩ h)).trans_lt (hB.coord i hm)
  · have hm := mem_chartHenselSubring_of_mem_ring (a := a) (T.H.chart.w_mem l)
    exact (congrArg (fun x => absVal (x - T.H.C.w l)) (hQ ⟨_, hm⟩ h)).trans_lt (hB.near ⟨_, hm⟩)
  · rw [hQg]
    intro h0
    rw [h0, map_zero] at hlt
    exact (not_lt.2 zero_le) hlt
  · rw [hQg]
    intro hmem
    exact T.order_eval_not_mem_span hT ⟨g, hgH⟩ hs ht hlog hlt
      (Submodule.span_mono (by rintro x ⟨f, hf, hf0, hfx⟩; exact ⟨f, le_adjoinTuple L a hf, hf0, hfx⟩)
        hmem)

/-- **The corank drops near an expanding tower.** For a tower with expansions that is expanding, there
is `ρ' ∈ (1, ρ)` such that every `k`-embedding of `L` that agrees on `L ∩ H(C, a)` with the tower at a
Gauss tuple of common radius `t ∈ (ρ', ρ]` over `L(a)`, with `-log t` off the `ℚ`-span of the orders
of `L(a)`, lowers the corank. -/
theorem ChartTowerθ.exists_corank_lt {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion)
    (hE : T.IsExpanding) (hL : L.FG) :
    ∃ ρ' : ℝ≥0, 1 < ρ' ∧ ρ' < T.ρ ∧ ∀ (t : ℝ≥0) (s : Fin e → Ω), ρ' < t → t ≤ T.ρ →
      IsGaussTuple (adjoinTuple L a) s (fun _ => t) →
      -Real.log t ∉ Submodule.span ℚ {x : ℝ | ∃ g ∈ adjoinTuple L a, g ≠ 0 ∧ g.order = x} →
      ∀ Q : L →ₐ[k] Ω, (∀ (f : chartHenselSubring T.H.C a) (hf : (f : Ω) ∈ L),
        Q ⟨f, hf⟩ = T.eval (chartHenselSubring T.H.C' a).subtype s f) →
        corank Q.fieldRange < corank L := by
  obtain ⟨ρ', h1, h2, g, hgR, hg⟩ := hE
  exact ⟨ρ', h1, h2, fun t s ht1 ht hs hlog Q hQ =>
    ChartTowerθ.corank_lt_of_eval hT hL Q hs ht hlog hQ hgR (hg t s ht1 ht hs _)⟩

/-- **The corank drops at the push point.** The form of `ChartTowerθ.exists_corank_lt` used by the
push: the parameter is `s′ / u` for a Gauss tuple `(u, s′)` of radii `(r, 1, …, 1)` over `L(a)`,
which is a Gauss tuple of radius `r⁻¹`, with `ρ' < r⁻¹ ≤ ρ` and `-log r` off the `ℚ`-span of the
orders of `L(a)`. -/
theorem ChartTowerθ.exists_corank_lt_div {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion)
    (hE : T.IsExpanding) (hL : L.FG) :
    ∃ ρ' : ℝ≥0, 1 < ρ' ∧ ρ' < T.ρ ∧ ∀ (r : ℝ≥0) (u : Ω) (s' : Fin e → Ω), 0 < r → ρ' < r⁻¹ →
      r⁻¹ ≤ T.ρ →
      IsGaussTuple (adjoinTuple L a) (Fin.cons (α := fun _ => Ω) u s')
        (Fin.cons (α := fun _ => ℝ≥0) r 1) →
      -Real.log r ∉ Submodule.span ℚ {x : ℝ | ∃ g ∈ adjoinTuple L a, g ≠ 0 ∧ g.order = x} →
      ∀ Q : L →ₐ[k] Ω, (∀ (f : chartHenselSubring T.H.C a) (hf : (f : Ω) ∈ L),
        Q ⟨f, hf⟩ = T.eval (chartHenselSubring T.H.C' a).subtype (fun i => s' i / u) f) →
        corank Q.fieldRange < corank L := by
  obtain ⟨ρ', h1, h2, h⟩ := ChartTowerθ.exists_corank_lt hT hE hL
  refine ⟨ρ', h1, h2, fun r u s' hr hr1 hr2 hg hlog Q hQ => ?_⟩
  refine h r⁻¹ _ hr1 hr2 (isGaussTuple_div hr hg) (fun hmem => hlog ?_) Q hQ
  rw [NNReal.coe_inv, Real.log_inv, neg_neg] at hmem
  exact Submodule.neg_mem _ hmem

end Singularity.Charts
