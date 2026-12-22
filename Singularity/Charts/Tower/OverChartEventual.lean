/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.GroupLawPick
import Singularity.Charts.Tower.HensCharts.Eventually
import Singularity.Charts.Tower.OverChartLifts

/-!
# The group-law clauses of the tower over a chart, far enough up

The tower record over a chart is compatible with the group laws of its families when two kinds of
elements lie in Hensel rings of the upper chart: the images of the ring of a chart under each
automorphism `g`, together with the ratios `g(z_i) / z_i`, and the quotients of the coordinates of
the bottom chart by the group-law data. Each such element lies in a henselization and has absolute
value at most `1`, so it lies in the Hensel ring of every monomial chart far enough up. This file
proves these two facts and assembles the compatibility from them.

## Main results

* `Tower.eventuallyDom_mem_chartHensel`: an element of absolute value at most `1` of the
  henselization of `K(b)` lies in `H(C', b)` far enough up.
* `Bridge.IsometricFamily.eventuallyDom_map_ring`: far enough up, `g` maps the ring of a chart
  into `H(C', a)` and `g(z_i) / z_i ∈ H(C', a)`.
* `Tower.GroupLawPick.eventuallyDom_quot`: far enough up, the coordinate quotients of group-law
  data lie in `H(C', (a', a''))`.
* `Tower.TowerData.isGroupLawCompatible_of`: a tower record with these clauses is compatible with
  the group laws.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

local notation "Ω" => HahnSeries ℝ κ

namespace Tower

/-- An element `z` with `|z| ≤ 1` of the henselization of `K(b)`, for a Gauss tuple `b` of radius
`1`, lies in `H(C', b)` for every monomial chart `C'` far enough up over `C`, when `K` has LM. The
finite set `X ⊆ K` of `exists_finset_forall_mem_of_mem_henselization` lies in the ring of `C'` far
enough up, and `H(C', b)` is a Hensel closed ring that contains this ring and the `b_i`. -/
theorem eventuallyDom_mem_chartHensel (hLM : HasLM K) (hC : IsMonomialChart K C) {N : ℕ}
    {b : Fin N → Ω} (hb : IsGaussTuple K b 1) {z : Ω} (hz : z ∈ henselization (adjoinTuple K b))
    (hz1 : absVal z ≤ 1) : EventuallyDom K C fun C' => z ∈ chartHensel C' b := by
  obtain ⟨X, hX, hXS⟩ := exists_finset_forall_mem_of_mem_henselization hb hz hz1
  refine (eventuallyDom_forall_mem_ring hLM hC X hX).mono fun C' _ hR => ?_
  set D := Subring.closure ((C'.ring : Set Ω) ∪ Set.range b)
  have hDH : ∀ x ∈ (C'.ring : Set Ω) ∪ Set.range b, x ∈ hensClosure D :=
    fun x hx => le_hensClosure D (Subring.subset_closure hx)
  exact hXS _ (isHenselClosed_hensClosure D) (fun i => hDH _ (Or.inr ⟨i, rfl⟩))
    fun x hx => hDH _ (Or.inl (hR x hx))

end Tower

open Tower

/-- **The family maps a chart into the Hensel ring of every chart far enough up.** For a monomial
chart `C` and an isometric family `Φ` over a Gauss tuple `a`, far enough up over `C` the map `g`
sends the ring of `C` into `H(C', a)`, and `g(z_i) / z_i ∈ H(C', a)`. The images of finitely many
generators of the affine model of `C` and the ratios `g(z_i) / z_i` lie in the henselization of
`K(a)` with absolute value at most `1`, so they lie in `H(C', a)` far enough up; this Hensel closed
ring then contains the image of the whole local ring (`map_mem_of_mem_localRing`). -/
theorem Bridge.IsometricFamily.eventuallyDom_map_ring (hLM : HasLM K) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple K a 1) (Φ : Bridge.IsometricFamily K a) (hC : IsMonomialChart K C) :
    EventuallyDom K C fun C' => (∀ f ∈ C.ring, Φ.g f ∈ chartHensel C' a) ∧
      ∀ i, Φ.g (C.z i) / C.z i ∈ chartHensel C' a := by
  classical
  obtain ⟨s, hs⟩ := hC.model.1
  set E := henselizationField (adjoinTuple K a)
  have hKE : K ≤ E := (le_adjoinTuple K a).trans (le_henselizationField _)
  have hE : ∀ x ∈ K, Φ.g x ∈ E := fun x hx => by
    have h : Φ.g x ∈ Φ.g '' henselization (adjoinTuple K a) :=
      ⟨x, by rw [← coe_henselizationField]; exact hKE hx, rfl⟩
    rw [Φ.image_henselization, ← coe_henselizationField] at h
    exact h
  have hzK : ∀ i, C.z i ∈ K := fun i => hC.model.localRing_subset (hC.z_mem i)
  have hev : ∀ x : s ⊕ Fin C.r, EventuallyDom K C fun C' =>
      Sum.elim (fun x : s => Φ.g x) (fun i => Φ.g (C.z i) / C.z i) x ∈ chartHensel C' a := by
    rintro (⟨x, hx⟩ | i)
    · have hxA : x ∈ C.model := by
        rw [← hs]
        exact Algebra.subset_adjoin hx
      refine eventuallyDom_mem_chartHensel hLM hC ha ?_ ?_
      · rw [← coe_henselizationField]
        exact hE x (hC.model.2.1 hxA)
      · show absVal (Φ.g x) ≤ 1
        rw [Φ.isIsometric]
        exact hC.model.2.2.2 x hxA
    · refine eventuallyDom_mem_chartHensel hLM hC ha ?_ ?_
      · rw [← coe_henselizationField]
        exact E.div_mem (hE _ (hzK i)) (hKE (hzK i))
      · show absVal (Φ.g (C.z i) / C.z i) ≤ 1
        rw [map_div₀, Φ.isIsometric]
        exact div_le_one_of_le₀ le_rfl zero_le
  refine (EventuallyDom.forall_fintype (HasLM.directed hLM) hC hev).mono fun C' _ h => ?_
  set D := Subring.closure ((C'.ring : Set Ω) ∪ Set.range a)
  refine ⟨fun f hf => ?_, fun i => h (Sum.inr i)⟩
  refine map_mem_of_mem_localRing Φ.isIsometric (isHenselClosed_hensClosure D) (fun x hx => ?_) hf
  rw [← hs] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h (Sum.inl ⟨x, hx⟩)
  | algebraMap r =>
    rw [Φ.fixesGround r]
    exact le_hensClosure D (Subring.subset_closure (Or.inl (C'.ring.algebraMap_mem r)))
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy

namespace Tower

/-- **The coordinate quotients lie in the Hensel ring far enough up.** For group-law data `G`, a
monomial chart `C₁` and `ϖ ∈ K` with `ϑ ≤ |ϖ|`, each `(Q₂ ξ_l - Q₃ ξ_l) / (ϖ n_l)` lies in the
henselization of `K(a', a'')` (`G.hens`) and has absolute value at most `1` (`G.near` and
`IsRegularLocalChart.absVal_coord_le_normalizer`), so it lies in `H(C', (a', a''))` far enough up
over any monomial chart `C`. -/
theorem GroupLawPick.eventuallyDom_quot (hLM : HasLM K) {N : ℕ} {a : Fin N → Ω}
    {Φ : Bridge.IsometricFamily K a} (G : GroupLawPick Φ) {C₁ : Chart k κ}
    (hC₁ : IsMonomialChart K C₁) (hC : IsMonomialChart K C) {ϖ : Ω} (hϖK : ϖ ∈ K)
    (hϑ : G.ϑ ≤ absVal ϖ) :
    EventuallyDom K C fun C' => ∀ l,
      (G.Q₂ (ofAmbient K (C₁.coord l)) - G.Q₃ (ofAmbient K (C₁.coord l))) /
        (ϖ * C₁.normalizer l) ∈ chartHensel C' (Fin.append G.a' G.a'') := by
  refine EventuallyDom.forall_fintype (HasLM.directed hLM) hC fun l => ?_
  set E := henselizationField (adjoinTuple K (Fin.append G.a' G.a''))
  have hKE : K ≤ E := (le_adjoinTuple K _).trans (le_henselizationField _)
  have hξ := hC₁.toIsRegularLocalChart.coord_mem l
  have hnE : C₁.normalizer l ∈ E := by
    rcases l with i | l
    · exact hKE hξ
    · exact E.one_mem
  refine eventuallyDom_mem_chartHensel hLM hC G.gauss ?_ ?_
  · rw [← coe_henselizationField]
    have h₂ := (G.hens (ofAmbient K (C₁.coord l))).1
    have h₃ := (G.hens (ofAmbient K (C₁.coord l))).2
    rw [← coe_henselizationField] at h₂ h₃
    exact E.div_mem (E.sub_mem h₂ h₃) (E.mul_mem (hKE hϖK) hnE)
  · rw [map_div₀, map_mul]
    refine div_le_one_of_le₀ ((G.near _).trans ?_) zero_le
    rw [ofAmbient_of_mem hξ]
    exact mul_le_mul' hϑ (hC₁.toIsRegularLocalChart.absVal_coord_le_normalizer l)

variable {p : ℕ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}

/-- **Compatibility with the group laws from group-law data.** A tower record `Y`, group-law data
`G t` for every family with twists in the ring of `Y.C₁`, a monomial chart `C` between `Y.C₁` and
`Y.C₂` with the three `g`-clauses, and a monomial `ϖ` of `Y.C₂` with `|ϖ| ≤ θ` at which the
coordinate quotients lie in `H(Y.C₂, (a', a''))`: then `Y` is compatible with the group laws. The
bound `|Q₂ f - Q₃ f| < 1` on the ring of `Y.C₁` is `G.near` with `|f| ≤ 1`. -/
theorem TowerData.isGroupLawCompatible_of {Y : TowerData p K a FF ℓA}
    (G : ∀ t, GroupLawPick (FF t)) (hc : ∀ t i, (G t).c i ∈ Y.C₁.ring)
    (hC : IsMonomialChart K C) (h₁C : C.Dominates Y.C₁) (hC₂ : Y.C₂.Dominates C)
    (hg₁ : ∀ t, ∀ f ∈ Y.C₁.ring, (FF t).g f ∈ chartHensel C a)
    (hg₂ : ∀ t, ∀ f ∈ C.ring, (FF t).g f ∈ chartHensel Y.C₂ a)
    (hgz : ∀ t i, (FF t).g (C.z i) / C.z i ∈ chartHensel Y.C₂ a)
    {ϖ : Ω} (hϖ : IsMonomial Y.C₂ ϖ) (hϖθ : absVal ϖ ≤ Y.θ)
    (hq : ∀ t l, ((G t).Q₂ (ofAmbient K (Y.C₁.coord l)) -
      (G t).Q₃ (ofAmbient K (Y.C₁.coord l))) / (ϖ * Y.C₁.normalizer l) ∈
        chartHensel Y.C₂ (Fin.append (G t).a' (G t).a'')) :
    Y.IsGroupLawCompatible := by
  intro t
  refine ⟨(G t).c, (G t).a', (G t).a'', C, (G t).Q₁, (G t).Q₂, (G t).Q₃, ϖ, hc t, (G t).gauss,
    hC, h₁C, hC₂, (G t).moves₁, (G t).moves₂, (G t).moves₃, hg₁ t, hg₂ t, hgz t, hϖ, hϖθ,
    fun f hf => ?_, hq t⟩
  refine ((G t).near f).trans_lt (lt_of_le_of_lt ?_ (G t).ϑ_lt)
  exact mul_le_of_le_one_right zero_le (Y.mono.1.model.absVal_le_one hf)

end Tower

end Singularity.Charts
