/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GaussFiber
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Tower.Coeffs
import Singularity.Charts.Tower.OverChartLifts
import Singularity.Charts.Tower.PushAxioms

/-!
# The twist coefficients of the chart tower

The chart tower over a monomial chart `C₁` carries twist coefficients `c t i j d` with three
clauses: they lie in `K(a)` with absolute value at most `1`, they are top-normalized, and they lie
in the ring of the product chart of the second chart `C₂`, with their backward flows in
`H(C₂, a)`. The pushed-action data already carry coefficients with the first two clauses. This
file shows that the third clause holds for every monomial chart far enough up over `C₁`, so that
it holds at `C₂` once `C₂` is chosen high enough.

An element of `K(a)` of absolute value at most `1` lies in the ring of the product chart far enough
up (`Tower.eventuallyDom_mem_productChart_ring`). Its flow lies in the henselization of `K(a)`
and keeps the absolute value, so it is fixed by a finite set `X ⊆ K` in every Hensel closed ring
that contains `a` and `X`; far enough up, `X` lies in the ring of the chart, hence in `H(C', a)`.

## Main results

* `Tower.flow_mem_henselization`: the flows of an isometric family keep the henselization of
  `K(a)`.
* `Tower.eventuallyDom_mem_productChart_flow`: an element of `K(a)` of absolute value at most `1`
  lies in the ring of the product chart far enough up, with its flow in `H(C', a)`.
* `Tower.exists_twistCoeff`: the twist coefficients of the chart tower, with the clauses that hold
  far enough up.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Letter Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {C : Chart k κ}

/-- The flows of an isometric family map the henselization of `K(a)` into itself: `g` maps it
onto itself, and so does `g⁻¹`. -/
theorem flow_mem_henselization (Φ : Bridge.IsometricFamily K a) (b : Bool) {f : HahnSeries ℝ κ}
    (hf : f ∈ henselization (adjoinTuple K a)) :
    Φ.flow b f ∈ henselization (adjoinTuple K a) := by
  cases b
  · rw [← Φ.image_henselization] at hf
    obtain ⟨y, hy, rfl⟩ := hf
    show Φ.g.symm (Φ.g y) ∈ _
    rwa [RingEquiv.symm_apply_apply]
  · rw [← Φ.image_henselization]
    exact ⟨f, hf, rfl⟩

/-- **An element of `K(a)` and its flow far enough up.** Let `K` have LM, `C` be a monomial chart
of `K` and `a` a Gauss tuple of radius `1` over `K`. For `f ∈ K(a)` with `|f| ≤ 1` and a flow of
an isometric family, far enough up over `C` the element `f` lies in the ring of the product chart
of `C'` and `a`, and its flow lies in `H(C', a)`. The flow lies in the henselization of `K(a)` and
keeps `|f| ≤ 1`, so a finite set `X ⊆ K` that lies in the ring of `C'` far enough up puts it in
the Hensel closed ring `H(C', a)`. -/
theorem eventuallyDom_mem_productChart_flow (hK : HasLM K) (hC : IsMonomialChart K C)
    (ha : IsGaussTuple K a 1) (Φ : Bridge.IsometricFamily K a) (b : Bool) {f : HahnSeries ℝ κ}
    (hf : f ∈ adjoinTuple K a) (hf1 : absVal f ≤ 1) :
    EventuallyDom K C fun C' =>
      f ∈ (productChart C' a).ring ∧ Φ.flow b f ∈ chartHensel C' a := by
  refine EventuallyDom.and (HasLM.directed hK)
    (eventuallyDom_mem_productChart_ring hK hC ha hf hf1) ?_
  have hH : Φ.flow b f ∈ henselization (adjoinTuple K a) := by
    refine flow_mem_henselization Φ b ?_
    rw [← coe_henselizationField]
    exact le_henselizationField _ hf
  obtain ⟨X, hX, hXS⟩ := exists_finset_forall_mem_of_mem_henselization ha hH
    ((Φ.isIsometric_flow b f).le.trans hf1)
  exact (eventuallyDom_forall_mem_ring hK hC X hX).mono fun C' _ hR =>
    hXS (chartHenselSubring C' a) (isHenselClosed_hensClosure _)
      (fun i => mem_chartHenselSubring_apply i) fun x hx =>
        mem_chartHenselSubring_of_mem_ring (hR x hx)

/-- **The twist coefficients of the chart tower.** For pushed-action data `P` of the families `FF`
over `(K, a)`, where `K` has LM and `a` is a Gauss tuple of radius `1`, and a monomial chart `C`
of `K`, there are a top `p`-degree `D` and coefficients `c` that are bounded, lie in `K(a)` and
are top-normalized, on whose small zero locus `P.Θ` conjugates the moves of each family, and
that, far enough up over `C`, lie in the ring of the product chart with their backward flows in
`H(C', a)`. They are the twist data `P.D` and `P.c` of `P`. -/
theorem exists_twistCoeff {p : ℕ} (hK : HasLM K) (ha : IsGaussTuple K a 1) {n : ℕ}
    {FF : Fin n → Bridge.IsometricFamily K a} (P : PushAxioms p K a FF)
    (hC : IsMonomialChart K C) :
    ∃ (D : ℕ) (c : Fin n → Fin P.e → Fin P.e ⊕ Fin P.e → Fin (D + 1) → HahnSeries ℝ κ),
      (∀ t i j d, c t i j d ∈ adjoinTuple K a ∧ absVal (c t i j d) ≤ 1) ∧
      (∀ t, (∀ i j, c t i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) ∧
        absVal (Matrix.det (Matrix.of fun i j => c t i (Sum.inl j) (Fin.last D))) = 1) ∧
      (∀ t, ConjugatesMovesOnZeroLocus p (FF t) P.Θ (c t)) ∧
      EventuallyDom K C fun C' => ∀ t i j d,
        c t i j d ∈ (productChart C' a).ring ∧
          (FF t).flow false (c t i j d) ∈ chartHensel C' a := by
  refine ⟨P.D, P.c, fun t => (P.ψ_bound t).1, fun t => (P.ψ_bound t).2, P.ψ_conj, ?_⟩
  have h := EventuallyDom.forall_fintype (HasLM.directed hK) hC
    (ι := Fin n × Fin P.e × (Fin P.e ⊕ Fin P.e) × Fin (P.D + 1))
    (P := fun x C' => P.c x.1 x.2.1 x.2.2.1 x.2.2.2 ∈ (productChart C' a).ring ∧
      (FF x.1).flow false (P.c x.1 x.2.1 x.2.2.1 x.2.2.2) ∈ chartHensel C' a)
    fun x => eventuallyDom_mem_productChart_flow hK hC ha (FF x.1) false
      ((P.ψ_bound x.1).1 _ _ _).1 ((P.ψ_bound x.1).1 _ _ _).2
  exact h.mono fun C' _ hC' t i j d => hC' (t, i, j, d)

end Singularity.Charts.Tower
