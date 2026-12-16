/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPushHasLM
import Singularity.Charts.Proof.TightFlatPin
import Singularity.Charts.Proof.PairSymmetry

/-!
# The later tuple of a push is a Gauss tuple

The later tuple of a push is `a′ = (a, c)` over the later field `Q(K)(u)`. Its `c` part is a Gauss
tuple of radius `1` over `Q(K)(u)(a)` (`ThetaPush.isGaussTuple_c`). This file gives the `a` part
under one input: `Q(K)` lies in the closure of the field `K(u, s′)`, which does not contain `a`.

Since `a` is a Gauss tuple over `K` and `(u, s′)` is one over `K(a)`, the tuple `a` is a Gauss tuple
of radius `1` over `K(u, s′)`; every element of `Q(K)(u)` is then a limit from `K(u, s′)`. The input
needs to be checked only on the ring of a monomial chart of `K`, since `K` is made of quotients of
elements of its affine model.

## Main results

* `Charts.ThetaPush.Qf_mem_limitClosure_of_chart`: from the ring of a chart of `K` to all of `K`.
* `Charts.ThetaPush.isGaussTuple_a`: `a` is a Gauss tuple of radius `1` over `Q(K)(u)`.
* `Charts.ThetaPush.isGaussTuple_later_a`: the later tuple is a Gauss tuple of radius `1` over the
  later field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

/-- **From a chart ring to the whole field.** If `Q` sends the ring of a monomial chart of `K` into
the closure of `K(u, s′)`, it sends all of `K` there: an element of `K` is a quotient of two
elements of the affine model, `Q` keeps quotients and the closure is a field. -/
theorem Qf_mem_limitClosure_of_chart (hP : P.IsPushCore) {C₁ : Chart k κ}
    (hC₁ : IsMonomialChart D.field C₁)
    (hfree : ∀ f ∈ C₁.ring, P.Qf f ∈
      limitClosure (adjoinTuple D.field (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s')))
    {f : HahnSeries ℝ κ} (hf : f ∈ D.field) :
    P.Qf f ∈
      limitClosure (adjoinTuple D.field (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s')) := by
  obtain ⟨x, hx, y, hy, -, rfl⟩ := hC₁.model.2.2.1 f hf
  rw [P.Qf_div hP (hC₁.model.2.1 hx) (hC₁.model.2.1 hy)]
  exact div_mem (hfree x (Monomialization.mem_localRing_of_mem hx))
    (hfree y (Monomialization.mem_localRing_of_mem hy))

/-- **The `a` part of the later Gauss tuple.** If `Q(K)` lies in the closure of `K(u, s′)`, then
`a` is a Gauss tuple of radius `1` over `Q(K)(u)`. The tuple `(a, u, s′)` is a Gauss tuple over `K`,
so `a` is one over `K(u, s′)`, and `Q(K)(u)` lies in the closure of `K(u, s′)`. -/
theorem isGaussTuple_a (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsFlatDatum G n)
    (hfree : ∀ f ∈ D.field, P.Qf f ∈
      limitClosure (adjoinTuple D.field (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s'))) :
    IsGaussTuple (adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) ![P.u]) D.a
      fun _ => 1 := by
  set E := adjoinTuple D.field (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s')
  have hus := (P.isGaussTuple_split hP).comp Sum.inl_injective
  rw [Sum.elim_comp_inl, Sum.elim_comp_inl] at hus
  have hE : IsGaussTuple E D.a fun _ => 1 := (hD.gauss.sumElim hus).sumElim_swap.of_sumElim
  have hu : P.u ∈ E := mem_adjoinTuple _ (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s') 0
  have hQ : IntermediateField.adjoin k (P.Qf '' D.field) ≤ limitClosure E :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨f, hf, rfl⟩
      exact hfree f hf)
  have hle : adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) ![P.u] ≤
      limitClosure E := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun y hy => hQ hy) ?_)
    rintro _ ⟨i, rfl⟩
    rw [Fin.fin_one_eq_zero i]
    exact le_limitClosure E hu
  exact hE.of_limit fun f hf => hle hf

/-- **The later tuple is a Gauss tuple.** If `Q(K)` lies in the closure of `K(u, s′)`, then
`a′ = (a, c)` is a Gauss tuple of radius `1` over the later field `Q(K)(u)`: append the `a` part and
the `c` part. -/
theorem isGaussTuple_later_a (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} (hD : D.IsFlatDatum G n)
    (hfree : ∀ f ∈ D.field, P.Qf f ∈
      limitClosure (adjoinTuple D.field (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s'))) :
    IsGaussTuple P.later.field P.later.a fun _ => 1 := by
  have h := (P.isGaussTuple_a hP hD hfree).finAppend (P.isGaussTuple_c hP)
  have hr : (Fin.append (fun _ : Fin D.N => (1 : ℝ≥0)) fun _ : Fin e => 1) = fun _ => 1 := by
    funext j
    induction j using Fin.addCases <;> simp
  rw [hr] at h
  rw [P.later_field]
  exact h

end ThetaPush

end Singularity.Charts
