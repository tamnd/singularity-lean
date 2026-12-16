/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.Module.Cardinality
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.RescaledBaseCase

/-!
# Tightness in corank zero

The corank `0` case of the proof of Statement C (Volume 10, Chapter 21, `Charts.conclusionsUpToCorank_zero`) takes as a hypothesis that, in corank `0`, a formal flow whose radius is below its cap is tight at its radius (`Charts.CorankZeroTight`, Section 21.3, Part 2). This file proves it (item SC5b of the plan of #1435), from the corank drop of item SC-drop (`Charts.FormalFlow.corank_push_lt`).

**The proof.** Let `X` be a configuration of corank `0` whose formal flows have polynomial models, and suppose the formal flow `α_l` has radius `r` below its cap and is not tight at `r`. The corank drop gives `c₀ > r`. The values of the field `K` of `X` span a `ℚ`-vector space of finite dimension, the rational rank of `K`, so this span is countable and its complement is dense in `ℝ`. So some `c ∈ (r, c₀)` has `-log c` outside the span. Since `K` is finitely generated, it has a Gauss element `u` of radius `c` (`Charts.exists_isGaussTuple`). The corank drop then gives an embedding `Q` of `K` with `cork Q(K) < cork K = 0`, which is impossible.

## Main results

* `Charts.countable_span_orders`: the `ℚ`-span of the values of a finitely generated `L` is countable.
* `Charts.exists_lt_lt_neg_log_not_mem`: between two radii `a < b` there is `c` with `-log c` outside a given countable set.
* `Charts.corankZeroTight`: the claim `Charts.CorankZeroTight` holds for every `n` and every class `G` of allowed automorphisms.
* `Charts.polynomialConclusionsUpToCorank_zero`: with the base integrality `Charts.rescaledBaseCase`, the corank `0` case of the induction holds with no remaining hypothesis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k]

/-- The `ℚ`-span of the values of the nonzero elements of a finitely generated `L` is countable,
since its dimension, the rational rank of `L`, is finite. -/
theorem countable_span_orders {κ : Type u} [Field κ] [Algebra k κ]
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) :
    (Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} : Set ℝ).Countable := by
  set W := Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}
  have hW : Module.rank ℚ W < ℵ₀ := (ratRank_add_residueTrdeg_le hL).1
  have : Module.Finite ℚ W := Module.rank_lt_aleph0_iff.1 hW
  have : Countable W := (Module.Free.chooseBasis ℚ W).equivFun.injective.countable
  exact Set.countable_coe_iff.1 this

/-- Between two radii `a < b` there is a radius `c` with `-log c` outside a given countable set
of reals. -/
theorem exists_lt_lt_neg_log_not_mem {s : Set ℝ} (hs : Set.Countable s) {a b : ℝ≥0}
    (hab : a < b) :
    ∃ c : ℝ≥0, a < c ∧ c < b ∧ -Real.log c ∉ s := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have hm0 : (0 : ℝ) < m := NNReal.coe_pos.2 (zero_le.trans_lt ham)
  have hb0 : (0 : ℝ) < b := hm0.trans (NNReal.coe_lt_coe.2 hmb)
  have hlt : -Real.log b < -Real.log m :=
    neg_lt_neg (Real.log_lt_log hm0 (NNReal.coe_lt_coe.2 hmb))
  obtain ⟨z, hz, hz1, hz2⟩ := (Set.Countable.dense_compl ℝ hs).exists_between hlt
  set c : ℝ≥0 := ⟨Real.exp (-z), (Real.exp_pos _).le⟩
  have hc : (c : ℝ) = Real.exp (-z) := rfl
  refine ⟨c, NNReal.coe_lt_coe.1 ?_, NNReal.coe_lt_coe.1 ?_, ?_⟩
  · rw [hc]
    calc (a : ℝ) < m := NNReal.coe_lt_coe.2 ham
      _ = Real.exp (Real.log m) := (Real.exp_log hm0).symm
      _ < Real.exp (-z) := Real.exp_lt_exp.2 (by linarith)
  · rw [hc]
    calc Real.exp (-z) < Real.exp (Real.log b) := Real.exp_lt_exp.2 (by linarith)
      _ = b := Real.exp_log hb0
  · rw [hc, Real.log_exp, neg_neg]
    exact hz

variable (k) in
/-- **Tightness in corank `0`** (Volume 10, Section 21.3, Part 2, item SC5b). In a configuration of
corank `0` whose formal flows have polynomial models, each formal flow has radius equal to its
cap or is tight at its radius. Otherwise the corank drop (`Charts.FormalFlow.corank_push_lt`),
along a Gauss element of a radius just above the radius whose logarithm is outside the
`ℚ`-span of the values of `K`, would give a field of negative corank. -/
theorem corankZeroTight (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    CorankZeroTight k n G := by
  intro κ _ _ _ h0 h1 X hX hP hc l
  by_contra hcon
  obtain ⟨hne, ht⟩ := not_or.1 hcon
  have hr : (X.α l).radius < (X.α l).cap := lt_of_le_of_ne (X.α l).radius_le_cap hne
  obtain ⟨c₀, hrc₀, hc₀⟩ := (X.α l).corank_push_lt (hP l) hr ht
  have hFG := hX.fg_field
  obtain ⟨c, hrc, hcc₀, hlog⟩ :=
    exists_lt_lt_neg_log_not_mem (countable_span_orders hFG) hrc₀
  have hcpos : 0 < c := zero_le.trans_lt hrc
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1 (trdeg_lt_aleph0_of_fg hFG).le
    (fun _ : Fin 1 => c) fun _ => hcpos
  have hfun : (fun i : Fin 1 => HahnSeries.single (-Real.log c) (ω i)) =
      fun _ => HahnSeries.single (-Real.log c) (ω 0) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  obtain ⟨Q, hQ⟩ := hc₀ c hrc hcc₀ hlog _ (by rw [← hfun]; exact hω)
  have h1 : X.corank = corank X.field := hX.corank_eq
  change corank Q.fieldRange < corank X.field at hQ
  omega

/-- **The corank `0` case.** Over a perfect field, every configuration of corank `0` with
ground-fixing flows and polynomial models has a conclusion. This is
`Charts.conclusionsUpToCorank_zero` with its two hypotheses discharged by
`Charts.rescaledBaseCase` and `Charts.corankZeroTight`. -/
theorem polynomialConclusionsUpToCorank_zero {p : ℕ} [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (n : ℕ) : PolynomialConclusionsUpToCorank k n (groundFixingFlows k) 0 :=
  conclusionsUpToCorank_zero (rescaledBaseCase k n _) (corankZeroTight k n _)

end Singularity.Charts
