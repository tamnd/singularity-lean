/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussFlow
import Singularity.Charts.GaussRadius
import Singularity.Charts.Proof.Configuration

/-!
# An auxiliary Gauss triple over a configuration

Part of the induction step of Statement C (item SC9 of #1435). For a configuration with field `K = K₀(T)` and generic parameters `a`, and a radius `r > 0`, there is a Gauss triple `u` over `K(a)` with radii `(r, 1/2, 1/2)`, and adjoining `u` does not change the corank: `cork(K(u)(a)) = cork(K(a))`.

**The proof.** The field `K(a)` is finitely generated over `k`, so its transcendence degree is finite, and Theorem 5.2.6 (`Charts.exists_isGaussTuple`) gives a Gauss triple `u` over `K(a)` with the radii `(r, 1/2, 1/2)`. Lemma 20.2.9(a) in the finite form `Charts.corank_adjoinTuple` gives `cork(K(a)(u)) = cork(K(a))`. It covers both kinds of radius. If `r` lies in the divisible hull of the value group, the residue transcendence degree goes up by one and the rational rank stays. If not, the rational rank goes up by one and the residue transcendence degree stays. In both cases `trdeg` goes up by one, so the corank stays. Finally `K(a)(u) = K(u)(a)`, since both are `K` with the entries of `a` and `u` adjoined.

## Main results

* `Charts.Configuration.IsConfiguration.exists_auxGauss`: the auxiliary Gauss triple of radii `(r, 1/2, 1/2)` keeps the corank.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Configuration

/-- Adjoining two tuples in either order gives the same field: `L(x)(y) = L(y)(x)`. -/
theorem adjoinTuple_adjoinTuple_comm (L : IntermediateField k (HahnSeries ℝ κ)) {ι ι' : Type*}
    (x : ι → HahnSeries ℝ κ) (y : ι' → HahnSeries ℝ κ) :
    adjoinTuple (adjoinTuple L x) y = adjoinTuple (adjoinTuple L y) x := by
  rw [adjoinTuple_adjoinTuple, adjoinTuple_adjoinTuple]
  exact adjoinTuple_congr_range (by rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm])

/-- **An auxiliary Gauss triple** (item SC9). For a configuration `X` with field `K` and generic parameters `a`, and a radius `r > 0` (the induction step uses `r < 1`), there is a Gauss triple `u` over `K(a)` with radii `(r, 1/2, 1/2)` such that `cork(K(u)(a)) = cork(K(a))`, the corank of `X`. -/
theorem IsConfiguration.exists_auxGauss (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {X : Configuration k κ} (hX : X.IsConfiguration G n) {r : ℝ≥0} (hr : 0 < r) :
    ∃ u : Fin 3 → HahnSeries ℝ κ,
      IsGaussTuple (adjoinTuple X.field X.a) u ![r, 1 / 2, 1 / 2] ∧
        Monomialization.corank (adjoinTuple (adjoinTuple X.field u) X.a) = X.corank := by
  have hfg : (adjoinTuple X.field X.a).FG := fg_adjoinTuple hX.fg_field X.a
  have hc : ∀ i, 0 < (![r, 1 / 2, 1 / 2] : Fin 3 → ℝ≥0) i := by
    intro i
    fin_cases i <;> simp [hr]
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1
    (Monomialization.trdeg_lt_aleph0_of_fg hfg).le ![r, 1 / 2, 1 / 2] hc
  refine ⟨_, hω, ?_⟩
  rw [adjoinTuple_adjoinTuple_comm, corank_adjoinTuple hfg hω hc]
  rfl

end Configuration

end

end Singularity.Charts
