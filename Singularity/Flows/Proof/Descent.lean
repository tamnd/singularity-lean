/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.Defs
import Singularity.Flows.Proof.Reduction

/-!
# The descent over the levels of power series models

This file is the first half of item F42 of the plan for Statement F (issue #1434). It proves the internal statement of the proof of Statement F (`Singularity.SeparatingFlowOver`) by contradiction, from three inputs about power series models (`Singularity.Model.PowerSeriesModel`). Each input is a proposition, to be proved separately.

Fix a function field `K` over `k` with a valuation `v` as in Statement F, and suppose that `(K, v)` has no separating flow (`Singularity.HasSeparatingFlow`).

* `Singularity.Model.InitialModel k p`: over a perfect field `k` of prime characteristic `p`, there is a state frame `t, s` (`Singularity.Model.StateFrame`) with `s ≤ rr(v) + s(v)` and a power series model at the top level `n = trdeg_k K`.
* `Singularity.Model.ModelStep k p`: for `s ≤ j < n`, a power series model at level `j + 1` gives one at level `j`.
* `Singularity.Model.NoModelAtEnd k p`: if `s < n`, there is no power series model at level `s`.

Since `rr(v) + s(v) < trdeg_k K`, the graded length satisfies `s < n`. The step lowers the level from `n` to `s`, and the last input gives the contradiction.

In the proof, the step is the following chain at level `j + 1`. Quotient coordinates of type top exist. If the group of deck transformations is infinite, the additive unwinding gives a flow. Otherwise there are quotient coordinates of type inv and a framed datum. If it is not wound, the action on the special fibre gives a flow. If it is wound, it has finitely many zero pairs, so there are quotient coordinates of type flat, and the wound dichotomy gives either a flow or a model at level `j`. The end is the finiteness of orbits of wound stabilisers at level `s`. These are the inputs of the second half of item F42.

## Main definitions

* `Singularity.Model.InitialModel k p`, `Singularity.Model.ModelStep k p` and `Singularity.Model.NoModelAtEnd k p`: the three inputs.

## Main results

* `Singularity.Model.existsPowerSeriesModel_of_le`: the step lowers a model at level `n` to every level `j` with `s ≤ j ≤ n`.
* `Singularity.Model.separatingFlowOver_of_descent`: the three inputs over `k` give the internal statement over `k`.
* `Singularity.Model.approximateAdditiveFlowPerfectInDim_of_descent`: the three inputs over every perfect field give Statement F over every perfect field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity

namespace Model

variable (k : Type u) [Field k] (p : ℕ)

/-- **The initial model**, the first input of the descent. Let `p` be a prime, `k` a perfect field of characteristic `p`, and `K` a function field over `k`, with a nontrivial rank one valuation `v` whose valuation ring contains `k`, trivial on `k` and thick over `k`. Then there are a state frame `t : Fin n → K`, `s` (`Singularity.Model.StateFrame`) with `s ≤ rr(v) + s(v)` and a power series model at the top level `n`. The hypotheses on `p` and `k` are needed: for `p = 0` there is no graded `p`-basis, and over an imperfect `k` a function field need not have a separating transcendence basis. -/
def InitialModel : Prop :=
  ∀ [Fact p.Prime] [CharP k p] [PerfectRing k p] (K : Type u) [Field K] [CharP K p] [Algebra k K]
    (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K],
    IsFunctionField k K → v.IsNontrivial → (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) →
    IsThick k v →
    ∃ (n : ℕ) (t : Fin n → K) (s : ℕ), StateFrame k p v t s ∧
      (s : Cardinal) ≤ Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
        Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring) ∧
      ExistsPowerSeriesModel k p v t n

/-- **The step of the descent**, the second input. For a state frame `t : Fin n → K`, `s` of a valued field `(K, v)` without a separating flow, and `s ≤ j < n`, a power series model at level `j + 1` gives a power series model at level `j`. -/
def ModelStep : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ), StateFrame k p v t s → s ≤ j → j < n → ¬ HasSeparatingFlow k v →
      ExistsPowerSeriesModel k p v t (j + 1) → ExistsPowerSeriesModel k p v t j

/-- **The end of the descent**, the third input. For a state frame `t : Fin n → K`, `s` of a valued field `(K, v)` without a separating flow, with `s < n`, there is no power series model at level `s`. -/
def NoModelAtEnd : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s : ℕ), StateFrame k p v t s → s < n → ¬ HasSeparatingFlow k v →
      ¬ ExistsPowerSeriesModel k p v t s

variable {k p}

/-- **The descent.** Under the step, a power series model at the top level `n` of a state frame `t`, `s` of a valued field without a separating flow gives a power series model at every level `j` with `s ≤ j ≤ n`. -/
theorem existsPowerSeriesModel_of_le (hstep : ModelStep k p) {K : Type u} [Field K] [CharP K p]
    [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ} {t : Fin n → K} {s : ℕ}
    (hfr : StateFrame k p v t s) (hb : ¬ HasSeparatingFlow k v)
    (hn : ExistsPowerSeriesModel k p v t n) {j : ℕ} (hsj : s ≤ j) (hjn : j ≤ n) :
    ExistsPowerSeriesModel k p v t j := by
  have key : ∀ d, d ≤ n - s → ExistsPowerSeriesModel k p v t (n - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hn
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have e : n - d = n - (d + 1) + 1 := by omega
      rw [e] at h1
      exact hstep K v t s _ hfr (by omega) (by omega) hb h1
  have := key (n - j) (by omega)
  rwa [Nat.sub_sub_self hjn] at this

/-- **The internal statement from the descent.** If the initial model, the step and the end of the descent hold over the perfect field `k`, then the internal statement of the proof of Statement F holds over `k` in every dimension. The graded length `s` is at most `rr(v) + s(v) < trdeg_k K = n`. Without a separating flow, the step lowers the top model to level `s`, which the end excludes. -/
theorem separatingFlowOver_of_descent [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (h0 : InitialModel k p)
    (hstep : ModelStep k p) (hend : NoModelAtEnd k p) (N : ℕ) : SeparatingFlowOver p k N := by
  intro K _ _ _ hK _ v hv _ _ hk hthick hrank
  obtain ⟨n, t, s, hfr, hs, hmod⟩ := h0 K v hK hv hk hthick
  have hsn : s < n := by
    have h := (hs.trans_lt hrank).trans_eq hfr.natCast_eq_trdeg.symm
    exact_mod_cast h
  by_contra hb
  exact hend K v t s hfr hsn hb (existsPowerSeriesModel_of_le hstep hfr hb hmod le_rfl hsn.le)

/-- **Statement F over perfect fields from the descent.** If the initial model, the step and the end of the descent hold over every perfect field of characteristic `p`, then so does Statement F, in every dimension `n`. -/
theorem approximateAdditiveFlowPerfectInDim_of_descent [Fact p.Prime] (n : ℕ)
    (h : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      InitialModel k p ∧ ModelStep k p ∧ NoModelAtEnd k p) :
    ApproximateAdditiveFlowPerfectInDim.{u} p n :=
  approximateAdditiveFlowPerfectInDim_of_separatingFlowPerfectInDim p n fun k _ _ _ =>
    separatingFlowOver_of_descent (h k).1 (h k).2.1 (h k).2.2 n

end Model

end Singularity
