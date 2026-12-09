/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.IsometricEmbedding
import Singularity.Monomialization.Chart.Transfer

/-!
# The invariants of an isometric embedding into the big field

Section 14.1 of Volume 10 of the handbook: the last sentence of Proposition 14.1.1(b). The image `σ(K)` of an isometric `k`-embedding of a function field `K` into `Ω = κ((t^ℝ))` is a function field in `Ω`, with the transcendence degree, the rational rank and the residue transcendence degree of `(K, v)`.

## Main results

* `Singularity.Monomialization.IsBigFieldConstants.exists_isometric_invariants`: Proposition 14.1.1(b) with its last sentence. For `k` of characteristic `p` and `κ ⊇ k` algebraically closed of infinite transcendence degree, every function field `K` over `k` with a real absolute value `v` trivial on `k` has an isometric `k`-embedding `σ : K → Ω`, and if `v` is nontrivial then `σ(K)` is a function field in `Ω` with the invariants of `(K, v)`.

## The proof

The embedding is `IsBigFieldConstants.hasIsometricEmbeddings` of `Singularity/Charts/IsometricEmbedding.lean`, from the named input `KaplanskyUniqueness` and Krull's bound, which is proved (`exists_forall_isImmediate_mk_le`). The invariants of its image are `invariants_fieldRange` of `Chart/Transfer.lean`, the second sentence of Proposition 13.1.10(a).

## Choices

The absolute value is a `Charts.ValuedField.AbsValue k K`, which carries the triviality on `k`, so that its rational rank and residue transcendence degree are defined. The hypothesis that `v` is nontrivial is needed only for `σ(K)` to be a function field in `Ω`; the book takes it as part of the setting.
-/

universe u

namespace Singularity.Monomialization

open Charts

/-- **Proposition 14.1.1(b)**, with its last sentence. Let `k` have characteristic `p` and let `κ ⊇ k` be algebraically closed of infinite transcendence degree. Given the named input `KaplanskyUniqueness`, a function field `K` over `k` with a real absolute value `v` trivial on `k` has an isometric `k`-embedding `σ : K → Ω`. If `v` is nontrivial, then `σ(K)` is a function field in `Ω`, with `trdeg_k σ(K) = trdeg_k K`, `rr σ(K) = rr(v)` and `td σ(K) = td(v)`. -/
theorem IsBigFieldConstants.exists_isometric_invariants {k κ : Type u} [Field k] [Field κ]
    [Algebra k κ] (hK : KaplanskyUniqueness.{u}) (p : ℕ) [Fact p.Prime]
    [CharP k p] (h : IsBigFieldConstants k κ) {K : Type u} [Field K] [Algebra k K]
    (hKf : IsFunctionField k K) (v : Charts.ValuedField.AbsValue k K) :
    ∃ σ : K →ₐ[k] HahnSeries ℝ κ, (∀ a, absVal (σ a) = v.val a) ∧
      ((∃ a : K, a ≠ 0 ∧ v.val a ≠ 1) → IsFunctionFieldIn σ.fieldRange ∧
        Algebra.trdeg k σ.fieldRange = Algebra.trdeg k K ∧
          Charts.ratRank σ.fieldRange = v.ratRank ∧
            Charts.residueTrdeg σ.fieldRange = v.residueTrdeg) := by
  obtain ⟨σ, hσ⟩ := h.hasIsometricEmbeddings hK p K hKf v.val v.map_algebraMap
  exact ⟨σ, hσ, fun hv => invariants_fieldRange hKf v hv σ hσ⟩

end Singularity.Monomialization
