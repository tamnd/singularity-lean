/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.HenselRootExists
import Singularity.Monomialization.Chart.HenselUpDown
import Singularity.Monomialization.Induction.Relative

/-!
# Henselization invariance

Theorem 13.3.7 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed: let `K` and `K'` be function fields in `Ω` with `K^h = K'^h`. If `K` has LM, then `K'` has LM.

## Main results

* `henselizationInvariance`: Theorem 13.3.7, `HenselizationInvariance k κ` for `Ω` algebraically closed.

## The proof

The proof is the book's. The generators of `K'` lie in `K'^h = K^h`, so (H8) of Proposition 13.3.2 (`exists_isHenselRootNear_of_subset_henselizationIn`) gives a Hensel root `θ ∈ K^h` over `K` with `K' ⊆ L = K(θ)`, and `L` has LM by Lemma 13.3.5(a) (`hasLM_adjoinOne_of_hasLM`). As `K ⊆ L ⊆ K^h`, the generators of `L` lie in `K^h = K'^h`, and (H8) again gives a Hensel root `θ'` over `K'`, of a polynomial `G'` with `deg G' = [K'(θ') : K']`, with `L ⊆ K'(θ')`. Then `K'(θ') = L(θ')`, and `θ'` is also a Hensel root over `L`, so `K'(θ')` has LM by Lemma 13.3.5(a), and `K'` has LM by Lemma 13.3.5(b) (`hasLM_of_hasLM_adjoinOne`). The book shows `L^h = K^h` by (H2); the proof only uses `L ⊆ K^h`.

The henselization in `HenselizationInvariance` is `Singularity.Charts.henselization` of Definition 20.2.5 (a), which is `henselizationIn` for `Ω` algebraically closed (`Singularity.Charts.henselization_eq_henselizationIn`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A subfield generated over `k` by elements of `E(x)` lies in `E(x)`. -/
theorem adjoin_le_adjoinOne {E : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    {S : Set (HahnSeries ℝ κ)} (hS : S ⊆ IntermediateField.adjoin E {x}) :
    IntermediateField.adjoin k S ≤ adjoinOne E x := by
  rw [adjoinOne_eq_adjoin_restrictScalars]
  exact IntermediateField.adjoin_le_iff.2 fun y hy =>
    (IntermediateField.mem_restrictScalars k).2 (hS hy)

variable (k κ) in
/-- **Theorem 13.3.7** of Volume 10, henselization invariance, for `Ω = κ((t^ℝ))` algebraically closed: let `K` and `K'` be function fields in `Ω` with `K^h = K'^h`. If `K` has LM, then `K'` has LM. -/
theorem henselizationInvariance [IsAlgClosed (HahnSeries ℝ κ)] : HenselizationInvariance k κ := by
  intro K K' hK hK' heq hLM
  have heq' : henselizationIn K = henselizationIn K' := SetLike.coe_injective (by
    rw [← henselization_eq_henselizationIn, ← henselization_eq_henselizationIn, heq])
  -- `K' ⊆ L = K(θ)` for a Hensel root `θ ∈ K^h` over `K`, and `L` has LM
  obtain ⟨S', hS'⟩ := hK'.1
  obtain ⟨A, G, θ₀, θ, hA, hθ, -, hS'θ, hθh⟩ :=
    exists_isHenselRootNear_of_subset_henselizationIn K S' fun x hx => by
      rw [heq']
      refine le_henselizationIn K' ?_
      rw [← hS']
      exact IntermediateField.subset_adjoin k _ hx
  have hK'L : K' ≤ adjoinOne K θ := by
    rw [← hS']
    exact adjoin_le_adjoinOne hS'θ
  have hLM' : HasLM (adjoinOne K θ) := hasLM_adjoinOne_of_hasLM hK.1 hA hθ hLM
  -- `L ⊆ K'(θ')` for a Hensel root `θ'` over `K'` with `deg G' = [K'(θ') : K']`
  obtain ⟨T, hT⟩ := fg_adjoinOne hK.1 θ
  obtain ⟨A', G', θ₀', θ', hA', hθ', hdeg', hTθ', -⟩ :=
    exists_isHenselRootNear_of_subset_henselizationIn K' T fun x hx => by
      rw [← heq']
      refine adjoinOne_le (le_henselizationIn K) hθh ?_
      rw [← hT]
      exact IntermediateField.subset_adjoin k _ hx
  have hLθ' : adjoinOne K θ ≤ adjoinOne K' θ' := by
    rw [← hT]
    exact adjoin_le_adjoinOne hTθ'
  have heqθ' : adjoinOne (adjoinOne K θ) θ' = adjoinOne K' θ' :=
    le_antisymm (adjoinOne_le hLθ' mem_adjoinOne_self)
      (adjoinOne_le (hK'L.trans (le_adjoinOne _ θ')) mem_adjoinOne_self)
  have hA'L : IsHenselBase (adjoinOne K θ) A' := ⟨fun x hx => hK'L (hA'.1 hx), hA'.2⟩
  have hLM'' := hasLM_adjoinOne_of_hasLM (fg_adjoinOne hK.1 θ) hA'L hθ' hLM'
  rw [heqθ'] at hLM''
  exact hasLM_of_hasLM_adjoinOne hK'.1 hA' hθ' hdeg' hLM''

end Singularity.Monomialization
