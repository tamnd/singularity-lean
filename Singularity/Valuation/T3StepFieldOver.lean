/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3MinorDerivation

/-!
# The field `E_0` as a field over `k`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes gap G8 of the design note D12-assembly-plan.md. The field `E_0 = K^p(c_1, ..., c_m)` of link L2 of the note A11 is `Singularity.T3MinorDerivation.stepField k p c`, a field over the subring `k K^p`. Theorem 6.7.4 of Volume 9 (box D8) takes a field `F` over `k` with `[K : F] = p` and `K^p ⊆ F`, and a derivation of `K` over `k` that kills `F`. This file gives `E_0` as a field over `k` with these properties.

## Main definitions

* `stepFieldOver k p c`: the field `E_0` as an intermediate field of `K` over `k`. Its elements are the elements of `stepField k p c`.

## Main results

* `mem_stepFieldOver`: the two forms of `E_0` have the same elements.
* `finrank_stepFieldOver`: `[K : E_0]` is the same for the two forms.
* `isPStep_stepFieldOver`: `K^p ⊆ E_0` and `[K : E_0] = p`, the setting of Lemma 6.7.1 and Theorem 6.7.4.
* `apply_eq_zero_of_mem_stepFieldOver`: a derivation that kills `c` kills `E_0`.
* `minorDerivation_apply_eq_zero_of_mem`: the minor derivation `D'` kills `E_0`.
* `smul_apply_eq_zero_of_mem`: each multiple `f D` of a derivation that kills `E_0` kills `E_0`. This is the part of link L8 that Theorem 6.7.4 needs for `D'' = x^{-δ} D'`.

## The proof

The image of `k` is in `k K^p`, so `stepField k p c` contains the image of `k` and is an intermediate field over `k` (`Subfield.toIntermediateField`). The degree `[K : E_0]` is the relative degree of `E_0` in `K` (`IntermediateField.relfinrank_top_right`), and this depends only on the subfield.

## The scope

* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.7: Lemma 6.7.1 and Theorem 6.7.4. Chapter 7 has no restatement of Section 6.7; Theorem 7.4.9 of Chapter 7 uses its conclusion.
* The research notes on Target T3: A11 (links L2 and L8) and D12-assembly-plan.md (gap G8).
-/

namespace Singularity

namespace T3StepFieldOver

open Finset Module Singularity.Algebra Singularity.T3MinorDerivation

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {m p : ℕ} [DecidableEq K] [Fact p.Prime]

theorem algebraMap_mem_stepField (c : Fin m → K) (x : k) :
    algebraMap k K x ∈ stepField k p c :=
  IntermediateField.algebraMap_mem (stepField k p c)
    ⟨algebraMap k K x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩

variable (k p) in
/-- **The field `E_0` over `k`.** The field `stepField k p c = (k K^p)(c)` as an intermediate field of `K` over `k`. -/
noncomputable def stepFieldOver (c : Fin m → K) : IntermediateField k K :=
  (stepField k p c).toSubfield.toIntermediateField (algebraMap_mem_stepField c)

theorem mem_stepFieldOver (c : Fin m → K) {x : K} :
    x ∈ stepFieldOver k p c ↔ x ∈ stepField k p c :=
  Iff.rfl

theorem toSubfield_stepFieldOver (c : Fin m → K) :
    (stepFieldOver k p c).toSubfield = (stepField k p c).toSubfield :=
  rfl

theorem mem_stepFieldOver_of_mem (c : Fin m → K) (i : Fin m) : c i ∈ stepFieldOver k p c :=
  mem_stepField c i

theorem pow_mem_stepFieldOver (c : Fin m → K) (x : K) : x ^ p ∈ stepFieldOver k p c :=
  pow_mem_stepField c x

/-- **The degree does not depend on the base.** `[K : E_0]` is the same for `E_0` over `k` and for `E_0` over `k K^p`. -/
theorem finrank_stepFieldOver (c : Fin m → K) :
    finrank (stepFieldOver k p c) K = finrank (stepField k p c) K := by
  rw [← IntermediateField.relfinrank_top_right, ← IntermediateField.relfinrank_top_right]
  simp only [IntermediateField.relfinrank, IntermediateField.top_toSubfield,
    toSubfield_stepFieldOver]

variable {ζ : Fin (m + 1) → K}

/-- **`E_0 ⊆ K` over `k` is in the setting of Lemma 6.7.1.** If `ζ_0, ..., ζ_m` is a `p`-basis and `c_1, ..., c_m` are distinct and `p`-independent, then `K^p ⊆ E_0` and `[K : E_0] = p`, with `E_0` a field over `k`. This is the hypothesis `IsPStep F K p` of Theorem 6.7.4 (box D8). -/
theorem isPStep_stepFieldOver (c : Fin m → K) (hζ : IsPBasis k p (univ.image ζ))
    (hζi : Function.Injective ζ) (hc : IsPIndependent k p (univ.image c))
    (hci : Function.Injective c) :
    T3StepDerivationAlgebra.IsPStep (stepFieldOver k p c) K p where
  exists_pow x := ⟨⟨x ^ p, pow_mem_stepFieldOver c x⟩, rfl⟩
  finrank_eq := by
    rw [finrank_stepFieldOver]
    exact (isPStep_stepField c hζ hζi hc hci).finrank_eq

variable [CharP K p]

/-- A derivation that kills `c` kills `E_0`. -/
theorem apply_eq_zero_of_mem_stepFieldOver (c : Fin m → K) {D : Derivation k K K}
    (hD : ∀ i, D (c i) = 0) : ∀ f ∈ stepFieldOver k p c, D f = 0 :=
  fun _ hf => apply_eq_zero_of_mem_stepField c hD hf

/-- **The minor derivation kills `E_0`.** -/
theorem minorDerivation_apply_eq_zero_of_mem (d : Fin (m + 1) → Derivation k K K)
    (c : Fin m → K) : ∀ f ∈ stepFieldOver k p c, minorDerivation d c f = 0 :=
  apply_eq_zero_of_mem_stepFieldOver c (minorDerivation_apply_eq_zero d c)

omit [DecidableEq K] [Fact p.Prime] [CharP K p] in
/-- **A multiple of a derivation that kills `F` kills `F`.** For `D'' = x^{-δ} D'` in link L8. -/
theorem smul_apply_eq_zero_of_mem {F : IntermediateField k K} {D : Derivation k K K}
    (hD : ∀ f ∈ F, D f = 0) (a : K) : ∀ f ∈ F, (a • D) f = 0 := fun f hf => by
  rw [Derivation.smul_apply, hD f hf, smul_zero]

end T3StepFieldOver

end Singularity
