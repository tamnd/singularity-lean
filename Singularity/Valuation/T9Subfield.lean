/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Assembly
import Singularity.Valuation.T1DescentAssembly

/-!
# The step of transcendental type for a subfield

This file is part of the Lean work on Target T9 (milestone S13, issue #677). It is box A3 of the proof tree of #677. It proves the form of Volume 9, Theorem 3.58.7 of the handbook for a subfield. Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence in `E` of transcendental type. If `E` has the property M for the restriction of `W`, then the intermediate field `E(t)` of `F/E` has the property M for the restriction of `W`.

Target T9 (`Singularity.PropertyMPseudoLimitStep`) asks that `F = E(t)`. In the handbook, `F` is a function field and `E(t)` is a subfield of `F`. Here `F` need not be a function field, and `W` need not have rank one.

## Main results

* `Singularity.T9Subfield.hasPropertyM_adjoin` (A3): M(`E`) gives M(`E(t)`) for the restriction of `W` to `E(t)`.
* `Singularity.T9Subfield.isPseudoLimit_comap`: the hypotheses of Target T9 on `c` and `t` hold in `E(t)` for the restriction of `W`.

## The proof

Put `K = E(t)` and `W_K = W ∩ K`. The element `t` of `K` generates `K` over `E`. The restriction of `W_K` to `E` is the restriction of `W` to `E`. The value of `W_K` at `x ∈ K` is equivalent to the value of `W` at `x` (`Singularity.T1DescentAssembly.valuation_lt_iff_of_comap_eq`). So the sequence `c` is pseudo Cauchy and of transcendental type for `W_K`, and `t` is a limit of `c`. Then `Singularity.T9Assembly.hasPropertyM_of_isPseudoLimit` for `E ⊆ K` gives the property M of `K`.

## References

* The handbook, Volume 9, Section 3.58 (the step of transcendental type), Theorem 3.58.7.
-/

open Polynomial

namespace Singularity

namespace T9Subfield

universe u

variable {k E F : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
  [IsScalarTower k E F]

/-- The element `t` generates `E(t)` over `E`, as an element of `E(t)`. -/
theorem adjoin_eq_top (t : F) :
    IntermediateField.adjoin E
      {(⟨t, IntermediateField.mem_adjoin_simple_self E t⟩ : IntermediateField.adjoin E {t})} = ⊤ := by
  set K := IntermediateField.adjoin E {t}
  set t' : K := ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff E (z : F)).mp z.2
  have hz : z = aeval t' p / aeval t' q := by
    apply Subtype.val_injective
    change (z : F) = algebraMap K F (aeval t' p / aeval t' q)
    rw [map_div₀, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    exact hpq
  rw [hz]
  exact (IntermediateField.mem_adjoin_simple_iff E _).mpr ⟨p, q, rfl⟩

/-- **The hypotheses of Target T9 in `E(t)`.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, for the valuation subring `W` of `F`. Then the same holds in `K = E(t)` for the valuation subring `W ∩ K` of `K`. -/
theorem isPseudoLimit_comap (W : ValuationSubring F) (t : F) (c : ℕ → E)
    (hcs : IsPseudoCauchySeq W (fun n => algebraMap E F (c n)))
    (hlim : IsPseudoLimit W (fun n => algebraMap E F (c n)) t) (htt : IsTranscendentalType W c) :
    IsPseudoCauchySeq (W.comap (algebraMap (IntermediateField.adjoin E {t}) F))
        (fun n => algebraMap E (IntermediateField.adjoin E {t}) (c n)) ∧
      IsPseudoLimit (W.comap (algebraMap (IntermediateField.adjoin E {t}) F))
        (fun n => algebraMap E (IntermediateField.adjoin E {t}) (c n))
        ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩ ∧
      IsTranscendentalType (W.comap (algebraMap (IntermediateField.adjoin E {t}) F)) c := by
  set K := IntermediateField.adjoin E {t}
  have hmap : ∀ x : E, algebraMap K F (algebraMap E K x) = algebraMap E F x := fun x =>
    (IsScalarTower.algebraMap_apply E K F x).symm
  refine ⟨fun ρ σ τ hρσ hστ => ?_, fun ρ σ hρσ => ?_, fun f => ?_⟩
  · rw [T1DescentAssembly.valuation_lt_iff_of_comap_eq rfl]
    simp only [map_sub]
    exact hcs ρ σ τ hρσ hστ
  · rw [T1DescentAssembly.valuation_eq_iff_of_comap_eq rfl]
    simp only [map_sub]
    exact hlim ρ σ hρσ
  · obtain ⟨N, hN⟩ := htt f
    refine ⟨N, fun n hn => ?_⟩
    rw [T1DescentAssembly.valuation_eq_iff_of_comap_eq rfl, hmap, hmap]
    exact hN n hn

/-- **The step of transcendental type for a subfield** (box A3, Volume 9, Theorem 3.58.7 of the handbook). Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. If `E` has the property M for the restriction of `W`, then `E(t)` has the property M for the restriction of `W`. The field `F` need not be a function field, and `W` need not have rank one. -/
theorem hasPropertyM_adjoin (W : ValuationSubring F) (t : F) (c : ℕ → E)
    (hcs : IsPseudoCauchySeq W (fun n => algebraMap E F (c n)))
    (hlim : IsPseudoLimit W (fun n => algebraMap E F (c n)) t) (htt : IsTranscendentalType W c)
    (hM : HasPropertyM k (W.comap (algebraMap E F))) :
    HasPropertyM k (W.comap (algebraMap (IntermediateField.adjoin E {t}) F)) := by
  set K := IntermediateField.adjoin E {t}
  obtain ⟨hcs', hlim', htt'⟩ := isPseudoLimit_comap W t c hcs hlim htt
  have hcomap : (W.comap (algebraMap K F)).comap (algebraMap E K) = W.comap (algebraMap E F) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  refine T9Assembly.hasPropertyM_of_isPseudoLimit (k := k) (W.comap (algebraMap K F)) _ c
    (adjoin_eq_top t) hcs' hlim' htt' ?_
  rw [hcomap]
  exact hM

end T9Subfield

end Singularity
