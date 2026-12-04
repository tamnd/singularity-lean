/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingSRoot
import Singularity.Valuation.T5OneStep

/-!
# The root of `g` under the condition (K)

This file is Level 7 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678), box G3. It proves Theorem 3.59.14, part 1, of Volume 9 of the handbook: in Setting S, with `g` separable and the condition (K) for a root `η` of `g`, the root `η` lies in the henselization `F^h` of `F = E(t)`, and the field `F' = F(η)` has `F ⊆ F' ⊆ F^h` and `[F' : F] ≤ d`.

The field `Ω` is algebraically closed. The values are in multiplicative notation, so the condition (K) of the handbook, `ν(t - η) > ν(η - η_j)` for each root `η_j ≠ η` of `g`, is `v(t - η) < v(η - η_j)`.

1. **Krasner's lemma** (`mem_henselization_of_krasner`). Let `E ≤ F` and `t ∈ F`, let `g ∈ E[X]` be separable with a root `η`, and let `v(t - η) < v(η - η')` for each root `η' ≠ η` of `g`. Then `η ∈ F^h`. This is Krasner's lemma over the henselian field `F^h` (`Singularity.T5OneStep.mem_of_krasner_of_isHenselianIn`) with `y = t`. If `η ∉ F^h`, then `η` has a conjugate `η' ≠ η` over `F^h`, and `η'` is a root of `g`. Conjugates over `F^h` have the same values, so `v(t - η') = v(t - η)`, and `v(η - η') ≤ v(t - η)` contradicts (K).
2. **The degree** (`finrank_adjoin_le`). The degree `[F(η) : F]` is at most `deg g`.
3. **Theorem 3.59.14, part 1** (`SettingS.mem_henselization_adjoin`). In Setting S, with `F = E(t)`, the root `η` lies in `F^h` and `[F(η) : F] ≤ d`. The inclusions `F ⊆ F(η) ⊆ F^h` follow from `η ∈ F^h`.

## Main results

* `mem_henselization_of_krasner`: Krasner's lemma in the form of Theorem 3.59.14, part 1, from `Singularity.T5OneStep.mem_of_krasner_of_isHenselianIn`.
* `finrank_adjoin_le`: the bound `[F(η) : F] ≤ deg g`.
* `SettingS.mem_henselization_adjoin`: Theorem 3.59.14, part 1, in Setting S.

## What is not proved

* Parts 2, 3 and 4 of Theorem 3.59.14 (the cell of `F'`, the decrease of the invariant and the closing argument) are not proved here. They are the boxes G4 to G7 of the plan.
* The condition (K) is a hypothesis of the theorem, as in the handbook. The file does not prove that (K) holds after a perturbation of `t` (Lemma 3.59.13).

## References

* The handbook, Volume 9, Theorem 3.59.14, part 1 (the root lies in the henselization).
* The handbook, Volume 9, fact (b) of Section 3.45 (unique extension of the valuation to a henselian field).
* The plan of Target T5 (issue #678): the box G3.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5SettingS

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- **Krasner's lemma** (Volume 9, Theorem 3.59.14, part 1, of the handbook). Let `E ≤ F` be intermediate fields of `Ω/K` with `t ∈ F`. Let `g ∈ E[X]` be separable, let `η` be a root of `g`, and let (K) hold: `v(t - η) < v(η - η')` for each root `η' ≠ η` of `g`. Then `η` lies in the henselization `F^h`. -/
theorem mem_henselization_of_krasner (W : ValuationSubring Ω) {E F : IntermediateField K Ω}
    (hEF : E ≤ F) {t : Ω} (ht : t ∈ F) {g : E[X]} (hsep : g.Separable) {η : Ω}
    (hη : aeval η g = 0)
    (hK : ∀ η' : Ω, aeval η' g = 0 → η' ≠ η → W.valuation (t - η) < W.valuation (η - η')) :
    η ∈ henselization W.valuation F :=
  T5OneStep.mem_of_krasner_of_isHenselianIn W.valuation
    (isHenselizationIn_henselization W.valuation F).isHenselianIn
    (hEF.trans (le_henselization W F)) hsep hη (le_henselization W F ht)
    fun η' hη' hne => by
      rw [Valuation.map_sub_swap W.valuation η' η]
      exact hK η' hη' hne

omit [IsAlgClosed Ω] in
/-- **The degree of the root** (Volume 9, Theorem 3.59.14, part 1, of the handbook). Let `E ≤ F` and let `η` be a root of a nonzero `g ∈ E[X]`. Then `[F(η) : F] ≤ deg g`. -/
theorem finrank_adjoin_le {E F : IntermediateField K Ω} (hEF : E ≤ F) {g : E[X]} (hg : g ≠ 0)
    {η : Ω} (hη : aeval η g = 0) : Module.finrank F (adjoin F {η}) ≤ g.natDegree := by
  have hη' : aeval η (g.map (inclusion hEF).toRingHom) = 0 := by
    rw [aeval_map_inclusion, hη]
  have hg' : g.map (inclusion hEF).toRingHom ≠ 0 := Polynomial.map_ne_zero hg
  have hint : IsIntegral F η := IsAlgebraic.isIntegral ⟨_, hg', hη'⟩
  calc Module.finrank F (adjoin F {η}) = (minpoly F η).natDegree := adjoin.finrank hint
    _ ≤ (g.map (inclusion hEF).toRingHom).natDegree :=
        natDegree_le_of_dvd (minpoly.dvd F η hη') hg'
    _ = g.natDegree := natDegree_map _

namespace SettingS

variable {W : ValuationSubring Ω} {E : IntermediateField K Ω} {t : Ω} {c : ℕ → Ω} {g : E[X]}

/-- **The root lies in the henselization of `E(t)`** (Volume 9, Theorem 3.59.14, part 1, of the handbook). In Setting S, let `g` be separable, let `η` be a root of `g`, and let (K) hold: `v(t - η) < v(η - η')` for each root `η' ≠ η` of `g`. Let `F = E(t)`. Then `η ∈ F^h` and `[F(η) : F] ≤ d`. So `F' = F(η)` has `F ⊆ F' ⊆ F^h` and `[F' : F] ≤ d`. -/
theorem mem_henselization_adjoin (S : SettingS W E t c g) (hsep : g.Separable) {η : Ω}
    (hη : aeval η g = 0)
    (hK : ∀ η' : Ω, aeval η' g = 0 → η' ≠ η → W.valuation (t - η) < W.valuation (η - η')) :
    η ∈ henselization W.valuation ((adjoin E {t}).restrictScalars K) ∧
      Module.finrank ((adjoin E {t}).restrictScalars K)
        (adjoin ((adjoin E {t}).restrictScalars K) {η}) ≤ g.natDegree := by
  have hEF : E ≤ (adjoin E {t}).restrictScalars K := fun x hx =>
    (adjoin E {t}).algebraMap_mem ⟨x, hx⟩
  have ht : t ∈ (adjoin E {t}).restrictScalars K := mem_adjoin_simple_self E t
  exact ⟨mem_henselization_of_krasner W hEF ht hsep hη hK,
    finrank_adjoin_le hEF S.monic.ne_zero hη⟩

end SettingS

end T5SettingS

end Singularity
