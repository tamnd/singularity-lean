/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValuedShift.Extension
import Singularity.Valuation.T5ValuedShift.SettingB
import Singularity.Valuation.T5ValuedShift.Translation
import Singularity.Valuation.T5ValuedShift.Substitution
import Singularity.Valuation.T5ValuedShift.Generation
import Singularity.Valuation.T5ValuedShift.Assembly

/-!
# The valued shift of Theorem 9.118.9

This is the root file of the folder `Singularity/Valuation/T5ValuedShift/`, a step to Target T5 of the milestone S13 (issue #678). The folder reduces the named statement `Singularity.T5ChangeOfValueBasis.ValuedBasisShift` (Theorem 9.118.9, part 2, of the handbook, Volume 9) to four named statements, one for each open step of the handbook proof, and proves the other steps.

* `Singularity.Valuation.T5ValuedShift.Extension`: a valued automorphism of the henselian field `N₂` extends to a valued automorphism of `Ω`.
* `Singularity.Valuation.T5ValuedShift.SettingB`: Setting B, the hypothesis `l > C`, and Lemma 9.118.6 as the named statement `HGPSettingB`.
* `Singularity.Valuation.T5ValuedShift.Translation`: the translation (c) of Theorem 9.118.9.
* `Singularity.Valuation.T5ValuedShift.Substitution`: Lemma 9.118.7 as the named statement `TwoLevelSubstitution`.
* `Singularity.Valuation.T5ValuedShift.Generation`: Lemma 9.118.8, with the named statements `HenselizationEmbedding` (Theorem 4.2.11, part 1) and `DenseHenselizationEq` (Theorem 9.113.15 and the transcendence degree), and the estimate and the iteration.
* `Singularity.Valuation.T5ValuedShift.Assembly`: `valuedBasisShift_of_generation`, the proof of `ValuedBasisShift` from the four named statements.

## References

* Volume 9, Section 9.118 of the handbook.
-/
