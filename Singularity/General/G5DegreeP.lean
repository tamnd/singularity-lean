/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.CaseThree
import Singularity.General.G5DegreeP.ChainStep
import Singularity.General.G5DegreeP.DivergenceClass
import Singularity.General.G5DegreeP.Jacobson
import Singularity.General.G5DegreeP.LinearPart
import Singularity.General.G5DegreeP.Model
import Singularity.General.G5DegreeP.NotFlagAdapted
import Singularity.General.G5DegreeP.Statements
import Singularity.General.G5DegreeP.TraceLemma
import Singularity.General.G5DegreeP.TypeThreeOne
import Singularity.General.G5DegreeP.ValuativeFoliation

/-!
# G5. The degree p step

This is the root file of the folder `Singularity/General/G5DegreeP`, the Lean work on target G5 (the degree `p` step: the ascent along one purely inseparable step of degree `p`, for each `p` and `m`). It imports each module of the folder. The statement `Singularity.General.G5` is in `Singularity/General/Targets.lean` (issue G5-1, #1305). It is the model form `Singularity.RegularCenterPthRootStep p m`: a regular center that contains a given finite set moves along the step. The form with function fields only is too weak, because no proof of local uniformization from it is known (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.1 (the tower equivalence)). For the same reason `InsDescInDim` (G5.1) asks that the descent model contain `B ∩ M'`.

* Target: G5.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 5 (The degree p step).
* Status: G5 is open for each `m ≥ 4`. G5 is stated, and G4 gives G5. G5 with G3 and G7 gives G4. G5.1 and G5.2 are stated. G5.2 is a conjecture [Q].
* Source: notes 02 and 20 of the target tree, tracking issue #1236.

## Files

* `CaseThree.lean`: note 46, Theorem 3.1, step (4) (the item (O2) of note 43). An endomorphism `Λ` of a free module of finite rank over `k[[s]]` with `Λ ^ p = g Λ` does not have the characteristic polynomial `(T - 3 s) (T ^ 2 + 5 s T + B s + 6 s ^ 2)` with `B ≠ 0` (`false_of_charpoly_eq`). With `B = -(4/3) t₂ - 2 t₃` from the case (iii) data and `p ≠ 2, 3` this is `caseThree_false`.
* `ChainStep.lean`: note 43, Lemma 1.1 (the single chain step) as a proposition, `SingleChainStepInDim`.
* `DivergenceClass.lean`: note 53, Section 5, the sharp form of note 51, Lemma 2.5. Jacobi's formula `D (det M) = tr (adj M · D M)` (`derivation_det`) and Lemma 5.1 (b): `U div_z(D) = U div(D) + D(U)` with `U` the Jacobian determinant of a change of parameters (`det_mul_divergenceIn`). If a curve `C` is invariant with `D|_C = g ∂_x`, then `div(D)|_C` changes only modulo `(g)` (`restrict_divergenceIn_sub_mem`, `mk_restrict_divergenceIn_eq`), a unit `u` multiplies the class by `u|_C` (`mk_restrict_divergenceIn_smul`), and a field `E` with `C ⊆ Sing E` adds `div(E)|_C` (`mk_restrict_divergenceIn_add`). The change `z'₂ = (1 + z₁) z₂` shows that no smaller ideal works (`isLeast_span_restrict`). Note 51, Lemma 2.5 and Corollary 2.6 hold in all parameters (`X_pow_dvd_restrictAxis_divergenceIn_sub`, `not_isTiePatternThreeOne_of_order_divergenceIn_eq`). At the point `Q'` (`p = 7`) the head curve gives the class `2 x` modulo `x ^ 2`, and the `w` axis gives `0` (`fieldQ'_head`, `fieldQ'_wAxis`), so the test of Corollary 2.6 depends on the flag.
* `Jacobson.lean`: the Jacobson correspondence in degree `p` (issue #1271). For a prime `p` and an intermediate field `M'` of `M/k` with `M ^ p ⊆ M'` and `[M : M'] = p`, the derivation `d/da` for `a ∉ M'` is a `p`-closed derivation, not zero, with kernel `M'` (`jacobsonDegreeP_holds`). So G5.2 gives G5.1 from the two quotient lemmas alone (`insDesc_of_valFol_of_quotients`).
* `LinearPart.lean`: the linear part `L` of a derivation on `I / J I` (`linearPart`). For a `p`-closed derivation, `L ^ p = c₀ L` (`linearPart_pow`), and the nonzero eigenvalues are `𝔽_p^*` multiples of one another (`exists_zmod_mul_of_isRoot_charpoly_linearPart`). A field `h D''` with `h ∈ m` has a linear part of rank at most `1` (`finrank_range_linearPart_smul_le_one`, the fix F1 of the referee report 46a).
* `Model.lean`: the arrows between G5 and Layer I (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Theorem 5.1.11 (the tower equivalence), parts 3 and 4). G4 gives G5 (`G5_of_G4`). G5 and the theorem of Temkin give the cells and `KernelThreeEveryDim`. G5 with G3 and G7 gives G4 (`G4_of_G3_G5_G7`), and with G8 also G0 (`G0_of_G3_G5_G7_G8`).
* `NotFlagAdapted.lean`: note 51, Section 3 (the example `D₇` at `p = 7`). A smooth invariant formal hypersurface of `D = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + φ ∂₄` with `ord φ ≥ 2` forces the degree 2 obstruction of `φ` to vanish (`degTwoObstruction_eq_zero_of_invariant`). For `D₇` it is `(0, -3)`, so `D₇` has no formal flag when `3 ≠ 0` (`not_isFlagIn_fieldSeven`, `not_isFlagAdapted_fieldSeven`). In characteristic 7, `D₇ ^ 7 = 0` (`isPClosedDerivation_derivSeven`).
* `Statements.lean`: `p`-closed derivations and foliations, the saturation, the smooth and the multiplicative final forms, the statements `InsDescInDim` (G5.1) and `ValFolInDim` (G5.2), and the three named hypotheses of the arrow G5.2 to G5.1. The file is in `manifests/statements.sha256`.
* `TraceLemma.lean`: note 48, Lemmas 2.1 (a), (c) and 2.2 and Corollary 2.3 (the trace lemma). For a field flag adapted of type (4) and a smooth curve `C ⊆ Sing D`, the trace of the Jacobian matrix along `C` is `((K + 1) c₁ + c₂ + c₃ + c₄) s ^ K + O(s ^ (K + 1))`, the three exceptional patterns of note 37, Theorem 4.2 make this coefficient zero, so `K ≤ ord_C tr`, and a flag with `K = ord_C tr` is not exceptional. The worked example of note 48, Section 3 has `K = 1`.
* `TypeThreeOne.lean`: note 51, Lemma 1.1 and Corollary 2.6. The linear part of a `p`-closed derivation is nilpotent or semisimple, and a Jordan block of size `r ≥ 2` forces `L ^ p = 0` and `r ≤ p`, so type `(3,1)` means `J₃(0) ⊕ J₁(0)` and `p ≥ 3` (`linearPart_eq_zero_of_typeThreeOne`). For a `(3,1)` flag, the divergence along the head curve is `((K + 1) c₁ + c₂ + c₃ + c_w) x ^ K + O(x ^ (K + 1))`, and the tie patterns (i) and (ii) of Theorem 2.4 make this coefficient zero.
* `ValuativeFoliation.lean`: the lemmas on the definitions of `Statements.lean`, and the arrow `insDesc_of_valFol` (G5.2 gives G5.1) from three named hypotheses.
-/
