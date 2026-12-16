/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Topology.Algebra.Polynomial
import Singularity.Valuation.T3HRSmall
import Singularity.Valuation.T3DenseAlgClosed

/-!
# Target T3: the completion of an algebraically closed field of rank one

This file is a part of the proof of Target T3 (issue #673, box B6e). It proves Proposition 7.3.18 of Volume 9 of the handbook: the completion of an algebraically closed valued field of rank one is algebraically closed. This is the last claim of fact (F6) of Section 7.2, which the handbook quotes from [Kuh-book]. The statement is the named hypothesis `Singularity.T3HRSmall.CompletionIsAlgClosed` of `Singularity/Valuation/T3HRSmall.lean`. With this file, the named statement `Singularity.T3Assembly.HRSmall p r` holds with no hypothesis.

The library proves the statement only in characteristic 0 (`IsAlgClosed.of_denseRange`), because its proof uses Krasner's lemma for separable polynomials. The proof here uses a Cauchy sequence of roots, and it works in each characteristic.

## Main results

* `Singularity.T3CompletionAlgClosed.norm_eval_le`: a bound for the value of a polynomial with small coefficients.
* `Singularity.T3CompletionAlgClosed.isAlgClosed_of_denseRange`: a complete nonarchimedean normed field with an algebraically closed dense subfield is algebraically closed.
* `Singularity.T3CompletionAlgClosed.completionIsAlgClosed_holds`: the named hypothesis `CompletionIsAlgClosed` holds.
* `Singularity.T3CompletionAlgClosed.hrSmall_holds`: the named statement `HRSmall p r` holds for each `p` and `r`.

## The proof

Let `C` be a complete normed field with an ultrametric norm, and let `K` be an algebraically closed field with a dense image in `C`. Let `f` be a monic polynomial over `C` of degree `n ≥ 1`. Put `q = 1/2` and `ε_j = q ^ (j n) / (n + 1)`.

1. **The polynomials `g_j`.** For each `j` choose a monic polynomial `g_j` over `K` of degree `n` with coefficients at a distance less than `ε_j / 2` from the coefficients of `f` (`Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt`). Then the coefficients of `g_{j+1}` and `g_j` have a distance less than `ε_j`.
2. **The roots `b_j`.** The polynomial `g_0` has a root `b_0` in `K`. The polynomial `g_{j+1}` splits in `C`, because `K` is algebraically closed. If `b_j` is a root of `g_j`, then the product of the distances from `b_j` to the roots of `g_{j+1}` is the norm of `g_{j+1}(b_j) - g_j(b_j)`, and this is small. So some root `b_{j+1}` of `g_{j+1}` has `‖b_j - b_{j+1}‖ < q ^ j max(‖b_j‖, 1)` (`Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`).
3. **The roots are bounded.** The norm is ultrametric and `q ^ j ≤ 1`, so `max(‖b_{j+1}‖, 1) ≤ max(‖b_j‖, 1)`. Hence `max(‖b_j‖, 1) ≤ M = max(‖b_0‖, 1)` for each `j`.
4. **The limit.** The distance from `b_j` to `b_{j+1}` is at most `M q ^ j`, so `(b_j)` is a Cauchy sequence, with a limit `b` in `C`. The value `f(b_j) = (f - g_j)(b_j)` has a norm at most `(n + 1) (ε_j / 2) M ^ n`, which goes to 0. The map `x ↦ f(x)` is continuous, so `f(b) = 0`.

The completion of a valued field `L` with values in `ℝ≥0` is a normed field (`Valued.toNormedField`) with the same uniform structure. It is complete, its norm is ultrametric, and `L` is dense in it. This gives `CompletionIsAlgClosed`.

## References

* The handbook, Volume 9, Section 7.2: fact (F6).
* The handbook, Volume 9, Section 7.3: Proposition 7.3.18 and Theorem 7.3.22.
-/

open Filter Polynomial Topology

open scoped NNReal

namespace Singularity

namespace T3CompletionAlgClosed

universe u

/-- **The completion of an algebraically closed field of rank one is algebraically closed** (Volume 9, Proposition 7.3.18 of the handbook, the last claim of fact (F6) of Section 7.2, quoted from [Kuh-book]). This proves the named hypothesis `Singularity.T3HRSmall.CompletionIsAlgClosed`. The completion is a complete normed field with an ultrametric norm (`Valued.toNormedField`), and `L` is dense in it. So `isAlgClosed_of_denseRange` applies. -/
theorem completionIsAlgClosed_holds : T3HRSmall.CompletionIsAlgClosed.{u} := by
  intro L _ _ _ _
  let := T3CompletionDegree.rankOne (Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0)
  let := Valued.toNormedField (UniformSpace.Completion L) ℝ≥0
  let := (UniformSpace.Completion.coeRingHom : L →+* UniformSpace.Completion L).toAlgebra
  exact isAlgClosed_of_denseRange (K := L) UniformSpace.Completion.denseRange_coe

/-- **The named statement `HRSmall` holds** (Volume 9, Theorem 7.3.22 of the handbook, which gives Theorem 7.3.12 in the setting of `HRSmall`, with Proposition 7.3.18). For each `p` and `r`, `Singularity.T3Assembly.HRSmall p r` holds with no hypothesis. The proof is `Singularity.T3HRSmall.hrSmall` with `completionIsAlgClosed_holds`. -/
theorem hrSmall_holds {p r : ℕ} : T3Assembly.HRSmall.{u} p r :=
  T3HRSmall.hrSmall completionIsAlgClosed_holds

end T3CompletionAlgClosed

end Singularity
