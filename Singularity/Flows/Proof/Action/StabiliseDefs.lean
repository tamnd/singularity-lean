/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Fibre

/-!
# The large field steps of the uniform stabilisation

Part 4 of item F38 of the plan for Statement F (issue #1434) puts the coefficients of a pre-arc with large residue field near the embedded field (Section 19.3, subsection "The descent on levels"). Two of its steps are statements about a large valued field `(P, w)` of characteristic `p` alone (`Singularity.IsLargeValuedField`). This file states them as propositions, so that they can be proved separately.

1. `Singularity.Arc.ExistsLimitIsometry k p`. Let `F` be an intermediate field of countable transcendence degree over `k`, `H n` isometric `k`-automorphisms of `P` fixing `F`, and `a j` elements of `P`. Along any ultrafilter `U` on `ℕ` there is one isometric automorphism `h` fixing `F` whose moves `|h(a_j) - a_j|` are the limits along `U` of the moves `|H_n(a_j) - a_j|`.
2. `Singularity.Arc.AxSenTateInLargeField k p`. Theorem 5.3.7 in `P`: if every isometric automorphism fixing `F` moves `τ` by at most `r`, then `τ` is within any `r' > r` of the perfect closure of `F`.

## Proof sketches

Step 1. Since `|H_n(a_j)| = |a_j|`, the limits `μ(G) = lim_U |G(a, H_n(a))|` exist for polynomials `G` over `F` in variables `X_j, Y_j`. The map `μ` is a multiplicative seminorm, equal to `|G(a)|` on polynomials in the `X_j` alone and on polynomials in the `Y_j` alone. So it is a valuation on `M[Y]` over the field `M = F(a)`, which has countable transcendence degree. Realize it one variable at a time by elements `b_j` of `P`. In an algebraic step, the extensions of the valuation to a finite extension are conjugate, and `P` is algebraically closed. In a transcendental step, take the best approximation of `Y_j` from the algebraic closure of `M(b_0, ..., b_{j-1})`. If it is attained at `c`, put `b_j = c + t`, with `t` of the right value whose residue, when needed, is transcendental over the countably generated residue field; such `t` exist because `w` is onto and the residue field has uncountable transcendence degree. If it is not attained, take for `b_j` a pseudo-limit of the approximating pseudo-Cauchy sequence, which exists by spherical completeness. Then `a ↦ b` is an isometric `F`-embedding of `M` into `P`. Theorem 5.2.5 (`Singularity.LargeField.exists_algEquiv_extends`) extends it to the automorphism `h`.

Step 2. The proof of Theorem 5.3.7 for the model `κ((t^ℝ))` (`Singularity.Charts.distance_perfectClosure_le`) uses only two properties of the model besides those of a large field. Isometric embeddings of subfields of countable transcendence degree extend to isometric automorphisms, and every radius is the absolute value of an element. A large field has both, by `Singularity.LargeField.exists_algEquiv_extends` and the surjectivity of `w`. The rest of the proof (the Frobenius barycentre of Theorem 5.3.6 and the Henselian closure of the perfect closure) applies to `P` unchanged.

## Main definitions

* `Singularity.Arc.ExistsLimitIsometry k p`: the limit of isometries along an ultrafilter.
* `Singularity.Arc.AxSenTateInLargeField k p`: Theorem 5.3.7 in a large field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Filter Topology

universe u

namespace Singularity

namespace Arc

open Hull

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

/-- **The limit isometry.** Let `(P, w)` be a large valued field over `k` of characteristic `p`,
`F` an intermediate field with `trdeg_k F ≤ ℵ₀`, `a : ℕ → P`, and `H n` isometric
`k`-automorphisms of `P` fixing `F`. For every ultrafilter `U` on `ℕ` there is an isometric
`k`-automorphism `h` fixing `F` with `|H_n(a_j) - a_j| → |h(a_j) - a_j|` along `U` for every `j`. -/
def ExistsLimitIsometry : Prop :=
  ∀ (P : Type u) [Field P] [Algebra k P] [CharP P p] (w : Valuation P ℝ≥0),
    IsLargeValuedField k w → ∀ F : IntermediateField k P, Algebra.trdeg k F ≤ ℵ₀ →
      ∀ (a : ℕ → P) (H : ℕ → P ≃ₐ[k] P), (∀ n, IsIsometryFixing w (F : Set P) (H n)) →
        ∀ U : Ultrafilter ℕ, ∃ h : P ≃ₐ[k] P, IsIsometryFixing w (F : Set P) h ∧
          ∀ j, Tendsto (fun n => w (H n (a j) - a j)) U (𝓝 (w (h (a j) - a j)))

/-- **Theorem 5.3.7 in a large field** (Ax, Sen and Tate in characteristic `p`). Let `(P, w)` be
a large valued field over `k` of characteristic `p`, `F` an intermediate field with
`trdeg_k F ≤ ℵ₀`, `τ ∈ P` and `r ≥ 0`. If every isometric `k`-automorphism of `P` fixing `F` moves
`τ` by at most `r`, then for every `r' > r` there is `α` with `α^(p^e) ∈ F` for some `e` and
`|τ - α| < r'`. -/
def AxSenTateInLargeField : Prop :=
  ∀ (P : Type u) [Field P] [Algebra k P] [CharP P p] (w : Valuation P ℝ≥0),
    IsLargeValuedField k w → ∀ F : IntermediateField k P, Algebra.trdeg k F ≤ ℵ₀ →
      ∀ (τ : P) (r : ℝ≥0), (∀ h : P ≃ₐ[k] P, IsIsometryFixing w (F : Set P) h → w (h τ - τ) ≤ r) →
        ∀ r' : ℝ≥0, r < r' → ∃ α : P, ∃ e : ℕ, α ^ p ^ e ∈ F ∧ w (τ - α) < r'

end Arc

end Singularity
