/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.Assembly
import Singularity.Flows.Terminal.BoundedSeries
import Singularity.Flows.Terminal.Bridge
import Singularity.Flows.Terminal.CoefficientField
import Singularity.Flows.Terminal.CoefficientSubfield
import Singularity.Flows.Terminal.ConvergentFamily
import Singularity.Flows.Terminal.DefectBound
import Singularity.Flows.Terminal.DetBound
import Singularity.Flows.Terminal.DoubleFlow
import Singularity.Flows.Terminal.DualDerivations
import Singularity.Flows.Terminal.FlowContraction
import Singularity.Flows.Terminal.HasseBound
import Singularity.Flows.Terminal.Jacobian
import Singularity.Flows.Terminal.JacobianInverse
import Singularity.Flows.Terminal.KaehlerExpansion
import Singularity.Flows.Terminal.Localization
import Singularity.Flows.Terminal.Overconvergent
import Singularity.Flows.Terminal.Ranks
import Singularity.Flows.Terminal.SliceDensity
import Singularity.Flows.Terminal.SliceResidue
import Singularity.Flows.Terminal.SliceThick
import Singularity.Flows.Terminal.StableFamily
import Singularity.Flows.Terminal.TeichmullerSection
import Singularity.Flows.Terminal.TranslationExpansion
import Singularity.Flows.Terminal.TranslationFixedPoint
import Singularity.Flows.Terminal.Weierstrass

/-!
# From Statement F to Statement T

The files of `Singularity/Flows/Terminal/` work towards Question 25.2.2 of Volume 10 of the handbook: over a perfect field, Statement F implies Statement T.

* `Singularity.Flows.Terminal.Assembly`: item T8: Statement F implies Statement T over a perfect field, by putting items T1 and T4 to T7 together; this answers Question 25.2.2 (`Singularity.questionFToT`).
* `Singularity.Flows.Terminal.BoundedSeries`: power series with weighted coefficients bounded at a radius, and Newton's method for the overconvergence of a ring map `K → K[[σ]]` that is a contraction, the analytic engine of the answer to Question 19.3.5.
* `Singularity.Flows.Terminal.FlowContraction`: an approximate additive flow `θ` and its iterate `θ^{(t)} ∘ θ^{(s)}` are contractions at the radius, so Newton's method applies to them, and every element of a field separable over `k(s)` is a simple root of a polynomial with coefficients in `k[s]`.
* `Singularity.Flows.Terminal.CoefficientField`: the coefficient field of the slice of a Weierstrass divisor: a `k`-algebra map from the residue field of the slice into a complete valued field that keeps the values and lifts the reduction, built as a Teichmueller section along an almost orthogonal `p`-basis.
* `Singularity.Flows.Terminal.CoefficientSubfield`: the image `l` of the coefficient field of the slice of a Weierstrass divisor `W` is a finitely generated subfield of `L^h` over which `W` is transcendental, with `l(W)^h = L^h`, `trdeg l + 1 = trdeg L` and approximations of the elements of index zero.
* `Singularity.Flows.Terminal.ConvergentFamily`: item T4: for an approximate additive flow on a function field over a perfect field, a generic radius `ρ > Λ` and a finitely generated algebra whose localization at its elements of index zero is a convergent stable family at `ρ` with bounded dual derivations and fraction field `K`, containing a given finite set of elements of index zero.
* `Singularity.Flows.Terminal.DefectBound`: when the double flow is a translated flow whose translation is small at a radius `ρ`, the Hasse bound gives the bound `|θ_m θ_l g - C(m + l, l) θ_{m + l} g| ρ^{m + l} ≤ c^2 ξ ‖θ g‖_ρ` on the defect of additivity.
* `Singularity.Flows.Terminal.DoubleFlow`: the double flow `θ^{(t)} ∘ θ^{(s)}` as the flow at `s + t` followed by a translation of a `p`-basis, so that the defect of additivity is a coefficient of the difference of two translated flows.
* `Singularity.Flows.Terminal.DualDerivations`: bounded dual derivations of a subalgebra at a radius, the bound `|θ_m(∂_i g)| ρ^m |τ_i| ≤ κ^{2n + 2} ‖θ g‖_ρ` slightly above the radius of an approximate additive flow, and index zero near the radius.
* `Singularity.Flows.Terminal.Bridge`: a function field `L` in `Ω` over a perfect field, with positive corank and bounded derivations, satisfies the hypotheses of Statement F, which then gives an approximate additive flow of `L` over `k`.
* `Singularity.Flows.Terminal.Overconvergent`: every approximate additive flow over a perfect field is overconvergent, with a finitely generated subalgebra of `K` with fraction field `K` that is stable under the coefficients of the flow and on which the double coefficients `θ_m θ_l` are bounded at a radius larger than `Λ`; this answers Question 19.3.5 (`Singularity.questionOverconvergent`).
* `Singularity.Flows.Terminal.HasseBound`: a function field with bounded derivations over a perfect field has, for every `c > 1`, a `c`-near-orthogonal `p`-basis that is a separating transcendence basis, with the Hasse bound on its Taylor map.
* `Singularity.Flows.Terminal.DetBound`: bounds for determinants and adjugates of matrices of power series, the bound on the inverse of a power series close to `1`, and the dominance lemma `|d_m| Λ^m < 1` for the determinant of the Jacobian of an approximate flow.
* `Singularity.Flows.Terminal.Jacobian`: the Jacobian `∂_j θ(τ_i)` of a flow along a `p`-basis, the chain rule `∂ θ(g) = ∑_k θ(∂_k g) ∂ θ(τ_k)` for derivations applied coefficientwise, the factorization of the Jacobian of the double flow, and the Hasse bound `|∂_j a| |τ_j| ≤ c^2 |a|`.
* `Singularity.Flows.Terminal.JacobianInverse`: the normalized Jacobian `τ_i⁻¹ τ_j ∂_j θ(τ_i)` of an approximate additive flow along a near-orthogonal `p`-basis, the bound `|d_m| Λ^m < 1` for its determinant `d`, and, slightly above the radius, the bound `|d⁻¹|_ρ ≤ 1` and the inverse of the Jacobian with `|G_{ij}|_ρ ≤ κ^{2n} |τ_i| / |τ_j|`.
* `Singularity.Flows.Terminal.KaehlerExpansion`: the expansion `dg = ∑_i D_i(g) dτ_i` in `Ω_{A/k}` along dual derivations, from elements killing the torsion classes of the generators, extended by the Leibniz rule and the quotient rule.
* `Singularity.Flows.Terminal.Localization`: the inverse of an element of index zero, and the localization of a subalgebra at its elements of index zero, which keeps the convergence and the `θ`-stability of a stable family.
* `Singularity.Flows.Terminal.Ranks`: a finite set of elements of a function field `L` whose approximations in a subfield `l ⊆ L^h` force `l` to have the rational rank and the residue transcendence degree of `L`.
* `Singularity.Flows.Terminal.SliceDensity`: a subfield `M` of `L^h` whose limits contain a finitely generated `L` with bounded derivations has `L` separable over it, so `l(W)^h = L^h` and `trdeg l + 1 = trdeg L` for the coefficient field `l` of a slice and its variable `W`; approximate division by `W` gives the density.
* `Singularity.Flows.Terminal.SliceResidue`: the slice `W = 0` of a Weierstrass divisor: the quotient seminorm, the maximal ideal of the slice, the valuation of its residue field, the Gauss lemma for the family, and a smaller radius that contracts the ideal of the slice.
* `Singularity.Flows.Terminal.SliceThick`: the residue field of the slice is essentially of finite type and its valuation is thick, by the expansion of a derivation of the slice along the dual derivations; with the coefficient subfield of the slice this gives item T6.
* `Singularity.Flows.Terminal.StableFamily`: the Gauss norm of the family `θ_m` at a radius `ρ`, elements of index zero, convergent stable families, and the choice of a radius outside the divisible hull of the value group.
* `Singularity.Flows.Terminal.TeichmullerSection`: the Teichmueller section along an almost orthogonal `p`-basis: the iterates of the Teichmueller step converge to a ring map into a complete valued field that sends the `p`-basis to the given lifts.
* `Singularity.Flows.Terminal.TranslationExpansion`: the expansion `Φ_ε(τ_j) = θ(τ_j)(s + t) + ∑_k J_{jk}(s + t) ε_k + Q_j(ε)` of the translated flow to first order, the order contraction of the remainder `Q` and its bound at a radius `ρ`.
* `Singularity.Flows.Terminal.TranslationFixedPoint`: the translation `ε` with `Θ(τ_i) = Φ_ε(τ_i)` as the fixed point of `ε ↦ G(δ - Q(ε))`, bounded by `κ^{2n} c₁ |τ_i|`, and the defect bound `κ^{2n+2} c₁ ‖θ g‖_ρ` of the flow at every radius slightly above `Λ`.
* `Singularity.Flows.Terminal.Weierstrass`: a convergent stable family in characteristic `p` has a Weierstrass divisor, whose dominant index is a power of `p`.
-/
