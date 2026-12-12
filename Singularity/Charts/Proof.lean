/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AdditivePolynomial
import Singularity.Charts.Proof.Bridges
import Singularity.Charts.Proof.Configuration
import Singularity.Charts.Proof.CorankStep
import Singularity.Charts.Proof.Push
import Singularity.Charts.Proof.CorankZeroStable
import Singularity.Charts.Proof.FlowFamily
import Singularity.Charts.Proof.FlowFamilyLaw
import Singularity.Charts.Proof.FormalFlow
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.HenselRoots
import Singularity.Charts.Proof.RadiusProperties
import Singularity.Charts.Proof.Visibility
import Singularity.Charts.Proof.RescaledIntegral
import Singularity.Charts.Proof.CorankZeroCase
import Singularity.Charts.Proof.RescaledBaseCase
import Singularity.Charts.Proof.DatumPolynomialModel
import Singularity.Charts.Proof.NearLiftBound
import Singularity.Charts.Proof.NearLiftPoint
import Singularity.Charts.Proof.NearLiftNewton
import Singularity.Charts.Proof.NearLift
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.LMField
import Singularity.Charts.Proof.CorankZeroTight
import Singularity.Charts.Proof.PolynomialPush
import Singularity.Charts.Proof.LogJacBound
import Singularity.Charts.Proof.PolynomialReduction
import Singularity.Charts.Proof.TranslationPoint
import Singularity.Charts.Proof.ConclusionCorank
import Singularity.Charts.Proof.HenselWindow
import Singularity.Charts.Proof.TwistBounds
import Singularity.Charts.Proof.TypeCriterion
import Singularity.Charts.Proof.PolydiscAut
import Singularity.Charts.Proof.RationalGauss
import Singularity.Charts.Proof.TwistExtend
import Singularity.Charts.Proof.FibredShift
import Singularity.Charts.Proof.RadiusPositive
import Singularity.Charts.Proof.BallLifting
import Singularity.Charts.Proof.TypeCriterionHensel
import Singularity.Charts.Proof.FarDistance
import Singularity.Charts.Proof.TinyRadiusPrep
import Singularity.Charts.Proof.TinyRadius
import Singularity.Charts.Proof.SolutionRefine
import Singularity.Charts.Proof.StableGenerators
import Singularity.Charts.Proof.ChartExchange
import Singularity.Charts.Proof.ChartExchangeChart
import Singularity.Charts.Proof.PushHenselization
import Singularity.Charts.Proof.ResidueExchange
import Singularity.Charts.Proof.StableTorus
import Singularity.Charts.Proof.TorusRefine
import Singularity.Charts.Proof.TorusFloor
import Singularity.Charts.Proof.TorusFloorRefine
import Singularity.Charts.Proof.ChartExchangeResidue
import Singularity.Charts.Proof.GroupLawNear
import Singularity.Charts.Proof.RadiusWindow
import Singularity.Charts.Proof.CorankTrdegOne
import Singularity.Charts.Proof.LevelStable

/-!
# The proof of Statement C

The files of `Singularity/Charts/Proof/` prove Statement C of Chapter 21 of Volume 10 by induction on the corank.

* `Singularity.Charts.Proof.AdditivePolynomial`: additive polynomials in characteristic `p`. The root set of a separable `p`-polynomial is a finite subgroup, each finite subgroup `W` is the root set of exactly one monic separable `p`-polynomial `P_W`, such polynomials are surjective over an algebraically closed field, and the absolute values of `P_W` and of the roots.
* `Singularity.Charts.Proof.Bridges`: equivalent forms of the definitions of fullness, group laws and the ring `H(C, a)` of a chart.
* `Singularity.Charts.Proof.Configuration`: configurations, the data of Statement C with formal flows in place of coordinate translations, their conclusions and their corank, the reduction of Statement C to configurations, and the strong induction on the corank.
* `Singularity.Charts.Proof.CorankStep`: the corank step `Charts.PushStep` as a named hypothesis, the induction on the corank from it, its split into existence of pushes and descent, and the perfect and F-finite forms of Statement C from positive radii, corank `0` and the step.
* `Singularity.Charts.Proof.Push`: the push of move 3 (`K₀' = Q(K₀) ⊆ K(u)`) and the Hensel push (`Q(K₀) ⊆ K(u)^h`) with hypothesis (H1) for them, the corank of a configuration as `cork(K₀)`, and the corank step `Charts.PushStepK₀` in the form of the book, through Hensel pushes, which gives `Charts.PushStep`.
* `Singularity.Charts.Proof.CorankZeroStable`: the fourth step of the corank `0` case. For a monomial chart with `c = 0`, a Gauss tuple of radius `1` and finitely many isometric automorphisms that fix `k` and preserve the henselization of `L(a)`, a toric refinement of the chart at which all of them are stable.
* `Singularity.Charts.Proof.DatumPolynomialModel`: the configuration of a datum of Statement C has polynomial models (hypothesis (H5'')). A formal flow whose images of the coordinates of a regular local chart are polynomials in `X` over its ring has the polynomial model given by the coordinates and the element `θ` of Lemma 13.3.3(c), and coordinate translations are such flows.
* `Singularity.Charts.Proof.FlowFamily`: formal flows realized on a ball. For `|b| ≤ ρ` with `ρ` at most the cap and below the radius of Definition 18.3.2, the realization `Q_b(f) = Σ_e coeff_e α(f) b^e` is an isometric `k`-algebra map `L → Ω` with `|Q_b(f) - f| ≤ (ρ / radius) |f|`, and in the model, for `b` a Gauss element over `L`, it extends to an isometric automorphism of `Ω` that fixes `k` and `b`.
* `Singularity.Charts.Proof.FlowFamilyLaw`: the group law of realized flows. For `|b'|, |b''| ≤ ρ` on a ball of realization, applying `Q_{b'}` coefficientwise to `Q_{b''}(f)`, or through an isometric automorphism of `Ω` that agrees with `Q_{b'}` on `L` and fixes `b''`, gives `Q_{b'' + b' + c b'' b'}(f)`.
* `Singularity.Charts.Proof.FormalFlow`: formal flows, the class of maps `L → L⟦X⟧` that the induction carries in place of coordinate translations, and their radius.
* `Singularity.Charts.Proof.FormalFlowExtension`: the unique extension of a formal flow of `L` to `L(a)` that fixes an algebraically independent tuple `a`, with the radius of the flow along a Gauss tuple, and the transport of formal flows along isometric isomorphisms.
* `Singularity.Charts.Proof.HenselRoots`: Hensel closed rings contain the roots of absolute value at most `1` of polynomials with a simple root over them, each element of the henselization of a field `F` lies in the Hensel closure of finitely many elements of `F ∩ O`, and the Hensel closure of `F ∩ O` is `F^h ∩ O`.
* `Singularity.Charts.Proof.RadiusProperties`: the radius of a formal flow as a maximum, its invariance under isometric transport, its semicontinuity under transport that keeps finitely many absolute values, and its behaviour under a Gauss extension.
* `Singularity.Charts.Proof.Visibility`: clause (3c) of a solution of Statement C from a witness of tightness in the chart ring of absolute value `1` or among the monomial coordinates, the reduction of an arbitrary witness to one of these for a monomial chart with no non-monomial coordinates, and the passage of tightness to the extension that fixes the new variables.
* `Singularity.Charts.Proof.RescaledIntegral`: clause (3b) by Hensel lifting. A root with a unit derivative of a polynomial whose coefficients have integral rescaled coefficients has integral rescaled coefficients, so clause (3b) holds at a chart generated by such roots over integral elements, and at its toric refinements; Gauss variables and the translated coordinate satisfy the hypotheses.
* `Singularity.Charts.Proof.CorankZeroCase`: the corank `0` case of the induction for Statement C. Given two named open steps, the base integrality of the rescaled coefficients and tightness in corank `0`, every configuration of corank `0` with ground-fixing flows and polynomial models (hypothesis (H5'')) has a conclusion.
* `Singularity.Charts.Proof.RescaledBaseCase`: the base integrality of the corank `0` case, the open step `Charts.RescaledBaseCase`, for every ground field. The rescaled map of a flow with a polynomial model preserves the local ring of the model with the Gauss variables, which is Noetherian, so finitely many rescaled coefficients generate the others, and a toric refinement that contains these finitely many quotients makes the rescaled coefficients of the coordinates and of the new monomials integral.
* `Singularity.Charts.Proof.NearLiftBound`: points of the ring `R` of a regular local chart near the inclusion, `|Q f - f| < 1` on `R`. A bound `δ` on the coordinates gives `|Q f - f| ≤ δ` on `R`, a relative bound gives `|Q f - f| ≤ δ |f|` on the monomials of the chart, and two such points that agree on the coordinates are equal (part (a) of plan item SC-lift).
* `Singularity.Charts.Proof.NearLiftPoint`: the presentation of a regular local chart by a root `θ` of a polynomial `G` over `k` with `|∂_Y G| = 1`, and the point of the chart ring given by a zero of `G` near `(ξ, θ)` (first half of part (b) of plan item SC-lift).
* `Singularity.Charts.Proof.NearLiftNewton`: a point of the ring of a regular local chart near the inclusion, with `|Q ξ_l - ξ_l| ≤ δ |n_l|` and `δ < |J|^2` for the log Jacobian `J` with respect to a dominating regular local chart, extends to the ring of the dominating chart by Newton's method, with a relative bound `η` on its coordinates, `η |J| ≤ δ` (second half of part (b) of plan item SC-lift).
* `Singularity.Charts.Proof.NearLift`: SC-lift. A point `Q` of the ring of a regular local chart `σ` of `L` near the inclusion, with `|Q ξ_l - ξ_l| ≤ δ |n_l|` and `δ < ε^2` for a lower bound `ε` of the log Jacobians of `σ` over dominating adapted monomial charts, extends to `Q' : L →ₐ[k] Ω` with `|Q' f - f| ε ≤ δ |f|` (`exists_lift_of_near`), and with `ε = 1` for a monomial chart with `c = 0` under LM (`exists_lift_of_near_of_c_eq_zero`) (part (c) of plan item SC-lift).
* `Singularity.Charts.Proof.CorankDrop`: the corank drop of Section 21.3, Part 6. A formal flow with a polynomial model whose radius is below its cap and which is not tight at its radius pushes `L`, along a Gauss element of a suitable radius just above the radius of the flow, to a field of smaller corank.
* `Singularity.Charts.Proof.LMField`: the field `K = K₀(T)` of a datum or of a configuration has local monomialization when the allowed automorphisms are isometric, since the torus flows make `T` a Gauss tuple over `K₀` and local monomialization ascends along Gauss extensions.
* `Singularity.Charts.Proof.LogJacBound`: a regular local chart `σ` of a full field with local monomialization has a uniform bound `ε ∈ (0, 1]` with `ε ≤ |logJac(σ, C')|` for monomial charts `C'` that dominate `σ` and have any given finite set among their adapted monomials, since logarithmic Jacobian matrices compose.
* `Singularity.Charts.Proof.TranslationPoint`: the coefficients of a coordinate translation along a coordinate of a regular local chart preserve the ring `R` of the chart (Hensel lifting), and each `b` with `|b| < 1` gives the `k`-algebra map `Q_b : R → Ω`, `Q_b(f) = Σ_e coeff_e α(f) b^e`, which moves `f` by at most `|b|`, moves the coordinates by at most `|b|` times their normalizers, and bounds each term when `b` is a Gauss element.
* `Singularity.Charts.Proof.RadiusPositive`: the translations of data have positive radius (Question 21.3.1 for Statement C). The point `Q_b` of a coordinate translation at a Gauss element of radius `s < ε^2` lifts to the field with `|Q_b f - f| ε ≤ s |f|`, so the Gauss bound makes the translation norm-nonincreasing at `s`. So `Charts.TranslationsHavePositiveRadius` holds for every class of isometric flows.
* `Singularity.Charts.Proof.CorankZeroTight`: tightness in corank `0`. In a configuration of corank `0` with polynomial models, each formal flow has radius equal to its cap or is tight at its radius, by the corank drop, so with the base integrality the corank `0` case holds outright.
* `Singularity.Charts.Proof.PolynomialPush`: the moves keep polynomial models. A polynomial model transports along an embedding and extends to a Gauss extension, so the corank step can be stated for configurations with polynomial models through Hensel pushes, and with the corank `0` case it gives conclusions in every corank.
* `Singularity.Charts.Proof.PolynomialReduction`: the reduction of Statement C to the corank step with polynomial models. The configuration of a datum has polynomial models, so positive radii and conclusions with polynomial models give Statement C, and over a perfect field positive radii and `Charts.PolynomialPushStepK₀` give its perfect form.
* `Singularity.Charts.Proof.ConclusionCorank`: the chart of a conclusion of a configuration has `cork(K)` non-monomial coordinates, so the descent from a push must add `cork(K₀) - cork(K₀')` new ones.
* `Singularity.Charts.Proof.HenselWindow`: formal actions `Θ : L → L⟦Y_1, …, Y_m⟧` with constant term the identity, norm-nonincreasing and polynomial on a subset, and the push `Q_P : L → Ω` at a Gauss tuple `P` when `Θ` is polynomial on a subalgebra `B` that generates `L`, which is evaluation at `P` on `B` with `|x| ≤ |Q_P(x)|`, and Lemma HW' (the Hensel window): for `L ⊆ L₁ ⊆ L^h` with `L₁` finite over `L` there is `κ' > 1` such that for Gauss tuples of radii `c ≤ κ' ρ` the push extends to `Q₁ : L₁ → Ω` with `Q₁(L₁) ⊆ Q_P(L)^h`.
* `Singularity.Charts.Proof.TwistBounds`: bounds for the twists `gΘg⁻¹ = Θ ∘ φ` of a formal action. If `Θ ∘ φ` is norm-nonincreasing at radii `ρ` and the substitution of `φ` is faithful for the Gauss norms at `R` and `ρ`, then `Θ` is norm-nonincreasing at `R` on the elements with polynomial image (Lemma A of item SC-sep). If the coefficients of `Θ` compose along disjoint multi-indices, `Θ` is norm-nonincreasing at `ρ` and axis `a` is strict, the terms `D_e(h) ρ^e` with `e_a ≥ 1` and `e ≠ e_a ε_a`, and the pure terms along `a` of unit degree, are strictly below any bound `B > 0` on the pure terms of `Θ(h)` (Lemma B of item SC-isom-tight).
* `Singularity.Charts.Proof.TypeCriterion`: Criterion R. For `L = F(x)`, a `k`-algebra map `Q : L → Ω` fixing `F` and a ring automorphism `g` with `g(F) ⊆ F` and `g(L) ⊆ L`, `|Q(g f)| = |Q(f)|` on `L` if and only if `|p^g(Q(g x))| = |p(Q(x))|` for every polynomial `p` over `F`, so `v_c ∘ g = v_c` says that the moved point has the valuative type of `Q(x)` over `F` (item SC-R).
* `Singularity.Charts.Proof.PolydiscAut`: automorphisms of the `c`-polydisc, substitutions `φ` over `F` with `φ(0) = 0`, `‖φ_i‖_c ≤ c_i` and a two-sided inverse with the same bound. The Gauss norm of radii `c` is invariant under them, and they carry Gauss tuples of radii `c` to Gauss tuples of radii `c`; scalings by units and permutations of axes of equal radii are examples, and they compose (item SC-pdisc).
* `Singularity.Charts.Proof.RationalGauss`: Gauss points at an algebraic centre. A Gauss tuple of radii `c` translated by a tuple of size at most `c` stays Gauss, `|p(x + P)|` is the Gauss norm of radii `c` of `p(a + Y)` when `|x_i - a_i| ≤ c_i`, and the Gauss norm over `Ω` is multiplicative. A polynomial twist `G` over `F` with `g x = G(x)` keeps the twisted type of `x + P` over `F` when its recentred map `φ(Y) = G(a + Y) - G(a)` is a `c`-polydisc automorphism, and conversely forces `‖φ_i‖_c ≤ c_i` when `a` is algebraic over `F` (Lemma P).
* `Singularity.Charts.Proof.TwistExtend`: extending a generic flow by a twist. For a Gauss tuple `a` of radius `1` over `F`, a generic flow `g` over `(F, a)`, a Gauss tuple `b` of positive radii `c` over `F(a)` and an automorphism `φ` of the `c`-polydisc with coefficients in `F(a)^h`, the map that is `g` on `F(a)^h` and sends `b` to `φ(b)` extends to a generic flow over `(F(b), a)`; Lemma 21.1.7(b) is the case of a scaling (item SC-twistext).
* `Singularity.Charts.Proof.FibredShift`: fibred shifts within the tolerance. If `|s| < |z_0 - φ|` for every `φ` algebraic over `F(z_1, ..., z_e)`, then `|p(z_0 + s, z_{≥1})| = |p(z)|` for every polynomial `p` over `F`, so the shift keeps the type of `z` over `F` (Lemma Fib).
* `Singularity.Charts.Proof.BallLifting`: ball lifting, an isometric automorphism of `Ω` that fixes `M^h` and moves a Gauss tuple over `M` to a Gauss tuple of the same radii over a larger `M'`, and the transport of a conclusion of a configuration along an isometric automorphism that fixes `K(a)^h`.
* `Singularity.Charts.Proof.TypeCriterionHensel`: the formal core of Criterion R inside the henselization (item SC-R-h). If `R` is generated over `A` by `α` and two ring maps `φ, ψ : R → Ω` with `|φ| = |ψ|` on `A` admit elements `a ∈ A` close to `α` for both maps at once, then `|φ| = |ψ|` on `R`. It also proves SC-ext: an isometric `k`-isomorphism `σ : M ≃ M'` of intermediate fields of `Ω` extends to exactly one isometric `k`-isomorphism of their henselizations.
* `Singularity.Charts.Proof.FarDistance`: the Gauss step and Lemma O. If `Y` is a Gauss tuple over a field `M ⊇ F` that contains `ω`, every `φ` algebraic over `F(Y)` is at least as far from `ω` as some `ψ` algebraic over `F`. So for a centre `a` in `M` algebraic over `F` with `|x_i - a_i| ≤ c_i` and a Gauss tuple `P` of radii `c` over `M`, the distance of `x_0` to the elements algebraic over `F(x_{≥1} + P)` is its distance to `F^alg`, attained if and only if it is attained over `F`.
* `Singularity.Charts.Proof.TinyRadiusPrep`: tools for Lemma TR (item C-flat-TR). The units `x` with `w^e coeff_e α(x) / x ∈ R` for every `e` form a group, stability passes to a Gauss chart for a flow that agrees with a stable one on a field containing the chart ring, a tiny radius exists below finitely many bounds and outside the divisible hull of the value group, and clause (3b) holds at the chart built from a Gauss variable of tiny radius.
* `Singularity.Charts.Proof.TinyRadius`: Lemma TR (tiny radius) and Statement C gives Statement C♭ (item C-flat-TR). A solution of C♭ for a datum with its translations removed and `Ψ` enlarged by integral models `d_l` gives a solution for the datum: a Gauss variable `v` of tiny radius, outside the divisible hull of the value group, is added as a coordinate, and a toric refinement puts `v / (d_l b)` in the chart ring. Since (3a) to (3c) are vacuous with no translations, C gives C♭ for flows near the identity and for flows fixing a perfect ground field.
* `Singularity.Charts.Proof.SolutionRefine`: the monomial blow up of Lemma M (item SC15). For a solution of Statement C or of C♭ and finitely many monomials of its chart, a toric refinement of the chart makes the monomials adapted and keeps the solution, with the same new variables, flows and extensions. Stability and clause (3b) pass to a toric refinement, and clause (3c) passes by the ultrametric inequality.
* `Singularity.Charts.Proof.StableGenerators`: Lemma 21.1.7(d) in generator form. An isometric automorphism that fixes `k` and `a` is stable at a chart with affine model `k[S ∪ Θ]` when it and its inverse map `S` into `H(C, a)`, each `θ ∈ Θ` is a Hensel root over `k[S]` whose images are near `H(C, a)`, and the ratios `g(z_j) / z_j` lie in `H(C, a)`; and adapted quotients `g(c / b) ∈ H(C, a)` when `g(c) = b P(σ)` and `g(b) = b Q(σ)` with `σ ∈ H(C, a)` and `P`, `Q` over `R` (item SC-S).
* `Singularity.Charts.Proof.ChartExchange`: the toric part of Lemma V, the value case of the descent step (item SC15). For `N ord u = Σ ν_i ord z′_i` with `gcd(N, ν) = 1` and `ϖ = u^N / z′^ν`, a positive basis `ζ` of `Λ′ + ℤ ord u` as Laurent monomials in `z′` and `u`, with every `z′_i` and `u` a power of `ϖ` times a monomial in `ζ`; the vocabulary of the exchanged chart and the exchange data with `w♮ = w′` when the residue of `ϖ` is separable.
* `Singularity.Charts.Proof.ChartExchangeChart`: the exchanged chart of Lemma V (item SC15). It is the refinement by `ζ` of the chart with model `A[ϖ]`, so it is a monomial chart of `L(u)` for exchange data; `ϖ` is a unit of its ring, `u` is a monomial of it, adapted when `u = ϖ^n ζ^γ` with all `γ_j ≥ 1`, and every adapted monomial of `C` stays adapted. It also has monomial denominators over `A[u]` when `C` has them over `A`, every isometric automorphism stable at `C` that fixes `u` is stable at it, and the integrality clause passes to it.
* `Singularity.Charts.Proof.PushHenselization`: the push keeps the henselization. For a polynomial model of a formal flow, a Gauss element `u` of radius `c < 1` and an embedding `Q` that agrees with the push on the local ring of the model, each `t_i` is a polynomial in `-u / (1 + γ u)` with coefficients in `Q(L)`, and `L(u)` and `Q(L)(u)` have the same henselization, also after adjoining any tuple `a` (item SC-hens).
* `Singularity.Charts.Proof.ResidueExchange`: the residue part of Lemma V in the inseparable case (item SC15). Over a perfect field `k`, an element `λ` algebraic over `k(ρ)` for algebraically independent `ρ` can replace one member of `ρ` so that the new family `w♮` is algebraically independent, `λ` is separable over `k(w♮)` and each element separable over `k(ρ)` stays separable over `k(w♮)`; also the form for a subfield separable over `k(ρ)`.
* `Singularity.Charts.Proof.StableTorus`: stability of twist and torus flows at a chart (item SC-S, Proposition A). An isometric automorphism `h` that fixes a `k`-subalgebra `M` and `a`, with `h(u_i) = u_i (1 + σ_i)` and `h⁻¹(u_i) = u_i (1 + σ'_i)` for `σ, σ'` in `H(C, a)`, is stable at a chart with model `k[S]` when every `s ∈ S` is adapted and every `z_j` is log adapted to `u`; the torus case `σ = a_l e_{i₀}` with `|1 + a_l| = 1` is Proposition A. It also proves (R3) in several variables, the closure facts (F1) to (F4) of the adapted elements, and that stability is closed under composition.
* `Singularity.Charts.Proof.TorusRefine`: the torus flow `θ_u` after the descent step, in conditional form (item SC15). One toric refinement of the chart of a solution puts every ratio `D_n(c) / c(u)` of a finite family of polynomials in the refined ring. Under condition (BL) (`HasTwistBL`), every element of the ring is adapted and every monomial is log adapted, and the torus twist of `u_{i₀}` is stable at a chart whose model and monomial coordinates are generated by monomials of `C` times powers of `u_{i₀}`, in particular at the exchanged chart of Lemma V and at its toric refinements.
* `Singularity.Charts.Proof.TorusFloor`: condition (BL) for one push variable `x` from a floor chart (item SC15). If a ring map `τ : F → F⟦X⟧` fixes `M`, sends `x` to `x + X` and is integral at a chart `C'` after rescaling by `v`, then every coefficient of `c(x (1 + Y))` is `x^e coeff_e τ(c(x))`, and (BL) holds relative to any subring containing the ring of `C'` and `x / v`.
* `Singularity.Charts.Proof.TorusFloorRefine`: the refinement that puts `x / v` in the ring (item SC15). If `v` is a monomial of a monomial chart `C` and `|x / v| ≤ 1`, one toric refinement of the exchanged chart of Lemma V at `x` puts `x / v` in the ring and keeps adapted monomials, monomial denominators, stability and the integrality clause (3b). With the floor lemma, the torus twist of `x` is then stable at the refined chart. The floor `|x / v| ≤ 1` is a hypothesis.
* `Singularity.Charts.Proof.ChartExchangeResidue`: the residue part of Lemma V (item SC15). A monic lift `h` of the minimal polynomial of the residue of `ϖ` over the residue field of `R′` is a residue polynomial of `ϖ`; the residue of `ϖ` is separable over `k(res w′)` when `|h′(ϖ)| = 1`; and over a perfect field the exchange data hold with residue coordinates taken from `w′` and `ϖ`, with no separability hypothesis.
* `Singularity.Charts.Proof.GroupLawNear`: Lemma GL0 (item SC7). In the model, an isometric automorphism `g` of `Ω` with `g(L) = L` and a group law over `(L, a)`, for `a` a Gauss tuple of radius `1` over `L` with `trdeg_k L ≤ ℵ₀`, is near the identity on `L`: `|g(f) - f| ≤ ϑ |f|` for some `ϑ < 1`. With Lemma 20.2.8(b) the group law is equivalent to this nearness.
* `Singularity.Charts.Proof.RadiusWindow`: the radius step of the push window (Section 21.3, Part 4, move 3). If a formal flow is not tight at its radius `r`, every element whose coefficients are bounded at some radius above `r` keeps `|coeff_e α(f)| s^e ≤ |f|` for all `e` and all `s > r` close to `r`, and finitely many elements have a common such `s` below any given bound.
* `Singularity.Charts.Proof.CorankTrdegOne`: Statement C in transcendence degree at most one. A subfield of `Ω` finitely generated over `k` with `trdeg_k ≤ 1` has corank `0` (Proposition 19.2.1 in `Ω`), so the corank step with polynomial models holds with nothing to prove for `n ≤ 1`, and SC21 gives `StableChartPerfectInDim p n` and, over each perfect field, `StableChartOver k n` for `n ≤ 1`.
* `Singularity.Charts.Proof.LevelStable`: Lemma TS of route R1 in pointwise form (item SC-S). If an isometric automorphism `g` that fixes `k` and the `a_i` is stable at the chart `C`, and the displacement `(g(u) - u) / m` lies in `H(C, a)`, then `g` is stable at `C` extended by the non-monomial coordinate `u / m - l`. At a monomial level `m = z^ν`, the displacement is the only hypothesis.
-/
