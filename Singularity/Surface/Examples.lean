/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.WhitneyUmbrella
import Singularity.Surface.Examples.AnBlowupChart
import Singularity.Surface.Examples.InseparableBlowup
import Singularity.Surface.Examples.QuarticNormalization
import Singularity.Surface.Examples.POneTransitionDegree
import Singularity.Surface.Examples.AChainChart
import Singularity.Surface.Examples.DFourBlowup
import Singularity.Surface.Examples.ESixBlowup
import Singularity.Surface.Examples.EEightChart
import Singularity.Surface.Examples.CubicConeBlowup
import Singularity.Surface.Examples.CuspPairBlowup
import Singularity.Surface.Examples.DFourOneIdeal
import Singularity.Surface.Examples.DFourOneIdealBlowup
import Singularity.Surface.Examples.DFourOneIrreducible
import Singularity.Surface.Examples.DFourOneLink
import Singularity.Surface.Examples.DFourOneLinkCentre
import Singularity.Surface.Examples.DFourOneLinkTopology
import Singularity.Surface.Examples.DFourOneOrders
import Singularity.Surface.Examples.DFourOneDivisorial
import Singularity.Surface.Examples.DFourOneIdealCharts
import Singularity.Surface.Examples.DFourOneIdealRegular
import Singularity.Surface.Examples.DFourOneIdealLocal
import Singularity.Surface.Examples.DFourOneIdealComponents
import Singularity.Surface.Examples.DFourOneIdealFCharts
import Singularity.Surface.Examples.DFourOneIdealECharts
import Singularity.Surface.Examples.DFourOneIdealEComponent
import Singularity.Surface.Examples.DFourOneIdealERegular
import Singularity.Surface.Examples.DFourOneIdealFComponent
import Singularity.Surface.Examples.DFourOneIdealInvertible
import Singularity.Surface.Examples.DFourOneIdealOrder
import Singularity.Surface.Examples.DFourOneIdealDivisor
import Singularity.Surface.Examples.DFourOneIdealDualGraph
import Singularity.Surface.Examples.DFourOneIdealSnc
import Singularity.Surface.Examples.DFourOneIdealSncCover
import Singularity.Surface.Examples.DFourOneIdealResolution
import Singularity.Surface.Examples.DFourOneIdealRegularLocus
import Singularity.Surface.Examples.DFourOneIdealLogRegular
import Singularity.Surface.Examples.DFourOneLinkLogRegular
import Singularity.Surface.Examples.DFourOneLinkNotOpen
import Singularity.Surface.Examples.DFourOneLinkValidLocus

/-!
# The worked examples of surfaces

This module collects the worked examples of Volume 4, Chapters 1 to 3 of the handbook (Sections 1.2, 2.3 and 3.1). They are the blowups of the ADE singularities and of other surfaces, and the embedded resolution of a plane curve. Most files prove the algebraic steps of an example: the equations of the charts, the singular points of the charts, and the regularity of the charts.

## Files

* `Singularity.Surface.Examples.WhitneyUmbrella`: the Whitney umbrella `x^2 = y^2 z`, its normalization (Example 1.2.7, part 2) and its blowup (Example 3.1.6, parts 2 and 3).
* `Singularity.Surface.Examples.AnBlowupChart`: the three charts of the blowup of `xy = z^n` at the origin (Proposition 2.3.2, part 2).
* `Singularity.Surface.Examples.InseparableBlowup`: the blowup of `z^p = x^(p+1) + y^(p+1)` in characteristic `p` and its `p + 1` singular points (Example 2.3.5).
* `Singularity.Surface.Examples.QuarticNormalization`: the blowup of `z^2 = x^4 + y^4`, which is not normal, and its regular normalization (Example 2.3.6).
* `Singularity.Surface.Examples.POneTransitionDegree`: the degree of a line bundle on `P^1` by transition functions, sums and principal divisors (Lemma 2.3.9, parts 1 and 3).
* `Singularity.Surface.Examples.AChainChart`: the charts of the resolution of the singularity `A_{m-1}` (Proposition 2.3.10, part 1).
* `Singularity.Surface.Examples.DFourBlowup`: the blowup of the singularity `D_4` (Example 2.3.11, parts 1 and 2).
* `Singularity.Surface.Examples.ESixBlowup`: the blowup of the singularity `E_6` (Example 2.3.12, part 2).
* `Singularity.Surface.Examples.EEightChart`: the blowup of `z^2 + x^3 + y^5` in characteristic `2`, `3` and `5` (Example 2.3.13, part 2).
* `Singularity.Surface.Examples.CubicConeBlowup`: the cone over a plane cubic (Example 2.3.14) and the blowup of a point of a curve (Lemma 3.1.7).
* `Singularity.Surface.Examples.CuspPairBlowup`: the embedded resolution of the two cusps `y^2 = x^3` and `y^2 = x^5` (Example 3.1.10, parts 1, 2 and 4).
* `Singularity.Surface.Examples.DFourOneIdeal`: one blowup resolves `z^2 + x^3 + y^3` in characteristic `2`, the algebraic steps (Volume 10, Example 2.5.1 and Proposition 2.5.2).
* `Singularity.Surface.Examples.DFourOneIdealBlowup`: the ideal sheaf `I_Q` on `X_1 = Bl_𝔪 X` with `J 𝒪_{X_1} = (𝔪 𝒪_{X_1})^3 I_Q`, and `Bl_{𝔪 J} X ≅ Bl_{I_Q} X_1` (Volume 10, Proposition 2.5.2).
* `Singularity.Surface.Examples.DFourOneIrreducible`: `z^2 + x^3 + y^3` is irreducible in characteristic `2`, so `X` is integral (Volume 10, Example 2.5.1, Step 1).
* `Singularity.Surface.Examples.DFourOneLink`: the inequalities on the link of `z^2 + x^3 + y^3` in characteristic `2`, the sets `U_j` and `C`, and the centres on chart 1 (Volume 10, Example 2.5.1, Steps 3 and 4).
* `Singularity.Surface.Examples.DFourOneLinkCentre`: the blowup `X_1` of `X = Spec k[x, y, z]/(z^2 + x^3 + y^3)` along `(x, y, z)` in characteristic `2` as a model of `(X, π)`, the points `q_j = (x, y_1 + ω^j, z_1)` of the chart of `x`, and `red_{X_1}(w) = q_j` exactly for `w ∈ U_j` (Volume 10, Example 2.5.1, Step 4).
* `Singularity.Surface.Examples.DFourOneLinkTopology`: the sets `U_j` and `C` in the link `L(X, π)` of the scheme `X = Spec k[x, y, z]/(z^2 + x^3 + y^3)` in characteristic `2`, `U_j` open, `C` closed and equal to `{|z| = e^{-3/2}}`, and the divisorial points of `E_red` and `F_j` as points of `C` and `U_j` (Volume 10, Example 2.5.1, Steps 3 and 6).
* `Singularity.Surface.Examples.DFourOneOrders`: the orders along `E_red` and `F_j` for `z^2 + x^3 + y^3` in characteristic `2`, as values of a seminorm, and the divisorial points of `E_red` in `C` and of `F_j` in `U_j` (Volume 10, Example 2.5.1, Steps 2, 3 and 6).
* `Singularity.Surface.Examples.DFourOneDivisorial`: the valuations `ord_{E_red}` and `ord_{F_j}` for `z^2 + x^3 + y^3` in characteristic `2`, built as pullbacks of the order of a power series, with the values of `x`, `y`, `z` and the linear forms `y + ω^j x` (Volume 10, Example 2.5.1, Steps 2, 3 and 6).
* `Singularity.Surface.Examples.DFourOneIdealCharts`: the charts of the blowup of `X_1` along `I_Q` are regular rings in characteristic `2` (Volume 10, Proposition 2.5.2).
* `Singularity.Surface.Examples.DFourOneIdealRegular`: the blowup `W` of `X` along `𝔪 J` is regular in characteristic `2` (Volume 10, Proposition 2.5.2(b)).
* `Singularity.Surface.Examples.DFourOneIdealLocal`: the open charts of the blowup `W` of `X` along `𝔪 J` by explicit rings over `X`, and the stalks of an ideal sheaf pulled back from `X` in such a chart (Volume 10, Proposition 2.5.2).
* `Singularity.Surface.Examples.DFourOneIdealComponents`: the generic points `η_Ẽ` and `η_{F_i}` of the components of the boundary of `W`, which are generic points of prime divisors and none of which specializes to another, the support of `𝔪 O_W` as the union of their closures, and the intersections `Ẽ ∩ F_i ≠ ∅` and `F_i ∩ F_j = ∅` (Volume 10, Proposition 2.5.2(c),(d)).
* `Singularity.Surface.Examples.DFourOneIdealFCharts`: the charts `s` and `x` of `W` agree as morphisms on the open set `R ≠ 0`, and the lines of `F_j` on the two charts, parametrized by `t` and by `s`, agree on `Spec k[t, t⁻¹]` through `t` and `s ↦ t⁻¹` (Volume 10, Proposition 2.5.2(c)).
* `Singularity.Surface.Examples.DFourOneIdealECharts`: the two charts `s` of `W`, in the orientations `(x, y)` and `(y, x)`, agree as morphisms on the open set `Y ≠ 0`, and the lines `R = 0` of `Ẽ` on the two charts, parametrized by `t` and by `u`, agree on `Spec k[t, t⁻¹]` through `t` and `u ↦ t⁻¹` (Volume 10, Proposition 2.5.2(c)).
* `Singularity.Surface.Examples.DFourOneIdealEComponent`: the lines `R = 0` of the two charts `s` glue to a morphism `ℙ¹_k ⟶ W` whose image lies in the closure of `η_Ẽ`, the two lines are preimmersions over `Spec k`, and they meet away from `u = 0`, since the point `Y' = 0` of one chart is not on the other (Volume 10, Proposition 2.5.2(c)).
* `Singularity.Surface.Examples.DFourOneIdealERegular`: the morphism `eLift : ℙ¹_k ⟶ W` is a closed immersion onto the closure of `η_Ẽ`, its kernel is the ideal sheaf of the reduced curve `Ẽ`, so `Ẽ ≅ ℙ¹_k` and `Ẽ` is regular (Volume 10, Proposition 2.5.2(c)).
* `Singularity.Surface.Examples.DFourOneIdealFComponent`: the lines of `F_j` on the charts `s` and `x` glue to a closed immersion `fLift : ℙ¹_k ⟶ W` onto the closure of `η_{F_j}`, its kernel is the ideal sheaf of `F_j`, so `F_j ≅ ℙ¹_k` and `F_j` is regular (Volume 10, Proposition 2.5.2(c)).
* `Singularity.Surface.Examples.DFourOneIdealInvertible`: the ideal sheaf `𝔪 𝒪_W` on the blowup `W` of `X` along `𝔪 J` is invertible (Volume 10, Proposition 2.5.2(d)).
* `Singularity.Surface.Examples.DFourOneIdealOrder`: the orders of `𝔪 𝒪_W` along `Ẽ` and `F_i` are `2` and `1` (Volume 10, Proposition 2.5.2(d)).
* `Singularity.Surface.Examples.DFourOneIdealDivisor`: `𝔪 𝒪_W` is the invertible ideal of the divisor `2 Ẽ + F_0 + F_1 + F_2` (Volume 10, Proposition 2.5.2(d)).
* `Singularity.Surface.Examples.DFourOneIdealDualGraph`: the components of the boundary of `W` are `Ẽ`, `F_0`, `F_1`, `F_2`, and its dual graph is the star with center `Ẽ` (Volume 10, Proposition 2.5.2).
* `Singularity.Surface.Examples.DFourOneIdealSnc`: the boundary of a regular `W` is snc at the points of the charts `Spec k[Y, R]` (Volume 10, Proposition 2.5.2(c)).
* `Singularity.Surface.Examples.DFourOneIdealSncCover`: the reduced boundary `Ẽ + F_0 + F_1 + F_2` of `W` is an snc divisor (Volume 10, Proposition 2.5.2(c)).
* `Singularity.Surface.Examples.DFourOneIdealResolution`: one blowup along `𝔪 J` is a strong resolution of `z^2 + x^3 + y^3 = 0` in characteristic 2, with all claims of Proposition 2.5.2 together (Volume 10, Proposition 2.5.2).
* `Singularity.Surface.Examples.DFourOneIdealRegularLocus`: the blowup of `z^2 + x^3 + y^3 = 0` at the origin is regular exactly away from the three points `q_j` in characteristic 2 (Volume 10, Example 2.5.1, Step 2).
* `Singularity.Surface.Examples.DFourOneIdealLogRegular`: the blowup of `z^2 + x^3 + y^3 = 0` at the origin is log regular for `𝔪` away from the three points `q_j` in characteristic 2 (Volume 10, Example 2.5.1, Step 5).
* `Singularity.Surface.Examples.DFourOneLinkLogRegular`: the blowup of `z^2 + x^3 + y^3 = 0` at the origin is log regular for `𝔪` at the centre of every point of the closed set `C` of the link in characteristic 2 (Volume 10, Example 2.5.1, Step 5).
* `Singularity.Surface.Examples.DFourOneLinkNotOpen`: the closed set `C` of the link of `z^2 + x^3 + y^3 = 0` in characteristic 2 is not open, through a continuous path of points of `U_0` that tends to a point of `C` (Volume 10, Example 2.5.1, Remark 2.5.3).
* `Singularity.Surface.Examples.DFourOneLinkValidLocus`: the valid locus of `𝔪` in the link of `z^2 + x^3 + y^3 = 0` in characteristic 2, the set of points at whose centre on the first blowup `(X_1, 𝔪 𝒪_{X_1})` is log regular, is exactly the closed set `C`, and it is not open, since the local ring at each point `q_j` is not log regular for `(x)` (Volume 10, Example 2.5.1, Remark 2.5.3).
-/
