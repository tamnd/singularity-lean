/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlatPinVisible
import Singularity.Charts.Proof.TightAxisRing

/-!
# Tight axes: the visible clause of a conclusion

Let `Y` be a configuration with axis data, `S` a conclusion of `Y` with new variables `u`, Gauss
over `K(a)` of positive radii, and `α_l` a formal flow of `Y` of radius `r_l`, with variable
`v = T_{var l}`, so that `|v| = r_l`. The extension `α'_l` of `S` agrees with `α_l` on `K` and
fixes `u`. Suppose the chart `C` of `S` is regular local and some monomial `w ∈ K` of `C` witnesses
tightness of `α_l` at `r_l`. Then some `e ≥ 1` has `|v^e coeff_e α'_l(f)| = 1` for some `f ∈ R`,
or `|v^e coeff_e α'_l(z_i) / z_i| = 1` for some `i`: the visible clause of a solution at a tight
axis.

The extension `α'_l` has constant coefficient the identity, since `α_l` has, and it is
norm-nonincreasing at `r_l`, since `α_l` is and `u` is Gauss over `K`. A witness in `K` for `α_l`
is a witness for `α'_l`, as the two agree on `K`. A monomial witness of a regular local chart then
gives the clause (`Charts.visible_of_isMonomial_isTightWitness`).

## Main results

* `Charts.Configuration.AxisData.visible_tight`: the visible clause at a tight axis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Configuration.AxisData

variable {Y : Configuration k κ} (hax : Y.AxisData) {S : Y.Conclusion} (l : Fin Y.m)

/-- **The visible clause at a tight axis.** Let `u` be Gauss over `K(a)` of positive radii and
`α'_l` agree with `α_l` on `K` and fix `u`. If the chart `C` of `K(u)` is regular local and a
monomial `w ∈ K` of `C` witnesses tightness of `α_l` at its radius, then at `v = T_{var l}` some
`e ≥ 1` has `|v^e coeff_e α'_l(f)| = 1` for some `f ∈ R`, or `|v^e coeff_e α'_l(z_i) / z_i| = 1`
for some `i`. -/
theorem visible_tight
    (hgauss : IsGaussTuple (adjoinTuple Y.field Y.a) S.u S.c) (hc : ∀ b, 0 < S.c b)
    (hext : ∀ f ∈ Y.field, ∀ e,
      seriesCoeff S.field (S.α' l) e f = seriesCoeff Y.field (Y.α l).toAlgHom e f)
    (hfix : ∀ b, S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b)))
    (hC : IsRegularLocalChart S.field S.C)
    {w : Ω} (hwY : w ∈ Y.field) (hwm : IsMonomial S.C w)
    (hw : IsTightWitness Y.field (Y.α l).toAlgHom (Y.α l).radius w) :
    ∃ e, 1 ≤ e ∧
      ((∃ f ∈ S.C.ring, absVal (Y.T (hax.var l) ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
        ∃ i, absVal (Y.T (hax.var l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) /
          S.C.z i) = 1) := by
  have hu : IsGaussTuple Y.field S.u S.c := hgauss.mono (le_adjoinTuple _ _)
  have hα0 := (Y.α l).constantCoeff_eq
  have hβ0 := constantCoeff_of_extension (hu.algebraicIndependent hc) hα0 hext hfix
  have hn := IsNormNonincreasingAt.adjoinTuple hu hα0 hext hfix (Y.α l).isNormNonincreasingAt_radius
  exact visible_of_isMonomial_isTightWitness hC hC.z_ne_zero hβ0 hn hwm (hw.adjoinTuple hext hwY)
    (hax.var_norm l)

end Configuration.AxisData

end

end Singularity.Charts
