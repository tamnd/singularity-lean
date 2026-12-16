/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Transport

/-!
# The twist of a Taylor series moves it by at most the distance to `η(K)`

This file proves Lemma SB of step 5 of item F41 of the plan for Statement F (issue #1434,
Section 19.3, subsection "The descent on levels"): for every generic frame setting `G`, every
isometry `h` of `P` fixing `η(K)` and every pair `(τ, σ)` induced by `h`, the twist
`Θ(F) = σ(h(F))` moves the Taylor series `T(κ)` of `κ ∈ K'` by at most `|κ - η(g)|` for every
`g ∈ K`. This is the bound of the descent at a level: in the instance of the plan with `p = 2`,
`j = 1`, `κ = ρ² u` and `|κ - η(g₁)| = d`, it says that `h(u) - u` and every coefficient of
`σ(Z) - Z` are at most `d / R`.

## Proof

Substituting the base series takes `Θ(T(κ)) - T(κ)` to `H(T_A(κ)) - T_A(κ)`, with `T_A` the
Taylor map of the ring of the curve and `H(F) = τ(h(F))`
(`Singularity.Arc.GenericFrameSetting.subst_map_taylor_K'`). Since `H` is a ring map that fixes
`T_A(η(g))`, this is `H(F) - F` with `F = T_A(κ - η(g))`. Substituting the base series keeps sup
norms, `H` keeps sup norms, and `F` has sup norm at most `|κ - η(g)|`, so the ultrametric
inequality ends the proof. It uses neither the orthonormality nor the best approximations of `G`.

## Main results

* `Singularity.Arc.GenericFrameSetting.unitNorm_subst_map_taylorK'_sub_le`: Lemma SB, the sup norm
  of `Θ(T(κ)) - T(κ)` is at most `|κ - η(g)|`.
* `Singularity.Arc.GenericFrameSetting.valuation_coeff_subst_map_taylorK'_sub_le`: every
  coefficient of `Θ(T(κ)) - T(κ)` is at most `|κ - η(g)|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Arc

open Polydisc Hull Model

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} {G : GenericFrameSetting S}
  {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
  {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P}

/-- **Lemma SB.** For an isometry `h` of `P` fixing `η(K)` and a pair `(τ, σ)` induced by `h`,
the twist `σ(h(T(κ)))` of the Taylor series of `κ ∈ K'` differs from `T(κ)` by a bounded series
of sup norm at most `|κ - η(g)|`, for every `g ∈ K`. -/
theorem unitNorm_subst_map_taylorK'_sub_le
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (hh : IsIsometryFixing S.w (Set.range S.η) h) (κ : S.K') (g : K) :
    IsUnitBounded S.w (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ)) -
        S.taylorK' κ) ∧
      unitNorm S.w (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ)) -
        S.taylorK' κ) ≤ ((S.w ((κ : S.P) - S.η g) : ℝ≥0) : ℝ) := by
  have hX : IsUnitBounded S.w (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ)) -
      S.taylorK' κ) :=
    (unitNorm_subst_map_of_isUnitPolydiscAutomorphism hτσ.2.2.1 hτσ.2.2.2.1 (h : S.P →+* S.P)
      hh.1 (S.isUnitBounded_taylorK' κ)).1.sub (S.isUnitBounded_taylorK' κ)
  refine ⟨hX, ?_⟩
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτσ.2.1
  let H : MvPowerSeries (Fin G.n) S.P →+* MvPowerSeries (Fin G.n) S.P :=
    (substAlgHom hτs).toRingHom.comp (MvPowerSeries.map (h : S.P →+* S.P))
  have hH : ∀ F, H F = subst τ (MvPowerSeries.map (h : S.P →+* S.P) F) := fun F =>
    substAlgHom_apply hτs _
  let a : S.A := ⟨κ, S.mem_A_of_mem_K' κ.2⟩
  let e : S.A := ⟨S.η g, S.mem_A g⟩
  have hsplit : subst G.base (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ)) -
      S.taylorK' κ) = H (G.taylor (a - e)) - G.taylor (a - e) := by
    have h1 : subst G.base (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ)) -
        S.taylorK' κ) = H (G.taylor a) - G.taylor a := by
      rw [subst_sub hb, ← subst_map_taylor_K' hτσ, ← G.taylor_K', hH]
    have h2 : H (G.taylor e) = G.taylor e := (hH _).trans (hτσ.2.2.2.2.1 g)
    rw [h1, map_sub G.taylor, map_sub H, h2]
    abel
  have hF := G.isUnitBounded_taylor (a - e)
  have hF2 : unitNorm S.w (G.taylor (a - e)) ≤ ((S.w ((κ : S.P) - S.η g) : ℝ≥0) : ℝ) := hF.2
  have hHF := unitNorm_subst_map_of_isUnitPolydiscAutomorphism hτσ.1 hτσ.2.1 (h : S.P →+* S.P)
    hh.1 hF.1
  rw [← G.unitNorm_subst_base _ hX, hsplit, hH]
  refine unitNorm_le_of_forall (NNReal.coe_nonneg _) fun t => ?_
  rw [map_sub]
  refine (NNReal.coe_le_coe.2 (S.w.map_sub _ _)).trans ?_
  rw [NNReal.coe_max]
  exact max_le ((hHF.1.coeff_le t).trans (hHF.2.le.trans hF2)) ((hF.1.coeff_le t).trans hF2)

/-- **Lemma SB, coefficientwise.** Every coefficient of `σ(h(T(κ))) - T(κ)` has absolute value
at most `|κ - η(g)|`, for every `g ∈ K`. The bound is stated in `ℝ≥0`. -/
theorem valuation_coeff_subst_map_taylorK'_sub_le
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (hh : IsIsometryFixing S.w (Set.range S.η) h) (κ : S.K') (g : K) (I : Fin S.j →₀ ℕ) :
    S.w (coeff I (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ)) -
      S.taylorK' κ)) ≤ S.w ((κ : S.P) - S.η g) := by
  have hSB := unitNorm_subst_map_taylorK'_sub_le hτσ hh κ g
  exact NNReal.coe_le_coe.1 ((hSB.1.coeff_le I).trans hSB.2)

end GenericFrameSetting

end Arc

end Singularity
