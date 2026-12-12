/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPOperator

/-!
# Series fixed by an automorphism of order `p` in Artin-Schreier coordinates

This file is step Q4 (first part) of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, and let `V` be integral coordinates vanishing at the origin with `τ* V a₀ = V a₀ + π` and `τ* V b = V b` for `b ≠ a₀`, as given by `Singularity.Polydisc.exists_coords_of_orderP`. The Artin-Schreier family `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise is fixed by `τ`, and so is every series `g(W)` with `g` bounded.

## Main results

* `Singularity.Polydisc.comp_eq_subst`: the composition `f ∘ W` by `valuedSum` agrees with the formal substitution when the `W m` have constant terms `0`.
* `Singularity.Polydisc.comp_subst_of_comp_eq`: if `τ` fixes every `W m`, it fixes `g(W)` for bounded `g`.
* `Singularity.Polydisc.comp_subst_artinSchreierSubst`: `τ` fixes the Artin-Schreier family `W`.

## Proof

When the `W m` have constant terms `0`, the coefficient of `X^u` in `W^v` vanishes for `|v| > |u|`, so the family defining a coefficient of `f ∘ W` has finite support and its sum is the finite sum of the formal substitution. Then `(g ∘ W) ∘ τ = g ∘ (W ∘ τ) = g ∘ W` by associativity of composition. In characteristic `p`, `τ* (V a₀^p - π^(p-1) V a₀) = (V a₀ + π)^p - π^(p-1) (V a₀ + π) = V a₀^p - π^(p-1) V a₀`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The composition `f ∘ W`, whose coefficients are sums `valuedSum` over the exponents `v`, is
the formal substitution `f(W)` when the `W m` have constant terms `0`: the coefficient of `X^u`
in `W^v` vanishes for `|v| > |u|`, so each of these families has finite support. -/
theorem comp_eq_subst {W : Fin j → MvPowerSeries (Fin j) P}
    (hW0 : ∀ m, constantCoeff (W m) = 0) (g : MvPowerSeries (Fin j) P) :
    comp w W g = subst W g := by
  classical
  ext u
  set F := (Finsupp.finite_of_degree_le (σ := Fin j) u.degree).toFinset
  have hF : ∀ v, v ∉ F → u.degree < v.degree := fun v hv => by
    simpa [F] using hv
  have hfin : ∀ v ∉ F, coeff v g * coeff u (v.prod fun i e => W i ^ e) = 0 := fun v hv => by
    rw [coeff_finsuppProd_eq_zero hW0 _ _ (hF v hv), mul_zero]
  change valuedSum w _ = _
  rw [(hasValuedSum_of_support_subset (w := w) F hfin).valuedSum_eq,
    coeff_subst (hasSubst_of_constantCoeff_zero hW0), finsum_eq_sum_of_support_subset _ ?_]
  · exact Finset.sum_congr rfl fun v _ => (smul_eq_mul _ _).symm
  · intro v hv
    by_contra hvF
    apply hv
    show coeff v g • coeff u (v.prod fun i e => W i ^ e) = 0
    rw [coeff_finsuppProd_eq_zero hW0 _ _ (hF v hvF), smul_zero]

/-- If a unit polydisc automorphism `τ` fixes every series of an integral family `W` with
constant terms `0`, then it fixes `g(W)` for every bounded series `g`. -/
theorem comp_subst_of_comp_eq (hsc : IsSphericallyComplete w) {τ W : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) (hW : ∀ m, HasIntegralCoeffs w (W m))
    (hW0 : ∀ m, constantCoeff (W m) = 0) (hWτ : ∀ m, comp w τ (W m) = W m)
    {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    comp w τ (subst W g) = subst W g := by
  have hW0' : ∀ m, w (constantCoeff (W m)) < 1 := fun m => by
    rw [hW0 m, map_zero]
    exact zero_lt_one
  rw [← comp_eq_subst hW0, ← comp_compFamily hsc hτ.1 hτ.2.1 hW hW0' hg,
    show compFamily w τ W = W from funext hWτ]

/-- In characteristic `p`, for integral coordinates `V` with constant terms `0`,
`τ* V a₀ = V a₀ + π` and `τ* V b = V b` for `b ≠ a₀`, the automorphism `τ` fixes the
Artin-Schreier family `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise. -/
theorem comp_subst_artinSchreierSubst {p : ℕ} [Fact p.Prime] [CharP P p]
    (hsc : IsSphericallyComplete w) {τ V : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) (hV : ∀ m, HasIntegralCoeffs w (V m))
    (hV0 : ∀ m, constantCoeff (V m) = 0) {a₀ : Fin j} {π : P}
    (hVa : comp w τ (V a₀) = V a₀ + C π) (hVb : ∀ b, b ≠ a₀ → comp w τ (V b) = V b)
    (m : Fin j) :
    comp w τ (subst V (artinSchreierSubst p a₀ π m)) = subst V (artinSchreierSubst p a₀ π m) := by
  have hVs := hasSubst_of_constantCoeff_zero hV0
  by_cases hm : m = a₀
  · rw [hm]
    simp only [artinSchreierSubst, ↓reduceIte]
    rw [subst_sub hVs, subst_pow hVs, subst_mul hVs, subst_C, subst_X hVs]
    have hpow := comp_prod hsc hτ.1 hτ.2.1 (Finset.range p) fun _ _ => hV a₀
    simp only [Finset.prod_const, Finset.card_range] at hpow
    have : CharP (MvPowerSeries (Fin j) P) p := charP_of_injective_algebraMap' P p
    rw [comp_sub hsc hτ.1 hτ.2.1 ((hV a₀).pow p).isUnitBounded
        (IsGaussBounded.C_mul (hV a₀).isUnitBounded _),
      comp_C_mul hsc hτ.1 hτ.2.1 (hV a₀).isUnitBounded, hpow, hVa, add_pow_char, ← map_pow,
      mul_add, ← map_mul, pow_sub_one_mul (Fact.out : p.Prime).ne_zero]
    ring
  · simp only [artinSchreierSubst, hm, ↓reduceIte]
    rw [subst_X hVs]
    exact hVb m hm

end Polydisc

end Singularity
