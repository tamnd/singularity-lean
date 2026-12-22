/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.SupField

/-!
# The residue split of a series in several variables

Fix `q > 0`. Every exponent `M` is `q • (M / q) + (M mod q)`, entry by entry, with the residues
below `q`. Grouping the coefficients of a series `f` by the residue `r` of the exponent gives the
slices `f_r`, with `coeff e f_r = coeff (q • e + r) f`, and

`f = ∑_r X^r · expand_q (f_r)`,

where `r` runs over the maps from the variables to `Fin q`. The split is unique, it is linear over
the expansions, and the slices of a bounded series are bounded by its sup norm. A series whose
coefficients vanish at the exponents with entry `i` not divisible by `q` has `f_r = 0` whenever
`r_i ≠ 0`.

This is item F36 (Vis) of the plan for Statement F (issue #1434), a tool for step 9 of the model
from a kernel chart. The one-variable case is `Singularity.eq_sum_X_pow_mul_expand`.

## Main definitions

* `Singularity.Model.residueSlice`: the slice `f_r`, as a linear map.
* `Singularity.Model.residueTerm`: the monomial `X^r`.

## Main results

* `Singularity.Model.coeff_sum_residueTerm_mul_expand`: the coefficients of `∑_r X^r expand_q(G_r)`.
* `Singularity.Model.eq_sum_residueTerm_mul_expand`: `f = ∑_r X^r expand_q (f_r)`.
* `Singularity.Model.residueSlice_sum_residueTerm_mul_expand`: the split is unique.
* `Singularity.Model.residueSlice_expand_mul`: `(expand_q(g) f)_r = g f_r`.
* `Singularity.Model.residueSlice_eq_zero`: slices of a series that is an expansion in one variable.
* `Singularity.Model.isUnitBounded_residueSlice`: the slices of a bounded series are bounded, with
  sup norm at most that of the series.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Model

open Polydisc

section Split

variable {R σ : Type*} [CommRing R] [Fintype σ] {q : ℕ}

/-- The entry `s` of `q • e + r` is `r_s + q e_s`. -/
private theorem smul_add_resExp_apply (e : σ →₀ ℕ) (r : σ → Fin q) (s : σ) :
    (q • e + resExp q r) s = (r s : ℕ) + q * e s := by
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_comm]
  rfl

/-- The residue of `q • e + r` is `r`. -/
theorem resOf_smul_add_resExp (hq : 0 < q) (e : σ →₀ ℕ) (r : σ → Fin q) :
    resOf hq (q • e + resExp q r) = r := by
  funext s
  refine Fin.ext ?_
  change (q • e + resExp q r) s % q = r s
  rw [smul_add_resExp_apply, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (r s).2]

/-- The quotient of `q • e + r` by `q` is `e`. -/
theorem quotExp_smul_add_resExp (hq : 0 < q) (e : σ →₀ ℕ) (r : σ → Fin q) :
    quotExp q (q • e + resExp q r) = e := by
  ext s
  rw [quotExp, Finsupp.mapRange_apply, smul_add_resExp_apply, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt (r s).2, zero_add]

/-- Every exponent is `q` times its quotient plus its residue. -/
theorem smul_quotExp_add_resExp (hq : 0 < q) (M : σ →₀ ℕ) :
    q • quotExp q M + resExp q (resOf hq M) = M := by
  ext s
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, quotExp, Finsupp.mapRange_apply]
  exact Nat.div_add_mod (M s) q

variable (q) in
/-- The slice `f_r` of a series along the residue `r`: its coefficient at `e` is the coefficient
of `f` at `q • e + r`. -/
def residueSlice (r : σ → Fin q) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f e := coeff (q • e + resExp q r) f
  map_add' f g := by
    ext e
    change coeff _ (f + g) = coeff _ f + coeff _ g
    exact map_add _ f g
  map_smul' a f := by
    ext e
    change coeff _ (a • f) = a • coeff _ f
    exact map_smul _ a f

/-- The monomial `X^r` of a residue `r`. -/
def residueTerm (r : σ → Fin q) : MvPowerSeries σ R :=
  monomial (resExp q r) 1

theorem coeff_residueSlice (r : σ → Fin q) (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    coeff e (residueSlice q r f) = coeff (q • e + resExp q r) f :=
  rfl

/-- The monomial `X^r` is the product of the powers `X_s^(r_s)`. -/
theorem residueTerm_eq_prod (r : σ → Fin q) :
    (residueTerm r : MvPowerSeries σ R) = ∏ s, X s ^ (r s : ℕ) := by
  classical
  simp only [residueTerm, X_pow_eq, prod_monomial, Finset.prod_const_one]
  rw [resExp, Finsupp.equivFunOnFinite_symm_eq_sum]

/-- The coefficient of `X^r expand_q(g)` at `M` is the coefficient of `g` at `M / q` when `r` is
the residue of `M`, and `0` otherwise. -/
theorem coeff_residueTerm_mul_expand (hq : 0 < q) (r : σ → Fin q) (g : MvPowerSeries σ R)
    (M : σ →₀ ℕ) : coeff M (residueTerm r * expand q hq.ne' g) =
      if r = resOf hq M then coeff (quotExp q M) g else 0 := by
  rw [residueTerm, coeff_monomial_mul, one_mul]
  by_cases hr : r = resOf hq M
  · subst hr
    have hle : resExp q (resOf hq M) ≤ M := fun s => Nat.mod_le (M s) q
    have hsub : M - resExp q (resOf hq M) = q • quotExp q M :=
      tsub_eq_of_eq_add (smul_quotExp_add_resExp hq M).symm
    rw [ite_eq_left hle, ite_eq_left rfl, hsub, coeff_expand_smul]
  · rw [ite_eq_right hr]
    split_ifs with hle
    · obtain ⟨s, hs⟩ : ∃ s, r s ≠ resOf hq M s := by
        by_contra h
        push Not at h
        exact hr (funext h)
      refine coeff_expand_of_not_dvd q hq.ne' g (i := s) fun hd => hs (Fin.ext ?_)
      have hs' : (r s : ℕ) ≤ M s := hle s
      rw [Finsupp.tsub_apply] at hd
      have h := (Nat.modEq_iff_dvd' hs').2 hd
      rw [Nat.ModEq, Nat.mod_eq_of_lt (r s).2] at h
      exact h
    · rfl

/-- **The coefficients of a residue sum.** The coefficient of `∑_r X^r expand_q(G_r)` at `M` is the
coefficient of `G_ρ` at `M / q`, for `ρ` the residue of `M`. -/
theorem coeff_sum_residueTerm_mul_expand [DecidableEq σ] (hq : 0 < q)
    (G : (σ → Fin q) → MvPowerSeries σ R)
    (M : σ →₀ ℕ) : coeff M (∑ r, residueTerm r * expand q hq.ne' (G r)) =
      coeff (quotExp q M) (G (resOf hq M)) := by
  rw [map_sum]
  simp only [coeff_residueTerm_mul_expand hq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The residue split.** `f = ∑_r X^r expand_q (f_r)`. -/
theorem eq_sum_residueTerm_mul_expand [DecidableEq σ] (hq : 0 < q) (f : MvPowerSeries σ R) :
    f = ∑ r, residueTerm r * expand q hq.ne' (residueSlice q r f) := by
  ext M
  rw [coeff_sum_residueTerm_mul_expand hq, coeff_residueSlice, smul_quotExp_add_resExp hq]

/-- **The residue split is unique.** The slices of `∑_r X^r expand_q(G_r)` are the `G_r`. -/
theorem residueSlice_sum_residueTerm_mul_expand [DecidableEq σ] (hq : 0 < q)
    (G : (σ → Fin q) → MvPowerSeries σ R) (r : σ → Fin q) :
    residueSlice q r (∑ r', residueTerm r' * expand q hq.ne' (G r')) = G r := by
  ext e
  rw [coeff_residueSlice, coeff_sum_residueTerm_mul_expand hq, resOf_smul_add_resExp hq,
    quotExp_smul_add_resExp hq]

/-- The slices are linear over the expansions: `(expand_q(g) f)_r = g f_r`. -/
theorem residueSlice_expand_mul [DecidableEq σ] (hq : 0 < q) (r : σ → Fin q)
    (g f : MvPowerSeries σ R) :
    residueSlice q r (expand q hq.ne' g * f) = g * residueSlice q r f := by
  conv_lhs => rw [eq_sum_residueTerm_mul_expand hq f, Finset.mul_sum]
  simp only [mul_left_comm (expand q hq.ne' g), ← map_mul (expand q hq.ne')]
  exact residueSlice_sum_residueTerm_mul_expand hq _ r

/-- If the coefficients of `f` vanish at every exponent whose entry `i` is not divisible by `q`,
then `f_r = 0` for every residue `r` with `r_i ≠ 0`. -/
theorem residueSlice_eq_zero {f : MvPowerSeries σ R} (i : σ)
    (h : ∀ M : σ →₀ ℕ, ¬q ∣ M i → coeff M f = 0) {r : σ → Fin q} (hr : (r i : ℕ) ≠ 0) :
    residueSlice q r f = 0 := by
  ext e
  rw [coeff_residueSlice, map_zero]
  refine h _ fun hd => hr ?_
  have hm := Nat.mod_eq_zero_of_dvd hd
  rwa [smul_add_resExp_apply, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (r i).2] at hm

end Split

section Bound

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0} [Fintype σ] {q : ℕ}

/-- **The slices are bounded.** The slices of a bounded series are bounded, with sup norm at most
that of the series. -/
theorem isUnitBounded_residueSlice {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (r : σ → Fin q) :
    IsUnitBounded w (residueSlice q r f) ∧ unitNorm w (residueSlice q r f) ≤ unitNorm w f :=
  ⟨isUnitBounded_of_forall fun _ => hf.coeff_le _,
    unitNorm_le_of_forall (unitNorm_nonneg f) fun _ => hf.coeff_le _⟩

/-- A series whose slices are bounded by `M ≥ 0` is bounded, with sup norm at most `M`. -/
theorem unitNorm_le_of_forall_residueSlice (hq : 0 < q) {f : MvPowerSeries σ P} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ r : σ → Fin q, IsUnitBounded w (residueSlice q r f) ∧
      unitNorm w (residueSlice q r f) ≤ M) :
    IsUnitBounded w f ∧ unitNorm w f ≤ M := by
  have hc : ∀ t, (w (coeff t f) : ℝ) ≤ M := fun t => by
    rw [← smul_quotExp_add_resExp hq t, ← coeff_residueSlice]
    exact ((h _).1.coeff_le _).trans (h _).2
  exact ⟨isUnitBounded_of_forall hc, unitNorm_le_of_forall hM hc⟩

end Bound

end Model

end Singularity
