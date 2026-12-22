/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ResidueSplit

/-!
# A `q`-basis of the series from coordinates with an inverse

Let `P` be a perfect field of exponential characteristic `p` and `q = p^N`. Let `b` be `j` series
in `j` variables with constant terms `0`, and `G` a two-sided inverse of `b` for substitution.
Then the monomials `b^r` with every `r_m < q` form a basis of the series over the `q`-th powers:

`f = ∑_r b^r h_r^q`

for unique series `h_r`. For existence, split `f(G)` by residues as `∑_r X^r expand_q(F_r)`, write
`expand_q(F_r)` as the `q`-th power of `F_r` with coefficients sent to their `q`-th roots, and
substitute `b`. For uniqueness, substitute `G` into a relation and compare residue slices.

This is item F36 (Vis) of the plan for Statement F (issue #1434), a tool for step 9 of the model
from a kernel chart.

## Main definitions

* `Singularity.Model.qBasisMon`: the monomial `b^r`.
* `Singularity.Model.qBasisCoeff`: the coefficient `h_r` of `f` along `b^r`.

## Main results

* `Singularity.Model.pow_expChar_pow_eq_expand`: `v^q = expand_q(v')` with `v'` the series of the
  `q`-th powers of the coefficients of `v`.
* `Singularity.Model.eq_sum_qBasisMon_mul_pow`: `f = ∑_r b^r h_r^q`.
* `Singularity.Model.eq_qBasisCoeff_of_eq_sum`: the coefficients `h_r` are unique.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity

namespace Model

open Polydisc

section Pow

variable {P σ : Type*} [CommRing P] (p : ℕ) [ExpChar P p] (N : ℕ)

/-- The `p^N`-th power of a series is the expansion by `p^N` of the series of the `p^N`-th powers
of its coefficients. -/
theorem pow_expChar_pow_eq_expand (v : MvPowerSeries σ P) :
    v ^ p ^ N = expand (p ^ N) (pow_ne_zero N (expChar_ne_zero P p))
      (map (iterateFrobenius P p N) v) := by
  rw [← map_expand, map_iterateFrobenius_expand p (expChar_ne_zero P p)]

end Pow

section QBasis

variable {P : Type*} [Field P] (p : ℕ) [ExpChar P p] [PerfectRing P p] (N : ℕ) {j : ℕ}

/-- The monomial `b^r = ∏_m b_m^(r_m)`. -/
def qBasisMon {q : ℕ} (b : Fin j → MvPowerSeries (Fin j) P) (r : Fin j → Fin q) :
    MvPowerSeries (Fin j) P :=
  ∏ m, b m ^ (r m : ℕ)

/-- The coefficient `h_r` of `f` along `b^r`: the residue slice of `f(G)` along `r`, with its
coefficients sent to their `p^N`-th roots, and then `b` substituted. -/
def qBasisCoeff (b G : Fin j → MvPowerSeries (Fin j) P) (r : Fin j → Fin (p ^ N))
    (f : MvPowerSeries (Fin j) P) : MvPowerSeries (Fin j) P :=
  subst b (map (iterateFrobeniusEquiv P p N).symm.toRingHom (residueSlice (p ^ N) r (subst G f)))

variable {p N} {b G : Fin j → MvPowerSeries (Fin j) P}

/-- Substituting `G` and then `b` is the identity. -/
theorem subst_subst_eq_self_of_comp (hb0 : ∀ m, constantCoeff (b m) = 0)
    (hG0 : ∀ m, constantCoeff (G m) = 0) (hbG : ∀ m, subst b (G m) = X m)
    (g : MvPowerSeries (Fin j) P) : subst b (subst G g) = g := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hG0)
    (hasSubst_of_constantCoeff_zero hb0), show (fun s => subst b (G s)) = X from funext hbG,
    subst_self, id_eq]

/-- Substituting `b` into the monomial `X^r` gives `b^r`. -/
theorem subst_residueTerm {q : ℕ} (hb0 : ∀ m, constantCoeff (b m) = 0) (r : Fin j → Fin q) :
    subst b (residueTerm r : MvPowerSeries (Fin j) P) = qBasisMon b r := by
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero hb0
  rw [residueTerm_eq_prod, ← coe_substAlgHom hb, map_prod]
  simp only [map_pow, coe_substAlgHom, subst_X hb]
  rfl

/-- **The `q`-basis expansion.** `f = ∑_r b^r h_r^q`. -/
theorem eq_sum_qBasisMon_mul_pow (hb0 : ∀ m, constantCoeff (b m) = 0)
    (hG0 : ∀ m, constantCoeff (G m) = 0) (hbG : ∀ m, subst b (G m) = X m)
    (f : MvPowerSeries (Fin j) P) :
    f = ∑ r, qBasisMon b r * qBasisCoeff p N b G r f ^ p ^ N := by
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero hb0
  have hq : 0 < p ^ N := pow_pos (Nat.pos_of_ne_zero (expChar_ne_zero P p)) N
  conv_lhs => rw [← subst_subst_eq_self_of_comp hb0 hG0 hbG f,
    eq_sum_residueTerm_mul_expand hq (subst G f)]
  rw [← coe_substAlgHom hb, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  set S := residueSlice (p ^ N) r (subst G f)
  have hS : expand (p ^ N) hq.ne' S =
      map (iterateFrobeniusEquiv P p N).symm.toRingHom S ^ p ^ N := by
    rw [pow_expChar_pow_eq_expand p N]
    congr 1
    ext e
    simp only [coeff_map]
    exact ((iterateFrobeniusEquiv P p N).apply_symm_apply _).symm
  rw [hS]
  simp only [map_mul, map_pow, coe_substAlgHom]
  rw [subst_residueTerm hb0]
  rfl

/-- **The `q`-basis coefficients are unique.** If `f = ∑_r b^r u_r^q`, then `u_r = h_r`. -/
theorem eq_qBasisCoeff_of_eq_sum (hb0 : ∀ m, constantCoeff (b m) = 0)
    (hG0 : ∀ m, constantCoeff (G m) = 0) (hbG : ∀ m, subst b (G m) = X m)
    (hGb : ∀ m, subst G (b m) = X m) {f : MvPowerSeries (Fin j) P}
    {u : (Fin j → Fin (p ^ N)) → MvPowerSeries (Fin j) P}
    (h : f = ∑ r, qBasisMon b r * u r ^ p ^ N) (r : Fin j → Fin (p ^ N)) :
    u r = qBasisCoeff p N b G r f := by
  have hq : 0 < p ^ N := pow_pos (Nat.pos_of_ne_zero (expChar_ne_zero P p)) N
  have hGf : subst G f = ∑ r, residueTerm r *
      expand (p ^ N) hq.ne' (map (iterateFrobenius P p N) (subst G (u r))) := by
    rw [h, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hG0), map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, map_pow, coe_substAlgHom]
    rw [← subst_residueTerm hb0 r, subst_subst_eq_self_of_comp hG0 hb0 hGb,
      pow_expChar_pow_eq_expand p N]
  have hS := congrArg (residueSlice (p ^ N) r) hGf
  rw [residueSlice_sum_residueTerm_mul_expand hq] at hS
  have hid : map (iterateFrobeniusEquiv P p N).symm.toRingHom
      (map (iterateFrobenius P p N) (subst G (u r))) = subst G (u r) := by
    ext e
    simp only [coeff_map]
    exact (iterateFrobeniusEquiv P p N).symm_apply_apply _
  rw [qBasisCoeff, hS, hid, subst_subst_eq_self_of_comp hb0 hG0 hbG]

end QBasis

end Model

end Singularity
