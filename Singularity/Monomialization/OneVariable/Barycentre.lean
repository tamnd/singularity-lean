/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Vieta
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.OneVariable.Witness

/-!
# The Frobenius barycentre

Proposition 15.3.4, Theorem 15.3.5 and Corollary 15.3.6(a) of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed and `p` the characteristic exponent of `k`. Let `g ∈ E[Y]` be monic of degree `m = q m'` with `q = p^j` and `p ∤ m'`, with roots `τ_i`. For `c ∈ E` farther from `U` than every root, the Frobenius barycentre `b = binom(m, q)⁻¹ e_q(τ - c) + c^q` lies in `E` and approximates `U^q`.

## Main results

* `choose_pow_mul_pow_eq`: `binom(p^j m, p^j) = m` in characteristic exponent `p`.
* `absVal_prod_sub_pow_mul_le`: the telescoping bound for a product of elements close to `y`.
* `frobeniusBarycentre_estimate`: Proposition 15.3.4, `|U^q - b| ≤ R^(q-1) ρ'` with `R = |U - c|`.
* `exists_frobeniusBarycentre`: Theorem 15.3.5, an open disc witness of degree `p^j m'` with `p ∤ m'` gives a level `j` approximant.
* `not_isOpenDiscWitness`: Corollary 15.3.6(a), there is no open disc witness of degree prime to `p`.

## The proof

The proof is the book's. By Vieta's formula `e_q(τ - c)` is up to sign a coefficient of `g(Y + c)`, so `b ∈ E`, and `binom(m, q) = m'` is a non-zero constant of absolute value `1`. Each product `t_I` of `q` of the `t_i = τ_i - c` is within `R^(q-1) ρ'` of `y^q`, `y = U - c`, and `e_q(t) - binom(m, q) y^q` is the sum of the `t_I - y^q`. Since `U^q = y^q + c^q`, this gives Proposition 15.3.4. For Theorem 15.3.5 the book takes `R < ρ (ρ/ρ')^(1/(q-1))`; here `R` is any radius above `ρ` with `R^(q-1) ρ' < ρ^q`, which exists by continuity.
-/

open Polynomial
open scoped NNReal Topology

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- In a field of characteristic exponent `p`, `binom(p^j m, p^j) = m`: the coefficient of `X^(p^j)` in `(X + 1)^(p^j m) = (X^(p^j) + 1)^m` is `m`. -/
theorem choose_pow_mul_pow_eq {R : Type*} [Field R] (p : ℕ) [ExpChar R p] (j m : ℕ) :
    ((p ^ j * m).choose (p ^ j) : R) = m := by
  have h : (X + 1 : R[X]) ^ (p ^ j * m) = expand R (p ^ j) ((X + 1) ^ m) := by
    rw [pow_mul, add_pow_expChar_pow, one_pow, map_pow, map_add, expand_X, map_one]
  have he := coeff_expand_mul (pow_pos (expChar_pos R p) j) ((X + 1 : R[X]) ^ m) 1
  rw [one_mul] at he
  rw [← coeff_X_add_one_pow R (p ^ j * m) (p ^ j), h, he, coeff_X_add_one_pow,
    Nat.choose_one_right]

/-- The ultrametric inequality for a finite sum: if every element of `S` has absolute value at most `r`, so has the sum of `S`. -/
theorem absVal_multiset_sum_le {S : Multiset (HahnSeries ℝ κ)} {r : ℝ≥0}
    (h : ∀ x ∈ S, absVal x ≤ r) : absVal S.sum ≤ r := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.sum_cons]
    exact (absVal.map_add _ _).trans (max_le (h x (Multiset.mem_cons_self x S))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)))

/-- The telescoping bound in the proof of Proposition 15.3.4: if `|y| ≤ R` and `|t - y| ≤ ρ' ≤ R` for every `t` in `s`, then `|∏ s - y^n| R ≤ R^n ρ'`, where `n` is the size of `s`. -/
theorem absVal_prod_sub_pow_mul_le {s : Multiset (HahnSeries ℝ κ)} {y : HahnSeries ℝ κ}
    {R ρ' : ℝ≥0} (hy : absVal y ≤ R) (hρ' : ρ' ≤ R) (hs : ∀ t ∈ s, absVal (t - y) ≤ ρ') :
    absVal (s.prod - y ^ Multiset.card s) * R ≤ R ^ Multiset.card s * ρ' := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    have ht := hs t (Multiset.mem_cons_self t s)
    have ih := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have htR : absVal t ≤ R := by
      rw [← add_sub_cancel y t]
      exact (absVal.map_add _ _).trans (max_le hy (ht.trans hρ'))
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ',
      show t * s.prod - y * y ^ Multiset.card s =
        t * (s.prod - y ^ Multiset.card s) + (t - y) * y ^ Multiset.card s by ring]
    refine (mul_le_mul_of_nonneg_right (absVal.map_add _ _) zero_le).trans ?_
    rw [max_mul_of_nonneg _ _ zero_le, map_mul, map_mul, map_pow]
    refine max_le ?_ ?_
    · rw [mul_assoc]
      exact (mul_le_mul htR ih zero_le zero_le).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul ht (pow_le_pow_left₀ zero_le hy _)
        zero_le zero_le) zero_le).trans_eq (by ring)

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Proposition 15.3.4**, the Frobenius barycentre estimate: let `Ω` be algebraically closed and `p` the characteristic exponent of `k`, and let `g ∈ E[Y]` be monic of degree `p^j m` with `p ∤ m`. If `|U - τ| ≤ ρ'` for every root `τ` of `g` and `c ∈ E` has `R = |U - c| > ρ'`, then some `b ∈ E`, the Frobenius barycentre, has `|U^(p^j) - b| ≤ R^(p^j - 1) ρ'`. -/
theorem frobeniusBarycentre_estimate (p : ℕ) [ExpChar k p]
    {E : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} {g : E[X]} (hg : g.Monic)
    {j m : ℕ} (hdeg : g.natDegree = p ^ j * m) (hm : ¬ p ∣ m) {ρ' : ℝ≥0}
    (hroots : ∀ τ ∈ (g.map (algebraMap E (HahnSeries ℝ κ))).roots, absVal (U - τ) ≤ ρ')
    {c : HahnSeries ℝ κ} (hc : c ∈ E) (hR : ρ' < absVal (U - c)) :
    ∃ b ∈ E, absVal (U ^ p ^ j - b) ≤ absVal (U - c) ^ (p ^ j - 1) * ρ' := by
  have : ExpChar (HahnSeries ℝ κ) p :=
    expChar_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have hκ : ExpChar κ p := expChar_of_injective_algebraMap (algebraMap k κ).injective p
  have hq : 0 < p ^ j := pow_pos (expChar_pos k p) j
  have hqm : p ^ j ≤ p ^ j * m :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p))
  set H := (g.comp (X + C ⟨c, hc⟩)).map (algebraMap E (HahnSeries ℝ κ)) with hH
  have hHm : H.Monic := (hg.comp_X_add_C _).map _
  have hHdeg : H.natDegree = p ^ j * m := by
    rw [hH, (hg.comp_X_add_C _).natDegree_map, natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
  have hcard : Multiset.card H.roots = H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  -- The roots of `H` are the roots `τ` of `g` moved to `τ - c`.
  have ht : ∀ t ∈ H.roots, absVal (t - (U - c)) ≤ ρ' := by
    intro t ht
    have h0 := (mem_roots hHm.ne_zero).1 ht
    rw [hH, Polynomial.map_comp, IsRoot.def, eval_comp, Polynomial.map_add, map_X, map_C, eval_add,
      eval_X, eval_C] at h0
    rw [show t - (U - c) = -(U - (t + c)) by ring, absVal.map_neg]
    exact hroots _ ((mem_roots (hg.map _).ne_zero).2 h0)
  -- Vieta's formula: `e_q(t)` is up to sign a coefficient of `H`.
  set S := H.roots.esymm (p ^ j)
  set e := (g.comp (X + C ⟨c, hc⟩)).coeff (p ^ j * m - p ^ j)
  have hSe : S = (-1) ^ p ^ j * (e : HahnSeries ℝ κ) := by
    have hV := coeff_eq_esymm_roots_of_card hcard (k := p ^ j * m - p ^ j) (by rw [hHdeg]; omega)
    rw [hHm.leadingCoeff, one_mul, hHdeg, Nat.sub_sub_self hqm] at hV
    have he : H.coeff (p ^ j * m - p ^ j) = e := by
      rw [hH, coeff_map, IntermediateField.algebraMap_apply]
    rw [← he, hV, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  -- The binomial coefficient is `m`, a non-zero constant.
  have hmκ : (m : κ) ≠ 0 := by
    cases hκ with
    | zero => exact fun _ => hm (one_dvd m)
    | prime _ => exact (CharP.cast_eq_zero_iff κ p m).not.2 hm
  have hm0 : (m : HahnSeries ℝ κ) ≠ 0 := by
    rw [← map_natCast HahnSeries.C m]
    exact HahnSeries.C_ne_zero hmκ
  have hmabs : absVal (m : HahnSeries ℝ κ)⁻¹ = 1 := by
    rw [map_inv₀, ← map_natCast HahnSeries.C m, absVal_C hmκ, inv_one]
  refine ⟨(m : HahnSeries ℝ κ)⁻¹ * S + c ^ p ^ j, add_mem (mul_mem (inv_mem (natCast_mem E _))
    (hSe ▸ mul_mem (pow_mem (neg_mem (one_mem E)) _) e.2)) (pow_mem hc _), ?_⟩
  -- The sum over the subsets of size `q`.
  have hsum : S - m * (U - c) ^ p ^ j =
      ((H.roots.powersetCard (p ^ j)).map fun I => I.prod - (U - c) ^ p ^ j).sum := by
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate,
      Multiset.card_powersetCard, hcard, hHdeg, nsmul_eq_mul, choose_pow_mul_pow_eq p]
    rfl
  have hU : U ^ p ^ j - ((m : HahnSeries ℝ κ)⁻¹ * S + c ^ p ^ j) =
      -((m : HahnSeries ℝ κ)⁻¹ * (S - m * (U - c) ^ p ^ j)) := by
    conv_lhs => rw [← sub_add_cancel U c, add_pow_expChar_pow]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
    ring
  have hR0 : 0 < absVal (U - c) := zero_le.trans_lt hR
  have hpow : absVal (U - c) ^ p ^ j * ρ' = absVal (U - c) ^ (p ^ j - 1) * ρ' * absVal (U - c) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    ring
  rw [hU, absVal.map_neg, map_mul, hmabs, one_mul, hsum]
  refine absVal_multiset_sum_le fun x hx => ?_
  obtain ⟨I, hI, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hIle, hIcard⟩ := Multiset.mem_powersetCard.1 hI
  have := absVal_prod_sub_pow_mul_le (s := I) (y := U - c) le_rfl hR.le
    fun t htI => ht t (Multiset.mem_of_le hIle htI)
  rw [hIcard] at this
  exact le_of_mul_le_mul_right (this.trans_eq hpow) hR0

/-- **Theorem 15.3.5**, the Frobenius barycentre: let `Ω` be algebraically closed and `p` the characteristic exponent of `k`, let `ρ = dist(U, E) > 0`, and let `g` be an open disc witness for `U` over `E` of degree `p^j m` with `p ∤ m`. Then `E` contains a level `j` approximant of `U`: some `b ∈ E` has `|U^q - b| < ρ^q`, `q = p^j`. -/
theorem exists_frobeniusBarycentre (p : ℕ) [ExpChar k p]
    {E : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} {g : E[X]} {j m : ℕ}
    (hw : IsOpenDiscWitness E U g) (hdeg : g.natDegree = p ^ j * m) (hm : ¬ p ∣ m) :
    ∃ b, IsPowerApproximant p E U (distance E U) j b := by
  classical
  obtain ⟨hρ, hg, -, hroots⟩ := hw
  set ρ' := (g.map (algebraMap E (HahnSeries ℝ κ))).roots.toFinset.sup fun τ => absVal (U - τ)
  have hρ' : ρ' < distance E U :=
    (Finset.sup_lt_iff hρ).2 fun τ hτ => hroots τ (Multiset.mem_toFinset.1 hτ)
  have hle : ∀ τ ∈ (g.map (algebraMap E (HahnSeries ℝ κ))).roots, absVal (U - τ) ≤ ρ' :=
    fun τ hτ => Finset.le_sup (f := fun τ => absVal (U - τ)) (Multiset.mem_toFinset.2 hτ)
  have hq : 0 < p ^ j := pow_pos (expChar_pos k p) j
  -- A radius `R' > ρ` with `R'^(q-1) ρ' < ρ^q`, by continuity at `ρ`.
  have hlt : distance E U ^ (p ^ j - 1) * ρ' < distance E U ^ p ^ j := by
    calc distance E U ^ (p ^ j - 1) * ρ' < distance E U ^ (p ^ j - 1) * distance E U :=
          mul_lt_mul_of_pos_left hρ' (pow_pos hρ _)
      _ = distance E U ^ p ^ j := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have hev : ∀ᶠ x in 𝓝 (distance E U), x ^ (p ^ j - 1) * ρ' < distance E U ^ p ^ j :=
    (((continuous_pow _).mul continuous_const).tendsto (distance E U)).eventually_lt_const hlt
  obtain ⟨R', hR', hR'ρ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (distance E U)))).exists
  obtain ⟨c, hc, hcR'⟩ := exists_lt_of_distance_lt hR'ρ
  obtain ⟨b, hb, hbU⟩ :=
    frobeniusBarycentre_estimate p hg hdeg hm hle hc (hρ'.trans_le (distance_le hc))
  exact ⟨b, hb, hbU.trans_lt ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ zero_le hcR'.le _) zero_le).trans_lt hR')⟩

/-- **Corollary 15.3.6(a)**, the tame barycentre: let `Ω` be algebraically closed and `p` the characteristic exponent of `k`. There is no open disc witness for `U` over `E` of degree prime to `p`. -/
theorem not_isOpenDiscWitness (p : ℕ) [ExpChar k p] {E : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} {g : E[X]} (hg : ¬ p ∣ g.natDegree) : ¬ IsOpenDiscWitness E U g := by
  intro hw
  obtain ⟨b, hb, hbU⟩ :=
    exists_frobeniusBarycentre p hw (j := 0) (by rw [pow_zero, one_mul]) hg
  rw [pow_zero, pow_one, pow_one] at hbU
  exact (distance_le hb).not_gt hbU

end Singularity.Monomialization
