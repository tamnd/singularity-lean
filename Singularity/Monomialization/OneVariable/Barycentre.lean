/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Vieta
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.OneVariable.Conjugates
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.OneVariable.Witness

/-!
# The Frobenius barycentre

Proposition 15.3.4, Theorem 15.3.5, Corollary 15.3.6 and Proposition 15.3.7 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed and `p` the characteristic exponent of `k`. Let `g ∈ E[Y]` be monic of degree `m = q m'` with `q = p^j` and `p ∤ m'`, with roots `τ_i`. For `c ∈ E` farther from `U` than every root, the Frobenius barycentre `b = binom(m, q)⁻¹ e_q(τ - c) + c^q` lies in `E` and approximates `U^q`.

The same statements are Theorem 5.3.6 of Chapter 5: Proposition 15.3.4 is Theorem 5.3.6(a), for `c ∈ E` with `|U - c| ≥ ρ'`, and Theorem 15.3.5 with Corollary 15.3.6(a) is Theorem 5.3.6(b), the latter giving `j ≥ 1`.

## Main results

* `choose_pow_mul_pow_eq`: `binom(p^j m, p^j) = m` in characteristic exponent `p`.
* `absVal_prod_sub_pow_mul_le`: the telescoping bound for a product of elements close to `y`.
* `frobeniusBarycentre`: the Frobenius barycentre `b = binom(m, q)⁻¹ e_q(τ - c) + c^q`.
* `frobeniusBarycentre_estimate`: Proposition 15.3.4, `b ∈ E` and `|U^q - b| ≤ R^(q-1) ρ'` with `R = |U - c|`.
* `exists_frobeniusBarycentre`: Theorem 15.3.5, an open disc witness of degree `p^j m'` with `p ∤ m'` gives a level `j` approximant.
* `not_isOpenDiscWitness`: Corollary 15.3.6(a), there is no open disc witness of degree prime to `p`.
* `distance_le_absVal_sub_of_pow_mem`: Corollary 15.3.6(b), an element `z` with `z^p ∈ E` is no closer to an element of degree less than `p` over `E` than to `E`.
* `IsMinimalPowerApproximation.distance_le_absVal_sub`, `IsMinimalPowerApproximation.toHenselizationIn`: Proposition 15.3.7, parts (1) and (3), for a minimal power approximation `(a, j)` at radius `dist(U, E)`. Part (2) is `IsMinimalPowerApproximation.le_absVal_sub_pow` of `OneVariable/Inside.lean`.

## The proof

The proof is the book's. By Vieta's formula `e_q(τ - c)` is up to sign a coefficient of `g(Y + c)`, so `b ∈ E`, and `binom(m, q) = m'` is a non-zero constant of absolute value `1`. Each product `t_I` of `q` of the `t_i = τ_i - c` is within `R^(q-1) ρ'` of `y^q`, `y = U - c`, and `e_q(t) - binom(m, q) y^q` is the sum of the `t_I - y^q`. Since `U^q = y^q + c^q`, this gives Proposition 15.3.4. For Theorem 15.3.5 the book takes `R < ρ (ρ/ρ')^(1/(q-1))`; here `R` is any radius above `ρ` with `R^(q-1) ρ' < ρ^q`, which exists by continuity. For Corollary 15.3.6(b) the minimal polynomial of `τ` over `E^h` has degree less than `p`, so `τ` is separable over `E^h`, and its roots `τ'` have `|z^p - τ'^p| = |z^p - τ^p|` by (H3) (`absVal_aeval_eq_of_isConjRoot_henselizationIn`), since `z^p ∈ E^h`. As `(z - τ)^p = z^p - τ^p`, every root is as far from `z` as `τ`, and with `dist(z, E^h) = dist(z, E)` the minimal polynomial would be an open disc witness of degree prime to `p` over `E^h`.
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

/-- The Frobenius barycentre of Proposition 15.3.4: for `g ∈ E[Y]` of degree `m` with roots `τ_1, …, τ_m` in `Ω`, a centre `c` and `q ∈ ℕ`, the element `b = binom(m, q)⁻¹ e_q(τ_1 - c, …, τ_m - c) + c^q`. -/
noncomputable def frobeniusBarycentre {E : IntermediateField k (HahnSeries ℝ κ)} (g : E[X])
    (c : HahnSeries ℝ κ) (q : ℕ) : HahnSeries ℝ κ :=
  (g.natDegree.choose q : HahnSeries ℝ κ)⁻¹ *
    ((g.map (algebraMap E (HahnSeries ℝ κ))).roots.map fun τ => τ - c).esymm q + c ^ q

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Proposition 15.3.4** (Theorem 5.3.6(a)), the Frobenius barycentre estimate: let `Ω` be algebraically closed and `p` the characteristic exponent of `k`, and let `g ∈ E[Y]` be monic of degree `m = p^j m'` with `p ∤ m'` and roots `τ_i`. If `|U - τ_i| ≤ ρ'` for every `i` and `c ∈ E` has `R = |U - c| ≥ ρ'`, then the Frobenius barycentre `b = binom(m, q)⁻¹ e_q(τ_1 - c, …, τ_m - c) + c^q`, `q = p^j`, lies in `E` and has `|U^q - b| ≤ R^(q - 1) ρ'`. -/
theorem frobeniusBarycentre_estimate (p : ℕ) [ExpChar k p]
    {E : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} {g : E[X]} (hg : g.Monic)
    {j m : ℕ} (hdeg : g.natDegree = p ^ j * m) (hm : ¬ p ∣ m) {ρ' : ℝ≥0}
    (hroots : ∀ τ ∈ (g.map (algebraMap E (HahnSeries ℝ κ))).roots, absVal (U - τ) ≤ ρ')
    {c : HahnSeries ℝ κ} (hc : c ∈ E) (hR : ρ' ≤ absVal (U - c)) :
    frobeniusBarycentre g c (p ^ j) ∈ E ∧
      absVal (U ^ p ^ j - frobeniusBarycentre g c (p ^ j)) ≤
        absVal (U - c) ^ (p ^ j - 1) * ρ' := by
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
  have hHroots : (g.map (algebraMap E (HahnSeries ℝ κ))).roots.map (fun τ => τ - c) = H.roots := by
    have h1 := map_roots_comp_C_mul_X_add_C (g.map (algebraMap E (HahnSeries ℝ κ))) 1 c isUnit_one
    rw [C_1, one_mul] at h1
    rw [← h1, Multiset.map_map, hH, Polynomial.map_comp, Polynomial.map_add, map_X, map_C]
    simp only [Function.comp_def, one_mul, add_sub_cancel_right, Multiset.map_id']
    rfl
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
  have hb : frobeniusBarycentre g c (p ^ j) = (m : HahnSeries ℝ κ)⁻¹ * S + c ^ p ^ j := by
    rw [frobeniusBarycentre, hdeg, choose_pow_mul_pow_eq p, hHroots]
  rw [hb]
  refine ⟨add_mem (mul_mem (inv_mem (natCast_mem E _))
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
  have hpow : absVal (U - c) ^ p ^ j * ρ' = absVal (U - c) ^ (p ^ j - 1) * ρ' * absVal (U - c) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    ring
  rw [hU, absVal.map_neg, map_mul, hmabs, one_mul, hsum]
  refine absVal_multiset_sum_le fun x hx => ?_
  obtain ⟨I, hI, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hIle, hIcard⟩ := Multiset.mem_powersetCard.1 hI
  rcases (zero_le : 0 ≤ absVal (U - c)).eq_or_lt with h0 | hR0
  · -- If `R = 0`, then `ρ' = 0`, every `t` in `I` is `U - c`, and the term is `0`.
    have hρ0 : ρ' = 0 := le_antisymm (hR.trans h0.symm.le) zero_le
    have hIrep : I = Multiset.replicate (p ^ j) (U - c) := by
      refine Multiset.eq_replicate.2 ⟨hIcard, fun t htI => ?_⟩
      have h1 := ht t (Multiset.mem_of_le hIle htI)
      rw [hρ0, nonpos_iff_eq_zero, map_eq_zero, sub_eq_zero] at h1
      exact h1
    rw [hIrep, Multiset.prod_replicate, sub_self, map_zero]
    exact zero_le
  have := absVal_prod_sub_pow_mul_le (s := I) (y := U - c) le_rfl hR
    fun t htI => ht t (Multiset.mem_of_le hIle htI)
  rw [hIcard] at this
  exact le_of_mul_le_mul_right (this.trans_eq hpow) hR0

/-- **Theorem 15.3.5** (Theorem 5.3.6(b)), the Frobenius barycentre: let `Ω` be algebraically closed and `p` the characteristic exponent of `k`, let `ρ = dist(U, E) > 0`, and let `g` be an open disc witness for `U` over `E` of degree `p^j m` with `p ∤ m`. Then `E` contains a level `j` approximant of `U`: some `b ∈ E` has `|U^q - b| < ρ^q`, `q = p^j`. -/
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
  obtain ⟨hb, hbU⟩ :=
    frobeniusBarycentre_estimate p hg hdeg hm hle hc (hρ'.trans_le (distance_le hc)).le
  exact ⟨_, hb, hbU.trans_lt ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ zero_le hcR'.le _) zero_le).trans_lt hR')⟩

/-- **Corollary 15.3.6(a)**, the tame barycentre: let `Ω` be algebraically closed and `p` the characteristic exponent of `k`. There is no open disc witness for `U` over `E` of degree prime to `p`. -/
theorem not_isOpenDiscWitness (p : ℕ) [ExpChar k p] {E : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} {g : E[X]} (hg : ¬ p ∣ g.natDegree) : ¬ IsOpenDiscWitness E U g := by
  intro hw
  obtain ⟨b, hb, hbU⟩ :=
    exists_frobeniusBarycentre p hw (j := 0) (by rw [pow_zero, one_mul]) hg
  rw [pow_zero, pow_one, pow_one] at hbU
  exact (distance_le hb).not_gt hbU

/-- **Corollary 15.3.6(b)**, the tame barycentre for a `p`-th root: let `Ω` be algebraically closed and `p` the characteristic exponent of `k`, let `z ∈ Ω` have `z^p ∈ E`, and let `τ ∈ Ω` be algebraic over `E` with `[E(τ) : E] < p`. Then `dist(z, E) ≤ |z - τ|`. The book also asks `z ∉ E`, which is not needed. -/
theorem distance_le_absVal_sub_of_pow_mem (p : ℕ) [ExpChar k p]
    {E : IntermediateField k (HahnSeries ℝ κ)} {z τ : HahnSeries ℝ κ} (hz : z ^ p ∈ E)
    (hτ : IsIntegral E τ) (hdeg : Module.finrank E (IntermediateField.adjoin E {τ}) < p) :
    distance E z ≤ absVal (z - τ) := by
  have : ExpChar (HahnSeries ℝ κ) p :=
    expChar_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have hEF : E ≤ henselizationIn E := le_henselizationIn E
  have hτF : IsIntegral (henselizationIn E) τ :=
    ⟨_, (minpoly.monic hτ).map (IntermediateField.inclusion hEF : E →+* henselizationIn E), by
      rw [← aeval_def, aeval_map_inclusion]
      exact minpoly.aeval E τ⟩
  have hn0 : 0 < (minpoly (henselizationIn E) τ).natDegree := minpoly.natDegree_pos hτF
  have hn : (minpoly (henselizationIn E) τ).natDegree < p := by
    refine (natDegree_minpoly_le_of_le hEF hτ).trans_lt ?_
    rwa [← IntermediateField.adjoin.finrank hτ]
  have hnF : ((minpoly (henselizationIn E) τ).natDegree : henselizationIn E) ≠ 0 := by
    have hF : ExpChar (henselizationIn E) p :=
      expChar_of_injective_algebraMap (algebraMap k (henselizationIn E)).injective p
    cases hF with
    | zero => exact Nat.cast_ne_zero.2 hn0.ne'
    | prime _ =>
      exact (CharP.cast_eq_zero_iff (henselizationIn E) p _).not.2 (Nat.not_dvd_of_pos_of_lt hn0 hn)
  -- `τ` is separable over `E^h`: its minimal polynomial has degree less than `p`.
  have hsep : IsSeparable (henselizationIn E) τ := by
    rw [IsSeparable, separable_iff_derivative_ne_zero (minpoly.irreducible hτF)]
    intro h0
    have hc := congrArg (coeff · ((minpoly (henselizationIn E) τ).natDegree - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    rw [Nat.sub_add_cancel hn0, ← Nat.cast_add_one, Nat.sub_add_cancel hn0,
      (minpoly.monic hτF).coeff_natDegree, one_mul] at hc
    exact hnF hc
  -- The conjugates of `τ` over `E^h` are as far from `z` as `τ`, since `z^p ∈ E^h`.
  have hconj : ∀ τ' ∈ ((minpoly (henselizationIn E) τ).map
      (algebraMap (henselizationIn E) (HahnSeries ℝ κ))).roots, absVal (z - τ') = absVal (z - τ) := by
    intro τ' hτ'
    have hc : IsConjRoot (henselizationIn E) τ τ' := isConjRoot_of_aeval_eq_zero hτF (by
      rw [aeval_def, ← eval_map]
      exact (mem_roots ((minpoly.monic hτF).map _).ne_zero).1 hτ')
    have hP := absVal_aeval_eq_of_isConjRoot_henselizationIn E hsep hc
      (X ^ p - C ⟨z ^ p, hEF hz⟩)
    simp only [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at hP
    have h1 : absVal (z - τ') ^ p = absVal (z - τ) ^ p := by
      rw [← map_pow, ← map_pow, sub_pow_expChar, sub_pow_expChar, ← absVal.map_neg, neg_sub,
        ← absVal.map_neg (z ^ p - τ ^ p), neg_sub]
      exact hP
    exact (pow_left_inj₀ zero_le zero_le (expChar_pos k p).ne').1 h1
  refine le_of_not_gt fun hlt => ?_
  rw [← distance_henselizationIn] at hlt
  exact not_isOpenDiscWitness p (E := henselizationIn E) (g := minpoly (henselizationIn E) τ)
    (Nat.not_dvd_of_pos_of_lt hn0 hn) ⟨zero_le.trans_lt hlt, minpoly.monic hτF,
      Nat.succ_le_of_lt hn0, fun τ' hτ' => (hconj τ' hτ').trans_lt hlt⟩

/-- **Proposition 15.3.7(3)**, minimal power approximations over the henselization: let `Ω` be algebraically closed and let `(a, j)` be a minimal power approximation of `U` over `E` at radius `ρ = dist(U, E)`. Then `dist(U, E^h) = ρ`, and `(a, j)` is a minimal power approximation of `U` over `E^h`. By (H1) every `c ∈ E^h` is within `ρ^(p^i)` of some `c' ∈ E`, so a level `i` approximant in `E^h` gives one in `E`. -/
theorem IsMinimalPowerApproximation.toHenselizationIn {p : ℕ}
    {E : IntermediateField k (HahnSeries ℝ κ)} {U a : HahnSeries ℝ κ} {j : ℕ}
    (h : IsMinimalPowerApproximation p E U (distance E U) a j) :
    distance (henselizationIn E) U = distance E U ∧
      IsMinimalPowerApproximation p (henselizationIn E) U (distance (henselizationIn E) U) a j := by
  obtain ⟨hρ, ⟨ha, haU⟩, hmin⟩ := h
  refine ⟨distance_henselizationIn, ?_⟩
  rw [distance_henselizationIn]
  refine ⟨hρ, ⟨le_henselizationIn E ha, haU⟩, fun i hi c ⟨hc, hcU⟩ => ?_⟩
  obtain ⟨c', hc', hcc'⟩ := exists_absVal_sub_lt_of_mem_henselizationIn hc (pow_pos hρ (p ^ i))
  refine hmin i hi c' ⟨hc', ?_⟩
  rw [← sub_add_sub_cancel _ c c']
  exact Valuation.map_add_lt _ hcU hcc'

/-- **Proposition 15.3.7(1)**, minimal power approximations keep elements of small degree away: let `Ω` be algebraically closed, `p` the characteristic exponent of `k`, and `(a, j)` a minimal power approximation of `U` over `E` at radius `ρ = dist(U, E)`. Every `τ` algebraic over `E` with `[E^h(τ) : E^h] < p^j` has `|U - τ| ≥ ρ`.

If `|U - τ| < ρ`, then `|τ^q - a| < ρ^q` for `q = p^j`. The minimal polynomial `g` of `τ` over `E^h` is `g_0(Y^(p^e))` with `g_0` separable, and `p^e ≤ deg g < q`. The roots of `g` are the `x` with `x^(p^e)` a conjugate of `τ^(p^e)` over `E^h`, so by (H3), applied to `Y^(q/p^e) - a`, `|x^q - a| = |τ^q - a| < ρ^q`, hence `|U - x| < ρ`. So `g` is an open disc witness for `U` over `E^h` of degree `p^i m` with `p ∤ m` and `i < j`, and Theorem 15.3.5 gives a level `i` approximant in `E^h`, against (3). The book uses the automorphisms of the algebraic closure of `E^h`; here (H3) is applied to the separable element `τ^(p^e)`. -/
theorem IsMinimalPowerApproximation.distance_le_absVal_sub (p : ℕ) [ExpChar k p]
    {E : IntermediateField k (HahnSeries ℝ κ)} {U a τ : HahnSeries ℝ κ} {j : ℕ}
    (h : IsMinimalPowerApproximation p E U (distance E U) a j) (hτ : IsIntegral E τ)
    (hdeg : Module.finrank (henselizationIn E) (IntermediateField.adjoin (henselizationIn E) {τ}) <
      p ^ j) :
    distance E U ≤ absVal (U - τ) := by
  have : ExpChar (HahnSeries ℝ κ) p :=
    expChar_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have hρ := h.1
  have haU := h.2.1.2
  obtain ⟨hdist, -, ⟨haF, -⟩, hmin⟩ := h.toHenselizationIn
  have hEF : E ≤ henselizationIn E := le_henselizationIn E
  have hτF : IsIntegral (henselizationIn E) τ :=
    ⟨_, (minpoly.monic hτ).map (IntermediateField.inclusion hEF : E →+* henselizationIn E), by
      rw [← aeval_def, aeval_map_inclusion]
      exact minpoly.aeval E τ⟩
  have hn0 : 0 < (minpoly (henselizationIn E) τ).natDegree := minpoly.natDegree_pos hτF
  have hn : (minpoly (henselizationIn E) τ).natDegree < p ^ j := by
    rwa [← IntermediateField.adjoin.finrank hτF]
  refine le_of_not_gt fun hlt => ?_
  rcases expChar_is_prime_or_one k p with hp | rfl
  swap
  · rw [one_pow] at hn
    omega
  have : ExpChar (henselizationIn E) p :=
    expChar_of_injective_algebraMap (algebraMap k (henselizationIn E)).injective p
  -- The separable contraction `g_0` of the minimal polynomial `g`, with `g = g_0(Y^(p^e))`.
  obtain ⟨g₀, hg₀, e, hexp⟩ := (minpoly.irreducible hτF).hasSeparableContraction p
  have hg₀irr : Irreducible g₀ :=
    of_irreducible_expand (pow_ne_zero e hp.ne_zero) (by rw [hexp]; exact minpoly.irreducible hτF)
  have hej : e < j := by
    refine (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt ?_ hn)
    rw [← hexp, natDegree_expand]
    exact Nat.le_mul_of_pos_left _ hg₀irr.natDegree_pos
  have hroot : ∀ x : HahnSeries ℝ κ,
      aeval x (minpoly (henselizationIn E) τ) = 0 → aeval (x ^ p ^ e) g₀ = 0 :=
    fun x hx => by rw [← expand_aeval, hexp]; exact hx
  have hsep : IsSeparable (henselizationIn E) (τ ^ p ^ e) :=
    hg₀.of_dvd (minpoly.dvd _ _ (hroot τ (minpoly.aeval _ τ)))
  -- `|τ^q - a| < ρ^q`.
  have hτa : absVal (τ ^ p ^ j - a) < distance E U ^ p ^ j := by
    have hUτ : absVal (U ^ p ^ j - τ ^ p ^ j) < distance E U ^ p ^ j := by
      rw [← sub_pow_expChar_pow, map_pow]
      exact pow_lt_pow_left₀ hlt zero_le (pow_ne_zero _ hp.ne_zero)
    rw [← sub_add_sub_cancel _ (U ^ p ^ j) a]
    exact Valuation.map_add_lt _ (by rw [Valuation.map_sub_swap]; exact hUτ) haU
  -- Every root `x` of `g` has `|U - x| < ρ`.
  have hq : p ^ j = p ^ e * p ^ (j - e) := by rw [← pow_add, Nat.add_sub_cancel' hej.le]
  have hfar : ∀ x : HahnSeries ℝ κ,
      aeval x (minpoly (henselizationIn E) τ) = 0 → absVal (U - x) < distance E U :=
    fun x hx => by
      have hc : IsConjRoot (henselizationIn E) (τ ^ p ^ e) (x ^ p ^ e) :=
        (minpoly.eq_of_irreducible hg₀irr (hroot τ (minpoly.aeval _ τ))).symm.trans
          (minpoly.eq_of_irreducible hg₀irr (hroot x hx))
      have hP := absVal_aeval_eq_of_isConjRoot_henselizationIn E hsep hc
        (X ^ p ^ (j - e) - C ⟨a, haF⟩)
      simp only [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at hP
      rw [← pow_mul, ← pow_mul, ← hq] at hP
      have h1 : absVal (U ^ p ^ j - x ^ p ^ j) < distance E U ^ p ^ j := by
        rw [← sub_add_sub_cancel _ a]
        exact Valuation.map_add_lt _ haU (by rw [Valuation.map_sub_swap, hP]; exact hτa)
      rw [← sub_pow_expChar_pow, map_pow] at h1
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (pow_ne_zero _ hp.ne_zero)).1 h1
  have hw : IsOpenDiscWitness (henselizationIn E) U (minpoly (henselizationIn E) τ) := by
    refine ⟨by rw [hdist]; exact hρ, minpoly.monic hτF, hn0, fun x hx => ?_⟩
    rw [hdist]
    refine hfar x ?_
    rw [aeval_def, ← eval_map]
    exact (mem_roots ((minpoly.monic hτF).map _).ne_zero).1 hx
  obtain ⟨i, m, hm, hgm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' p hp.ne_one
  have hij : i < j := by
    refine (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt ?_ hn)
    rw [hgm]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => hm (h0 ▸ dvd_zero p))
  obtain ⟨b, hb⟩ := exists_frobeniusBarycentre p hw hgm hm
  exact hmin i hij b hb

end Singularity.Monomialization
