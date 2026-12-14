/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Singularity.Monomialization.PBasis.Basic
import Singularity.Statements.Monomialization

/-!
# The field of Laurent series over the prime field

Remark 17.6.5 and Exercise 17.8.15 of Volume 10 of the handbook. The field `𝔽_p((t))` is F-finite, but it is not finitely generated over any perfect subfield. So Corollary 17.6.4 does not reach it, and it satisfies the hypotheses of Question 25.2.4 (`QuestionMonomializationFFinite`): the question is not vacuous.

## Main results

* `Singularity.Monomialization.LaurentExample.isFFiniteField`: `𝔽_p((t))` is F-finite. Every Laurent series is `∑_{j < 2p} t^j y_j^p`, from the decomposition of a power series by the residues of its exponents modulo `p` (`powerSeries_eq_sum`).
* `Singularity.Monomialization.LaurentExample.eq_C_coeff_zero_of_mem`: every element of a perfect subfield of `𝔽_p((t))` is a constant. Its order is divisible by every power of `p` (`pow_dvd_order_of_mem`), so it is `0`.
* `Singularity.Monomialization.LaurentExample.not_isFunctionField`: `𝔽_p((t))` is not finitely generated over any perfect subfield. A perfect subfield is finite, a field finitely generated over a countable field is countable, and `𝔽_p((t))` is uncountable.
* `Singularity.Monomialization.LaurentExample.monomializationRatRank_of_question`: Question 25.2.4 gives Statement `M_n(𝔽_p((t)))` in the form of the book.

## Choices

The book shows that a perfect subfield lies in `⋂_m 𝔽_p((t^{p^m}))`. The proof here uses the order of a Laurent series instead: an element `x ≠ 0` of a perfect subfield is a `p^m`-th power for every `m`, so `p^m` divides the order of `x`, and the order is `0`. Applied to `x - x_0`, whose coefficient at `0` vanishes, this shows `x = x_0`.
-/

open HahnSeries PowerSeries

namespace Singularity.Monomialization

namespace LaurentExample

variable (p : ℕ) [hp : Fact p.Prime]

/-- The field `𝔽_p((t))` has characteristic `p`. -/
instance charP : CharP (LaurentSeries (ZMod p)) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (LaurentSeries (ZMod p))).injective p

/-- The series `g_i = ∑_n g_{pn+i} X^n`, which collects the terms of `g` whose exponent is `i` modulo `p`. -/
noncomputable def part (g : PowerSeries (ZMod p)) (i : ℕ) : PowerSeries (ZMod p) :=
  mk fun n => coeff (p * n + i) g

variable {p}

/-- Over `𝔽_p`, the `p`-th power of a power series `f(X)` is `f(X^p)`. -/
theorem expand_eq_pow (f : PowerSeries (ZMod p)) : expand p hp.out.ne_zero f = f ^ p := by
  simpa [ZMod.frobenius_zmod] using map_frobenius_expand p hp.out.ne_zero (f := f)

/-- A power series over `𝔽_p` is `g = ∑_{i < p} X^i g_i^p`. -/
theorem powerSeries_eq_sum (g : PowerSeries (ZMod p)) :
    g = ∑ i ∈ Finset.range p, X ^ i * part p g i ^ p := by
  ext m
  simp_rw [← expand_eq_pow]
  rw [map_sum, Finset.sum_eq_single (m % p)]
  · rw [coeff_X_pow_mul', ite_eq_left (Nat.mod_le m p), coeff_expand,
      ite_eq_left (Nat.dvd_sub_mod m), part, coeff_mk, Nat.mul_div_cancel' (Nat.dvd_sub_mod m),
      Nat.sub_add_cancel (Nat.mod_le m p)]
  · intro i hi hne
    rw [coeff_X_pow_mul']
    split_ifs with him
    · rw [coeff_expand, ite_eq_right]
      intro hdvd
      have h : i % p = m % p := (Nat.modEq_iff_dvd' him).2 hdvd
      exact hne (by rw [← h, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)])
    · rfl
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt m hp.out.pos)) h

variable (p) in
/-- **Remark 17.6.5.** The field `𝔽_p((t))` is F-finite: the series `t^j`, `0 ≤ j < 2p`, span it over `𝔽_p((t))^p`. -/
theorem isFFiniteField : IsFFiniteField (LaurentSeries (ZMod p)) p := by
  classical
  rw [isFFiniteField_iff_finite]
  let T : Finset (LaurentSeries (ZMod p)) :=
    (Finset.range (2 * p)).image fun j : ℕ => single (j : ℤ) 1
  refine ⟨⟨T, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  obtain ⟨q, r, hrp, ho⟩ : ∃ q : ℤ, ∃ r : ℕ, r < p ∧ x.order = r + p * q := by
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have h1 := Int.emod_nonneg x.order hp0.ne'
    have h2 := Int.emod_lt_of_pos x.order hp0
    have h3 := Int.emod_def x.order p
    refine ⟨x.order / p, (x.order % p).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h1]
    linarith
  set y : ℕ → LaurentSeries (ZMod p) := fun i =>
    single q 1 * ofPowerSeries ℤ (ZMod p) (part p x.powerSeriesPart i) with hy
  have hx : x = ∑ i ∈ Finset.range p, single ((r + i : ℕ) : ℤ) 1 * y i ^ p := by
    have h1 := LaurentSeries.single_order_mul_powerSeriesPart x
    rw [powerSeries_eq_sum x.powerSeriesPart] at h1
    refine h1.symm.trans ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : x.order + (i : ℤ) = ((r + i : ℕ) : ℤ) + p • q := by
      rw [ho, nsmul_eq_mul]
      push_cast
      ring
    rw [hy, map_mul, ofPowerSeries_X_pow, map_pow, mul_pow, single_pow, one_pow, ← mul_assoc,
      ← mul_assoc, single_mul_single, single_mul_single, he]
  rw [hx]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hmem : (single ((r + i : ℕ) : ℤ) 1 : LaurentSeries (ZMod p)) ∈ (T : Set _) :=
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨r + i, Finset.mem_range.2 (by
      have := Finset.mem_range.1 hi; omega), rfl⟩)
  have h := Submodule.smul_mem _ (⟨y i ^ p, RingHom.mem_range_self (frobenius _ p) (y i)⟩ :
    (frobenius (LaurentSeries (ZMod p)) p).range) (Submodule.subset_span hmem)
  rw [Subring.smul_def, smul_eq_mul, mul_comm] at h
  exact h

/-- The order of a power of a nonzero Laurent series over a field. -/
theorem order_pow_of_ne_zero {R : Type*} [Field R] {x : LaurentSeries R} (hx : x ≠ 0) :
    ∀ n : ℕ, (x ^ n).order = n • x.order
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, succ_nsmul, order_mul_of_ne_zero
      (mul_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero n hx)) (leadingCoeff_ne_zero.2 hx)),
      order_pow_of_ne_zero hx n]

/-- The order of a nonzero element of a perfect subfield of `𝔽_p((t))` is divisible by `p^m` for every `m`, since the element is a `p^m`-th power in the subfield. -/
theorem pow_dvd_order_of_mem {F : Subfield (LaurentSeries (ZMod p))} [PerfectField F] :
    ∀ (m : ℕ) {x : LaurentSeries (ZMod p)}, x ∈ F → x ≠ 0 → (p : ℤ) ^ m ∣ x.order
  | 0, _, _, _ => by rw [pow_zero]; exact one_dvd _
  | m + 1, x, hxF, hx0 => by
    have : CharP F p := (algebraMap F (LaurentSeries (ZMod p))).charP
      (algebraMap F (LaurentSeries (ZMod p))).injective p
    obtain ⟨z, hz⟩ := surjective_frobenius F p ⟨x, hxF⟩
    have hzx : (z : LaurentSeries (ZMod p)) ^ p = x := by
      simpa [frobenius_def] using congrArg Subtype.val hz
    have hz0 : (z : LaurentSeries (ZMod p)) ≠ 0 := by
      rintro h
      rw [h, zero_pow hp.out.ne_zero] at hzx
      exact hx0 hzx.symm
    rw [← hzx, order_pow_of_ne_zero hz0, nsmul_eq_mul, pow_succ']
    exact mul_dvd_mul_left _ (pow_dvd_order_of_mem m z.2 hz0)

/-- A nonzero element of a perfect subfield of `𝔽_p((t))` has order `0`. -/
theorem order_eq_zero_of_mem {F : Subfield (LaurentSeries (ZMod p))} [PerfectField F]
    {x : LaurentSeries (ZMod p)} (hxF : x ∈ F) (hx0 : x ≠ 0) : x.order = 0 := by
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (pow_dvd_order_of_mem x.order.natAbs hxF hx0) ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self hp.out.one_lt

/-- **Remark 17.6.5.** Every element of a perfect subfield of `𝔽_p((t))` is a constant. -/
theorem eq_C_coeff_zero_of_mem {F : Subfield (LaurentSeries (ZMod p))} [PerfectField F]
    {x : LaurentSeries (ZMod p)} (hxF : x ∈ F) : x = HahnSeries.C (x.coeff 0) := by
  have hC : (HahnSeries.C (x.coeff 0) : LaurentSeries (ZMod p)) ∈ F := by
    rw [← ZMod.natCast_zmod_val (x.coeff 0), map_natCast]
    exact natCast_mem F _
  by_contra hne
  have hy : x - HahnSeries.C (x.coeff 0) ≠ 0 := sub_ne_zero.2 hne
  apply leadingCoeff_ne_zero.2 hy
  rw [leadingCoeff_eq, order_eq_zero_of_mem (sub_mem hxF hC) hy, HahnSeries.coeff_sub,
    HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]

/-- A perfect subfield of `𝔽_p((t))` is countable: it consists of constants. -/
theorem countable_of_perfectField (F : Subfield (LaurentSeries (ZMod p))) [PerfectField F] :
    Countable F := by
  have h : (F : Set (LaurentSeries (ZMod p))) ⊆ Set.range fun r : ZMod p => HahnSeries.C r :=
    fun x hx => ⟨x.coeff 0, (eq_C_coeff_zero_of_mem hx).symm⟩
  exact ((Set.countable_range _).mono h).to_subtype

variable (p) in
/-- The field `𝔽_p((t))` is uncountable: it contains the power series, which are the sequences in `𝔽_p`. -/
instance uncountable : Uncountable (LaurentSeries (ZMod p)) := by
  have : Uncountable (ℕ → ZMod p) := uncountable_iff_forall_not_surjective.2 fun f hf => by
    obtain ⟨n, hn⟩ := hf fun n => f n n + 1
    have h := congrFun hn n
    simp at h
  refine Function.Injective.uncountable (f := fun a : ℕ → ZMod p =>
    ofPowerSeries ℤ (ZMod p) (mk a)) fun a b h => funext fun n => ?_
  simpa using congrArg (PowerSeries.coeff n) (ofPowerSeries_injective h)

variable (p) in
/-- **Remark 17.6.5 and Exercise 17.8.15.** The field `𝔽_p((t))` is not finitely generated over any perfect subfield. -/
theorem not_isFunctionField (F : Subfield (LaurentSeries (ZMod p))) [PerfectField F] :
    ¬ IsFunctionField F (LaurentSeries (ZMod p)) := by
  rintro ⟨S, hS⟩
  have := countable_of_perfectField F
  have hle := IntermediateField.cardinalMk_adjoin_le F (S : Set (LaurentSeries (ZMod p)))
  rw [hS, Cardinal.mk_congr IntermediateField.topEquiv.toEquiv] at hle
  refine (Cardinal.aleph0_lt_mk (α := LaurentSeries (ZMod p))).not_ge (hle.trans ?_)
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

variable (p) in
/-- **Remark 17.6.5.** The field `𝔽_p((t))` satisfies the hypotheses of Question 25.2.4: it is F-finite and not finitely generated over any perfect subfield. So the question is not vacuous. -/
theorem isFFiniteField_and_not_isFunctionField :
    IsFFiniteField (LaurentSeries (ZMod p)) p ∧
      ∀ F : Subfield (LaurentSeries (ZMod p)), PerfectField F →
        ¬ IsFunctionField F (LaurentSeries (ZMod p)) :=
  ⟨isFFiniteField p, fun F _ => not_isFunctionField p F⟩

variable (p) in
/-- **Remark 17.6.5.** Question 25.2.4 gives Statement `M_n(𝔽_p((t)))` in the form of the book. -/
theorem monomializationRatRank_of_question {n : ℕ} (hQ : QuestionMonomializationFFinite.{0} p n) :
    RankOneMonomializationRatRankOver (LaurentSeries (ZMod p)) n :=
  hQ _ (isFFiniteField p) (isFFiniteField_and_not_isFunctionField p).2

end LaurentExample

end Singularity.Monomialization
