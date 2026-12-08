/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.LaurentSeries
import Singularity.Charts.HahnField
import Singularity.Charts.RadiusPos
import Singularity.Flows.Translation

/-!
# The corank one point of Example 18.3.9

This file proves Step 1 of Example 18.3.9 of Volume 10, the distance from the point `y` to the algebraic closure of `k(x)`.

Let `κ` be a field, `k` a subfield, and `Ω = κ((x^ℝ))` the Hahn field with `|f| = exp(-ord f)`. Then `k(x)` embeds in `Ω` through its Laurent series (`Singularity.CorankOne.embed`). Let `ℓ_0 < ℓ_1 < ⋯` be primes and `q_m = 1 - 1/ℓ_m` (`Singularity.CorankOne.expo`). The point of the example is
`y = ∑_m x^{q_m}`,
the series `Singularity.CorankOne.tail κ hq 0`, where `tail κ hq N = ∑_{m ≥ N} x^{q_m}`. With the partial sums `c_N = ∑_{m < N} x^{q_m}` we have `y - c_N = tail κ hq N`, of order `q_N`, so `|y - c_N| = e^{-q_N}` decreases to `|x| = e^{-1}`.

Step 1 says that every root `α ∈ Ω` of a nonzero polynomial `P ∈ k(x)[Y]` has `|y - α| > |x|`. The book applies the fundamental inequality. Here the proof is direct. Take `N` with `deg P < ℓ_N` and suppose `|y - α| < |y - c_N|`. Then `w = α - c_N` has order `q_N`. The coefficients `b_j` of `P(c_N + Y)` have exponents in `(1/L)ℤ`, where `L = ℓ_0 ⋯ ℓ_{N-1}` (`Singularity.CorankOne.lattice`). The orders `ord(b_j) + j q_N` of the nonzero terms of `0 = P(α) = ∑_j b_j w^j` are pairwise distinct, since `ℓ_N` divides neither `L`, nor `ℓ_N - 1`, nor any `j - i` with `0 < |j - i| < ℓ_N`. So the sum is not zero, a contradiction. In particular `y` is transcendental over `k(x)`, and the translation along `y` has (F1) and (F4) at `|x|` by `Singularity.RatFuncTranslation.translation_lt` and `Singularity.RatFuncTranslation.translation_tendsto`.

## Main definitions

* `Singularity.CorankOne.tail`: the series `∑_{m ≥ N} x^{q_m}`.
* `Singularity.CorankOne.lattice`: the subring of series with exponents in `(1/L)ℤ`.
* `Singularity.CorankOne.embed`: the embedding of `k(x)` in `Ω`.

## Main results

* `Singularity.CorankOne.tail_zero_sub_partialSum`: `y - c_N = ∑_{m ≥ N} x^{q_m}`.
* `Singularity.CorankOne.tendsto_absVal_tail`: `|y - c_N|` tends to `|x|`.
* `Singularity.CorankOne.eval_ne_zero_of_lattice`: the distinct orders argument.
* `Singularity.CorankOne.absVal_tail_le`: a root `α` of `P` with `deg P < ℓ_N` has `|y - α| ≥ |y - c_N|`.
* `Singularity.CorankOne.absVal_x_lt`: Example 18.3.9(1), every root `α` of every nonzero `P` has `|y - α| > |x|`.
* `Singularity.CorankOne.eval₂_ne_zero`: `y` is transcendental over `k(x)`.
-/

open Polynomial HahnSeries Filter Topology NNReal

namespace Singularity

namespace CorankOne

open Charts

section Tail

variable (κ : Type*) [Field κ] {q : ℕ → ℝ} (hq : StrictMono q)

/-- The series `∑_{m ≥ N} x^{q_m}` of `Ω = κ((x^ℝ))`, for a strictly increasing sequence `q` of exponents. -/
noncomputable def tail (N : ℕ) : HahnSeries ℝ κ where
  coeff := (q '' Set.Ici N).indicator 1
  isPWO_support' :=
    ((Set.isPWO_of_wellQuasiOrderedLE (Set.Ici N)).image_of_monotone hq.monotone).mono
      Set.support_indicator_subset

/-- The partial sum `c_N = ∑_{m < N} x^{q_m}`. -/
noncomputable def partialSum (q : ℕ → ℝ) (N : ℕ) : HahnSeries ℝ κ :=
  ∑ m ∈ Finset.range N, single (q m) 1

variable {κ}

theorem coeff_tail (N : ℕ) (r : ℝ) : (tail κ hq N).coeff r = (q '' Set.Ici N).indicator 1 r :=
  rfl

theorem coeff_tail_self (N : ℕ) : (tail κ hq N).coeff (q N) = 1 :=
  Set.indicator_of_mem (Set.mem_image_of_mem q Set.self_mem_Ici) _

theorem tail_ne_zero (N : ℕ) : tail κ hq N ≠ 0 :=
  ne_zero_of_coeff_ne_zero (by rw [coeff_tail_self]; exact (one_ne_zero : (1 : κ) ≠ 0))

/-- The series `∑_{m ≥ N} x^{q_m}` has order `q_N`. -/
theorem order_tail (N : ℕ) : (tail κ hq N).order = q N := by
  refine le_antisymm
    (order_le_of_coeff_ne_zero (by rw [coeff_tail_self]; exact (one_ne_zero : (1 : κ) ≠ 0))) ?_
  have h : (tail κ hq N).coeff (tail κ hq N).order ≠ 0 :=
    fun h => tail_ne_zero hq N (coeff_order_eq_zero.1 h)
  rw [coeff_tail] at h
  obtain ⟨m, hm, he⟩ := Set.mem_of_indicator_ne_zero h
  rw [← he]
  exact hq.monotone hm

theorem tail_eq_single_add (N : ℕ) : tail κ hq N = single (q N) 1 + tail κ hq (N + 1) := by
  ext r
  rw [HahnSeries.coeff_add, coeff_tail, coeff_tail, HahnSeries.coeff_single]
  split_ifs with hr
  · subst hr
    rw [Set.indicator_of_mem (Set.mem_image_of_mem q Set.self_mem_Ici),
      Set.indicator_of_notMem, add_zero, Pi.one_apply]
    rintro ⟨m, hm, he⟩
    rw [hq.injective he, Set.mem_Ici] at hm
    omega
  · have key : r ∈ q '' Set.Ici N ↔ r ∈ q '' Set.Ici (N + 1) := by
      refine ⟨fun ⟨m, hm, he⟩ => ⟨m, ?_, he⟩, fun ⟨m, hm, he⟩ =>
        ⟨m, Set.mem_Ici.2 (Nat.le_of_succ_le hm), he⟩⟩
      rcases (Set.mem_Ici.1 hm).eq_or_lt with h | h
      · subst h
        exact absurd he.symm hr
      · exact h
    rw [zero_add]
    by_cases hm : r ∈ q '' Set.Ici N
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (key.1 hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt key.2 hm)]

/-- `y - c_N = ∑_{m ≥ N} x^{q_m}`. -/
theorem tail_zero_sub_partialSum (N : ℕ) : tail κ hq 0 - partialSum κ q N = tail κ hq N := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [partialSum, Finset.sum_range_succ, ← partialSum, ← sub_sub, ih, tail_eq_single_add hq N,
      add_sub_cancel_left]

end Tail

section Lattice

variable (κ : Type*) [Field κ]

/-- The subring of `Ω` of series whose exponents lie in `(1/L)ℤ`. -/
def lattice (L : ℕ) : Subring (HahnSeries ℝ κ) where
  carrier := {f | ∀ r ∈ f.support, ∃ n : ℤ, r * L = n}
  mul_mem' {a b} ha hb r hr := by
    obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_add.1 (HahnSeries.support_mul_subset hr)
    obtain ⟨n₁, h₁⟩ := ha s hs
    obtain ⟨n₂, h₂⟩ := hb t ht
    exact ⟨n₁ + n₂, by push_cast; rw [add_mul, h₁, h₂]⟩
  one_mem' r hr := ⟨0, by rw [HahnSeries.support_one, Set.mem_singleton_iff] at hr; simp [hr]⟩
  add_mem' {a b} ha hb r hr := (HahnSeries.support_add_subset a b hr).elim (ha r) (hb r)
  zero_mem' r hr := by simp at hr
  neg_mem' {a} ha r hr := ha r (by rwa [HahnSeries.support_neg] at hr)

variable {κ}

theorem single_mem_lattice {L : ℕ} {r : ℝ} (h : ∃ n : ℤ, r * L = n) (c : κ) :
    single r c ∈ lattice κ L := fun s hs => by
  rw [Set.mem_singleton_iff.1 (HahnSeries.support_single_subset hs)]
  exact h

/-- A polynomial with coefficients in a subring takes values in it at its points. -/
theorem eval_mem_of_coeff_mem {R : Type*} [CommRing R] {S : Subring R} {p : R[X]}
    (hp : ∀ n, p.coeff n ∈ S) {x : R} (hx : x ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact S.sum_mem fun i _ => S.mul_mem (hp i) (S.pow_mem hx i)

theorem absVal_eq_iff {f g : HahnSeries ℝ κ} : absVal f = absVal g ↔ f.orderTop = g.orderTop := by
  rw [le_antisymm_iff, absVal_le_iff, absVal_le_iff, le_antisymm_iff, and_comm]

/-- Example 18.3.9, Step 1, the distinct orders argument. Let `l` be a prime not dividing `L` and `w` of order `1 - 1/l`. A nonzero polynomial of degree less than `l` whose coefficients have exponents in `(1/L)ℤ` does not vanish at `w`: its terms `b_j w^j` have pairwise distinct orders. -/
theorem eval_ne_zero_of_lattice {L l : ℕ} (hl : l.Prime) (hlL : ¬ l ∣ L) {w : HahnSeries ℝ κ}
    (hw0 : w ≠ 0) (hw : w.order * l = l - 1) {Q : (HahnSeries ℝ κ)[X]} (hQ : Q ≠ 0)
    (hQL : ∀ j, Q.coeff j ∈ lattice κ L) (hdeg : Q.natDegree < l) : Q.eval w ≠ 0 := by
  classical
  have hp := Nat.prime_iff_prime_int.1 hl
  have key : ∀ i ∈ Q.support, ∀ j ∈ Q.support,
      absVal (Q.coeff i * w ^ i) = absVal (Q.coeff j * w ^ j) → i = j := by
    intro i hi j hj h
    have hi0 := mem_support_iff.1 hi
    have hj0 := mem_support_iff.1 hj
    rw [absVal_eq_iff, ← addVal_apply, ← addVal_apply, AddValuation.map_mul, AddValuation.map_mul,
      AddValuation.map_pow, AddValuation.map_pow,
      addVal_apply_of_ne hi0, addVal_apply_of_ne hj0, addVal_apply_of_ne hw0,
      ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_inj, nsmul_eq_mul, nsmul_eq_mul] at h
    obtain ⟨a, ha⟩ := hQL i _ (mt coeff_order_eq_zero.1 hi0)
    obtain ⟨b, hb⟩ := hQL j _ (mt coeff_order_eq_zero.1 hj0)
    have hint : (a * l + i * (l - 1) * L : ℤ) = b * l + j * (l - 1) * L := by
      have h' : ((a * l + i * (l - 1) * L : ℤ) : ℝ) = ((b * l + j * (l - 1) * L : ℤ) : ℝ) := by
        push_cast
        linear_combination (l : ℝ) * L * h - l * ha + l * hb - ((i : ℝ) - j) * L * hw
      exact_mod_cast h'
    have hdvd : (l : ℤ) ∣ ((i : ℤ) - j) * (((l : ℤ) - 1) * L) :=
      Dvd.intro (b - a) (by linear_combination -hint)
    have hil := (le_natDegree_of_mem_supp i hi).trans_lt hdeg
    have hjl := (le_natDegree_of_mem_supp j hj).trans_lt hdeg
    rcases hp.dvd_or_dvd hdvd with h1 | h1
    · obtain ⟨c, hc⟩ := h1
      rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
      · nlinarith
      · rw [hc0, mul_zero, sub_eq_zero] at hc
        exact_mod_cast hc
      · nlinarith
    · rcases hp.dvd_or_dvd h1 with h2 | h2
      · exact (hp.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub (dvd_refl (l : ℤ)) h2))).elim
      · exact absurd (Int.natCast_dvd_natCast.1 h2) hlL
  obtain ⟨j₀, hj₀, hmax⟩ := Q.support.exists_max_image (fun j => absVal (Q.coeff j * w ^ j))
    (nonempty_support_iff.2 hQ)
  rw [eval_eq_sum, Polynomial.sum_def]
  intro h0
  have h := Valuation.map_sum_eq_of_lt absVal hj₀ fun i hi =>
    lt_of_le_of_ne (hmax i (Finset.mem_sdiff.1 hi).1) fun h =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_singleton.2 (key i (Finset.mem_sdiff.1 hi).1 j₀ hj₀ h))
  rw [h0, map_zero, eq_comm, Valuation.zero_iff] at h
  exact mul_ne_zero (mem_support_iff.1 hj₀) (pow_ne_zero _ hw0) h

end Lattice

section Point

variable (κ : Type*) [Field κ] {k : Type*} [Field k] [Algebra k κ]

open scoped RatFunc in
/-- The embedding of `k(x)` in `Ω = κ((x^ℝ))`: a rational function goes to its Laurent series, with exponents read in `ℝ`. -/
noncomputable def embed : RatFunc k →+* HahnSeries ℝ κ :=
  (embDomainRingHom (Int.castAddHom ℝ) Int.cast_injective fun _ _ => by simp).comp
    ((algebraMap (RatFunc κ) (LaurentSeries κ)).comp
      (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k κ)) fun _ hp =>
        mem_nonZeroDivisors_of_ne_zero (Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hp))))

variable {κ}

/-- The image of `k(x)` has integer exponents. -/
theorem embed_mem_lattice (a : RatFunc k) (L : ℕ) : embed κ a ∈ lattice κ L := by
  intro r hr
  simp only [embed, RingHom.comp_apply] at hr
  obtain ⟨n, -, rfl⟩ := support_embDomain_subset hr
  exact ⟨n * L, by simp⟩

variable (ℓ : ℕ → ℕ)

/-- The exponent `q_m = 1 - 1/ℓ_m`. -/
noncomputable def expo (m : ℕ) : ℝ := 1 - (ℓ m : ℝ)⁻¹

variable {ℓ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)
include hprime

theorem expo_lt_one (m : ℕ) : expo ℓ m < 1 :=
  sub_lt_self 1 (inv_pos.2 (Nat.cast_pos.2 (hprime m).pos))

include hℓ

theorem expo_strictMono : StrictMono (expo ℓ) := fun a b hab =>
  sub_lt_sub_left ((inv_lt_inv₀ (Nat.cast_pos.2 (hprime b).pos) (Nat.cast_pos.2 (hprime a).pos)).2
    (Nat.cast_lt.2 (hℓ hab))) 1

/-- `|y - c_N| = e^{-q_N}` tends to `|x| = e^{-1}`. -/
theorem tendsto_absVal_tail :
    Tendsto (fun N => absVal (tail κ (expo_strictMono hℓ hprime) N)) atTop
      (𝓝 (absVal (single (1 : ℝ) (1 : κ)))) := by
  have h1 : Tendsto (expo ℓ) atTop (𝓝 1) := by
    show Tendsto (fun N => 1 - (ℓ N : ℝ)⁻¹) atTop (𝓝 1)
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hℓ.tendsto_atTop)).const_sub (1 : ℝ)
  have h2 := ((continuous_real_toNNReal.comp Real.continuous_exp).comp continuous_neg).tendsto 1
  have h10 : (1 : κ) ≠ 0 := one_ne_zero
  rw [absVal_of_ne_zero (single_ne_zero h10), order_single h10]
  refine (h2.comp h1).congr fun N => ?_
  rw [absVal_of_ne_zero (tail_ne_zero _ N), order_tail]
  rfl

/-- `L = ℓ_0 ⋯ ℓ_{N-1}` is prime to `ℓ_N`. -/
theorem not_dvd_prod (N : ℕ) : ¬ ℓ N ∣ ∏ m ∈ Finset.range N, ℓ m := by
  intro h
  obtain ⟨m, hm, hdvd⟩ := ((hprime N).prime.dvd_finsetProd_iff _).1 h
  exact (Finset.mem_range.1 hm).ne
    (hℓ.injective ((Nat.prime_dvd_prime_iff_eq (hprime N) (hprime m)).1 hdvd)).symm

omit hℓ in
/-- `c_N` has exponents in `(1/L)ℤ` for `L = ℓ_0 ⋯ ℓ_{N-1}`. -/
theorem partialSum_mem_lattice (N : ℕ) :
    partialSum κ (expo ℓ) N ∈ lattice κ (∏ m ∈ Finset.range N, ℓ m) := by
  refine Subring.sum_mem _ fun m hm => single_mem_lattice ?_ 1
  obtain ⟨K, hK⟩ := Finset.dvd_prod_of_mem ℓ hm
  have h0 : (ℓ m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hprime m).ne_zero
  refine ⟨((ℓ m : ℤ) - 1) * K, ?_⟩
  rw [hK, expo]
  push_cast
  field_simp

/-- Example 18.3.9, Step 1: a root `α` of `P` with `deg P < ℓ_N` has `|y - α| ≥ |y - c_N|`. -/
theorem absVal_tail_le {P : (RatFunc k)[X]} (hP : P ≠ 0) {N : ℕ} (hN : P.natDegree < ℓ N)
    {α : HahnSeries ℝ κ} (hα : α ∈ (P.map (embed κ)).roots) :
    absVal (tail κ (expo_strictMono hℓ hprime) N) ≤
      absVal (tail κ (expo_strictMono hℓ hprime) 0 - α) := by
  set hq := expo_strictMono hℓ hprime
  set c := partialSum κ (expo ℓ) N
  by_contra hlt
  rw [not_le] at hlt
  have hw : absVal (α - c) = absVal (tail κ hq N) := by
    rw [← tail_zero_sub_partialSum hq N] at hlt ⊢
    rw [show α - c = (tail κ hq 0 - c) - (tail κ hq 0 - α) by ring,
      Valuation.map_sub_eq_of_lt_left _ hlt]
  have hw0 : α - c ≠ 0 := by
    rw [← absVal.ne_zero_iff, hw, absVal.ne_zero_iff]
    exact tail_ne_zero hq N
  have hord : (α - c).order = expo ℓ N := by
    have h := absVal_eq_iff.1 hw
    rw [← order_eq_orderTop_of_ne_zero hw0, ← order_eq_orderTop_of_ne_zero (tail_ne_zero hq N),
      WithTop.coe_inj, order_tail] at h
    exact h
  have hP' : P.map (embed κ) ≠ 0 := Polynomial.map_ne_zero hP
  refine eval_ne_zero_of_lattice (hprime N) (not_dvd_prod hℓ hprime N) hw0 ?_
    (fun h => hP' ((taylor_eq_zero c _).1 h)) (fun j => ?_) (by rwa [natDegree_taylor, natDegree_map]) ?_
  · have h0 : (ℓ N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hprime N).ne_zero
    rw [hord, expo]
    field_simp
  · rw [taylor_coeff]
    refine eval_mem_of_coeff_mem (fun n => ?_) (partialSum_mem_lattice hprime N)
    rw [hasseDeriv_coeff, coeff_map]
    exact Subring.mul_mem _ (natCast_mem _ _) (embed_mem_lattice _ _)
  · rw [taylor_eval, sub_add_cancel]
    exact isRoot_of_mem_roots hα

/-- Example 18.3.9(1): every root `α ∈ Ω` of a nonzero `P ∈ k(x)[Y]` has `|y - α| > |x| = e^{-1}`. With `tendsto_absVal_tail`, the distance from `y` to the algebraic closure of `k(x)` is `|x|`, and it is not attained. -/
theorem absVal_x_lt {P : (RatFunc k)[X]} (hP : P ≠ 0) {α : HahnSeries ℝ κ}
    (hα : α ∈ (P.map (embed κ)).roots) :
    absVal (single (1 : ℝ) (1 : κ)) < absVal (tail κ (expo_strictMono hℓ hprime) 0 - α) := by
  refine lt_of_lt_of_le ?_ (absVal_tail_le hℓ hprime hP (N := P.natDegree + 1)
    ((Nat.lt_succ_self _).trans_le (hℓ.id_le _)) hα)
  rw [← not_le, absVal_le_iff, not_le, orderTop_single (one_ne_zero : (1 : κ) ≠ 0),
    ← order_eq_orderTop_of_ne_zero (tail_ne_zero _ _), order_tail, WithTop.coe_lt_coe]
  exact expo_lt_one hprime _

/-- Example 18.3.9(1): `y` is transcendental over `k(x)`. -/
theorem eval₂_ne_zero {P : (RatFunc k)[X]} (hP : P ≠ 0) :
    eval₂ (embed κ) (tail κ (expo_strictMono hℓ hprime) 0) P ≠ 0 := fun h => by
  have hα : tail κ (expo_strictMono hℓ hprime) 0 ∈ (P.map (embed κ)).roots :=
    (mem_roots (Polynomial.map_ne_zero hP)).2 (by rw [IsRoot, eval_map, h])
  have := absVal_x_lt hℓ hprime hP hα
  rw [sub_self, map_zero] at this
  exact not_lt_zero this

end Point

end CorankOne

end Singularity
