/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.LaurentSeries
import Singularity.Charts.HahnComplete
import Singularity.Charts.RadiusPos
import Singularity.Flows.TranslationPBasis
import Singularity.Valuation.HahnAlgClosed.Basic

/-!
# The corank one point of Example 18.3.9

This file proves Steps 1 and 4 of Example 18.3.9 of Volume 10 for the Hahn series point `y`: the distance from `y` to the algebraic closure of `k(x)`, and the translation along `y` as an approximate flow of radius `|x|`.

Let `κ` be a field, `k` a subfield, and `Ω = κ((x^ℝ))` the Hahn field with `|f| = exp(-ord f)`. Then `k(x)` embeds in `Ω` through its Laurent series (`Singularity.CorankOne.embed`). Let `ℓ_0 < ℓ_1 < ⋯` be primes and `q_m = 1 - 1/ℓ_m` (`Singularity.CorankOne.expo`). The point of the example is
`y = ∑_m x^{q_m}`,
the series `Singularity.CorankOne.tail κ hq 0`, where `tail κ hq N = ∑_{m ≥ N} x^{q_m}`. With the partial sums `c_N = ∑_{m < N} x^{q_m}` we have `y - c_N = tail κ hq N`, of order `q_N`, so `|y - c_N| = e^{-q_N}` decreases to `|x| = e^{-1}`.

Step 1 says that every root `α ∈ Ω` of a nonzero polynomial `P ∈ k(x)[Y]` has `|y - α| > |x|`. The book applies the fundamental inequality. Here the proof is direct. Take `N` with `deg P < ℓ_N` and suppose `|y - α| < |y - c_N|`. Then `w = α - c_N` has order `q_N`. The coefficients `b_j` of `P(c_N + Y)` have exponents in `(1/L)ℤ`, where `L = ℓ_0 ⋯ ℓ_{N-1}` (`Singularity.CorankOne.lattice`). The orders `ord(b_j) + j q_N` of the nonzero terms of `0 = P(α) = ∑_j b_j w^j` are pairwise distinct, since `ℓ_N` divides neither `L`, nor `ℓ_N - 1`, nor any `j - i` with `0 < |j - i| < ℓ_N`. So the sum is not zero, a contradiction. In particular `y` is transcendental over `k(x)`, and the translation along `y` has (F1) and (F4) at `|x|` by `Singularity.RatFuncTranslation.translation_lt` and `Singularity.RatFuncTranslation.translation_tendsto`.

Step 4 needs `κ` algebraically closed and `ℓ_m ≠ 0` in `k`. The partial sum `c_N` lies in `k(x)(u)` for `u = x^{1/L}`, a root of the separable polynomial `T^L - x`, so `c_N` is a simple root of its minimal polynomial `P` over `k(x)`. Every other root of `P` in `Ω` is `σ(c_N)` for an embedding `σ` of `k(x)(u)`, and `σ(u) = ζ u` with `ζ^L = 1`, so `ζ` is a constant (`Singularity.CorankOne.exists_eq_C_of_pow_eq_one`). Hence `c_N - σ(c_N)` has its exponents among `q_0, ..., q_{N-1}`, and `|y - σ(c_N)| = |c_N - σ(c_N)| > |y - c_N|` (`Singularity.CorankOne.exists_sharp_witness`). Since `|y - c_N|` tends to `|x|`, this is (F3) at `|x|` (`Singularity.CorankOne.exists_sharp`), and the translation is an approximate flow of radius `|x|` (`Singularity.CorankOne.translation_isApproximateFlow`, `Singularity.CorankOne.translation_radius`).

Step 5: if `k` is F-finite of characteristic `p`, the translation is polynomial on the `p`-basis `B_k ∪ {x, y}` (`Singularity.RatFuncTranslation.exists_isAbsolutePBasis_translate`), so it is an approximate additive flow of radius `|x|` (`Singularity.CorankOne.translation_isApproximateAdditiveFlow`).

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
* `Singularity.CorankOne.exists_sharp_witness`: the roots of the minimal polynomial of `c_N` other than `c_N` are farther from `y` than `c_N`.
* `Singularity.CorankOne.translation_isApproximateFlow`: Example 18.3.9(4), the translation along `y` is an approximate flow of radius `|x|`.
* `Singularity.CorankOne.translation_radius`: its radius is `|x|`.
* `Singularity.CorankOne.translation_isApproximateAdditiveFlow`: Example 18.3.9(5), the translation along `y` is an approximate additive flow of radius `|x|`.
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
  (embDomainRingHom (Int.castAddHom ℝ) (by simpa using Int.cast_injective)
    fun _ _ => by simp).comp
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

open scoped RatFunc in
/-- The image of `x ∈ k(x)` is the series `x`. -/
theorem embed_X : embed κ (RatFunc.X : RatFunc k) = single 1 1 := by
  have h : ∀ hφ, RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k κ)) hφ
      (RatFunc.X : RatFunc k) = RatFunc.X := fun hφ => by
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply, RatFunc.num_X, RatFunc.denom_X]
    simp
  simp only [embed, RingHom.comp_apply]
  erw [h]
  simp [embDomain_single]

/-- A finite sum of monomials `x^{q_m}` has its exponents among the `q_m`. -/
theorem support_sum_single_subset (s : Finset ℕ) (q : ℕ → ℝ) (b : ℕ → κ) :
    (∑ m ∈ s, single (q m) (b m)).support ⊆ q '' s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HahnSeries.support_add_subset _ _).trans (Set.union_subset
      (HahnSeries.support_single_subset.trans ?_) (ih.trans (Set.image_mono (by simp))))
    simp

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

section Sharp

variable {κ : Type*} [Field κ] [IsAlgClosed κ]

open scoped IntermediateField

/-- In `Ω`, every root of unity is a constant. -/
theorem exists_eq_C_of_pow_eq_one {ζ : HahnSeries ℝ κ} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    ∃ z : κ, ζ = HahnSeries.C z := by
  have hne : (X ^ n - Polynomial.C 1 : κ[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1
  have hroot : ζ ∈ ((X ^ n - Polynomial.C 1 : κ[X]).map HahnSeries.C).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hne), IsRoot, eval_map, eval₂_sub, eval₂_X_pow,
      eval₂_C, map_one, h, sub_self]
  rw [(IsAlgClosed.splits _).roots_map_of_injective HahnSeries.C_injective] at hroot
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hroot
  exact ⟨z, rfl⟩

variable {k : Type*} [Field k] [Algebra k κ] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ)
  (hprime : ∀ m, (ℓ m).Prime) (hchar : ∀ m, (ℓ m : k) ≠ 0)
include hchar

/-- Example 18.3.9, Step 4: `c_N` is a simple root of its minimal polynomial over `k(x)`, and every other root `α` has `|y - α| = e^{-q_m}` for some `m < N`, so it is farther from `y` than `c_N`. Each root is `σ(c_N)` for an embedding `σ` of `k(x)(u)`, `u = x^{1/L}`, and `σ(u) = ζ u` with `ζ` a constant root of unity. So `c_N - σ(c_N) = ∑_{m < N} (1 - ζ^{L q_m}) x^{q_m}` has order `q_m` for some `m < N`, less than `q_N`. -/
theorem exists_sharp_witness [DecidableEq (HahnSeries ℝ κ)] (N : ℕ) : ∃ P : (RatFunc k)[X], P ≠ 0 ∧
    partialSum κ (expo ℓ) N ∈ (P.map (embed κ)).roots ∧
    ∀ α ∈ (P.map (embed κ)).roots.erase (partialSum κ (expo ℓ) N),
      ∃ m < N, (tail κ (expo_strictMono hℓ hprime) 0 - α).orderTop = expo ℓ m := by
  let _ : Algebra (RatFunc k) (HahnSeries ℝ κ) := (embed κ).toAlgebra
  set hq := expo_strictMono hℓ hprime
  set L := ∏ m ∈ Finset.range N, ℓ m with hLdef
  set c := partialSum κ (expo ℓ) N
  set u : HahnSeries ℝ κ := single ((L : ℝ)⁻¹) 1
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => (hprime m).ne_zero
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL0
  have hu0 : u ≠ 0 := single_ne_zero (one_ne_zero : (1 : κ) ≠ 0)
  have huL : u ^ L = algebraMap (RatFunc k) (HahnSeries ℝ κ) RatFunc.X := by
    rw [single_pow, nsmul_eq_mul, mul_inv_cancel₀ hLR, one_pow]
    exact embed_X.symm
  have hpow : ∀ m ∈ Finset.range N,
      single (expo ℓ m) (1 : κ) = u ^ ((ℓ m - 1) * (L / ℓ m)) := fun m hm => by
    obtain ⟨K, hK⟩ := Finset.dvd_prod_of_mem ℓ hm
    have h0 : (ℓ m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hprime m).ne_zero
    have hK0 : (K : ℝ) ≠ 0 := by
      rintro h
      rw [Nat.cast_eq_zero.1 h, mul_zero] at hK
      exact hL0 hK
    have hK' : L = ℓ m * K := hK
    rw [single_pow, one_pow, nsmul_eq_mul, hK', Nat.mul_div_cancel_left _ (hprime m).pos,
      Nat.cast_mul, Nat.cast_sub (hprime m).one_le, Nat.cast_mul, expo]
    congr 1
    push_cast
    field_simp
  have hLk : ((L : ℕ) : RatFunc k) ≠ 0 := by
    rw [hLdef, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun m _ => by
      rw [← map_natCast (algebraMap k (RatFunc k))]
      exact (_root_.map_ne_zero _).2 (hchar m)
  have hu_root : aeval u (X ^ L - Polynomial.C (RatFunc.X : RatFunc k)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, huL, sub_self]
  have hu_int : IsIntegral (RatFunc k) u :=
    ⟨_, monic_X_pow_sub_C _ hL0, by rw [← aeval_def, hu_root]⟩
  have hu_sep : IsSeparable (RatFunc k) u :=
    (separable_X_pow_sub_C _ hLk RatFunc.X_ne_zero).of_dvd (minpoly.dvd _ _ hu_root)
  have hc : c ∈ (RatFunc k)⟮u⟯ := IntermediateField.sum_mem _ fun m hm =>
    hpow m hm ▸ pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _
  have hc_sep : IsSeparable (RatFunc k) c := by
    have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).2 hu_sep
    have h := Algebra.IsSeparable.isSeparable (RatFunc k) (⟨c, hc⟩ : (RatFunc k)⟮u⟯)
    rwa [IsSeparable, IntermediateField.minpoly_eq] at h
  have hc_int := hc_sep.isIntegral
  have hG0 := minpoly.ne_zero hc_int
  refine ⟨minpoly (RatFunc k) c, hG0, mem_aroots.2 ⟨hG0, minpoly.aeval _ _⟩, fun α hα => ?_⟩
  obtain ⟨hne, hαr⟩ := (Multiset.Nodup.mem_erase_iff (nodup_roots (Polynomial.Separable.map hc_sep))).1 hα
  have hαa : aeval α (minpoly (RatFunc k) c) = 0 := by
    rw [aeval_def, ← eval_map]
    exact isRoot_of_mem_roots hαr
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval
    (K := HahnSeries ℝ κ) (fun s hs => ⟨(Set.mem_singleton_iff.1 hs) ▸ hu_int,
      IsAlgClosed.splits _⟩) hc hαa
  set u' : (RatFunc k)⟮u⟯ := ⟨u, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hσu : (σ u' / u) ^ L = 1 := by
    rw [div_pow, ← map_pow, show u' ^ L = algebraMap (RatFunc k) _ RatFunc.X from
      Subtype.ext (by simpa using huL), AlgHom.commutes, ← huL, div_self (pow_ne_zero _ hu0)]
  obtain ⟨z, hz⟩ := exists_eq_C_of_pow_eq_one hL0 hσu
  have hσu' : σ u' = HahnSeries.C z * u := by rw [← hz, div_mul_cancel₀ _ hu0]
  have hα : α = ∑ m ∈ Finset.range N, single (expo ℓ m) (z ^ ((ℓ m - 1) * (L / ℓ m))) := by
    rw [← hσ, show (⟨c, hc⟩ : (RatFunc k)⟮u⟯) =
      ∑ m ∈ Finset.range N, u' ^ ((ℓ m - 1) * (L / ℓ m)) from
        Subtype.ext (by push_cast; exact Finset.sum_congr rfl hpow), map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_pow, hσu', mul_pow, ← hpow m hm, ← map_pow, HahnSeries.C_apply, single_mul_single,
      zero_add, mul_one]
  have hd : c - α ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hsupp : (c - α).support ⊆ expo ℓ '' (Finset.range N) := by
    rw [sub_eq_add_neg]
    refine (HahnSeries.support_add_subset _ _).trans (Set.union_subset
      (support_sum_single_subset _ _ _) ?_)
    rw [HahnSeries.support_neg, hα]
    exact support_sum_single_subset _ _ _
  obtain ⟨m, hm, hme⟩ := hsupp (fun h => hd (coeff_order_eq_zero.1 h))
  have hlt : absVal (tail κ hq N) < absVal (c - α) := by
    rw [← not_le, absVal_le_iff, not_le, ← order_eq_orderTop_of_ne_zero hd,
      ← order_eq_orderTop_of_ne_zero (tail_ne_zero hq N), order_tail, WithTop.coe_lt_coe, ← hme]
    exact hq (Finset.mem_range.1 hm)
  refine ⟨m, Finset.mem_range.1 hm, ?_⟩
  rw [show tail κ hq 0 - α = (tail κ hq 0 - c) + (c - α) by ring, absVal_eq_iff.1
    (Valuation.map_add_eq_of_lt_right _ (by rwa [tail_zero_sub_partialSum])),
    ← order_eq_orderTop_of_ne_zero hd, hme]

/-- Example 18.3.9, Step 4, condition (F3): for each `Λ₁ > |x|` some nonzero `P ∈ k(x)[Y]` has a root `α₀` with `|y - α₀| ≤ Λ₁` strictly nearer to `y` than its other roots. -/
theorem exists_sharp [DecidableEq (HahnSeries ℝ κ)] {Λ₁ : ℝ≥0} (hΛ : absVal (single (1 : ℝ) (1 : κ)) < Λ₁) :
    ∃ P : (RatFunc k)[X], P ≠ 0 ∧ ∃ α₀ ∈ (P.map (embed κ)).roots,
      absVal (tail κ (expo_strictMono hℓ hprime) 0 - α₀) ≤ Λ₁ ∧
      ∀ α ∈ (P.map (embed κ)).roots.erase α₀,
        absVal (tail κ (expo_strictMono hℓ hprime) 0 - α₀) <
          absVal (tail κ (expo_strictMono hℓ hprime) 0 - α) := by
  obtain ⟨N, hN⟩ := ((tendsto_absVal_tail hℓ hprime).eventually (gt_mem_nhds hΛ)).exists
  obtain ⟨P, hP, hc, hfar⟩ := exists_sharp_witness (κ := κ) hℓ hprime hchar N
  refine ⟨P, hP, _, hc, ?_, fun α hα => ?_⟩ <;> rw [tail_zero_sub_partialSum]
  · exact hN.le
  · obtain ⟨m, hm, hme⟩ := hfar α hα
    rw [← not_le, absVal_le_iff, not_le, hme, ← order_eq_orderTop_of_ne_zero (tail_ne_zero _ N),
      order_tail, WithTop.coe_lt_coe]
    exact expo_strictMono hℓ hprime hm

/-- Example 18.3.9(4): the translation along `y` is an approximate flow of radius `|x| = e^{-1}` on `k(x)(y)`. -/
theorem translation_isApproximateFlow :
    IsApproximateFlow (absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) fun _ hP => eval₂_ne_zero hℓ hprime hP))
      RatFuncTranslation.translate (absVal (single (1 : ℝ) (1 : κ))) := by
  classical
  exact RatFuncTranslation.translation_isApproximateFlow _ (absVal_single_pos 1)
    (fun _ hP _ hα => absVal_x_lt hℓ hprime hP hα) fun _ hΛ => exists_sharp hℓ hprime hchar hΛ

/-- Example 18.3.9: the radius of the translation along `y` is `|x| = e^{-1}`. -/
theorem translation_radius :
    RatFuncTranslation.translation.radius (absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) fun _ hP => eval₂_ne_zero hℓ hprime hP)) =
      absVal (single (1 : ℝ) (1 : κ)) := by
  classical
  exact RatFuncTranslation.translation_radius _ (absVal_single_pos 1)
    (fun _ hP _ hα => absVal_x_lt hℓ hprime hP hα) fun _ hΛ => exists_sharp hℓ hprime hchar hΛ

/-- Example 18.3.9(5): if `k` is F-finite of characteristic `p`, the translation along `y` is an approximate additive flow of radius `|x| = e^{-1}` on `k(x)(y)`. It is polynomial on the `p`-basis `B_k ∪ {x, y}`. -/
theorem translation_isApproximateAdditiveFlow {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) :
    IsApproximateAdditiveFlow p (absVal.comap (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) fun _ hP => eval₂_ne_zero hℓ hprime hP))
      RatFuncTranslation.translate (absVal (single (1 : ℝ) (1 : κ))) := by
  classical
  exact RatFuncTranslation.translation_isApproximateAdditiveFlow _
    (RatFuncTranslation.isFFiniteField_ratFunc hk) (absVal_single_pos 1)
    (fun _ hP _ hα => absVal_x_lt hℓ hprime hP hα) fun _ hΛ => exists_sharp hℓ hprime hchar hΛ

end Sharp

end CorankOne

end Singularity
