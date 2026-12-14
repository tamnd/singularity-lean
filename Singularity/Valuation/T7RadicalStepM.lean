/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7GoodRing
import Singularity.Valuation.T7ClassClosure
import Singularity.Valuation.T2Transfer

/-!
# The ramified radical step keeps the property M (Target T7)

This module is part of the Lean work on Target T7 of the milestone S14 (issue #685, Level 7, boxes A5 and B7). It proves the named statement `Singularity.PropertyMRamifiedRadicalStep` of `Singularity.T7PropertyMStep` with no hypothesis. This is Volume 9, Theorem 11.31.6 of the handbook, part 1, for `s = 1` and `ℓ = p`, with Proposition 11.31.4 (the property M and the property MG). Before this module the statement was proved only from `Singularity.T3Assembly.RationalM` (`Singularity.T7RamifiedStep.propertyMRamifiedRadicalStep_of_rationalM`) or from the quoted input `LimitStepFactsRF` (`Singularity.T7CaseRCited`). The proof here uses neither.

The setting is the setting of Section 3.50 of the handbook: `k` is an algebraically closed field of characteristic `p`, `K` is a function field over `k` of transcendence degree `m + 1`, and `V` is a valuation of `K/k` of rank 1 with residue field `k` and rational rank `m`. The field `L = K(z)` has `z ^ p = g`, and `v(g)` is not the value of a `p`-th power.

## Main results

* `Singularity.T7RadicalStepM.exists_isGoodRing_isUnitMonomial`: the chart with coefficients. For a finite set `C ⊆ K` of nonzero elements, `L` has a good ring `A` on which `z` and each `c ∈ C` are a unit times a Laurent monomial in the parameters.
* `Singularity.T7RadicalStepM.eq_of_valuation_eq`: two terms `c z ^ i` and `c' z ^ j` with `i, j < p` have distinct values if `i ≠ j`.
* `Singularity.T7RadicalStepM.exists_sum_eq_mul`: a sum of terms with distinct values is its leading term times a unit.
* `Singularity.T7RadicalStepM.hasPropertyM_of_pow_eq`: the field `L` has the property M.
* `Singularity.T7RadicalStepM.propertyMRamifiedRadicalStep`: **boxes A5 and B7**, the named statement `PropertyMRamifiedRadicalStep p r` for each prime `p`.
* `Singularity.T7RadicalStepM.propertyMPthRootStepRamified`: case R of the step of Target T7 keeps the property M (Proposition 2.8.17, box A5, first part).
* `Singularity.T7RadicalStepM.propertyMPthRootStep_iff_defect`: the form M of Target T7 holds if and only if it holds in case D (Theorem 11.8.7).

## The proof

Let `S` be a finite set of nonzero elements of `L`. By Lemma 5.9.3 (`Singularity.T2Transfer.hasPropertyM_of_forall_finset`) it is sufficient to find a state of `L` in which each element of `S` is a monomial and `S` is totally ordered by divisibility.

1. **The terms.** Each `y ∈ S` is `∑_{i < p} c_i z ^ i` with `c_i ∈ K`. The nonzero terms `c_i z ^ i` of `y` have distinct values. If `v(c_i z ^ i) = v(c_j z ^ j)` with `0 < j - i < p`, then Bezout gives `v(z) = v(b)` for some `b ∈ K`, and `v(g) = v(b ^ p)`.
2. **The chart.** Lemma 3.50.6 (`Singularity.T7GoodRing.exists_isGoodRing_of_hasPropertyM`) gives a good ring of `K` on which `g` and each coefficient `c_i` is a unit times a monomial. The chart of Lemma 3.50.10 (`Singularity.T7RamifiedStep.exists_isGoodRing_of_pow_eq`) gives a good ring `A` of `L`, on which `z`, the parameters of `K` and so each term `c_i z ^ i` are a unit times a monomial.
3. **The terms in one ring.** Lemma 3.50.6 over the state of `A` (`Singularity.T7GoodRing.exists_isGoodRing_of_isState`) gives a good ring `B ⊇ A`. Each term and each quotient of two terms is a unit of `B` times a monomial, with exponents at least 0 if its value is at most 1.
4. **The leading term.** Values are written in the multiplicative notation of Lean. Let `T` be the term of `y` of largest value. Then `y = T e` with `e = 1 + ∑ T' / T`, and each `T' / T` lies in the maximal ideal of `B`. So `e` is a unit of `B`, and `y` is a monomial of `B`.
5. **Divisibility.** Let `y = T e` and `y' = T' e'` with `v(y') ≤ v(y)`. Then `v(T' / T) ≤ 1`, so `T' / T ∈ B`, and `y' / y = (T' / T)(e' / e) ∈ B`.

The proof does not use Proposition 3.50.5, Proposition 3.50.7 or Theorem 3.47.2. So it needs neither `RationalM` nor `LimitStepFactsRF`.

## Case D

This file does not prove case D of the step of Target T7 (`Singularity.PropertyMPthRootStepDefect`), the defect case. It is solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields, and proved in Lean in `Singularity.Valuation.T7OpenProblems` (`Singularity.T7OpenProblems.propertyMPthRootStepDefect_holds`).

## References

* The handbook, Volume 9, Section 3.50 (Lemma 3.50.6 and Lemma 3.50.10), Lemma 5.9.3, Proposition 11.31.4 and Theorem 11.31.6.
-/

open IsLocalRing Polynomial

universe u

namespace Singularity

namespace T7RadicalStepM

open T2ChartStep T7RamifiedStep

/-! ### The leading term of a sum -/

section Leading

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {W : ValuationSubring L}

/-- A Laurent monomial with exponents at least 0 in elements of `A` lies in `A`. -/
theorem laurentMonomial_mem {ι : Type*} [Fintype ι] {A : Subalgebra k L} (x : ι → A)
    {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i) : laurentMonomial (fun i => (x i : L)) a ∈ A := by
  rw [Singularity.laurentMonomial]
  refine Subalgebra.prod_mem A fun i _ => ?_
  rw [← Int.toNat_of_nonneg (ha i), zpow_natCast]
  exact Subalgebra.pow_mem A (x i).2 _

/-- **The leading term.** Let `B` be a subalgebra of `L`. Let `ψ = ∑_{i ∈ s} T_i` be a sum of nonzero terms with distinct values, and suppose that each quotient `T_i / T_j` of value at most 1 lies in `B`. Then there are `i₀ ∈ s` and `e ∈ B` of value 1 with `ψ = T_{i₀} e`. -/
theorem exists_sum_eq_mul {B : Subalgebra k L}
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {T : ι → L} (hT0 : ∀ i ∈ s, T i ≠ 0)
    (hTv : ∀ i ∈ s, ∀ j ∈ s, W.valuation (T i) = W.valuation (T j) → i = j)
    (hTB : ∀ i ∈ s, ∀ j ∈ s, W.valuation (T i / T j) ≤ 1 → T i / T j ∈ B) :
    ∃ i₀ ∈ s, ∃ e ∈ B, W.valuation e = 1 ∧ ∑ i ∈ s, T i = T i₀ * e := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => W.valuation (T i)) hs
  have hT₀ := hT0 i₀ hi₀
  have hv₀ : W.valuation (T i₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr hT₀
  have hle : ∀ i ∈ s, W.valuation (T i / T i₀) ≤ 1 := by
    intro i hi
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr hv₀)]
    exact hmax i hi
  refine ⟨i₀, hi₀, ∑ i ∈ s, T i / T i₀,
    Subalgebra.sum_mem B fun i hi => hTB i hi i₀ hi₀ (hle i hi), ?_, ?_⟩
  · rw [← Finset.add_sum_erase s _ hi₀, div_self hT₀]
    refine Valuation.map_one_add_of_lt _ ?_
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
    refine lt_of_le_of_ne (hle i his) fun h => hne (hTv i his i₀ hi₀ ?_)
    rwa [map_div₀, div_eq_one_iff_eq hv₀] at h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hT₀]

end Leading

/-! ### The terms of a radical extension -/

section Terms

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The basis of powers.** Let `z ^ p = g` and `L = K[z]` with `p ≠ 0`. Each element of `L` is a sum `∑_{i < p} c_i z ^ i` with `c_i ∈ K`. -/
theorem exists_eq_sum_pow {p : ℕ} (hp : p ≠ 0) {g : K} {z : L} (hz : z ^ p = algebraMap K L g)
    (hL : Algebra.adjoin K {z} = ⊤) (y : L) :
    ∃ c : ℕ → K, y = ∑ i ∈ Finset.range p, algebraMap K L (c i) * z ^ i := by
  have hy : y ∈ Algebra.adjoin K {z} := hL ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).mp hy
  have hq : (X ^ p - C g : K[X]).Monic := monic_X_pow_sub_C g hp
  have hqdeg : (X ^ p - C g : K[X]).natDegree = p := natDegree_X_pow_sub_C
  have hq1 : (X ^ p - C g : K[X]) ≠ 1 := fun h => by
    rw [h, natDegree_one] at hqdeg
    exact hp hqdeg.symm
  have hqz : aeval z (X ^ p - C g : K[X]) = 0 := by simp [hz]
  refine ⟨(P %ₘ (X ^ p - C g)).coeff, ?_⟩
  rw [← aeval_modByMonic_eq_self_of_root hqz,
    aeval_eq_sum_range' (hqdeg ▸ natDegree_modByMonic_lt P hq hq1)]
  simp_rw [Algebra.smul_def]

variable {V : ValuationSubring K} {W : ValuationSubring L}

/-- **The terms have distinct values.** Let `z ^ p = g`, where `p` is a prime and `v(g)` is not the value of a `p`-th power. Let `c, c'` be nonzero elements of `K` and let `i, j < p`. If `c z ^ i` and `c' z ^ j` have the same value, then `i = j`. Otherwise `v(z) ^ d` is a value of `K` for `0 < d < p`, so `v(z)` is a value of `K` by Bezout, and `v(g) = v(z) ^ p` is the value of a `p`-th power. -/
theorem eq_of_valuation_eq (hW : W.comap (algebraMap K L) = V) {p : ℕ} (hp : p.Prime) {g : K}
    (hg : ∀ b : K, V.valuation g ≠ V.valuation b ^ p) {z : L} (hz : z ^ p = algebraMap K L g)
    {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : W.valuation (algebraMap K L c * z ^ i) = W.valuation (algebraMap K L c' * z ^ j)) :
    i = j := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg 0 (by rw [map_zero, zero_pow hp.ne_zero])
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, eq_comm, map_eq_zero] at hz
    exact hg0 hz
  have hγ : W.valuation z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0
  -- A power `v(z) ^ d` with `0 < d < p` is not a value of `K`.
  have hd : ∀ d : ℕ, 0 < d → d < p → ∀ e : K, e ≠ 0 →
      W.valuation z ^ d ≠ W.valuation (algebraMap K L e) := by
    intro d hd0 hdp e he hde
    have hcop : Nat.gcd d p = 1 :=
      Nat.Coprime.symm (Nat.coprime_of_lt_prime hd0.ne' hdp hp)
    have hbez := Nat.gcd_eq_gcd_ab d p
    rw [hcop, Nat.cast_one] at hbez
    set b : K := e ^ Nat.gcdA d p * g ^ Nat.gcdB d p with hb
    have hb0 : b ≠ 0 := mul_ne_zero (zpow_ne_zero _ he) (zpow_ne_zero _ hg0)
    have hγb : W.valuation z = W.valuation (algebraMap K L b) := by
      calc W.valuation z = W.valuation z ^ ((d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p) := by
            rw [← hbez, zpow_one]
        _ = (W.valuation z ^ d) ^ Nat.gcdA d p * (W.valuation z ^ p) ^ Nat.gcdB d p := by
            rw [zpow_add₀ hγ, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = W.valuation (algebraMap K L b) := by
            rw [hde, ← map_pow, hz, hb, map_mul, map_zpow₀, map_zpow₀, map_mul, map_zpow₀,
              map_zpow₀]
    have h1 : W.valuation (algebraMap K L (g / b ^ p)) = 1 := by
      rw [map_div₀, map_div₀, div_eq_one_iff_eq, ← hz, map_pow, map_pow, map_pow, hγb]
      rw [_root_.map_ne_zero, _root_.map_ne_zero]
      exact pow_ne_zero _ hb0
    rw [T7RamifiedStep.valuation_map_eq_one_iff hW, map_div₀, div_eq_one_iff_eq, map_pow] at h1
    · exact hg b h1
    · rw [Ne, map_eq_zero]
      exact pow_ne_zero _ hb0
  have hcv : ∀ e : K, e ≠ 0 → W.valuation (algebraMap K L e) ≠ 0 := fun e he => by
    rw [Ne, map_eq_zero, map_eq_zero]
    exact he
  -- The case `a < b`.
  have key : ∀ {a b : ℕ} {e e' : K}, e ≠ 0 → e' ≠ 0 → a < b → b < p →
      W.valuation (algebraMap K L e * z ^ a) ≠ W.valuation (algebraMap K L e' * z ^ b) := by
    intro a b e e' he he' hab hb h
    refine hd (b - a) (by omega) (by omega) (e / e') (div_ne_zero he he') ?_
    have hb' : b = a + (b - a) := by omega
    rw [map_mul, map_mul, map_pow, map_pow, hb', pow_add] at h
    rw [map_div₀, map_div₀, eq_div_iff (hcv e' he')]
    apply mul_left_cancel₀ (pow_ne_zero a hγ)
    calc W.valuation z ^ a * (W.valuation z ^ (b - a) * W.valuation (algebraMap K L e')) =
          W.valuation (algebraMap K L e') * (W.valuation z ^ a * W.valuation z ^ (b - a)) := by
          ac_rfl
      _ = W.valuation (algebraMap K L e) * W.valuation z ^ a := h.symm
      _ = W.valuation z ^ a * W.valuation (algebraMap K L e) := mul_comm _ _
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key hc hc' hij hj)
  · exact hij
  · exact absurd h.symm (key hc' hc hij hi)

end Terms

/-! ### The chart with coefficients -/

/-- **A good ring of `L` with monomial coefficients** (Volume 9, Lemma 3.50.6 and Lemma 3.50.10 of the handbook). Let `z ^ p = g` with `v(g)` not the value of a `p`-th power, and let `C` be a finite set of nonzero elements of `K`. Then `L` has a good ring `A` with parameters `x` such that `z` and each `c ∈ C` are a unit of `A` times a Laurent monomial in `x`. Lemma 3.50.6 gives a good ring of `K` on which `g` and each `c` are monomials. The chart `Singularity.T7RamifiedStep.exists_isGoodRing_of_pow_eq` gives the good ring of `L`. -/
theorem exists_isGoodRing_isUnitMonomial {k K L : Type u} [Field k] [IsAlgClosed k] [Field K]
    [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {m p : ℕ}
    (hp : p.Prime) (htr : Algebra.trdeg k K = (m + 1 : ℕ)) {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hr : rationalRank V = m)
    (hM : HasPropertyM k V) {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V)
    (htrL : Algebra.trdeg k L = (m + 1 : ℕ)) {g : K}
    (hg : ∀ b : K, V.valuation g ≠ V.valuation b ^ p) {z : L} (hz : z ^ p = algebraMap K L g)
    (hL : Algebra.adjoin K {z} = ⊤) {C : Finset K} (hC : ∀ c ∈ C, c ≠ 0) :
    ∃ (A : Subalgebra k L) (x : Fin m → A) (t : A), IsGoodRing W A x t ∧
      IsUnitMonomial A (fun l => (x l : L)) z ∧
        ∀ c ∈ C, IsUnitMonomial A (fun l => (x l : L)) (algebraMap K L c) := by
  classical
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg 0 (by rw [map_zero, zero_pow hp.ne_zero])
  obtain ⟨A, x, t, hA, hZ⟩ := T7GoodRing.exists_isGoodRing_of_hasPropertyM htr hres hr hM
    (Z := insert g C) (by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hg0
      · exact hC c hc)
  obtain ⟨u, a, hu, hga, -⟩ := hZ g (Finset.mem_insert_self g C)
  have ha : ¬ ∀ i, (p : ℤ) ∣ a i := by
    intro hdvd
    choose e he using hdvd
    have hae : a = (p : ℤ) • e := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, he i]
    apply hg (laurentMonomial (fun i => (x i : K)) e)
    rw [hga, map_mul, hA.isState.valuation_eq_one_of_isUnit hu, one_mul, hae,
      laurentMonomial_zsmul, zpow_natCast, map_pow]
  obtain ⟨A', x', t', hA', -, hAL, hxmono, hzmono⟩ :=
    exists_isGoodRing_of_pow_eq hres hW htrL hA hp hu ha (by rw [← hga]; exact hz) hL
  refine ⟨A', x', t', hA', hzmono, fun c hc => ?_⟩
  obtain ⟨w, b, hw, hcb, -⟩ := hZ c (Finset.mem_insert_of_mem hc)
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  have hunit : IsUnit (⟨algebraMap K L w, hAL w w.2⟩ : A') := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap K L w', hAL w' w'.2⟩ (Subtype.ext ?_)
    show algebraMap K L (w : K) * algebraMap K L (w' : K) = 1
    rw [← map_mul, ← Subalgebra.coe_mul, hw', Subalgebra.coe_one, map_one]
  rw [hcb, map_mul, T7RamifiedStep.map_laurentMonomial]
  exact (IsUnitMonomial.of_isUnit hunit).mul hA'.coe_ne_zero
    (IsUnitMonomial.laurentMonomial_of hA'.coe_ne_zero hxmono b)

/-! ### The ramified radical step -/

/-- **The ramified radical step keeps the property M, for given fields** (Volume 9, Theorem 11.31.6 of the handbook, part 1, for `s = 1` and `ℓ = p`, with Proposition 11.31.4). Let `S` be a finite set of nonzero elements of `L`. Write each `y ∈ S` as `∑_{i < p} c_i z ^ i`. The chart with coefficients gives a good ring `A` of `L` on which each term `c_i z ^ i` is a unit times a monomial. The terms of `y` have distinct values (`eq_of_valuation_eq`). Lemma 3.50.6 in the form `Singularity.T7GoodRing.exists_isGoodRing_of_isState` gives a good ring `B ⊇ A` that contains each term and each quotient of terms of value at most 1. Then `y = T e`, where `T` is the term of `y` of largest value and `e` is a unit of `B` (`exists_sum_eq_mul`). So `y` is a monomial of `B`, and `S` is totally ordered by divisibility in `B`. Lemma 5.9.3 (`Singularity.T2Transfer.hasPropertyM_of_forall_finset`) gives the property M. -/
theorem hasPropertyM_of_pow_eq {k K L : Type u} [Field k] [IsAlgClosed k] [Field K]
    [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {m p : ℕ}
    (hp : p.Prime) (htr : Algebra.trdeg k K = (m + 1 : ℕ)) {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hr : rationalRank V = m)
    (hM : HasPropertyM k V) {W : ValuationSubring L} [Algebra k W] [IsScalarTower k W L]
    (hW : W.comap (algebraMap K L) = V) (htrL : Algebra.trdeg k L = (m + 1 : ℕ))
    (hresW : Function.Surjective (algebraMap k (ResidueField W))) (hrW : rationalRank W = m)
    {g : K} (hg : ∀ b : K, V.valuation g ≠ V.valuation b ^ p) {z : L}
    (hz : z ^ p = algebraMap K L g) (hL : Algebra.adjoin K {z} = ⊤) : HasPropertyM k W := by
  classical
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, eq_comm, map_eq_zero] at hz
    subst hz
    exact hg 0 (by rw [map_zero, zero_pow hp.ne_zero])
  refine T2Transfer.hasPropertyM_of_forall_finset (k := k) fun S hS => ?_
  choose c hc using exists_eq_sum_pow hp.ne_zero hz hL
  set C : Finset K := (S.biUnion fun y => (Finset.range p).image (c y)).filter (· ≠ 0) with hC
  obtain ⟨A, x, t, hA, hzA, hCA⟩ := exists_isGoodRing_isUnitMonomial hp htr hres hr hM hW htrL hg
    hz hL (C := C) fun c hc => (Finset.mem_filter.mp hc).2
  have hx0 := hA.coe_ne_zero
  have hAst := hA.isState
  have hAfree := hA.hasFreeValues
  obtain ⟨_, -, -, -, -, hinj, -, -, -⟩ := hA
  -- The terms `c_i z ^ i` of each element of `L`.
  let I : L → Finset ℕ := fun y => (Finset.range p).filter fun i => c y i ≠ 0
  let T : L → ℕ → L := fun y i => algebraMap K L (c y i) * z ^ i
  have hTsum : ∀ y, y = ∑ i ∈ I y, T y i := by
    intro y
    refine (hc y).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c y i = 0 <;> simp [T, h]
  have hT0 : ∀ y, ∀ i ∈ I y, T y i ≠ 0 := fun y i hi =>
    mul_ne_zero ((_root_.map_ne_zero _).mpr (Finset.mem_filter.mp hi).2) (pow_ne_zero _ hz0)
  have hTm : ∀ y ∈ S, ∀ i ∈ I y, IsUnitMonomial A (fun l => (x l : L)) (T y i) := by
    intro y hy i hi
    obtain ⟨hip, hci⟩ := Finset.mem_filter.mp hi
    refine (hCA _ ?_).mul hx0 (hzA.pow i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem _ hip⟩, hci⟩
  have hTv : ∀ y, ∀ i ∈ I y, ∀ j ∈ I y, W.valuation (T y i) = W.valuation (T y j) → i = j :=
    fun y i hi j hj h => eq_of_valuation_eq hW hp hg hz (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2 (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h
  -- The terms and their quotients.
  set 𝒯 : Finset L := S.biUnion fun y => (I y).image (T y) with h𝒯
  set Z : Finset L := 𝒯 ∪ (𝒯 ×ˢ 𝒯).image (fun q => q.1 / q.2) with hZ
  have hT𝒯 : ∀ y ∈ S, ∀ i ∈ I y, T y i ∈ 𝒯 := fun y hy i hi =>
    Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem _ hi⟩
  have hquot : ∀ w ∈ 𝒯, ∀ w' ∈ 𝒯, w / w' ∈ Z := fun w hw w' hw' =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, w'), Finset.mem_product.mpr ⟨hw, hw'⟩, rfl⟩)
  have h𝒯m : ∀ w ∈ 𝒯, IsUnitMonomial A (fun l => (x l : L)) w := by
    intro w hw
    obtain ⟨y, hy, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact hTm y hy i hi
  have hZm : ∀ w ∈ Z, IsUnitMonomial A (fun l => (x l : L)) w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact h𝒯m w hw
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact (h𝒯m a ha).div hx0 (h𝒯m b hb)
  -- Lemma 3.50.6 over the state of `A`.
  obtain ⟨B, x', t', hB, -, hZB⟩ := T7GoodRing.exists_isGoodRing_of_isState htrL hresW hrW
    hAst hx0 hAfree (Z := Z) (by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · exact (hZm w hw).isMonomial hinj
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw
        exact (IsUnitMonomial.single l).isMonomial hinj)
  have hBst := hB.isState
  obtain ⟨_, -, -, -, -, hinj', -, -, -⟩ := hB
  have hZB1 : ∀ w ∈ Z, W.valuation w ≤ 1 → w ∈ B := by
    intro w hw hv
    obtain ⟨u, a, -, rfl, ha⟩ := hZB w hw
    exact mul_mem u.2 (laurentMonomial_mem x' (ha hv))
  -- Each element of `S` is a term times a unit of `B`.
  have hlead : ∀ y ∈ S, ∃ w ∈ 𝒯, ∃ e ∈ B, W.valuation e = 1 ∧ y = w * e := by
    intro y hy
    have hI : (I y).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hS y hy
      rw [hTsum y, h, Finset.sum_empty]
    obtain ⟨i₀, hi₀, e, he, hev, hye⟩ := exists_sum_eq_mul hI (hT0 y) (hTv y)
      fun i hi j hj hv => hZB1 _ (hquot _ (hT𝒯 y hy i hi) _ (hT𝒯 y hy j hj)) hv
    exact ⟨T y i₀, hT𝒯 y hy i₀ hi₀, e, he, hev, (hTsum y).trans hye⟩
  refine ⟨B, _, hBst, fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · obtain ⟨w, hw, e, he, hev, rfl⟩ := hlead y hy
    obtain ⟨u, a, hu, hwu, -⟩ := hZB w (Finset.mem_union_left _ hw)
    have heu : IsUnit (⟨e, he⟩ : B) := hBst.isUnit_of_valuation_eq_one hev
    refine IsUnitMonomial.isMonomial hinj' ⟨(hu.mul heu).unit, a, ?_⟩
    rw [IsUnit.unit_spec, map_mul, Subalgebra.algebraMap_apply, Subalgebra.algebraMap_apply, hwu]
    show (u : L) * laurentMonomial (fun i => (x' i : L)) a * e =
      (u : L) * e * laurentMonomial (fun i => (x' i : L)) a
    ring
  · -- The quotient of two elements of `S` with value at most 1 lies in `B`.
    have hdiv : ∀ y ∈ S, ∀ y' ∈ S, W.valuation y' ≤ W.valuation y → y' / y ∈ B := by
      intro y hy y' hy' hv
      obtain ⟨w, hw, e, he, hev, rfl⟩ := hlead y hy
      obtain ⟨w', hw', e', he', hev', rfl⟩ := hlead y' hy'
      have hw0 : W.valuation w ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (left_ne_zero_of_mul (hS _ hy))
      rw [mul_div_mul_comm, div_eq_mul_inv e']
      have hv' : W.valuation (w' / w) ≤ 1 := by
        rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr hw0)]
        rwa [map_mul, map_mul, hev, hev', mul_one, mul_one] at hv
      exact mul_mem (hZB1 _ (hquot _ hw' _ hw) hv') (mul_mem he' (hBst.inv_mem he hev))
    rcases le_total (W.valuation y') (W.valuation y) with h | h
    · exact Or.inl (hdiv y hy y' hy' h)
    · exact Or.inr (hdiv y' hy' y hy h)

/-- **The ramified radical step keeps the property M** (Volume 9, Theorem 11.31.6 of the handbook, part 1, for `s = 1` and `ℓ = p`, with Proposition 11.31.4; Lemma 3.50.10 for `ℓ = p`). The named statement `Singularity.PropertyMRamifiedRadicalStep p r` holds for each prime `p`. It needs no named input. -/
theorem propertyMRamifiedRadicalStep (p r : ℕ) [hp : Fact p.Prime] :
    PropertyMRamifiedRadicalStep.{u} p r := by
  intro k K _ _ _ _ _ _ htr V _ _ _ hres hr hM g hg L _ _ _ _ z hz hL W hW
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have : FiniteDimensional K L :=
    T7ClassClosure.finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  have hq := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL
  have hkW : ∀ c : k, algebraMap k L c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, ← ValuationSubring.mem_comap, hW,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  let : Algebra k W := ((algebraMap k L).codRestrict W hkW).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htrL : Algebra.trdeg k L = (r + 1 : ℕ) :=
    (trdeg_eq_of_finiteDimensional (K := K)).trans htr
  exact hasPropertyM_of_pow_eq hp.out htr hres hr hM hW htrL
    (T7ClassClosure.surjective_algebraMap_residueField_of_pow_mem hq hW hres)
    ((T7ClassClosure.rationalRank_eq_of_pow_mem hq hW).trans hr) hg hz hL

/-- **Case R keeps the property M** (box A5, first part; Volume 9, Proposition 11.8.3 of the handbook, which is Proposition 2.8.17, part 3, for the property M). The named statement `Singularity.PropertyMPthRootStepRamified p r` holds for each prime `p`. It needs no named input. -/
theorem propertyMPthRootStepRamified (p r : ℕ) [Fact p.Prime] :
    PropertyMPthRootStepRamified.{u} p r :=
  T7PropertyMStep.propertyM_pthRootStep_ramified p r (propertyMRamifiedRadicalStep p r)

/-- **The form M of Target T7 is the step of case D** (Volume 9, Theorem 11.8.7 of the handbook, statements 1 and 2). For each prime `p`, the form M of Target T7 holds if and only if it holds in case D. It needs no named input. -/
theorem propertyMPthRootStep_iff_defect (p r : ℕ) [Fact p.Prime] :
    PropertyMPthRootStep.{u} p r ↔ PropertyMPthRootStepDefect.{u} p r :=
  T7PropertyMStep.propertyMPthRootStep_iff_defect p r (propertyMRamifiedRadicalStep p r)

end T7RadicalStepM

end Singularity
