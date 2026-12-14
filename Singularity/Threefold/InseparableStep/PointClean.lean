/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.Directrix
import Singularity.Threefold.Moh.Bound
import Singularity.Threefold.InseparableStep.Point
import Mathlib.Algebra.MvPolynomial.Expand

/-!
# The cleaning of `g'` at a rational point of the exceptional divisor

In Step 3 of the reduction of Cossart and Piltant (Volume 6, Proposition 2.2.1 of the handbook), a purely inseparable step is an equation `z ^ q + g` with `q = p ^ e`, `g` clean and `ord g = m ≥ q`. The file `Singularity.Threefold.InseparableStep.Point` blows up the origin and looks at a `k`-rational point `t` of the exceptional divisor in the `x_j`-chart. There the equation becomes `x_j ^ q (z' ^ q + g')` (`Singularity.seriesPointChart_X_pow_add_C_eq`), and `ord g' ≤ 2 m - q`. At the origin of the chart `g'` is clean (`Singularity.isSeriesClean_seriesOriginTransform`). At the other points the translation `x_i ↦ x_j (x_i + t_i)` can create terms with all exponents in `q ℕ ^ σ`, so `g'` need not be clean. This file proves that one cleaning step `z' ↦ z' + φ` makes `g'` clean and keeps the bound `2 m - q` on the order.

The cleaning removes the terms of `g'` with exponents in `q ℕ ^ σ` (`Singularity.exists_add_pow_eq_seriesCleanPart`). So the task is to find a term of `g'` of degree at most `2 m - q` whose exponent is not in `q ℕ ^ σ`. Let `g_m` be the part of `g` of degree `m`, and let `ρ` be the substitution `x_j ↦ 1`, `x_i ↦ x_i + t_i` (`Singularity.chartRest`). Then `g' = x_j ^ (m - q) ρ(g_m) + x_j ^ (m - q + 1) (…)`, and `ρ(g_m)` is a nonzero polynomial without `x_j` and of degree at most `m`. Take a term `c x ^ d` of `ρ(g_m)` with `d` not in `q ℕ ^ σ` when `q ∣ m`, or any term when `q ∤ m`. Then `c x ^ d x_j ^ (m - q)` is a term of `g'` of degree at most `2 m - q`, and its exponent is not in `q ℕ ^ σ`.

The key step is the case `q ∣ m`. Assume that all exponents of `ρ(g_m)` are in `q ℕ ^ σ`. Then `ρ(g_m) = expand q R₀` for a polynomial `R₀`. In characteristic `p`, `(x_i + t_i) ^ q = x_i ^ q + t_i ^ q`, so the translation commutes with `expand q` up to the change `t ↦ t ^ q` (`Singularity.chartShift_comp_expand`). The translation by `-t` sends `ρ(g_m)` to the dehomogenization of `g_m`, so this dehomogenization is also in the image of `expand q`. Since `g_m` is homogeneous of degree `m` and `q ∣ m`, each exponent of `g_m` is then in `q ℕ ^ σ`, and `g_m ≠ 0` is not clean. This contradicts the cleanness of `g`.

## Main results

* `Singularity.exists_mem_support_chartRest_not_dvd`: for a clean nonzero homogeneous polynomial `Q` of degree `m ≥ q`, the polynomial `ρ(Q)` has a term `x ^ d` such that `x ^ d x_j ^ (m - q)` is not a `q`-th power.
* `Singularity.exists_coeff_seriesPointTransform_not_dvd`: if `g` is clean and `ord g = m ≥ q`, then `g'` has a nonzero term of degree at most `2 m - q` whose exponent is not in `q ℕ ^ σ`.
* `Singularity.order_seriesCleanPart_seriesPointTransform_le`: the clean part of `g'` has order at most `2 m - q`.
* `Singularity.exists_isSeriesClean_seriesPointTransform_add_pow`: over a perfect field there is a power series `φ` such that `g' + φ ^ q` is clean and has order at most `2 m - q`.
* `Singularity.exists_taylor_seriesPointTransform_isSeriesClean`: for `q = p`, the shift `z' ↦ z' + φ` sends `z' ^ p + g'` to `z' ^ p + (g' + φ ^ p)`, and this equation is clean with the same bound on the order. For `m = p` the bound is `ord ≤ m`.

## What is not proved

The existence of `φ` needs a perfect field `k`, as in `Singularity.exists_add_pow_eq_seriesCleanPart`. Over an imperfect field the bound on the order of the clean part holds (`Singularity.order_seriesCleanPart_seriesPointTransform_le`), but the clean part need not be of the form `g' + φ ^ q`. The file treats only the `k`-rational points of the exceptional divisor. The closed points whose residue field is a proper extension of `k` are not treated. The file gives no lower bound on the order of the cleaned series, and it does not control the invariants of Chapter 3 of Volume 6 after the cleaning. The reduction itself (Volume 6, Proposition 2.2.1) and Theorem 1.2.6 of Volume 6 are not proved.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [HP19a] H. Hauser, S. Perlega, *Cycles of singularities appearing in the resolution problem in positive characteristic*, J. Algebraic Geom. 28 (2019), §2.
-/

open MvPowerSeries (coeff)

namespace Singularity

section Polynomial

variable {σ k : Type*} [DecidableEq σ] [Field k]

/-! ### The translation and the Frobenius -/

/-- In characteristic `p`, the translation `x_i ↦ x_i + t_i` commutes with `expand (p ^ e)` up to the change `t ↦ t ^ (p ^ e)`. -/
theorem chartShift_comp_expand (p : ℕ) [ExpChar k p] (e : ℕ) (j : σ) (s : σ → k) :
    (chartShift j s).comp (MvPolynomial.expand (p ^ e)) =
      (MvPolynomial.expand (p ^ e)).comp (chartShift j fun i => s i ^ p ^ e) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  by_cases h : i = j
  · subst h
    simp [chartShift]
  · simp only [AlgHom.comp_apply, MvPolynomial.expand_X, map_pow, chartShift,
      MvPolynomial.aeval_X, if_neg h, map_add, MvPolynomial.expand_C]
    rw [add_pow_expChar_pow]

omit [DecidableEq σ] in
/-- A polynomial whose exponents are all in `q ℕ ^ σ` is in the image of `expand q`. -/
theorem exists_expand_eq_of_forall_dvd {q : ℕ} {P : MvPolynomial σ k}
    (h : ∀ d ∈ P.support, ∀ i, q ∣ d i) : ∃ P₀, MvPolynomial.expand q P₀ = P := by
  refine ⟨∑ d ∈ P.support,
    MvPolynomial.monomial (Finsupp.mapRange (fun n => n / q) (Nat.zero_div q) d) (P.coeff d), ?_⟩
  conv_rhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : q • Finsupp.mapRange (fun n => n / q) (Nat.zero_div q) d = d := by
    ext i
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (h d hd i)
  rw [MvPolynomial.expand_monomial, hd']

/-! ### The substitution `ρ` on a homogeneous polynomial -/

/-- The dehomogenization `x_j ↦ 1` has no term with a positive exponent of `x_j`. -/
theorem coeff_dehomogenize_eq_zero (j : σ) (P : MvPolynomial σ k) {d : σ →₀ ℕ} (hd : d j ≠ 0) :
    (dehomogenize j P).coeff d = 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [dehomogenize_monomial, MvPolynomial.coeff_monomial, if_neg]
  intro h
  apply hd
  rw [← h, Finsupp.erase_same]

/-- The substitution `ρ` (`x_j ↦ 1`, `x_i ↦ x_i + t_i`) has no term with a positive exponent of `x_j`. -/
theorem coeff_chartRest_eq_zero (j : σ) (t : σ → k) (P : MvPolynomial σ k) {d : σ →₀ ℕ}
    (hd : d j ≠ 0) : (chartRest j t P).coeff d = 0 := by
  rw [← dehomogenize_comp_chartRest j t, AlgHom.comp_apply]
  exact coeff_dehomogenize_eq_zero j _ hd

/-- For a homogeneous polynomial `Q` of degree `m`, the coefficient of the dehomogenization at `a` with `x_j` removed is the coefficient of `Q` at `a`, for each `a` of degree `m`. -/
theorem coeff_dehomogenize_erase (j : σ) {m : ℕ} {Q : MvPolynomial σ k}
    (hQ : ∀ a ∈ Q.support, a.degree = m) {a : σ →₀ ℕ} (ha : a.degree = m) :
    (dehomogenize j Q).coeff (a.erase j) = Q.coeff a := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [dehomogenize_monomial]
  rw [Finset.sum_eq_single a]
  · rw [MvPolynomial.coeff_monomial, if_pos rfl]
  · intro b hb hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    apply hne
    have h1 := degree_eq_add_degree_erase j b
    have h2 := degree_eq_add_degree_erase j a
    have hbm := hQ b hb
    rw [he] at h1
    have hj : b j = a j := by omega
    rw [← Finsupp.single_add_erase j b, ← Finsupp.single_add_erase j a, hj, he]
  · intro h
    rw [MvPolynomial.coeff_monomial, if_pos rfl]
    exact MvPolynomial.notMem_support_iff.mp h

/-- On a homogeneous polynomial of degree `m`, the chart is `x_j ^ m` times `ρ`. -/
theorem pointChart_eq_X_pow_mul_chartRest_of_degree_eq (j : σ) (t : σ → k) {m : ℕ}
    {Q : MvPolynomial σ k} (hQ : ∀ a ∈ Q.support, a.degree = m) :
    pointChart j t Q = MvPolynomial.X j ^ m * chartRest j t Q := by
  rw [pointChart_eq_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hQ a ha]

/-- **The key step.** Let `Q` be a nonzero clean homogeneous polynomial of degree `m ≥ q`, with `q = p ^ e` in characteristic `p`. Then `ρ(Q)` has a term `x ^ d` such that `x ^ d x_j ^ (m - q)` is not a `q`-th power. If `q ∣ m`, the proof shows that otherwise the dehomogenization of `Q` is in the image of `expand q`, so that `Q` is not clean. -/
theorem exists_mem_support_chartRest_not_dvd (p : ℕ) [ExpChar k p] (e : ℕ) (j : σ) (t : σ → k)
    {m : ℕ} {Q : MvPolynomial σ k} (hQ0 : Q ≠ 0) (hQ : ∀ a ∈ Q.support, a.degree = m)
    (hc : IsClean (p ^ e) Q) (hqm : p ^ e ≤ m) :
    ∃ d ∈ (chartRest j t Q).support, ¬ ∀ i, p ^ e ∣ (d + Finsupp.single j (m - p ^ e)) i := by
  by_contra hcon
  have hall : ∀ d ∈ (chartRest j t Q).support, ∀ i,
      p ^ e ∣ (d + Finsupp.single j (m - p ^ e)) i := by
    intro d hd
    by_contra hn
    exact hcon ⟨d, hd, hn⟩
  have hR0 : chartRest j t Q ≠ 0 := by
    intro h0
    apply pointChart_ne_zero (j := j) (t := t) hQ0
    rw [pointChart_eq_X_pow_mul_chartRest_of_degree_eq j t hQ, h0, mul_zero]
  have hzero : ∀ d ∈ (chartRest j t Q).support, d j = 0 := by
    intro d hd
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hd (coeff_chartRest_eq_zero j t Q hne)
  obtain ⟨d0, hd0⟩ := MvPolynomial.ne_zero_iff.mp hR0
  have hd0s : d0 ∈ (chartRest j t Q).support := MvPolynomial.mem_support_iff.mpr hd0
  have hd0' := hall d0 hd0s j
  rw [Finsupp.add_apply, Finsupp.single_eq_same, hzero d0 hd0s, zero_add] at hd0'
  have hm : p ^ e ∣ m := by
    have h1 : p ^ e ∣ m - p ^ e + p ^ e := dvd_add hd0' (dvd_refl _)
    rwa [Nat.sub_add_cancel hqm] at h1
  have hpure : ∀ d ∈ (chartRest j t Q).support, ∀ i, p ^ e ∣ d i := by
    intro d hd i
    by_cases hij : i = j
    · rw [hij, hzero d hd]
      exact dvd_zero _
    · have h1 := hall d hd i
      rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg (fun h => hij h.symm), add_zero] at h1
  obtain ⟨R₀, hR₀⟩ := exists_expand_eq_of_forall_dvd hpure
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, dehomogenize j Q = MvPolynomial.expand (p ^ e) P₁ := by
    refine ⟨chartShift j (fun i => (-t) i ^ p ^ e) R₀, ?_⟩
    have h1 : chartRest j t Q = chartShift j t (dehomogenize j Q) := by
      rw [← chartShift_comp_dehomogenize j t, AlgHom.comp_apply]
    have h2 : chartShift j (-t) (chartRest j t Q) = dehomogenize j Q := by
      rw [h1, ← AlgHom.comp_apply (chartShift j (-t)) (chartShift j t), chartShift_neg_comp,
        AlgHom.id_apply]
    rw [← h2, ← hR₀, ← AlgHom.comp_apply (chartShift j (-t)) (MvPolynomial.expand (p ^ e)),
      chartShift_comp_expand p e j (-t), AlgHom.comp_apply]
  obtain ⟨a0, ha0⟩ := MvPolynomial.ne_zero_iff.mp hQ0
  have ha0s : a0 ∈ Q.support := MvPolynomial.mem_support_iff.mpr ha0
  have hcoeff : (dehomogenize j Q).coeff (a0.erase j) = Q.coeff a0 :=
    coeff_dehomogenize_erase j hQ (hQ a0 ha0s)
  have herase : ∀ i, p ^ e ∣ (a0.erase j) i := by
    intro i
    by_contra hn
    apply ha0
    rw [← hcoeff, hP₁]
    exact MvPolynomial.coeff_expand_of_not_dvd P₁ hn
  have hdeg : p ^ e ∣ a0.degree := by
    rw [hQ a0 ha0s]
    exact hm
  have hne : ∀ i, i ≠ j → p ^ e ∣ a0 i := by
    intro i hij
    have h1 := herase i
    rwa [Finsupp.erase_ne hij] at h1
  exact hc a0 ha0s (dvd_apply_of_dvd_degree j hne hdeg)

end Polynomial

section Series

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-! ### The clean part of `g'` -/

/-- **A term of `g'` that survives the cleaning.** Let `k` have characteristic exponent `p`, let `q = p ^ e`, and let `g` be clean for `q` with `ord g = m ≥ q`. Then `g'` at the rational point `t` has a nonzero term of degree at most `2 m - q` whose exponent is not in `q ℕ ^ σ`. -/
theorem exists_coeff_seriesPointTransform_not_dvd (p : ℕ) [ExpChar k p] (e : ℕ) (j : σ)
    (t : σ → k) {m : ℕ} {g : MvPowerSeries σ k} (hc : IsSeriesClean (p ^ e) g)
    (hg : g.order = m) (hqm : p ^ e ≤ m) :
    ∃ d : σ →₀ ℕ, d.degree ≤ 2 * m - p ^ e ∧ (¬ ∀ i, p ^ e ∣ d i) ∧
      coeff d (seriesPointTransform (p ^ e) j t g) ≠ 0 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial σ k, Q = MvPowerSeries.truncTotal (m + 1) g := ⟨_, rfl⟩
  have hlow : ∀ a : σ →₀ ℕ, a.degree < m → coeff a g = 0 := by
    intro a ha
    apply MvPowerSeries.coeff_of_lt_order
    rw [hg]
    exact ENat.natCast_lt_natCast.mpr ha
  have hQcoeff : ∀ a : σ →₀ ℕ, Q.coeff a = if a.degree = m then coeff a g else 0 := by
    intro a
    rw [hQ, MvPowerSeries.coeff_truncTotal_eq_ite]
    by_cases ha : a.degree = m
    · rw [if_pos (show a.degree < m + 1 by omega), if_pos ha]
    · rw [if_neg ha]
      by_cases hlt : a.degree < m + 1
      · rw [if_pos hlt]
        exact hlow a (by omega)
      · rw [if_neg hlt]
  have hQdeg : ∀ a ∈ Q.support, a.degree = m := by
    intro a ha
    by_contra hne
    apply MvPolynomial.mem_support_iff.mp ha
    rw [hQcoeff a, if_neg hne]
  have hQc : IsClean (p ^ e) Q := by
    intro a ha hdiv
    apply MvPolynomial.mem_support_iff.mp ha
    rw [hQcoeff a, hc a hdiv, ite_self]
  obtain ⟨e0, he0, he0d⟩ :=
    MvPowerSeries.exists_coeff_ne_zero_and_order (f := g) (by rw [hg, ENat.toNat_natCast])
  rw [hg] at he0d
  have he0m : e0.degree = m := ENat.natCast_inj.mp he0d
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply he0
    have h1 := hQcoeff e0
    rw [h0, MvPolynomial.coeff_zero, if_pos he0m] at h1
    exact h1.symm
  have hlink : ∀ d' : σ →₀ ℕ, d' j = 0 →
      coeff (d' + Finsupp.single j (m - p ^ e)) (seriesPointTransform (p ^ e) j t g) =
        (chartRest j t Q).coeff d' := by
    intro d' hd'
    have hjm : (d' + Finsupp.single j m) j = m := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hd', zero_add]
    have hcongr : ∀ a : σ →₀ ℕ, a.degree ≤ (d' + Finsupp.single j m) j →
        coeff a g = coeff a (Q : MvPowerSeries σ k) := by
      intro a ha
      rw [hjm] at ha
      rw [MvPolynomial.coeff_coe, hQcoeff a]
      by_cases ham : a.degree = m
      · rw [if_pos ham]
      · rw [if_neg ham]
        exact hlow a (by omega)
    rw [coeff_seriesPointTransform, add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hqm,
      coeff_seriesPointChart_congr j t hcongr, seriesPointChart_coe, MvPolynomial.coeff_coe,
      pointChart_eq_X_pow_mul_chartRest_of_degree_eq j t hQdeg, MvPolynomial.X_pow_eq_monomial,
      add_comm d' (Finsupp.single j m), MvPolynomial.coeff_monomial_mul, one_mul]
  obtain ⟨d', hd', hnd⟩ := exists_mem_support_chartRest_not_dvd p e j t hQ0 hQdeg hQc hqm
  have hd'j : d' j = 0 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hd' (coeff_chartRest_eq_zero j t Q hne)
  have hdeg' : d'.degree ≤ m := by
    have h1 : d'.degree ≤ (chartRest j t Q).totalDegree := MvPolynomial.le_totalDegree hd'
    have h2 := totalDegree_chartRest_le j t Q
    have h3 : Q.totalDegree ≤ m := by
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun a ha => (show a.degree ≤ m from (hQdeg a ha).le)
    omega
  refine ⟨d' + Finsupp.single j (m - p ^ e), ?_, hnd, ?_⟩
  · rw [map_add, Finsupp.degree_single]
    omega
  · rw [hlink d' hd'j]
    exact MvPolynomial.mem_support_iff.mp hd'

/-- **The clean part keeps the bound.** If `g` is clean for `q = p ^ e` and `ord g = m ≥ q`, then the clean part of `g'` at the rational point `t` has order at most `2 m - q`. -/
theorem order_seriesCleanPart_seriesPointTransform_le (p : ℕ) [ExpChar k p] (e : ℕ) (j : σ)
    (t : σ → k) {m : ℕ} {g : MvPowerSeries σ k} (hc : IsSeriesClean (p ^ e) g)
    (hg : g.order = m) (hqm : p ^ e ≤ m) :
    (seriesCleanPart (p ^ e) (seriesPointTransform (p ^ e) j t g)).order ≤
      ((2 * m - p ^ e : ℕ) : ℕ∞) := by
  obtain ⟨d, hdeg, hnd, hne⟩ := exists_coeff_seriesPointTransform_not_dvd p e j t hc hg hqm
  have h : coeff d (seriesCleanPart (p ^ e) (seriesPointTransform (p ^ e) j t g)) ≠ 0 := by
    rw [coeff_seriesCleanPart, if_neg hnd]
    exact hne
  exact (MvPowerSeries.order_le h).trans (ENat.natCast_le_natCast.mpr hdeg)

/-- **One cleaning step at a rational point (Volume 6, Proposition 2.2.1, Step 3).** Let `k` be a perfect field of characteristic exponent `p`, let `q = p ^ e`, and let `g` be clean for `q` with `ord g = m ≥ q`. Then there is a power series `φ` such that `g' + φ ^ q` is clean and has order at most `2 m - q`. -/
theorem exists_isSeriesClean_seriesPointTransform_add_pow (p : ℕ) [ExpChar k p] [PerfectRing k p]
    (e : ℕ) (j : σ) (t : σ → k) {m : ℕ} {g : MvPowerSeries σ k} (hc : IsSeriesClean (p ^ e) g)
    (hg : g.order = m) (hqm : p ^ e ≤ m) :
    ∃ φ : MvPowerSeries σ k, IsSeriesClean (p ^ e) (seriesPointTransform (p ^ e) j t g + φ ^ p ^ e) ∧
      (seriesPointTransform (p ^ e) j t g + φ ^ p ^ e).order ≤ ((2 * m - p ^ e : ℕ) : ℕ∞) := by
  obtain ⟨φ, hφ⟩ := exists_add_pow_eq_seriesCleanPart p e (seriesPointTransform (p ^ e) j t g)
  refine ⟨φ, ?_, ?_⟩
  · rw [hφ]
    exact isSeriesClean_seriesCleanPart _ _
  · rw [hφ]
    exact order_seriesCleanPart_seriesPointTransform_le p e j t hc hg hqm

/-- **The clean equation at a rational point.** Let `k` be a perfect field of characteristic `p`, and let `g` be clean for `p` with `ord g = m ≥ p`. At the rational point `t` of the exceptional divisor the equation is `z' ^ p + g'`. Then there is a power series `φ` such that the shift `z' ↦ z' + φ` sends it to `z' ^ p + (g' + φ ^ p)`, the series `g' + φ ^ p` is clean, and its order is at most `2 m - p`. -/
theorem exists_taylor_seriesPointTransform_isSeriesClean (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (j : σ) (t : σ → k) {m : ℕ} {g : MvPowerSeries σ k}
    (hc : IsSeriesClean p g) (hg : g.order = m) (hpm : p ≤ m) :
    ∃ φ : MvPowerSeries σ k,
      Polynomial.taylor φ (Polynomial.X ^ p + Polynomial.C (seriesPointTransform p j t g)) =
        Polynomial.X ^ p + Polynomial.C (seriesPointTransform p j t g + φ ^ p) ∧
      IsSeriesClean p (seriesPointTransform p j t g + φ ^ p) ∧
      (seriesPointTransform p j t g + φ ^ p).order ≤ ((2 * m - p : ℕ) : ℕ∞) := by
  haveI : CharP (MvPowerSeries σ k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := k)) p
  have hc1 : IsSeriesClean (p ^ 1) g := by
    rw [pow_one]
    exact hc
  have hpm1 : p ^ 1 ≤ m := by
    rw [pow_one]
    exact hpm
  obtain ⟨φ, hφc, hφo⟩ := exists_isSeriesClean_seriesPointTransform_add_pow p 1 j t hc1 hg hpm1
  simp only [pow_one] at hφc hφo
  refine ⟨φ, ?_, hφc, hφo⟩
  have h1 : (Polynomial.X ^ p + Polynomial.C (seriesPointTransform p j t g) :
      Polynomial (MvPowerSeries σ k)) =
        Polynomial.X ^ p - Polynomial.C (-seriesPointTransform p j t g) := by
    rw [Polynomial.C_neg, sub_neg_eq_add]
  rw [h1, taylor_X_pow_sub_C_char (p := p) φ (-seriesPointTransform p j t g),
    show -seriesPointTransform p j t g - φ ^ p = -(seriesPointTransform p j t g + φ ^ p) by ring,
    Polynomial.C_neg, sub_neg_eq_add]

end Series

end Singularity
