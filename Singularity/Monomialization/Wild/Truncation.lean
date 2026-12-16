/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.Wild.TaylorRemainder

/-!
# The truncation in the exchanged state

Item W10b of the plan on issue #1433: the truncation of `ψ(T)` along the Taylor map of
`Wild/TaylorMap.lean`, which gives the polynomial `ψ'` of the new state `(l', U')` of the inside
case of the one variable step of Statement M.

Let `C` be a regular local chart of `L`, `i` an index with `ω ≤ |d_i a|`, and `(w_0, θ_0)` the
exchange point of `IsRegularLocalChart.exists_exchangeField`, with `σ = |T^q - a|`, `q = p^j`,
`0 < σ < ω^2` and `ω |z_i - w_0| ≤ σ`. Let `l' = k(w_0, θ_0, T, z_j : j ≠ i)`, `ϖ ∈ l'` with
`|z_i - w_0| < |ϖ|` and `U' = (z_i - w_0)/ϖ`. Let `ψ ∈ L[Y]` be non-zero with coefficients in
the ring of `C`, such that every non-zero coefficient `n_{k,i}` of the packets of `ψ` is a
monomial of `C`, and let `m` be the packet degree. Then there are a non-zero `ψ' ∈ l'[Y]`,
`N > m` and `s ∈ Ω` with `ψ(T) = ψ'(U') + U'^N s`, `|s| ≤ 1` and `|U'|^N < |ψ'(U')|`, such that
`ψ'` has exactly `m` zeros in the closed disc of radius `|U'|` and `pot(l', U', ψ') ≤ m`.
Moreover `s = ϖ^N (z_i - w_0)^n r` with `r` in the local ring of `k[θ, T, w_0, θ_0, z]`
(`exists_sub_truncEval_eq_mul`), which item W10c uses.

## Main results

* `isGaussDominant_of_absVal_lt`: an element `f` with `|z_i - w_0| < |f|` has Gauss norm `|f|`
  and degree `0` under a map with the convergence of the Taylor map.
* `isGaussDominant_of_isMonomial`: so has every monomial of a chart, when the monomial
  coordinates have this property.
* `exists_truncation`: the truncation `ψ(T) = ψ'(U') + U'^N s`.

## Choices

The map `H : A[Y] → B[[X]]` of `isGaussDominant_map_packetDegree` sends `Y` to `T` and a
coefficient `c` to `Θ(c)`, where `A` is the subring of `L` of the elements of the ring of the
chart. The polynomial `ψ'` is the truncation `∑_{n < N'} h_n ϖ^n Y^n` of `H(ψ) = ∑_n h_n X^n` at a
degree `N' ≥ N`; the error `ψ(T) - ψ'(U')` has absolute value at most `|z_i - w_0|^{N'}`, and
`N'` is taken so large that this is at most `|U'|^N`, which gives `|s| ≤ 1` without a bound on
`|ϖ|`. The integer `N` is taken so large that `|U'|^N < |ψ(T)|`, so that `|ψ'(U')| = |ψ(T)|`;
here `ψ(T) ≠ 0` as `T` is transcendental over `L`. The monomials of the chart have integer
exponents; a monomial `f = e z^m` is handled through `f z^{m^-} = e z^{m^+}`.

## Proof

By `isGaussDominant_taylorMap`, `H(Y^q - a) = T^q - Θ(a)` has Gauss norm `σ` and degree `1` at
`r = |z_i - w_0|`. A monomial `e z^m` of `C` has Gauss norm `|e z^m|` and degree `0`: the unit
`e` and the coordinate `z_i` have absolute value larger than `r`, since `r < ω ≤ |d_i a| ≤ |z_i|`
when `z_i` is a monomial coordinate, and `Θ(z_j) = z_j` for `j ≠ i`. Every `H(P)` converges at
`r < 1`. So `isGaussDominant_map_packetDegree` gives that `H(ψ)` has degree `m` at `r`: the
weights `|h_n| r^n` are at most their value at `n = m`, and smaller for `n > m`. The weights of
`ψ'` at the radius `|U'|` are `|h_n ϖ^n| |U'|^n = |h_n| r^n` for `n < N'`, so the index of `ψ'`
at `|U'|` is `m`, and Theorem 5.3.3(b) gives `m` zeros in the closed disc. The disc
`B_{l'}(U')` lies in this closed disc, as `0 ∈ l'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Filter Topology

open scoped Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section Dominant

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {R S : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}

/-- A power series with coefficients of absolute value at most `1` converges at a radius
`r < 1`. -/
theorem tendsto_weight_of_absVal_le_one (hS : ∀ s ∈ S, absVal s ≤ 1) {r : ℝ≥0} (hr : r < 1)
    (f : PowerSeries S) :
    Tendsto (fun n => Valuation.comap S.val.toRingHom absVal (PowerSeries.coeff n f) * r ^ n)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (fun _ => zero_le)
    fun n => mul_le_of_le_one_left' (hS _ (PowerSeries.coeff n f).2)

variable (hS : ∀ s ∈ S, absVal s ≤ 1) (hx1 : absVal x < 1) (Θ : R →ₐ[k] PowerSeries S)
  (hΘ : ∀ (f : R) (n : ℕ), absVal (∑ m ∈ Finset.range n,
    (↑(PowerSeries.coeff m (Θ f)) : HahnSeries ℝ κ) * x ^ m - (f : HahnSeries ℝ κ)) ≤
      absVal x ^ n)
include hS hx1 hΘ

/-- An element `f` with `|f| > |x|` has Gauss norm `|f|` and degree `0` at `|x|`. -/
theorem isGaussDominant_of_absVal_lt {f : R} (hf : absVal x < absVal (f : HahnSeries ℝ κ)) :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ f)
      (absVal (f : HahnSeries ℝ κ)) 0 := by
  have h1 := hΘ f 1
  rw [Finset.sum_range_one, pow_zero, mul_one, pow_one] at h1
  have hc0 : absVal (↑(PowerSeries.coeff 0 (Θ f)) : HahnSeries ℝ κ) =
      absVal (f : HahnSeries ℝ κ) :=
    Valuation.map_eq_of_sub_lt _ (h1.trans_lt hf)
  have heq : absVal (↑(PowerSeries.coeff 0 (Θ f)) : HahnSeries ℝ κ) * absVal x ^ 0 =
      absVal (f : HahnSeries ℝ κ) := by
    rw [pow_zero, mul_one, hc0]
  have hlt : ∀ n, 0 < n → absVal (↑(PowerSeries.coeff n (Θ f)) : HahnSeries ℝ κ) *
      absVal x ^ n < absVal (f : HahnSeries ℝ κ) := fun n hn =>
    calc _ ≤ 1 * absVal x ^ n :=
          mul_le_mul_of_nonneg_right (hS _ (PowerSeries.coeff n (Θ f)).2) zero_le
      _ ≤ absVal x ^ 1 := by
        rw [one_mul]
        exact pow_le_pow_of_le_one zero_le hx1.le hn
      _ < absVal (f : HahnSeries ℝ κ) := by rwa [pow_one]
  refine ⟨lt_of_le_of_lt zero_le hf, heq, fun n => ?_, hlt⟩
  rcases n with _ | n
  · exact heq.le
  · exact (hlt _ n.succ_pos).le

omit hS hx1 hΘ in
/-- A constant power series `C b` with `b = f ≠ 0` has Gauss norm `|f|` and degree `0`. -/
theorem isGaussDominant_of_eq_C {f : R} {b : S} (hb : Θ f = PowerSeries.C b)
    (hbf : (b : HahnSeries ℝ κ) = f) (hf : (f : HahnSeries ℝ κ) ≠ 0) :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ f)
      (absVal (f : HahnSeries ℝ κ)) 0 := by
  have heq : absVal (↑(PowerSeries.coeff 0 (Θ f)) : HahnSeries ℝ κ) * absVal x ^ 0 =
      absVal (f : HahnSeries ℝ κ) := by
    rw [hb, PowerSeries.coeff_zero_C, pow_zero, mul_one, hbf]
  have hpos : 0 < absVal (f : HahnSeries ℝ κ) := (Valuation.pos_iff _).2 hf
  have hlt : ∀ n, 0 < n → absVal (↑(PowerSeries.coeff n (Θ f)) : HahnSeries ℝ κ) *
      absVal x ^ n < absVal (f : HahnSeries ℝ κ) := fun n hn => by
    rw [hb, PowerSeries.coeff_C, ite_eq_right hn.ne', ZeroMemClass.coe_zero, map_zero, zero_mul]
    exact hpos
  refine ⟨hpos, heq, fun n => ?_, hlt⟩
  rcases n with _ | n
  · exact heq.le
  · exact (hlt _ n.succ_pos).le

omit hS hx1 hΘ in
theorem isGaussDominant_one_of_algHom :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ 1)
      (absVal ((1 : R) : HahnSeries ℝ κ)) 0 := by
  rw [map_one, OneMemClass.coe_one, map_one]
  exact isGaussDominant_one

omit hS hx1 hΘ in
/-- Gauss norms multiply under `Θ`. -/
theorem isGaussDominant_mul_of_algHom (hr : 0 < absVal x) {f g : R}
    (hf : IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ f)
      (absVal (f : HahnSeries ℝ κ)) 0)
    (hg : IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ g)
      (absVal (g : HahnSeries ℝ κ)) 0) :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ (f * g))
      (absVal ((f * g : R) : HahnSeries ℝ κ)) 0 := by
  have h := hf.mul hr hg
  rw [add_zero] at h
  rw [map_mul, MulMemClass.coe_mul, map_mul]
  exact h

omit hS hx1 hΘ in
theorem isGaussDominant_pow_of_algHom (hr : 0 < absVal x) {f : R}
    (hf : IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ f)
      (absVal (f : HahnSeries ℝ κ)) 0) (n : ℕ) :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ (f ^ n))
      (absVal ((f ^ n : R) : HahnSeries ℝ κ)) 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isGaussDominant_one_of_algHom Θ
  | succ n ih =>
    rw [pow_succ]
    exact isGaussDominant_mul_of_algHom Θ hr ih hf

omit hS hx1 hΘ in
theorem isGaussDominant_prod_of_algHom (hr : 0 < absVal x) {ι : Type*} (s : Finset ι)
    (g : ι → R)
    (hg : ∀ l ∈ s, IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x)
      (Θ (g l)) (absVal (g l : HahnSeries ℝ κ)) 0) :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ (∏ l ∈ s, g l))
      (absVal ((∏ l ∈ s, g l : R) : HahnSeries ℝ κ)) 0 :=
  Finset.prod_induction g (fun f => IsGaussDominant (Valuation.comap S.val.toRingHom absVal)
      (absVal x) (Θ f) (absVal (f : HahnSeries ℝ κ)) 0)
    (fun _ _ => isGaussDominant_mul_of_algHom Θ hr) (isGaussDominant_one_of_algHom Θ) hg

omit hΘ in
/-- If `f g` and `g` have Gauss norms `|f g|` and `|g|` and degree `0`, so has `f`. -/
theorem isGaussDominant_of_mul (hr : 0 < absVal x) {f g : R}
    (hfg : IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ (f * g))
      (absVal ((f * g : R) : HahnSeries ℝ κ)) 0)
    (hg : IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ g)
      (absVal (g : HahnSeries ℝ κ)) 0) :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ f)
      (absVal (f : HahnSeries ℝ κ)) 0 := by
  have hne : Θ f ≠ 0 := fun h => by
    have e := hfg.eq
    rw [map_mul, h, zero_mul, map_zero, map_zero, zero_mul] at e
    exact hfg.pos.ne e
  obtain ⟨i₀, hi₀⟩ := not_forall.1 fun h : ∀ n, PowerSeries.coeff n (Θ f) = 0 =>
    hne (PowerSeries.ext fun n => by rw [h n, map_zero])
  have h0 : 0 < Valuation.comap S.val.toRingHom absVal (PowerSeries.coeff i₀ (Θ f)) *
      absVal x ^ i₀ :=
    mul_pos (pos_iff_ne_zero.2 fun h => hi₀ (by
      rw [Valuation.comap_apply, Valuation.zero_iff] at h
      exact Subtype.ext h)) (pow_pos hr _)
  obtain ⟨N, d, hN⟩ :=
    exists_isGaussDominant h0 (tendsto_weight_of_absVal_le_one hS hx1 (Θ f))
  have hm := hN.mul hr hg
  rw [← map_mul] at hm
  obtain ⟨h1, h2⟩ := hm.unique hfg
  have hd : d = 0 := by omega
  rw [MulMemClass.coe_mul, map_mul] at h1
  have hN' : N = absVal (f : HahnSeries ℝ κ) := mul_right_cancel₀ hg.pos.ne' h1
  rw [hd, hN'] at hN
  exact hN

omit hS hx1 hΘ in
/-- `z^n z^{(-n)^+} = z^{n^+}` for `z ≠ 0` and `n ∈ ℤ`. -/
private theorem zpow_mul_pow_toNat {z : HahnSeries ℝ κ} (hz : z ≠ 0) (n : ℤ) :
    z ^ n * z ^ (-n).toNat = z ^ n.toNat := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [show (-(n : ℤ)).toNat = 0 by omega, Int.toNat_natCast, pow_zero, mul_one, zpow_natCast]
  · rw [neg_neg, Int.toNat_natCast, show (-(n : ℤ)).toNat = 0 by omega, pow_zero, zpow_neg,
      zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz)]

/-- **Monomials have degree `0`.** If every monomial coordinate `z_l` of a chart `C` has Gauss
norm `|z_l|` and degree `0` under `Θ`, so has every monomial `e z^m` of `C` in `R`. -/
theorem isGaussDominant_of_isMonomial (hr : 0 < absVal x) {C : Chart k κ} (hRC : C.ring ≤ R)
    (hC1 : ∀ y ∈ C.ring, absVal y ≤ 1) (hz0 : ∀ l, C.z l ≠ 0) (hzR : ∀ l, C.z l ∈ C.ring)
    (hzD : ∀ l (f : R), (f : HahnSeries ℝ κ) = C.z l →
      IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ f)
        (absVal (f : HahnSeries ℝ κ)) 0)
    (f : R) (hf : Charts.IsMonomial C f) :
    IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x) (Θ f)
      (absVal (f : HahnSeries ℝ κ)) 0 := by
  obtain ⟨e, ⟨he, he0, hei⟩, m, hfm⟩ := hf
  let eR : R := ⟨e, hRC he⟩
  have he1 : 1 ≤ absVal e := by
    have h : absVal e * absVal e⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ he0, map_one]
    calc (1 : ℝ≥0) = absVal e * absVal e⁻¹ := h.symm
      _ ≤ absVal e * 1 := mul_le_mul' le_rfl (hC1 _ hei)
      _ = absVal e := mul_one _
  have heD := isGaussDominant_of_absVal_lt hS hx1 Θ hΘ (f := eR) (hx1.trans_le he1)
  let zR : Fin C.r → R := fun l => ⟨C.z l, hRC (hzR l)⟩
  have hzD' : ∀ l (n : ℕ), IsGaussDominant (Valuation.comap S.val.toRingHom absVal) (absVal x)
      (Θ (zR l ^ n)) (absVal ((zR l ^ n : R) : HahnSeries ℝ κ)) 0 := fun l n =>
    isGaussDominant_pow_of_algHom Θ hr (hzD l (zR l) rfl) n
  have hPp := isGaussDominant_prod_of_algHom Θ hr Finset.univ (fun l => zR l ^ (m l).toNat)
    fun l _ => hzD' l _
  have hPn := isGaussDominant_prod_of_algHom Θ hr Finset.univ (fun l => zR l ^ (-m l).toNat)
    fun l _ => hzD' l _
  have hfe : f * ∏ l, zR l ^ (-m l).toNat = eR * ∏ l, zR l ^ (m l).toNat := by
    refine Subtype.ext ?_
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hfm, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun l _ => zpow_mul_pow_toNat (hz0 l) (m l))
  refine isGaussDominant_of_mul hS hx1 Θ hr ?_ hPn
  rw [hfe]
  exact isGaussDominant_mul_of_algHom Θ hr heD hPp

end Dominant

section Truncation

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {C : Chart k κ}
  [DecidableEq C.Idx] {i : C.Idx} {θ w₀ θ₀ T : HahnSeries ℝ κ}

omit [DecidableEq C.Idx] in
/-- `B = k[T, w_0, θ_0, z_j : j ≠ i]` localized lies in `l' = k(w_0, θ_0, T, z_j : j ≠ i)`. -/
theorem localRing_taylorBase_le_exchangedFieldIn :
    localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) ≤
      (exchangedFieldIn C T i w₀ θ₀).toSubalgebra := by
  have hgen : Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ) ≤
      (exchangedFieldIn C T i w₀ θ₀).toSubalgebra := by
    refine Algebra.adjoin_le fun s hs => ?_
    show s ∈ exchangedFieldIn C T i w₀ θ₀
    rw [exchangedFieldIn_eq]
    refine IntermediateField.subset_adjoin k _ ?_
    rcases hs with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))
  rintro f ⟨a, ha, s, hs, -, rfl⟩
  show a / s ∈ exchangedFieldIn C T i w₀ θ₀
  exact div_mem (hgen ha) (hgen hs)

/-- **The truncation.** Let `C` be a regular local chart of `L` with ring `R = k[z, θ]`
localized, `(w_0, θ_0)` an exchange point at the index `i` as in
`IsRegularLocalChart.exists_exchangeField`, with `P = a Q` at `(z, θ)`, `P = T^q Q` at
`(w_0, θ_0)`, `|Q| = 1` there, `σ = |T^q - a|`, `0 < σ < ω^2`, `ω ≤ |d_i a|` and
`ω |z_i - w_0| ≤ σ`, `z_i - w_0` transcendental over `l'` and `T` transcendental over `L`, and
let every zero `τ` of a non-zero polynomial over `L` of degree less than `q` have
`σ < |T - τ|^q`. Let `ψ ∈ L[Y]` be non-zero with coefficients in `R` whose packets have
monomial coefficients, `m` its packet degree, `ϖ ∈ l'` with `|z_i - w_0| < |ϖ|` and
`U' = (z_i - w_0)/ϖ`. Then there are `ψ' ∈ l'[Y]` non-zero, `N > m` and `s` with
`ψ(T) = ψ'(U') + U'^N s`, `|s| ≤ 1`, `|U'|^N < |ψ'(U')|`, exactly `m` zeros of `ψ'` with
`|τ| ≤ |U'|`, `pot(l', U', ψ') ≤ m`, and `s = ϖ^N x^n r` with `r` in the ring `R''` of
`exists_sub_truncEval_eq_mul`. -/
theorem exists_truncation [IsAlgClosed (HahnSeries ℝ κ)] {p j : ℕ} [Fact p.Prime] [CharP k p]
    {L : IntermediateField k (HahnSeries ℝ κ)} (hC : IsRegularLocalChart L C)
    (hL : Transcendental L T) {a : L} (ha : (a : HahnSeries ℝ κ) ∈ C.ring) {ω : ℝ≥0}
    (hω : ω ≤ absVal (IsRegularLocalChart.logDual hC i a : HahnSeries ℝ κ))
    (hT : absVal T ≤ 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    {G P Q : MvPolynomial (Option C.Idx) k}
    (hG : MvPolynomial.aeval (etalePoint C θ) G = 0)
    (hGY : absVal (MvPolynomial.aeval (etalePoint C θ) (MvPolynomial.pderiv none G)) = 1)
    (hg : ∃ g : Polynomial (MvPolynomial C.Idx k), G = polyOption g ∧
      (g.map (MvPolynomial.aeval C.coord).toRingHom).Monic)
    (hPQ : MvPolynomial.aeval (etalePoint C θ) P =
      (a : HahnSeries ℝ κ) * MvPolynomial.aeval (etalePoint C θ) Q)
    (hG₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0)
    (hPQ₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
      T ^ p ^ j * MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q)
    (hQ₀ : absVal (MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q) = 1)
    (hθ₀ : absVal (θ₀ - θ) < 1)
    (hσ : absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < ω ^ 2)
    (hσ0 : 0 < absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hb : ω * absVal (C.coord i - w₀) ≤ absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hx : Transcendental (exchangedFieldIn C T i w₀ θ₀) (C.coord i - w₀))
    (hsep : ∀ P : Polynomial L, P ≠ 0 → P.natDegree < p ^ j →
      ∀ τ ∈ (P.map (algebraMap L (HahnSeries ℝ κ))).roots,
        absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < absVal (T - τ) ^ p ^ j)
    {ψ : Polynomial L} (hψ : ψ ≠ 0) (hψR : ∀ n, (ψ.coeff n : HahnSeries ℝ κ) ∈ C.ring)
    (hmono : ∀ n l, (packetPoly a (p ^ j) n ψ).coeff l ≠ 0 →
      Charts.IsMonomial C ((packetPoly a (p ^ j) n ψ).coeff l : HahnSeries ℝ κ))
    {ϖ : HahnSeries ℝ κ} (hϖ : ϖ ∈ exchangedFieldIn C T i w₀ θ₀)
    (hϖx : absVal (C.coord i - w₀) < absVal ϖ) :
    ∃ (ψ' : Polynomial (exchangedFieldIn C T i w₀ θ₀)) (N : ℕ) (s : HahnSeries ℝ κ),
      ψ' ≠ 0 ∧ packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ < N ∧
      Polynomial.aeval T ψ = Polynomial.aeval ((C.coord i - w₀) / ϖ) ψ' +
        ((C.coord i - w₀) / ϖ) ^ N * s ∧
      absVal s ≤ 1 ∧
      absVal ((C.coord i - w₀) / ϖ) ^ N < absVal (Polynomial.aeval ((C.coord i - w₀) / ϖ) ψ') ∧
      Multiset.card ((ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀)
        (HahnSeries ℝ κ))).roots.filter fun τ => absVal τ ≤ absVal ((C.coord i - w₀) / ϖ)) =
        packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ ∧
      pot (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ) ψ' ≤
        packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ ∧
      ∃ n : ℕ, ∃ r ∈ taylorRing C θ T w₀ θ₀, s = ϖ ^ N * (C.coord i - w₀) ^ n * r := by
  classical
  -- the bounds of the setting
  have hR1 : ∀ y ∈ C.ring, absVal y ≤ 1 := fun y hy => hC.model.absVal_le_one hy
  have hz : ∀ j, absVal (C.coord j) ≤ 1 := fun j =>
    hR1 _ (IsRegularLocalChart.coord_mem hC j)
  have hθR : θ ∈ C.ring := hring ▸ mem_localRing_of_mem (Algebra.subset_adjoin
    (Set.mem_insert _ _))
  have hθ1 := hR1 θ hθR
  have hrω : absVal (C.coord i - w₀) < ω :=
    lt_of_mul_lt_mul_left (hb.trans_lt (hσ.trans_eq (sq ω))) zero_le
  have hω1 : ω ≤ 1 := hω.trans ((IsRegularLocalChart.absVal_logDual_le_partialCoord hC i a).trans
    (hC.model.absVal_le_one (IsRegularLocalChart.partialCoord_mem hC i ha)))
  have hr1 : absVal (C.coord i - w₀) < 1 := hrω.trans_le hω1
  have hw : absVal (w₀ - C.coord i) < 1 := by
    rw [Valuation.map_sub_swap]
    exact hr1
  have hx0 : C.coord i - w₀ ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hr0 : 0 < absVal (C.coord i - w₀) := (Valuation.pos_iff _).2 hx0
  -- the Taylor map
  obtain ⟨Θ, hΘj, hΘi, hΘθ, hΘ⟩ := exists_taylorMap hz hθ1 hT hG hGY hg hG₀ hw hθ₀ hx
  have hA := absVal_le_one_of_mem_taylorBase hz hθ1 hT hw hθ₀
  have hS : ∀ s ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)),
      absVal s ≤ 1 := fun s hs => absVal_le_one_of_mem_localRing hA hs
  have hmemB : ∀ s ∈ ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ : Set (HahnSeries ℝ κ)),
      s ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    fun s hs => mem_localRing_of_mem (Algebra.subset_adjoin hs)
  have hTB := hmemB T (Or.inl (Or.inl rfl))
  have hBl := localRing_taylorBase_le_exchangedFieldIn (C := C) (i := i) (T := T) (w₀ := w₀)
    (θ₀ := θ₀)
  -- the monomials of `C` have degree `0`
  have hzD : ∀ l (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))),
      (f : HahnSeries ℝ κ) = C.z l →
      IsGaussDominant (Valuation.comap
          (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))).val.toRingHom absVal)
        (absVal (C.coord i - w₀)) (Θ f) (absVal (f : HahnSeries ℝ κ)) 0 := by
    intro l f hf
    by_cases hl : Sum.inl l = i
    · refine isGaussDominant_of_absVal_lt hS hr1 Θ hΘ ?_
      calc absVal (C.coord i - w₀) < ω := hrω
        _ ≤ _ := hω
        _ ≤ absVal (C.normalizer i) :=
          IsRegularLocalChart.absVal_logDual_le_normalizer hC i ha
        _ = absVal (f : HahnSeries ℝ κ) := by rw [hf, ← hl]; rfl
    · exact isGaussDominant_of_eq_C Θ (hΘj (Sum.inl l) hl f ⟨C.z l, hmemB _
        (Or.inr ⟨Sum.inl l, hl, rfl⟩)⟩ hf rfl) hf.symm (hf ▸ hC.z_ne_zero l)
  -- the ring `A` of the coefficients and the map `H : A[Y] → B[[X]]`
  let A : Subring L := (localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))).toSubring.comap
    (algebraMap L (HahnSeries ℝ κ))
  have haA : a ∈ A := show (a : HahnSeries ℝ κ) ∈ _ from hring ▸ ha
  let ι : A →+* localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) :=
    ((algebraMap L (HahnSeries ℝ κ)).comp A.subtype).codRestrict _ fun c => c.2
  let tB : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) := ⟨T, hTB⟩
  let H : Polynomial A →+* PowerSeries (localRing (Algebra.adjoin k
      ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) :=
    Polynomial.eval₂RingHom (Θ.toRingHom.comp ι) (PowerSeries.C tB)
  have hψA : (ψ.coeffs : Set L) ⊆ A := fun c hc => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact show ((ψ.coeff n : L) : HahnSeries ℝ κ) ∈ _ from hring ▸ hψR n
  let ψ₀ := ψ.toSubring A hψA
  have hψ₀ : ψ₀.map A.subtype = ψ := Polynomial.map_toSubring ψ A hψA
  have hψ₀0 : ψ₀ ≠ 0 := fun h => hψ (by rw [← hψ₀, h, Polynomial.map_zero])
  -- the hypotheses of `isGaussDominant_map_packetDegree`
  have hGauss := (isGaussDominant_taylorMap hz hθ1 hT hw hθ₀ Θ hΘj hΘi hΘθ hΘ
    ⟨a, hring ▸ ha⟩ hPQ hPQ₀ hQ₀ (tB ^ p ^ j) (SubmonoidClass.coe_pow tB _) hσ hσ0 hb).2
  have hHG : H (Polynomial.X ^ p ^ j - Polynomial.C ⟨a, haA⟩) =
      PowerSeries.C (tB ^ p ^ j) - Θ ⟨a, hring ▸ ha⟩ := by
    simp only [H, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, map_pow]
    rfl
  have hn : ∀ n l (c : A), (c : L) = (packetPoly a (p ^ j) n (ψ₀.map A.subtype)).coeff l →
      c ≠ 0 → IsGaussDominant (Valuation.comap
          (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))).val.toRingHom absVal)
        (absVal (C.coord i - w₀)) (H (Polynomial.C c)) (absVal ((c : L) : HahnSeries ℝ κ)) 0 := by
    intro n l c hc hc0
    rw [hψ₀] at hc
    have hne : (packetPoly a (p ^ j) n ψ).coeff l ≠ 0 := by
      rw [← hc]
      exact fun h => hc0 (ZeroMemClass.coe_eq_zero.1 h)
    have hmc := hmono n l hne
    rw [← hc] at hmc
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact isGaussDominant_of_isMonomial hS hr1 Θ hΘ hr0 hring.le hR1 hC.z_ne_zero hC.z_mem hzD
      (ι c) hmc
  obtain ⟨Nn, -, hdom⟩ := isGaussDominant_map_packetDegree hσ0 hsep haA hψ₀0 hr0 H one_pos
    (hHG ▸ hGauss) hn fun _ P _ => tendsto_weight_of_absVal_le_one hS hr1 (H P)
  rw [one_mul, hψ₀] at hdom
  -- the sum of `H(ψ)` at `x = z_i - w_0` is `ψ(T)`
  have hev : seriesEval (C.coord i - w₀) (H ψ₀) = Polynomial.aeval T ψ := by
    have hcomp : (seriesEvalHom hS hr1).toRingHom.comp H =
        Polynomial.eval₂RingHom ((algebraMap L (HahnSeries ℝ κ)).comp A.subtype) T := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, H, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, seriesEvalHom_apply]
        exact seriesEval_eq hS hr1 fun n => by rw [truncEval_eq_sum]; exact hΘ _ n
      · simp only [RingHom.comp_apply, H, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, seriesEvalHom_apply]
        rw [← Polynomial.coe_C, seriesEval_coe hS hr1, Polynomial.aeval_C]
        rfl
    have h := congrArg (fun φ => φ ψ₀) hcomp
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      seriesEvalHom_apply, Polynomial.coe_eval₂RingHom] at h
    rw [h, ← Polynomial.eval₂_map, hψ₀, Polynomial.aeval_def]
  -- the choice of `N` and of the truncation degree `N'`
  set m := packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ with hmdef
  set x := C.coord i - w₀ with hxdef
  have hϖ0 : ϖ ≠ 0 := fun h => by
    rw [h, map_zero] at hϖx
    exact not_lt_zero hϖx
  have hϖU : ϖ * (x / ϖ) = x := mul_div_cancel₀ x hϖ0
  have hU0 : x / ϖ ≠ 0 := div_ne_zero hx0 hϖ0
  have hU1 : absVal (x / ϖ) < 1 := by
    rw [map_div₀, div_lt_one (lt_of_le_of_lt zero_le hϖx)]
    exact hϖx
  have hψT : Polynomial.aeval T ψ ≠ 0 := fun h0 => hL ⟨ψ, hψ, h0⟩
  have hτ : 0 < absVal (Polynomial.aeval T ψ) := (Valuation.pos_iff _).2 hψT
  obtain ⟨n₀, hn₀⟩ := NNReal.exists_pow_lt_of_lt_one hτ hU1
  have hUN : absVal (x / ϖ) ^ max n₀ (m + 1) < absVal (Polynomial.aeval T ψ) :=
    (pow_le_pow_of_le_one zero_le hU1.le (le_max_left _ _)).trans_lt hn₀
  have hUN0 : 0 < absVal (x / ϖ) ^ max n₀ (m + 1) :=
    pow_pos ((Valuation.pos_iff _).2 hU0) _
  obtain ⟨n₁, hn₁⟩ := NNReal.exists_pow_lt_of_lt_one hUN0 hr1
  set N := max n₀ (m + 1) with hNdef
  set N' := max n₁ N with hN'def
  have hrN' : absVal x ^ N' < absVal (x / ϖ) ^ N :=
    (pow_le_pow_of_le_one zero_le hr1.le (le_max_left _ _)).trans_lt hn₁
  have hmN : m < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have hmN' : m < N' := hmN.trans_le (le_max_right _ _)
  have hrem : absVal (truncEval x (H ψ₀) N' - Polynomial.aeval T ψ) ≤ absVal x ^ N' := by
    rw [← hev]
    exact absVal_truncEval_sub_seriesEval_le hS hr1 _ N'
  -- the polynomial `ψ' = ∑_{n < N'} h_n ϖ^n Y^n`
  have hcl : ∀ n, (↑(PowerSeries.coeff n (H ψ₀)) : HahnSeries ℝ κ) * ϖ ^ n ∈
      exchangedFieldIn C T i w₀ θ₀ := fun n =>
    mul_mem (hBl (PowerSeries.coeff n (H ψ₀)).2) (pow_mem hϖ n)
  let ψ' : Polynomial (exchangedFieldIn C T i w₀ θ₀) :=
    ∑ n ∈ Finset.range N', Polynomial.monomial n ⟨_, hcl n⟩
  have hψ'map : ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀) (HahnSeries ℝ κ)) =
      ∑ n ∈ Finset.range N', Polynomial.monomial n
        ((↑(PowerSeries.coeff n (H ψ₀)) : HahnSeries ℝ κ) * ϖ ^ n) := by
    simp only [ψ', Polynomial.map_sum, Polynomial.map_monomial]
    rfl
  have hcoeff : ∀ l, (ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀)
      (HahnSeries ℝ κ))).coeff l = if l < N' then
        (↑(PowerSeries.coeff l (H ψ₀)) : HahnSeries ℝ κ) * ϖ ^ l else 0 := fun l => by
    rw [hψ'map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have heval : Polynomial.aeval (x / ϖ) ψ' = truncEval x (H ψ₀) N' := by
    rw [truncEval_eq_sum, ← Polynomial.eval_map_algebraMap, hψ'map, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.eval_monomial, mul_assoc, ← mul_pow, hϖU]
  have hwt : ∀ l, absVal ((ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀)
      (HahnSeries ℝ κ))).coeff l) * absVal (x / ϖ) ^ l = if l < N' then
        absVal (↑(PowerSeries.coeff l (H ψ₀)) : HahnSeries ℝ κ) * absVal x ^ l else 0 :=
    fun l => by
      rw [hcoeff]
      split_ifs
      · rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul, hϖU]
      · rw [map_zero, zero_mul]
  have hhm : (↑(PowerSeries.coeff m (H ψ₀)) : HahnSeries ℝ κ) ≠ 0 := fun h => by
    have e := hdom.eq
    change absVal (↑(PowerSeries.coeff m (H ψ₀)) : HahnSeries ℝ κ) * absVal x ^ m = Nn at e
    rw [h, map_zero, zero_mul] at e
    exact hdom.pos.ne e
  have hPsi0 : ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀) (HahnSeries ℝ κ)) ≠ 0 :=
    fun h => by
      have e := hcoeff m
      rw [h, Polynomial.coeff_zero, ite_eq_left hmN'] at e
      exact mul_ne_zero hhm (pow_ne_zero _ hϖ0) e.symm
  have hnorm : gaussNorm absVal (absVal (x / ϖ))
      (ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀) (HahnSeries ℝ κ))) = Nn := by
    refine gaussNorm_eq_of (a := m) (fun l => ?_) ?_
    · rw [hwt]
      split_ifs
      · exact hdom.le l
      · exact zero_le
    · rw [hwt, ite_eq_left hmN']
      exact hdom.eq
  have hcount : Multiset.card ((ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀)
      (HahnSeries ℝ κ))).roots.filter fun τ => absVal τ ≤ absVal (x / ϖ)) = m := by
    rw [card_roots_filter_le hPsi0 (IsAlgClosed.splits _) ((Valuation.pos_iff _).2 hU0)]
    refine gaussIndex_eq_of ((Valuation.pos_iff _).2 hU0) hPsi0 ?_ fun l hl => ?_
    · rw [hnorm, hwt, ite_eq_left hmN']
      exact hdom.eq
    · rw [hnorm, hwt]
      split_ifs
      · exact hdom.lt l hl
      · exact hdom.pos
  -- the error `ψ(T) - ψ'(U')` lies in `x^N' R''`
  obtain ⟨g, hgG, -⟩ := hg
  subst hgG
  obtain ⟨r, hr, hre⟩ := exists_sub_truncEval_eq_mul hz hθ1 hT hw hθ₀ hG hGY Θ hΘj hΘi hΘ
    (M := N') (by omega) ι tB ψ₀
  have hψT' : Polynomial.aeval T ψ = ψ₀.eval₂
      ((localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))).val.toRingHom.comp ι)
        (tB : HahnSeries ℝ κ) := by
    rw [Polynomial.aeval_def, ← hψ₀, Polynomial.eval₂_map]
    exact congrArg₂ (fun φ y => Polynomial.eval₂ φ y ψ₀) (RingHom.ext fun _ => rfl) rfl
  have hrem' : Polynomial.aeval T ψ - truncEval x (H ψ₀) N' = x ^ N' * r := by
    rw [hψT']
    exact hre
  refine ⟨ψ', N, (Polynomial.aeval T ψ - truncEval x (H ψ₀) N') / (x / ϖ) ^ N,
    fun h => hPsi0 (by rw [h, Polynomial.map_zero]), hmN, ?_, ?_, ?_, hcount, ?_, ?_⟩
  · rw [heval, mul_div_cancel₀ _ (pow_ne_zero N hU0)]
    ring
  · rw [map_div₀, map_pow, div_le_one hUN0, Valuation.map_sub_swap]
    exact hrem.trans hrN'.le
  · rw [heval, Valuation.map_eq_of_sub_lt _ (hrem.trans_lt (hrN'.trans hUN))]
    exact hUN
  · rw [pot, ← hcount]
    refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun z hz => ?_)
    have h0 := hz 0 (zero_mem _)
    rw [sub_zero] at h0
    rw [show z = x / ϖ - (x / ϖ - z) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl h0.le)
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_max_right n₁ N)
    refine ⟨n, r, hr, ?_⟩
    rw [hrem', hN'def, hn, pow_add, div_pow]
    field_simp

end Truncation

end Singularity.Monomialization
