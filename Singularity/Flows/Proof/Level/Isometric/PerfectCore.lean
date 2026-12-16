/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis
import Singularity.Flows.Proof.Level.Isometric.SupField

/-!
# The residue perfect core of a level tower

This file is item F26-13 of the plan for Statement F (issue #1434), the step
`Singularity.Model.LevelTowerResiduePerfectCore` of the input `Singularity.Model.ExistsIsometricLevel`
(paragraph *The inputs at one level.* of the subsection "The descent on levels" of Section 19.3).
Let `L` be a level tower, and let `x` with `|x| ≤ 1` be within one `δ < 1` of a `p^N`-th power of
an element of `KK` of absolute value at most `1`, for every `N`. Then `x` is within less than `1`
of an element of `K'`. The proof does not use that `x` lies in `K'(η'(K))` or that `|x| ≤ 1`, so
it is stated without these hypotheses as `Singularity.Model.LevelTower.exists_sub_K'_lt_one`
(item F26-7a), which the orthonormality step over the base (item F26-7) uses for elements of `KK`
outside `K'(η'(K))`.

## Main definitions

* `Singularity.Polydisc.slice`: the slice of a series `f` at `i` for the step `q`, the series with
  coefficient `f_(i + q m)` at `m`.
* `Singularity.Model.LevelTower.ζHom`: the evaluation `ζ` of a level tower as a ring map.

## Main results

* `Singularity.Polydisc.slice_mul`: `sl_i (F H) = sl_i F · sl_0 H` when the entries of `i` are
  below `q` and `H` has coefficients only at multiples of `q`.
* `Singularity.Polydisc.valuation_cross_le`: for an isometric ring map `ψ` on bounded series, if
  `ψ(f) ψ(B) - ψ(A) ψ(g)` is at most `δ |ψ(g)| |ψ(B)|`, with `A` and `B` supported on multiples of
  `q`, then `|f_i g_i' - f_i' g_i| ≤ δ |ψ(g)|^2` for all `i` and `i'` with entries below `q`.
* `Singularity.Model.LevelTower.exists_sub_Kj_lt_one`: an element of `KKj` within one `δ < 1` of
  a `p^N`-th power of `KKj` for every `N` is within less than `1` of `Kj`.
* `Singularity.Model.LevelTower.exists_sub_Kj_lt_one_of_approx`: the same with approximants
  `ζ(A)/ζ(B)` for any `A` and `B` supported on exponents divisible by `p^N` (`IsPowSupported`).
* `Singularity.Model.LevelTower.exists_sub_Kj_lt_one_of_sum` (item F26-7d): an element of `KKj`
  within one `δ < 1` of a sum `∑_e uj^e A_e^(p^N)` with `A_e ∈ KKj`, for every `N`, is within less
  than `1` of `Kj`. `RegularKj.lean` restates it as `Singularity.Model.LevelTower.relativeCoreSum`.
* `Singularity.Model.LevelTower.exists_sub_K'_lt_one` (item F26-7a): an element of `E` within one
  `δ < 1` of a `p^N`-th power of `KK` for every `N` is within less than `1` of `K'`.
* `Singularity.Model.LevelTower.residuePerfectCore` and
  `Singularity.Model.levelTowerResiduePerfectCore`: the residue perfect core.

## Proof

Since `KK^(p^a) ⊆ KKj` (`Singularity.Model.LevelTower.pow_mem_KKj`), the hypothesis passes from `x`
to the element `u = y_(a+e)^(p^a)` of `KKj`, with the bound `δ^(1/p^e)`, for the exponent `e` of
the basis `b` of `Kj` over `K'` in `exists_basis`.

For `z ∈ KKj` within `δ` of `p^N`-th powers of `KKj`, approximate `z` by `ζ(f)/ζ(g)` and the
witness for `N` by `ζ(a)/ζ(b)`. With `q = p^N`, `A = a^q` and `B = b^q`, the series
`D = f B - A g` has `|D| ≤ δ₀ |g| |B|` for `δ₀ = max(δ, 1/2)`, since `ζ` is isometric and
`(y - y')^q = y^q - y'^q`. The series `A` and `B` have coefficients only at multiples of `q`, so
for `i` and `i'` with entries below `q` the slices satisfy
`sl_0 B · (sl_i f sl_i' g - sl_i' f sl_i g) = sl_i D sl_i' g - sl_i' D sl_i g`. Slices do not
increase the sup norm and `|sl_0 B| ≥ |B|`, so the constant term `f_i g_i' - f_i' g_i` has
absolute value at most `δ₀ |g|^2`. Choose `i₀` with `|g_i₀| > δ₀ |g|`. Then every coefficient of
`f - c g` for `c = f_i₀ / g_i₀` is at most `δ₀ |g|^2 / |g_i₀|`, so `ζ(f)/ζ(g)` is within
`δ₀ |g| / |g_i₀| < 1` of `c ∈ Kj`.

The argument uses `A` and `B` only through their supports, so it also applies to any quotient
`ζ(A)/ζ(B)` with `A` and `B` supported on multiples of `q`. A sum `∑_e uj^e A_e^q` is within `1/2`
of such a quotient: approximate each `A_e` by `ζ(a_e)/ζ(b_e)`, and note that the quotients
`ζ(A)/ζ(B)` of this kind are closed under sums and under multiplication by constants of `Kj`.

Finally write the element `c` of `Kj` near `u` as `∑ c_i b_i` with `|c_i| ≤ |c| ≤ 1`. Then
`c^(p^e) = ∑ c_i^(p^e) b_i^(p^e)` is within less than `1` of `∑ c_i^(p^e) d_i ∈ K'`, where `d_i ∈ K'`
is within less than `1` of `b_i^(p^e)`, and `x` is within less than `1` of this element.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Slice

variable {σ R : Type*} [CommRing R]

/-- The slice of `f` at `i` for the step `q`: the series with coefficient `f_(i + q m)` at `m`. -/
def slice (q : ℕ) (i : σ →₀ ℕ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun m => coeff (i + q • m) f

theorem coeff_slice (q : ℕ) (i m : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff m (slice q i f) = coeff (i + q • m) f :=
  rfl

theorem constantCoeff_slice (q : ℕ) (i : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    constantCoeff (slice q i f) = coeff i f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_slice, smul_zero, add_zero]

theorem slice_sub (q : ℕ) (i : σ →₀ ℕ) (f g : MvPowerSeries σ R) :
    slice q i (f - g) = slice q i f - slice q i g := by
  ext m
  rw [coeff_slice, map_sub, map_sub, coeff_slice, coeff_slice]

/-- **Slices of products.** If the entries of `i` are below `q` and `H` has coefficients only at
exponents with all entries divisible by `q`, then `sl_i (F H) = sl_i F · sl_0 H`. -/
theorem slice_mul {q : ℕ} (hq : 0 < q) {i : σ →₀ ℕ} (hi : ∀ s, i s < q)
    (F H : MvPowerSeries σ R) (hH : ∀ (m : σ →₀ ℕ) (s : σ), ¬q ∣ m s → coeff m H = 0) :
    slice q i (F * H) = slice q i F * slice q 0 H := by
  classical
  ext m
  rw [coeff_slice, coeff_mul, coeff_mul]
  symm
  refine Finset.sum_of_injOn (fun y => (i + q • y.1, q • y.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1 := add_left_cancel h1
    refine Prod.ext (Finsupp.ext fun s => ?_) (Finsupp.ext fun s => ?_)
    · have h := DFunLike.congr_fun h1 s
      simp only [Finsupp.smul_apply, smul_eq_mul] at h
      exact Nat.eq_of_mul_eq_mul_left hq h
    · have h := DFunLike.congr_fun h2 s
      simp only [Finsupp.smul_apply, smul_eq_mul] at h
      exact Nat.eq_of_mul_eq_mul_left hq h
  · intro y hy
    have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hy)
    refine Finset.mem_coe.2 (Finset.HasAntidiagonal.mem_antidiagonal.2 ?_)
    show i + q • y.1 + q • y.2 = i + q • m
    rw [add_assoc, ← smul_add, hy']
  · rintro ⟨U, V⟩ hUV hne
    have hUV := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hUV)
    by_contra hF
    have hV : ∀ s, q ∣ V s := fun s => by
      by_contra hs
      exact hF (by rw [hH V s hs, mul_zero])
    let b : σ →₀ ℕ := Finsupp.mapRange (· / q) (Nat.zero_div q) V
    have key : ∀ s, b s ≤ m s ∧ V s = q * b s ∧ U s = i s + q * (m s - b s) := fun s => by
      have e1 := DFunLike.congr_fun hUV s
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e1
      have e2 : V s = q * b s := by
        simp only [b, Finsupp.mapRange_apply]
        exact (Nat.mul_div_cancel' (hV s)).symm
      have his := hi s
      have e3 : b s ≤ m s := by
        have h4 : q * b s < q * (m s + 1) := by
          rw [mul_add, mul_one]
          generalize q * b s = B at e2 ⊢
          generalize q * m s = M at e1 ⊢
          omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h4)
      refine ⟨e3, e2, ?_⟩
      have h5 : q * b s ≤ q * m s := Nat.mul_le_mul_left q e3
      rw [mul_tsub]
      generalize q * b s = B at e2 h5 ⊢
      generalize q * m s = M at e1 h5 ⊢
      omega
    refine hne ⟨(m - b, b), ?_, ?_⟩
    · refine Finset.mem_coe.2 (Finset.HasAntidiagonal.mem_antidiagonal.2 ?_)
      ext s
      show (m - b) s + b s = m s
      rw [Finsupp.tsub_apply]
      have := (key s).1
      omega
    · show (i + q • (m - b), q • b) = (U, V)
      refine Prod.ext (Finsupp.ext fun s => ?_) (Finsupp.ext fun s => ?_)
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply]
        exact (key s).2.2.symm
      · simp only [Finsupp.smul_apply, smul_eq_mul]
        exact (key s).2.1.symm
  · intro y _
    rw [coeff_slice, coeff_slice, zero_add]

/-- In exponential characteristic `p`, the coefficients of `B^(p^N)` vanish at exponents with an
entry not divisible by `p^N`. -/
theorem coeff_pow_eq_zero {p : ℕ} [ExpChar R p] (B : MvPowerSeries σ R) (N : ℕ)
    {m : σ →₀ ℕ} {s : σ} (h : ¬p ^ N ∣ m s) : coeff m (B ^ p ^ N) = 0 := by
  rw [← map_iterateFrobenius_expand p (expChar_ne_zero R p) B N, coeff_map,
    coeff_expand_of_not_dvd _ _ B h, map_zero]

/-- A series is `q`-supported when its coefficient at `m` vanishes as soon as some entry of `m` is
not divisible by `q`. -/
def IsPowSupported (q : ℕ) (A : MvPowerSeries σ R) : Prop :=
  ∀ (m : σ →₀ ℕ) (s : σ), ¬q ∣ m s → coeff m A = 0

theorem isPowSupported_C (q : ℕ) (c : R) : IsPowSupported q (C c : MvPowerSeries σ R) :=
  fun m s hs => by
    classical
    rw [coeff_C]
    split_ifs with h
    · subst h
      exact absurd (dvd_zero q) hs
    · rfl

theorem isPowSupported_zero (q : ℕ) : IsPowSupported q (0 : MvPowerSeries σ R) :=
  fun m _ _ => map_zero (coeff m)

theorem isPowSupported_one (q : ℕ) : IsPowSupported q (1 : MvPowerSeries σ R) := by
  rw [← map_one C]
  exact isPowSupported_C q 1

theorem IsPowSupported.add {q : ℕ} {A B : MvPowerSeries σ R} (hA : IsPowSupported q A)
    (hB : IsPowSupported q B) : IsPowSupported q (A + B) := fun m s hs => by
  rw [map_add, hA m s hs, hB m s hs, add_zero]

theorem IsPowSupported.mul {q : ℕ} {A B : MvPowerSeries σ R} (hA : IsPowSupported q A)
    (hB : IsPowSupported q B) : IsPowSupported q (A * B) := fun m s hs => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : q ∣ x.1 s
  · have h2 : ¬q ∣ x.2 s := fun h2 => hs (by rw [← hx, Finsupp.add_apply]; exact dvd_add h1 h2)
    rw [hB _ s h2, mul_zero]
  · rw [hA _ s h1, zero_mul]

/-- In exponential characteristic `p`, a `p^N`-th power is `p^N`-supported. -/
theorem isPowSupported_pow {p : ℕ} [ExpChar R p] (B : MvPowerSeries σ R) (N : ℕ) :
    IsPowSupported (p ^ N) (B ^ p ^ N) :=
  fun _ _ hs => coeff_pow_eq_zero B N hs

end Slice

section Cross

variable {σ F Q : Type*} [Field F] [Field Q] {vF : Valuation F ℝ≥0}
  {v : Valuation Q ℝ≥0}

/-- Slices of bounded series are bounded. -/
theorem isUnitBounded_slice {f : MvPowerSeries σ F} (hf : IsUnitBounded vF f) (q : ℕ)
    (i : σ →₀ ℕ) : IsUnitBounded vF (slice q i f) :=
  isUnitBounded_of_forall fun t => by
    rw [coeff_slice]
    exact hf.coeff_le _

/-- The slice of a bounded series, as an element of the ring of bounded series. -/
def sliceR (q : ℕ) (i : σ →₀ ℕ) (x : unitBoundedSubring σ vF) : unitBoundedSubring σ vF :=
  ⟨slice q i x.1, isUnitBounded_slice x.2 q i⟩

theorem coe_sliceR (q : ℕ) (i : σ →₀ ℕ) (x : unitBoundedSubring σ vF) :
    (sliceR q i x : MvPowerSeries σ F) = slice q i x.1 :=
  rfl

variable (ψ : unitBoundedSubring σ vF →+* Q) (hψ : ∀ x, (v (ψ x) : ℝ) = unitNorm vF x.1)

include hψ in
/-- For an isometric `ψ`, each coefficient of `x` is at most `|ψ(x)|`. -/
theorem valuation_coeff_le_of_isometric (x : unitBoundedSubring σ vF) (t : σ →₀ ℕ) :
    vF (coeff t x.1) ≤ v (ψ x) := by
  rw [← NNReal.coe_le_coe, hψ]
  exact IsUnitBounded.coeff_le x.2 t

include hψ in
/-- For an isometric `ψ`, a bound of the coefficients of `x` bounds `|ψ(x)|`. -/
theorem valuation_le_of_forall_coeff_le (x : unitBoundedSubring σ vF) {M : ℝ≥0}
    (h : ∀ t, vF (coeff t x.1) ≤ M) : v (ψ x) ≤ M := by
  rw [← NNReal.coe_le_coe, hψ]
  exact unitNorm_le_of_forall M.2 fun t => NNReal.coe_le_coe.2 (h t)

include hψ in
theorem valuation_sliceR_le (q : ℕ) (i : σ →₀ ℕ) (x : unitBoundedSubring σ vF) :
    v (ψ (sliceR q i x)) ≤ v (ψ x) :=
  valuation_le_of_forall_coeff_le ψ hψ _ fun t =>
    valuation_coeff_le_of_isometric ψ hψ x (i + q • t)

include hψ in
theorem le_valuation_sliceR_zero {q : ℕ} (x : unitBoundedSubring σ vF)
    (hx : ∀ (m : σ →₀ ℕ) (s : σ), ¬q ∣ m s → coeff m x.1 = 0) :
    v (ψ x) ≤ v (ψ (sliceR q 0 x)) :=
  valuation_le_of_forall_coeff_le ψ hψ x fun t => by
    by_cases ht : ∀ s, q ∣ t s
    · have e : t = q • Finsupp.mapRange (· / q) (Nat.zero_div q) t := by
        ext s
        rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, Nat.mul_div_cancel' (ht s)]
      have hc : coeff (Finsupp.mapRange (· / q) (Nat.zero_div q) t) (sliceR q 0 x).1 =
          coeff t x.1 := by
        rw [coe_sliceR, coeff_slice, zero_add, ← e]
      rw [← hc]
      exact valuation_coeff_le_of_isometric ψ hψ _ _
    · rw [not_forall] at ht
      obtain ⟨s, hs⟩ := ht
      rw [hx t s hs, map_zero]
      exact zero_le

include hψ in
/-- **The cross bound.** Let `A` and `B` have coefficients only at multiples of `q`, with
`ψ(B) ≠ 0`, and let `|ψ(f) ψ(B) - ψ(A) ψ(g)| ≤ δ |ψ(g)| |ψ(B)|`. Then for exponents `i` and `i'`
with entries below `q`, `|f_i g_i' - f_i' g_i| ≤ δ |ψ(g)|^2`. -/
theorem valuation_cross_le {q : ℕ} (hq : 0 < q) {i i' : σ →₀ ℕ} (hi : ∀ s, i s < q)
    (hi' : ∀ s, i' s < q) (f g A B : unitBoundedSubring σ vF)
    (hA : ∀ (m : σ →₀ ℕ) (s : σ), ¬q ∣ m s → coeff m A.1 = 0)
    (hB : ∀ (m : σ →₀ ℕ) (s : σ), ¬q ∣ m s → coeff m B.1 = 0) (hB0 : ψ B ≠ 0) {δ : ℝ≥0}
    (hD : v (ψ f * ψ B - ψ A * ψ g) ≤ δ * v (ψ g) * v (ψ B)) :
    vF (coeff i f.1 * coeff i' g.1 - coeff i' f.1 * coeff i g.1) ≤ δ * v (ψ g) ^ 2 := by
  have key : sliceR q 0 B * (sliceR q i f * sliceR q i' g - sliceR q i' f * sliceR q i g) =
      sliceR q i (f * B - A * g) * sliceR q i' g - sliceR q i' (f * B - A * g) * sliceR q i g := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, coe_sliceR]
    rw [slice_sub, slice_sub, slice_mul hq hi _ _ hB, slice_mul hq hi' _ _ hB, mul_comm A.1 g.1,
      slice_mul hq hi _ _ hA, slice_mul hq hi' _ _ hA]
    ring
  have hDle : v (ψ (f * B - A * g)) ≤ δ * v (ψ g) * v (ψ B) := by
    rw [map_sub ψ, map_mul ψ, map_mul ψ]
    exact hD
  have h1 : v (ψ (sliceR q 0 B)) *
      v (ψ (sliceR q i f * sliceR q i' g - sliceR q i' f * sliceR q i g)) ≤
        δ * v (ψ g) ^ 2 * v (ψ B) := by
    rw [← map_mul v, ← map_mul ψ, key, map_sub ψ, map_mul ψ, map_mul ψ]
    have hb : ∀ i₁ i₂ : σ →₀ ℕ, v (ψ (sliceR q i₁ (f * B - A * g)) * ψ (sliceR q i₂ g)) ≤
        δ * v (ψ g) ^ 2 * v (ψ B) := fun i₁ i₂ => by
      rw [map_mul v]
      calc v (ψ (sliceR q i₁ (f * B - A * g))) * v (ψ (sliceR q i₂ g))
          ≤ (δ * v (ψ g) * v (ψ B)) * v (ψ g) :=
            mul_le_mul' ((valuation_sliceR_le ψ hψ q i₁ _).trans hDle)
              (valuation_sliceR_le ψ hψ q i₂ g)
        _ = δ * v (ψ g) ^ 2 * v (ψ B) := by ring
    exact v.map_sub_le (hb i i') (hb i' i)
  have hpos : 0 < v (ψ B) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hB0)
  have hle := le_valuation_sliceR_zero ψ hψ B hB
  have hT : v (ψ (sliceR q i f * sliceR q i' g - sliceR q i' f * sliceR q i g)) ≤
      δ * v (ψ g) ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have : δ * v (ψ g) ^ 2 * v (ψ B) < v (ψ (sliceR q 0 B)) *
        v (ψ (sliceR q i f * sliceR q i' g - sliceR q i' f * sliceR q i g)) :=
      calc δ * v (ψ g) ^ 2 * v (ψ B)
          < v (ψ (sliceR q i f * sliceR q i' g - sliceR q i' f * sliceR q i g)) * v (ψ B) :=
            mul_lt_mul_of_pos_right hlt hpos
        _ ≤ v (ψ (sliceR q i f * sliceR q i' g - sliceR q i' f * sliceR q i g)) *
            v (ψ (sliceR q 0 B)) := mul_le_mul_of_nonneg_left hle zero_le
        _ = _ := mul_comm _ _
    exact absurd h1 (not_le.2 this)
  have hc := valuation_coeff_le_of_isometric ψ hψ
    (sliceR q i f * sliceR q i' g - sliceR q i' f * sliceR q i g) 0
  simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, coe_sliceR] at hc
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_mul, constantCoeff_slice,
    constantCoeff_slice, constantCoeff_slice, constantCoeff_slice] at hc
  exact hc.trans hT

include hψ in
/-- For `δ < 1` and `ψ(g) ≠ 0`, some coefficient of `g` exceeds `δ |ψ(g)|`. -/
theorem exists_coeff_gt {g : unitBoundedSubring σ vF} (hg : ψ g ≠ 0) {δ : ℝ≥0} (hδ : δ < 1) :
    ∃ i, δ * v (ψ g) < vF (coeff i g.1) := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have hle := valuation_le_of_forall_coeff_le ψ hψ g h
  have hpos : 0 < v (ψ g) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg)
  exact absurd hle (not_le.2 (mul_lt_of_lt_one_left hpos hδ))

include hψ in
/-- **A quotient near a constant.** If `|g_i₀| > δ |ψ(g)|` and every `|f_i₀ g_i' - f_i' g_i₀|` is
at most `δ |ψ(g)|^2`, then `ψ(f)/ψ(g)` is within less than `1` of `ψ(c)` for the constant
`c = f_i₀ / g_i₀`. -/
theorem valuation_div_sub_C_lt_one {f g : unitBoundedSubring σ vF} (hg : ψ g ≠ 0) {δ : ℝ≥0}
    {i₀ : σ →₀ ℕ} (hi₀ : δ * v (ψ g) < vF (coeff i₀ g.1))
    (h : ∀ i', vF (coeff i₀ f.1 * coeff i' g.1 - coeff i' f.1 * coeff i₀ g.1) ≤
      δ * v (ψ g) ^ 2) :
    v (ψ f / ψ g - ψ ⟨C (coeff i₀ f.1 / coeff i₀ g.1), isUnitBounded_C _⟩) < 1 := by
  set c := coeff i₀ f.1 / coeff i₀ g.1 with hc
  set Cc : unitBoundedSubring σ vF := ⟨C c, isUnitBounded_C c⟩ with hCc
  have hpos : 0 < v (ψ g) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg)
  have hgi₀ : 0 < vF (coeff i₀ g.1) := lt_of_le_of_lt zero_le hi₀
  have hg0 : coeff i₀ g.1 ≠ 0 := (vF.ne_zero_iff).1 hgi₀.ne'
  have e : ψ f / ψ g - ψ Cc = ψ (f - Cc * g) / ψ g := by
    rw [map_sub, map_mul, _root_.sub_div, mul_div_assoc, div_self hg, mul_one]
  have hbound : v (ψ (f - Cc * g)) ≤ δ * v (ψ g) ^ 2 / vF (coeff i₀ g.1) :=
    valuation_le_of_forall_coeff_le ψ hψ _ fun t => by
      rw [le_div_iff₀ hgi₀, ← map_mul]
      have e2 : coeff t (f - Cc * g).1 * coeff i₀ g.1 =
          -(coeff i₀ f.1 * coeff t g.1 - coeff t f.1 * coeff i₀ g.1) := by
        simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hCc, map_sub, coeff_C_mul, hc]
        field_simp
        ring
      rw [e2, Valuation.map_neg]
      exact h t
  rw [e, map_div₀, div_lt_one hpos]
  refine hbound.trans_lt ?_
  rw [div_lt_iff₀ hgi₀]
  calc δ * v (ψ g) ^ 2 = δ * v (ψ g) * v (ψ g) := by ring
    _ < vF (coeff i₀ g.1) * v (ψ g) := mul_lt_mul_of_pos_right hi₀ hpos
    _ = v (ψ g) * vF (coeff i₀ g.1) := mul_comm _ _

end Cross

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

/-- The evaluation `ζ` of a level tower as a ring map on the bounded series over `Kj` in the fibre
variables. -/
def ζHom : unitBoundedSubring (FibreIndex n j) (E.val.comap L.Kj.subtype) →+* E.Q where
  toFun f := L.ζ ⟨f.1, f.2⟩
  map_one' := (L.ζ_C 1 ⟨1, (unitBoundedSubring _ _).one_mem⟩ (map_one C).symm).trans
    L.Kj.coe_one
  map_mul' f g := congrArg Subtype.val (L.ζ_mul ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f * g).1, (f * g).2⟩ rfl)
  map_zero' := (L.ζ_C 0 ⟨0, (unitBoundedSubring _ _).zero_mem⟩ (map_zero C).symm).trans
    L.Kj.coe_zero
  map_add' f g := congrArg Subtype.val (L.ζ_add ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f + g).1, (f + g).2⟩ rfl)

theorem valuation_ζHom (f : unitBoundedSubring (FibreIndex n j) (E.val.comap L.Kj.subtype)) :
    (E.val (L.ζHom f) : ℝ) = unitNorm (E.val.comap L.Kj.subtype) f.1 :=
  L.valuation_ζ _

theorem ζHom_C (c : L.Kj) : L.ζHom ⟨C c, isUnitBounded_C c⟩ = c :=
  L.ζ_C c _ rfl

/-- Every element of `KKj` is a limit of quotients `ζ(a)/ζ(b)` with `ζ(b) ≠ 0`. -/
theorem exists_div_ζHom {x : E.Q} (hx : x ∈ L.KKj) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ a b, L.ζHom b ≠ 0 ∧ E.val (x - L.ζHom a / L.ζHom b) < ε := by
  obtain ⟨f, g, h⟩ := L.exists_div_ζ ⟨x, hx⟩ ε hε
  by_cases hg : (L.ζ g : E.Q) = 0
  · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
    rw [hg, div_zero] at h
    rw [map_zero, zero_div]
    exact h
  · exact ⟨⟨f.1, f.2⟩, ⟨g.1, g.2⟩, hg, h⟩

variable [hp : Fact p.Prime]

/-- **The uniform perfect core of `KKj` is near `Kj`.** An element of `KKj` within one `δ < 1` of a
`p^N`-th power of an element of `KKj`, for every `N`, is within less than `1` of an element of
`Kj`. -/
theorem exists_sub_Kj_lt_one {z : E.Q} (hz : z ∈ L.KKj) {δ : ℝ≥0} (hδ : δ < 1)
    (h : ∀ N : ℕ, ∃ y ∈ L.KKj, E.val (z - y ^ p ^ N) ≤ δ) : ∃ c ∈ L.Kj, E.val (z - c) < 1 := by
  set δ₀ : ℝ≥0 := max δ (1 / 2) with hδ₀
  have hhalf : (1 / 2 : ℝ≥0) < 1 := half_lt_self one_pos
  have hδ₀1 : δ₀ < 1 := max_lt hδ hhalf
  have h12 : (1 / 2 : ℝ≥0) ≤ δ₀ := le_max_right _ _
  have hδδ₀ : δ ≤ δ₀ := le_max_left _ _
  obtain ⟨f, g, hg, hfg⟩ := L.exists_div_ζHom hz (ε := 1 / 2) (half_pos one_pos)
  obtain ⟨i₀, hi₀⟩ := exists_coeff_gt L.ζHom L.valuation_ζHom hg hδ₀1
  have hcross : ∀ i', E.val.comap L.Kj.subtype (coeff i₀ f.1 * coeff i' g.1 -
      coeff i' f.1 * coeff i₀ g.1) ≤ δ₀ * E.val (L.ζHom g) ^ 2 := by
    intro i'
    have hlt : ∀ s, (i₀ + i') s < p ^ (i₀ + i').degree := fun s =>
      (Finsupp.le_degree s _).trans_lt (Nat.lt_pow_self hp.out.one_lt)
    set N := (i₀ + i').degree
    have hq : 0 < p ^ N := pow_pos hp.out.pos N
    have hi : ∀ s, i₀ s < p ^ N := fun s =>
      lt_of_le_of_lt (by rw [Finsupp.add_apply]; exact Nat.le_add_right _ _) (hlt s)
    have hi' : ∀ s, i' s < p ^ N := fun s =>
      lt_of_le_of_lt (by rw [Finsupp.add_apply]; exact Nat.le_add_left _ _) (hlt s)
    obtain ⟨y, hy, hzy⟩ := h N
    obtain ⟨a, b, hb, hab⟩ := L.exists_div_ζHom hy (ε := 1 / 2) (half_pos one_pos)
    have hsupp : ∀ x : unitBoundedSubring (FibreIndex n j) (E.val.comap L.Kj.subtype),
        ∀ (m : FibreIndex n j →₀ ℕ) (s : FibreIndex n j), ¬p ^ N ∣ m s →
          coeff m (x ^ p ^ N).1 = 0 := fun x m s hs => by
      rw [SubmonoidClass.coe_pow]
      exact coeff_pow_eq_zero x.1 N hs
    refine valuation_cross_le L.ζHom L.valuation_ζHom hq hi hi' f g (a ^ p ^ N) (b ^ p ^ N)
      (hsupp a) (hsupp b) (by rw [map_pow]; exact pow_ne_zero _ hb) ?_
    rw [map_pow, map_pow]
    have hd : E.val (L.ζHom f / L.ζHom g - (L.ζHom a / L.ζHom b) ^ p ^ N) ≤ δ₀ := by
      have h1 : E.val (L.ζHom f / L.ζHom g - z) ≤ δ₀ := by
        rw [Valuation.map_sub_swap]
        exact hfg.le.trans h12
      have h2 : E.val (z - y ^ p ^ N) ≤ δ₀ := hzy.trans hδδ₀
      have h3 : E.val (y ^ p ^ N - (L.ζHom a / L.ζHom b) ^ p ^ N) ≤ δ₀ := by
        rw [← sub_pow_expChar_pow, map_pow]
        exact (pow_le_of_le_one zero_le (hab.le.trans hhalf.le)
          (pow_ne_zero _ hp.out.ne_zero)).trans (hab.le.trans h12)
      have e : L.ζHom f / L.ζHom g - (L.ζHom a / L.ζHom b) ^ p ^ N =
          (L.ζHom f / L.ζHom g - z) + (z - y ^ p ^ N) +
            (y ^ p ^ N - (L.ζHom a / L.ζHom b) ^ p ^ N) := by ring
      rw [e]
      exact E.val.map_add_le (E.val.map_add_le h1 h2) h3
    have e : L.ζHom f * L.ζHom b ^ p ^ N - L.ζHom a ^ p ^ N * L.ζHom g =
        (L.ζHom f / L.ζHom g - (L.ζHom a / L.ζHom b) ^ p ^ N) *
          (L.ζHom g * L.ζHom b ^ p ^ N) := by
      have hbq : L.ζHom b ^ p ^ N ≠ 0 := pow_ne_zero _ hb
      rw [div_pow, div_sub_div _ _ hg hbq, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hg hbq)]
      ring
    rw [e, map_mul, map_mul]
    calc E.val (L.ζHom f / L.ζHom g - (L.ζHom a / L.ζHom b) ^ p ^ N) *
          (E.val (L.ζHom g) * E.val (L.ζHom b ^ p ^ N))
        ≤ δ₀ * (E.val (L.ζHom g) * E.val (L.ζHom b ^ p ^ N)) :=
          mul_le_mul_of_nonneg_right hd zero_le
      _ = δ₀ * E.val (L.ζHom g) * E.val (L.ζHom b ^ p ^ N) := by ring
  have hcl := valuation_div_sub_C_lt_one L.ζHom L.valuation_ζHom hg hi₀ hcross
  rw [L.ζHom_C] at hcl
  refine ⟨_, (coeff i₀ f.1 / coeff i₀ g.1 : L.Kj).2, ?_⟩
  have e : z - ((coeff i₀ f.1 / coeff i₀ g.1 : L.Kj) : E.Q) =
      (z - L.ζHom f / L.ζHom g) +
        (L.ζHom f / L.ζHom g - ((coeff i₀ f.1 / coeff i₀ g.1 : L.Kj) : E.Q)) := by ring
  rw [e]
  exact E.val.map_add_lt (hfg.trans hhalf) hcl

/-- **The perfect core of `KKj` with general approximants.** An element `z` of `KKj` that, for
every `N`, is within one `δ < 1` of a quotient `ζ(A)/ζ(B)` with `A` and `B` both `p^N`-supported
is within less than `1` of an element of `Kj`. -/
theorem exists_sub_Kj_lt_one_of_approx {z : E.Q} (hz : z ∈ L.KKj) {δ : ℝ≥0} (hδ : δ < 1)
    (h : ∀ N : ℕ, ∃ A B : unitBoundedSubring (FibreIndex n j) (E.val.comap L.Kj.subtype),
      IsPowSupported (p ^ N) A.1 ∧ IsPowSupported (p ^ N) B.1 ∧ L.ζHom B ≠ 0 ∧
        E.val (z - L.ζHom A / L.ζHom B) ≤ δ) :
    ∃ c ∈ L.Kj, E.val (z - c) < 1 := by
  set δ₀ : ℝ≥0 := max δ (1 / 2) with hδ₀
  have hhalf : (1 / 2 : ℝ≥0) < 1 := half_lt_self one_pos
  have hδ₀1 : δ₀ < 1 := max_lt hδ hhalf
  have h12 : (1 / 2 : ℝ≥0) ≤ δ₀ := le_max_right _ _
  have hδδ₀ : δ ≤ δ₀ := le_max_left _ _
  obtain ⟨f, g, hg, hfg⟩ := L.exists_div_ζHom hz (ε := 1 / 2) (half_pos one_pos)
  obtain ⟨i₀, hi₀⟩ := exists_coeff_gt L.ζHom L.valuation_ζHom hg hδ₀1
  have hcross : ∀ i', E.val.comap L.Kj.subtype (coeff i₀ f.1 * coeff i' g.1 -
      coeff i' f.1 * coeff i₀ g.1) ≤ δ₀ * E.val (L.ζHom g) ^ 2 := by
    intro i'
    have hlt : ∀ s, (i₀ + i') s < p ^ (i₀ + i').degree := fun s =>
      (Finsupp.le_degree s _).trans_lt (Nat.lt_pow_self hp.out.one_lt)
    set N := (i₀ + i').degree
    have hq : 0 < p ^ N := pow_pos hp.out.pos N
    have hi : ∀ s, i₀ s < p ^ N := fun s =>
      lt_of_le_of_lt (by rw [Finsupp.add_apply]; exact Nat.le_add_right _ _) (hlt s)
    have hi' : ∀ s, i' s < p ^ N := fun s =>
      lt_of_le_of_lt (by rw [Finsupp.add_apply]; exact Nat.le_add_left _ _) (hlt s)
    obtain ⟨A, B, hA, hB, hB0, hzAB⟩ := h N
    refine valuation_cross_le L.ζHom L.valuation_ζHom hq hi hi' f g A B hA hB hB0 ?_
    have hd : E.val (L.ζHom f / L.ζHom g - L.ζHom A / L.ζHom B) ≤ δ₀ := by
      have h1 : E.val (L.ζHom f / L.ζHom g - z) ≤ δ₀ := by
        rw [Valuation.map_sub_swap]
        exact hfg.le.trans h12
      have e : L.ζHom f / L.ζHom g - L.ζHom A / L.ζHom B =
          (L.ζHom f / L.ζHom g - z) + (z - L.ζHom A / L.ζHom B) := by ring
      rw [e]
      exact E.val.map_add_le h1 (hzAB.trans hδδ₀)
    have e : L.ζHom f * L.ζHom B - L.ζHom A * L.ζHom g =
        (L.ζHom f / L.ζHom g - L.ζHom A / L.ζHom B) * (L.ζHom g * L.ζHom B) := by
      rw [div_sub_div _ _ hg hB0, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hg hB0)]
      ring
    rw [e, map_mul, map_mul]
    calc E.val (L.ζHom f / L.ζHom g - L.ζHom A / L.ζHom B) *
          (E.val (L.ζHom g) * E.val (L.ζHom B))
        ≤ δ₀ * (E.val (L.ζHom g) * E.val (L.ζHom B)) :=
          mul_le_mul_of_nonneg_right hd zero_le
      _ = δ₀ * E.val (L.ζHom g) * E.val (L.ζHom B) := by ring
  have hcl := valuation_div_sub_C_lt_one L.ζHom L.valuation_ζHom hg hi₀ hcross
  rw [L.ζHom_C] at hcl
  refine ⟨_, (coeff i₀ f.1 / coeff i₀ g.1 : L.Kj).2, ?_⟩
  have e : z - ((coeff i₀ f.1 / coeff i₀ g.1 : L.Kj) : E.Q) =
      (z - L.ζHom f / L.ζHom g) +
        (L.ζHom f / L.ζHom g - ((coeff i₀ f.1 / coeff i₀ g.1 : L.Kj) : E.Q)) := by ring
  rw [e]
  exact E.val.map_add_lt (hfg.trans hhalf) hcl

omit hp in
/-- **Sums of `q`-th powers of quotients.** A finite sum `∑_e c_e (ζ(a_e)/ζ(b_e))^(p^N)` with
constants `c_e` of `Kj` is a quotient `ζ(A)/ζ(B)` with `A` and `B` both `p^N`-supported. -/
theorem exists_ζHom_div_eq_sum {ι : Type*} (s : Finset ι) (N : ℕ) (c : ι → L.Kj)
    (a b : ι → unitBoundedSubring (FibreIndex n j) (E.val.comap L.Kj.subtype))
    (hb : ∀ e, L.ζHom (b e) ≠ 0) :
    ∃ A B : unitBoundedSubring (FibreIndex n j) (E.val.comap L.Kj.subtype),
      IsPowSupported (p ^ N) A.1 ∧ IsPowSupported (p ^ N) B.1 ∧ L.ζHom B ≠ 0 ∧
        L.ζHom A / L.ζHom B = ∑ e ∈ s, (c e : E.Q) * (L.ζHom (a e) / L.ζHom (b e)) ^ p ^ N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, isPowSupported_zero _, isPowSupported_one _, ?_, ?_⟩
    · rw [map_one]
      exact one_ne_zero
    · rw [map_zero, zero_div, Finset.sum_empty]
  | insert e s he ih =>
    obtain ⟨A, B, hA, hB, hB0, hAB⟩ := ih
    let ce : unitBoundedSubring (FibreIndex n j) (E.val.comap L.Kj.subtype) :=
      ⟨C (c e), isUnitBounded_C _⟩
    have hce : L.ζHom ce = c e := L.ζHom_C (c e)
    have hbq : L.ζHom (b e) ^ p ^ N ≠ 0 := pow_ne_zero _ (hb e)
    refine ⟨A * b e ^ p ^ N + ce * a e ^ p ^ N * B, B * b e ^ p ^ N, ?_, ?_, ?_, ?_⟩
    · rw [AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
        SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
      exact (hA.mul (isPowSupported_pow _ N)).add
        (((isPowSupported_C _ _).mul (isPowSupported_pow _ N)).mul hB)
    · rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      exact hB.mul (isPowSupported_pow _ N)
    · rw [map_mul, map_pow]
      exact mul_ne_zero hB0 hbq
    · rw [Finset.sum_insert he, ← hAB, map_add, map_mul, map_mul, map_mul, map_mul, map_pow,
        map_pow, hce, div_pow]
      field_simp
      ring

/-- **The relative core of `KKj` in sum form** (item F26-7d). An element `z` of `KKj` that, for
every `N`, is within one `δ < 1` of a sum `∑_e uj^e A_e^(p^N)` over the exponents `e` with entries
below `p^N`, with `A_e ∈ KKj`, is within less than `1` of an element of `Kj`. This is the body of
`Singularity.Model.LevelTower.RelativeCoreSum`, which `RegularKj.lean` defines and proves from this
theorem as `relativeCoreSum`. -/
theorem exists_sub_Kj_lt_one_of_sum :
    ∀ z ∈ L.KKj, ∀ δ : ℝ≥0, δ < 1 → (∀ N : ℕ, ∃ A : (Fin j → Fin (p ^ N)) → E.Q,
      (∀ e, A e ∈ L.KKj) ∧
        E.val (z - ∑ e, (∏ i, (L.uj i : E.Q) ^ (e i : ℕ)) * A e ^ p ^ N) ≤ δ) →
      ∃ c ∈ L.Kj, E.val (z - c) < 1 := by
  intro z hz δ hδ h
  have hhalf : (1 / 2 : ℝ≥0) < 1 := half_lt_self one_pos
  refine L.exists_sub_Kj_lt_one_of_approx hz (δ := max δ (1 / 2)) (max_lt hδ hhalf) fun N => ?_
  obtain ⟨A, hA, hzA⟩ := h N
  choose a b hb hab using fun e => L.exists_div_ζHom (hA e) (ε := 1 / 2) (half_pos one_pos)
  obtain ⟨c, hc⟩ : ∃ c : (Fin j → Fin (p ^ N)) → L.Kj,
      ∀ e, (c e : E.Q) = ∏ i, (L.uj i : E.Q) ^ (e i : ℕ) :=
    ⟨fun e => ∏ i, L.uj i ^ (e i : ℕ), fun e => by push_cast; rfl⟩
  obtain ⟨A', B', hA', hB', hB0, hAB⟩ := L.exists_ζHom_div_eq_sum Finset.univ N c a b hb
  refine ⟨A', B', hA', hB', hB0, ?_⟩
  have hu : ∀ i, E.val (L.uj i : E.Q) = 1 := fun i => L.isOrthonormalPBasis_uj.2 i
  have hsum : E.val (∑ e, (∏ i, (L.uj i : E.Q) ^ (e i : ℕ)) * A e ^ p ^ N -
      L.ζHom A' / L.ζHom B') ≤ 1 / 2 := by
    rw [hAB, ← Finset.sum_sub_distrib]
    refine E.val.map_sum_le fun e _ => ?_
    rw [← hc e, ← mul_sub, map_mul, hc e, map_prod,
      Finset.prod_eq_one fun i _ => by rw [map_pow, hu i, one_pow], one_mul,
      ← sub_pow_expChar_pow, map_pow]
    exact (pow_le_of_le_one zero_le ((hab e).le.trans hhalf.le)
      (pow_ne_zero _ hp.out.ne_zero)).trans (hab e).le
  have e : z - L.ζHom A' / L.ζHom B' =
      (z - ∑ e, (∏ i, (L.uj i : E.Q) ^ (e i : ℕ)) * A e ^ p ^ N) +
        (∑ e, (∏ i, (L.uj i : E.Q) ^ (e i : ℕ)) * A e ^ p ^ N - L.ζHom A' / L.ζHom B') := by
    ring
  rw [e]
  exact E.val.map_add_le (hzA.trans (le_max_left _ _)) (hsum.trans (le_max_right _ _))

/-- **The uniform perfect core of `KK` is near `K'`** (item F26-7a). In a level tower, an element
`x` of `E` that is within one `δ < 1` of the `p^N`-th power of an element of `KK` of absolute value
at most `1`, for every `N`, is within less than `1` of an element of `K'`. Neither `x ∈ K'(η'(K))`
nor `|x| ≤ 1` is assumed. -/
theorem exists_sub_K'_lt_one {x : E.Q} {δ : ℝ≥0} (hδ : δ < 1)
    (h : ∀ N : ℕ, ∃ y ∈ L.KK, E.val y ≤ 1 ∧ E.val (x - y ^ p ^ N) ≤ δ) :
    ∃ c ∈ L.K', E.val (x - c) < 1 := by
  choose y hyKK hy1 hy using h
  obtain ⟨d, e, b, hb, hspan, hbound⟩ := L.exists_basis
  have hw : ∀ N, y (S.a + N) ^ p ^ S.a ∈ L.KKj := fun N => L.pow_mem_KKj (hyKK _)
  have hw1 : E.val (y (S.a + e) ^ p ^ S.a) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le (hy1 _)
  have hxw : ∀ N, E.val (x - (y (S.a + N) ^ p ^ S.a) ^ p ^ N) ≤ δ := fun N => by
    rw [← pow_mul, ← pow_add]
    exact hy _
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  set δ' : ℝ≥0 := δ ^ (((p ^ e : ℕ) : ℝ)⁻¹) with hδ'
  have hδ'1 : δ' < 1 := NNReal.rpow_lt_one hδ (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hpe))
  have hδ'e : δ' ^ p ^ e = δ := NNReal.rpow_inv_natCast_pow δ hpe
  obtain ⟨c, hcKj, hc⟩ := L.exists_sub_Kj_lt_one (hw e) hδ'1 fun N =>
    ⟨y (S.a + (e + N)) ^ p ^ S.a, hw _, by
      rw [← pow_le_pow_iff_left₀ zero_le zero_le hpe, hδ'e, ← map_pow, sub_pow_expChar_pow]
      have e1 : ((y (S.a + (e + N)) ^ p ^ S.a) ^ p ^ N) ^ p ^ e =
          (y (S.a + (e + N)) ^ p ^ S.a) ^ p ^ (e + N) := by
        rw [← pow_mul, ← pow_add, add_comm N e]
      rw [e1]
      have e2 : (y (S.a + e) ^ p ^ S.a) ^ p ^ e - (y (S.a + (e + N)) ^ p ^ S.a) ^ p ^ (e + N) =
          -(x - (y (S.a + e) ^ p ^ S.a) ^ p ^ e) +
            (x - (y (S.a + (e + N)) ^ p ^ S.a) ^ p ^ (e + N)) := by ring
      rw [e2]
      exact E.val.map_add_le ((Valuation.map_neg _ _).trans_le (hxw e)) (hxw (e + N))⟩
  have hc1 : E.val c ≤ 1 := by
    have e1 : c = y (S.a + e) ^ p ^ S.a - (y (S.a + e) ^ p ^ S.a - c) := by ring
    rw [e1]
    exact E.val.map_sub_le hw1 hc.le
  obtain ⟨cc, hccK', hcsum⟩ := hspan c hcKj
  choose dd hddK' hdd using fun i => (hb i).2.2
  have hcc1 : ∀ i, E.val (cc i) ≤ 1 := fun i =>
    (hbound cc hccK' i).trans (by rw [← hcsum]; exact hc1)
  refine ⟨∑ i, cc i ^ p ^ e * dd i,
    L.K'.sum_mem fun i _ => L.K'.mul_mem (L.K'.pow_mem (hccK' i) _) (hddK' i), ?_⟩
  have hpow : c ^ p ^ e = ∑ i, cc i ^ p ^ e * b i ^ p ^ e := by
    have h1 := map_sum (iterateFrobenius E.Q p e) (fun i => cc i * b i) Finset.univ
    simp only [iterateFrobenius_def, mul_pow] at h1
    rw [hcsum, h1]
  have h1 : E.val (x - (y (S.a + e) ^ p ^ S.a) ^ p ^ e) < 1 := (hxw e).trans_lt hδ
  have h2 : E.val ((y (S.a + e) ^ p ^ S.a) ^ p ^ e - c ^ p ^ e) < 1 := by
    rw [← sub_pow_expChar_pow, map_pow]
    exact pow_lt_one₀ zero_le hc hpe
  have h3 : E.val (c ^ p ^ e - ∑ i, cc i ^ p ^ e * dd i) < 1 := by
    rw [hpow, ← Finset.sum_sub_distrib]
    refine E.val.map_sum_lt one_ne_zero fun i _ => ?_
    rw [← mul_sub, map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hcc1 i))).trans_lt (hdd i)
  have e1 : x - ∑ i, cc i ^ p ^ e * dd i = (x - (y (S.a + e) ^ p ^ S.a) ^ p ^ e) +
      ((y (S.a + e) ^ p ^ S.a) ^ p ^ e - c ^ p ^ e) + (c ^ p ^ e - ∑ i, cc i ^ p ^ e * dd i) := by
    ring
  rw [e1]
  exact E.val.map_add_lt (E.val.map_add_lt h1 h2) h3

/-- **The residue perfect core** (item F26-13). In a level tower, an element `x` with `|x| ≤ 1`
that is within one `δ < 1` of the `p^N`-th power of an element of `KK` of absolute value at most
`1`, for every `N`, is within less than `1` of an element of `K'`. This is
`Singularity.Model.LevelTower.exists_sub_K'_lt_one` restricted to `x ∈ K'(η'(K))`. -/
theorem residuePerfectCore : L.ResiduePerfectCore :=
  fun _ _ _ _ hδ h => L.exists_sub_K'_lt_one hδ h

end LevelTower

section Step

variable (k : Type u) [Field k] (p : ℕ)

/-- **The residue perfect core** (step of item F26, item F26-13). Every level tower has the residue
perfect core. The exponent `p` is prime, since it is the characteristic of the field `K` and the
exponential characteristic of `E`. -/
theorem levelTowerResiduePerfectCore : LevelTowerResiduePerfectCore k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β _ E _ L
  have hp : p.Prime :=
    (expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one K p)
  have := Fact.mk hp
  exact L.residuePerfectCore

end Step

end Model

end Singularity
