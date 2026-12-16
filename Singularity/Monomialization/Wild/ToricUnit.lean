/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Outside

/-!
# The unit monomial in toric coordinates

The outside case of Section 16.5 of Volume 10 of the handbook, for any number `r` of monomial coordinates. Let `S` be a monomial chart with monomial coordinates `x_1, …, x_r`, let `u ≠ 0`, and let `(-g, e)` generate the group `Λ` of `(α, n) ∈ ℤ^r × ℤ` with `|x^α u^n| = 1` (Lemma 16.5.2, `exists_unitMonomial`), with unit monomial `ζ = u^e x^{-g}` and an index `m` with `A g_m + B e = 1` (Definition 16.5.3(a), `gcdA_mul_add_gcdB_mul`). The toric coordinates are the monomial coordinates with `x_m` replaced by the new coordinate `x' = u^A x_m^B` (`newCoord`).

The change from `(u, x)` to `(x', ζ)` is unimodular: the exponent map `(n, α) ↦ (β, c)` with `u^n x^α = x'^β ζ^c` is an additive bijection `ℤ × ℤ^r ≃ ℤ^r × ℤ`. So every monomial in `u` and `x` is a monomial in the toric coordinates times a power of the unit monomial `ζ`, and conversely. The values `|x'^β|` determine `β`, so the values of the toric coordinates form a basis of `Γ_S + ℤ|u|` in multiplicative form. In a chart in which the toric coordinates are monomials and `ζ` is a unit, `u` and the old coordinates `x_i` are monomials.

This is item O2 of the plan for Statement M. Definition 16.5.3 and its checks, in the form with `x_m` written out, are in `OneVariable/Outside.lean`: the formulas `x_m = x'^e ζ^{-A} ∏_{i ≠ m} x_i^{-A g_i}` and `u = x'^{g_m} ζ^B ∏_{i ≠ m} x_i^{B g_i}` are `z_eq_newCoord` and `eq_newCoord`, and the basis check in additive form is `range_exchangedOrder` with `exchangedOrder_injective`.

## Main definitions

* `toricCoord S u g e m`: the toric coordinates, `x'` at `m` and `x_i` at `i ≠ m`.
* `toricZMonomial S u g e m β`: the Laurent monomial `x'^β` in the toric coordinates.
* `toricExp g e m` and `toricExpInv g e m`: the exponent maps `(n, α) ↦ (β, c)` and back.
* `toricExpEquiv`: the unimodular change of exponents, an additive bijection `ℤ × ℤ^r ≃ ℤ^r × ℤ`.

## Main results

* `toricZMonomial_mul_zpow`: `x'^β ζ^c = u^n x^α` for `(n, α) = toricExpInv (β, c)`.
* `adjMonomial_eq_toricZMonomial_mul_zpow`: `u^n x^α = x'^β ζ^c` for `(β, c) = toricExp (n, α)`.
* `absVal_adjMonomial_eq_absVal_toricZMonomial`: `|u^n x^α| = |x'^β|`, since `|ζ| = 1`.
* `absVal_toricZMonomial_eq_iff`: `|x'^β| = |x'^β'|` exactly when `β = β'`.
* `isMonomial_adjMonomial_of_toric`, `isMonomial_of_toric` and `isMonomial_z_of_toric`: in a chart in which the toric coordinates are monomials and `ζ` is a unit, every `u^n x^α` is a monomial, in particular `u` and the `x_i`.

## Choices

The exchange exponents are the Bézout pair `A = gcdA g_m e`, `B = gcdB g_m e` of `newCoord`, and the hypothesis `A g_m + B e = 1` is stated as in `OneVariable/Outside.lean`. The group `Λ` enters only through the hypothesis that `|u^n x^α| = 1` forces `(n, α) ∈ ℤ(e, -g)`, which is one direction of `exists_unitMonomial`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

section Exponents

variable {r : ℕ} {g : Fin r → ℤ} {e : ℕ} {m : Fin r}

/-- The exponents `(β, c)` of `u^n x^α = x'^β ζ^c` in the toric coordinates and the unit monomial: `c = B n - A α_m`, `β_m = g_m n + e α_m` and `β_i = α_i + c g_i` for `i ≠ m`. -/
def toricExp (g : Fin r → ℤ) (e : ℕ) (m : Fin r) (b : ℤ × (Fin r → ℤ)) : (Fin r → ℤ) × ℤ :=
  (Function.update (fun i => b.2 i + (Int.gcdB (g m) e * b.1 - Int.gcdA (g m) e * b.2 m) * g i)
    m (g m * b.1 + e * b.2 m), Int.gcdB (g m) e * b.1 - Int.gcdA (g m) e * b.2 m)

/-- The exponents `(n, α)` of `x'^β ζ^c = u^n x^α` for `x' = u^A x_m^B` and `ζ = u^e x^{-g}`: `n = A β_m + e c`, `α_m = B β_m - c g_m` and `α_i = β_i - c g_i` for `i ≠ m`. -/
def toricExpInv (g : Fin r → ℤ) (e : ℕ) (m : Fin r) (c : (Fin r → ℤ) × ℤ) : ℤ × (Fin r → ℤ) :=
  (Int.gcdA (g m) e * c.1 m + e * c.2,
    Function.update (fun i => c.1 i - c.2 * g i) m (Int.gcdB (g m) e * c.1 m - c.2 * g m))

variable (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
include hAB

theorem toricExpInv_toricExp (b : ℤ × (Fin r → ℤ)) : toricExpInv g e m (toricExp g e m b) = b := by
  obtain ⟨n, α⟩ := b
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [toricExpInv, toricExp, Function.update_self]
    linear_combination n * hAB
  · rcases eq_or_ne i m with rfl | hi
    · simp only [toricExpInv, toricExp, Function.update_self]
      linear_combination α i * hAB
    · simp only [toricExpInv, toricExp, Function.update_of_ne hi]
      ring

theorem toricExp_toricExpInv (c : (Fin r → ℤ) × ℤ) : toricExp g e m (toricExpInv g e m c) = c := by
  obtain ⟨β, t⟩ := c
  have ht : Int.gcdB (g m) e * (Int.gcdA (g m) e * β m + e * t) -
      Int.gcdA (g m) e * (Int.gcdB (g m) e * β m - t * g m) = t := by
    linear_combination t * hAB
  refine Prod.ext (funext fun i => ?_) ?_
  · rcases eq_or_ne i m with rfl | hi
    · simp only [toricExp, toricExpInv, Function.update_self]
      linear_combination β i * hAB
    · simp only [toricExp, toricExpInv, Function.update_self, Function.update_of_ne hi, ht]
      ring
  · simpa only [toricExp, toricExpInv, Function.update_self] using ht

/-- The change of exponents from `(u, x)` to `(x', ζ)` is unimodular: `toricExp` is an additive bijection `ℤ × ℤ^r ≃ ℤ^r × ℤ` with inverse `toricExpInv`. -/
def toricExpEquiv : ℤ × (Fin r → ℤ) ≃+ (Fin r → ℤ) × ℤ where
  toFun := toricExp g e m
  invFun := toricExpInv g e m
  left_inv := toricExpInv_toricExp hAB
  right_inv := toricExp_toricExpInv hAB
  map_add' b b' := by
    refine Prod.ext (funext fun i => ?_) ?_
    · rcases eq_or_ne i m with rfl | hi
      · simp only [toricExp, Prod.fst_add, Prod.snd_add, Pi.add_apply, Function.update_self]
        ring
      · simp only [toricExp, Prod.fst_add, Prod.snd_add, Pi.add_apply, Function.update_of_ne hi]
        ring
    · simp only [toricExp, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring

omit hAB in
/-- The generator `t (e, -g)` of `Λ` has the exponents `(0, t)`: it is `ζ^t`. -/
theorem toricExpInv_zero_fst (t : ℤ) : toricExpInv g e m (0, t) = t • ((e : ℤ), -g) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [toricExpInv, mul_comm]
  · rcases eq_or_ne i m with rfl | hi
    · simp [toricExpInv]
    · simp [toricExpInv]

end Exponents

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {C : Chart k κ}
  {u : HahnSeries ℝ κ} {g : Fin C.r → ℤ} {e : ℕ} {m : Fin C.r}

/-- The toric coordinates: the monomial coordinates of `C` with `x_m` replaced by the new coordinate `x' = u^A x_m^B` of Definition 16.5.3(a). -/
noncomputable def toricCoord (C : Chart k κ) (u : HahnSeries ℝ κ) (g : Fin C.r → ℤ) (e : ℕ)
    (m : Fin C.r) : Fin C.r → HahnSeries ℝ κ :=
  Function.update C.z m (newCoord C u g e m)

/-- The Laurent monomial `x'^β = ∏_i x'_i^{β_i}` in the toric coordinates. -/
noncomputable def toricZMonomial (C : Chart k κ) (u : HahnSeries ℝ κ) (g : Fin C.r → ℤ) (e : ℕ)
    (m : Fin C.r) (β : Fin C.r → ℤ) : HahnSeries ℝ κ :=
  ∏ i, toricCoord C u g e m i ^ β i

theorem toricCoord_ne_zero (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (i : Fin C.r) :
    toricCoord C u g e m i ≠ 0 := by
  rw [toricCoord, Function.update_apply]
  split_ifs with hi
  · exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ (hz m))
  · exact hz i

theorem toricZMonomial_zero : toricZMonomial C u g e m 0 = 1 := by
  simp [toricZMonomial]

theorem toricZMonomial_add (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (β β' : Fin C.r → ℤ) :
    toricZMonomial C u g e m (β + β') = toricZMonomial C u g e m β * toricZMonomial C u g e m β' :=
  by simp only [toricZMonomial, Pi.add_apply, zpow_add₀ (toricCoord_ne_zero hz hu _),
    Finset.prod_mul_distrib]

theorem toricZMonomial_ne_zero (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (β : Fin C.r → ℤ) :
    toricZMonomial C u g e m β ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (toricCoord_ne_zero hz hu i)

/-- The toric coordinate `x'_i` is `x'^{e_i}`. -/
theorem toricZMonomial_single (i : Fin C.r) :
    toricZMonomial C u g e m (Pi.single i 1) = toricCoord C u g e m i := by
  classical
  rw [toricZMonomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- The monomial `x'^β` splits as `x'^{β_m} ∏_{i ≠ m} x_i^{β_i}`. -/
theorem toricZMonomial_eq_mul_update (β : Fin C.r → ℤ) :
    toricZMonomial C u g e m β =
      newCoord C u g e m ^ β m * zMonomial C (Function.update β m 0) := by
  classical
  rw [toricZMonomial, zMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase Finset.univ (fun i => C.z i ^ Function.update β m 0 i)
      (Finset.mem_univ m)]
  simp only [toricCoord, Function.update_self, zpow_zero, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hi)])

/-- The new coordinate is the monomial `x' = (u, x)^{(A, B e_m)}`. -/
theorem adjMonomial_eq_newCoord :
    adjMonomial C u (Int.gcdA (g m) e, Pi.single m (Int.gcdB (g m) e)) = newCoord C u g e m := by
  have h : (Pi.single m (Int.gcdB (g m) e) : Fin C.r → ℤ) = Int.gcdB (g m) e • Pi.single m 1 := by
    ext i
    rcases eq_or_ne i m with rfl | hi
    · simp
    · simp [hi]
  rw [adjMonomial, h, zMonomial_zsmul, zMonomial_single, newCoord]

theorem adjMonomial_zero_fst (α : Fin C.r → ℤ) : adjMonomial C u (0, α) = zMonomial C α := by
  simp [adjMonomial]

/-- The unimodular change, from `(x', ζ)` to `(u, x)`: `x'^β ζ^c = u^n x^α` for `(n, α) = toricExpInv (β, c)`, where `ζ = u^e x^{-g}` and `x' = u^A x_m^B`. -/
theorem toricZMonomial_mul_zpow (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (β : Fin C.r → ℤ) (c : ℤ) :
    toricZMonomial C u g e m β * adjMonomial C u ((e : ℤ), -g) ^ c =
      adjMonomial C u (toricExpInv g e m (β, c)) := by
  have hv : toricExpInv g e m (β, c) =
      β m • (Int.gcdA (g m) e, Pi.single m (Int.gcdB (g m) e)) + ((0 : ℤ), Function.update β m 0) +
        c • ((e : ℤ), -g) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [toricExpInv, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · rcases eq_or_ne i m with rfl | hi
      · simp [toricExpInv]
        ring
      · simp [toricExpInv, hi]
        ring
  rw [hv, adjMonomial_add hu hz, adjMonomial_add hu hz, adjMonomial_zsmul, adjMonomial_zsmul,
    adjMonomial_eq_newCoord, adjMonomial_zero_fst, toricZMonomial_eq_mul_update]

/-- The unimodular change, from `(u, x)` to `(x', ζ)`: if `A g_m + B e = 1`, then `u^n x^α = x'^β ζ^c` for `(β, c) = toricExp (n, α)`. Every monomial in `u` and `x` is a monomial in the toric coordinates times a power of the unit monomial. -/
theorem adjMonomial_eq_toricZMonomial_mul_zpow (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (b : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C u b = toricZMonomial C u g e m (toricExp g e m b).1 *
      adjMonomial C u ((e : ℤ), -g) ^ (toricExp g e m b).2 := by
  rw [toricZMonomial_mul_zpow hz hu, toricExpInv_toricExp hAB]

/-- The toric coordinates are monomials in `u` and `x`: `x'_i = (u, x)^{b}` for `b = toricExpInv (e_i, 0)`. -/
theorem toricCoord_eq_adjMonomial (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (i : Fin C.r) :
    toricCoord C u g e m i = adjMonomial C u (toricExpInv g e m (Pi.single i 1, 0)) := by
  rw [← toricZMonomial_mul_zpow hz hu, zpow_zero, mul_one, toricZMonomial_single]

/-- If `|ζ| = 1`, then `|u^n x^α| = |x'^β|` for `β = (toricExp (n, α)).1`. -/
theorem absVal_adjMonomial_eq_absVal_toricZMonomial (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hζ : absVal (adjMonomial C u ((e : ℤ), -g)) = 1) (b : ℤ × (Fin C.r → ℤ)) :
    absVal (adjMonomial C u b) = absVal (toricZMonomial C u g e m (toricExp g e m b).1) := by
  rw [adjMonomial_eq_toricZMonomial_mul_zpow hz hu hAB, map_mul, map_zpow₀, hζ, one_zpow, mul_one]

/-- If `|u^n x^α| = 1` only for `(n, α) ∈ ℤ(e, -g)` (Lemma 16.5.2), then `|x'^β| = 1` only for `β = 0`. -/
theorem eq_zero_of_absVal_toricZMonomial_eq_one (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hΛ : ∀ b, absVal (adjMonomial C u b) = 1 → ∃ t : ℤ, b = t • ((e : ℤ), -g))
    {β : Fin C.r → ℤ} (hβ : absVal (toricZMonomial C u g e m β) = 1) : β = 0 := by
  rw [← mul_one (toricZMonomial C u g e m β), ← zpow_zero (adjMonomial C u ((e : ℤ), -g)),
    toricZMonomial_mul_zpow hz hu] at hβ
  obtain ⟨t, ht⟩ := hΛ _ hβ
  rw [← toricExpInv_zero_fst] at ht
  have h := congrArg (toricExp g e m) ht
  rw [toricExp_toricExpInv hAB, toricExp_toricExpInv hAB] at h
  exact congrArg Prod.fst h

/-- The values of the toric coordinates are independent: under the hypothesis of Lemma 16.5.2 on `Λ`, `|x'^β| = |x'^{β'}|` exactly when `β = β'`. With `absVal_adjMonomial_eq_absVal_toricZMonomial`, the values `|x'_i|` form a basis of `Γ_S + ℤ|u|`. -/
theorem absVal_toricZMonomial_eq_iff (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hΛ : ∀ b, absVal (adjMonomial C u b) = 1 → ∃ t : ℤ, b = t • ((e : ℤ), -g))
    {β β' : Fin C.r → ℤ} :
    absVal (toricZMonomial C u g e m β) = absVal (toricZMonomial C u g e m β') ↔ β = β' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h0 : absVal (toricZMonomial C u g e m β') ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (toricZMonomial_ne_zero hz hu β')
  rw [← sub_add_cancel β β', toricZMonomial_add hz hu, map_mul] at h
  have h1 : absVal (toricZMonomial C u g e m (β - β')) = 1 := by
    rwa [mul_eq_right₀ h0] at h
  exact sub_eq_zero.1 (eq_zero_of_absVal_toricZMonomial_eq_one hz hu hAB hΛ h1)

section Transfer

variable {C' : Chart k κ} (hz' : ∀ j, C'.z j ≠ 0) (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
  (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
  (hx : ∀ i, IsMonomial C' (toricCoord C u g e m i))
  (hζ : IsUnitIn C'.ring (adjMonomial C u ((e : ℤ), -g)))
include hz' hz hu hAB hx hζ

/-- In a chart `C'` in which the toric coordinates are monomials and `ζ` is a unit, every monomial `u^n x^α` is a monomial of `C'`. -/
theorem isMonomial_adjMonomial_of_toric (b : ℤ × (Fin C.r → ℤ)) :
    IsMonomial C' (adjMonomial C u b) := by
  rw [adjMonomial_eq_toricZMonomial_mul_zpow hz hu hAB]
  exact isMonomial_mul hz' (isMonomial_prod hz' _ fun i _ => isMonomial_zpow hz' (hx i) _)
    (isMonomial_zpow hz' (isMonomial_of_isUnitIn hζ) _)

/-- In a chart in which the toric coordinates are monomials and `ζ` is a unit, `u` is a monomial. -/
theorem isMonomial_of_toric : IsMonomial C' u := by
  have h := isMonomial_adjMonomial_of_toric hz' hz hu hAB hx hζ (1, 0)
  rwa [adjMonomial, zMonomial_zero, zpow_one, mul_one] at h

/-- In a chart in which the toric coordinates are monomials and `ζ` is a unit, the monomial coordinates `x_i` of `C` are monomials. -/
theorem isMonomial_z_of_toric (i : Fin C.r) : IsMonomial C' (C.z i) := by
  have h := isMonomial_adjMonomial_of_toric hz' hz hu hAB hx hζ (0, Pi.single i 1)
  rwa [adjMonomial_zero_fst, zMonomial_single] at h

end Transfer

end Singularity.Monomialization
