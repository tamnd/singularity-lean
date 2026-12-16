/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselRoots
import Singularity.Monomialization.Chart.LocalStructure
import Singularity.Monomialization.Chart.NewtonIterates

/-!
# Points of a chart ring near the inclusion

This file is part (a) of plan item SC-lift of Statement C: the Lipschitz bound and uniqueness for
a point `Q : R →ₐ[k] Ω` of the ring `R` of a regular local chart `C` that is near the inclusion,
`|Q f - f| < 1` for all `f ∈ R`.

* `Charts.IsRegularLocalChart.absVal_map_sub_le`: (a1) if `|Q ξ_l - ξ_l| ≤ δ` on the coordinates,
  then `|Q f - f| ≤ δ` for every `f ∈ R`.
* `Charts.IsRegularLocalChart.absVal_map_sub_le_of_le_normalizer`: the same under the relative
  bound `|Q ξ_l - ξ_l| ≤ δ |n_l|`.
* `Charts.IsRegularLocalChart.absVal_map_sub_le_mul_of_isMonomial`: (a2) under the relative bound
  with `δ < 1`, `|Q f - f| ≤ δ |f|` for every monomial `f = e z^m` of `C` in `R`.
* `Charts.IsRegularLocalChart.algHom_ext`: (a3) two such points that agree on the coordinates are
  equal.

Two facts about any `k`-subalgebra `R` of `Ω` with `|R| ≤ 1` are used again in part (b):
`Charts.nearSubalgebra`, the `k`-subalgebra of the `f ∈ R` with `|Q f - f| ≤ δ` for `δ ≤ 1`, and
`Charts.absVal_map_sub_le_of_mem_localRing`, which extends the bound from a subalgebra `T` to its
local ring `R_T`.

## The proofs

By Lemma 13.3.3(c) (`Monomialization.IsRegularLocalChart.exists_minpoly_root`), `R` is the local
ring at the centre of `k[ξ, θ]`, where the minimal polynomial `G` of `θ` over `k(ξ)` has
coefficients in `k[ξ]` and `|G'(θ)| = 1`. Let `H` be `G` with `Q` applied to the coefficients, so
that `H(Q θ) = 0`. The coefficients of `H - G` have absolute value at most `δ`, so
`|H(θ)| ≤ δ` and `|H'(θ)| = 1`. Taylor expansion of `H` at `θ` with increment `d = Q θ - θ`,
`|d| < 1`, gives `0 = H(θ) + H'(θ) d + q d^2` with `|q| ≤ 1`, so `|d| ≤ |H(θ)| ≤ δ`. The `f ∈ R`
with `|Q f - f| ≤ δ` form a subalgebra, so the bound holds on `k[ξ, θ]`, and it passes to the
quotients `a / s` with `|s| = 1` because then `|Q s| = 1`.

For (a2), clear the negative exponents of `f = e z^m` inside `R` to get
`Q f = Q e ∏ (Q z_i)^{m_i}`. The `v ∈ Ω` with `|v - 1| ≤ δ` form a submonoid (`Charts.nearOne`),
closed under inverses for `δ < 1`, and it contains `Q e / e` and `Q z_i / z_i`, hence `Q f / f`.

For (a3), both `Q₁ θ` and `Q₂ θ` are roots of the same `H` within `1` of `θ`, and a polynomial with
coefficients in `𝒪` has at most one root near a point where its derivative has absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Polynomial

/-- A polynomial whose coefficients have absolute value at most `b` takes values of absolute value
at most `b` on `𝒪`. -/
theorem absVal_eval_le {P : (HahnSeries ℝ κ)[X]} {b : ℝ≥0} (hP : ∀ i, absVal (P.coeff i) ≤ b)
    {x : HahnSeries ℝ κ} (hx : absVal x ≤ 1) : absVal (P.eval x) ≤ b := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans (hP i)

/-- The derivative of a polynomial whose coefficients have absolute value at most `b` has the same
property. -/
theorem absVal_coeff_derivative_le {P : (HahnSeries ℝ κ)[X]} {b : ℝ≥0}
    (hP : ∀ i, absVal (P.coeff i) ≤ b) (i : ℕ) : absVal (P.derivative.coeff i) ≤ b := by
  have h : absVal ((i : HahnSeries ℝ κ) + 1) ≤ 1 := by
    have := absVal_natCast_le_one (κ := κ) (i + 1)
    rwa [Nat.cast_succ] at this
  rw [coeff_derivative, map_mul]
  exact (mul_le_mul' (hP _) h).trans_eq (mul_one b)

/-- Let `H` have coefficients in `𝒪`, `|x| ≤ 1` and `|H'(x)| = 1`. A root `y` of `H` with
`|y - x| < 1` satisfies `|y - x| ≤ |H(x)|`. -/
theorem absVal_sub_le_of_eval_eq_zero {H : (HahnSeries ℝ κ)[X]}
    (hH : ∀ i, absVal (H.coeff i) ≤ 1) {x y : HahnSeries ℝ κ} (hx : absVal x ≤ 1)
    (hH' : absVal (H.derivative.eval x) = 1) (hy : H.eval y = 0) (hyx : absVal (y - x) < 1) :
    absVal (y - x) ≤ absVal (H.eval x) := by
  obtain ⟨q, -, hq, -, hT, -⟩ := exists_taylor_integer hH hx hyx.le
  rw [add_sub_cancel, hy] at hT
  refine le_of_not_gt fun hlt => ?_
  have hpos : 0 < absVal (y - x) := zero_le.trans_lt hlt
  have h2 : absVal (q * (y - x) ^ 2) < absVal (H.derivative.eval x * (y - x)) := by
    rw [map_mul, map_mul, map_pow, hH', one_mul, sq]
    exact (mul_le_of_le_one_left zero_le hq).trans_lt (mul_lt_of_lt_one_left hpos hyx)
  have h3 : absVal (H.derivative.eval x * (y - x) + q * (y - x) ^ 2) = absVal (y - x) := by
    rw [Valuation.map_add_eq_of_lt_left _ h2, map_mul, hH', one_mul]
  have h4 : H.eval x = -(H.derivative.eval x * (y - x) + q * (y - x) ^ 2) := by
    linear_combination -hT
  rw [h4, Valuation.map_neg, h3] at hlt
  exact lt_irrefl _ hlt

/-- Let `H` have coefficients in `𝒪`, `|x| ≤ 1` and `|H'(x)| = 1`. Then `H` has at most one root
`y` with `|y - x| < 1`. -/
theorem eq_of_eval_eq_zero {H : (HahnSeries ℝ κ)[X]} (hH : ∀ i, absVal (H.coeff i) ≤ 1)
    {x y₁ y₂ : HahnSeries ℝ κ} (hx : absVal x ≤ 1) (hH' : absVal (H.derivative.eval x) = 1)
    (h₁ : H.eval y₁ = 0) (h₂ : H.eval y₂ = 0) (hy₁ : absVal (y₁ - x) < 1)
    (hy₂ : absVal (y₂ - x) < 1) : y₁ = y₂ := by
  have hy₁' : absVal y₁ ≤ 1 := by
    have := Valuation.map_add_le absVal hy₁.le hx
    rwa [sub_add_cancel] at this
  have hd : absVal (y₂ - y₁) < 1 := by
    rw [← sub_sub_sub_cancel_right y₂ y₁ x]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hy₂ hy₁)
  obtain ⟨-, r, -, hr, -, hT'⟩ := exists_taylor_integer hH hx hy₁.le
  rw [add_sub_cancel] at hT'
  have hH'1 : absVal (H.derivative.eval y₁) = 1 := by
    rw [hT', ← hH']
    refine Valuation.map_add_eq_of_lt_left _ ?_
    rw [map_mul, hH']
    exact (mul_le_of_le_one_left zero_le hr).trans_lt hy₁
  obtain ⟨q, -, hq, -, hT, -⟩ := exists_taylor_integer hH hy₁' hd.le
  rw [add_sub_cancel, h₂, h₁, zero_add] at hT
  by_contra hne
  have hd0 : y₂ - y₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have h0 : H.derivative.eval y₁ + q * (y₂ - y₁) = 0 := by
    have : (y₂ - y₁) * (H.derivative.eval y₁ + q * (y₂ - y₁)) = 0 := by
      linear_combination -hT
    exact (mul_eq_zero.1 this).resolve_left hd0
  have hlt : absVal (q * (y₂ - y₁)) < absVal (H.derivative.eval y₁) := by
    rw [map_mul, hH'1]
    exact (mul_le_of_le_one_left zero_le hq).trans_lt hd
  have := Valuation.map_add_eq_of_lt_left absVal hlt
  rw [h0, map_zero, hH'1] at this
  exact zero_ne_one this

end Polynomial

section Near

variable {R : Subalgebra k (HahnSeries ℝ κ)} (Q : R →ₐ[k] HahnSeries ℝ κ)

/-- If `|R| ≤ 1` and `|Q f - f| ≤ 1`, then `|Q f| ≤ 1`. -/
theorem absVal_map_le_one (hR : ∀ f ∈ R, absVal f ≤ 1) {f : R}
    (hf : absVal (Q f - (f : HahnSeries ℝ κ)) ≤ 1) : absVal (Q f) ≤ 1 := by
  have := Valuation.map_add_le absVal hf (hR f f.2)
  rwa [sub_add_cancel] at this

/-- The elements `f ∈ R` with `|Q f - f| ≤ δ`. For `|R| ≤ 1` and `δ ≤ 1` they form a
`k`-subalgebra of `Ω`, since `Q (a b) - a b = Q a (Q b - b) + (Q a - a) b`. -/
def nearSubalgebra (hR : ∀ f ∈ R, absVal f ≤ 1) (δ : ℝ≥0) (hδ : δ ≤ 1) :
    Subalgebra k (HahnSeries ℝ κ) where
  carrier := {f | ∃ h : f ∈ R, absVal (Q ⟨f, h⟩ - f) ≤ δ}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨R.mul_mem ha hb, ?_⟩
    have hQa : absVal (Q ⟨a, ha⟩) ≤ 1 := absVal_map_le_one Q hR (ha'.trans hδ)
    have e : Q ⟨a * b, R.mul_mem ha hb⟩ - a * b =
        Q ⟨a, ha⟩ * (Q ⟨b, hb⟩ - b) + (Q ⟨a, ha⟩ - a) * b := by
      rw [show (⟨a * b, R.mul_mem ha hb⟩ : R) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul]
      ring
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul' hQa hb').trans_eq (one_mul δ)
    · exact (mul_le_mul' ha' (hR b hb)).trans_eq (mul_one δ)
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨R.add_mem ha hb, ?_⟩
    have e : Q ⟨a + b, R.add_mem ha hb⟩ - (a + b) = (Q ⟨a, ha⟩ - a) + (Q ⟨b, hb⟩ - b) := by
      rw [show (⟨a + b, R.add_mem ha hb⟩ : R) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add]
      ring
    rw [e]
    exact Valuation.map_add_le _ ha' hb'
  algebraMap_mem' c := by
    refine ⟨R.algebraMap_mem c, ?_⟩
    rw [show (⟨algebraMap k _ c, R.algebraMap_mem c⟩ : R) = algebraMap k R c from rfl,
      AlgHom.commutes]
    simp

theorem mem_nearSubalgebra {hR : ∀ f ∈ R, absVal f ≤ 1} {δ : ℝ≥0} {hδ : δ ≤ 1}
    {f : HahnSeries ℝ κ} :
    f ∈ nearSubalgebra Q hR δ hδ ↔ ∃ h : f ∈ R, absVal (Q ⟨f, h⟩ - f) ≤ δ :=
  Iff.rfl

/-- Let `|R| ≤ 1`, `δ < 1` and `T` a subalgebra on which `|Q f - f| ≤ δ`. Then
`|Q f - f| ≤ δ` on the local ring `R_T ∩ R`: for `f = a / s` with `|s| = 1` we have `|Q s| = 1`
and `Q s (Q f - (f : HahnSeries ℝ κ)) = (Q a - a) + f (s - Q s)`. -/
theorem absVal_map_sub_le_of_mem_localRing (hR : ∀ f ∈ R, absVal f ≤ 1) {δ : ℝ≥0} (hδ : δ < 1)
    {T : Subalgebra k (HahnSeries ℝ κ)} (hT : T ≤ nearSubalgebra Q hR δ hδ.le) (f : R)
    (hf : (f : HahnSeries ℝ κ) ∈ localRing T) : absVal (Q f - (f : HahnSeries ℝ κ)) ≤ δ := by
  obtain ⟨a, ha, s, hs, hs1, hfas⟩ := hf
  obtain ⟨haR, ha'⟩ := hT ha
  obtain ⟨hsR, hs'⟩ := hT hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  have hQs : absVal (Q ⟨s, hsR⟩) = 1 := by
    rw [← sub_add_cancel (Q ⟨s, hsR⟩) s,
      Valuation.map_add_eq_of_lt_right _ (hs1 ▸ hs'.trans_lt hδ), hs1]
  have has : a = (f : HahnSeries ℝ κ) * s := by rw [hfas, div_mul_cancel₀ _ hs0]
  have hmul : f * ⟨s, hsR⟩ = ⟨a, haR⟩ := Subtype.ext (by simp [has])
  have hQ := congrArg Q hmul
  rw [map_mul] at hQ
  have key : Q ⟨s, hsR⟩ * (Q f - (f : HahnSeries ℝ κ)) = (Q ⟨a, haR⟩ - a) + f * (s - Q ⟨s, hsR⟩) := by
    linear_combination hQ + has
  have hle : absVal (Q ⟨s, hsR⟩ * (Q f - (f : HahnSeries ℝ κ))) ≤ δ := by
    rw [key]
    refine Valuation.map_add_le _ ha' ?_
    rw [map_mul, Valuation.map_sub_swap]
    exact (mul_le_mul' (hR f f.2) hs').trans_eq (one_mul δ)
  rwa [map_mul, hQs, one_mul] at hle

/-- If `Q₂` is near the inclusion and `Q₁ = Q₂` on a subalgebra `T`, then `Q₁ = Q₂` on
the local ring `R_T ∩ R`. -/
theorem eq_of_mem_localRing {Q₁ Q₂ : R →ₐ[k] HahnSeries ℝ κ}
    (hQ₂ : ∀ f : R, absVal (Q₂ f - (f : HahnSeries ℝ κ)) < 1) {T : Subalgebra k (HahnSeries ℝ κ)}
    (hT : T ≤ (AlgHom.equalizer Q₁ Q₂).map R.val) (f : R)
    (hf : (f : HahnSeries ℝ κ) ∈ localRing T) : Q₁ f = Q₂ f := by
  obtain ⟨a, ha, s, hs, hs1, hfas⟩ := hf
  obtain ⟨a', ha'E, rfl⟩ := Subalgebra.mem_map.1 (hT ha)
  obtain ⟨s', hs'E, rfl⟩ := Subalgebra.mem_map.1 (hT hs)
  rw [AlgHom.mem_equalizer] at ha'E hs'E
  have hs0 : (s' : HahnSeries ℝ κ) ≠ 0 := fun h => by simp [h] at hs1
  have hQs : Q₂ s' ≠ 0 := by
    intro h
    have := hQ₂ s'
    rw [h, zero_sub, Valuation.map_neg] at this
    exact (lt_irrefl _) (hs1 ▸ this)
  have hmul : f * s' = a' := Subtype.ext (by simp [hfas, div_mul_cancel₀ _ hs0])
  have h₁ := congrArg Q₁ hmul
  have h₂ := congrArg Q₂ hmul
  rw [map_mul] at h₁ h₂
  rw [hs'E] at h₁
  exact mul_right_cancel₀ hQs (h₁.trans (ha'E.trans h₂.symm))

/-- Let `|R| ≤ 1`, `Q` near the inclusion, and `G` a polynomial with coefficients in `R`, with a
root `θ ∈ R` at which `|G'(θ)| = 1`. If the coefficients satisfy `|Q g - g| ≤ δ < 1`, then the
polynomial `H` obtained by applying `Q` to the coefficients of `G` has coefficients in `𝒪`,
`H(Q θ) = 0`, `|H(θ)| ≤ δ` and `|H'(θ)| = 1`. -/
theorem exists_map_root (hR : ∀ f ∈ R, absVal f ≤ 1) (hQ : ∀ f : R, absVal (Q f - (f : HahnSeries ℝ κ)) < 1)
    {G : (HahnSeries ℝ κ)[X]} (hG : ∀ i, G.coeff i ∈ R) {θ : R} (hθ : G.eval (θ : HahnSeries ℝ κ) = 0)
    (hG' : absVal (G.derivative.eval (θ : HahnSeries ℝ κ)) = 1) {δ : ℝ≥0} (hδ : δ < 1)
    (hc : ∀ i, absVal (Q ⟨G.coeff i, hG i⟩ - G.coeff i) ≤ δ) :
    ∃ H : (HahnSeries ℝ κ)[X], (∀ i, H.coeff i = Q ⟨G.coeff i, hG i⟩) ∧
      (∀ i, absVal (H.coeff i) ≤ 1) ∧ H.eval (Q θ) = 0 ∧
      absVal (H.eval (θ : HahnSeries ℝ κ)) ≤ δ ∧
      absVal (H.derivative.eval (θ : HahnSeries ℝ κ)) = 1 := by
  obtain ⟨GR, hGR⟩ := exists_map_eq hG
  have hcoeff : ∀ i, GR.coeff i = ⟨G.coeff i, hG i⟩ := fun i => by
    have h := congrArg (fun p => p.coeff i) hGR
    rw [coeff_map] at h
    exact Subtype.ext h
  set H := GR.map (Q : R →+* HahnSeries ℝ κ) with hHdef
  have hH : ∀ i, H.coeff i = Q ⟨G.coeff i, hG i⟩ := fun i => by
    rw [hHdef, coeff_map, hcoeff]
    rfl
  have hHb : ∀ i, absVal (H.coeff i) ≤ 1 := fun i => by
    rw [hH]
    exact absVal_map_le_one Q hR (hQ _).le
  have hD : ∀ i, absVal ((H - G).coeff i) ≤ δ := fun i => by
    rw [coeff_sub, hH]
    exact hc i
  have hθ1 : absVal (θ : HahnSeries ℝ κ) ≤ 1 := hR _ θ.2
  have hDe := absVal_eval_le hD hθ1
  have hD'e := absVal_eval_le (absVal_coeff_derivative_le hD) hθ1
  rw [eval_sub, hθ, sub_zero] at hDe
  rw [derivative_sub, eval_sub] at hD'e
  refine ⟨H, hH, hHb, ?_, hDe, ?_⟩
  · have h0 : GR.eval θ = 0 := Subtype.ext (by rw [← eval_map_coe, hGR, hθ]; rfl)
    rw [hHdef, eval_map]
    exact (eval₂_hom (Q : R →+* HahnSeries ℝ κ) θ).trans (by rw [h0, map_zero])
  · have e : H.derivative.eval (θ : HahnSeries ℝ κ) = G.derivative.eval (θ : HahnSeries ℝ κ) +
        (H.derivative.eval (θ : HahnSeries ℝ κ) - G.derivative.eval (θ : HahnSeries ℝ κ)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hG']; exact hD'e.trans_lt hδ), hG']

/-- The bound `|Q θ - θ| ≤ δ` at a root `θ ∈ R` with `|G'(θ)| = 1` of a polynomial `G` over `R`
whose coefficients satisfy `|Q g - g| ≤ δ < 1`. -/
theorem absVal_map_sub_le_of_root (hR : ∀ f ∈ R, absVal f ≤ 1)
    (hQ : ∀ f : R, absVal (Q f - (f : HahnSeries ℝ κ)) < 1) {G : (HahnSeries ℝ κ)[X]} (hG : ∀ i, G.coeff i ∈ R)
    {θ : R} (hθ : G.eval (θ : HahnSeries ℝ κ) = 0) (hG' : absVal (G.derivative.eval (θ : HahnSeries ℝ κ)) = 1)
    {δ : ℝ≥0} (hδ : δ < 1) (hc : ∀ i, absVal (Q ⟨G.coeff i, hG i⟩ - G.coeff i) ≤ δ) :
    absVal (Q θ - (θ : HahnSeries ℝ κ)) ≤ δ := by
  obtain ⟨H, -, hHb, hHQ, hHθ, hH'⟩ := exists_map_root Q hR hQ hG hθ hG' hδ hc
  exact (absVal_sub_le_of_eval_eq_zero hHb (hR _ θ.2) hH' hHQ (hQ θ)).trans hHθ

/-- If `Q` is near the inclusion, the coefficients of a polynomial `G` over `R` satisfy
`|Q g - g| ≤ δ` for one `δ < 1`. -/
theorem exists_coeff_bound (hQ : ∀ f : R, absVal (Q f - (f : HahnSeries ℝ κ)) < 1) {G : (HahnSeries ℝ κ)[X]}
    (hG : ∀ i, G.coeff i ∈ R) :
    ∃ δ : ℝ≥0, δ < 1 ∧ ∀ i, absVal (Q ⟨G.coeff i, hG i⟩ - G.coeff i) ≤ δ := by
  refine ⟨(Finset.range (G.natDegree + 1)).sup fun i => absVal (Q ⟨G.coeff i, hG i⟩ - G.coeff i),
    (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hQ _, fun i => ?_⟩
  by_cases hi : i < G.natDegree + 1
  · exact Finset.le_sup (f := fun i => absVal (Q ⟨G.coeff i, hG i⟩ - G.coeff i))
      (Finset.mem_range.2 hi)
  · have hi0 : G.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have : (⟨G.coeff i, hG i⟩ : R) = 0 := Subtype.ext hi0
    rw [this, map_zero, hi0, sub_zero, map_zero]
    exact zero_le

/-- Two points `Q₁, Q₂` of `R` near the inclusion that agree on the coefficients of a polynomial
`G` over `R` agree at a root `θ ∈ R` of `G` with `|G'(θ)| = 1`. -/
theorem map_eq_of_root (hR : ∀ f ∈ R, absVal f ≤ 1) {Q₁ Q₂ : R →ₐ[k] HahnSeries ℝ κ}
    (hQ₁ : ∀ f : R, absVal (Q₁ f - (f : HahnSeries ℝ κ)) < 1) (hQ₂ : ∀ f : R, absVal (Q₂ f - (f : HahnSeries ℝ κ)) < 1)
    {G : (HahnSeries ℝ κ)[X]} (hG : ∀ i, G.coeff i ∈ R) {θ : R} (hθ : G.eval (θ : HahnSeries ℝ κ) = 0)
    (hG' : absVal (G.derivative.eval (θ : HahnSeries ℝ κ)) = 1)
    (hc : ∀ i, Q₁ ⟨G.coeff i, hG i⟩ = Q₂ ⟨G.coeff i, hG i⟩) : Q₁ θ = Q₂ θ := by
  obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_coeff_bound Q₁ hQ₁ hG
  obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_coeff_bound Q₂ hQ₂ hG
  obtain ⟨H₁, hH₁, hHb, hHQ₁, -, hH'⟩ := exists_map_root Q₁ hR hQ₁ hG hθ hG' hδ₁ hc₁
  obtain ⟨H₂, hH₂, -, hHQ₂, -, -⟩ := exists_map_root Q₂ hR hQ₂ hG hθ hG' hδ₂ hc₂
  have hH : H₁ = H₂ := Polynomial.ext fun i => by rw [hH₁, hH₂, hc]
  rw [← hH] at hHQ₂
  exact eq_of_eval_eq_zero hHb (hR _ θ.2) hH' hHQ₁ hHQ₂ (hQ₁ θ) (hQ₂ θ)

end Near

section NearOne

/-- The elements `v ∈ Ω` with `|v - 1| ≤ δ`. For `δ ≤ 1` they form a submonoid. -/
def nearOne (δ : ℝ≥0) (hδ : δ ≤ 1) : Submonoid (HahnSeries ℝ κ) where
  carrier := {v | absVal (v - 1) ≤ δ}
  one_mem' := by simp
  mul_mem' := by
    intro u v (hu : absVal (u - 1) ≤ δ) (hv : absVal (v - 1) ≤ δ)
    show absVal (u * v - 1) ≤ δ
    have hu1 : absVal u ≤ 1 := by
      have := Valuation.map_add_le absVal (hu.trans hδ) (map_one absVal).le
      rwa [sub_add_cancel] at this
    rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
    refine Valuation.map_add_le _ ?_ hu
    rw [map_mul]
    exact (mul_le_mul' hu1 hv).trans_eq (one_mul δ)

theorem mem_nearOne {δ : ℝ≥0} {hδ : δ ≤ 1} {v : HahnSeries ℝ κ} :
    v ∈ nearOne δ hδ ↔ absVal (v - 1) ≤ δ :=
  Iff.rfl

/-- For `δ < 1`, `nearOne` is closed under inverses. -/
theorem inv_mem_nearOne {δ : ℝ≥0} (hδ : δ < 1) {v : HahnSeries ℝ κ} (hv : v ∈ nearOne δ hδ.le) :
    v⁻¹ ∈ nearOne δ hδ.le := by
  rw [mem_nearOne] at hv ⊢
  have hv1 : absVal v = 1 := by
    rw [← sub_add_cancel v 1, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hv.trans_lt hδ),
      map_one]
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  rw [show v⁻¹ - 1 = (1 - v) * v⁻¹ by field_simp, map_mul, map_inv₀, hv1, inv_one, mul_one,
    Valuation.map_sub_swap]
  exact hv

/-- For `δ < 1`, `nearOne` is closed under integer powers. -/
theorem zpow_mem_nearOne {δ : ℝ≥0} (hδ : δ < 1) {v : HahnSeries ℝ κ} (hv : v ∈ nearOne δ hδ.le)
    (n : ℤ) : v ^ n ∈ nearOne δ hδ.le := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem hv n
  | negSucc n =>
    rw [zpow_negSucc]
    exact inv_mem_nearOne hδ (pow_mem hv _)

/-- If `x ≠ 0` and `|y - x| ≤ δ |x|`, then `y / x ∈ nearOne δ`. -/
theorem div_mem_nearOne {δ : ℝ≥0} {hδ : δ ≤ 1} {x y : HahnSeries ℝ κ} (hx : x ≠ 0)
    (h : absVal (y - x) ≤ δ * absVal x) : y / x ∈ nearOne δ hδ := by
  rw [mem_nearOne, div_sub_one hx, map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le h

/-- If `x ≠ 0` and `y / x ∈ nearOne δ`, then `|y - x| ≤ δ |x|`. -/
theorem absVal_sub_le_of_div_mem_nearOne {δ : ℝ≥0} {hδ : δ ≤ 1} {x y : HahnSeries ℝ κ}
    (hx : x ≠ 0) (h : y / x ∈ nearOne δ hδ) : absVal (y - x) ≤ δ * absVal x := by
  rw [mem_nearOne, div_sub_one hx, map_div₀] at h
  rwa [div_le_iff₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx))] at h

/-- A product with integer exponents of non-zero elements, with the negative exponents cleared. -/
theorem prod_zpow_eq_div {ι : Type*} (s : Finset ι) {w : ι → HahnSeries ℝ κ}
    (hw : ∀ i, w i ≠ 0) (m : ι → ℤ) :
    ∏ i ∈ s, w i ^ m i = (∏ i ∈ s, w i ^ (m i).toNat) / ∏ i ∈ s, w i ^ (-m i).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hw i), Int.toNat_sub_toNat_neg]

end NearOne

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- `|R| ≤ 1` on the ring of a regular local chart. -/
theorem absVal_le_one_of_mem_ring (hC : IsRegularLocalChart L C) {f : HahnSeries ℝ κ}
    (hf : f ∈ C.ring) : absVal f ≤ 1 :=
  absVal_le_one_of_mem_localRing hC.model.2.2.2 hf

/-- **SC-lift (a1).** Let `C` be a regular local chart with ring `R` and `Q : R →ₐ[k] Ω` a point
near the inclusion, `|Q f - f| < 1` on `R`. If `|Q ξ_l - ξ_l| ≤ δ` on the coordinates, then
`|Q f - f| ≤ δ` on `R`. -/
theorem absVal_map_sub_le (hC : IsRegularLocalChart L C) (Q : C.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ f : C.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1) {δ : ℝ≥0}
    (hξ : ∀ l (h : C.coord l ∈ C.ring), absVal (Q ⟨C.coord l, h⟩ - C.coord l) ≤ δ)
    (f : C.ring) : absVal (Q f - (f : HahnSeries ℝ κ)) ≤ δ := by
  by_cases hδ' : 1 ≤ δ
  · exact (hQ f).le.trans hδ'
  have hδ : δ < 1 := not_le.1 hδ'
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf => hC.absVal_le_one_of_mem_ring hf
  have hS : Algebra.adjoin k (Set.range C.coord) ≤ nearSubalgebra Q hR δ hδ.le :=
    Algebra.adjoin_le (by
      rintro _ ⟨l, rfl⟩
      exact ⟨_, hξ l (Monomialization.IsRegularLocalChart.coord_mem hC l)⟩)
  obtain ⟨θ, hθR, hcoeff, hder, hReq⟩ :=
    Monomialization.IsRegularLocalChart.exists_minpoly_root hC
  set F := IntermediateField.adjoin k (Set.range C.coord)
  set G := (minpoly F θ).map (algebraMap F (HahnSeries ℝ κ))
  have hGc : ∀ i, G.coeff i ∈ Algebra.adjoin k (Set.range C.coord) := fun i => by
    rw [coeff_map]
    exact hcoeff i
  have hθ0 : G.eval θ = 0 := by
    rw [eval_map, ← aeval_def]
    exact minpoly.aeval F θ
  have hG' : absVal (G.derivative.eval θ) = 1 := by
    rw [derivative_map, eval_map, ← aeval_def]
    exact hder
  have hθ : absVal (Q ⟨θ, hθR⟩ - θ) ≤ δ :=
    absVal_map_sub_le_of_root Q hR hQ (G := G) (fun i => (hS (hGc i)).1) (θ := ⟨θ, hθR⟩) hθ0 hG'
      hδ fun i => (hS (hGc i)).2
  have hT : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ nearSubalgebra Q hR δ hδ.le :=
    Algebra.adjoin_le (Set.insert_subset ⟨hθR, hθ⟩ (Algebra.subset_adjoin.trans hS))
  exact absVal_map_sub_le_of_mem_localRing Q hR hδ hT f (hReq ▸ f.2)

/-- The normalizers `n_l` of a regular local chart have absolute value at most `1`. -/
theorem absVal_normalizer_le_one (hC : IsRegularLocalChart L C) (l : C.Idx) :
    absVal (C.normalizer l) ≤ 1 := by
  rcases l with i | l
  · exact hC.absVal_le_one_of_mem_ring (hC.z_mem i)
  · simp [Chart.normalizer]

/-- **SC-lift (a1), relative form.** If `|Q ξ_l - ξ_l| ≤ δ |n_l|` on the coordinates, then
`|Q f - f| ≤ δ` on `R`. -/
theorem absVal_map_sub_le_of_le_normalizer (hC : IsRegularLocalChart L C)
    (Q : C.ring →ₐ[k] HahnSeries ℝ κ) (hQ : ∀ f : C.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1) {δ : ℝ≥0}
    (hQξ : ∀ l (h : C.coord l ∈ C.ring),
      absVal (Q ⟨C.coord l, h⟩ - C.coord l) ≤ δ * absVal (C.normalizer l))
    (f : C.ring) : absVal (Q f - (f : HahnSeries ℝ κ)) ≤ δ :=
  hC.absVal_map_sub_le Q hQ (fun l h =>
    (hQξ l h).trans (mul_le_of_le_one_right zero_le (hC.absVal_normalizer_le_one l))) f

/-- **SC-lift (a2).** Let `Q` be a point of `R` near the inclusion with
`|Q ξ_l - ξ_l| ≤ δ |n_l|` on the coordinates and `δ < 1`. Then `|Q f - f| ≤ δ |f|` for every
monomial `f = e z^m` of `C` that lies in `R`. -/
theorem absVal_map_sub_le_mul_of_isMonomial (hC : IsRegularLocalChart L C)
    (Q : C.ring →ₐ[k] HahnSeries ℝ κ) (hQ : ∀ f : C.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1) {δ : ℝ≥0}
    (hδ : δ < 1) (hQξ : ∀ l (h : C.coord l ∈ C.ring),
      absVal (Q ⟨C.coord l, h⟩ - C.coord l) ≤ δ * absVal (C.normalizer l))
    {f : HahnSeries ℝ κ} (hf : f ∈ C.ring) (hfm : IsMonomial C f) :
    absVal (Q ⟨f, hf⟩ - f) ≤ δ * absVal f := by
  obtain ⟨e, ⟨heR, he0, heinv⟩, m, hfe⟩ := hfm
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf => hC.absVal_le_one_of_mem_ring hf
  have he1 : absVal e = 1 := by
    refine le_antisymm (hR e heR) ?_
    calc (1 : ℝ≥0) = absVal (e * e⁻¹) := by rw [mul_inv_cancel₀ he0, map_one]
      _ = absVal e * absVal e⁻¹ := map_mul _ _ _
      _ ≤ absVal e * 1 := mul_le_mul' le_rfl (hR _ heinv)
      _ = absVal e := mul_one _
  let zR : Fin C.r → C.ring := fun i => ⟨C.z i, hC.z_mem i⟩
  have hz : ∀ i, absVal (Q (zR i) - C.z i) ≤ δ * absVal (C.z i) := fun i =>
    hQξ (Sum.inl i) (hC.z_mem i)
  have hzQ : ∀ i, Q (zR i) / C.z i ∈ nearOne δ hδ.le := fun i =>
    div_mem_nearOne (hC.z_ne_zero i) (hz i)
  have hQz0 : ∀ i, Q (zR i) ≠ 0 := fun i h => by
    have := hz i
    rw [h, zero_sub, Valuation.map_neg] at this
    have hpos : 0 < absVal (C.z i) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hC.z_ne_zero i))
    exact absurd this (not_le.2 (mul_lt_of_lt_one_left hpos hδ))
  have heQ : Q ⟨e, heR⟩ / e ∈ nearOne δ hδ.le := by
    refine div_mem_nearOne he0 ?_
    rw [he1, mul_one]
    exact hC.absVal_map_sub_le_of_le_normalizer Q hQ hQξ ⟨e, heR⟩
  -- Clear the negative exponents inside `R`.
  have hf0 : f ≠ 0 := by
    rw [hfe]
    exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.z_ne_zero i))
  have hclear : (⟨f, hf⟩ : C.ring) * ∏ i, zR i ^ (-m i).toNat =
      ⟨e, heR⟩ * ∏ i, zR i ^ (m i).toNat := by
    apply Subtype.ext
    have hd : ∏ i, C.z i ^ (-m i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hC.z_ne_zero i)
    have hc : ∀ n : Fin C.r → ℕ,
        ((∏ i, zR i ^ n i : C.ring) : HahnSeries ℝ κ) = ∏ i, C.z i ^ n i := fun n => by
      rw [← Subalgebra.coe_val, map_prod]
      simp [zR]
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hc, hc]
    show f * _ = e * _
    rw [hfe, prod_zpow_eq_div _ hC.z_ne_zero, mul_assoc, div_mul_cancel₀ _ hd]
  have hQf : Q ⟨f, hf⟩ = Q ⟨e, heR⟩ * ∏ i, Q (zR i) ^ m i := by
    have h := congrArg Q hclear
    simp only [map_mul, map_prod, map_pow] at h
    have hd : ∏ i, Q (zR i) ^ (-m i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hQz0 i)
    rw [prod_zpow_eq_div _ hQz0, mul_div_assoc', eq_div_iff hd, h]
  have hratio : Q ⟨f, hf⟩ / f = Q ⟨e, heR⟩ / e * ∏ i, (Q (zR i) / C.z i) ^ m i := by
    rw [hQf, hfe, mul_div_mul_comm, ← Finset.prod_div_distrib]
    simp_rw [div_zpow]
  have hmem : Q ⟨f, hf⟩ / f ∈ nearOne δ hδ.le := by
    rw [hratio]
    exact mul_mem heQ (Submonoid.prod_mem _ fun i _ => zpow_mem_nearOne hδ (hzQ i) (m i))
  exact absVal_sub_le_of_div_mem_nearOne hf0 hmem

/-- **SC-lift (a3).** Two points of the ring `R` of a regular local chart that are near the
inclusion and agree on the coordinates are equal. -/
theorem algHom_ext (hC : IsRegularLocalChart L C) {Q₁ Q₂ : C.ring →ₐ[k] HahnSeries ℝ κ}
    (hQ₁ : ∀ f : C.ring, absVal (Q₁ f - (f : HahnSeries ℝ κ)) < 1) (hQ₂ : ∀ f : C.ring, absVal (Q₂ f - (f : HahnSeries ℝ κ)) < 1)
    (h : ∀ l (h : C.coord l ∈ C.ring), Q₁ ⟨C.coord l, h⟩ = Q₂ ⟨C.coord l, h⟩) : Q₁ = Q₂ := by
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf => hC.absVal_le_one_of_mem_ring hf
  set E := (AlgHom.equalizer Q₁ Q₂).map C.ring.val
  have memE : ∀ g : C.ring, Q₁ g = Q₂ g → (g : HahnSeries ℝ κ) ∈ E := fun g hg =>
    Subalgebra.mem_map.2 ⟨g, (AlgHom.mem_equalizer _ _ _).2 hg, rfl⟩
  have ofE : ∀ g : C.ring, (g : HahnSeries ℝ κ) ∈ E → Q₁ g = Q₂ g := by
    intro g hg
    obtain ⟨g', hg', hgg⟩ := Subalgebra.mem_map.1 hg
    rw [← Subtype.ext hgg]
    exact (AlgHom.mem_equalizer _ _ _).1 hg'
  have hS : Algebra.adjoin k (Set.range C.coord) ≤ E :=
    Algebra.adjoin_le (by
      rintro _ ⟨l, rfl⟩
      exact memE ⟨_, Monomialization.IsRegularLocalChart.coord_mem hC l⟩ (h l _))
  obtain ⟨θ, hθR, hcoeff, hder, hReq⟩ :=
    Monomialization.IsRegularLocalChart.exists_minpoly_root hC
  set F := IntermediateField.adjoin k (Set.range C.coord)
  set G := (minpoly F θ).map (algebraMap F (HahnSeries ℝ κ))
  have hGc : ∀ i, G.coeff i ∈ Algebra.adjoin k (Set.range C.coord) := fun i => by
    rw [coeff_map]
    exact hcoeff i
  have hGR : ∀ i, G.coeff i ∈ C.ring := fun i =>
    Monomialization.IsRegularLocalChart.adjoin_coord_le hC (hGc i)
  have hθ0 : G.eval θ = 0 := by
    rw [eval_map, ← aeval_def]
    exact minpoly.aeval F θ
  have hG' : absVal (G.derivative.eval θ) = 1 := by
    rw [derivative_map, eval_map, ← aeval_def]
    exact hder
  have hθ : Q₁ ⟨θ, hθR⟩ = Q₂ ⟨θ, hθR⟩ :=
    map_eq_of_root hR hQ₁ hQ₂ (G := G) hGR (θ := ⟨θ, hθR⟩) hθ0 hG' fun i => ofE _ (hS (hGc i))
  have hT : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ E :=
    Algebra.adjoin_le (Set.insert_subset (memE ⟨θ, hθR⟩ hθ) (Algebra.subset_adjoin.trans hS))
  exact AlgHom.ext fun f => eq_of_mem_localRing hQ₂ hT f (hReq ▸ f.2)

end IsRegularLocalChart

end Singularity.Charts
