/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussUnique
import Singularity.Frames.WallTranslationBoundary
import Singularity.Frames.WallTranslationHomogeneous

/-!
# The rescaled translation with a homogeneous chart

This file joins the two cases of `Singularity.Frames.WallTranslationHomogeneous` for part (A) of
item PC.4s.3c of issue #1432 (comment 7649392215). Let `D` be a graded subring of `F[t, t⁻¹]`,
`y` a prime of `D`, `R = D_y` of characteristic `p`, and `Ch` a homogeneous chart of `R` for an
ideal `π`. Let `Θ` be a scaled translation of `R` with constant term the identity and slope
`r / s`, where `r` and `s` are boundary sections: `π ⊆ √(r)` and `π ⊆ √(s)`. Let `τ` be a log
Taylor map for any log chart `L` for `π` and lifts `b` of an absolute `p`-basis.

* If some fraction `ξ t^e` with `e ≠ 0` lies outside the boundary ideal of `Ch`, Case B applies.
* Otherwise every homogeneous fraction of nonzero degree lies in the maximal ideal. Then the
  parameters of `Ch` have degree `0`, and every residue is the residue of a fraction of degree
  `0` (`exists_isFrac_zero_residue_eq`), since the components of nonzero degree of the numerator
  and the denominator lie in `y`. Lifts `b'` of degree `0` with the residues of `b` give a log
  Taylor map `τ'` for `Ch` and `b'`. `Θ` fixes the parameters and the `b'`, and
  `Tc_τ(J) = Tc_τ'(J)` and the Gauss values agree (Lemma 9.1.6(1)), so Case A applies.

In both cases every coefficient of `Θ` keeps the integral closure of `Tc_τ(J)`, provided the
lifting property holds for `Ch` and all lifts of a `p`-basis and the stable Gauss bound holds
for the monomial valuations of `Ch`.

## Main results

* `Singularity.WallQuotient.exists_isFrac_zero_residue_eq`: when every homogeneous fraction of
  nonzero degree lies in the maximal ideal, every residue of `D_y` is that of a fraction of
  degree `0`.
* `Singularity.WallQuotient.coeff_mem_integralClosurePow_of_homChart`: the rescaled translation
  keeps the integral closure of `Tc_τ(J)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial IsLocalRing

universe u

namespace Singularity

namespace WallQuotient

variable {F : Type u} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

/-- The residue of an element `t` of a graded `D` is that of its component `t₀` of degree `0`,
when every homogeneous fraction of nonzero degree lies in the maximal ideal of `D_y`. -/
theorem residue_algebraMap_eq_component_zero (hD : IsGraded D)
    (hA : ∀ (κ : F) (d : ℤ), d ≠ 0 → IsFrac D y κ d →
      frac D y κ d ∈ maximalIdeal (Localization.AtPrime y)) {t t₀ : D}
    (ht₀ : (t₀ : F[T;T⁻¹]) = C ((t : F[T;T⁻¹]).coeff 0) * T 0) :
    residue _ (algebraMap D (Localization.AtPrime y) t) =
      residue _ (algebraMap D (Localization.AtPrime y) t₀) := by
  classical
  obtain rfl : t₀ = ⟨_, hD t t.2 0⟩ := Subtype.ext ht₀
  have ht : t = ∑ n ∈ (t : F[T;T⁻¹]).coeff.support, (⟨_, hD t t.2 n⟩ : D) :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_components _).symm)
  conv_lhs => rw [ht]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_single 0 (fun n _ hn ↦ ?_) fun h0 ↦ ?_
  · rw [residue_eq_zero_iff, ← frac_of_mem (hD t t.2 n)]
    exact hA _ _ hn (isFrac_of_mem (hD t t.2 n))
  · have hc : (t : F[T;T⁻¹]).coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
    rw [show (⟨_, hD t t.2 0⟩ : D) = 0 from Subtype.ext (by simp [hc]), map_zero, map_zero]

/-- **Residues of degree `0`.** If every homogeneous fraction of nonzero degree lies in the
maximal ideal of `D_y`, then every residue of `D_y` is the residue of a fraction `ζ t^0`: for
`x = a / s`, take `ζ = a₀ / s₀` with the components of degree `0`, where `s₀ ∉ y`. -/
theorem exists_isFrac_zero_residue_eq (hD : IsGraded D)
    (hA : ∀ (κ : F) (d : ℤ), d ≠ 0 → IsFrac D y κ d →
      frac D y κ d ∈ maximalIdeal (Localization.AtPrime y)) (x : Localization.AtPrime y) :
    ∃ ζ : F, IsFrac D y ζ 0 ∧ residue _ (frac D y ζ 0) = residue _ x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl x
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : D, (a₀ : F[T;T⁻¹]) = C ((a : F[T;T⁻¹]).coeff 0) * T 0 :=
    ⟨⟨_, hD a a.2 0⟩, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : D, (s₀ : F[T;T⁻¹]) = C (((s : D) : F[T;T⁻¹]).coeff 0) * T 0 :=
    ⟨⟨_, hD s s.1.2 0⟩, rfl⟩
  have hra := residue_algebraMap_eq_component_zero hD hA ha₀
  have hrs := residue_algebraMap_eq_component_zero hD hA hs₀
  have hs0 : residue _ (algebraMap D (Localization.AtPrime y) s₀) ≠ 0 := by
    rw [← hrs, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact IsLocalization.map_units _ s
  have hs₀y : s₀ ∉ y := fun h ↦ hs0 ((residue_eq_zero_iff _).2
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y) y s₀).2 h))
  have hc : ((s : D) : F[T;T⁻¹]).coeff 0 ≠ 0 := fun h ↦ hs₀y (by
    rw [show s₀ = 0 from Subtype.ext (by rw [hs₀, h]; simp)]
    exact y.zero_mem)
  have hrep : FracRep D y ((a : F[T;T⁻¹]).coeff 0 / ((s : D) : F[T;T⁻¹]).coeff 0) 0
      (a₀, ⟨s₀, hs₀y⟩) :=
    ⟨((s : D) : F[T;T⁻¹]).coeff 0, 0, hs₀,
      by rw [ha₀, add_zero, mul_div_assoc', mul_div_cancel_left₀ _ hc]⟩
  refine ⟨_, isFrac_iff_exists_fracRep.mpr ⟨_, hrep⟩, ?_⟩
  rw [frac_eq hrep]
  have h1 := congrArg (residue _) (IsLocalization.mk'_spec (Localization.AtPrime y) a s)
  have h2 := congrArg (residue _)
    (IsLocalization.mk'_spec (Localization.AtPrime y) a₀ (⟨s₀, hs₀y⟩ : y.primeCompl))
  rw [map_mul, hrs] at h1
  rw [map_mul, ← hra] at h2
  exact mul_right_cancel₀ hs0 (h2.trans h1.symm)

variable {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π) {c : F}
  {Θ : Localization.AtPrime y →+* PowerSeries (Localization.AtPrime y)}
  (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 (Localization.AtPrime y)]
  [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing D]

include 𝕜 in
/-- **The rescaled translation keeps the integral closure of the Taylor coefficient ideals**
(item PC.4s.3c (A), the homogeneous chart). Let `D` be graded, `D_y` of characteristic `p`, and
`Ch` a homogeneous chart of `D_y` for `π` with the lifting property for all lifts of an absolute
`p`-basis. Let `τ` be a log Taylor map for a log chart `L` for `π` and lifts `b`, with the
lifting property. Let `Θ` be a scaled translation with constant term the identity and slope
`r / s`, where `r ≠ 0`, `s` is a nonzerodivisor and `π ⊆ √(r)`, `π ⊆ √(s)`. If the Gauss value
of `Θ_k(f)` at the monomial valuation of every positive form of `Ch` is at most that of
`Tc_τ(J)`, for every `f ∈ J`, then every coefficient of `Θ` keeps the integral closure of
`Tc_τ(J)`. -/
theorem coeff_mem_integralClosurePow_of_homChart (hD : IsGraded D) {p : ℕ} [Fact p.Prime]
    (hp : (p : Localization.AtPrime y) = 0)
    (hLall : ∀ {m : ℕ} (b' : Fin m → Localization.AtPrime y),
      (∃ _ : ExpChar (ResidueField (Localization.AtPrime y)) p,
        IsAbsolutePBasis p (fun i ↦ residue _ (b' i))) → Ch.chart.HasLogLifting p b')
    (L : LogChart (Localization.AtPrime y) π) {n : ℕ} {b : Fin n → Localization.AtPrime y}
    {τ : Localization.AtPrime y →+* MvPowerSeries (L.TaylorVars n) (Localization.AtPrime y)}
    (hL : L.HasLogLifting p b)
    (hb : ∃ _ : ExpChar (ResidueField (Localization.AtPrime y)) p,
      IsAbsolutePBasis p (fun m ↦ residue _ (b m)))
    (hτ : IsLogTaylorMap L b τ) (hΘ : IsScaledTranslation c Θ)
    (hΘ0 : ∀ x, PowerSeries.constantCoeff (Θ x) = x) {r s : Localization.AtPrime y}
    (hr : r ≠ 0) (hs : s ∈ nonZeroDivisors (Localization.AtPrime y)) (hrs : IsSlope D y c r s)
    (hrπ : π ≤ (Ideal.span {r}).radical) (hsπ : π ≤ (Ideal.span {s}).radical)
    (J : Ideal (Localization.AtPrime y))
    (hst : ∀ (ℓ : Fin Ch.chart.rank → ℤ) (hℓ : ∀ a ∈ Ch.chart.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a),
      ∀ f ∈ J, ∀ k : ℕ, gaussValue (LogChart.levelSeminorm (C := Ch.chart) 𝕜 hℓ) τ
        (PowerSeries.coeff k (Θ f)) ≤
          seminormIdeal (LogChart.levelSeminorm (C := Ch.chart) 𝕜 hℓ) (taylorCoeffIdeal τ J))
    {x : Localization.AtPrime y} (hx : x ∈ Algebra.integralClosurePow (taylorCoeffIdeal τ J) 1)
    (k : ℕ) : PowerSeries.coeff k (Θ x) ∈ Algebra.integralClosurePow (taylorCoeffIdeal τ J) 1 := by
  by_cases hB : ∃ (ξ : F) (e : ℤ), IsFrac D y ξ e ∧ e ≠ 0 ∧ frac D y ξ e ∉ Ch.chart.boundaryIdeal
  · -- Case B, with the lifts `b` for the chart `Ch`.
    obtain ⟨ξ, e, hξ, he, hξP⟩ := hB
    have hL₁ := hLall b hb
    obtain ⟨τ₁, hτ₁, -⟩ := LogChart.existsUnique_isLogTaylorMap hL₁ hp
    obtain ⟨A, hA⟩ := LogChart.exists_finset_eq_monoIdeal
      (taylorCoeffIdeal_eq_span_mono_of_hasLogLifting hL₁ hp hb hτ₁ J)
    rw [taylorCoeffIdeal_eq_of_isLogTaylorMap hL hL₁ hp hτ hτ₁ J, hA] at hx ⊢
    exact coeff_mem_integralClosurePow_of_isFrac_notMem Ch 𝕜 hΘ hξ he hξP A hx k
  -- Case A: the fractions of nonzero degree lie in the boundary ideal.
  simp only [not_exists, not_and, not_not] at hB
  have hA (κ : F) (d : ℤ) (hd : d ≠ 0) (hκ : IsFrac D y κ d) :
      frac D y κ d ∈ maximalIdeal (Localization.AtPrime y) :=
    LogChart.boundaryIdeal_le_maximalIdeal (hB κ d hκ hd)
  have hparam (l : Fin Ch.chart.dim) :
      Θ (Ch.chart.param l) = PowerSeries.C (Ch.chart.param l) := by
    have hdz : Ch.dz l = 0 := by
      by_contra h0
      exact LogChart.param_notMem_boundaryIdeal (C := Ch.chart) l
        (Ch.param_eq l ▸ hB _ _ (Ch.isFrac_free l) h0)
    have h := Ch.isFrac_free l
    rw [hdz] at h
    rw [Ch.param_eq l, hdz]
    exact hΘ.map_frac_zero h
  choose ζ hζ hres using fun m ↦ exists_isFrac_zero_residue_eq hD hA (b m)
  set b' : Fin n → Localization.AtPrime y := fun m ↦ frac D y (ζ m) 0
  have hb' : ∃ _ : ExpChar (ResidueField (Localization.AtPrime y)) p,
      IsAbsolutePBasis p (fun m ↦ residue _ (b' m)) := by
    obtain ⟨hc, hpb⟩ := hb
    exact ⟨hc, by rwa [show (fun m ↦ residue _ (b' m)) = fun m ↦ residue _ (b m) from
      funext hres]⟩
  have hL' := hLall b' hb'
  obtain ⟨τ', hτ', -⟩ := LogChart.existsUnique_isLogTaylorMap hL' hp
  have hTc := taylorCoeffIdeal_eq_of_isLogTaylorMap hL hL' hp hτ hτ' J
  obtain ⟨U, -, hU⟩ := LogChart.exists_oneUnits_of_le_radical hp hτ' hrπ
  obtain ⟨V, -, hV⟩ := LogChart.exists_oneUnits_of_le_radical hp hτ' hsπ
  rw [hTc] at hx ⊢
  refine coeff_mem_integralClosurePow_of_isSlope Ch 𝕜 hL' hp hb' hτ' hΘ hΘ0 hparam
    (fun m ↦ hΘ.map_frac_zero (hζ m)) hr hs hrs ⟨U, hU⟩ ⟨V, hV⟩ J (fun ℓ hℓ f hf k ↦ ?_) hx k
  rw [← hTc, ← gaussValue_eq_of_isLogTaylorMap hL hL' hp hτ hτ'
    (LogChart.levelSeminorm_le_one (C := Ch.chart) 𝕜 hℓ)]
  exact hst ℓ hℓ f hf k

end WallQuotient

end Singularity
