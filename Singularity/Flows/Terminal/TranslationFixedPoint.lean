/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.TranslationExpansion

/-!
# The double flow as a small translated flow

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3c-3b of item T4. Let `θ` be an approximate additive flow of radius `Λ` and defect constant `c₀ < 1`, and let `τ` be a finite `κ`-near-orthogonal `p`-basis of `K` with `n` elements. For every radius `ρ > Λ` close enough to `Λ` we find `ε_i ∈ K[[s, t]]` without constant terms, bounded by `ξ |τ_i|` at `ρ` with `ξ = κ^{2n} c₁` for a fixed `c₁ > c₀`, such that the double flow `Θ = θ^{(t)} ∘ θ^{(s)}` is the translated flow `Φ_ε`. Part 3b then bounds the defect at `ρ` by `κ^2 ξ ‖θ g‖_ρ`, uniformly in `g`. This is the bound `almostAdditive` of a convergent stable family at the radius `ρ`.

## Main results

* `Singularity.exists_fixedPoint_of_hasOrd`: a map on tuples of power series that raises the order of differences has a fixed point, which keeps every coefficientwise property kept by the map.
* `Singularity.IsNearOrthogonalPBasis.exists_translation`: at a radius `ρ` where the Jacobian `J` of `θ` has an inverse `G` with `|G_{ij}|_ρ ≤ κ^{2n} |τ_i| / |τ_j|` and `Θ(τ_j) - θ(τ_j)(s + t)` is bounded by `c₁ |τ_j|`, there is a translation `ε` bounded by `ξ |τ_i|` with `Θ(τ_i) = Φ_ε(τ_i)`.
* `Singularity.IsNearOrthogonalPBasis.eventually_almostAdditive`: for `ρ > Λ` close to `Λ`, `|θ_m θ_l g - C(m + l, l) θ_{m + l} g| ρ^{m + l} ≤ κ^{2n + 2} c₁ ‖θ g‖_ρ` for every `g` with `‖θ g‖_ρ` finite.

## Proof

By part 3c-3a, `Φ_ε(τ_j) = θ(τ_j)(s + t) + ∑_k J_{jk}(s + t) ε_k + Q_j(ε)`, with a remainder `Q_j` of degree at least `2` in `ε`. So `Θ(τ) = Φ_ε(τ)` is the equation `ε = G(s + t) (δ - Q(ε))`, where `δ_j = Θ(τ_j) - θ(τ_j)(s + t)`. The right side `𝓕(ε)` raises the order of differences by one, since `Q` does. If `ε` is bounded by `ξ |τ|`, then `Q_j(ε)` is bounded by `(κ^2 ξ)^2 |τ_j| ≤ c₁ |τ_j|`, so `𝓕(ε)` is bounded by `κ^{2n} c₁ |τ_i| = ξ |τ_i|`; this needs `κ^{4n + 4} c₁ ≤ 1`. The iterates `𝓕^k(0)` then converge coefficientwise to a fixed point bounded by `ξ |τ|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology Matrix

noncomputable section

namespace Singularity

open scoped NNReal

variable {K : Type*} [Field K]

section FixedPoint

variable {σ ι : Type*}

/-- **A fixed point by successive approximation.** Let `𝓕` be a map on `ι`-tuples of power series and `P` a property of their coefficients, true for `0`, such that `𝓕` keeps `P`, and `𝓕(ε) - 𝓕(ε')` has order at least `N + 1` whenever `ε - ε'` has order at least `N` and `ε, ε'` have `P`. Then `𝓕` has a fixed point with `P`: the coefficientwise limit of the iterates `𝓕^k(0)`. -/
theorem exists_fixedPoint_of_hasOrd (Φ : (ι → MvPowerSeries σ K) → ι → MvPowerSeries σ K)
    (P : ι → (σ →₀ ℕ) → K → Prop) (h0 : ∀ i α, P i α 0)
    (hP : ∀ ε : ι → MvPowerSeries σ K, (∀ i α, P i α (coeff α (ε i))) →
      ∀ i α, P i α (coeff α (Φ ε i)))
    (hΦ : ∀ (ε ε' : ι → MvPowerSeries σ K) (N : ℕ), (∀ i α, P i α (coeff α (ε i))) →
      (∀ i α, P i α (coeff α (ε' i))) → (∀ i, HasOrd N (ε i - ε' i)) →
      ∀ i, HasOrd (N + 1) (Φ ε i - Φ ε' i)) :
    ∃ ε : ι → MvPowerSeries σ K, (∀ i α, P i α (coeff α (ε i))) ∧ Φ ε = ε := by
  set e : ℕ → ι → MvPowerSeries σ K := fun k => Φ^[k] 0 with he_def
  have he_succ (k : ℕ) : e (k + 1) = Φ (e k) := Function.iterate_succ_apply' Φ k 0
  have he : ∀ k i α, P i α (coeff α (e k i)) := by
    intro k
    induction k with
    | zero => intro i α; simpa [e] using h0 i α
    | succ k ih => rw [he_succ]; exact hP _ ih
  have hstep : ∀ k i, HasOrd k (e (k + 1) i - e k i) := by
    intro k
    induction k with
    | zero => exact fun i => hasOrd_zero _
    | succ k ih =>
      have h := hΦ (e (k + 1)) (e k) k (he _) (he _) ih
      rwa [← he_succ, ← he_succ] at h
  have hmono : ∀ k l, k ≤ l → ∀ i, HasOrd k (e l i - e k i) := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => intro i; simpa using hasOrd_zero_series (σ := σ) (K := K) k
    | succ l hkl ih =>
      intro i
      have h := ((hstep l i).mono hkl).add (ih i)
      rwa [sub_add_sub_cancel] at h
  let ε : ι → MvPowerSeries σ K := fun i α => coeff α (e (α.degree + 1) i)
  have hcoeff (i : ι) (α : σ →₀ ℕ) : coeff α (ε i) = coeff α (e (α.degree + 1) i) := rfl
  have hε : ∀ N i, HasOrd N (ε i - e N i) := by
    intro N i α hα
    have h := hmono (α.degree + 1) N (by omega) i α (by omega)
    rw [map_sub, sub_eq_zero] at h ⊢
    rw [hcoeff, h]
  have hPε : ∀ i α, P i α (coeff α (ε i)) := fun i α => by rw [hcoeff]; exact he _ i α
  refine ⟨ε, hPε, funext fun i => MvPowerSeries.ext fun α => ?_⟩
  have h := hΦ ε (e α.degree) α.degree hPε (he _) (fun i => hε _ i) i α (by omega)
  rw [map_sub, sub_eq_zero, ← he_succ] at h
  rw [h, hcoeff]

end FixedPoint

section Translation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP K p]
  {v : Valuation K ℝ≥0} {κ ρ ξ c₁ : ℝ≥0} {τ : ι → K} {θ : K →+* PowerSeries K}

/-- **The translation at a radius.** Let `τ` be a finite `κ`-near-orthogonal `p`-basis with `n` elements, `κ ≥ 1`, and `θ` a ring map with `θ_0 = id`. Fix a radius `ρ` and suppose that

* the Jacobian `J` of `θ` along `τ` has a right inverse `G` with `|G_{ij}|_ρ ≤ κ^{2n} |τ_i| / |τ_j|`,
* `Θ(τ_j) - θ(τ_j)(s + t)` is bounded by `c₁ |τ_j|` and `θ(τ_j)` by `|τ_j|` at `ρ`,
* `ξ = κ^{2n} c₁` and `κ^{4n + 4} c₁ ≤ 1`.

Then there are `ε_i` without constant terms, bounded by `ξ |τ_i|` at `ρ`, with `Θ(τ_i) = Φ_ε(τ_i)` for every `i`. -/
theorem IsNearOrthogonalPBasis.exists_translation (hτ : IsNearOrthogonalPBasis p v κ τ)
    (hκ : 1 ≤ κ) (hθ0 : ∀ g, PowerSeries.constantCoeff (θ g) = g)
    {G : Matrix ι ι (MvPowerSeries Unit K)} (hJG : hτ.1.isRingPBasis.flowJacobian θ * G = 1)
    (hG : ∀ i j, SeriesBdd v ρ (κ ^ (2 * Fintype.card ι) * v (τ i) / v (τ j)) (G i j))
    (hδ : ∀ j, SeriesBdd v ρ (c₁ * v (τ j)) (doubleFlow θ (τ j) - addSubst (θ (τ j))))
    (hθρ : ∀ j, SeriesBdd (σ := Unit) v ρ (v (τ j)) (θ (τ j)))
    (hξ : ξ = κ ^ (2 * Fintype.card ι) * c₁) (hκc : κ ^ (4 * Fintype.card ι + 4) * c₁ ≤ 1) :
    ∃ ε : ι → MvPowerSeries (Unit ⊕ Unit) K, ∃ hε0 : ∀ i, constantCoeff (ε i) = 0,
      (∀ i, SeriesBdd v ρ (ξ * v (τ i)) (ε i)) ∧
      ∀ i, doubleFlow θ (τ i) = translatedFlow θ hτ.1.isRingPBasis.taylor hε0 (τ i) := by
  classical
  set hR := hτ.1.isRingPBasis
  set n := Fintype.card ι
  have hτ0 : ∀ i, τ i ≠ 0 := hτ.1.ne_zero
  set F : ι → MvPowerSeries (Unit ⊕ ι) K :=
    fun j => extendCoeffwise (σ := Unit) hR.taylor (θ (τ j))
  set δ : ι → MvPowerSeries (Unit ⊕ Unit) K := fun j => doubleFlow θ (τ j) - addSubst (θ (τ j))
  set G' := (addSubst (K := K)).mapMatrix G
  set J' := (addSubst (K := K)).mapMatrix (hR.flowJacobian θ)
  have hJG' : J' * G' = 1 := by rw [← map_mul, hJG, map_one]
  set R : (ι → MvPowerSeries (Unit ⊕ Unit) K) → ι → MvPowerSeries (Unit ⊕ Unit) K :=
    fun ε j => subst (translationSubst ε) (quadPart (F j))
  set Φ : (ι → MvPowerSeries (Unit ⊕ Unit) K) → ι → MvPowerSeries (Unit ⊕ Unit) K :=
    fun ε => G' *ᵥ (δ - R ε)
  set P : ι → (Unit ⊕ Unit →₀ ℕ) → K → Prop :=
    fun i α x => (α = 0 → x = 0) ∧ v x * ρ ^ α.degree ≤ ξ * v (τ i)
  have hPiff (ε : ι → MvPowerSeries (Unit ⊕ Unit) K) : (∀ i α, P i α (coeff α (ε i))) ↔
      (∀ i, constantCoeff (ε i) = 0) ∧ ∀ i, SeriesBdd v ρ (ξ * v (τ i)) (ε i) := by
    constructor
    · intro h
      exact ⟨fun i => by rw [← coeff_zero_eq_constantCoeff_apply]; exact (h i 0).1 rfl,
        fun i α => (h i α).2⟩
    · rintro ⟨h0, hb⟩ i α
      exact ⟨fun hα => by rw [hα, coeff_zero_eq_constantCoeff_apply, h0], hb i α⟩
  -- the constants
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hcξ : κ ^ 2 * ξ ≤ 1 := by
    calc κ ^ 2 * ξ = κ ^ (2 * n + 2) * c₁ := by rw [hξ]; ring
      _ ≤ κ ^ (4 * n + 4) * c₁ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (by omega)) zero_le
      _ ≤ 1 := hκc
  have hsq : (κ ^ 2 * ξ) ^ 2 ≤ c₁ := by
    calc (κ ^ 2 * ξ) ^ 2 = κ ^ (4 * n + 4) * c₁ * c₁ := by rw [hξ]; ring
      _ ≤ 1 * c₁ := mul_le_mul_of_nonneg_right hκc zero_le
      _ = c₁ := one_mul c₁
  -- the remainder and the right side
  have hR0 (ε : ι → MvPowerSeries (Unit ⊕ Unit) K) (hε0 : ∀ i, constantCoeff (ε i) = 0) (j : ι) :
      constantCoeff (R ε j) = 0 := by
    simp only [R]
    rw [constantCoeff_subst_of_constantCoeff_zero (hasSubst_translationSubst hε0)
      (constantCoeff_translationSubst hε0), ← coeff_zero_eq_constantCoeff_apply, coeff_quadPart]
    simp
  have hδ0 (j : ι) : constantCoeff (δ j) = 0 := by
    simp only [δ, map_sub, constantCoeff_doubleFlow hθ0, addSubst_apply]
    rw [constantCoeff_subst_of_constantCoeff_zero hasSubst_inl_add_inr (fun _ => by simp)]
    exact sub_eq_zero.2 (hθ0 _).symm
  have hRb (ε : ι → MvPowerSeries (Unit ⊕ Unit) K) (hε0 : ∀ i, constantCoeff (ε i) = 0)
      (hε : ∀ i, SeriesBdd v ρ (ξ * v (τ i)) (ε i)) (j : ι) :
      SeriesBdd v ρ (c₁ * v (τ j)) (R ε j) :=
    (seriesBdd_subst_quadPart_extendCoeffwise (hτ.taylor_bound_le hκ) hε0 hε hcξ
      ((seriesBdd_powerSeries_iff v).1 (hθρ j))).mono (mul_le_mul_of_nonneg_right hsq zero_le)
  have hΦ_apply (ε : ι → MvPowerSeries (Unit ⊕ Unit) K) (i : ι) :
      Φ ε i = ∑ j, addSubst (G i j) * (δ j - R ε j) := by
    simp [Φ, Matrix.mulVec, dotProduct, G', RingHom.mapMatrix_apply]
  obtain ⟨ε, hεP, hεfix⟩ := exists_fixedPoint_of_hasOrd Φ P (fun i α => by simp [P])
    (fun ε hε => by
      obtain ⟨hε0, hεb⟩ := (hPiff ε).1 hε
      refine (hPiff (Φ ε)).2 ⟨fun i => ?_, fun i => ?_⟩
      · rw [hΦ_apply, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_mul, map_sub, hδ0, hR0 ε hε0, sub_zero, mul_zero]
      · rw [hΦ_apply]
        refine SeriesBdd.sum _ fun j _ => ?_
        have h := (hG i j).addSubst.mul ((hδ j).sub (hRb ε hε0 hεb j))
        refine h.mono (le_of_eq ?_)
        rw [max_self, hξ]
        field_simp [(v.pos_iff.2 (hτ0 j)).ne'])
    (fun ε ε' N hε hε' hN i => by
      obtain ⟨hε0, -⟩ := (hPiff ε).1 hε
      obtain ⟨hε0', -⟩ := (hPiff ε').1 hε'
      have h : Φ ε i - Φ ε' i = ∑ j, addSubst (G i j) * (R ε' j - R ε j) := by
        rw [hΦ_apply, hΦ_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h]
      refine HasOrd.sum _ fun j _ => ?_
      have hN' : ∀ i, HasOrd N (ε' i - ε i) := fun i => by
        have := (hN i).neg
        rwa [neg_sub] at this
      exact ((hasOrd_zero _).mul (hasOrd_subst_quadPart_sub hε0' hε0 hN' (F j))).mono
        (by omega))
  obtain ⟨hε0, hεb⟩ := (hPiff ε).1 hεP
  refine ⟨ε, hε0, hεb, fun j => ?_⟩
  -- `J(s + t) ε = δ - Q(ε)`
  have hJε : J' *ᵥ ε = δ - R ε := by
    conv_lhs => rw [← hεfix]
    simp only [Φ]
    rw [Matrix.mulVec_mulVec, hJG', Matrix.one_mulVec]
  have hJεj : ∑ k, addSubst (hR.flowJacobian θ j k) * ε k = δ j - R ε j := by
    calc ∑ k, addSubst (hR.flowJacobian θ j k) * ε k = (J' *ᵥ ε) j := by
          simp [Matrix.mulVec, dotProduct, J', RingHom.mapMatrix_apply]
      _ = δ j - R ε j := by rw [hJε]; rfl
  rw [translatedFlow_apply, hR.subst_translationSubst_taylor hε0 θ j, hJεj]
  simp only [δ, R, F]
  ring

/-- **The bound `almostAdditive` near the radius.** Let `θ` be an approximate additive flow of radius `Λ` whose defect at `Λ` is at most `c₀ |g|`, and `τ` a finite `κ`-near-orthogonal `p`-basis with `n` elements, `κ ≥ 1`, with `θ(τ_i)` and `Θ(τ_i)` overconvergent. If `c₀ < c₁` and `κ^{4n + 4} c₁ ≤ 1`, then for every radius `ρ > Λ` close enough to `Λ` and every `g` with `‖θ g‖_ρ` finite,
`|θ_m θ_l g - C(m + l, l) θ_{m + l} g| ρ^{m + l} ≤ κ^{2n + 2} c₁ ‖θ g‖_ρ`. -/
theorem IsNearOrthogonalPBasis.eventually_almostAdditive {Λ : ℝ≥0}
    (hτ : IsNearOrthogonalPBasis p v κ τ) (hκ : 1 ≤ κ) (hθ : IsApproximateAdditiveFlow p v θ Λ)
    {c₀ : ℝ≥0}
    (hc₀ : ∀ (g : K) (l m : ℕ), v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c₀ * v g)
    (hc₀₁ : c₀ < c₁) (hκc : κ ^ (4 * Fintype.card ι + 4) * c₁ ≤ 1)
    (hover : ∀ i, IsOverconvergent (σ := Unit) v Λ (θ (τ i)))
    (hover2 : ∀ i, IsOverconvergent v Λ (doubleFlow θ (τ i))) :
    ∀ᶠ ρ in 𝓝[>] Λ, ∀ g : K,
      BddAbove (Set.range fun m : ℕ => v (PowerSeries.coeff m (θ g)) * ρ ^ m) → ∀ l m : ℕ,
      v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
        ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * ρ ^ (m + l) ≤
      κ ^ (2 * Fintype.card ι + 2) * c₁ * familyGaussNorm v θ ρ g := by
  set n := Fintype.card ι
  have hτ0 : ∀ i, τ i ≠ 0 := hτ.1.ne_zero
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hκc' : κ ^ (2 * n + 2) * c₀ < 1 := by
    calc κ ^ (2 * n + 2) * c₀ < κ ^ (2 * n + 2) * c₁ :=
          mul_lt_mul_of_pos_left hc₀₁ (pow_pos hκ0 _)
      _ ≤ κ ^ (4 * n + 4) * c₁ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (by omega)) zero_le
      _ ≤ 1 := hκc
  -- `Θ(τ_j) - θ(τ_j)(s + t)` is bounded by `c₁ |τ_j|` near `Λ`
  have hδ (j : ι) : ∀ᶠ ρ in 𝓝[>] Λ,
      SeriesBdd v ρ (c₁ * v (τ j)) (doubleFlow θ (τ j) - addSubst (θ (τ j))) := by
    obtain ⟨ρ₂, hρ₂, B₂, hB₂⟩ := hover2 j
    obtain ⟨ρ₃, hρ₃, B₃, hB₃⟩ := hover j
    have hB : SeriesBdd v (min ρ₂ ρ₃) (max B₂ B₃)
        (doubleFlow θ (τ j) - addSubst (θ (τ j))) :=
      (hB₂.mono_radius (min_le_left _ _)).sub (hB₃.mono_radius (min_le_right _ _)).addSubst
    have hab : c₀ * v (τ j) < c₁ * v (τ j) :=
      mul_lt_mul_of_pos_right hc₀₁ (v.pos_iff.2 (hτ0 j))
    filter_upwards [eventually_seriesBdd (σ := Unit ⊕ Unit) (v := v) (max B₂ B₃) hθ.pos
      (lt_min hρ₂ hρ₃) hab] with ρ hρ
    exact hρ _ (seriesBdd_doubleFlow_sub_addSubst hc₀ (τ j)) hB
  filter_upwards [hτ.eventually_exists_inverse hκ hθ hc₀ hκc' hover,
    (eventually_all (ι := ι)).2 hδ,
    (eventually_all (ι := ι)).2 fun i => hθ.eventually_seriesBdd_flow (hover i)]
    with ρ hGρ hδρ hθρ g hg l m
  obtain ⟨G, hJG, -, hG⟩ := hGρ
  obtain ⟨ε, hε0, hεb, hεeq⟩ :=
    hτ.exists_translation hκ hθ.constantCoeff_eq hJG hG hδρ hθρ rfl hκc
  have hcξ : κ ^ 2 * (κ ^ (2 * n) * c₁) ≤ 1 := by
    calc κ ^ 2 * (κ ^ (2 * n) * c₁) = κ ^ (2 * n + 2) * c₁ := by ring
      _ ≤ κ ^ (4 * n + 4) * c₁ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (by omega)) zero_le
      _ ≤ 1 := hκc
  calc _ ≤ κ ^ 2 * (κ ^ (2 * n) * c₁) * familyGaussNorm v θ ρ g :=
        hτ.almostAdditive_of_doubleFlow_eq hκ hθ.constantCoeff_eq hε0 hεb hcξ hεeq hg l m
    _ = κ ^ (2 * n + 2) * c₁ * familyGaussNorm v θ ρ g := by ring

end Translation

end Singularity
