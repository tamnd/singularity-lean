/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.DerivationBasis
import Singularity.Flows.Terminal.DefectBound

/-!
# The Jacobian of a flow along a `p`-basis

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3c-1 of item T4. Let `τ` be a finite `p`-basis of a field `K` of characteristic `p`, with derivations `∂_j`, and let `θ : K → K[[X]]` be a ring map. Applying a derivation `D` of `K` to each coefficient of a power series gives the additive map `coeffDeriv D`, which satisfies the Leibniz rule. The Jacobian of `θ` along `τ` is the matrix `J_{ij} = coeffDeriv ∂_j (θ τ_i)`.

The key fact is the chain rule `D θ(g) = ∑_k θ(∂_k g) D θ(τ_k)`, applied coefficientwise. Both sides are additive in `g` and satisfy the Leibniz rule twisted by `θ`, and they agree on the `τ_i`. A twisted derivation kills the `p`-th powers, so it vanishes on all of `K` once it vanishes on a `p`-basis.

For the double flow `Θ = θ^{(t)} ∘ θ^{(s)}` the chain rule gives the factorization of the Jacobian `J_Θ = θ^{(t)}(J_θ) · J_θ(t)`: the first factor applies `θ` to the coefficients of `J_θ`, the second is `J_θ` in the variable `t`. So `det J_Θ = θ^{(t)}(det J_θ) · (det J_θ)(t)`. Coefficientwise derivatives commute with the substitution `u ↦ s + t`, and along a `c`-near-orthogonal `p`-basis they satisfy the Hasse bound `|∂_j a| |τ_j| ≤ c^2 |a|`.

## Main definitions

* `Singularity.coeffDeriv D`: the derivation `D` applied to each coefficient.
* `Singularity.IsRingPBasis.flowJacobian hτ θ`: the Jacobian `coeffDeriv ∂_j (θ τ_i)`.

## Main results

* `Singularity.coeffDeriv_mul`: the Leibniz rule.
* `Singularity.IsRingPBasis.eq_zero_of_twisted`: a derivation twisted by a ring map vanishes if it vanishes on a `p`-basis.
* `Singularity.IsRingPBasis.coeffDeriv_eq_sum`: the chain rule.
* `Singularity.IsRingPBasis.flowJacobian_comp` and `Singularity.IsRingPBasis.det_flowJacobian_doubleFlow`: the factorization of the Jacobian of an iterated flow.
* `Singularity.IsRingPBasis.constantCoeff_det_flowJacobian`: the determinant has constant term `1`.
* `Singularity.coeffDeriv_subst_add`: coefficientwise derivatives commute with `u ↦ s + t`.
* `Singularity.IsNearOrthogonalPBasis.valuation_derivFun_mul_le`: the Hasse bound for `∂_j`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Finset

noncomputable section

namespace Singularity

section CoeffDeriv

variable {K : Type*} [CommRing K] {σ : Type*}

/-- The derivation `D` applied to each coefficient of a power series. -/
def coeffDeriv (D : Derivation ℤ K K) : MvPowerSeries σ K →+ MvPowerSeries σ K where
  toFun F := fun e => D (coeff e F)
  map_zero' := MvPowerSeries.ext fun e => by
    change D (coeff e 0) = coeff e 0
    rw [map_zero, map_zero]
  map_add' F G := MvPowerSeries.ext fun e => by
    change D (coeff e (F + G)) = D (coeff e F) + D (coeff e G)
    rw [map_add, map_add]

theorem coeff_coeffDeriv (D : Derivation ℤ K K) (F : MvPowerSeries σ K) (e : σ →₀ ℕ) :
    coeff e (coeffDeriv D F) = D (coeff e F) :=
  rfl

/-- **The Leibniz rule** for coefficientwise derivatives. -/
theorem coeffDeriv_mul (D : Derivation ℤ K K) (F G : MvPowerSeries σ K) :
    coeffDeriv D (F * G) = F * coeffDeriv D G + coeffDeriv D F * G := by
  classical
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_coeffDeriv, coeff_mul, map_sum, map_add, coeff_mul, coeff_mul, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_coeffDeriv, coeff_coeffDeriv]
  ring

theorem coeffDeriv_C (D : Derivation ℤ K K) (a : K) :
    coeffDeriv D (C a : MvPowerSeries σ K) = C (D a) := by
  classical
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_coeffDeriv, coeff_C, coeff_C]
  split_ifs <;> simp

/-- Coefficientwise derivatives commute with the substitution `u ↦ s + t`. -/
theorem coeffDeriv_subst_add (D : Derivation ℤ K K) (f : MvPowerSeries Unit K) :
    coeffDeriv D (subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) :
        MvPowerSeries (Unit ⊕ Unit) K)) f) =
      subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K))
        (coeffDeriv D f) := by
  refine MvPowerSeries.ext fun n => ?_
  have hn : n = (sumSplit Unit Unit).symm
      (Finsupp.single () (n (Sum.inl ())), Finsupp.single () (n (Sum.inr ()))) := by
    rw [sumSplit_symm_single]
    ext x
    rcases x with ⟨⟩ | ⟨⟩ <;> simp
  rw [coeff_coeffDeriv, hn, coeff_subst_inl_add_inr, coeff_subst_inl_add_inr, coeff_coeffDeriv,
    Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

end CoeffDeriv

section Twisted

variable {K R : Type*} [CommRing K] [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {p : ℕ} [Fact p.Prime] [CharP K p] {τ : ι → K}

/-- **A twisted derivation vanishes if it vanishes on a `p`-basis.** Let `φ : K → R` be a ring map and `E : K → R` an additive map with `E(a b) = φ(a) E(b) + φ(b) E(a)`. If `E` vanishes on the `p`-basis `τ`, then `E = 0`: it kills the `p`-th powers and the monomials in `τ`, and every element is a sum `∑_c g_c^p τ^c`. -/
theorem IsRingPBasis.eq_zero_of_twisted (hτ : IsRingPBasis p τ) (φ : K →+* R) (E : K →+ R)
    (hE : ∀ a b, E (a * b) = φ a * E b + φ b * E a) (h : ∀ i, E (τ i) = 0) (g : K) :
    E g = 0 := by
  have hp := (Fact.out : p.Prime)
  have h1 : E 1 = 0 := by
    have := hE 1 1
    rw [mul_one, φ.map_one, one_mul] at this
    linear_combination -this
  have hpow : ∀ (a : K) (n : ℕ), E (a ^ (n + 1)) = ((n + 1 : ℕ) : R) * φ a ^ n * E a := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hE, ih, map_pow]
      push_cast
      ring
  have hpp : ∀ a : K, E (a ^ p) = 0 := by
    intro a
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [hq, hpow, ← hq, ← map_natCast φ, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul]
  have hmono : ∀ e : ι → ℕ, E (taylorMonomial τ e) = 0 := by
    intro e
    suffices hs : ∀ s : Finset ι, E (∏ l ∈ s, τ l ^ e l) = 0 from hs univ
    intro s
    induction s using Finset.induction_on with
    | empty => rw [prod_empty, h1]
    | insert l s hl ih =>
      rw [prod_insert hl, hE, ih, mul_zero, zero_add]
      rcases e l with _ | n
      · rw [pow_zero, h1, mul_zero]
      · rw [hpow, h l, mul_zero, mul_zero]
  obtain ⟨c, rfl⟩ := hτ.mem g
  rw [map_sum]
  refine sum_eq_zero fun d _ => ?_
  rw [hE, hpp, hmono, mul_zero, mul_zero, add_zero]

end Twisted

section ChainRule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  [CharP K p] {τ : ι → K} {σ : Type*}

/-- **The chain rule.** For a ring map `φ : K → K[[X]]` and a derivation `D` of `K`, applied coefficientwise, `D φ(g) = ∑_k φ(∂_k g) D φ(τ_k)`. -/
theorem IsRingPBasis.coeffDeriv_eq_sum (hτ : IsRingPBasis p τ) (D : Derivation ℤ K K)
    (φ : K →+* MvPowerSeries σ K) (g : K) :
    coeffDeriv D (φ g) = ∑ k, φ (hτ.derivFun k g) * coeffDeriv D (φ (τ k)) := by
  let E : K →+ MvPowerSeries σ K :=
    AddMonoidHom.mk' (fun g => coeffDeriv D (φ g) - ∑ k, φ (hτ.derivFun k g) *
      coeffDeriv D (φ (τ k))) fun a b => by
        simp only [map_add, hτ.derivFun_add, add_mul, sum_add_distrib]
        abel
  have hE : ∀ a b, E (a * b) = φ a * E b + φ b * E a := by
    intro a b
    have hs : ∑ k, φ (hτ.derivFun k (a * b)) * coeffDeriv D (φ (τ k)) =
        φ a * ∑ k, φ (hτ.derivFun k b) * coeffDeriv D (φ (τ k)) +
          φ b * ∑ k, φ (hτ.derivFun k a) * coeffDeriv D (φ (τ k)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [hτ.derivFun_mul, map_add, map_mul, map_mul]
      ring
    simp only [E, AddMonoidHom.mk'_apply]
    rw [hs, map_mul, coeffDeriv_mul]
    ring
  have hτE : ∀ i, E (τ i) = 0 := by
    intro i
    simp only [E, AddMonoidHom.mk'_apply, hτ.derivFun_coord, apply_ite φ, map_one, map_zero,
      ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, sub_self]
  exact sub_eq_zero.mp (hτ.eq_zero_of_twisted φ E hE hτE g)

/-- The derivation `∂_j` of the `p`-basis `τ` as an absolute derivation. -/
abbrev IsRingPBasis.pderiv (hτ : IsRingPBasis p τ) (j : ι) : Derivation ℤ K K :=
  hτ.derivation IsRingPBasis.exists_pow_eq_algebraMap_int j

theorem IsRingPBasis.pderiv_apply (hτ : IsRingPBasis p τ) (j : ι) (a : K) :
    hτ.pderiv j a = hτ.derivFun j a :=
  rfl

/-- **The Jacobian of a flow** `θ : K → K[[X]]` along the `p`-basis `τ`: the matrix `∂_j θ(τ_i)`, with `∂_j` applied to each coefficient. -/
def IsRingPBasis.flowJacobian (hτ : IsRingPBasis p τ) (θ : K →+* MvPowerSeries σ K) :
    Matrix ι ι (MvPowerSeries σ K) :=
  fun i j => coeffDeriv (hτ.pderiv j) (θ (τ i))

/-- If `θ` has constant term the identity, its Jacobian has constant term the identity matrix. -/
theorem IsRingPBasis.constantCoeff_flowJacobian (hτ : IsRingPBasis p τ)
    {θ : K →+* MvPowerSeries σ K} (hθ : ∀ g, constantCoeff (θ g) = g) (i j : ι) :
    constantCoeff (hτ.flowJacobian θ i j) = (1 : Matrix ι ι K) i j := by
  rw [← coeff_zero_eq_constantCoeff_apply, IsRingPBasis.flowJacobian, coeff_coeffDeriv,
    coeff_zero_eq_constantCoeff_apply, hθ, hτ.pderiv_apply, hτ.derivFun_coord, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- The determinant of the Jacobian of a flow with constant term the identity has constant term `1`. -/
theorem IsRingPBasis.constantCoeff_det_flowJacobian (hτ : IsRingPBasis p τ)
    {θ : K →+* MvPowerSeries σ K} (hθ : ∀ g, constantCoeff (θ g) = g) :
    constantCoeff (hτ.flowJacobian θ).det = 1 := by
  rw [RingHom.map_det]
  have h : (constantCoeff : MvPowerSeries σ K →+* K).mapMatrix (hτ.flowJacobian θ) = 1 :=
    Matrix.ext fun i j => hτ.constantCoeff_flowJacobian hθ i j
  rw [h, Matrix.det_one]

variable {σ' : Type*}

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] [CharP K p] in
/-- The coefficient of `X^I Y^J` in `θ^{(Y)}(F) · G(Y)` is the coefficient of `Y^J` in `θ(F_I) G`. Here `θ^{(Y)}` applies `θ : K → K[[Y]]` to each coefficient, and `G(Y)` is `G` in the variables `Y`. -/
theorem coeff_extendCoeffwise_mul_sumFlatten_C (θ : K →+* MvPowerSeries σ' K)
    (F : MvPowerSeries σ K) (G : MvPowerSeries σ' K) (n : σ ⊕ σ' →₀ ℕ) :
    coeff n (extendCoeffwise θ F * sumFlatten (C G)) =
      coeff (sumSplit σ σ' n).2 (θ (coeff (sumSplit σ σ' n).1 F) * G) := by
  rw [extendCoeffwise, RingHom.comp_apply, ← map_mul, coeff_sumFlatten, coeff_mul_C, coeff_map]

/-- **The Jacobian of an iterated flow.** Let `Θ = θ₂^{(Y)} ∘ θ₁`, where `θ₂^{(Y)}` applies `θ₂ : K → K[[Y]]` to each coefficient. Then `J_Θ = θ₂^{(Y)}(J_{θ₁}) · J_{θ₂}(Y)`, by the chain rule for `θ₂` at the coefficients of `θ₁(τ_i)`. -/
theorem IsRingPBasis.flowJacobian_comp (hτ : IsRingPBasis p τ) (θ₁ : K →+* MvPowerSeries σ K)
    (θ₂ : K →+* MvPowerSeries σ' K) :
    hτ.flowJacobian ((extendCoeffwise θ₂).comp θ₁) =
      (hτ.flowJacobian θ₁).map (extendCoeffwise θ₂) *
        (hτ.flowJacobian θ₂).map (sumFlatten.comp C) := by
  refine Matrix.ext fun i j => MvPowerSeries.ext fun n => ?_
  rw [Matrix.mul_apply, map_sum]
  simp only [Matrix.map_apply, RingHom.comp_apply, coeff_extendCoeffwise_mul_sumFlatten_C]
  rw [IsRingPBasis.flowJacobian, coeff_coeffDeriv, RingHom.comp_apply, coeff_extendCoeffwise,
    ← coeff_coeffDeriv, hτ.coeffDeriv_eq_sum, map_sum]
  rfl

/-- **The determinant of the Jacobian of the double flow** `Θ = θ^{(t)} ∘ θ^{(s)}` is `θ^{(t)}(d) · d(t)`, where `d` is the determinant of the Jacobian of `θ`. -/
theorem IsRingPBasis.det_flowJacobian_doubleFlow (hτ : IsRingPBasis p τ)
    (θ : K →+* PowerSeries K) :
    (hτ.flowJacobian (doubleFlow θ)).det =
      extendCoeffwise θ (hτ.flowJacobian θ).det *
        sumFlatten (C (hτ.flowJacobian θ).det) := by
  rw [doubleFlow, hτ.flowJacobian_comp, Matrix.det_mul]
  congr 1
  · exact ((extendCoeffwise θ).map_det _).symm
  · exact (RingHom.map_det (sumFlatten.comp (C : MvPowerSeries Unit K →+*
      MvPowerSeries Unit (MvPowerSeries Unit K))) _).symm

end ChainRule

section HasseBound

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  [CharP K p] {v : Valuation K NNReal} {τ : ι → K} {c : NNReal} {σ : Type*}

/-- **The Hasse bound for the derivations** of a `c`-near-orthogonal `p`-basis: `|∂_j a| |τ_j| ≤ c^2 |a|`. -/
theorem IsNearOrthogonalPBasis.valuation_derivFun_mul_le (hτ : IsNearOrthogonalPBasis p v c τ)
    (hc : 1 ≤ c) (j : ι) (a : K) :
    v (hτ.1.isRingPBasis.derivFun j a) * v (τ j) ≤ c ^ 2 * v a := by
  have h := hτ.taylor_bound_le hc a (Finsupp.single j 1)
  have hprod : ∏ i, v (τ i) ^ (Finsupp.single j 1 : ι →₀ ℕ) i = v (τ j) := by
    rw [Fintype.prod_eq_single j fun i hi => by simp [Ne.symm hi]]
    simp
  rwa [hτ.1.isRingPBasis.coeff_single_taylor, hprod, Finsupp.degree_single, mul_one] at h

/-- The Hasse bound for coefficientwise derivatives: if `|F_α| ρ^{|α|} ≤ B` for all `α`, then `|τ_j ∂_j F_α| ρ^{|α|} ≤ c^2 B`. -/
theorem IsNearOrthogonalPBasis.seriesBdd_coeffDeriv (hτ : IsNearOrthogonalPBasis p v c τ)
    (hc : 1 ≤ c) {ρ B : NNReal} {F : MvPowerSeries σ K} (hF : SeriesBdd v ρ B F) (j : ι) :
    SeriesBdd v ρ (c ^ 2 * B) (C (τ j) * coeffDeriv (hτ.1.isRingPBasis.pderiv j) F) := by
  intro α
  rw [coeff_C_mul, coeff_coeffDeriv, map_mul]
  calc v (τ j) * v (hτ.1.isRingPBasis.pderiv j (coeff α F)) * ρ ^ α.degree
      = v (hτ.1.isRingPBasis.derivFun j (coeff α F)) * v (τ j) * ρ ^ α.degree := by
        rw [mul_comm (v (τ j))]
        rfl
    _ ≤ c ^ 2 * v (coeff α F) * ρ ^ α.degree :=
        mul_le_mul_of_nonneg_right (hτ.valuation_derivFun_mul_le hc j _) zero_le
    _ ≤ c ^ 2 * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hF α) zero_le

end HasseBound

end Singularity
