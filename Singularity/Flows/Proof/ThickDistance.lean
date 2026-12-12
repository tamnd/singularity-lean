/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Known.TameCoordinate
import Singularity.Flows.NearOrthogonal

/-!
# Positive distance for thick fields

This file answers Question 19.3.4 of Volume 10 of the handbook: over an absolutely thick field the distance from `y` to the closure `C` of the algebraic closure of `M` is positive, so hypothesis (a) of Theorem 19.2.6 (`Singularity.RatFuncTranslation.tameTranslation_isApproximateAdditiveFlow_of_infDist`) holds.

Let `L` be a nonarchimedean normed field of characteristic `p` that is algebraically closed, `K ⊆ L` a subfield whose absolute value is absolutely thick, with a finite `p`-basis `B` that contains `y`, and `M ⊆ K` a subfield with a `p`-basis drawn from `B` minus `y`. In the book `M = k(x_1, …, x_{n-1})` and `B = B_k ∪ {x_1, …, x_{n-1}, y}`, and the `p`-basis of `M` is `B_k ∪ {x_1, …, x_{n-1}}`. Then `|y - c| ≥ |y| / c₁^2` for every `c ∈ C`, where `c₁ ≥ 1` is a constant of near orthogonality of `B`.

## Proof

By Proposition 19.3.3(b) (`Singularity.IsAbsolutePBasis.exists_isNearOrthogonalPBasis`) the `p`-basis `B` is `c₁`-near-orthogonal for some `c₁ ≥ 1`. The Hasse-Schmidt map `θ` of `K` with `θ(y) = y + t` and `θ(b) = b` for the other members of `B` (`Singularity.RatFuncTranslation.tameTranslation`) is the translation along `y` with step `1`, so by Proposition 19.3.3(c) (`Singularity.IsNearOrthogonalPBasis.isIsometricAt`) it has `|θ_m g| Λ₀^m ≤ |g|` with `Λ₀ = |y| / c₁^2`. Two ring maps out of `M` that agree on a `p`-basis of `M` are equal (`Singularity.IsPBasisSet.ringHom_ext_mvPowerSeries`), so `θ` fixes `M`, and `θ_m(Q(y)) = (D_m Q)(y)` for every polynomial `Q` over `M`, with `D_m Q` the `m`-th Taylor coefficient of `Q` at `y`. In particular `y` is transcendental over `M`.

Let `α` be algebraic over `M` with minimal polynomial `P`. Then `P(y) ≠ 0`, and Step 5 of Theorem 19.2.6 (`Singularity.RatFuncTranslation.exists_le_valuation_coeff_taylor`) gives `m > 0` with `|P(y)| ≤ |(D_m P)(y)| |y - α|^m`. With `|(D_m P)(y)| Λ₀^m ≤ |P(y)|` this gives `Λ₀ ≤ |y - α|`. The bound passes to the closure `C`, so `dist(y, C) ≥ Λ₀ > 0`.

## Main results

* `Singularity.RatFuncTranslation.coeff_eval_of_eq_C_add_X`: `θ_m(Q(y)) = (D_m Q)(y)` when `θ(y) = y + t` and `θ` fixes the coefficients of `Q`.
* `Singularity.RatFuncTranslation.le_norm_sub_of_isIsometricAt`, `le_norm_sub_of_isIsometricAt_of_mem`, `le_infDist_of_isIsometricAt`: for any Hasse-Schmidt map `θ` that fixes `M`, has `θ(y) = y + t` and is isometric at `Λ`, `|y - c| ≥ Λ` for `c` algebraic over `M`, for `c ∈ C`, and `dist(y, C) ≥ Λ`.
* `Singularity.RatFuncTranslation.tameTranslation_eq_C_of_isPBasisSet`: `θ` fixes `M`.
* `Singularity.RatFuncTranslation.exists_le_infDist_of_isAbsolutelyThick`: `dist(y, C) ≥ |y| / c₁^2` for some `c₁ ≥ 1`.
* `Singularity.RatFuncTranslation.infDist_pos_of_isAbsolutelyThick`: **Question 19.3.4**, `dist(y, C) > 0`.
* `Singularity.RatFuncTranslation.tameTranslation_isApproximateAdditiveFlow_of_isAbsolutelyThick`: Theorem 19.2.6 over a thick field, with hypothesis (a) discharged.

## The hypothesis on `M`

The `p`-basis of `M` must be drawn from `B` minus `y` (hypotheses `hMB` and `hMBB`). It is not enough that the other members of `B` lie in `M`: for `M = K^p(B \ {y})` the element `y^p` lies in `M`, so `y` is algebraic over `M` and `dist(y, C) = 0`.
-/

open Polynomial NNReal

noncomputable section

namespace Singularity

namespace RatFuncTranslation

section General

variable {L : Type*} [NormedField L] {p : ℕ} [Fact p.Prime] [CharP L p] {M K : Subfield L} {y : L}
  (hyK : y ∈ K)

/-- If `θ(y) = y + t` and `θ` fixes the coefficients of `Q`, then `θ(Q(y))` is the Taylor expansion of `Q` at `y`: `θ_m(Q(y)) = (D_m Q)(y)`. -/
theorem coeff_eval_of_eq_C_add_X (θ : HasseSchmidtMap K)
    (hθy : θ.toRingHom ⟨y, hyK⟩ = PowerSeries.C ⟨y, hyK⟩ + PowerSeries.X) {Q : K[X]}
    (hQ : ∀ i, θ.toRingHom (Q.coeff i) = PowerSeries.C (Q.coeff i)) (m : ℕ) :
    θ.coeff m (Q.eval ⟨y, hyK⟩) = (taylor ⟨y, hyK⟩ Q).coeff m := by
  have hc : (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K).comp Polynomial.C =
      PowerSeries.C := RingHom.ext fun a => Polynomial.coe_C a
  rw [HasseSchmidtMap.coeff_apply, ← Polynomial.coeff_coe, taylor_apply, comp,
    ← coeToPowerSeries.ringHom_apply, hom_eval₂, hc, coeToPowerSeries.ringHom_apply, coe_add,
    coe_X, coe_C, eval, hom_eval₂, RingHom.comp_id, hθy, add_comm PowerSeries.X]
  congr 1
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [hQ]

variable [IsUltrametricDist L] [IsAlgClosed L]

include hyK in
/-- **Positive distance**, the algebraic points. Let `θ` be a Hasse-Schmidt map of `K` that fixes `M ⊆ K`, has `θ(y) = y + t`, and satisfies `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`. Then `|y - α| ≥ Λ` for every `α` algebraic over `M`. The minimal polynomial `P` of `α` has `θ_m(P(y)) = (D_m P)(y)`, so `P(y) ≠ 0`, and Step 5 of Theorem 19.2.6 gives `m > 0` with `|P(y)| ≤ |(D_m P)(y)| |y - α|^m`. -/
theorem le_norm_sub_of_isIsometricAt (hMK : M ≤ K) (θ : HasseSchmidtMap K)
    (hθM : ∀ g : K, (g : L) ∈ M → θ.toRingHom g = PowerSeries.C g)
    (hθy : θ.toRingHom ⟨y, hyK⟩ = PowerSeries.C ⟨y, hyK⟩ + PowerSeries.X) {Λ : ℝ≥0}
    (hΛ : θ.IsIsometricAt (subfieldValuation K) Λ) :
    ∀ α ∈ algebraicClosure M L, (Λ : ℝ) ≤ ‖y - α‖ := by
  intro α hα
  have hint : IsIntegral M α := (mem_algebraicClosure_iff.1 hα).isIntegral
  set Q : K[X] := (minpoly M α).map (Subfield.inclusion hMK)
  have hQ : ∀ i, θ.toRingHom (Q.coeff i) = PowerSeries.C (Q.coeff i) := fun i => by
    rw [coeff_map]
    exact hθM _ ((minpoly M α).coeff i).2
  have hcoef := coeff_eval_of_eq_C_add_X hyK θ hθy hQ
  have hsub : K.subtype.comp (Subfield.inclusion hMK) = algebraMap M L := rfl
  have hQL : Q.map K.subtype = (minpoly M α).map (algebraMap M L) := by
    rw [Polynomial.map_map, hsub]
  have hev : ((Q.eval ⟨y, hyK⟩ : K) : L) = ((minpoly M α).map (algebraMap M L)).eval y := by
    rw [← hQL]
    exact (eval₂_at_apply (p := Q) K.subtype ⟨y, hyK⟩).symm.trans (eval_map _ _).symm
  have htay (m : ℕ) : (((taylor ⟨y, hyK⟩ Q).coeff m : K) : L) =
      (taylor y ((minpoly M α).map (algebraMap M L))).coeff m := by
    have h : (taylor ⟨y, hyK⟩ Q).map K.subtype = taylor y (Q.map K.subtype) := by
      rw [taylor_apply, taylor_apply, Polynomial.map_comp]
      simp
    rw [← hQL, ← h, coeff_map]
    rfl
  have hne : Q.eval ⟨y, hyK⟩ ≠ 0 := fun h0 => by
    have hz : taylor ⟨y, hyK⟩ Q = 0 := Polynomial.ext fun m => by
      rw [← hcoef, h0, map_zero, coeff_zero]
    rw [map_eq_zero_iff _ (taylor_injective _), Polynomial.map_eq_zero] at hz
    exact minpoly.ne_zero hint hz
  have hroot : α ∈ ((minpoly M α).map (algebraMap M L)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)), IsRoot, eval_map, ← aeval_def,
      minpoly.aeval]
  have hPy : ((minpoly M α).map (algebraMap M L)).eval y ≠ 0 := by
    rw [← hev]
    exact fun h => hne (Subtype.ext h)
  obtain ⟨m, hm, hle⟩ := exists_le_valuation_coeff_taylor (v := NormedField.valuation) hroot hPy
  have hθ := hΛ (Q.eval ⟨y, hyK⟩) m
  rw [hcoef, subfieldValuation_apply, subfieldValuation_apply, htay, hev] at hθ
  set A := NormedField.valuation (((minpoly M α).map (algebraMap M L)).eval y)
  set D := NormedField.valuation ((taylor y ((minpoly M α).map (algebraMap M L))).coeff m)
  have hA : 0 < A := (Valuation.pos_iff _).2 hPy
  have hD : 0 < D := by
    by_contra hD
    rw [not_lt, nonpos_iff_eq_zero] at hD
    rw [hD, zero_mul] at hle
    exact hA.ne' (le_antisymm hle zero_le)
  have hpow : Λ ^ m ≤ NormedField.valuation (y - α) ^ m :=
    le_of_mul_le_mul_left (hθ.trans hle) hD
  have h := le_of_pow_le_pow_left₀ hm.ne' zero_le hpow
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm] at h
  exact h

include hyK in
/-- **Positive distance**, the closure. Under the hypotheses of `le_norm_sub_of_isIsometricAt`, `|y - c| ≥ Λ` for every `c` in the closure `C` of the algebraic closure of `M`, since the set of such `c` is closed. -/
theorem le_norm_sub_of_isIsometricAt_of_mem (hMK : M ≤ K) (θ : HasseSchmidtMap K)
    (hθM : ∀ g : K, (g : L) ∈ M → θ.toRingHom g = PowerSeries.C g)
    (hθy : θ.toRingHom ⟨y, hyK⟩ = PowerSeries.C ⟨y, hyK⟩ + PowerSeries.X) {Λ : ℝ≥0}
    (hΛ : θ.IsIsometricAt (subfieldValuation K) Λ) :
    ∀ c ∈ closureAlgClosure M, (Λ : ℝ) ≤ ‖y - c‖ := fun _ hc =>
  closure_minimal (s := ((algebraicClosure M L).toSubfield : Set L))
    (t := {z | (Λ : ℝ) ≤ ‖y - z‖}) (le_norm_sub_of_isIsometricAt hyK hMK θ hθM hθy hΛ)
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm) hc

include hyK in
/-- **Positive distance**, the distance. Under the hypotheses of `le_norm_sub_of_isIsometricAt`, `dist(y, C) ≥ Λ`. -/
theorem le_infDist_of_isIsometricAt (hMK : M ≤ K) (θ : HasseSchmidtMap K)
    (hθM : ∀ g : K, (g : L) ∈ M → θ.toRingHom g = PowerSeries.C g)
    (hθy : θ.toRingHom ⟨y, hyK⟩ = PowerSeries.C ⟨y, hyK⟩ + PowerSeries.X) {Λ : ℝ≥0}
    (hΛ : θ.IsIsometricAt (subfieldValuation K) Λ) :
    (Λ : ℝ) ≤ Metric.infDist y (closureAlgClosure M : Set L) :=
  (Metric.le_infDist ⟨0, zero_mem _⟩).2 fun c hc => by
    rw [dist_eq_norm]
    exact le_norm_sub_of_isIsometricAt_of_mem hyK hMK θ hθM hθy hΛ c hc

end General

section Thick

variable {L : Type*} [NormedField L] {p : ℕ} [Fact p.Prime] [CharP L p] {M K : Subfield L} {y : L}
  (hyK : y ∈ K) {B : Set K} (hB : IsPBasisSet (⊥ : Subfield K) p B)

include hB in
/-- If `M ⊆ K` has a `p`-basis drawn from `B` minus `y` (`hMB`, `hMBB`), then `θ` fixes `M`: two ring maps out of `M` with constant term the inclusion that agree on a `p`-basis are equal. -/
theorem tameTranslation_eq_C_of_isPBasisSet (hMK : M ≤ K) {BM : Set M}
    (hMB : IsPBasisSet (⊥ : Subfield M) p BM)
    (hMBB : ∀ b ∈ BM, (b : L) ≠ y ∧ ∃ b' ∈ B, ((b' : K) : L) = b) (g : K) (hg : (g : L) ∈ M) :
    (tameTranslation (y := y) K hB).toRingHom g = PowerSeries.C g := by
  have h := hMB.ringHom_ext_mvPowerSeries (σ := Unit) (Subfield.inclusion hMK)
    (w₁ := (tameTranslation (y := y) K hB).toRingHom.comp (Subfield.inclusion hMK))
    (w₂ := (PowerSeries.C : K →+* PowerSeries K).comp (Subfield.inclusion hMK))
    (fun g => (tameTranslation (y := y) K hB).constantCoeff_apply' _)
    (fun g => PowerSeries.constantCoeff_C _) fun b => ?_
  · exact RingHom.congr_fun h ⟨g, hg⟩
  obtain ⟨hby, b', hb'B, hb'⟩ := hMBB b b.2
  have hb : Subfield.inclusion hMK (b : M) = b' := Subtype.ext hb'.symm
  have hby' : ((b' : K) : L) ≠ y := by rw [hb']; exact hby
  rw [RingHom.comp_apply, RingHom.comp_apply, hb, tameTranslation_basis K hB ⟨b', hb'B⟩,
    basisValue]
  simp [hby']

variable [IsUltrametricDist L] [IsAlgClosed L]

include hyK hB in
/-- **Positive distance for thick fields**, the bound. If the absolute value of `K` is absolutely thick, `B` is finite and contains `y`, and `M ⊆ K` has a `p`-basis drawn from `B` minus `y` (`hMB`, `hMBB`), then `dist(y, C) ≥ |y| / c₁^2`, where `c₁ ≥ 1` is a constant of near orthogonality of `B`: the translation `θ` along `y` is isometric at `|y| / c₁^2` by Proposition 19.3.3(c). The hypothesis on `M` cannot be weakened to `B \ {y} ⊆ M`: for `M = K^p(B \ {y})` the element `y^p` lies in `M`, so `dist(y, C) = 0`. -/
theorem exists_le_infDist_of_isAbsolutelyThick (hv : IsAbsolutelyThick (subfieldValuation K))
    (hBf : B.Finite) (hyB : (⟨y, hyK⟩ : K) ∈ B) (hMK : M ≤ K) {BM : Set M}
    (hMB : IsPBasisSet (⊥ : Subfield M) p BM)
    (hMBB : ∀ b ∈ BM, (b : L) ≠ y ∧ ∃ b' ∈ B, ((b' : K) : L) = b) :
    ∃ c : ℝ≥0, 1 ≤ c ∧ 0 < ‖y‖ ∧
      ‖y‖ / (c : ℝ) ^ 2 ≤ Metric.infDist y (closureAlgClosure M : Set L) := by
  classical
  set θ := tameTranslation (y := y) K hB
  set S := hBf.toFinset
  have hS : IsAbsolutePBasis p ((↑) : S → K) :=
    (isAbsolutePBasis_iff_isPBasis p S).2
      ((isPBasisSet_coe_iff S).1 (by rwa [Set.Finite.coe_toFinset]))
  obtain ⟨c, hc, hτ⟩ := hS.exists_isNearOrthogonalPBasis hv
  set i₀ : S := ⟨⟨y, hyK⟩, hBf.mem_toFinset.2 hyB⟩
  have hθy : θ.toRingHom ⟨y, hyK⟩ = PowerSeries.C ⟨y, hyK⟩ + PowerSeries.X := by
    rw [tameTranslation_basis K hB ⟨_, hyB⟩, basisValue]
    simp
  have h₀ : θ.toRingHom ((i₀ : K)) = PowerSeries.C (i₀ : K) + PowerSeries.C 1 * PowerSeries.X := by
    rw [map_one, one_mul]
    exact hθy
  have h₁ : ∀ j, j ≠ i₀ → θ.toRingHom (j : K) = PowerSeries.C (j : K) := fun j hj => by
    have hjy : (((j : S) : K) : L) ≠ y := fun h => hj (Subtype.ext (Subtype.ext h))
    rw [tameTranslation_basis K hB ⟨_, hBf.mem_toFinset.1 j.2⟩, basisValue]
    simp [hjy]
  have hy0 : (⟨y, hyK⟩ : K) ≠ 0 := hS.ne_zero i₀
  have hy0' : 0 < ‖y‖ := norm_pos_iff.2 fun h => hy0 (Subtype.ext h)
  have hc0 : (c : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 (zero_lt_one.trans_le hc).ne'
  have hiso : θ.IsIsometricAt (subfieldValuation K) (subfieldValuation K ⟨y, hyK⟩ / c ^ 2) :=
    hτ.isIsometricAt hc h₀ h₁ one_ne_zero (by rw [map_one, mul_one, mul_div_cancel₀ _ hc0])
  refine ⟨c, hc, hy0', ?_⟩
  have h := le_infDist_of_isIsometricAt hyK hMK θ
    (tameTranslation_eq_C_of_isPBasisSet hB hMK hMB hMBB) hθy hiso
  simpa [NormedField.valuation_apply] using h

include hyK hB in
/-- **Question 19.3.4.** Under the hypotheses of `exists_le_infDist_of_isAbsolutelyThick`, the distance from `y` to the closure `C` of the algebraic closure of `M` is positive. -/
theorem infDist_pos_of_isAbsolutelyThick (hv : IsAbsolutelyThick (subfieldValuation K))
    (hBf : B.Finite) (hyB : (⟨y, hyK⟩ : K) ∈ B) (hMK : M ≤ K) {BM : Set M}
    (hMB : IsPBasisSet (⊥ : Subfield M) p BM)
    (hMBB : ∀ b ∈ BM, (b : L) ≠ y ∧ ∃ b' ∈ B, ((b' : K) : L) = b) :
    0 < Metric.infDist y (closureAlgClosure M : Set L) := by
  obtain ⟨c, hc, hy, h⟩ := exists_le_infDist_of_isAbsolutelyThick hyK hB hv hBf hyB hMK hMB hMBB
  exact (div_pos hy (pow_pos (zero_lt_one.trans_le (NNReal.one_le_coe.2 hc)) 2)).trans_le h

variable [CompleteSpace L]

include hyK in
/-- **Theorem 19.2.6** over a thick field. Under the hypotheses of `infDist_pos_of_isAbsolutelyThick`, hypothesis (a) of `tameTranslation_isApproximateAdditiveFlow_of_infDist` holds with `ρ = dist(y, C)`, so under (b) and (c) the map `θ` is an approximate additive flow of radius `dist(y, C)`. -/
theorem tameTranslation_isApproximateAdditiveFlow_of_isAbsolutelyThick
    (hv : IsAbsolutelyThick (subfieldValuation K)) (hBf : B.Finite) (hyB : (⟨y, hyK⟩ : K) ∈ B)
    (hMK : M ≤ K) {BM : Set M} (hMB : IsPBasisSet (⊥ : Subfield M) p BM)
    (hMBB : ∀ b ∈ BM, (b : L) ≠ y ∧ ∃ b' ∈ B, ((b' : K) : L) = b)
    (hb : ∀ c ∈ closureAlgClosure M, Metric.infDist y (closureAlgClosure M : Set L) < ‖y - c‖)
    (hc : K ≤ tameField M y) (hBM : ∀ b ∈ B, (b : L) = y ∨ (b : L) ∈ M) :
    IsApproximateAdditiveFlow p (subfieldValuation K) (tameTranslation (y := y) K hB).toRingHom
      ⟨Metric.infDist y (closureAlgClosure M : Set L), Metric.infDist_nonneg⟩ :=
  tameTranslation_isApproximateAdditiveFlow_of_infDist K hB
    (NNReal.coe_pos.1 (infDist_pos_of_isAbsolutelyThick hyK hB hv hBf hyB hMK hMB hMBB)) rfl hb hc
    hMK hyK hBf hBM

end Thick

end RatFuncTranslation

end Singularity
