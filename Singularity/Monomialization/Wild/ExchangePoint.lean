/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.LocalStructure
import Singularity.Monomialization.Chart.LogDual
import Singularity.Monomialization.OneVariable.Exchange
import Singularity.Monomialization.Wild.NewtonSquare
import Singularity.Monomialization.Wild.SeparatingPoly

/-!
# The exchange point of the inside wild case

The second claim after Statement 16.6.4 of Volume 10 of the handbook, without thickness (item W8 of the plan on issue #1433), the analytic part. Let `C` be a regular local chart of `L ⊆ Ω` with coordinates `z`, and `a ∈ R` an element of its ring. Lemma 13.3.3(c) gives an étale generator `θ ∈ R`, a root of a monic polynomial `G(z; Y)` over `k[z]` with `|G'(θ)| = 1`, such that `R` is the local ring of `k[z, θ]`; so `a = P(z, θ)/Q(z, θ)` with `P, Q` polynomials over `k` and `|Q(z, θ)| = 1`. For `T ∈ Ω` with `|T| ≤ 1`, a power `q` and an index `i`, the *exchange system* in the unknowns `(X_0, X_1)` is

  `G(z with z_i replaced by X_0; X_1) = 0`, `P(z with z_i replaced by X_0, X_1) - T^q Q(…) = 0`.

At `(z_i, θ)` its value has size `σ = |T^q - a|` and its Jacobian determinant is `-G'(θ) (Q ∂_i a + (a - T^q) ∂_i Q)`, of absolute value `ρ = |∂_i a|` when `σ < ρ`, where `∂_i = ∂/∂z_i`. So if `σ < ρ^2` Newton's method (Proposition 14.1.4) gives a zero `(w_0, θ_0)` with `ρ |(w_0, θ_0) - (z_i, θ)| ≤ σ`, the only zero at distance less than `ρ`, and its coordinates are separable algebraic over `F = k(z_j : j ≠ i)(T)` (Proposition 14.1.4, the Jacobian criterion). Since `|∂_i a| ≥ |d_i(a)|` for the log-dual derivation `d_i`, the hypothesis holds when `σ < ω^2` and `|d_i(a)| ≥ ω` (Theorem 16.4.6 and property (3) after Definition 16.6.1).

## Main definitions

* `exchangeSubst`: the substitution `z_i ↦ X_0`, `Y ↦ X_1`, `z_j ↦ c_j` from polynomials in `Option ι` to polynomials in two variables over a ring `R`.
* `exchangePt`: the point `x` with `x_i` and `x_none` replaced by `v_0` and `v_1`.
* `exchangeSystem`: the square system `(G, P - t Q)` after the substitution.
* `exchangeJac`: the Jacobian determinant of the system, as a polynomial expression.
* `polyOption`: a polynomial in `Y` over `k[z]` as a polynomial in the variables `Option ι`.
* `etalePoint`: the point `(z, θ)` of a chart and an étale generator.

## Main results

* `eval₂_exchangeSubst`, `pderiv_exchangeSubst`, `det_exchangeSystem`: the values, the partial derivatives and the Jacobian determinant of the system.
* `derivation_aeval_eq_sum_of_fintype`: the chain rule `D(f(x)) = Σ_s ∂_s f(x) D(x_s)` for a derivation.
* `exists_exchangeSolution`: Newton's method on the system, with the bound, the isolation of the zero, the branch inequality `|θ' - θ_0| ≤ |w' - w_0|` and the separability.
* `IsRegularLocalChart.exists_etale_system`: the étale generator and the polynomials `G`, `P`, `Q` of a chart and an element of its ring.
* `IsRegularLocalChart.absVal_exchangeJac`: the Jacobian determinant at `(z_i, θ)` has absolute value `|∂_i a|`.
* `IsRegularLocalChart.absVal_logDual_le_partialCoord`: `|d_i(a)| ≤ |∂_i a|`.
* `IsRegularLocalChart.exists_exchangePoint`: **the exchange point**.

## Choices

The radius is `ρ = |∂_i a|`, the absolute value of the Jacobian determinant, which is at least `|d_i(a)|`; the book's bound `σ < ω^2` with `|d_i(a)| ≥ ω` gives the hypothesis `σ < ρ^2`. The exchanged field is `insideExchangedField C T i = k(z_j : j ≠ i)(T)` of Definition 16.6.2(b), now for a chart with an étale generator. The system has its coefficients in the ring `{|c| ≤ 1}` of `Ω` for Newton's method and in the exchanged field for the separability; `exchangeSubst` covers both. The relation `T^q = P/Q` at the new point, with `|Q| = 1` there, is the evaluation of `a` at `(w_0, θ_0)`.

## What is not proved

The field part of the claim, a primitive element `c'` of `F(w_0, θ_0)` over `F` that is an isolated simple zero of its minimal polynomial, is in `Wild/ExchangePrimitive.lean`. The evaluation `R_S → Ω` of the book is given here only through the polynomials: `P = T^q Q` and `|Q| = 1` at the new point, where `a = P/Q` at `(z, θ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Monomialization

open Charts

section System

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {A : Type*}

/-- The substitution `X_{some i} ↦ X_0`, `X_none ↦ X_1` and `X_{some j} ↦ c_j` for `j ≠ i`, from polynomials over `k` in the variables `Option ι` to polynomials over `R` in two variables, with `k → R` given by `f₀`. -/
noncomputable def exchangeSubst (i : ι) (f₀ : k →+* R) (c : ι → R) :
    MvPolynomial (Option ι) k →+* MvPolynomial (Fin 2) R :=
  eval₂Hom (C.comp f₀) fun o => o.elim (X 1) fun j => if j = i then X 0 else C (c j)

/-- The point `x` with the coordinates `x_{some i}` and `x_none` replaced by `v_0` and `v_1`. -/
def exchangePt (i : ι) (x : Option ι → A) (v : Fin 2 → A) : Option ι → A :=
  fun o => o.elim (v 1) fun j => if j = i then v 0 else x (some j)

theorem exchangePt_self (i : ι) (x : Option ι → A) :
    exchangePt i x ![x (some i), x none] = x := by
  funext o
  rcases o with _ | j
  · rfl
  · by_cases h : j = i
    · subst h
      simp [exchangePt]
    · simp [exchangePt, h]

variable [CommRing A] [Algebra k A] {i : ι} {f₀ : k →+* R} {c : ι → R}

/-- The value of a substituted polynomial at `v` is the value of the polynomial at the point `x` with `x_i` and `x_none` replaced by `v_0` and `v_1`, when `R → A` sends `c_j` to `x_j` for `j ≠ i`. -/
theorem eval₂_exchangeSubst (e : R →+* A) (he : ∀ r, e (f₀ r) = algebraMap k A r)
    {x : Option ι → A} (hc : ∀ j, j ≠ i → e (c j) = x (some j)) (v : Fin 2 → A)
    (f : MvPolynomial (Option ι) k) :
    eval₂ e v (exchangeSubst i f₀ c f) = aeval (exchangePt i x v) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [exchangeSubst, he]
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, eval₂_mul, hp, map_mul, aeval_X]
    congr 1
    rcases o with _ | j
    · simp [exchangeSubst, exchangePt]
    · by_cases h : j = i
      · simp [exchangeSubst, exchangePt, h]
      · simp [exchangeSubst, exchangePt, h, hc j h]

/-- The partial derivatives of a substituted polynomial: `∂/∂X_0` is `∂/∂X_{some i}` and `∂/∂X_1` is `∂/∂X_none`. -/
theorem pderiv_exchangeSubst (s : Fin 2) (f : MvPolynomial (Option ι) k) :
    pderiv s (exchangeSubst i f₀ c f) = exchangeSubst i f₀ c (pderiv (![some i, none] s) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [exchangeSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    have key : pderiv s (exchangeSubst i f₀ c (X o)) =
        exchangeSubst i f₀ c (pderiv (![some i, none] s) (X o)) := by
      rcases o with _ | j
      · fin_cases s <;> simp [exchangeSubst, pderiv_X]
      · by_cases h : j = i
        · subst h
          fin_cases s <;> simp [exchangeSubst, pderiv_X]
        · fin_cases s <;> simp [exchangeSubst, pderiv_X, h]
    rw [map_mul, pderiv_mul, hp, key, pderiv_mul, map_add, map_mul, map_mul]

/-- The exchange system `(G, P - t Q)` after the substitution `exchangeSubst`. -/
noncomputable def exchangeSystem (i : ι) (f₀ : k →+* R) (c : ι → R) (t : R)
    (G P Q : MvPolynomial (Option ι) k) : Fin 2 → MvPolynomial (Fin 2) R :=
  ![exchangeSubst i f₀ c G, exchangeSubst i f₀ c P - MvPolynomial.C t * exchangeSubst i f₀ c Q]

/-- The Jacobian determinant `∂_i G (∂_Y P - t ∂_Y Q) - ∂_Y G (∂_i P - t ∂_i Q)` of the exchange system at a point `y`. -/
noncomputable def exchangeJac (i : ι) (y : Option ι → A) (t : A) (G P Q : MvPolynomial (Option ι) k) :
    A :=
  aeval y (pderiv (some i) G) * (aeval y (pderiv none P) - t * aeval y (pderiv none Q)) -
    aeval y (pderiv none G) * (aeval y (pderiv (some i) P) - t * aeval y (pderiv (some i) Q))

variable {t : R} {G P Q : MvPolynomial (Option ι) k}

theorem eval₂_exchangeSystem_zero (e : R →+* A) (he : ∀ r, e (f₀ r) = algebraMap k A r)
    {x : Option ι → A} (hc : ∀ j, j ≠ i → e (c j) = x (some j)) (v : Fin 2 → A) :
    eval₂ e v (exchangeSystem i f₀ c t G P Q 0) = aeval (exchangePt i x v) G := by
  simp [exchangeSystem, eval₂_exchangeSubst e he hc]

theorem eval₂_exchangeSystem_one (e : R →+* A) (he : ∀ r, e (f₀ r) = algebraMap k A r)
    {x : Option ι → A} (hc : ∀ j, j ≠ i → e (c j) = x (some j)) (v : Fin 2 → A) :
    eval₂ e v (exchangeSystem i f₀ c t G P Q 1) =
      aeval (exchangePt i x v) P - e t * aeval (exchangePt i x v) Q := by
  simp [exchangeSystem, eval₂_exchangeSubst e he hc]

/-- The Jacobian determinant of the exchange system at `v` is `exchangeJac` at the point `x` with `x_i` and `x_none` replaced by `v`. -/
theorem det_exchangeSystem (e : R →+* A) (he : ∀ r, e (f₀ r) = algebraMap k A r)
    {x : Option ι → A} (hc : ∀ j, j ≠ i → e (c j) = x (some j)) (v : Fin 2 → A) :
    (Matrix.of fun r s => eval₂ e v (pderiv s (exchangeSystem i f₀ c t G P Q r))).det =
      exchangeJac i (exchangePt i x v) (e t) G P Q := by
  rw [Matrix.det_fin_two]
  simp [exchangeSystem, exchangeJac, pderiv_exchangeSubst, eval₂_exchangeSubst e he hc]

end System

section Derivation

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- The chain rule for a derivation `D`: `D(f(x)) = Σ_s (∂f/∂X_s)(x) D(x_s)`. -/
theorem derivation_aeval_eq_sum_of_fintype {σ : Type*} [Fintype σ] (D : Derivation k B B) (x : σ → B)
    (f : MvPolynomial σ k) : D (aeval x f) = ∑ s, aeval x (pderiv s f) * D (x s) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h2 : ∑ s, aeval x (p * pderiv s (X n)) * D (x s) = aeval x p * D (x n) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro s _ hs
        simp [pderiv_X_of_ne (Ne.symm hs)]
      · simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp_rw [pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [Finset.mul_sum, add_comm]
    simp only [map_mul, aeval_X]
    exact congrArg₂ _ (Finset.sum_congr rfl fun s _ => by ring) rfl

/-- The chain rule for a derivation with `D(x_{some j}) = δ_ij`:
`D(f(x)) = ∂_{some i} f(x) + ∂_none f(x) D(x_none)`. -/
theorem derivation_aeval_option {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Derivation k B B)
    (i : ι) {x : Option ι → B} (hx : ∀ j, D (x (some j)) = if j = i then 1 else 0)
    (f : MvPolynomial (Option ι) k) :
    D (aeval x f) = aeval x (pderiv (some i) f) + aeval x (pderiv none f) * D (x none) := by
  rw [derivation_aeval_eq_sum_of_fintype, Fintype.sum_option]
  simp [hx, add_comm]

end Derivation

section PolyOption

variable {k : Type*} [Field k] {ι : Type*} {A : Type*} [CommRing A] [Algebra k A]

/-- A polynomial in `Y` over `k[X_j : j ∈ ι]` as a polynomial over `k` in the variables `Option ι`, with `Y = X_none`. -/
noncomputable def polyOption (p : Polynomial (MvPolynomial ι k)) : MvPolynomial (Option ι) k :=
  p.eval₂ (rename (R := k) some).toRingHom (X none)

theorem aeval_polyOption (y : Option ι → A) (p : Polynomial (MvPolynomial ι k)) :
    aeval y (polyOption p) = (p.map (aeval (y ∘ some)).toRingHom).eval (y none) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [polyOption] at hp hq ⊢
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n r => simp [polyOption, aeval_rename]

theorem pderiv_none_polyOption (p : Polynomial (MvPolynomial ι k)) :
    pderiv none (polyOption p) = polyOption (Polynomial.derivative p) := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [polyOption] at hp hq ⊢
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n r =>
    have h0 : pderiv none (rename some r) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => by simpa using vars_rename some r h
    simp [polyOption, h0, Polynomial.derivative_monomial]
    ring

end PolyOption

section Newton

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {ι : Type*} [DecidableEq ι]

/-- **Newton's method on the exchange system.** Let `x ∈ Ω^{Option ι}` with `|x| ≤ 1`, `t ∈ Ω` with `|t| ≤ 1`, and `G, P, Q` polynomials over `k` with `G(x) = 0`, `|∂_Y G(x)| = 1`, `|P(x) - t Q(x)| < ρ^2` and Jacobian determinant `|exchangeJac(x)| = ρ`. Then the system `G = 0`, `P = t Q` in `(x_i, x_none)` has a zero `u = (w_0, θ_0)` with `ρ |u - (x_i, x_none)| ≤ |P(x) - t Q(x)|`. Every other zero is at distance at least `ρ` from `u`, every zero `v` of `G` with `|v - u| < 1` has `|v_1 - θ_0| ≤ |v_0 - w_0|`, every polynomial over `k` changes by less than `ρ` from `x` to `u`, and the coordinates of `u` are separable over every subfield `F` containing `t` and the `x_j`, `j ≠ i`. -/
theorem exists_exchangeSolution {x : Option ι → HahnSeries ℝ κ} (hx : ∀ o, absVal (x o) ≤ 1)
    (i : ι) {t : HahnSeries ℝ κ} (ht : absVal t ≤ 1) {G P Q : MvPolynomial (Option ι) k}
    {ρ : ℝ≥0} (hG : aeval x G = 0) (hGY : absVal (aeval x (pderiv none G)) = 1)
    (hJ : absVal (exchangeJac i x t G P Q) = ρ)
    (hσ : absVal (aeval x P - t * aeval x Q) < ρ ^ 2)
    (F : IntermediateField k (HahnSeries ℝ κ)) (htF : t ∈ F)
    (hxF : ∀ j, j ≠ i → x (some j) ∈ F) :
    ∃ w₀ θ₀ : HahnSeries ℝ κ,
      aeval (exchangePt i x ![w₀, θ₀]) G = 0 ∧
      aeval (exchangePt i x ![w₀, θ₀]) P = t * aeval (exchangePt i x ![w₀, θ₀]) Q ∧
      ρ * vecAbs (![w₀, θ₀] - ![x (some i), x none]) ≤ absVal (aeval x P - t * aeval x Q) ∧
      (∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i x v) G = 0 →
        aeval (exchangePt i x v) P = t * aeval (exchangePt i x v) Q → v ≠ ![w₀, θ₀] →
          ρ ≤ vecAbs (v - ![w₀, θ₀])) ∧
      (∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i x v) G = 0 →
        vecAbs (v - ![w₀, θ₀]) < 1 → absVal (v 1 - θ₀) ≤ absVal (v 0 - w₀)) ∧
      (∀ f : MvPolynomial (Option ι) k,
        absVal (aeval (exchangePt i x ![w₀, θ₀]) f - aeval x f) < ρ) ∧
      IsSeparable F w₀ ∧ IsSeparable F θ₀ := by
  -- the system over `{|c| ≤ 1}`
  let cI : ι → (absVal (κ := κ)).integer := fun j =>
    ⟨x (some j), (Valuation.mem_integer_iff _ _).2 (hx (some j))⟩
  let tI : (absVal (κ := κ)).integer := ⟨t, (Valuation.mem_integer_iff _ _).2 ht⟩
  set S := exchangeSystem i toInteger cI tI G P Q with hS
  have he : ∀ r, (absVal (κ := κ)).integer.subtype (toInteger r) =
      algebraMap k (HahnSeries ℝ κ) r := fun _ => rfl
  have hc : ∀ j, j ≠ i → (absVal (κ := κ)).integer.subtype (cI j) = x (some j) :=
    fun _ _ => rfl
  have hev : ∀ v, evalVec S v = ![aeval (exchangePt i x v) G,
      aeval (exchangePt i x v) P - t * aeval (exchangePt i x v) Q] := by
    intro v
    funext r
    fin_cases r
    · exact eval₂_exchangeSystem_zero _ he hc v
    · exact eval₂_exchangeSystem_one _ he hc v
  have hjac : ∀ v, (jacAt S v).det = exchangeJac i (exchangePt i x v) t G P Q :=
    fun v => det_exchangeSystem _ he hc v
  have hzero : ∀ v, evalVec S v = 0 ↔ aeval (exchangePt i x v) G = 0 ∧
      aeval (exchangePt i x v) P = t * aeval (exchangePt i x v) Q := by
    intro v
    rw [hev]
    constructor
    · intro h
      exact ⟨congrFun h 0, sub_eq_zero.1 (congrFun h 1)⟩
    · rintro ⟨h0, h1⟩
      funext r
      fin_cases r
      · exact h0
      · exact sub_eq_zero.2 h1
  set a : Fin 2 → HahnSeries ℝ κ := ![x (some i), x none] with ha
  have hxa : exchangePt i x a = x := exchangePt_self i x
  have ha1 : vecAbs a ≤ 1 := vecAbs_le_iff.2 fun r => by
    fin_cases r
    exacts [hx _, hx _]
  have hJa : absVal (jacAt S a).det = ρ := by rw [hjac, hxa, hJ]
  have hSa : vecAbs (evalVec S a) ≤ absVal (aeval x P - t * aeval x Q) := by
    rw [hev, hxa]
    refine vecAbs_le_iff.2 fun r => ?_
    fin_cases r
    · simp [hG]
    · simp
  have hρ0 : 0 < ρ := by
    by_contra h
    rw [not_lt, nonpos_iff_eq_zero] at h
    exact absurd hσ (by rw [h]; simp)
  have hρ1 : ρ ≤ 1 := by
    rw [← hJa]
    exact absVal_det_le_one (absVal_jacAt_le_one (G := S) ha1)
  obtain ⟨θv, hθv, hb⟩ := exists_newton ha1 ((hSa.trans_lt hσ).trans_eq (by rw [hJa]))
  have hθa : vecAbs (θv - a) < ρ := by
    rw [hJa] at hb
    refine lt_of_mul_lt_mul_left ((hb.trans hSa).trans_lt (hσ.trans_eq (sq ρ))) zero_le
  have hθ1 : vecAbs θv ≤ 1 := (vecAbs_le_max_sub θv a).trans (max_le (hθa.le.trans hρ1) ha1)
  have heta : ![θv 0, θv 1] = θv := by
    funext r
    fin_cases r <;> rfl
  have hθ := (hzero θv).1 hθv
  -- separability over `F`, by the Jacobian criterion
  have hsep : ∀ r, IsSeparable F (θv r) := by
    let cF : ι → F := fun j => if h : j = i then 0 else ⟨x (some j), hxF j h⟩
    have heF : ∀ r, algebraMap F (HahnSeries ℝ κ) (algebraMap k F r) =
        algebraMap k (HahnSeries ℝ κ) r := fun r => (IsScalarTower.algebraMap_apply k F _ r).symm
    have hcF : ∀ j, j ≠ i → algebraMap F (HahnSeries ℝ κ) (cF j) = x (some j) := by
      intro j hj
      simp [cF, hj]
    have htF' : algebraMap F (HahnSeries ℝ κ) ⟨t, htF⟩ = t := rfl
    refine isSeparable_of_det_ne_zero
      (P := exchangeSystem i (algebraMap k F) cF ⟨t, htF⟩ G P Q) (fun r => ?_) ?_
    · rw [aeval_def]
      fin_cases r
      · exact (eval₂_exchangeSystem_zero _ heF hcF θv).trans hθ.1
      · exact (eval₂_exchangeSystem_one _ heF hcF θv).trans (by rw [htF', hθ.2, sub_self])
    · simp_rw [aeval_def]
      rw [det_exchangeSystem _ heF hcF, htF', ← hjac, ← absVal.ne_zero_iff,
        absVal_det_jacAt_eq_of_lt ha1 (by rw [hJa]; exact hθa), hJa]
      exact hρ0.ne'
  refine ⟨θv 0, θv 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heta]
    exact hθ.1
  · rw [heta]
    exact hθ.2
  · rw [heta, ← hJa]
    exact hb.trans hSa
  · intro v hv0 hv1 hne
    rw [heta] at hne ⊢
    by_contra hlt
    rw [not_le] at hlt
    have hva : vecAbs (v - a) < absVal (jacAt S a).det := by
      rw [hJa]
      refine (vecAbs_sub_le (v := θv)).trans_lt (max_lt hlt hθa)
    exact hne (newton_unique ha1 ((hzero v).2 ⟨hv0, hv1⟩) hθv hva (by rw [hJa]; exact hθa))
  · intro v hv0 hv
    rw [heta] at hv
    -- Taylor's formula for the first equation at `θv`
    have hh1 : vecAbs (v - θv) ≤ 1 := hv.le
    have hT := absVal_taylor_le hθ1 hh1 (S 0)
    have hS0 : ∀ u, evalInt u (S 0) = aeval (exchangePt i x u) G := fun u => congrFun (hev u) 0
    rw [add_sub_cancel, hS0, hS0, hv0, hθ.1, sub_zero, zero_sub, Fin.sum_univ_two] at hT
    -- `|∂_Y G| = 1` at `θv`
    have hY : absVal (evalInt θv (pderiv 1 (S 0))) = 1 := by
      have hd := absVal_evalInt_sub_le ha1 (hθa.le.trans hρ1) (pderiv 1 (S 0))
      rw [add_sub_cancel] at hd
      have hYa : evalInt a (pderiv 1 (S 0)) = aeval x (pderiv none G) := by
        have h := eval₂_exchangeSubst (f₀ := toInteger) _ he hc a (pderiv none G)
        rw [hxa] at h
        rw [← h]
        change eval₂ _ a (pderiv 1 (exchangeSubst i toInteger cI G)) = _
        rw [pderiv_exchangeSubst]
        rfl
      have hYa1 : absVal (evalInt a (pderiv 1 (S 0))) = 1 := by rw [hYa, hGY]
      rw [← hYa1]
      exact absVal.map_eq_of_sub_lt (hd.trans_lt (hθa.trans_le (hρ1.trans hYa1.ge)))
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < absVal ((v - θv) 1) := zero_le.trans_lt (by simpa using hlt)
    have hmax : vecAbs (v - θv) ≤ absVal ((v - θv) 1) :=
      (vecAbs_le_max_fin_two _).trans (max_le (by simpa using hlt.le) le_rfl)
    have hlt1 : absVal ((v - θv) 1) < 1 := (absVal_le_vecAbs _ 1).trans_lt hv
    have h0 : absVal (evalInt θv (pderiv 0 (S 0)) * (v - θv) 0) < absVal ((v - θv) 1) := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' (absVal_evalInt_le_one hθ1 _)).trans_lt (by simpa using hlt)
    have hsum : absVal (evalInt θv (pderiv 0 (S 0)) * (v - θv) 0 +
        evalInt θv (pderiv 1 (S 0)) * (v - θv) 1) = absVal ((v - θv) 1) := by
      rw [add_comm, absVal.map_add_eq_of_lt_left (h0.trans_eq (by rw [map_mul, hY, one_mul])),
        map_mul, hY, one_mul]
    rw [absVal.map_neg, hsum] at hT
    have := hT.trans (pow_le_pow_left₀ zero_le hmax 2)
    rw [sq] at this
    exact absurd this (not_le.2 (mul_lt_of_lt_one_right hpos hlt1))
  · intro f
    have hE : ∀ u, evalInt u (exchangeSubst i toInteger cI f) = aeval (exchangePt i x u) f :=
      fun u => eval₂_exchangeSubst _ he hc u f
    have h := absVal_evalInt_sub_le ha1 (hθa.le.trans hρ1) (exchangeSubst i toInteger cI f)
    rw [add_sub_cancel, hE, hE, hxa] at h
    rw [heta]
    exact h.trans_lt hθa
  · exact hsep 0
  · exact hsep 1

end Newton

section Chart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- The point `(z, θ)` of a chart and an element `θ`, with `θ` at the index `none`. -/
def etalePoint (C : Chart k κ) (θ : HahnSeries ℝ κ) : Option C.Idx → HahnSeries ℝ κ :=
  fun o => o.elim θ C.coord

/-- `|d_i(f)| ≤ |∂_i f|`, since `d_i = ν_i ∂_i` and `|ν_i| ≤ 1`. -/
theorem IsRegularLocalChart.absVal_logDual_le_partialCoord [DecidableEq C.Idx]
    (hC : IsRegularLocalChart L C) (j : C.Idx) (f : L) :
    absVal (IsRegularLocalChart.logDual hC j f : HahnSeries ℝ κ) ≤
      absVal (IsRegularLocalChart.partialCoord hC j f : HahnSeries ℝ κ) := by
  rw [IsRegularLocalChart.logDual_apply, IntermediateField.coe_mul, map_mul]
  exact mul_le_of_le_one_left' (hC.model.absVal_le_one
    (IsRegularLocalChart.normalizer_mem_ring hC j))

/-- **Lemma 13.3.3(c) as polynomials.** For a regular local chart and `a ∈ R` there are `θ ∈ R`
and polynomials `G, P, Q` over `k` in the variables `Option C.Idx` with `G(z, θ) = 0`,
`|∂_Y G(z, θ)| = 1`, `|Q(z, θ)| = 1` and `P(z, θ) = a Q(z, θ)`, and every polynomial takes a value
in `R` at `(z, θ)`. Here `G = polyOption g` is a monic polynomial in `Y` over `k[z]` with root `θ`,
and `R` is the local ring of `k[z, θ]`. -/
theorem IsRegularLocalChart.exists_etale_system (hC : IsRegularLocalChart L C)
    {a : HahnSeries ℝ κ} (ha : a ∈ C.ring) :
    ∃ θ ∈ C.ring, ∃ G P Q : MvPolynomial (Option C.Idx) k,
      aeval (etalePoint C θ) G = 0 ∧ absVal (aeval (etalePoint C θ) (pderiv none G)) = 1 ∧
      absVal (aeval (etalePoint C θ) Q) = 1 ∧
      aeval (etalePoint C θ) P = a * aeval (etalePoint C θ) Q ∧
      (∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring) ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      ∃ g : Polynomial (MvPolynomial C.Idx k), G = polyOption g ∧ (g.map (aeval C.coord).toRingHom).Monic := by
  obtain ⟨θ, hθ, fθ, hfm, hf0, hf1, hR⟩ := IsRegularLocalChart.exists_monic_root hC
  -- the coefficients of `fθ` are polynomials in `z`
  let φ : MvPolynomial C.Idx k →ₐ[k] Algebra.adjoin k (Set.range C.coord) :=
    MvPolynomial.aeval (R := k) fun m => (⟨C.coord m, Algebra.subset_adjoin ⟨m, rfl⟩⟩ :
      Algebra.adjoin k (Set.range C.coord))
  have hφ' : (Algebra.adjoin k (Set.range C.coord)).val.comp φ = aeval C.coord :=
    MvPolynomial.algHom_ext fun m => by simp [φ]
  have hφ : ∀ p, (φ p : HahnSeries ℝ κ) = aeval C.coord p := fun p => DFunLike.congr_fun hφ' p
  have hsurj : Function.Surjective φ := by
    rintro ⟨s, hs⟩
    have hs' : s ∈ (aeval (R := k) C.coord).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval k C.coord]
      exact hs
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hs'
    exact ⟨p, Subtype.ext (hφ p)⟩
  obtain ⟨g, hg⟩ := Polynomial.map_surjective φ.toRingHom hsurj fθ
  have hmap : fθ.map (algebraMap (Algebra.adjoin k (Set.range C.coord)) (HahnSeries ℝ κ)) =
      g.map (aeval C.coord).toRingHom := by
    rw [← hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext hφ
  have hxs : etalePoint C θ ∘ some = C.coord := rfl
  have hxn : etalePoint C θ none = θ := rfl
  -- `R` is the local ring of `k[z, θ]`
  have hA : Algebra.adjoin k (insert θ (Set.range C.coord)) = (aeval (etalePoint C θ)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval k (etalePoint C θ)]
    exact congrArg (Algebra.adjoin k) (Option.range_elim θ C.coord).symm
  have hmem : ∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring := by
    intro f
    rw [hR, hA]
    exact mem_localRing_of_mem (AlgHom.mem_range_self _ f)
  rw [hR, mem_localRing, hA] at ha
  obtain ⟨p, hp, s, hs, hQ, rfl⟩ := ha
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hp
  obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hs
  have hQ0 : aeval (etalePoint C θ) Q ≠ 0 := fun h => by simp [h] at hQ
  refine ⟨θ, hθ, polyOption g, P, Q, ?_, ?_, hQ, (div_mul_cancel₀ _ hQ0).symm, hmem, hR, g, rfl,
    hmap ▸ hfm.map _⟩
  · rw [aeval_polyOption, hxs, hxn, ← hmap, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hf0
  · rw [pderiv_none_polyOption, aeval_polyOption, hxs, hxn, ← Polynomial.derivative_map, ← hmap,
      Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hf1

/-- **The Jacobian determinant of the exchange system.** At `(z, θ)` with `G(z, θ) = 0`,
`|∂_Y G| = 1`, `|Q| = 1` and `P = a Q`, the determinant is
`-∂_Y G (Q ∂_i a + (a - t) ∂_i Q)`, so it has absolute value `|∂_i a|` when `|t - a| < |∂_i a|`. -/
theorem IsRegularLocalChart.absVal_exchangeJac [DecidableEq C.Idx] (hC : IsRegularLocalChart L C)
    {θ : HahnSeries ℝ κ} (hθ : θ ∈ C.ring) {G P Q : MvPolynomial (Option C.Idx) k}
    (hG : aeval (etalePoint C θ) G = 0)
    (hGY : absVal (aeval (etalePoint C θ) (pderiv none G)) = 1)
    (hQ : absVal (aeval (etalePoint C θ) Q) = 1)
    (hmem : ∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring) {a : L}
    (hPQ : aeval (etalePoint C θ) P = a * aeval (etalePoint C θ) Q) (i : C.Idx)
    {t : HahnSeries ℝ κ}
    (ht : absVal (t - (a : HahnSeries ℝ κ)) < absVal (IsRegularLocalChart.partialCoord hC i a : HahnSeries ℝ κ)) :
    absVal (exchangeJac i (etalePoint C θ) t G P Q) =
      absVal (IsRegularLocalChart.partialCoord hC i a : HahnSeries ℝ κ) := by
  set x := etalePoint C θ with hx
  set D := IsRegularLocalChart.partialCoord hC i
  -- the computation in `L`
  let xL : Option C.Idx → L :=
    fun o => o.elim ⟨θ, hC.model.localRing_subset hθ⟩ (IsRegularLocalChart.coordIn hC)
  have hval : L.val.comp (aeval xL) = aeval x :=
    MvPolynomial.algHom_ext fun o => by
      cases o <;> simp [xL, hx, etalePoint, IsRegularLocalChart.coe_coordIn]
  have hco : ∀ f, ((aeval xL f : L) : HahnSeries ℝ κ) = aeval x f :=
    fun f => DFunLike.congr_fun hval f
  have hD : ∀ j, D (xL (some j)) = if j = i then 1 else 0 :=
    fun j => IsRegularLocalChart.partialCoord_coordIn hC j i
  have hGL : aeval xL G = 0 := Subtype.ext (by rw [hco, hG]; rfl)
  have hPL : aeval xL P = a * aeval xL Q :=
    Subtype.ext (by rw [hco, IntermediateField.coe_mul, hco, hPQ])
  have h1 := derivation_aeval_option D i hD G
  rw [hGL, map_zero] at h1
  have h2 := derivation_aeval_option D i hD P
  rw [hPL, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have h3 := derivation_aeval_option D i hD Q
  have hA : aeval xL (pderiv (some i) G) * aeval xL (pderiv none P) -
      aeval xL (pderiv none G) * aeval xL (pderiv (some i) P) =
      -aeval xL (pderiv none G) * (aeval xL Q * D a + a * D (aeval xL Q)) := by
    linear_combination -aeval xL (pderiv none P) * h1 + aeval xL (pderiv none G) * h2
  have hB : aeval xL (pderiv (some i) G) * aeval xL (pderiv none Q) -
      aeval xL (pderiv none G) * aeval xL (pderiv (some i) Q) =
      -aeval xL (pderiv none G) * D (aeval xL Q) := by
    linear_combination -aeval xL (pderiv none Q) * h1 + aeval xL (pderiv none G) * h3
  have hA' := congrArg (fun y : L => (y : HahnSeries ℝ κ)) hA
  have hB' := congrArg (fun y : L => (y : HahnSeries ℝ κ)) hB
  simp only [IntermediateField.coe_mul, AddSubgroupClass.coe_sub, IntermediateField.coe_neg,
    IntermediateField.coe_add, hco] at hA' hB'
  have hJ : exchangeJac i x t G P Q = -aeval x (pderiv none G) *
      (aeval x Q * (D a : HahnSeries ℝ κ) + ((a : HahnSeries ℝ κ) - t) *
        (D (aeval xL Q) : HahnSeries ℝ κ)) := by
    unfold exchangeJac
    linear_combination hA' - t * hB'
  -- the absolute values
  have hDQ : absVal (D (aeval xL Q) : HahnSeries ℝ κ) ≤ 1 :=
    hC.model.absVal_le_one (IsRegularLocalChart.partialCoord_mem hC i (by rw [hco]; exact hmem Q))
  have hsmall : absVal (((a : HahnSeries ℝ κ) - t) * (D (aeval xL Q) : HahnSeries ℝ κ)) <
      absVal (aeval x Q * (D a : HahnSeries ℝ κ)) := by
    rw [map_mul, map_mul, hQ, one_mul, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right' hDQ).trans_lt ht
  rw [hJ, map_mul, Valuation.map_neg, hGY, one_mul, Valuation.map_add_eq_of_lt_left _ hsmall,
    map_mul, hQ, one_mul]

/-- **The exchange point** (Section 16.6 of Volume 10 of the handbook, the second claim after
Statement 16.6.4, without thickness). Let `C` be a regular local chart of `L`, `a ∈ R`, `i` an
index with `|d_i(a)| ≥ ω`, and `T ∈ Ω` with `|T| ≤ 1` and `σ = |T^q - a| < ω^2`. There are an
étale generator `θ ∈ R` with polynomials `G, P, Q` as in `exists_etale_system`, and a zero
`(w_0, θ_0)` of the exchange system `G(z with z_i ↦ w_0; θ_0) = 0`, `P(…) = T^q Q(…)`, with
`|Q(…)| = 1`, `ω |(w_0, θ_0) - (z_i, θ)| ≤ σ` (so `|w_0 - z_i| < ω` and `|θ_0 - θ| < ω`), the only
zero at distance less than `ω`, with the branch inequality, and with `w_0` and `θ_0` separable
over the exchanged field `k(z_j : j ≠ i)(T)`. -/
theorem IsRegularLocalChart.exists_exchangePoint [DecidableEq C.Idx]
    (hC : IsRegularLocalChart L C) {a : L} (ha : (a : HahnSeries ℝ κ) ∈ C.ring) (i : C.Idx)
    {ω : ℝ≥0} (hω : ω ≤ absVal (IsRegularLocalChart.logDual hC i a : HahnSeries ℝ κ))
    {T : HahnSeries ℝ κ} (hT : absVal T ≤ 1) (q : ℕ) (hσ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ω ^ 2) :
    ∃ θ ∈ C.ring, ∃ G P Q : MvPolynomial (Option C.Idx) k,
      aeval (etalePoint C θ) G = 0 ∧ absVal (aeval (etalePoint C θ) (pderiv none G)) = 1 ∧
      absVal (aeval (etalePoint C θ) Q) = 1 ∧
      aeval (etalePoint C θ) P = a * aeval (etalePoint C θ) Q ∧
      (∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring) ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      (∃ g : Polynomial (MvPolynomial C.Idx k), G = polyOption g ∧
        (g.map (aeval C.coord).toRingHom).Monic) ∧
      ∃ w₀ θ₀ : HahnSeries ℝ κ,
        aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0 ∧
        aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
          T ^ q * aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q ∧
        absVal (aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q) = 1 ∧
        ω * vecAbs (![w₀, θ₀] - ![C.coord i, θ]) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ)) ∧
        absVal (w₀ - C.coord i) < ω ∧ absVal (θ₀ - θ) < ω ∧
        (∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i (etalePoint C θ) v) G = 0 →
          aeval (exchangePt i (etalePoint C θ) v) P =
            T ^ q * aeval (exchangePt i (etalePoint C θ) v) Q →
          v ≠ ![w₀, θ₀] → ω ≤ vecAbs (v - ![w₀, θ₀])) ∧
        (∀ v : Fin 2 → HahnSeries ℝ κ, aeval (exchangePt i (etalePoint C θ) v) G = 0 →
          vecAbs (v - ![w₀, θ₀]) < 1 → absVal (v 1 - θ₀) ≤ absVal (v 0 - w₀)) ∧
        IsSeparable (insideExchangedField C T i) w₀ ∧
        IsSeparable (insideExchangedField C T i) θ₀ := by
  obtain ⟨θ, hθ, G, P, Q, hG, hGY, hQ, hPQ, hmem, hring, hg⟩ :=
    IsRegularLocalChart.exists_etale_system hC ha
  set ρ := absVal (IsRegularLocalChart.partialCoord hC i a : HahnSeries ℝ κ) with hρ
  have hωρ : ω ≤ ρ := hω.trans (IsRegularLocalChart.absVal_logDual_le_partialCoord hC i a)
  have hρ1 : ρ ≤ 1 :=
    hC.model.absVal_le_one (IsRegularLocalChart.partialCoord_mem hC i ha)
  have hσρ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ρ ^ 2 := hσ.trans_le (pow_le_pow_left₀ zero_le hωρ 2)
  have hσ1 : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ρ := hσρ.trans_le (by rw [sq]; exact mul_le_of_le_one_left' hρ1)
  have hx : ∀ o, absVal (etalePoint C θ o) ≤ 1 := fun o => hC.model.absVal_le_one (by
    rcases o with _ | j
    exacts [hθ, IsRegularLocalChart.coord_mem hC j])
  have hJ := IsRegularLocalChart.absVal_exchangeJac hC hθ hG hGY hQ hmem hPQ i hσ1
  have hPx : absVal (aeval (etalePoint C θ) P - T ^ q * aeval (etalePoint C θ) Q) =
      absVal (T ^ q - (a : HahnSeries ℝ κ)) := by
    rw [hPQ, ← sub_mul, map_mul, hQ, mul_one, Valuation.map_sub_swap]
  have hTq : absVal (T ^ q) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le hT
  obtain ⟨w₀, θ₀, h0, h1, hb, hiso, hbr, hmv, hs0, hs1⟩ :=
    exists_exchangeSolution hx i hTq hG hGY hJ (by rw [hPx]; exact hσρ)
      (insideExchangedField C T i) (pow_mem (mem_insideExchangedField_self i) q)
      (fun j hj => coord_mem_insideExchangedField hj)
  have hb' : ω * vecAbs (![w₀, θ₀] - ![C.coord i, θ]) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ)) :=
    (mul_le_mul_of_nonneg_right hωρ zero_le).trans (hb.trans_eq hPx)
  have hv : vecAbs (![w₀, θ₀] - ![C.coord i, θ]) < ω :=
    lt_of_mul_lt_mul_left (hb'.trans_lt (hσ.trans_eq (sq ω))) zero_le
  refine ⟨θ, hθ, G, P, Q, hG, hGY, hQ, hPQ, hmem, hring, hg, w₀, θ₀, h0, h1, ?_, hb', ?_, ?_,
    fun v hv0 hv1 hne => hωρ.trans (hiso v hv0 hv1 hne), hbr, hs0, hs1⟩
  · rw [← hQ]
    exact Valuation.map_eq_of_sub_lt _ ((hmv Q).trans_le (hρ1.trans hQ.ge))
  · simpa using (absVal_le_vecAbs (![w₀, θ₀] - ![C.coord i, θ]) 0).trans_lt hv
  · simpa using (absVal_le_vecAbs (![w₀, θ₀] - ![C.coord i, θ]) 1).trans_lt hv

end Chart

end Singularity.Monomialization
