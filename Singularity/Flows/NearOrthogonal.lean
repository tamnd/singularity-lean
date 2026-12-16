/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Expand
import Singularity.Flows.OrthogonalPBasis
import Singularity.Flows.Radius
import Singularity.Flows.Taylor

/-!
# Taylor bounds along a near-orthogonal `p`-basis

This file proves Proposition 19.3.3 of Volume 10 of the handbook. Let `K` be a field of characteristic `p` with a rank one absolute value `v`, and let `c ≥ 1`. A finite `p`-basis `τ` of `K` is `c`-near-orthogonal if every component `a_I^p τ^I` of every `g = ∑_I a_I^p τ^I` has `|a_I^p τ^I| ≤ c |g|`. It is orthogonal (`Singularity.IsOrthogonalPBasis`) exactly when this holds with `c = 1`.

## Main definitions

* `Singularity.IsNearOrthogonalPBasis p v c τ`: `τ` is a finite `p`-basis of `K` and it is `c`-near-orthogonal for `v`.

## Main results

* `Singularity.isNearOrthogonalPBasis_one_iff`: a `p`-basis is `1`-near-orthogonal if and only if it is orthogonal.
* `Singularity.IsAbsolutePBasis.isRingPBasis`: a finite `p`-basis of the field `K` is a `p`-basis of the ring `K`, so it has a Taylor map `T_τ`, whose coefficients are the Hasse derivatives `D^{(I)}`.
* `Singularity.valuation_coeff_mul_prod_pow_le`: the bound of Proposition 19.3.3(a) for any ring map `φ : K → K[[X_s : s ∈ σ]]` with constant term the identity and weights `w_s` such that `|φ(τ_i)_J w^J| ≤ |τ_i|` for all `i` and `J`.
* `Singularity.IsNearOrthogonalPBasis.taylor_bound`: Proposition 19.3.3(a), `|D^{(I)} g| |τ|^I ≤ c^{2|I| - 1} |g|` for `I ≠ 0`.
* `Singularity.IsNearOrthogonalPBasis.isIsometricAt` and `Singularity.IsNearOrthogonalPBasis.le_radius`: Proposition 19.3.3(c), lower bound. The translation `θ_{b, λ}` along `b = τ_i` with step `λ ≠ 0` has radius at least `|b| / (c^2 |λ|)`.
* `Singularity.HasseSchmidtMap.radius_le_of_translation`: Proposition 19.3.3(c), upper bound. A Hasse-Schmidt map with `θ(b) = b + λ t` has radius at most `|b| / |λ|`.
* `Singularity.IsNearOrthogonalPBasis.isApproximateAdditiveFlow_iff`: Proposition 19.3.3(c), last claim. If `θ_{b, λ}(λ) = λ`, then `θ_{b, λ}` is an approximate additive flow of radius `Λ` if and only if `r(θ_{b, λ}) = Λ`, no pair `(g, m)` attains `σ(θ_{b, λ})`, and (F4) holds at `Λ`.
* `Singularity.IsAbsolutePBasis.exists_isNearOrthogonalPBasis`: Proposition 19.3.3(b). If `v` is thick, every finite `p`-basis is `c`-near-orthogonal for some `c ≥ 1`.

## Proof

The book's, written for a ring map `φ : K → K[[X_s : s ∈ σ]]` with constant term the identity and a weight `w : σ → K`. The Taylor map with `w = τ` gives (a), and the translation `θ_{b, λ}`, one variable with weight `b / λ`, gives (c) without identifying its coefficients with Hasse derivatives. Write `g = ∑_R a_R^p τ^R`, so `φ(g) = ∑_R φ(a_R)^p φ(τ)^R`. The weighted bound `|F_J w^J| ≤ a` for all `J` is multiplicative, so `|φ(τ^R)_J w^J| ≤ |τ^R|`. The coefficient of `X^{pJ}` in `φ(a_R)^p` is `(φ(a_R)_J)^p`, and the others vanish (`MvPowerSeries.map_frobenius_expand`). For `J ≠ 0` the induction hypothesis at `J`, with `p|J| ≤ |I|`, bounds `|φ(a_R)_J w^J|^p` by `c^{p(2|J| - 1)} |a_R|^p ≤ c^{2|I| - 2} |a_R|^p`, and `|a_R^p τ^R| ≤ c |g|`. So each term of the coefficient of `X^I` in `φ(a_R)^p φ(τ^R)` is at most `c^{2|I| - 1} |g|`. This bounds the terms of the product directly instead of writing out the coefficient formula (19.3.4) of the book.

For the last claim of (c), `θ_{b, λ}` is iterative when `θ_{b, λ}(λ) = λ` by Corollary 18.2.6(b), `Singularity.HasseSchmidtMap.isIterative_of_isRingPBasis`, so (F2) holds with `c₀ = 0`, and its values on `τ` are polynomials, which is (F5). Lemma 18.3.5, `Singularity.HasseSchmidtMap.isApproxFlow_radius_iff`, turns (F1) and (F3) into the conditions on the radius, and the lower bound of (c) makes the radius positive.

Part (b) is the implication (i) ⇒ (iii) of Proposition 18.4.4, `Singularity.Monomialization.isAbsolutelyThick_tfae` with `Singularity.Monomialization.exists_repr_le_iff`, for the set of the members of `τ`. It is a `p`-basis over the prime field, since the members of a `p`-basis are distinct (`Singularity.IsAbsolutePBasis.injective`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries Singularity.Algebra

namespace Singularity

section Definition

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (v : Valuation K ℝ≥0) {σ : Type*} [Fintype σ]
  [DecidableEq σ]

/-- **`c`-near-orthogonal `p`-bases**, Section 19.3. The finite family `τ` is a `p`-basis of `K`, and every component of every element is at most `c` times the element: `|a_α^p τ^α| ≤ c |∑_β a_β^p τ^β|` for all coefficients `a_β`, `β ∈ {0, ..., p - 1}^σ`. -/
def IsNearOrthogonalPBasis (c : ℝ≥0) (τ : σ → K) : Prop :=
  IsAbsolutePBasis p τ ∧ ∀ (a : (σ → Fin p) → K) (α : σ → Fin p),
    v (a α ^ p * ∏ i, τ i ^ (α i : ℕ)) ≤ c * v (∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ))

variable {p v}

/-- A `p`-basis is `1`-near-orthogonal if and only if it is orthogonal, since `|∑_I a_I^p τ^I| ≤ max_I |a_I^p τ^I|` always holds. -/
theorem isNearOrthogonalPBasis_one_iff {τ : σ → K} :
    IsNearOrthogonalPBasis p v 1 τ ↔ IsOrthogonalPBasis p v τ := by
  refine ⟨fun h => ⟨h.1, fun a => le_antisymm (v.map_sum_le fun α _ =>
    Finset.le_sup (f := fun α => v (a α ^ p * ∏ i, τ i ^ (α i : ℕ))) (Finset.mem_univ α))
    (Finset.sup_le fun α _ => by simpa using h.2 a α)⟩, fun h => ⟨h.1, fun a α => ?_⟩⟩
  rw [one_mul, h.2 a]
  exact Finset.le_sup (f := fun α => v (a α ^ p * ∏ i, τ i ^ (α i : ℕ))) (Finset.mem_univ α)

end Definition

section RingPBasis

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A finite `p`-basis of the field `K` is a `p`-basis of the ring `K`: every element is a sum `∑_α a_α^p τ^α`, with unique coefficients `a_α^p`. -/
theorem IsAbsolutePBasis.isRingPBasis {τ : ι → K} (hτ : IsAbsolutePBasis p τ) :
    IsRingPBasis p τ where
  mem f := by
    have hf : f ∈ Submodule.span (frobenius K p).fieldRange
        (Set.range fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ)) := by
      rw [hτ.2]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
    choose b hb using fun α => RingHom.mem_fieldRange.1 (a α).2
    refine mem_frobeniusAdjoin.2 ⟨b, ?_⟩
    rw [← ha]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, ← hb α, frobenius_def]
    rfl
  unique g g' h α := by
    have hmem (β : ι → Fin p) : g β ^ p - g' β ^ p ∈ (frobenius K p).fieldRange :=
      ⟨g β - g' β, by rw [frobenius_def, sub_pow_char]⟩
    have h' := sub_eq_zero.2 h
    rw [← Finset.sum_sub_distrib] at h'
    have := Fintype.linearIndependent_iff.1 hτ.1 (fun β => ⟨_, hmem β⟩)
      ((Finset.sum_congr rfl fun β _ => by rw [Subfield.smul_def, smul_eq_mul, sub_mul]; rfl).trans
        h') α
    exact sub_eq_zero.1 (congrArg Subtype.val this)

end RingPBasis

section Bound

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {σ : Type*} [Fintype σ] [DecidableEq σ]
  (w : σ → K)

/-- The ultrametric bound for a coefficient of a product, with weights `w^J = ∏_s w_s^{J_s}`: if `|F_J w^J| |G_{J'} w^{J'}| ≤ a` whenever `J + J' = I`, then `|(F G)_I w^I| ≤ a`. -/
theorem valuation_coeff_mul_prod_le {F G : MvPowerSeries σ K} {a : ℝ≥0} (I : σ →₀ ℕ)
    (h : ∀ l ∈ Finset.HasAntidiagonal.antidiagonal I,
      v (coeff l.1 F * ∏ s, w s ^ l.1 s) * v (coeff l.2 G * ∏ s, w s ^ l.2 s) ≤ a) :
    v (coeff I (F * G) * ∏ s, w s ^ I s) ≤ a := by
  rw [coeff_mul, Finset.sum_mul]
  refine v.map_sum_le fun l hl => ?_
  have hl' := h l hl
  rw [← map_mul] at hl'
  refine (congrArg v ?_).trans_le hl'
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hl]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- The weighted bound `|F_J w^J| ≤ a` for all `J` is multiplicative. -/
theorem valuation_coeff_mul_prod_le_mul {F G : MvPowerSeries σ K} {a b : ℝ≥0}
    (hF : ∀ J, v (coeff J F * ∏ s, w s ^ J s) ≤ a) (hG : ∀ J, v (coeff J G * ∏ s, w s ^ J s) ≤ b)
    (I : σ →₀ ℕ) : v (coeff I (F * G) * ∏ s, w s ^ I s) ≤ a * b :=
  valuation_coeff_mul_prod_le v w I fun l _ => mul_le_mul' (hF l.1) (hG l.2)

/-- The weighted bound for a power: if `|F_J w^J| ≤ a` for all `J`, then `|(F^n)_J w^J| ≤ a^n`. -/
theorem valuation_coeff_pow_prod_le {F : MvPowerSeries σ K} {a : ℝ≥0}
    (hF : ∀ J, v (coeff J F * ∏ s, w s ^ J s) ≤ a) (n : ℕ) (J : σ →₀ ℕ) :
    v (coeff J (F ^ n) * ∏ s, w s ^ J s) ≤ a ^ n := by
  induction n generalizing J with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h
    · simp [h]
    · simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_coeff_mul_prod_le_mul v w ih hF J

variable {v w} {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [Fintype σ] [DecidableEq σ] in
/-- The coefficients of a `p`-th power in characteristic `p`. The coefficient of `X^I` in `F^p` is `0` unless `I = p J`, and then it is `(F_J)^p`. -/
theorem coeff_pow_char_eq_zero_or [Finite σ] (F : MvPowerSeries σ K) (I : σ →₀ ℕ) :
    coeff I (F ^ p) = 0 ∨ ∃ J : σ →₀ ℕ, I = p • J ∧ coeff I (F ^ p) = coeff J F ^ p := by
  have hp0 := hp.out.ne_zero
  rw [← map_frobenius_expand p hp0 (f := F), coeff_map]
  by_cases h : ∀ s, p ∣ I s
  · obtain ⟨J, rfl⟩ : ∃ J : σ →₀ ℕ, I = p • J :=
      ⟨Finsupp.equivFunOnFinite.symm fun s => I s / p, by
        ext s
        simp [Nat.mul_div_cancel' (h s)]⟩
    exact Or.inr ⟨J, rfl, by rw [coeff_expand_smul, frobenius_def]⟩
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact Or.inl (by rw [coeff_expand_of_not_dvd p hp0 F hs, map_zero])

variable (v w) {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → K}

/-- **Proposition 19.3.3(a)**, for a ring map `φ : K → K[[X_s : s ∈ σ]]` with constant term the identity. Let `τ` be a finite `p`-basis of `K` with `|a_α^p τ^α| ≤ c |∑_β a_β^p τ^β|`, `c ≥ 1`, and let `w : σ → K` be weights with `|φ(τ_i)_J w^J| ≤ |τ_i|` for all `i` and `J`. Then `|φ(g)_I w^I| ≤ c^{2|I| - 1} |g|` for `I ≠ 0`. -/
theorem valuation_coeff_mul_prod_pow_le (hτ : IsRingPBasis p τ) {c : ℝ≥0} (hc : 1 ≤ c)
    (hnear : ∀ (a : (ι → Fin p) → K) (α : ι → Fin p),
      v (a α ^ p * ∏ i, τ i ^ (α i : ℕ)) ≤ c * v (∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ)))
    (φ : K →+* MvPowerSeries σ K) (hφ : ∀ g, constantCoeff (φ g) = g)
    (hφτ : ∀ i J, v (coeff J (φ (τ i)) * ∏ s, w s ^ J s) ≤ v (τ i)) (g : K) {I : σ →₀ ℕ}
    (hI : I ≠ 0) : v (coeff I (φ g) * ∏ s, w s ^ I s) ≤ c ^ (2 * I.degree - 1) * v g := by
  have hmono (R : ι → ℕ) (t : Finset ι) (J : σ →₀ ℕ) :
      v (coeff J (∏ i ∈ t, φ (τ i) ^ R i) * ∏ s, w s ^ J s) ≤ ∏ i ∈ t, v (τ i) ^ R i := by
    induction t using Finset.induction_on generalizing J with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, coeff_one]
      split_ifs with h
      · simp [h]
      · simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact valuation_coeff_mul_prod_le_mul v w (valuation_coeff_pow_prod_le v w (hφτ i) (R i)) ih J
  suffices h : ∀ n, ∀ (g : K) (I : σ →₀ ℕ), I ≠ 0 → I.degree = n →
      v (coeff I (φ g) * ∏ s, w s ^ I s) ≤ c ^ (2 * n - 1) * v g from h _ g I hI rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g I hI hn
  have hn0 : n ≠ 0 := hn ▸ (Finsupp.degree_eq_zero_iff I).not.2 hI
  obtain ⟨a, rfl⟩ := mem_frobeniusAdjoin.1 (hτ.mem g)
  simp only [map_sum, Finset.sum_mul]
  refine v.map_sum_le fun R _ => ?_
  rw [map_mul φ, map_pow φ]
  refine valuation_coeff_mul_prod_le v w I fun l hl => ?_
  have h2 : v (coeff l.2 (φ (taylorMonomial τ fun i => (R i : ℕ))) * ∏ s, w s ^ l.2 s) ≤
      v (taylorMonomial τ fun i => (R i : ℕ)) := by
    simpa only [taylorMonomial, map_prod, map_pow] using hmono (fun i => (R i : ℕ)) Finset.univ l.2
  have h1 : v (coeff l.1 (φ (a R) ^ p) * ∏ s, w s ^ l.1 s) ≤ c ^ (2 * n - 2) * v (a R) ^ p := by
    rcases coeff_pow_char_eq_zero_or (φ (a R)) l.1 with h0 | ⟨J, hJ, hcJ⟩
    · rw [h0, zero_mul, map_zero]
      exact zero_le
    have hW : ∏ s, w s ^ (p • J) s = (∏ s, w s ^ J s) ^ p := by
      simp only [Finsupp.smul_apply, smul_eq_mul, pow_mul', Finset.prod_pow]
    rw [hcJ, hJ, hW, ← mul_pow, map_pow]
    rcases eq_or_ne J 0 with rfl | hJ0
    · rw [coeff_zero_eq_constantCoeff_apply, hφ]
      simpa using le_mul_of_one_le_left zero_le (one_le_pow₀ hc)
    have hJpos : 0 < J.degree := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff J).not.2 hJ0)
    have hle : p * J.degree ≤ n := by
      have := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hl)
      rw [map_add, hJ, map_nsmul, smul_eq_mul, hn] at this
      omega
    have hp2 := hp.out.two_le
    have hlt : J.degree < n := by nlinarith
    calc v (coeff J (φ (a R)) * ∏ s, w s ^ J s) ^ p ≤ (c ^ (2 * J.degree - 1) * v (a R)) ^ p :=
          pow_le_pow_left₀ zero_le (ih _ hlt (a R) J hJ0 rfl) p
      _ = c ^ ((2 * J.degree - 1) * p) * v (a R) ^ p := by rw [mul_pow, pow_mul]
      _ ≤ c ^ (2 * n - 2) * v (a R) ^ p := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc ?_) zero_le
        obtain ⟨d, hd⟩ : ∃ d, J.degree = d + 1 := ⟨J.degree - 1, by omega⟩
        rw [hd] at hle ⊢
        rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega]
        have : (2 * d + 1) * p + 2 ≤ 2 * n := by nlinarith
        omega
  calc v (coeff l.1 (φ (a R) ^ p) * ∏ s, w s ^ l.1 s) *
        v (coeff l.2 (φ (taylorMonomial τ fun i => (R i : ℕ))) * ∏ s, w s ^ l.2 s)
      ≤ c ^ (2 * n - 2) * v (a R) ^ p * v (taylorMonomial τ fun i => (R i : ℕ)) :=
        mul_le_mul' h1 h2
    _ = c ^ (2 * n - 2) * v (a R ^ p * taylorMonomial τ fun i => (R i : ℕ)) := by
        rw [map_mul, map_pow, mul_assoc]
    _ ≤ c ^ (2 * n - 2) * (c * v (∑ β, a β ^ p * taylorMonomial τ fun i => (β i : ℕ))) :=
        mul_le_mul' le_rfl (hnear a R)
    _ = c ^ (2 * n - 1) * v (∑ β, a β ^ p * taylorMonomial τ fun i => (β i : ℕ)) := by
        rw [← mul_assoc, ← pow_succ, show 2 * n - 2 + 1 = 2 * n - 1 by omega]

end Bound

section NearOrthogonal

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {v : Valuation K ℝ≥0}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → K} {c : ℝ≥0}

/-- **Proposition 19.3.3(a).** Let `τ` be a `c`-near-orthogonal `p`-basis of `K`, `c ≥ 1`, with Taylor map `T_τ` and Hasse derivatives `D^{(I)} g`, the coefficients of `T_τ(g)`. Then `|D^{(I)} g| |τ|^I ≤ c^{2|I| - 1} |g|` for all `g` and `I ≠ 0`. -/
theorem IsNearOrthogonalPBasis.taylor_bound (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c)
    (g : K) {I : ι →₀ ℕ} (hI : I ≠ 0) :
    v (coeff I (hτ.1.isRingPBasis.taylor g) * ∏ i, τ i ^ I i) ≤ c ^ (2 * I.degree - 1) * v g := by
  refine valuation_coeff_mul_prod_pow_le v τ hτ.1.isRingPBasis hc hτ.2 _
    hτ.1.isRingPBasis.taylor_constantCoeff (fun i J => ?_) g hI
  rw [hτ.1.isRingPBasis.taylor_coord, map_add, coeff_C, coeff_X]
  by_cases h0 : J = 0
  · subst h0
    simp [(Finsupp.single_ne_zero.2 one_ne_zero).symm]
  by_cases h1 : J = Finsupp.single i 1
  · subst h1
    simp [Finsupp.single_apply, pow_ite]
  · simp [h0, h1]

variable {θ : HasseSchmidtMap K} {i₀ : ι} {lam : K}

/-- **Proposition 19.3.3(c)**, the bound behind the lower bound on the radius. Let `τ` be a `c`-near-orthogonal `p`-basis, `c ≥ 1`, and `θ` the translation along `b = τ_{i₀}` with step `λ ≠ 0`: `θ(b) = b + λ t` and `θ(τ_j) = τ_j` for `j ≠ i₀`. Then `|θ_m g| |b / λ|^m ≤ c^{2m - 1} |g|` for `m ≥ 1`. -/
theorem IsNearOrthogonalPBasis.valuation_coeff_translation_le (hτ : IsNearOrthogonalPBasis p v c τ)
    (hc : 1 ≤ c)
    (h₀ : θ.toRingHom (τ i₀) = PowerSeries.C (τ i₀) + PowerSeries.C lam * PowerSeries.X)
    (h₁ : ∀ j, j ≠ i₀ → θ.toRingHom (τ j) = PowerSeries.C (τ j)) (hlam : lam ≠ 0) (g : K)
    {m : ℕ} (hm : m ≠ 0) : v (θ.coeff m g * (τ i₀ / lam) ^ m) ≤ c ^ (2 * m - 1) * v g := by
  have h := valuation_coeff_mul_prod_pow_le v (fun _ : Unit => τ i₀ / lam) hτ.1.isRingPBasis hc
    hτ.2 θ.toRingHom θ.constantCoeff_apply' (fun i J => ?_) g
    (I := Finsupp.single () m) (by simpa using hm)
  · simpa using h
  rw [Finsupp.unique_single J]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
    Finsupp.single_eq_same]
  change v (PowerSeries.coeff (J ()) (θ.toRingHom (τ i)) * _) ≤ _
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [h₀]
    rcases J () with _ | _ | k
    · simp
    · simp [PowerSeries.coeff_C, hlam, mul_div_cancel₀]
    · simp
  · rw [h₁ i hi]
    rcases J () with _ | k
    · simp
    · simp

/-- **Proposition 19.3.3(c)**, lower bound. Under the hypotheses of `valuation_coeff_translation_le`, the translation satisfies the condition of Definition 18.3.2 at every `Λ` with `c^2 |λ| Λ ≤ |b|`. -/
theorem IsNearOrthogonalPBasis.isIsometricAt (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c)
    (h₀ : θ.toRingHom (τ i₀) = PowerSeries.C (τ i₀) + PowerSeries.C lam * PowerSeries.X)
    (h₁ : ∀ j, j ≠ i₀ → θ.toRingHom (τ j) = PowerSeries.C (τ j)) (hlam : lam ≠ 0) {Λ : ℝ≥0}
    (hΛ : c ^ 2 * v lam * Λ ≤ v (τ i₀)) : θ.IsIsometricAt v Λ := by
  intro g m
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero, mul_one, θ.coeff_zero_apply]
  have h := hτ.valuation_coeff_translation_le hc h₀ h₁ hlam g hm
  rw [map_mul, map_pow, map_div₀] at h
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hl0 : 0 < v lam := (Valuation.pos_iff v).2 hlam
  have hcΛ : c ^ 2 * Λ ≤ v (τ i₀) / v lam := by
    rw [le_div_iff₀ hl0, mul_right_comm]
    exact hΛ
  refine le_of_mul_le_mul_left ?_ (pow_pos hc0 (2 * m))
  calc c ^ (2 * m) * (v (θ.coeff m g) * Λ ^ m) = v (θ.coeff m g) * (c ^ 2 * Λ) ^ m := by
        rw [mul_pow, pow_mul]
        ring
    _ ≤ v (θ.coeff m g) * (v (τ i₀) / v lam) ^ m := by gcongr
    _ ≤ c ^ (2 * m - 1) * v g := h
    _ ≤ c ^ (2 * m) * v g := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) zero_le

/-- **Proposition 19.3.3(c)**, lower bound: the translation `θ_{b, λ}` along `b = τ_{i₀}` with step `λ ≠ 0` has radius `r(θ_{b, λ}) ≥ |b| / (c^2 |λ|)`. -/
theorem IsNearOrthogonalPBasis.le_radius (hτ : IsNearOrthogonalPBasis p v c τ) (hc : 1 ≤ c)
    (h₀ : θ.toRingHom (τ i₀) = PowerSeries.C (τ i₀) + PowerSeries.C lam * PowerSeries.X)
    (h₁ : ∀ j, j ≠ i₀ → θ.toRingHom (τ j) = PowerSeries.C (τ j)) (hlam : lam ≠ 0) :
    ((v (τ i₀) / (c ^ 2 * v lam) : ℝ≥0) : ENNReal) ≤ θ.radius v :=
  HasseSchmidtMap.le_radius (hτ.isIsometricAt hc h₀ h₁ hlam (mul_div_cancel₀ _
    (mul_ne_zero (pow_ne_zero 2 (zero_lt_one.trans_le hc).ne') ((Valuation.ne_zero_iff v).2 hlam))).le)

/-- **Proposition 19.3.3(b).** If `v` is thick, every finite `p`-basis `τ` of `K` is `c`-near-orthogonal for some `c ≥ 1`. This is the implication (i) ⇒ (iii) of Proposition 18.4.4 (`Singularity.Monomialization.isAbsolutelyThick_tfae`), for the set `B` of the members of `τ`, a `p`-basis over the prime field. -/
theorem IsAbsolutePBasis.exists_isNearOrthogonalPBasis (hv : IsAbsolutelyThick v)
    (hτ : IsAbsolutePBasis p τ) : ∃ c : ℝ≥0, 1 ≤ c ∧ IsNearOrthogonalPBasis p v c τ := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let B : Finset K := Finset.univ.image τ
  let f : ι → B := fun i => ⟨τ i, Finset.mem_image_of_mem τ (Finset.mem_univ i)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => hτ.injective (congrArg Subtype.val h), fun b => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 b.2
    exact ⟨i, Subtype.ext hi⟩
  let e : B ≃ ι := (Equiv.ofBijective f hf).symm
  have he (b : B) : τ (e b) = b :=
    congrArg Subtype.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  have hB0 := hτ.comp_equiv e
  rw [show τ ∘ e = ((↑) : B → K) from funext he] at hB0
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hB : IsPBasis (ZMod p) p B :=
    (isPBasis_congr ((pSubring_eq_frobenius_range (k := ZMod p)).trans (pSubring_bot p).symm)
      _).2 ((isAbsolutePBasis_iff_isPBasis p B).1 hB0)
  obtain ⟨C, hC0, hC⟩ := (Monomialization.exists_repr_le_iff hB v).1
    (((Monomialization.isAbsolutelyThick_tfae hB v).out 1 3).1 hv)
  let E := e.arrowCongr (Equiv.refl (Fin p))
  have hmon (γ : B → Fin p) : pMonomial B γ = ∏ i, τ i ^ (E γ i : ℕ) := by
    rw [pMonomial]
    exact Fintype.prod_equiv e _ _ fun b => by simp [E, he]
  refine ⟨max C⁻¹ 1, le_max_right _ _, hτ, fun a α => ?_⟩
  have h1 := hC fun γ => a (E γ)
  have hsum : ∑ γ, a (E γ) ^ p * ∏ i, τ i ^ (E γ i : ℕ) = ∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ) :=
    E.sum_comp fun β => a β ^ p * ∏ i, τ i ^ (β i : ℕ)
  simp only [hmon] at h1
  rw [hsum] at h1
  have h2 := Finset.le_sup (f := fun γ => v (a (E γ) ^ p * ∏ i, τ i ^ (E γ i : ℕ)))
    (Finset.mem_univ (E.symm α))
  simp only [Equiv.apply_symm_apply] at h2
  have h3 := (mul_le_mul_of_nonneg_left h2 zero_le).trans h1
  calc v (a α ^ p * ∏ i, τ i ^ (α i : ℕ))
      = C⁻¹ * (C * v (a α ^ p * ∏ i, τ i ^ (α i : ℕ))) := (inv_mul_cancel_left₀ hC0.ne' _).symm
    _ ≤ C⁻¹ * v (∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ)) := by gcongr
    _ ≤ max C⁻¹ 1 * v (∑ β, a β ^ p * ∏ i, τ i ^ (β i : ℕ)) := by
        gcongr
        exact le_max_left _ _

open ENNReal Filter Topology in
/-- **Proposition 19.3.3(c)**, last claim. Let `τ` be a `c`-near-orthogonal `p`-basis, `c ≥ 1`, and `θ` the translation along `b = τ_{i₀}` with step `λ ≠ 0`, and assume `θ(λ) = λ`. Then `θ` is iterative (Corollary 18.2.6(b)), so (F2) holds with `c₀ = 0`, and it sends each `τ_j` to a polynomial, which is (F5). By Lemma 18.3.5, `θ` is an approximate additive flow of radius `Λ` if and only if `r(θ) = Λ`, no pair `(g, m)` attains `σ(θ)`, and (F4) holds at `Λ`. -/
theorem IsNearOrthogonalPBasis.isApproximateAdditiveFlow_iff (hτ : IsNearOrthogonalPBasis p v c τ)
    (hc : 1 ≤ c)
    (h₀ : θ.toRingHom (τ i₀) = PowerSeries.C (τ i₀) + PowerSeries.C lam * PowerSeries.X)
    (h₁ : ∀ j, j ≠ i₀ → θ.toRingHom (τ j) = PowerSeries.C (τ j)) (hlam : lam ≠ 0)
    (hfix : θ.toRingHom lam = PowerSeries.C lam) {Λ : ℝ≥0} :
    IsApproximateAdditiveFlow p v θ.toRingHom Λ ↔
      θ.radius v = Λ ∧ (∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m →
        (((v (θ.coeff m g) / v g) ^ (m : ℝ)⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ θ.sigma v) ∧
        ∀ g : K, Tendsto (fun m : ℕ => v (θ.coeff m g) * Λ ^ m) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨hr, hna⟩ :=
      (HasseSchmidtMap.isApproxFlow_radius_iff (v := v) (θ := θ) h.pos).1 ⟨h.lt, h.sharp⟩
    exact ⟨hr, hna, h.tendsto⟩
  rintro ⟨hr, hna, ht⟩
  have hpos : 0 < θ.radius v := lt_of_lt_of_le (ENNReal.coe_pos.2 (div_pos
    ((Valuation.pos_iff v).2 (hτ.1.ne_zero i₀))
    (mul_pos (pow_pos (zero_lt_one.trans_le hc) 2) ((Valuation.pos_iff v).2 hlam))))
    (hτ.le_radius hc h₀ h₁ hlam)
  rw [hr] at hpos
  have hΛ : 0 < Λ := ENNReal.coe_pos.1 hpos
  obtain ⟨h1, h3⟩ := (HasseSchmidtMap.isApproxFlow_radius_iff (v := v) (θ := θ) hΛ).2 ⟨hr, hna⟩
  have hit := HasseSchmidtMap.isIterative_of_isRingPBasis hτ.1.isRingPBasis θ i₀ lam h₀ h₁ hfix
  refine ⟨⟨hΛ, θ.constantCoeff_apply', h1, ⟨0, zero_lt_one, fun g l m => ?_⟩, h3⟩, ht,
    Fintype.card ι, τ ∘ (Fintype.equivFin ι).symm, hτ.1.comp_equiv _, fun i => ?_⟩
  · have h := hit m l g
    simp only [HasseSchmidtMap.coeff_apply] at h
    simp only [h, sub_self, map_zero, zero_mul, le_refl]
  · rw [Function.comp_apply]
    rcases eq_or_ne ((Fintype.equivFin ι).symm i) i₀ with hj | hj
    · refine ⟨Polynomial.C (τ i₀) + Polynomial.C lam * Polynomial.X, ?_⟩
      rw [hj, h₀]
      simp
    · exact ⟨Polynomial.C (τ ((Fintype.equivFin ι).symm i)), by rw [h₁ _ hj, Polynomial.coe_C]⟩

end NearOrthogonal

/-- **Proposition 19.3.3(c)**, upper bound. A Hasse-Schmidt map with `θ(b) = b + λ t`, `λ ≠ 0`, has radius `r(θ) ≤ |b| / |λ|`: the condition of Definition 18.3.2 at `Λ` for `g = b` and `m = 1` says `|λ| Λ ≤ |b|`. -/
theorem HasseSchmidtMap.radius_le_of_translation {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {θ : HasseSchmidtMap K} {b lam : K}
    (h₀ : θ.toRingHom b = PowerSeries.C b + PowerSeries.C lam * PowerSeries.X) (hlam : lam ≠ 0) :
    θ.radius v ≤ ((v b / v lam : ℝ≥0) : ENNReal) := by
  refine HasseSchmidtMap.radius_le fun Λ _ h => ENNReal.coe_le_coe.2 ?_
  have h1 := h b 1
  rw [θ.coeff_apply, h₀, pow_one] at h1
  rw [le_div_iff₀' ((Valuation.pos_iff v).2 hlam)]
  simpa [PowerSeries.coeff_C, PowerSeries.coeff_X] using h1

end Singularity
