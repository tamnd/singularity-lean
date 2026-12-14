/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Finsupp.Lex
import Singularity.Charts.Ascent
import Singularity.Charts.Proof.PolydiscAut
import Singularity.Valuation.HahnAlgClosed.Basic

/-!
# Gauss points at an algebraic centre

Lemma P of the proof of Statement C (Volume 10, Section 21.3, issue #1435), the rational case. Let
`x` be a tuple, `a` a tuple in a subfield `M ⊇ F` with `|x_i - a_i| ≤ c_i`, and `P` a Gauss tuple
of radii `c` over `M(x)`. A polynomial twist `G` over `F` with `g x = G(x)`, for an isometric `g`
with `g(F) ⊆ F`, has `G(x + P)` of the type of `x + P` over `F` (twisted by `g`) if and only if
the recentred map `φ(Y) = G(a + Y) - G(a)` is an automorphism of the `c`-polydisc. The direction
from right to left needs only `|x_i - a_i| ≤ c_i`; the direction from left to right gives the
bounds `‖φ_i‖_c ≤ c_i` when `a` is algebraic over `F`.

## Main results

* `Charts.IsGaussTuple.add`: a Gauss tuple of radii `c` over `M`, translated by a tuple `y` in `M`
  with `|y_i| ≤ c_i`, is a Gauss tuple of radii `c` over `M` (recentring).
* `Charts.absVal_aeval_add_eq_gaussNorm`: if `x` and `a` lie in `M`, `|x_i - a_i| ≤ c_i` and `P` is
  Gauss of radii `c` over `M`, then `|p(x + P)|` is the Gauss norm of radii `c` of `p(a + Y)`.
* `Charts.ambientGaussNorm_mul_le`: the Gauss norm of polynomials over `Ω` is multiplicative,
  `‖P‖_c ‖Q‖_c ≤ ‖PQ‖_c` (the other inequality is the ultrametric one).
* `Charts.sameType_of_isPolydiscAut`: Lemma P, the direction (⇐).
* `Charts.gaussNorm_le_of_sameType`: Lemma P, the direction (⇒), `‖φ_i‖_c ≤ c_i`.

## The proof

Put `Q = (x - a) + P`, a Gauss tuple of radii `c` over `M(x)`, so that `x + P = a + Q` and
`|p(x + P)| = ‖p(a + Y)‖_c` for every `p` over `M(x)`. With `β = G(a)` one has
`G(a + Y) = β + φ(Y)` and `|β_j - g(a_j)| ≤ max(c_j, ‖φ_j‖_c)`, because
`β_j - g(a_j) = g(x_j - a_j) - φ_j(x - a)`.

(⇐) For `p` over `F`, the value at `x + P` of `p^g ∘ G` is the Gauss norm of
`p^g(β + φ(Y)) = (p^g(β + Y)) ∘ φ`, which is `‖p^g(β + Y)‖_c` since `φ` preserves the Gauss norm.
A translation by `β - g(a)`, of size at most `c`, gives `‖p^g(g(a) + Y)‖_c = ‖p(a + Y)‖_c`, as `g`
is isometric, and this is `|p(x + P)|`.

(⇒) Suppose `‖φ_i‖_c = N > c_i` and let `μ = ∏_r (Y - r)` be the minimal polynomial of `a_i` over
`F`, split over `Ω`. Then `|μ(x_i + P_i)| = ∏_r |Q_i + a_i - r| ≤ ∏_r max(c_i, |a_i - r|)`. On the
other side `μ^g(G_i(x + P))` is the value at `Q` of `∏_r (β_i - g(r) + φ_i(Y))`, whose Gauss norm is
at least `∏_r max(|β_i - g(r)|, N) ≥ ∏_r max(|a_i - r|, N)` by multiplicativity. The factor at
`r = a_i` is `N > c_i`, so the two values differ, against the type condition for `p = μ(Y_i)`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {ι : Type*} {c : ι → ℝ≥0}

section Ambient

/-- The Gauss norm `‖P‖_c = max_d |P_d| c^d` of a polynomial `P` with coefficients in `Ω`. -/
noncomputable def ambientGaussNorm (P : MvPolynomial ι (HahnSeries ℝ κ)) (c : ι → ℝ≥0) : ℝ≥0 :=
  P.support.sup fun d => absVal (P.coeff d) * d.prod fun i e => c i ^ e

/-- Every term `|P_d| c^d` is at most the Gauss norm. -/
theorem le_ambientGaussNorm (P : MvPolynomial ι (HahnSeries ℝ κ)) (d : ι →₀ ℕ) :
    absVal (P.coeff d) * (d.prod fun i e => c i ^ e) ≤ ambientGaussNorm P c := by
  classical
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => absVal (P.coeff d) * d.prod fun i e => c i ^ e) hd
  · rw [notMem_support_iff.1 hd, map_zero, zero_mul]
    exact zero_le

/-- A polynomial over `Ω` with coefficients in a subfield `E` comes from a polynomial over `E`. -/
theorem exists_map_eq_of_coeff_mem {σ : Type*} (E : IntermediateField k (HahnSeries ℝ κ))
    (p : MvPolynomial σ (HahnSeries ℝ κ)) (hp : ∀ d, p.coeff d ∈ E) :
    ∃ p' : MvPolynomial σ E, p'.map (algebraMap E (HahnSeries ℝ κ)) = p := by
  have h : p ∈ Set.range (MvPolynomial.map (algebraMap E (HahnSeries ℝ κ))) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hy
    exact ⟨⟨_, hp d⟩, rfl⟩
  exact h

/-- The Gauss norm over a subfield `E` is the Gauss norm over `Ω` of the same polynomial. -/
theorem ambientGaussNorm_map (E : IntermediateField k (HahnSeries ℝ κ)) (P : MvPolynomial ι E) :
    ambientGaussNorm (P.map (algebraMap E (HahnSeries ℝ κ))) c = gaussNorm P c := by
  unfold ambientGaussNorm gaussNorm
  rw [support_map_of_injective _ (algebraMap E (HahnSeries ℝ κ)).injective]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [coeff_map]
  rfl

/-- A translation by `e` with `|e_i| ≤ c_i` keeps the Gauss norm over `Ω`. -/
theorem ambientGaussNorm_bind₁_add {e : ι → HahnSeries ℝ κ} (he : ∀ i, absVal (e i) ≤ c i)
    (P : MvPolynomial ι (HahnSeries ℝ κ)) :
    ambientGaussNorm (bind₁ (fun i => X i + C (e i)) P) c = ambientGaussNorm P c := by
  let T : IntermediateField κ (HahnSeries ℝ κ) := ⊤
  obtain ⟨P', rfl⟩ := exists_map_eq_of_coeff_mem T P fun _ => IntermediateField.mem_top
  let e' : ι → T := fun i => ⟨e i, IntermediateField.mem_top⟩
  have h : bind₁ (fun i => X i + C (e i)) (P'.map (algebraMap T (HahnSeries ℝ κ))) =
      (bind₁ (fun i => X i + C (e' i)) P').map (algebraMap T (HahnSeries ℝ κ)) := by
    rw [map_bind₁]
    exact congrArg (fun f => bind₁ f _) (funext fun i => by simp [e'])
  rw [h, ambientGaussNorm_map, ambientGaussNorm_map]
  exact gaussNorm_bind₁_add (F := T) he P'

/-- An isometric automorphism of `Ω`, applied to the coefficients, keeps the Gauss norm. -/
theorem ambientGaussNorm_map_of_isIsometric {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g) (P : MvPolynomial ι (HahnSeries ℝ κ)) :
    ambientGaussNorm (P.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) c = ambientGaussNorm P c := by
  unfold ambientGaussNorm
  rw [support_map_of_injective _ g.injective]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [coeff_map, RingEquiv.coe_toRingHom, hg]

/-- **The Gauss norm is multiplicative**: `‖P‖_c ‖Q‖_c ≤ ‖PQ‖_c` for radii `c > 0`. The terms of
`P` and `Q` that reach the norm and are largest in the lexicographic order multiply to the only
term of `PQ` of that degree that reaches `‖P‖_c ‖Q‖_c`. -/
theorem ambientGaussNorm_mul_le [LinearOrder ι] (hc : ∀ i, 0 < c i)
    (P Q : MvPolynomial ι (HahnSeries ℝ κ)) :
    ambientGaussNorm P c * ambientGaussNorm Q c ≤ ambientGaussNorm (P * Q) c := by
  classical
  set w : (ι →₀ ℕ) → ℝ≥0 := fun d => d.prod fun i e => c i ^ e with hw
  have hw0 : ∀ d, 0 < w d := fun d => Finset.prod_pos fun i _ => pow_pos (hc i) _
  have hwadd : ∀ d d', w (d + d') = w d * w d' := fun d d' =>
    Finsupp.prod_add_index' (fun i => pow_zero _) fun i _ _ => pow_add _ _ _
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · simp [ambientGaussNorm, hP]
  rcases Q.support.eq_empty_or_nonempty with hQ | hQ
  · simp [ambientGaussNorm, hQ]
  have hmax : ∀ R : MvPolynomial ι (HahnSeries ℝ κ), R.support.Nonempty → ∃ d ∈ R.support,
      absVal (R.coeff d) * w d = ambientGaussNorm R c ∧ ∀ d' ∈ R.support,
        absVal (R.coeff d') * w d' = ambientGaussNorm R c → toLex d' ≤ toLex d := by
    intro R hR
    obtain ⟨d0, hd0, he0⟩ := Finset.exists_mem_eq_sup R.support hR fun d => absVal (R.coeff d) * w d
    let S := R.support.filter fun d => absVal (R.coeff d) * w d = ambientGaussNorm R c
    have hS : S.Nonempty := ⟨d0, Finset.mem_filter.2 ⟨hd0, he0.symm⟩⟩
    obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image S toLex hS
    exact ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2,
      fun d' hd' he' => hdmax d' (Finset.mem_filter.2 ⟨hd', he'⟩)⟩
  obtain ⟨dP, hdP, hAP, hPmax⟩ := hmax P hP
  obtain ⟨dQ, hdQ, hBQ, hQmax⟩ := hmax Q hQ
  set A := ambientGaussNorm P c
  set B := ambientGaussNorm Q c
  have hpos : ∀ (R : MvPolynomial ι (HahnSeries ℝ κ)) d, d ∈ R.support →
      0 < absVal (R.coeff d) * w d := fun R d hd =>
    mul_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 (mem_support_iff.1 hd))) (hw0 d)
  have hA : 0 < A := hAP ▸ hpos P dP hdP
  have hB : 0 < B := hBQ ▸ hpos Q dQ hdQ
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (dP + dQ), x ≠ (dP, dQ) →
      absVal (P.coeff x.1 * Q.coeff x.2) < absVal (P.coeff dP * Q.coeff dQ) := by
    rintro ⟨d, d'⟩ hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hle1 : absVal (P.coeff d) * w d ≤ A := le_ambientGaussNorm P d
    have hle2 : absVal (Q.coeff d') * w d' ≤ B := le_ambientGaussNorm Q d'
    have hlt : absVal (P.coeff d) * w d * (absVal (Q.coeff d') * w d') < A * B := by
      by_cases h1 : absVal (P.coeff d) * w d = A
      · by_cases h2 : absVal (Q.coeff d') * w d' = B
        · exfalso
          have hd : d ∈ P.support := mem_support_iff.2 fun h0 => by
            rw [h0, map_zero, zero_mul] at h1
            exact hA.ne h1
          have hd' : d' ∈ Q.support := mem_support_iff.2 fun h0 => by
            rw [h0, map_zero, zero_mul] at h2
            exact hB.ne h2
          have l1 := hPmax d hd h1
          have l2 := hQmax d' hd' h2
          have hsum : toLex d + toLex d' = toLex dP + toLex dQ := by
            rw [← toLex_add, ← toLex_add, hx]
          rcases l1.lt_or_eq with l1 | l1
          · exact (add_lt_add_of_lt_of_le l1 l2).ne hsum
          · have e1 : d = dP := toLex.injective l1
            subst e1
            have e2 : d' = dQ := add_left_cancel hx
            exact hne (by rw [e2])
        · rw [h1]
          exact mul_lt_mul_of_pos_left (lt_of_le_of_ne hle2 h2) hA
      · calc _ ≤ absVal (P.coeff d) * w d * B := mul_le_mul_of_nonneg_left hle2 zero_le
          _ < A * B := mul_lt_mul_of_pos_right (lt_of_le_of_ne hle1 h1) hB
    refine lt_of_mul_lt_mul_right (a := w (dP + dQ)) ?_ zero_le
    calc absVal (P.coeff d * Q.coeff d') * w (dP + dQ)
        = absVal (P.coeff d) * w d * (absVal (Q.coeff d') * w d') := by
          rw [← hx, hwadd, map_mul]
          ring
      _ < A * B := hlt
      _ = absVal (P.coeff dP * Q.coeff dQ) * w (dP + dQ) := by
          rw [hwadd, map_mul, ← hAP, ← hBQ]
          ring
  have hcoeff : absVal ((P * Q).coeff (dP + dQ)) = absVal (P.coeff dP * Q.coeff dQ) := by
    rw [coeff_mul]
    exact absVal.map_sum_eq_of_lt (j := (dP, dQ)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)
      fun x hx =>
      key x (Finset.mem_sdiff.1 hx).1 fun h => (Finset.mem_sdiff.1 hx).2 (Finset.mem_singleton.2 h)
  calc A * B = absVal ((P * Q).coeff (dP + dQ)) * w (dP + dQ) := by
        rw [hcoeff, hwadd, map_mul, ← hAP, ← hBQ]
        ring
    _ ≤ ambientGaussNorm (P * Q) c := le_ambientGaussNorm _ _

/-- The Gauss norm of a product is at least the product of the Gauss norms. -/
theorem prod_ambientGaussNorm_le [LinearOrder ι] (hc : ∀ i, 0 < c i)
    (s : Multiset (MvPolynomial ι (HahnSeries ℝ κ))) :
    (s.map fun R => ambientGaussNorm R c).prod ≤ ambientGaussNorm s.prod c := by
  induction s using Multiset.induction_on with
  | empty => simpa using le_ambientGaussNorm (c := c) (1 : MvPolynomial ι (HahnSeries ℝ κ)) 0
  | cons R s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact (mul_le_mul_of_nonneg_left ih zero_le).trans (ambientGaussNorm_mul_le hc R s.prod)

/-- The Gauss norm of `b + ψ(Y)` with `ψ(0) = 0` is at least `max(|b|, ‖ψ‖_c)`. -/
theorem max_le_ambientGaussNorm_C_add (b : HahnSeries ℝ κ) {ψ : MvPolynomial ι (HahnSeries ℝ κ)}
    (hψ : constantCoeff ψ = 0) :
    max (absVal b) (ambientGaussNorm ψ c) ≤ ambientGaussNorm (C b + ψ) c := by
  classical
  refine max_le ?_ ?_
  · have h := le_ambientGaussNorm (c := c) (C b + ψ) 0
    rwa [MvPolynomial.coeff_add, coeff_C, ite_eq_left rfl, ← constantCoeff_eq, hψ, add_zero,
      Finsupp.prod_zero_index, mul_one] at h
  · show ψ.support.sup _ ≤ _
    refine Finset.sup_le fun d hd => ?_
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact mem_support_iff.1 hd (by rw [← constantCoeff_eq]; exact hψ)
    have h := le_ambientGaussNorm (c := c) (C b + ψ) d
    rwa [MvPolynomial.coeff_add, coeff_C, ite_eq_right (Ne.symm hd0), zero_add] at h

end Ambient

section Polynomials

/-- `eval z (q(y)) = q(eval z y)` for a polynomial `q` in one variable over `Ω`. -/
theorem eval_eval₂_C {σ : Type*} (z : σ → HahnSeries ℝ κ) (q : Polynomial (HahnSeries ℝ κ))
    (y : MvPolynomial σ (HahnSeries ℝ κ)) :
    eval z (q.eval₂ C y) = q.eval (eval z y) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n b => simp [Polynomial.eval₂_monomial]

/-- `eval z (bind₁ f q) = eval (eval z ∘ f) q`. -/
theorem eval_bind₁ {σ τ : Type*} (z : τ → HahnSeries ℝ κ)
    (f : σ → MvPolynomial τ (HahnSeries ℝ κ)) (q : MvPolynomial σ (HahnSeries ℝ κ)) :
    eval z (bind₁ f q) = eval (fun i => eval z (f i)) q :=
  eval₂Hom_bind₁ _ _ _ _

/-- A polynomial with coefficients in `E`, evaluated at a tuple in `E`, lies in `E`. -/
theorem mvEval_mem_of_coeff_mem {σ : Type*} {E : IntermediateField k (HahnSeries ℝ κ)}
    (q : MvPolynomial σ (HahnSeries ℝ κ)) (hq : ∀ d, q.coeff d ∈ E) {z : σ → HahnSeries ℝ κ}
    (hz : ∀ i, z i ∈ E) : eval z q ∈ E := by
  rw [eval_eq]
  exact sum_mem fun d _ => mul_mem (hq d) (prod_mem fun i _ => pow_mem (hz i) _)

/-- `bind₁` keeps polynomials with coefficients in `E`. -/
theorem coeff_bind₁_mem {σ τ : Type*} {E : IntermediateField k (HahnSeries ℝ κ)}
    (f : σ → MvPolynomial τ (HahnSeries ℝ κ)) (hf : ∀ i d, (f i).coeff d ∈ E)
    (q : MvPolynomial σ (HahnSeries ℝ κ)) (hq : ∀ d, q.coeff d ∈ E) (d : τ →₀ ℕ) :
    (bind₁ f q).coeff d ∈ E := by
  obtain ⟨q', rfl⟩ := exists_map_eq_of_coeff_mem E q hq
  choose f' hf' using fun i => exists_map_eq_of_coeff_mem E (f i) (hf i)
  have h : bind₁ f (q'.map (algebraMap E (HahnSeries ℝ κ))) =
      (bind₁ f' q').map (algebraMap E (HahnSeries ℝ κ)) := by
    rw [map_bind₁]
    simp only [hf']
  rw [h, coeff_map]
  exact (bind₁ f' q' |>.coeff d).2

/-- `X_j + C(b_j)` has coefficients in `E` when `b_j ∈ E`. -/
theorem coeff_X_add_C_mem {σ : Type*} {E : IntermediateField k (HahnSeries ℝ κ)}
    {b : σ → HahnSeries ℝ κ} (hb : ∀ j, b j ∈ E) (j : σ) (d : σ →₀ ℕ) :
    (X j + C (b j) : MvPolynomial σ (HahnSeries ℝ κ)).coeff d ∈ E := by
  classical
  rw [MvPolynomial.coeff_add, coeff_X', coeff_C]
  refine add_mem ?_ ?_
  · split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    exacts [hb j, zero_mem _]

end Polynomials

section LemmaP

variable {M : IntermediateField k (HahnSeries ℝ κ)}

/-- **Lemma P1, recentring.** If `P` is a Gauss tuple of radii `c` over `M` and `y` is a tuple in
`M` with `|y_i| ≤ c_i`, then `y + P` is a Gauss tuple of radii `c` over `M`. -/
theorem IsGaussTuple.add {P : ι → HahnSeries ℝ κ} (hP : IsGaussTuple M P c)
    {y : ι → HahnSeries ℝ κ} (hyM : ∀ i, y i ∈ M) (hy : ∀ i, absVal (y i) ≤ c i) :
    IsGaussTuple M (y + P) c := by
  have h := hP.mul_add (ε := fun _ => 1) (e := fun i => ⟨y i, hyM i⟩) (fun _ => by simp)
    fun i => hy i
  have e : y + P = fun i =>
      ((1 : M) : HahnSeries ℝ κ) * P i + ((⟨y i, hyM i⟩ : M) : HahnSeries ℝ κ) := by
    funext i
    simp [add_comm]
  rw [e]
  exact h

/-- **Lemma P3a, the Taylor form.** Let `x` and `a` be tuples in `M` with `|x_i - a_i| ≤ c_i`, and
`P` a Gauss tuple of radii `c` over `M`. Then for every polynomial `p` over `M` the absolute value
of `p(x + P)` is the Gauss norm of radii `c` of the recentred polynomial `p(a + Y)`. -/
theorem absVal_aeval_add_eq_gaussNorm {x a P : ι → HahnSeries ℝ κ} (hxM : ∀ i, x i ∈ M)
    (haM : ∀ i, a i ∈ M) (hxa : ∀ i, absVal (x i - a i) ≤ c i) (hP : IsGaussTuple M P c)
    (p : MvPolynomial ι M) :
    absVal (aeval (x + P) p) =
      gaussNorm (bind₁ (fun i => X i + C (⟨a i, haM i⟩ : M)) p) c := by
  have hQ := hP.add (fun i => sub_mem (hxM i) (haM i)) hxa
  have hxP : x + P = fun i => a i + ((x - a) + P) i := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hb : aeval (fun i => a i + ((x - a) + P) i) p =
      aeval ((x - a) + P) (bind₁ (fun i => X i + C (⟨a i, haM i⟩ : M)) p) := by
    rw [aeval_bind₁]
    refine congrArg (fun φ => aeval φ p) (funext fun i => ?_)
    simp [add_comm]
  rw [hxP, hb]
  exact hQ _

/-- Lemma P3a for a polynomial over `Ω` with coefficients in `M`: `|p(x + P)| = ‖p(a + Y)‖_c`. -/
theorem absVal_eval_add_eq_ambientGaussNorm {x a P : ι → HahnSeries ℝ κ} (hxM : ∀ i, x i ∈ M)
    (haM : ∀ i, a i ∈ M) (hxa : ∀ i, absVal (x i - a i) ≤ c i) (hP : IsGaussTuple M P c)
    (p : MvPolynomial ι (HahnSeries ℝ κ)) (hp : ∀ d, p.coeff d ∈ M) :
    absVal (eval (x + P) p) = ambientGaussNorm (bind₁ (fun i => X i + C (a i)) p) c := by
  obtain ⟨p', rfl⟩ := exists_map_eq_of_coeff_mem M p hp
  rw [eval_map, ← aeval_def, absVal_aeval_add_eq_gaussNorm hxM haM hxa hP p',
    ← ambientGaussNorm_map, map_bind₁]
  exact congrArg (fun f => ambientGaussNorm (bind₁ f _) c) (funext fun i => by simp)

/-- The centre moves by at most `max(c_j, ‖φ_j‖_c)`: if `g x = G(x)` and
`G(a + Y) = G(a) + φ(Y)`, then `|G_j(a) - g(a_j)| ≤ max(c_j, ‖φ_j‖_c)`. -/
theorem absVal_eval_sub_le {x a : ι → HahnSeries ℝ κ} (hxa : ∀ i, absVal (x i - a i) ≤ c i)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    {G : ι → MvPolynomial ι (HahnSeries ℝ κ)} (hGx : ∀ i, g (x i) = eval x (G i))
    {φ : ι → MvPolynomial ι M}
    (hφ : ∀ i, map (algebraMap M (HahnSeries ℝ κ)) (φ i) =
      aeval (fun j => X j + C (a j)) (G i) - C (eval a (G i))) (j : ι) :
    absVal (eval a (G j) - g (a j)) ≤ max (c j) (gaussNorm (φ j) c) := by
  have h1 : eval (x - a) ((φ j).map (algebraMap M (HahnSeries ℝ κ))) = g (x j) - eval a (G j) := by
    rw [hφ j, aeval_eq_bind₁, map_sub, eval_C, eval_bind₁, hGx j]
    exact congrArg (fun z => eval z (G j) - eval a (G j)) (funext fun i => by simp)
  have h2 : eval a (G j) - g (a j) =
      g (x j - a j) - eval (x - a) ((φ j).map (algebraMap M (HahnSeries ℝ κ))) := by
    rw [h1, map_sub]
    ring
  have h3 : absVal (eval (x - a) ((φ j).map (algebraMap M (HahnSeries ℝ κ)))) ≤
      gaussNorm (φ j) c := by
    rw [eval_map, ← aeval_def]
    exact absVal_aeval_le_gaussNorm (b := x - a) (fun i => hxa i) (φ j)
  rw [h2]
  exact (absVal.map_sub _ _).trans (max_le_max (by rw [hg]; exact hxa j) h3)

/-- **Lemma P3b (⇐).** Let `F ≤ M`, `a` a tuple in `M` with `|x_i - a_i| ≤ c_i`, `P` a Gauss
tuple of radii `c` over `M(x)`, `g` an isometric automorphism of `Ω` with `g(F) ⊆ F`, and `G` a
polynomial tuple over `F` with `g x = G(x)`. If the recentred map `φ(Y) = G(a + Y) - G(a)` is an
automorphism of the `c`-polydisc, then `G(x + P)` has the type of `x + P` over `F`, twisted by `g`:
`|p^g(G(x + P))| = |p(x + P)|` for every polynomial `p` over `F`. -/
theorem sameType_of_isPolydiscAut [IsAlgClosed κ] {F M : IntermediateField k (HahnSeries ℝ κ)}
    (hFM : F ≤ M) {e : ℕ} {x a P : Fin e → HahnSeries ℝ κ} {c : Fin e → ℝ≥0}
    (haM : ∀ i, a i ∈ M) (hxa : ∀ i, absVal (x i - a i) ≤ c i)
    (hP : IsGaussTuple (adjoinTuple M x) P c) (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hg : IsIsometric g) (hgF : ∀ f ∈ F, g f ∈ F)
    (G : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)) (hG : ∀ i d, (G i).coeff d ∈ F)
    (hGx : ∀ i, g (x i) = MvPolynomial.eval x (G i))
    (φ : Fin e → MvPolynomial (Fin e) M)
    (hφ : ∀ i, MvPolynomial.map (algebraMap M (HahnSeries ℝ κ)) (φ i) =
      MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (a j)) (G i) -
        MvPolynomial.C (MvPolynomial.eval a (G i)))
    (hφc : IsPolydiscAut c φ) (p : MvPolynomial (Fin e) (HahnSeries ℝ κ))
    (hp : ∀ d, p.coeff d ∈ F) :
    absVal (MvPolynomial.eval (fun i => MvPolynomial.eval (x + P) (G i))
        (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))) =
      absVal (MvPolynomial.eval (x + P) p) := by
  classical
  have hMM' : M ≤ adjoinTuple M x := le_adjoinTuple M x
  have hxM' : ∀ i, x i ∈ adjoinTuple M x := mem_adjoinTuple M x
  have haM' : ∀ i, a i ∈ adjoinTuple M x := fun i => hMM' (haM i)
  have hpg : ∀ d, (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)).coeff d ∈ F := fun d => by
    rw [coeff_map]
    exact hgF _ (hp d)
  set β : Fin e → HahnSeries ℝ κ := fun j => eval a (G j) with hβ
  have hβM : ∀ j, β j ∈ M := fun j => mvEval_mem_of_coeff_mem _ (fun d => hFM (hG j d)) haM
  have hφ' : ∀ j, bind₁ (fun i => X i + C (a i)) (G j) =
      (φ j).map (algebraMap M (HahnSeries ℝ κ)) + C (β j) := fun j => by
    rw [hφ j, aeval_eq_bind₁, sub_add_cancel]
  -- The value of `p^g ∘ G` at `x + P`.
  have hL : absVal (eval (fun i => eval (x + P) (G i))
      (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))) =
      ambientGaussNorm (bind₁ (fun i => X i + C (a i))
        (bind₁ G (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)))) c := by
    rw [← eval_bind₁]
    exact absVal_eval_add_eq_ambientGaussNorm hxM' haM' hxa hP _
      fun d => hMM' (hFM (coeff_bind₁_mem G hG _ hpg d))
  -- `p^g(G(a + Y)) = (p^g(β + Y)) ∘ φ`.
  set R := bind₁ (fun j => X j + C (β j)) (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))
  have hR : ∀ d, R.coeff d ∈ M := coeff_bind₁_mem _ (coeff_X_add_C_mem hβM) _
    fun d => hFM (hpg d)
  have h1 : bind₁ (fun i => X i + C (a i))
      (bind₁ G (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))) =
      bind₁ (fun j => (φ j).map (algebraMap M (HahnSeries ℝ κ))) R := by
    rw [bind₁_bind₁, bind₁_bind₁]
    exact congrArg (fun f => bind₁ f _) (funext fun j => by
      rw [hφ' j, map_add, bind₁_X_right, bind₁_C_right])
  have h2 : ambientGaussNorm (bind₁ (fun j => (φ j).map (algebraMap M (HahnSeries ℝ κ))) R) c =
      ambientGaussNorm R c := by
    obtain ⟨R', hR'⟩ := exists_map_eq_of_coeff_mem M R hR
    rw [← hR', ← map_bind₁, ambientGaussNorm_map, ambientGaussNorm_map, hφc.gaussNorm_bind₁]
  -- Move the centre from `β` to `g(a)`, and undo `g`.
  have h3 : R = bind₁ (fun j => X j + C (β j - g (a j)))
      (bind₁ (fun j => X j + C (g (a j))) (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))) := by
    rw [bind₁_bind₁]
    exact congrArg (fun f => bind₁ f _) (funext fun j => by
      rw [map_add, bind₁_X_right, bind₁_C_right, add_assoc, ← C_add, sub_add_cancel])
  have h4 : bind₁ (fun j => X j + C (g (a j))) (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) =
      (bind₁ (fun j => X j + C (a j)) p).map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) := by
    rw [map_bind₁]
    exact congrArg (fun f => bind₁ f _) (funext fun j => by simp)
  have hmove : ∀ j, absVal (β j - g (a j)) ≤ c j := fun j =>
    (absVal_eval_sub_le hxa hg hGx hφ j).trans (max_le le_rfl (hφc.2.1 j))
  rw [hL, h1, h2, h3, ambientGaussNorm_bind₁_add hmove, h4, ambientGaussNorm_map_of_isIsometric hg,
    absVal_eval_add_eq_ambientGaussNorm hxM' haM' hxa hP p fun d => hMM' (hFM (hp d))]

/-- **Lemma P3b (⇒).** Under the hypotheses of `sameType_of_isPolydiscAut`, with `a` algebraic over
`F` and `c > 0`, suppose `G(x + P)` has the type of `x + P` over `F`, twisted by `g`. Then the
recentred map `φ(Y) = G(a + Y) - G(a)` has `‖φ_i‖_c ≤ c_i` for every `i`. -/
theorem gaussNorm_le_of_sameType [IsAlgClosed κ] {F M : IntermediateField k (HahnSeries ℝ κ)}
    (hFM : F ≤ M) {e : ℕ} {x a P : Fin e → HahnSeries ℝ κ} {c : Fin e → ℝ≥0} (hc : ∀ i, 0 < c i)
    (haM : ∀ i, a i ∈ M) (ha : ∀ i, IsAlgebraic F (a i)) (hxa : ∀ i, absVal (x i - a i) ≤ c i)
    (hP : IsGaussTuple (adjoinTuple M x) P c) (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hg : IsIsometric g) (hgF : ∀ f ∈ F, g f ∈ F)
    (G : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ)) (hG : ∀ i d, (G i).coeff d ∈ F)
    (hGx : ∀ i, g (x i) = MvPolynomial.eval x (G i))
    (φ : Fin e → MvPolynomial (Fin e) M)
    (hφ : ∀ i, MvPolynomial.map (algebraMap M (HahnSeries ℝ κ)) (φ i) =
      MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (a j)) (G i) -
        MvPolynomial.C (MvPolynomial.eval a (G i)))
    (htype : ∀ p : MvPolynomial (Fin e) (HahnSeries ℝ κ), (∀ d, p.coeff d ∈ F) →
      absVal (MvPolynomial.eval (fun i => MvPolynomial.eval (x + P) (G i))
          (p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ))) =
        absVal (MvPolynomial.eval (x + P) p)) :
    ∀ i, gaussNorm (φ i) c ≤ c i := by
  classical
  intro i
  by_contra hN
  push Not at hN
  set N := gaussNorm (φ i) c with hNdef
  have hMM' : M ≤ adjoinTuple M x := le_adjoinTuple M x
  have hxM' : ∀ i, x i ∈ adjoinTuple M x := mem_adjoinTuple M x
  have haM' : ∀ i, a i ∈ adjoinTuple M x := fun i => hMM' (haM i)
  -- `Q = (x - a) + P` is a Gauss tuple over `M(x)`, and `x + P = a + Q`.
  set Q : Fin e → HahnSeries ℝ κ := (x - a) + P with hQdef
  have hQ : IsGaussTuple (adjoinTuple M x) Q c :=
    hP.add (fun j => sub_mem (hxM' j) (haM' j)) hxa
  have hzQ : ∀ j, (x + P) j = a j + Q j := fun j => by
    simp only [hQdef, Pi.add_apply, Pi.sub_apply]
    ring
  set β : HahnSeries ℝ κ := eval a (G i) with hβ
  have hβM : β ∈ M := mvEval_mem_of_coeff_mem _ (fun d => hFM (hG i d)) haM
  have hβg : absVal (β - g (a i)) ≤ N :=
    (absVal_eval_sub_le hxa hg hGx hφ i).trans (max_le hN.le le_rfl)
  -- The minimal polynomial `μ` of `a_i` over `F`, split over `Ω`.
  set μ := minpoly F (a i)
  have hint : IsIntegral F (a i) := (ha i).isIntegral
  set μΩ := μ.map (algebraMap F (HahnSeries ℝ κ)) with hμΩ
  have hμΩm : μΩ.Monic := (minpoly.monic hint).map _
  set s := μΩ.roots
  have hsplit : (s.map fun r => Polynomial.X - Polynomial.C r).prod = μΩ :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hμΩm
      IsAlgClosed.card_roots_eq_natDegree
  have has : a i ∈ s := by
    rw [Polynomial.mem_roots hμΩm.ne_zero, Polynomial.IsRoot, hμΩ, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval]
  -- The test polynomial `p = μ(Y_i)`, with coefficients in `F`.
  set p : MvPolynomial (Fin e) (HahnSeries ℝ κ) := μΩ.eval₂ C (X i) with hpdef
  have hpF : p = (μ.eval₂ C (X i)).map (algebraMap F (HahnSeries ℝ κ)) := by
    rw [Polynomial.hom_eval₂, map_comp_C, map_X, hpdef, hμΩ, Polynomial.eval₂_map]
  have hp : ∀ d, p.coeff d ∈ F := fun d => by
    rw [hpF, coeff_map]
    exact (μ.eval₂ C (X i) |>.coeff d).2
  have hpg : p.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) =
      (μΩ.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)).eval₂ C (X i) := by
    rw [hpdef, Polynomial.hom_eval₂, map_comp_C, map_X, Polynomial.eval₂_map, hμΩ,
      Polynomial.map_map, Polynomial.eval₂_map, RingHom.comp_assoc]
  have h := htype p hp
  rw [hpg, eval_eval₂_C, eval_X, hpdef, eval_eval₂_C, eval_X] at h
  -- The right side: `|μ(x_i + P_i)| ≤ ∏_r max(c_i, |a_i - r|)`.
  have hRHS : absVal (μΩ.eval ((x + P) i)) ≤
      (s.map fun r => max (c i) (absVal (a i - r))).prod := by
    rw [← hsplit, Polynomial.eval_multiset_prod, Multiset.map_map, map_multiset_prod,
      Multiset.map_map]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun r _ => ?_
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hzQ i, add_comm (a i), add_sub_assoc, ← hQ.absVal_eq i]
    exact absVal.map_add _ _
  -- The left side: `μ^g(G_i(x + P))` is the value at `Q` of `H = ∏_r (β - g(r) + φ_i(Y))`.
  set φΩ := (φ i).map (algebraMap M (HahnSeries ℝ κ)) with hφΩ
  set H : MvPolynomial (Fin e) (HahnSeries ℝ κ) :=
    (μΩ.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)).eval₂ C (C β + φΩ) with hHdef
  have hHQ : eval Q H = (μΩ.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)).eval
      (eval (x + P) (G i)) := by
    rw [hHdef, eval_eval₂_C]
    congr 1
    have hφi := hφ i
    rw [aeval_eq_bind₁] at hφi
    rw [map_add, eval_C, hφΩ, hφi, map_sub, eval_C, eval_bind₁, add_sub_cancel]
    exact congrArg (fun z => eval z (G i)) (funext fun j => by
      simp only [map_add, eval_X, eval_C]
      rw [hzQ j, add_comm])
  have hHM : ∀ d, H.coeff d ∈ adjoinTuple M x := by
    have hy : ∀ d, (C β + φΩ).coeff d ∈ adjoinTuple M x := fun d => by
      rw [MvPolynomial.coeff_add, coeff_C, hφΩ, coeff_map]
      refine add_mem ?_ (hMM' ((φ i).coeff d).2)
      split_ifs
      exacts [hMM' hβM, zero_mem _]
    obtain ⟨y', hy'⟩ := exists_map_eq_of_coeff_mem _ _ hy
    obtain ⟨m', hm'⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts
      (f := algebraMap (adjoinTuple M x) (HahnSeries ℝ κ)) _).2 fun n => by
        rw [Polynomial.coeff_map, hμΩ, Polynomial.coeff_map]
        exact ⟨⟨_, hMM' (hFM (hgF _ (μ.coeff n).2))⟩, rfl⟩ :
        μΩ.map (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) ∈ Polynomial.lifts _)
    have hH' : H = (m'.eval₂ C y').map (algebraMap (adjoinTuple M x) (HahnSeries ℝ κ)) := by
      rw [Polynomial.hom_eval₂, map_comp_C, hy', hHdef, ← hm', Polynomial.eval₂_map]
    intro d
    rw [hH', coeff_map]
    exact (m'.eval₂ C y' |>.coeff d).2
  obtain ⟨H', hH'⟩ := exists_map_eq_of_coeff_mem _ H hHM
  have hHval : absVal (eval Q H) = ambientGaussNorm H c := by
    rw [← hH', eval_map, ← aeval_def, ambientGaussNorm_map]
    exact hQ H'
  have hHprod : H = (s.map fun r => C (β - g r) + φΩ).prod := by
    rw [hHdef, ← hsplit, Polynomial.map_multiset_prod, Polynomial.eval₂_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe, C_sub]
    ring
  have hφΩ0 : constantCoeff φΩ = 0 := by
    have hφi := hφ i
    rw [aeval_eq_bind₁] at hφi
    rw [hφΩ, ← eval_zero, hφi, map_sub, eval_C, eval_bind₁, sub_eq_zero]
    exact congrArg (fun z => eval z (G i)) (funext fun j => by simp)
  have hφΩN : ambientGaussNorm φΩ c = N := ambientGaussNorm_map M (φ i)
  have hLHS : (s.map fun r => max (absVal (a i - r)) N).prod ≤ absVal (eval Q H) := by
    rw [hHval, hHprod]
    refine le_trans ?_ (prod_ambientGaussNorm_le hc _)
    rw [Multiset.map_map]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun r _ => ?_
    refine le_trans ?_ ((max_le_ambientGaussNorm_C_add (c := c) (β - g r) hφΩ0).trans_eq' rfl)
    rw [hφΩN]
    refine max_le ?_ (le_max_right _ _)
    have : a i - r = g.symm (g (a i) - β + (β - g r)) := by
      rw [sub_add_sub_cancel, ← map_sub, RingEquiv.symm_apply_apply]
    rw [this, ← hg (g.symm _), RingEquiv.apply_symm_apply]
    refine (absVal.map_add _ _).trans (max_le ?_ (le_max_left _ _))
    rw [← Valuation.map_neg, neg_sub]
    exact hβg.trans (le_max_right _ _)
  -- The factor at `r = a_i` is `N` on the left and `c_i` on the right.
  have hlt : (s.map fun r => max (c i) (absVal (a i - r))).prod <
      (s.map fun r => max (absVal (a i - r)) N).prod := by
    rw [← Multiset.cons_erase has, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons, sub_self, map_zero, max_eq_left zero_le, max_eq_right zero_le]
    have hpos : 0 < ((s.erase (a i)).map fun r => max (c i) (absVal (a i - r))).prod :=
      pos_iff_ne_zero.2 (Multiset.prod_ne_zero fun h0 => by
        obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 h0
        exact (hc i).ne' (le_antisymm (hr ▸ le_max_left _ _) zero_le))
    calc _ < N * ((s.erase (a i)).map fun r => max (c i) (absVal (a i - r))).prod :=
          mul_lt_mul_of_pos_right hN hpos
      _ ≤ _ := mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map₀ _ _
          (fun _ _ => zero_le) fun r _ => max_le ((le_max_right _ _).trans' hN.le)
            (le_max_left _ _)) zero_le
  rw [hHQ] at hLHS
  exact absurd h (ne_of_gt (hRHS.trans_lt (hlt.trans_le hLHS)))

end LemmaP

end Singularity.Charts
