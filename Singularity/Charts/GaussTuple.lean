/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# Operations on Gauss tuples

Section 20.2 of Volume 10 uses three operations on Gauss tuples (Definition 20.2.3(a), `Charts.IsGaussTuple`). Let `a` be a Gauss tuple of radii `c` over a subfield `F` of `Ω`. This file proves two of them.

(G1) Every sub-tuple of `a` is a Gauss tuple over `F` with the corresponding radii, and if `ε, e` are tuples in `F` with `|ε_i| = 1` and `|e_i| ≤ c_i`, then `(ε_i a_i + e_i)_i` is a Gauss tuple of radii `c` over `F`.

(G3) If every element of a subfield `F'` is a limit of elements of `F`, then `a` is a Gauss tuple of radii `c` over `F'`.

It also proves Lemma 20.2.9(b), the shift invariance of the Gauss norm: `‖P(Y + e)‖_c = ‖P‖_c` when `|e_i| ≤ c_i`.

## Main definitions and results

* `Charts.gaussNorm`: the Gauss norm `‖P‖_c = max_d |P_d| c^d` of a polynomial.
* `Charts.absVal_aeval_le_gaussNorm`: if `|b_i| ≤ c_i` for all `i`, then `|P(b)| ≤ ‖P‖_c`.
* `Charts.gaussNorm_add_le`, `Charts.gaussNorm_mul_le`: the Gauss norm is ultrametric and submultiplicative.
* `Charts.gaussNorm_bind₁_add`: Lemma 20.2.9(b), shift invariance.
* `Charts.IsGaussTuple.absVal_eq`: a Gauss tuple of radii `c` has `|a_i| = c_i`.
* `Charts.IsGaussTuple.comp`: (G1), sub-tuples.
* `Charts.IsGaussTuple.mul_add`: (G1), units and translations.
* `Charts.IsGaussTuple.of_limit`: (G3), closure.

## The proof

The book proves the translation part of (G1) and Lemma 20.2.9(b) by expanding `P(Y + e)` with binomial coefficients. This file argues with values for (G1). For Lemma 20.2.9(b), there may be no Gauss tuple over `F` to evaluate at, so it uses that the Gauss norm is ultrametric and submultiplicative, with `‖Y_i + e_i‖_c = c_i`; this gives `‖P(Y + e)‖_c ≤ ‖P‖_c`, and substituting `Y - e` back gives the other inequality. The bound `|P(b)| ≤ ‖P‖_c` for `|b_i| ≤ c_i` is the ultrametric inequality. With `Q = P(εY + e)` and `a' = ε^{-1}(a - e)`, which also has `|a'_i| ≤ c_i`, this gives `‖P‖_c = |P(a)| = |Q(a')| ≤ ‖Q‖_c = |Q(a)| = |P(εa + e)| ≤ ‖P‖_c`.

(G2), towers of Gauss tuples, is in `Singularity.Charts.GaussTower`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}

/-- The Gauss norm `‖P‖_c = max_d |P_d| c^d` of a polynomial `P = ∑ P_d Y^d` over the subfield `F` (Definition 20.2.3(a)). A tuple `a` is a Gauss tuple of radii `c` over `F` when `|P(a)| = ‖P‖_c` for every `P`. -/
noncomputable def gaussNorm (P : MvPolynomial ι F) (c : ι → ℝ≥0) : ℝ≥0 :=
  P.support.sup fun d => absVal (P.coeff d : HahnSeries ℝ κ) * d.prod fun i e => c i ^ e

/-- If `|b_i| ≤ c_i` for every `i`, then `|P(b)| ≤ ‖P‖_c`, by the ultrametric inequality. -/
theorem absVal_aeval_le_gaussNorm {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (hb : ∀ i, absVal (b i) ≤ c i) (P : MvPolynomial ι F) :
    absVal (MvPolynomial.aeval b P) ≤ gaussNorm P c := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun d => absVal (P.coeff d : HahnSeries ℝ κ) *
    d.prod fun i e => c i ^ e) hd)
  rw [map_mul, map_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => ?_) zero_le
  rw [map_pow]
  exact pow_le_pow_left₀ zero_le (hb i) _

/-- Each term of `P` is bounded by the Gauss norm: `|P_d| c^d ≤ ‖P‖_c`. -/
theorem coeff_mul_le_gaussNorm (P : MvPolynomial ι F) (c : ι → ℝ≥0) (d : ι →₀ ℕ) :
    absVal (P.coeff d : HahnSeries ℝ κ) * (d.prod fun i e => c i ^ e) ≤ gaussNorm P c := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => absVal (P.coeff d : HahnSeries ℝ κ) *
      d.prod fun i e => c i ^ e) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, ZeroMemClass.coe_zero, map_zero, zero_mul]
    exact zero_le

section GaussNorm

variable {c : ι → ℝ≥0}

theorem gaussNorm_le {P : MvPolynomial ι F} {μ : ℝ≥0}
    (h : ∀ d, absVal (P.coeff d : HahnSeries ℝ κ) * (d.prod fun i e => c i ^ e) ≤ μ) :
    gaussNorm P c ≤ μ :=
  Finset.sup_le fun d _ => h d

theorem gaussNorm_monomial (d : ι →₀ ℕ) (a : F) :
    gaussNorm (MvPolynomial.monomial d a) c = absVal (a : HahnSeries ℝ κ) * d.prod fun i e => c i ^ e := by
  classical
  rw [gaussNorm, MvPolynomial.support_monomial]
  split_ifs with ha
  · rw [ha, Finset.sup_empty, ZeroMemClass.coe_zero, map_zero, zero_mul]
    rfl
  · rw [Finset.sup_singleton]
    simp

theorem gaussNorm_C (a : F) : gaussNorm (MvPolynomial.C a : MvPolynomial ι F) c = absVal (a : HahnSeries ℝ κ) := by
  rw [MvPolynomial.C_apply, gaussNorm_monomial, Finsupp.prod_zero_index, mul_one]

theorem gaussNorm_X (i : ι) : gaussNorm (MvPolynomial.X i : MvPolynomial ι F) c = c i := by
  rw [MvPolynomial.X, gaussNorm_monomial]
  simp [Finsupp.prod_single_index]

/-- The Gauss norm is ultrametric. -/
theorem gaussNorm_add_le (P Q : MvPolynomial ι F) :
    gaussNorm (P + Q) c ≤ max (gaussNorm P c) (gaussNorm Q c) :=
  gaussNorm_le fun d => by
    have h : ((P + Q).coeff d : HahnSeries ℝ κ) = P.coeff d + Q.coeff d := by
      simp
    rw [h]
    refine (mul_le_mul_of_nonneg_right (absVal.map_add _ _) zero_le).trans ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    exact max_le_max (coeff_mul_le_gaussNorm P c d) (coeff_mul_le_gaussNorm Q c d)

theorem gaussNorm_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial ι F) {μ : ℝ≥0}
    (h : ∀ x ∈ s, gaussNorm (f x) c ≤ μ) : gaussNorm (∑ x ∈ s, f x) c ≤ μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact gaussNorm_le fun d => by simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (gaussNorm_add_le _ _).trans (max_le (h x (Finset.mem_insert_self x s))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

/-- The Gauss norm is submultiplicative. -/
theorem gaussNorm_mul_le (P Q : MvPolynomial ι F) :
    gaussNorm (P * Q) c ≤ gaussNorm P c * gaussNorm Q c := by
  classical
  refine gaussNorm_le fun d => ?_
  rcases eq_or_ne (d.prod fun i e => c i ^ e) 0 with hm | hm
  · rw [hm, mul_zero]
    exact zero_le
  rw [MvPolynomial.coeff_mul, AddSubmonoidClass.coe_finsetSum, ← le_div_iff₀ (pos_iff_ne_zero.2 hm)]
  refine Valuation.map_sum_le _ fun x hx => ?_
  rw [le_div_iff₀ (pos_iff_ne_zero.2 hm), ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx,
    Finsupp.prod_add_index' (h := fun i e => c i ^ e) (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
    MulMemClass.coe_mul, map_mul, mul_mul_mul_comm]
  exact mul_le_mul' (coeff_mul_le_gaussNorm P c x.1) (coeff_mul_le_gaussNorm Q c x.2)

theorem gaussNorm_pow_le (P : MvPolynomial ι F) (n : ℕ) : gaussNorm (P ^ n) c ≤ gaussNorm P c ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one MvPolynomial.C, gaussNorm_C, OneMemClass.coe_one, map_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (gaussNorm_mul_le _ _).trans (mul_le_mul_left ih _)

theorem gaussNorm_prod_le {α : Type*} (s : Finset α) (f : α → MvPolynomial ι F) :
    gaussNorm (∏ x ∈ s, f x) c ≤ ∏ x ∈ s, gaussNorm (f x) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← map_one MvPolynomial.C, gaussNorm_C,
      OneMemClass.coe_one, map_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (gaussNorm_mul_le _ _).trans (mul_le_mul_right ih _)

/-- Substituting `Y + e` with `|e_i| ≤ c_i` does not increase the Gauss norm. -/
theorem gaussNorm_bind₁_le {e : ι → F} (he : ∀ i, absVal (e i : HahnSeries ℝ κ) ≤ c i)
    (P : MvPolynomial ι F) :
    gaussNorm (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (e i)) P) c ≤
      gaussNorm P c := by
  have hX : ∀ i, gaussNorm (MvPolynomial.X i + MvPolynomial.C (e i) : MvPolynomial ι F) c ≤ c i :=
    fun i => (gaussNorm_add_le _ _).trans (max_le (gaussNorm_X i).le ((gaussNorm_C _).trans_le (he i)))
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine gaussNorm_sum_le _ _ fun d _ => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine ((gaussNorm_mul_le _ _).trans (mul_le_mul_right ((gaussNorm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => (gaussNorm_pow_le _ _).trans
      (pow_le_pow_left₀ zero_le (hX i) _))) _)).trans ?_
  rw [gaussNorm_C]
  exact coeff_mul_le_gaussNorm P c d

/-- **Lemma 20.2.9(b), shift invariance.** If `|e_i| ≤ c_i` for every `i`, then `‖P(Y + e)‖_c = ‖P‖_c` for every polynomial `P` over `F`. -/
theorem gaussNorm_bind₁_add {e : ι → F} (he : ∀ i, absVal (e i : HahnSeries ℝ κ) ≤ c i)
    (P : MvPolynomial ι F) :
    gaussNorm (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (e i)) P) c =
      gaussNorm P c := by
  refine le_antisymm (gaussNorm_bind₁_le he P) ?_
  have he' : ∀ i, absVal ((-e i : F) : HahnSeries ℝ κ) ≤ c i := fun i => by
    rw [IntermediateField.coe_neg, Valuation.map_neg]
    exact he i
  have hid : (fun i => MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (-e j))
      (MvPolynomial.X i + MvPolynomial.C (e i))) = (MvPolynomial.X : ι → MvPolynomial ι F) :=
    funext fun i => by simp
  have hP : MvPolynomial.bind₁ (fun j => MvPolynomial.X j + MvPolynomial.C (-e j))
      (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (e i)) P) = P := by
    rw [MvPolynomial.bind₁_bind₁, hid, MvPolynomial.bind₁_X_left]
    rfl
  conv_lhs => rw [← hP]
  exact gaussNorm_bind₁_le he' _

end GaussNorm

namespace IsGaussTuple

variable {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}

/-- A Gauss tuple `a` of radii `c` has `|a_i| = c_i`, the case `P = Y_i`. -/
theorem absVal_eq (h : IsGaussTuple F a c) (i : ι) : absVal (a i) = c i := by
  classical
  have hi := h (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at hi
  rw [hi, MvPolynomial.support_X, Finset.sup_singleton]
  simp [Finsupp.prod_single_index]

/-- **(G1), sub-tuples** (Section 20.2 of Volume 10). If `a` is a Gauss tuple of radii `c` over `F` and `f : ι' → ι` is injective, then `a ∘ f` is a Gauss tuple of radii `c ∘ f` over `F`. -/
theorem comp (h : IsGaussTuple F a c) {ι' : Type*} {f : ι' → ι} (hf : Function.Injective f) :
    IsGaussTuple F (a ∘ f) (c ∘ f) := by
  classical
  intro P
  have hP := h (MvPolynomial.rename f P)
  rw [MvPolynomial.aeval_rename] at hP
  rw [hP, MvPolynomial.support_rename_of_injective hf, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp only [Function.comp_apply]
  rw [MvPolynomial.coeff_rename_mapDomain f hf,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]

/-- **(G1), units and translations** (Section 20.2 of Volume 10). If `a` is a Gauss tuple of radii `c` over `F`, and `ε, e` are tuples in `F` with `|ε_i| = 1` and `|e_i| ≤ c_i`, then `(ε_i a_i + e_i)_i` is a Gauss tuple of radii `c` over `F`. -/
theorem mul_add (h : IsGaussTuple F a c) {ε e : ι → F}
    (hε : ∀ i, absVal (ε i : HahnSeries ℝ κ) = 1) (he : ∀ i, absVal (e i : HahnSeries ℝ κ) ≤ c i) :
    IsGaussTuple F (fun i => (ε i : HahnSeries ℝ κ) * a i + (e i : HahnSeries ℝ κ)) c := by
  intro P
  have hε0 : ∀ i, (ε i : HahnSeries ℝ κ) ≠ 0 := fun i h0 => by
    have := hε i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hb : ∀ i, absVal ((ε i : HahnSeries ℝ κ) * a i + (e i : HahnSeries ℝ κ)) ≤ c i := fun i =>
    (absVal.map_add _ _).trans (max_le (by rw [map_mul, hε i, one_mul, h.absVal_eq i]) (he i))
  have ha' : ∀ i, absVal ((ε i : HahnSeries ℝ κ)⁻¹ * (a i - (e i : HahnSeries ℝ κ))) ≤ c i := fun i => by
    rw [map_mul, map_inv₀, hε i, inv_one, one_mul]
    exact (absVal.map_sub _ _).trans (max_le (h.absVal_eq i).le (he i))
  set Q : MvPolynomial ι F :=
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (ε i) * MvPolynomial.X i + MvPolynomial.C (e i)) P
  have hQa : MvPolynomial.aeval a Q =
      MvPolynomial.aeval (fun i => (ε i : HahnSeries ℝ κ) * a i + (e i : HahnSeries ℝ κ)) P := by
    rw [MvPolynomial.aeval_bind₁]
    refine congrArg (fun φ => MvPolynomial.aeval φ P) (funext fun i => ?_)
    simp
  have hQa' : MvPolynomial.aeval (fun i => (ε i : HahnSeries ℝ κ)⁻¹ * (a i - (e i : HahnSeries ℝ κ))) Q =
      MvPolynomial.aeval a P := by
    rw [MvPolynomial.aeval_bind₁]
    refine congrArg (fun φ => MvPolynomial.aeval φ P) (funext fun i => ?_)
    simp [mul_inv_cancel_left₀ (hε0 i)]
  refine le_antisymm (absVal_aeval_le_gaussNorm hb P) ?_
  calc gaussNorm P c = absVal (MvPolynomial.aeval a P) := (h P).symm
    _ = absVal (MvPolynomial.aeval (fun i => (ε i : HahnSeries ℝ κ)⁻¹ * (a i - (e i : HahnSeries ℝ κ))) Q) := by
        rw [hQa']
    _ ≤ gaussNorm Q c := absVal_aeval_le_gaussNorm ha' Q
    _ = absVal (MvPolynomial.aeval a Q) := (h Q).symm
    _ = _ := by rw [hQa]

/-- **(G3), closure** (Section 20.2 of Volume 10). If `a` is a Gauss tuple of radii `c` over `F`, and every element of a subfield `F'` is a limit of elements of `F`, then `a` is a Gauss tuple of radii `c` over `F'`. The book takes `F ⊆ F'`, which the proof does not use. -/
theorem of_limit (h : IsGaussTuple F a c) {F' : IntermediateField k (HahnSeries ℝ κ)}
    (hlim : ∀ f ∈ F', ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ F, absVal (f - g) < ε) :
    IsGaussTuple F' a c := by
  classical
  intro P
  refine le_antisymm (absVal_aeval_le_gaussNorm (fun i => (h.absVal_eq i).le) P) ?_
  change gaussNorm P c ≤ _
  set μ := gaussNorm P c with hμ
  rcases eq_or_ne μ 0 with hμ0 | hμ0
  · rw [hμ0]
    exact zero_le
  have hμpos : 0 < μ := pos_iff_ne_zero.2 hμ0
  set cd : (ι →₀ ℕ) → ℝ≥0 := fun d => d.prod fun i e => c i ^ e with hcd
  have hP0 : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hμ0 (by rw [hμ, gaussNorm, h0, Finset.sup_empty]; rfl)
  obtain ⟨d₀, hd₀, hμd₀⟩ := Finset.exists_mem_eq_sup P.support hP0
    fun d => absVal (P.coeff d : HahnSeries ℝ κ) * cd d
  have happrox : ∀ d, ∃ g : F, absVal ((P.coeff d : HahnSeries ℝ κ) - (g : HahnSeries ℝ κ)) * cd d < μ := by
    intro d
    rcases eq_or_ne (cd d) 0 with hc | hc
    · exact ⟨0, by rw [hc, mul_zero]; exact hμpos⟩
    obtain ⟨g, hg, hlt⟩ := hlim _ (P.coeff d).2 (μ / cd d) (div_pos hμpos (pos_iff_ne_zero.2 hc))
    exact ⟨⟨g, hg⟩, (lt_div_iff₀ (pos_iff_ne_zero.2 hc)).1 hlt⟩
  choose g hg using happrox
  set P' : MvPolynomial ι F := ∑ d ∈ P.support, MvPolynomial.monomial d (g d) with hP'
  have hcoeff : ∀ d, P'.coeff d = if d ∈ P.support then g d else 0 := fun d => by
    rw [hP', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hterm : ∀ (x : HahnSeries ℝ κ) (d : ι →₀ ℕ),
      absVal (x * ∏ i ∈ d.support, a i ^ d i) = absVal x * cd d := fun x d => by
    rw [map_mul, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, h.absVal_eq i]
  have hPa : MvPolynomial.aeval a P =
      ∑ d ∈ P.support, (P.coeff d : HahnSeries ℝ κ) * ∏ i ∈ d.support, a i ^ d i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    rfl
  have hP'a : MvPolynomial.aeval a P' =
      ∑ d ∈ P.support, (g d : HahnSeries ℝ κ) * ∏ i ∈ d.support, a i ^ d i := by
    rw [hP', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial]
    rfl
  have hdiff : absVal (MvPolynomial.aeval a P - MvPolynomial.aeval a P') < μ := by
    rw [hPa, hP'a, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ hμ0 fun d _ => ?_
    rw [← sub_mul, hterm]
    exact hg d
  have hP'μ : absVal (MvPolynomial.aeval a P') = μ := by
    rw [h P']
    have hgd : ∀ d, absVal (g d : HahnSeries ℝ κ) * cd d ≤ μ := fun d => by
      have hle' : absVal (g d : HahnSeries ℝ κ) ≤
          max (absVal (P.coeff d : HahnSeries ℝ κ)) (absVal ((P.coeff d : HahnSeries ℝ κ) - (g d : HahnSeries ℝ κ))) := by
        have := absVal.map_sub (P.coeff d : HahnSeries ℝ κ) ((P.coeff d : HahnSeries ℝ κ) - (g d : HahnSeries ℝ κ))
        rwa [sub_sub_cancel] at this
      refine (mul_le_mul_of_nonneg_right hle' zero_le).trans ?_
      rw [max_mul_of_nonneg _ _ zero_le]
      refine max_le ?_ (hg d).le
      by_cases hd : d ∈ P.support
      · exact Finset.le_sup (f := fun d => absVal (P.coeff d : HahnSeries ℝ κ) * cd d) hd
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    refine le_antisymm (Finset.sup_le fun d _ => ?_) ?_
    · rw [hcoeff]
      split_ifs
      · exact hgd d
      · simp
    · have hcd₀ : cd d₀ ≠ 0 := fun h0 => hμ0 (by
        change P.support.sup (fun d => absVal (P.coeff d : HahnSeries ℝ κ) * cd d) = 0
        rw [hμd₀, h0, mul_zero])
      have hlt : absVal ((g d₀ : HahnSeries ℝ κ) - (P.coeff d₀ : HahnSeries ℝ κ)) <
          absVal (P.coeff d₀ : HahnSeries ℝ κ) := by
        rw [Valuation.map_sub_swap]
        refine lt_of_mul_lt_mul_right ?_ (zero_le (a := cd d₀))
        rw [← hμd₀]
        exact hg d₀
      have hgeq := Valuation.map_eq_of_sub_lt absVal hlt
      have hg0 : g d₀ ≠ 0 := fun h0 => by
        rw [h0] at hlt
        simp at hlt
      have hmem : d₀ ∈ P'.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        simpa [hd₀] using hg0
      refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun d => absVal (P'.coeff d : HahnSeries ℝ κ) *
        d.prod fun i e => c i ^ e) hmem)
      simp only [hcoeff, hd₀, ↓reduceIte]
      rw [hgeq]
      exact hμd₀
  have hsum : MvPolynomial.aeval a P =
      MvPolynomial.aeval a P' + (MvPolynomial.aeval a P - MvPolynomial.aeval a P') := by ring
  rw [hsum, Valuation.map_add_eq_of_lt_left _ (hP'μ ▸ hdiff), hP'μ]

end IsGaussTuple

end Singularity.Charts
