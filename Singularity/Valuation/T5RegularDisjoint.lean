/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingHAlgMax
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A special case of Lang VIII.4.12 and the converse of Lemma 9.35.19, part 6

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4. It proves the named proposition `NineTermConverse` of `Singularity.T5SettingHAttained` (the converse of Lemma 9.35.19, part 6). With it, `Singularity.T5SettingHAttained.bothForms_iff` holds without a named proposition.

The handbook gets `NineTermConverse` from Lang, Algebra, Chapter VIII, Theorem 4.12: a regular extension is linearly disjoint from each free extension. The proof here uses only the special case below, which has a short proof.

## Main results

* **The regular extension step.** `mem_closure_of_isAlg`: let `A ≤ N`, let `A` be algebraically closed in `N`, and let `t` be transcendental over `N`. Then `A(t)` is algebraically closed in `N(t)`. The proof clears the denominators and uses that `Ω[X]` is integrally closed.
* **The degree of the minimal polynomial.** `natDegree_minpoly_le`: let `F ≤ M`, and let `F` be algebraically closed in `M`. Then the minimal polynomial over `F` of an element `α` integral over `F` divides no polynomial of smaller degree over `M`. So the degree of `α` over `M` is its degree over `F`.
* **The linear disjointness (Lang VIII.4.12, the special case).** `mem_of_sum_mem`: let `F ≤ M`, and let `F` be algebraically closed in `M`. Let `b_i` be separable over `F`, let `w_i ∈ M` be linearly independent over `F`, and let `∑ b_i w_i ∈ M`. Then each `b_i` lies in `F`. The proof uses a primitive element of `F(b_1, ..., b_n)`.
* **The projection step.** `nineTerm_of_mem_closure`: let `a₀ + a₁ t₂ + u t₂ ^ p = a₀' + a₁' t₁ + u' t₁ ^ p` with `a₀, a₁, u ∈ N₁` and `a₀', a₁', u' ∈ A(t₂)`. Then the element is a nine term element with coefficients in `A`. The proof applies an `A`-linear projection onto `A + A t₁ + A t₁ ^ p` to the coefficients of a polynomial identity.
* **`NineTermConverse`.** `nineTermConverse_of_algClosed`: let `A ≤ N₁`, `t₁ ∈ N₁`, let `A` be algebraically closed in `N₁`, let `t₁` be transcendental over `A`, let `t₂` be transcendental over `N₁`, and let each element of `B₂` be separable over `A(t₂)`. Then `NineTermConverse p A N₁ B₂ t₁ t₂` holds. `bothForms_iff_of_algClosed` is Lemma 9.35.19, part 6, under these hypotheses.
* **Setting H.** `nineTermConverse_settingH` and `bothForms_iff_settingH`: the same results with `A = h(K₀)` and `N₁ ≤ H`, where `h(K₀)` is algebraically closed in `N₁` by `Singularity.T5SettingHAlgMax.hK0AlgMaximal`.

## The choices

* The special case of Lang VIII.4.12 is the form that the proof uses. Let `F = A(t₂)` and `M = N₁(t₂)`. Then `F` is algebraically closed in `M` (`mem_closure_of_isAlg`), and `B₂` is separable over `F`. So `M` is linearly disjoint over `F` from `F(a₀', a₁', u')`. The handbook also uses that `N₁` is separable over `A(t₁)`. This proof does not need it.
* The separability of `B₂` over `A(t₂)` is a hypothesis. In Setting H, `B₂ = h(K₀(t₂))` is the henselization of `K₀(t₂)`, so it is separable over `K₀(t₂)` and thus over `h(K₀)(t₂)`.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* The general form of Lang VIII.4.12 (a regular extension is linearly disjoint from each free extension) is not proved. Only the special case above is proved.
* That each element of `B₂` is separable over `h(K₀)(t₂)` is a hypothesis of `nineTermConverse_settingH`. Its proof from the henselization `B₂ = h(K₀(t₂))` is not formalized.

## References

* The handbook, Volume 9, Section 9.35 (Lemma 9.35.19, parts 1 and 6) and Section 3.60 (Setting H).
* S. Lang, Algebra, revised third edition, Springer, 2002, Chapter VIII, Theorem 4.12.
* The plan of Target T5 (issue #678).
-/

open Polynomial

namespace Singularity

namespace T5RegularDisjoint

open T5DominantCounterexample T5SettingH T5SettingHAttained T5SettingHAlgMax

/-! ### Polynomials with coefficients in a subfield -/

section Coeffs

variable {Ω : Type*} [Field Ω]

theorem exists_lift {L : Subfield Ω} {f : (Polynomial Ω)} (hf : f ∈ coeffs L) :
    ∃ q : (Polynomial L), q.map (algebraMap L Ω) = f :=
  (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => (mem_iff_mem_range L _).1 (mem_coeffs.1 hf n))

theorem map_mem_coeffs {L : Subfield Ω} (q : (Polynomial L)) : q.map (algebraMap L Ω) ∈ coeffs L :=
  mem_coeffs.2 fun n => by
    rw [coeff_map]
    exact (mem_iff_mem_range L _).2 ⟨_, rfl⟩

theorem isAlg_of_isIntegral {L : Subfield Ω} {y : Ω} (h : IsIntegral L y) :
    ∃ f ∈ coeffs L, f ≠ 0 ∧ f.eval y = 0 :=
  (exists_coeffs_iff_isAlgebraic (mem_iff_mem_range L)).2 h.isAlgebraic

theorem subfield_smul (A : Subfield Ω) (a : A) (x : Ω) : a • x = (a : Ω) * x := rfl

theorem pow_mul_div_pow {K : Type*} [Field K] {p q : K} (hq : q ≠ 0) {i d : ℕ} (hid : i ≤ d)
    (c : K) : q ^ d * (c * (p / q) ^ i) = c * p ^ i * q ^ (d - i) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hid
  have hqi : q ^ i ≠ 0 := pow_ne_zero _ hq
  rw [div_pow, Nat.add_sub_cancel_left]
  calc q ^ (i + e) * (c * (p ^ i / q ^ i)) = c * p ^ i * q ^ e * (q ^ i / q ^ i) := by
        rw [pow_add]; ring
    _ = c * p ^ i * q ^ e := by rw [div_self hqi, mul_one]

/-- If `s ∈ N` is transcendental over `A ≤ N`, and `t` is transcendental over `N`, then `s` is transcendental over `A(t)`. -/
theorem not_isAlg_closure {A N : Subfield Ω} (hAN : A ≤ N) {s t : Ω} (hs : s ∈ N)
    (hsA : ¬ ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval s = 0)
    (ht : ¬ ∃ f ∈ coeffs N, f ≠ 0 ∧ f.eval t = 0) :
    ¬ ∃ f ∈ coeffs (Subfield.closure ((A : Set Ω) ∪ {t})), f ≠ 0 ∧ f.eval s = 0 := by
  intro hs'
  obtain ⟨Φ, hΦ, hΦ0, hΦs⟩ := exists_cleared hs'
  exact hsA (isAlg_of_cleared hAN hs ht hΦ (fun h => hΦ0 (by rw [h, Polynomial.map_zero])) hΦs)

end Coeffs

/-! ### The regular extension step -/

section Regular

variable {Ω : Type*} [Field Ω]

attribute [local instance] Polynomial.algebra in
/-- Let `S ∈ Ω[X]` be a root of a monic polynomial over `A[X]`. Then each coefficient of `S` is integral over `A`. -/
theorem isIntegral_coeff_of_root {A : Subfield Ω} {Ψ : Polynomial (Polynomial A)} (hΨ : Ψ.Monic)
    {S : (Polynomial Ω)} (hS : (Ψ.map (mapRingHom (algebraMap A Ω))).eval S = 0) (n : ℕ) :
    IsIntegral A (S.coeff n) :=
  IsIntegral.coeff ⟨Ψ, hΨ, by rwa [Polynomial.algebraMap_def, eval₂_eq_eval_map]⟩ n

/-- **The regular extension step.** Let `A ≤ N`, let `A` be algebraically closed in `N`, and let `t` be transcendental over `N`. Then `A(t)` is algebraically closed in `N(t)`. Let `y = P(t) / Q(t)` with `P, Q ∈ N[X]` be algebraic over `A(t)`. Then `r = P / Q` is a root of a nonzero `Φ ∈ A[X][Y]` in the field of fractions of `Ω[X]`. So `ℓ r` is integral over `Ω[X]` for the leading coefficient `ℓ` of `Φ`, and `ℓ r = S₀ ∈ Ω[X]`. The coefficients of `S₀` lie in `N` and are integral over `A`, so they lie in `A`. Then `y = S₀(t) / ℓ(t) ∈ A(t)`. -/
theorem mem_closure_of_isAlg {A N : Subfield Ω} (hAN : A ≤ N)
    (hcl : ∀ y ∈ N, (∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval y = 0) → y ∈ A) {t : Ω}
    (ht : ¬ ∃ f ∈ coeffs N, f ≠ 0 ∧ f.eval t = 0) {y : Ω}
    (hy : y ∈ Subfield.closure ((N : Set Ω) ∪ {t}))
    (hyalg : ∃ f ∈ coeffs (Subfield.closure ((A : Set Ω) ∪ {t})), f ≠ 0 ∧ f.eval y = 0) :
    y ∈ Subfield.closure ((A : Set Ω) ∪ {t}) := by
  classical
  have hev : ∀ f ∈ coeffs N, f.eval t = 0 → f = 0 := fun f hf h => by
    by_contra h0
    exact ht ⟨f, hf, h0, h⟩
  obtain ⟨Φ, hΦA, hΦ0, hΦy⟩ := exists_cleared hyalg
  obtain ⟨P, hP, Q, hQ, hQt, rfl⟩ := exists_div_of_mem_closure hy
  have hQ0 : Q ≠ 0 := fun h => hQt (by rw [h, eval_zero])
  have hΦne : Φ ≠ 0 := fun h => hΦ0 (by rw [h, Polynomial.map_zero])
  -- The cleared polynomial `Ψ = ∑ Φ_i P ^ i Q ^ (d - i)` vanishes.
  set d := Φ.natDegree with hd
  set Ψ : (Polynomial Ω) := ∑ i ∈ Finset.range (d + 1), Φ.coeff i * P ^ i * Q ^ (d - i) with hΨ
  have hΨN : Ψ ∈ coeffs N := sum_mem fun i _ =>
    mul_mem (mul_mem (coeffs_mono hAN (hΦA i)) (pow_mem hP i)) (pow_mem hQ _)
  have hΨt : Ψ.eval t = 0 := by
    have h1 : (Φ.map (evalRingHom t)).eval (P.eval t / Q.eval t) =
        ∑ i ∈ Finset.range (d + 1), (Φ.coeff i).eval t * (P.eval t / Q.eval t) ^ i := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
      simp [coeff_map]
      rfl
    have h2 : Ψ.eval t = Q.eval t ^ d * (Φ.map (evalRingHom t)).eval (P.eval t / Q.eval t) := by
      rw [h1, Finset.mul_sum, hΨ, eval_finsetSum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [pow_mul_div_pow hQt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), eval_mul, eval_mul,
        eval_pow, eval_pow]
    rw [h2, hΦy, mul_zero]
  have hΨ0 : Ψ = 0 := hev Ψ hΨN hΨt
  -- The rational root step in the field of fractions of `Ω[X]`.
  let K := FractionRing (Polynomial Ω)
  have hinj : Function.Injective (algebraMap (Polynomial Ω) K) := IsFractionRing.injective _ _
  have hQK : algebraMap (Polynomial Ω) K Q ≠ 0 := (map_ne_zero_iff _ hinj).2 hQ0
  have hΦr : aeval (algebraMap (Polynomial Ω) K P / algebraMap (Polynomial Ω) K Q) Φ = 0 := by
    have h1 : aeval (algebraMap (Polynomial Ω) K P / algebraMap (Polynomial Ω) K Q) Φ = ∑ i ∈ Finset.range (d + 1),
        algebraMap (Polynomial Ω) K (Φ.coeff i) * (algebraMap (Polynomial Ω) K P / algebraMap (Polynomial Ω) K Q) ^ i := by
      rw [aeval_eq_sum_range]
      simp only [Algebra.smul_def]
      rfl
    have h2 : algebraMap (Polynomial Ω) K Q ^ d * aeval (algebraMap (Polynomial Ω) K P / algebraMap (Polynomial Ω) K Q) Φ =
        algebraMap (Polynomial Ω) K Ψ := by
      rw [h1, Finset.mul_sum, hΨ, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [pow_mul_div_pow hQK (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), map_mul, map_mul,
        map_pow, map_pow]
    have h3 : algebraMap (Polynomial Ω) K Q ^ d * aeval (algebraMap (Polynomial Ω) K P / algebraMap (Polynomial Ω) K Q) Φ = 0 := by
      rw [h2, hΨ0, map_zero]
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hQK)
  have hnorm := integralNormalization_aeval_eq_zero hΦr (fun x hx => hinj (by rw [hx, map_zero]))
  have hint : IsIntegral (Polynomial Ω)
      (algebraMap (Polynomial Ω) K Φ.leadingCoeff * (algebraMap (Polynomial Ω) K P / algebraMap (Polynomial Ω) K Q)) :=
    ⟨_, monic_integralNormalization hΦne, by rw [← aeval_def]; exact hnorm⟩
  obtain ⟨S₀, hS₀⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hS₀Q : S₀ * Q = Φ.leadingCoeff * P := by
    apply hinj
    rw [map_mul, map_mul, hS₀, mul_assoc, div_mul_cancel₀ _ hQK]
  have hroot : (integralNormalization Φ).eval S₀ = 0 := by
    have h1 : aeval (algebraMap (Polynomial Ω) K S₀) (integralNormalization Φ) = 0 := by
      rw [hS₀]; exact hnorm
    rw [aeval_algebraMap_apply] at h1
    have h2 := hinj (h1.trans (map_zero _).symm)
    rwa [coe_aeval_eq_eval] at h2
  -- The coefficients of `S₀` lie in `N`.
  have hℓA : Φ.leadingCoeff ∈ coeffs A := hΦA _
  have hS₀N : S₀ ∈ coeffs N := by
    obtain ⟨u, hu⟩ := exists_lift (mul_mem (coeffs_mono hAN hℓA) hP)
    obtain ⟨v, hv⟩ := exists_lift hQ
    rw [EuclideanDomain.eq_div_of_mul_eq_left hQ0 hS₀Q, ← hu, ← hv, ← Polynomial.map_div]
    exact map_mem_coeffs _
  -- The coefficients of `S₀` are integral over `A`.
  have hnormA : ∀ n, (integralNormalization Φ).coeff n ∈ coeffs A := by
    intro n
    rw [integralNormalization_coeff]
    split_ifs
    · exact one_mem _
    · exact mul_mem (hΦA n) (pow_mem hℓA _)
  have hlifts : integralNormalization Φ ∈ lifts (mapRingHom (algebraMap A Ω)) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    obtain ⟨q, hq⟩ := exists_lift (hnormA n)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨Ψ', hΨ', -, hΨ'm⟩ := lifts_and_natDegree_eq_and_monic hlifts (monic_integralNormalization hΦne)
  have hS₀A : S₀ ∈ coeffs A := mem_coeffs.2 fun n =>
    hcl _ (mem_coeffs.1 hS₀N n)
      (isAlg_of_isIntegral (isIntegral_coeff_of_root hΨ'm (by rw [hΨ']; exact hroot) n))
  -- So `y = S₀(t) / ℓ(t)`.
  have hℓt : Φ.leadingCoeff.eval t ≠ 0 := fun h =>
    leadingCoeff_ne_zero.2 hΦne (hev _ (coeffs_mono hAN hℓA) h)
  have hAcl : A ≤ Subfield.closure ((A : Set Ω) ∪ {t}) := fun x hx => Subfield.subset_closure (Or.inl hx)
  have htcl : t ∈ Subfield.closure ((A : Set Ω) ∪ {t}) := Subfield.subset_closure (Or.inr rfl)
  have hy : P.eval t / Q.eval t = S₀.eval t / Φ.leadingCoeff.eval t := by
    have h := congrArg (eval t) hS₀Q
    rw [eval_mul, eval_mul] at h
    rw [div_eq_div_iff hQt hℓt]
    linear_combination (-1 : Ω) * h
  rw [hy]
  exact div_mem (eval_mem_of_mem_coeffs (coeffs_mono hAcl hS₀A) htcl)
    (eval_mem_of_mem_coeffs (coeffs_mono hAcl hℓA) htcl)

end Regular

/-! ### The linear disjointness -/

section Disjoint

variable {Ω : Type*} [Field Ω]

/-- **The degree of the minimal polynomial.** Let `F ≤ M`, let `F` be algebraically closed in `M`, and let `α` be integral over `F`. Let `R ∈ M[X]` be nonzero with `R(α) = 0`. Then the degree of `R` is at least the degree of `α` over `F`. The minimal polynomial of `α` over `M` divides the minimal polynomial over `F`, so its coefficients are integral over `F`. They lie in `M`, so they lie in `F`. -/
theorem natDegree_minpoly_le {F M : Subfield Ω} (hFM : F ≤ M)
    (hcl : ∀ y ∈ M, (∃ f ∈ coeffs F, f ≠ 0 ∧ f.eval y = 0) → y ∈ F) {α : Ω}
    (hα : IsIntegral F α) {R : (Polynomial Ω)} (hR : R ∈ coeffs M) (hR0 : R ≠ 0) (hRα : R.eval α = 0) :
    (minpoly F α).natDegree ≤ R.natDegree := by
  obtain ⟨R', rfl⟩ := exists_lift hR
  have hR'0 : R' ≠ 0 := fun h => hR0 (by rw [h, Polynomial.map_zero])
  have hR'α : aeval α R' = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hαM : IsIntegral M α := IsAlgebraic.isIntegral ⟨R', hR'0, hR'α⟩
  obtain ⟨fM, hfM⟩ := exists_lift (coeffs_mono hFM (map_mem_coeffs (minpoly F α)))
  have hfMα : aeval α fM = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hfM, ← eval₂_eq_eval_map, ← aeval_def, minpoly.aeval]
  have hdvd : (minpoly M α).map (algebraMap M Ω) ∣ (minpoly F α).map (algebraMap F Ω) := by
    rw [← hfM]
    exact Polynomial.map_dvd _ (minpoly.dvd M α hfMα)
  have hint : ∀ i, IsIntegral F (((minpoly M α).map (algebraMap M Ω)).coeff i) :=
    isIntegral_coeff_of_dvd _ _ (minpoly.monic hα) ((minpoly.monic hαM).map _) hdvd
  have hgF : (minpoly M α).map (algebraMap M Ω) ∈ coeffs F := mem_coeffs.2 fun i =>
    hcl _ (mem_coeffs.1 (map_mem_coeffs _) i) (isAlg_of_isIntegral (hint i))
  obtain ⟨h, hh⟩ := exists_lift hgF
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hh
    exact ((minpoly.monic hαM).map (algebraMap M Ω)).ne_zero hh.symm
  have hhα : aeval α h = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hh, ← eval₂_eq_eval_map, ← aeval_def, minpoly.aeval]
  calc (minpoly F α).natDegree ≤ h.natDegree :=
        natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F α hh0 hhα)
    _ = (minpoly M α).natDegree := by
        rw [← natDegree_map (algebraMap F Ω), hh, natDegree_map]
    _ ≤ R'.natDegree := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero M α hR'0 hR'α)
    _ = (R'.map (algebraMap M Ω)).natDegree := (natDegree_map _).symm

/-- **Lang VIII.4.12, the special case.** Let `F ≤ M`, and let `F` be algebraically closed in `M`. Let `b_i` be separable over `F`, let `w_i ∈ M` be linearly independent over `F`, and let `∑ b_i w_i ∈ M`. Then each `b_i` lies in `F`. Let `α` be a primitive element of `F(b_1, ..., b_n)` of degree `n` over `F`, and let `b_i = P_i(α)` with `deg P_i < n`. Then `R = ∑ P_i w_i - ∑ b_i w_i` lies in `M[X]`, has degree `< n` and `R(α) = 0`. So `R = 0` by `natDegree_minpoly_le`, and the linear independence gives `P_i ∈ F`. -/
theorem mem_of_sum_mem {F M : Subfield Ω} (hFM : F ≤ M)
    (hcl : ∀ y ∈ M, (∃ f ∈ coeffs F, f ≠ 0 ∧ f.eval y = 0) → y ∈ F)
    {ι : Type*} [Fintype ι] {b w : ι → Ω} (hb : ∀ i, IsSeparable F (b i)) (hw : ∀ i, w i ∈ M)
    (hind : ∀ c : ι → Ω, (∀ i, c i ∈ F) → ∑ i, c i * w i = 0 → ∀ i, c i = 0)
    (hs : ∑ i, b i * w i ∈ M) : ∀ i, b i ∈ F := by
  classical
  set E : IntermediateField F Ω := IntermediateField.adjoin F (Set.range b) with hE
  have hint : ∀ x ∈ Set.range b, IsIntegral F x := by
    rintro _ ⟨i, rfl⟩
    exact (hb i).isIntegral
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable F E :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable F _).2 (by rintro _ ⟨i, rfl⟩; exact hb i)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hαE : IntermediateField.adjoin F {(α : Ω)} = E := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have hαi : IsIntegral F (α : Ω) := IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite F α)
  set n := (minpoly F (α : Ω)).natDegree with hn
  have hn0 : 0 < n := minpoly.natDegree_pos hαi
  have hrep : ∀ i, ∃ P : (Polynomial F), P.natDegree < n ∧ b i = aeval (α : Ω) P := by
    intro i
    have hbi : b i ∈ IntermediateField.adjoin F {(α : Ω)} := by
      rw [hαE]
      exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
    obtain ⟨P, hPdeg, hP⟩ := (IntermediateField.adjoin.powerBasis hαi).exists_eq_aeval ⟨b i, hbi⟩
    refine ⟨P, by simpa using hPdeg, ?_⟩
    have h := congrArg Subtype.val hP
    simpa using h
  choose P hPdeg hPb using hrep
  set R : (Polynomial Ω) := ∑ i, (P i).map (algebraMap F Ω) * C (w i) - C (∑ i, b i * w i) with hR
  have hRM : R ∈ coeffs M :=
    sub_mem (sum_mem fun i _ => mul_mem (coeffs_mono hFM (map_mem_coeffs _)) (C_mem_coeffs (hw i)))
      (C_mem_coeffs hs)
  have hRα : R.eval (α : Ω) = 0 := by
    rw [hR, eval_sub, eval_finsetSum, eval_C, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_map_algebraMap, ← hPb]
  have hRdeg : R.natDegree ≤ n - 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_mul_C_le _ _).trans ?_
      rw [natDegree_map]
      have := hPdeg i
      omega
    · rw [natDegree_C]
      exact Nat.zero_le _
  have hR0 : R = 0 := by
    by_contra h
    have := natDegree_minpoly_le hFM hcl hαi hRM h hRα
    omega
  have hcoef : ∀ k, 0 < k → ∀ i, (P i).coeff k = 0 := by
    intro k hk
    have h := congrArg (fun q => q.coeff k) hR0
    simp only [hR, coeff_sub, finsetSum_coeff, coeff_mul_C, coeff_C, coeff_map, coeff_zero,
      hk.ne', ite_false, sub_zero] at h
    have h0 := hind (fun i => algebraMap F Ω ((P i).coeff k))
      (fun i => (mem_iff_mem_range F _).2 ⟨_, rfl⟩) h
    exact fun i => (algebraMap F Ω).injective ((h0 i).trans (map_zero _).symm)
  intro i
  have hPi : P i = C ((P i).coeff 0) := eq_C_of_natDegree_le_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun k hk => hcoef k hk i)
  rw [hPb i, hPi, aeval_C]
  exact (mem_iff_mem_range F _).2 ⟨_, rfl⟩

end Disjoint

/-! ### The projection step and `NineTermConverse` -/

section Converse

variable {Ω : Type*} [Field Ω]

/-- **The projection step.** Let `t₁ ∈ N₁`, let `t₂` be transcendental over `N₁ ≥ A`, and let `a₀ + a₁ t₂ + u t₂ ^ p = a₀' + a₁' t₁ + u' t₁ ^ p` with `a₀, a₁, u ∈ N₁` and `a₀', a₁', u' ∈ A(t₂)`. Then the element is a nine term element with coefficients in `A`. Clear the denominators: `Q · (a₀ + a₁ X + u X ^ p) = T` in `Ω[X]` with `Q ∈ A[X]` and the coefficients of `T` in `V = A + A t₁ + A t₁ ^ p`. Apply an `A`-linear projection of `Ω` onto `V` to the coefficients, and cancel `Q`. Then `a₀, a₁, u ∈ V`. -/
theorem nineTerm_of_mem_closure {p : ℕ} (hp2 : 2 ≤ p) {A N₁ : Subfield Ω} {t₁ t₂ : Ω}
    (hAN : A ≤ N₁) (ht₁ : t₁ ∈ N₁) (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0)
    {a₀ a₁ u a₀' a₁' u' : Ω} (ha₀ : a₀ ∈ N₁) (ha₁ : a₁ ∈ N₁) (hu : u ∈ N₁)
    (ha₀' : a₀' ∈ Subfield.closure ((A : Set Ω) ∪ {t₂}))
    (ha₁' : a₁' ∈ Subfield.closure ((A : Set Ω) ∪ {t₂}))
    (hu' : u' ∈ Subfield.closure ((A : Set Ω) ∪ {t₂}))
    (h : a₀ + a₁ * t₂ + u * t₂ ^ p = a₀' + a₁' * t₁ + u' * t₁ ^ p) :
    ∃ c : Fin 3 → Fin 3 → Ω, (∀ i j, c i j ∈ A) ∧
      a₀ + a₁ * t₂ + u * t₂ ^ p = nineTerm p c t₁ t₂ := by
  classical
  have hp0 : p ≠ 0 := by omega
  have hp1 : p ≠ 1 := by omega
  -- The subspace `V = A + A t₁ + A t₁ ^ p` and a projection onto it.
  set V : Submodule A Ω := Submodule.span A (Set.range ![1, t₁, t₁ ^ p]) with hV
  have hsum : ∀ (d : Fin 3 → A) {x : Ω}, ∑ i, d i • ![1, t₁, t₁ ^ p] i = x →
      (d 0 : Ω) + d 1 * t₁ + d 2 * t₁ ^ p = x := by
    intro d x hx
    rw [← hx, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, subfield_smul]
    ring
  have memV : ∀ {a b c : Ω}, a ∈ A → b ∈ A → c ∈ A → a + t₁ * b + t₁ ^ p * c ∈ V := by
    intro a b c ha hb hc
    refine (Submodule.mem_span_range_iff_exists_fun A).2 ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, subfield_smul]
    ring
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  set π : Ω →ₗ[A] Ω := V.subtype.comp g with hπ
  have hπV : ∀ x ∈ V, π x = x := by
    intro x hx
    have h1 := LinearMap.congr_fun hg ⟨x, hx⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] at h1
    simp only [hπ, LinearMap.comp_apply, Submodule.subtype_apply, h1]
  have hπmem : ∀ x, π x ∈ V := fun x => (g x).2
  have hπmul : ∀ a ∈ A, ∀ x, π (a * x) = a * π x := fun a ha x => π.map_smul ⟨a, ha⟩ x
  -- Clear the denominators.
  obtain ⟨P₀, hP₀, Q₀, hQ₀, hq₀, e₀⟩ := exists_div_of_mem_closure ha₀'
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hq₁, e₁⟩ := exists_div_of_mem_closure ha₁'
  obtain ⟨P₂, hP₂, Q₂, hQ₂, hq₂, e₂⟩ := exists_div_of_mem_closure hu'
  have f₀ : Q₀.eval t₂ * a₀' = P₀.eval t₂ := by rw [e₀]; field_simp
  have f₁ : Q₁.eval t₂ * a₁' = P₁.eval t₂ := by rw [e₁]; field_simp
  have f₂ : Q₂.eval t₂ * u' = P₂.eval t₂ := by rw [e₂]; field_simp
  set Q : (Polynomial Ω) := Q₀ * Q₁ * Q₂ with hQ
  set S : (Polynomial Ω) := C a₀ + C a₁ * X + C u * X ^ p with hS
  set T : (Polynomial Ω) := P₀ * Q₁ * Q₂ + C t₁ * (P₁ * Q₀ * Q₂) + C (t₁ ^ p) * (P₂ * Q₀ * Q₁) with hT
  have hQA : Q ∈ coeffs A := mul_mem (mul_mem hQ₀ hQ₁) hQ₂
  have hQ0 : Q ≠ 0 := by
    intro h0
    have := congrArg (eval t₂) h0
    rw [hQ, eval_mul, eval_mul, eval_zero] at this
    exact mul_ne_zero (mul_ne_zero hq₀ hq₁) hq₂ this
  have hrel : Q * S = T := by
    rw [← sub_eq_zero]
    by_contra hne
    refine hT₂ ⟨_, ?_, hne, ?_⟩
    · refine sub_mem (mul_mem (coeffs_mono hAN hQA) ?_) ?_
      · exact add_mem (add_mem (C_mem_coeffs ha₀) (mul_mem (C_mem_coeffs ha₁) (X_mem_coeffs N₁)))
          (mul_mem (C_mem_coeffs hu) (pow_mem (X_mem_coeffs N₁) p))
      · refine add_mem (add_mem (coeffs_mono hAN (mul_mem (mul_mem hP₀ hQ₁) hQ₂)) ?_) ?_
        · exact mul_mem (C_mem_coeffs ht₁) (coeffs_mono hAN (mul_mem (mul_mem hP₁ hQ₀) hQ₂))
        · exact mul_mem (C_mem_coeffs (pow_mem ht₁ p))
            (coeffs_mono hAN (mul_mem (mul_mem hP₂ hQ₀) hQ₁))
    · simp only [hQ, hS, hT, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_pow]
      linear_combination (Q₀.eval t₂ * Q₁.eval t₂ * Q₂.eval t₂) * h +
        (Q₁.eval t₂ * Q₂.eval t₂) * f₀ + (Q₀.eval t₂ * Q₂.eval t₂ * t₁) * f₁ +
        (Q₀.eval t₂ * Q₁.eval t₂ * t₁ ^ p) * f₂
  have hTV : ∀ k, T.coeff k ∈ V := by
    intro k
    rw [hT, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
    exact memV (mem_coeffs.1 (mul_mem (mul_mem hP₀ hQ₁) hQ₂) k)
      (mem_coeffs.1 (mul_mem (mul_mem hP₁ hQ₀) hQ₂) k) (mem_coeffs.1 (mul_mem (mul_mem hP₂ hQ₀) hQ₁) k)
  -- Apply the projection to the coefficients.
  set S' : (Polynomial Ω) := C (π a₀) + C (π a₁) * X + C (π u) * X ^ p with hS'
  have hcoefS : ∀ k, S'.coeff k = π (S.coeff k) := by
    intro k
    simp only [hS', hS, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, map_add]
    split_ifs <;> simp
  have hQS' : Q * S' = Q * S := by
    ext k
    have hk : (Q * S).coeff k ∈ V := by rw [hrel]; exact hTV k
    rw [← hπV _ hk, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcoefS, hπmul _ (mem_coeffs.1 hQA _)]
  have hSS : S' = S := mul_left_cancel₀ hQ0 hQS'
  have hfix : ∀ k, π (S.coeff k) = S.coeff k := fun k => by rw [← hcoefS, hSS]
  have hS0 : S.coeff 0 = a₀ := by
    simp [hS, coeff_C, Ne.symm hp0]
  have hS1 : S.coeff 1 = a₁ := by
    simp [hS, coeff_C, Ne.symm hp1]
  have hSp : S.coeff p = u := by
    simp [hS, coeff_C, hp0, coeff_X_of_ne_one hp1]
  have hV₀ : a₀ ∈ V := by rw [← hS0, ← hfix]; exact hπmem _
  have hV₁ : a₁ ∈ V := by rw [← hS1, ← hfix]; exact hπmem _
  have hVu : u ∈ V := by rw [← hSp, ← hfix]; exact hπmem _
  obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hV₀
  obtain ⟨c₁, hc₁⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hV₁
  obtain ⟨c₂, hc₂⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hVu
  refine ⟨fun i j => (![c₀, c₁, c₂] j i : Ω), fun i j => (![c₀, c₁, c₂] j i).2, ?_⟩
  rw [nineTerm_eq_t₂, ← hsum c₀ hc₀, ← hsum c₁ hc₁, ← hsum c₂ hc₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

/-- **The converse of Lemma 9.35.19, part 6.** Let `A ≤ N₁` and `t₁ ∈ N₁`. Let `A` be algebraically closed in `N₁`, let `t₁` be transcendental over `A`, let `t₂` be transcendental over `N₁`, and let each element of `B₂` be separable over `A(t₂)`. Then `NineTermConverse p A N₁ B₂ t₁ t₂` holds for each `p ≥ 2`. The field `A(t₂)` is algebraically closed in `N₁(t₂)` (`mem_closure_of_isAlg`), and `1, t₁, t₁ ^ p` are linearly independent over `A(t₂)`. So `a₀', a₁', u' ∈ A(t₂)` by `mem_of_sum_mem`, and `nineTerm_of_mem_closure` gives the nine term form. -/
theorem nineTermConverse_of_algClosed {p : ℕ} (hp2 : 2 ≤ p) {A N₁ B₂ : Subfield Ω} {t₁ t₂ : Ω}
    (hAN : A ≤ N₁) (ht₁ : t₁ ∈ N₁)
    (hcl : ∀ y ∈ N₁, (∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval y = 0) → y ∈ A)
    (hT₁ : ¬ ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval t₁ = 0)
    (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0)
    (hsep : ∀ y ∈ B₂, IsSeparable (Subfield.closure ((A : Set Ω) ∪ {t₂})) y) :
    NineTermConverse p A N₁ B₂ t₁ t₂ := by
  intro a₀ ha₀ a₁ ha₁ u hu a₀' ha₀' a₁' ha₁' u' hu' h
  set F := Subfield.closure ((A : Set Ω) ∪ {t₂}) with hF
  set M := Subfield.closure ((N₁ : Set Ω) ∪ {t₂}) with hM
  have hFM : F ≤ M := Subfield.closure_mono (Set.union_subset_union_left _ hAN)
  have hNM : N₁ ≤ M := fun x hx => Subfield.subset_closure (Or.inl hx)
  have ht₂M : t₂ ∈ M := Subfield.subset_closure (Or.inr rfl)
  have hclF : ∀ y ∈ M, (∃ f ∈ coeffs F, f ≠ 0 ∧ f.eval y = 0) → y ∈ F :=
    fun y hy hyalg => mem_closure_of_isAlg hAN hcl hT₂ hy hyalg
  have hT₁F : ¬ ∃ f ∈ coeffs F, f ≠ 0 ∧ f.eval t₁ = 0 := not_isAlg_closure hAN ht₁ hT₁ hT₂
  have hb : ∀ i, IsSeparable F (![a₀', a₁', u'] i) := by
    intro i
    fin_cases i
    · exact hsep _ ha₀'
    · exact hsep _ ha₁'
    · exact hsep _ hu'
  have hw : ∀ i, ![1, t₁, t₁ ^ p] i ∈ M := by
    intro i
    fin_cases i
    · exact one_mem _
    · exact hNM ht₁
    · exact pow_mem (hNM ht₁) p
  have hind : ∀ c : Fin 3 → Ω, (∀ i, c i ∈ F) → ∑ i, c i * ![1, t₁, t₁ ^ p] i = 0 →
      ∀ i, c i = 0 := by
    intro c hc hs
    rw [Fin.sum_univ_three] at hs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hs
    obtain ⟨e0, e1, e2⟩ := eq_zero_of_transcendental hp2 hT₁F (hc 0) (hc 1) (hc 2)
      (by linear_combination hs)
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hs : ∑ i, ![a₀', a₁', u'] i * ![1, t₁, t₁ ^ p] i ∈ M := by
    have : ∑ i, ![a₀', a₁', u'] i * ![1, t₁, t₁ ^ p] i = a₀ + a₁ * t₂ + u * t₂ ^ p := by
      rw [Fin.sum_univ_three, h]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [this]
    exact add_mem (add_mem (hNM ha₀) (mul_mem (hNM ha₁) ht₂M)) (mul_mem (hNM hu) (pow_mem ht₂M p))
  have key := mem_of_sum_mem hFM hclF hb hw hind hs
  exact nineTerm_of_mem_closure hp2 hAN ht₁ hT₂ ha₀ ha₁ hu (key 0) (key 1) (key 2) h

/-- **Lemma 9.35.19, part 6, without a named proposition.** Under the hypotheses of `nineTermConverse_of_algClosed`, and with `A ≤ B₂` and `t₂ ∈ B₂`, an element has both forms if and only if it lies in the nine term family with coefficients in `A`. -/
theorem bothForms_iff_of_algClosed {p : ℕ} (hp2 : 2 ≤ p) {A N₁ B₂ : Subfield Ω} {t₁ t₂ : Ω}
    (hAN : A ≤ N₁) (hAB : A ≤ B₂) (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂)
    (hcl : ∀ y ∈ N₁, (∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval y = 0) → y ∈ A)
    (hT₁ : ¬ ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval t₁ = 0)
    (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0)
    (hsep : ∀ y ∈ B₂, IsSeparable (Subfield.closure ((A : Set Ω) ∪ {t₂})) y) (g : Ω) :
    ((∃ a₀ ∈ N₁, ∃ a₁ ∈ N₁, ∃ u ∈ N₁, g = a₀ + a₁ * t₂ + u * t₂ ^ p) ∧
      ∃ a₀ ∈ B₂, ∃ a₁ ∈ B₂, ∃ u ∈ B₂, g = a₀ + a₁ * t₁ + u * t₁ ^ p) ↔
    ∃ c : Fin 3 → Fin 3 → Ω, (∀ i j, c i j ∈ A) ∧ g = nineTerm p c t₁ t₂ :=
  bothForms_iff hAN hAB ht₁ ht₂ (nineTermConverse_of_algClosed hp2 hAN ht₁ hcl hT₁ hT₂ hsep) g

end Converse

/-! ### Setting H -/

section SettingH

variable {k : Type*} [Field k] {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω]
  {ν : AddValuation Ω (WithTop ℝ)}

/-- **`NineTermConverse` in Setting H.** Let `k` be algebraically closed of characteristic `p`, let `Ω` be algebraically closed, and let `Γ` have a finite basis over `ℤ`. Let `h(K₀) ≤ N₁ ≤ H` and `t₁ ∈ N₁`, let `t₁` be transcendental over `h(K₀)`, let `t₂` be transcendental over `N₁`, and let each element of `B₂` be separable over `h(K₀)(t₂)`. Then `NineTermConverse p h(K₀) N₁ B₂ t₁ t₂` holds. The field `h(K₀)` is algebraically closed in `N₁` by `hK0AlgMaximal`. -/
theorem nineTermConverse_settingH (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    [IsAlgClosed Ω] (S : SettingH k Γ Ω ν) {r : ℕ} (bΓ : Module.Basis (Fin r) ℤ Γ)
    {N₁ B₂ : Subfield Ω} {t₁ t₂ : Ω} (hN₁H : N₁ ≤ S.H) (hCN : S.hK0 ≤ N₁) (ht₁ : t₁ ∈ N₁)
    (hT₁ : ¬ ∃ f ∈ coeffs S.hK0, f ≠ 0 ∧ f.eval t₁ = 0)
    (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0)
    (hsep : ∀ y ∈ B₂, IsSeparable (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})) y) :
    NineTermConverse p S.hK0 N₁ B₂ t₁ t₂ :=
  nineTermConverse_of_algClosed (Fact.out : p.Prime).two_le hCN ht₁
    (fun y hy hyalg => hK0AlgMaximal p S bΓ y (hN₁H hy)
      (isAlg_trans S.K0_le_hK0 (isAlg_K0_of_mem_hK0 S) hyalg)) hT₁ hT₂ hsep

/-- **Lemma 9.35.19, part 6, in Setting H.** This is `Singularity.T5SettingHAttained.bothForms_iff` with `A = h(K₀)` and without the named proposition `NineTermConverse`. -/
theorem bothForms_iff_settingH (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    [IsAlgClosed Ω] (S : SettingH k Γ Ω ν) {r : ℕ} (bΓ : Module.Basis (Fin r) ℤ Γ)
    {N₁ B₂ : Subfield Ω} {t₁ t₂ : Ω} (hN₁H : N₁ ≤ S.H) (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂)
    (ht₁ : t₁ ∈ N₁) (ht₂ : t₂ ∈ B₂) (hT₁ : ¬ ∃ f ∈ coeffs S.hK0, f ≠ 0 ∧ f.eval t₁ = 0)
    (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0)
    (hsep : ∀ y ∈ B₂, IsSeparable (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})) y) (g : Ω) :
    ((∃ a₀ ∈ N₁, ∃ a₁ ∈ N₁, ∃ u ∈ N₁, g = a₀ + a₁ * t₂ + u * t₂ ^ p) ∧
      ∃ a₀ ∈ B₂, ∃ a₁ ∈ B₂, ∃ u ∈ B₂, g = a₀ + a₁ * t₁ + u * t₁ ^ p) ↔
    ∃ c : Fin 3 → Fin 3 → Ω, (∀ i j, c i j ∈ S.hK0) ∧ g = nineTerm p c t₁ t₂ :=
  bothForms_iff hCN hCB ht₁ ht₂ (nineTermConverse_settingH p S bΓ hN₁H hCN ht₁ hT₁ hT₂ hsep) g

end SettingH

end T5RegularDisjoint

end Singularity
