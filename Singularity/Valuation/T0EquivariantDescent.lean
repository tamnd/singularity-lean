/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0GaloisDescent
import Singularity.Valuation.T0ExceptionalPrimes
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The equivariant form of the descent: the commutative algebra

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes the commutative algebra of some results of Volume 9, Section 14.21 of the handbook, "The equivariant form of the descent". The statements are in an abstract form. They do not use the henselization, affine models or local uniformization. The file does not prove HD, EqLU, the kernel G or the kernel K3, and T0 is not proved.

## Main results

* Lemma 14.21.1, part 2, the values (`valuation_etaleGenerator`). Let `v` be a valuation of a field `E`, let `θ ∈ E` with `v θ < 1`, and let `s` be a multiset of elements of value `1`. Put `Q = (X - θ) ∏_{t ∈ s} (X - t)`. Then `v (Q(0)) < 1`, `v (Q'(0)) = 1` and `v (Q'(θ)) = 1`. In the handbook `E = F̄`, `v = ν̄`, and `s` is the multiset of the conjugates `τ_l(θ)` with `l ≥ 2`. Part 3 of the lemma gives `ν̄(τ_l(θ)) = 0`.
* Lemma 14.21.2, the presentation `C[θ] ≅ C[X]/(Q)`. Let `C` be a domain in a field `K`, let `θ` lie in a field `L ⊇ K`, and let `Q ∈ C[X]` be monic with image `minpoly K θ` in `K[X]`.
  * `aeval_eq_zero_iff_dvd`: `g(θ) = 0` if and only if `Q ∣ g`, for `g ∈ C[X]`.
  * `minpoly_eq`: `minpoly C θ = Q`.
  * `adjoinEquiv`: the isomorphism `C[X]/(Q) ≅ C[θ]`, with `adjoinEquiv_root`.
* Proposition 14.21.3, part 1 (`derivative_mul_mem_adjoin`). Let `A` be an integrally closed domain with fraction field `K`, let `L/K` be finite and separable, and let `θ ∈ L` be integral over `A` with `L = K(θ)`. Put `Δ = Q'(θ)` for `Q = minpoly K θ`. Then `Δ b ∈ A[θ]` for each `b ∈ L` that is integral over `A`. The proof is the dual basis argument of the handbook, through `traceForm_dualSubmodule_adjoin` of Mathlib.
  * `derivative_mem_adjoin` and `derivative_ne_zero`: `Δ ∈ A[θ]` and `Δ ≠ 0`.
  * `adjoin_insert_inv_integralClosure`: `A'[1/Δ] = A[θ][1/Δ]` as subalgebras of `L`.
* Proposition 14.21.3, part 2, and Proposition 14.21.5, parts 1 and 2, for a valuation `v` of a field `K` and the local rings `centerLocalization v` of `Singularity.T0GaloisDescent`.
  * `centerLocalization_sup_eq` and `centerLocalization_eq_of_mul_mem`: if `R₀ ⊆ R₁`, `Δ ∈ R₀`, `v Δ = 1` and `Δ R₁ ⊆ R₀`, then `C·R₁` and `C·R₀` have the same local ring at the center of `v`, for each subring `C`.
  * `centerLocalization_integralClosure_eq`: `A'_{𝔭'}` is the local ring of `A[θ]` at the center of `v`, if `v Δ = 1`.
  * `isMinimal_map` and `chart_map`: for `R ⊆ R' ⊆ 𝒪_v` and `f` `v`-minimal in `I`, `f` is `v`-minimal in `IR'`, and `R'[IR'/f] = R[I/f]·R'`.
  * `centerLocalization_chart_map_eq` and `centerLocalization_chart_integralClosure`: `𝒪(A', IA', ν')` is the local ring of `A[I/f][θ]` at the center.
* Lemma 14.21.4 (`centerLocalization_chart_centerLocalization`): `𝒪(R, I, μ) = 𝒪(R_𝔠, IR_𝔠, μ)`. With `centerLocalization_chart_eq_of_isMinimal` (the local ring does not depend on the choice of the minimal element) this gives `centerLocalization_chart_eq_of_map_eq`: the local ring depends only on `IR_𝔠`. This is the first claim of Proposition 14.21.5, part 4, under (Ext).
* Proposition 14.21.8.
  * `integralClosure_map_algEquiv`: the integral closure `B'` of `B` in `L` is stable under each `g ∈ Gal(L/K)`. This is the first step of part 1.
  * `hull C`, `map_hull` and `centerLocalization_hull`: part 2, without the finite generation of `C*`.
* Lemma 14.21.10 (`locAt_locAt_eq_of_dominates`), in the form: two localizations `T₁ = B_{𝔮₁}` and `T₂ = B_{𝔮₂}` of a subring `B` of a field have `(T₁)_{P₁} = (T₂)_{P₂}` if one valuation ring dominates both. `map_locAt` gives `g(B_𝔮) = B_{g(𝔮)}` for an automorphism `g` with `g(B) = B`, so `T₂ = g(T₁)` is the case of the handbook. `locAt_locAt` is the transitivity of localization.

## Differences from the handbook

* Lemma 14.21.1. The existence of `θ` (the Chinese remainder step), part 1 and part 3 are not in Lean. Part 3 needs the uniqueness of the henselization (fact (a) of Section 3.45). `valuation_etaleGenerator` is the computation of part 2 from the values of the roots. The facts that `Q` has coefficients in `𝒪_ν` and is separable are not stated.
* Lemma 14.21.2. Only the presentation `C[θ] ≅ C[X]/(Q)` is in Lean. The claims on flatness, on the maximal ideal `𝔠D` and on regularity need [Mat, Theorem 23.7], and they are not in Lean. The ring `C` is any domain with `C → K` injective. It need not be an affine model, and it need not be normal.
* Proposition 14.21.3. The isomorphism of `A[θ][1/Δ]` with the standard étale algebra `(A[T]/(Q))[1/Q']` is not stated as one isomorphism. `adjoinEquiv` gives `A[T]/(Q) ≅ A[θ]`, with `T ↦ θ`, and `adjoin_insert_inv_integralClosure` gives `A'[1/Δ] = A[θ][1/Δ]`. The hypothesis `v Δ = 1` of part 2 comes from Lemma 14.21.1, part 2. The rest of part 2 (flatness and regularity) and part 3 are not in Lean.
* Lemma 14.21.4 and Proposition 14.21.5. The rings are subrings of one field `K`, and the local ring at the center of `v` is `centerLocalization v`. In the handbook `R` is a Noetherian domain and `f` is `μ`-minimal. `centerLocalization_chart_centerLocalization` holds for each `f`, and `R` need not be Noetherian. Condition (Ext) is stated with the localization `R_𝔠` at the center, here `centerLocalization v R`, and with any ideal `J` of `R` in place of `I_0 A'`. Proposition 14.21.5, part 3, the second claim of part 4 and the implication from (Iso) to (Ext) are not in Lean.
* Proposition 14.21.8. The direction "if" of part 1 needs the finiteness of integral closure [Eis95, Corollary 13.13], and it is not in Lean. In part 2 the finite generation of `C*` over `k` is not stated, and the group is `L ≃ₐ[K] L`.
* Lemma 14.21.10. The domination of `(Tᵢ)_{Pᵢ}` by `V` is used only in the form `x ∈ Pᵢ ↔ x ∈ 𝔪_V` for `x ∈ Tᵢ`. Domination implies this. The ring `B` is any subring, and the descent of `T` over `A` is replaced by `T₁ = B_{𝔮₁}` and `T₂ = B_{𝔮₂}`.

## References

* Volume 9, Section 14.21 of the handbook (Lemmas 14.21.1, 14.21.2, 14.21.4 and 14.21.10, Propositions 14.21.3, 14.21.5 and 14.21.8).
* [Mat] H. Matsumura, *Commutative ring theory*, 1989, Theorem 23.7.
-/

open Polynomial

namespace Singularity.T0EquivariantDescent

open Singularity.T0GaloisDescent Singularity.T0ExceptionalPrimes

/-! ### Lemma 14.21.1, part 2: the values of `Q(0)`, `Q'(0)` and `Q'(θ)` -/

section EtaleGenerator

variable {E : Type*} [Field E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation E Γ₀)

/-- The coefficients of `∏_{t ∈ s} (X - t)` have value at most `1` if each `t ∈ s` has value at most `1`. -/
theorem valuation_coeff_prod_le_one (s : Multiset E) (hs : ∀ t ∈ s, v t ≤ 1) (n : ℕ) :
    v ((s.map fun t => X - C t).prod.coeff n) ≤ 1 := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun t ht => hs t (Multiset.mem_cons_of_mem ht))
    refine le_trans (v.map_sub _ _) (max_le ?_ ?_)
    · cases n with
      | zero => rw [coeff_X_mul_zero, map_zero]; exact zero_le
      | succ m => rw [coeff_X_mul]; exact ih' m
    · rw [map_mul]
      exact mul_le_one' ha (ih' n)

/-- A product `∏_{t ∈ s} f(t)` has value `1` if each factor has value `1`. -/
theorem valuation_prod_eq_one (s : Multiset E) (f : E → E) (hs : ∀ t ∈ s, v (f t) = 1) :
    v (s.map f).prod = 1 := by
  rw [map_multiset_prod, Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  exact hs t ht

/-- **Lemma 14.21.1, part 2, the values.** Let `v θ < 1`, and let each element of the multiset `s` have value `1`. Let `Q = (X - θ) ∏_{t ∈ s} (X - t)`. Then `v (Q(0)) < 1`, `v (Q'(0)) = 1` and `v (Q'(θ)) = 1`. In the additive notation of the handbook: `Q(0) ∈ 𝔪`, `ν(Q'(0)) = 0` and `ν'(Q'(θ)) = 0`. In the handbook the roots of `Q` are the conjugates `τ_l(θ)`, with `τ_1(θ) = θ`, and the other roots have the value `0` by part 3. -/
theorem valuation_etaleGenerator {θ : E} (hθ : v θ < 1) (s : Multiset E)
    (hs : ∀ t ∈ s, v t = 1) {Q : E[X]} (hQ : Q = (X - C θ) * (s.map fun t => X - C t).prod) :
    v (Q.eval 0) < 1 ∧ v ((derivative Q).eval 0) = 1 ∧ v ((derivative Q).eval θ) = 1 := by
  set R := (s.map fun t => X - C t).prod with hR
  have hR0 : v (R.eval 0) = 1 := by
    rw [hR, eval_multiset_prod, Multiset.map_map]
    refine valuation_prod_eq_one v s _ fun t ht => ?_
    simp [hs t ht]
  have hRθ : v (R.eval θ) = 1 := by
    rw [hR, eval_multiset_prod, Multiset.map_map]
    refine valuation_prod_eq_one v s _ fun t ht => ?_
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    rw [Valuation.map_sub_eq_of_lt_right v (by rw [hs t ht]; exact hθ), hs t ht]
  have hR1 : v ((derivative R).eval 0) ≤ 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, map_mul]
    refine mul_le_one' (valuation_coeff_prod_le_one v s (fun t ht => (hs t ht).le) 1) ?_
    simp
  have hd : derivative Q = R + (X - C θ) * derivative R := by
    rw [hQ, derivative_mul, derivative_X_sub_C, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ, eval_mul, map_mul, hR0, mul_one]
    simpa using hθ
  · rw [hd, eval_add, eval_mul, Valuation.map_add_eq_of_lt_left v, hR0]
    rw [hR0, map_mul]
    calc v (eval 0 (X - C θ)) * v ((derivative R).eval 0) ≤ v (eval 0 (X - C θ)) :=
          mul_le_of_le_one_right' hR1
      _ < 1 := by simpa using hθ
  · rw [hd, eval_add, eval_mul]
    simpa using hRθ

end EtaleGenerator

/-! ### Lemma 14.21.2: the presentation `C[θ] ≅ C[X]/(Q)` -/

section Presentation

variable {C K L : Type*} [CommRing C] [IsDomain C] [Field K] [Field L] [Algebra C K]
  [Algebra K L] [Algebra C L] [IsScalarTower C K L]

omit [IsDomain C] in
/-- If `Q ∈ C[X]` maps to `minpoly K θ`, then `Q(θ) = 0`. -/
theorem aeval_eq_zero_of_map_eq {θ : L} {Q : C[X]}
    (hmap : Q.map (algebraMap C K) = minpoly K θ) : aeval θ Q = 0 := by
  rw [← aeval_map_algebraMap K, hmap, minpoly.aeval]

/-- **Lemma 14.21.2, the kernel.** Let `C → K` be injective, and let `Q ∈ C[X]` be monic with image `minpoly K θ` in `K[X]`. Then `g ∈ C[X]` has `g(θ) = 0` if and only if `Q ∣ g`. The proof is the division by `Q` of the handbook. -/
theorem aeval_eq_zero_iff_dvd (hC : Function.Injective (algebraMap C K)) {θ : L} {Q : C[X]}
    (hQ : Q.Monic) (hmap : Q.map (algebraMap C K) = minpoly K θ) (g : C[X]) :
    aeval θ g = 0 ↔ Q ∣ g := by
  have hQθ := aeval_eq_zero_of_map_eq hmap
  constructor
  · intro hg
    have hr : aeval θ (g %ₘ Q) = 0 := by
      rw [modByMonic_eq_sub_mul_div g Q, map_sub, map_mul, hg, hQθ, zero_mul, sub_zero]
    refine (modByMonic_eq_zero_iff_dvd hQ).1 ?_
    by_contra hne
    have hne' : (g %ₘ Q).map (algebraMap C K) ≠ 0 := by
      rwa [Ne, Polynomial.map_eq_zero_iff hC]
    have h1 := minpoly.degree_le_of_ne_zero K θ hne' (by rwa [aeval_map_algebraMap])
    rw [← hmap, hQ.degree_map, degree_map_eq_of_injective hC] at h1
    exact absurd (degree_modByMonic_lt g hQ) (not_lt.2 h1)
  · rintro ⟨h, rfl⟩
    rw [map_mul, hQθ, zero_mul]

/-- **Lemma 14.21.2.** Under the hypotheses of `aeval_eq_zero_iff_dvd`, the minimal polynomial of `θ` over `C` is `Q`. -/
theorem minpoly_eq (hC : Function.Injective (algebraMap C K)) {θ : L} {Q : C[X]}
    (hQ : Q.Monic) (hmap : Q.map (algebraMap C K) = minpoly K θ) : minpoly C θ = Q := by
  have hQθ := aeval_eq_zero_of_map_eq hmap
  have hint : IsIntegral C θ := ⟨Q, hQ, by rw [← aeval_def]; exact hQθ⟩
  refine eq_of_monic_of_dvd_of_natDegree_le hQ (minpoly.monic hint)
    ((aeval_eq_zero_iff_dvd hC hQ hmap _).1 (minpoly.aeval C θ)) ?_
  exact natDegree_le_natDegree (minpoly.min C θ hQ hQθ)

omit [IsDomain C] in
/-- The map `C[X]/(minpoly C θ) → C[θ]` sends the class of `P` to `P(θ)`. -/
theorem toAdjoin_mk (θ : L) (P : C[X]) :
    (AdjoinRoot.Minpoly.toAdjoin C θ (AdjoinRoot.mk _ P) : L) = aeval θ P := by
  rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_subalgebra_coe,
    ← AdjoinRoot.mk_X, AdjoinRoot.Minpoly.coe_toAdjoin_mk_X]

/-- **Lemma 14.21.2, the presentation.** Under the hypotheses of `aeval_eq_zero_iff_dvd`, the map `C[X]/(minpoly C θ) → C[θ]` with `X ↦ θ` is an isomorphism, and `minpoly C θ = Q` (`minpoly_eq`). So `C[θ] ≅ C[X]/(Q(X))`. The ring `C` need not be integrally closed. -/
noncomputable def adjoinEquiv (hC : Function.Injective (algebraMap C K)) {θ : L} {Q : C[X]}
    (hQ : Q.Monic) (hmap : Q.map (algebraMap C K) = minpoly K θ) :
    AdjoinRoot (minpoly C θ) ≃ₐ[C] Algebra.adjoin C ({θ} : Set L) :=
  AlgEquiv.ofBijective (AdjoinRoot.Minpoly.toAdjoin C θ) ⟨by
    refine (injective_iff_map_eq_zero _).2 fun P₁ hP₁ => ?_
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective P₁
    rw [AdjoinRoot.mk_eq_zero, minpoly_eq hC hQ hmap, ← aeval_eq_zero_iff_dvd hC hQ hmap]
    have h := congrArg (fun y : Algebra.adjoin C ({θ} : Set L) => (y : L)) hP₁
    simpa only [toAdjoin_mk, ZeroMemClass.coe_zero] using h,
    AdjoinRoot.Minpoly.toAdjoin.surjective C θ⟩

/-- The isomorphism `adjoinEquiv` sends the root `X` to `θ`. -/
theorem adjoinEquiv_root (hC : Function.Injective (algebraMap C K)) {θ : L} {Q : C[X]}
    (hQ : Q.Monic) (hmap : Q.map (algebraMap C K) = minpoly K θ) :
    (adjoinEquiv hC hQ hmap (AdjoinRoot.root (minpoly C θ)) : L) = θ := by
  show (AdjoinRoot.Minpoly.toAdjoin C θ (AdjoinRoot.root _) : L) = θ
  rw [← AdjoinRoot.mk_X, AdjoinRoot.Minpoly.coe_toAdjoin_mk_X]

end Presentation

/-! ### Proposition 14.21.3, part 1: `Δ A' ⊆ A[θ]` -/

section Conductor

variable (A K : Type*) {L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

omit [IsDomain A] [IsIntegrallyClosed A] [FiniteDimensional K L] in
/-- `Δ = Q'(θ)` is not zero, because `Q = minpoly K θ` is separable. -/
theorem derivative_ne_zero (θ : L) : aeval θ (derivative (minpoly K θ)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable K θ).aeval_derivative_ne_zero (minpoly.aeval K θ)

omit [FiniteDimensional K L] [Algebra.IsSeparable K L] in
/-- `Δ = Q'(θ)` lies in `A[θ]`, because the coefficients of `Q` lie in `A`. -/
theorem derivative_mem_adjoin {θ : L} (hθ : IsIntegral A θ) :
    aeval θ (derivative (minpoly K θ)) ∈ Algebra.adjoin A ({θ} : Set L) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hθ, derivative_map, aeval_map_algebraMap]
  exact aeval_mem_adjoin_singleton A θ

/-- **Proposition 14.21.3, part 1, the inclusion `Δ A' ⊆ A[θ]`.** Let `A` be an integrally closed domain with fraction field `K`, let `L/K` be finite and separable, and let `θ ∈ L` be integral over `A` with `L = K(θ)`. Let `Q = minpoly K θ` and `Δ = Q'(θ)`. Then `Δ b ∈ A[θ]` for each `b ∈ L` that is integral over `A`. The proof is the dual basis argument of the handbook: the dual of `A[θ]` for the trace form is `Δ⁻¹ A[θ]` (`traceForm_dualSubmodule_adjoin`), and `Tr(b y) ∈ A` for `y ∈ A[θ]`, because `A` is integrally closed. -/
theorem derivative_mul_mem_adjoin {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) {b : L} (hb : IsIntegral A b) :
    aeval θ (derivative (minpoly K θ)) * b ∈ Algebra.adjoin A ({θ} : Set L) := by
  have hmem : b ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A ({θ} : Set L))) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hyi : IsIntegral A y := (mem_integralClosure_iff A L).1 (adjoin_le_integralClosure hθ hy)
    exact IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (hb.mul hyi))
  rw [traceForm_dualSubmodule_adjoin A K hgen hθ, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, hy, rfl⟩ := hmem
  rw [smul_eq_mul, mul_inv_cancel_left₀ (derivative_ne_zero K θ)]
  exact hy

/-- **Proposition 14.21.3, part 1, `A'[1/Δ] = A[θ][1/Δ]`.** Under the hypotheses of `derivative_mul_mem_adjoin`, the subalgebra of `L` that the integral closure `A'` of `A` in `L` and `Δ⁻¹` generate is `A[θ, Δ⁻¹]`. -/
theorem adjoin_insert_inv_integralClosure {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) :
    Algebra.adjoin A (insert (aeval θ (derivative (minpoly K θ)))⁻¹
      (integralClosure A L : Set L)) =
      Algebra.adjoin A ({θ, (aeval θ (derivative (minpoly K θ)))⁻¹} : Set L) := by
  have hΔ0 := derivative_ne_zero K θ
  have hmul : ∀ b : L, IsIntegral A b →
      aeval θ (derivative (minpoly K θ)) * b ∈ Algebra.adjoin A ({θ} : Set L) :=
    fun b hb => derivative_mul_mem_adjoin A K hgen hθ hb
  set Δ := aeval θ (derivative (minpoly K θ)) with hΔ
  have hinv : Δ⁻¹ ∈ Algebra.adjoin A ({θ, Δ⁻¹} : Set L) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro b (rfl | hb)
    · exact hinv
    · have h1 : Δ * b ∈ Algebra.adjoin A ({θ, Δ⁻¹} : Set L) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert θ _))
          (hmul b ((mem_integralClosure_iff A L).1 hb))
      have h2 := Subalgebra.mul_mem _ hinv h1
      rwa [inv_mul_cancel_left₀ hΔ0] at h2
  · rintro b (rfl | rfl)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ((mem_integralClosure_iff A L).2 hθ))
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)

end Conductor

/-! ### Local rings at the center: Propositions 14.21.3 and 14.21.5, Lemma 14.21.4 -/

section Charts

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

/-- **Propositions 14.21.3, part 2, and 14.21.5, part 2, the key step.** Let `R₀ ⊆ R₁` be subrings of `K`, and let `Δ ∈ R₀` with `v Δ = 1` and `Δ R₁ ⊆ R₀`. Then for each subring `C` the rings `C·R₁` and `C·R₀` have the same local ring at the center of `v`. In the handbook `R₀ = A[θ]`, `R₁ = A'`, and `C = A[I/f]`. -/
theorem centerLocalization_sup_eq {R₀ R₁ : Subring K} (h : R₀ ≤ R₁) {Δ : K} (hΔ : Δ ∈ R₀)
    (hvΔ : v Δ = 1) (hmul : ∀ b ∈ R₁, Δ * b ∈ R₀) (C : Subring K) :
    centerLocalization v (C ⊔ R₁) = centerLocalization v (C ⊔ R₀) := by
  refine centerLocalization_eq_of_le v (sup_le_sup_left h C) (sup_le ?_ ?_)
  · exact (le_sup_left : C ≤ C ⊔ R₀).trans (le_centerLocalization v _)
  · intro b hb
    exact ⟨Δ * b, (le_sup_right : R₀ ≤ C ⊔ R₀) (hmul b hb), Δ, (le_sup_right : R₀ ≤ C ⊔ R₀) hΔ,
      hvΔ, mul_comm _ _⟩

/-- The case `C = ⊥` of `centerLocalization_sup_eq`: `R₁` and `R₀` have the same local ring at the center of `v`. -/
theorem centerLocalization_eq_of_mul_mem {R₀ R₁ : Subring K} (h : R₀ ≤ R₁) {Δ : K} (hΔ : Δ ∈ R₀)
    (hvΔ : v Δ = 1) (hmul : ∀ b ∈ R₁, Δ * b ∈ R₀) :
    centerLocalization v R₁ = centerLocalization v R₀ := by
  simpa using centerLocalization_sup_eq v h hΔ hvΔ hmul ⊥

/-- The local ring at the center is its own local ring at the center. -/
theorem centerLocalization_idem (C : Subring K) :
    centerLocalization v (centerLocalization v C) = centerLocalization v C :=
  centerLocalization_eq_of_le v (le_centerLocalization v C) le_rfl

/-- If `R ⊆ 𝒪_v`, then the local ring of `R` at the center of `v` lies in `𝒪_v`. -/
theorem valuation_le_one_of_mem_centerLocalization {R : Subring K} (hR : ∀ r ∈ R, v r ≤ 1)
    {x : K} (hx : x ∈ centerLocalization v R) : v x ≤ 1 := by
  obtain ⟨a, ha, s, -, hvs, hxs⟩ := hx
  have := congrArg v hxs
  rw [map_mul, hvs, mul_one] at this
  rw [this]
  exact hR a ha

variable {R R' : Subring K}

/-- **Proposition 14.21.5, part 1, minimality.** Let `R ⊆ R' ⊆ 𝒪_v`, and let `f` be `v`-minimal in the ideal `I` of `R`. Then `f` is `v`-minimal in the extended ideal `IR'`. -/
theorem isMinimal_map (h : R ≤ R') (hR' : ∀ r ∈ R', v r ≤ 1) {I : Ideal R} {f : R}
    (hf : IsMinimal v I f) : IsMinimal v (I.map (Subring.inclusion h)) (Subring.inclusion h f) := by
  refine ⟨Ideal.mem_map_of_mem _ hf.1, fun g hg => ?_⟩
  have hg' : g ∈ Ideal.span (Subring.inclusion h '' (I : Set R)) := hg
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact hf.2 y hy
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Subring.coe_add]
    exact le_trans (v.map_add _ _) (max_le hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, Subring.coe_mul, map_mul]
    exact le_trans (mul_le_of_le_one_left' (hR' r r.2)) hx

/-- **Proposition 14.21.5, part 1, the chart.** For subrings `R ⊆ R'` of `K`, an ideal `I` of `R` and `f ∈ R`, the chart `R'[IR'/f]` is the ring `R[I/f]·R'` that `R[I/f]` and `R'` generate. -/
theorem chart_map (h : R ≤ R') (I : Ideal R) (f : R) :
    chart R' (I.map (Subring.inclusion h)) (Subring.inclusion h f) = chart R I f ⊔ R' := by
  refine le_antisymm (Subring.closure_le.2 ?_) (sup_le ?_ (le_chart _ _))
  · rintro y (hy | ⟨g, hg, rfl⟩)
    · exact (le_sup_right : R' ≤ chart R I f ⊔ R') hy
    · have hg' : g ∈ Ideal.span (Subring.inclusion h '' (I : Set R)) := hg
      clear hg
      induction hg' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        exact (le_sup_left : chart R I f ≤ chart R I f ⊔ R') (div_mem_chart hy f)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [Subring.coe_add, add_div]
        exact Subring.add_mem _ hx hy
      | smul r x _ hx =>
        rw [smul_eq_mul, Subring.coe_mul, mul_div_assoc]
        exact Subring.mul_mem _ ((le_sup_right : R' ≤ chart R I f ⊔ R') r.2) hx
  · refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨g, hg, rfl⟩)
    · exact le_chart (R := R') _ _ (h hy)
    · exact div_mem_chart (R := R') (Ideal.mem_map_of_mem (Subring.inclusion h) hg) _

/-- **Proposition 14.21.5, part 2, in an abstract form.** Let `R ⊆ R₀ ⊆ R₁` be subrings of `K`, and let `Δ ∈ R₀` with `v Δ = 1` and `Δ R₁ ⊆ R₀`. Then the local ring of `R₁[IR₁/f]` at the center of `v` is the local ring of `R[I/f]·R₀` at the center. In the handbook `R = A`, `R₀ = A[θ]`, `R₁ = A'`, and `R[I/f]·R₀ = C[θ]` for `C = A[I/f]`. -/
theorem centerLocalization_chart_map_eq {R₀ R₁ : Subring K} (hR₀ : R ≤ R₀) (h : R₀ ≤ R₁) {Δ : K}
    (hΔ : Δ ∈ R₀) (hvΔ : v Δ = 1) (hmul : ∀ b ∈ R₁, Δ * b ∈ R₀) (I : Ideal R) (f : R) :
    centerLocalization v (chart R₁ (I.map (Subring.inclusion (hR₀.trans h)))
      (Subring.inclusion (hR₀.trans h) f)) = centerLocalization v (chart R I f ⊔ R₀) := by
  rw [chart_map]
  exact centerLocalization_sup_eq v h hΔ hvΔ hmul _

/-- **Lemma 14.21.4.** Let `R_𝔠` be the local ring of `R` at the center of `v`. Then `𝒪(R, I, v) = 𝒪(R_𝔠, IR_𝔠, v)`: the local rings at the center of `R[I/f]` and of `R_𝔠[IR_𝔠/f]` are equal. This holds for each `f ∈ R`. In the handbook `R` is Noetherian and `f` is `v`-minimal in `I`. Then `f` is `v`-minimal in `IR_𝔠` (`isMinimal_map`). -/
theorem centerLocalization_chart_centerLocalization (I : Ideal R) (f : R) :
    centerLocalization v (chart (centerLocalization v R)
      (I.map (Subring.inclusion (le_centerLocalization v R)))
      (Subring.inclusion (le_centerLocalization v R) f)) = centerLocalization v (chart R I f) := by
  rw [chart_map]
  exact centerLocalization_eq_of_le v le_sup_left
    (sup_le (le_centerLocalization v _) (centerLocalization_mono v (le_chart I f)))

/-- The chart for one minimal element lies in the local ring at the center of the chart for another one. -/
theorem chart_le_centerLocalization_chart {I : Ideal R} {f g : R} (hf : IsMinimal v I f)
    (hg : IsMinimal v I g) (hf0 : (f : K) ≠ 0) (hg0 : (g : K) ≠ 0) :
    chart R I g ≤ centerLocalization v (chart R I f) := by
  have hvfg : v (g : K) = v (f : K) := le_antisymm (hf.2 g hg.1) (hg.2 f hf.1)
  have hvf : v (f : K) ≠ 0 := by rwa [Ne, map_eq_zero]
  refine Subring.closure_le.2 ?_
  rintro y (hy | ⟨h, hh, rfl⟩)
  · exact le_centerLocalization v _ (le_chart I f hy)
  · refine ⟨(h : K) / f, div_mem_chart hh f, (g : K) / f, div_mem_chart hg.1 f, ?_, ?_⟩
    · rw [map_div₀, hvfg, div_self hvf]
    · field_simp

/-- **Lemma 14.13.5, part 3, for minimal elements.** The local ring `𝒪(R, I, v)` does not depend on the choice of the nonzero `v`-minimal element of `I`. -/
theorem centerLocalization_chart_eq_of_isMinimal {I : Ideal R} {f g : R} (hf : IsMinimal v I f)
    (hg : IsMinimal v I g) (hf0 : (f : K) ≠ 0) (hg0 : (g : K) ≠ 0) :
    centerLocalization v (chart R I f) = centerLocalization v (chart R I g) := by
  refine le_antisymm ?_ ?_
  · rw [← centerLocalization_idem v (chart R I g)]
    exact centerLocalization_mono v (chart_le_centerLocalization_chart v hg hf hg0 hf0)
  · rw [← centerLocalization_idem v (chart R I f)]
    exact centerLocalization_mono v (chart_le_centerLocalization_chart v hf hg hf0 hg0)

/-- **Lemma 14.21.4, second claim, and Proposition 14.21.5, part 4, first claim.** Let `R ⊆ 𝒪_v`, and let `f` and `g` be nonzero `v`-minimal elements of the ideals `I` and `J` of `R`. If `IR_𝔠 = JR_𝔠` (condition (Ext) for `J = I_0 A'`), then `𝒪(R, I, v) = 𝒪(R, J, v)`. -/
theorem centerLocalization_chart_eq_of_map_eq (hR : ∀ r ∈ R, v r ≤ 1) {I J : Ideal R} {f g : R}
    (hf : IsMinimal v I f) (hg : IsMinimal v J g) (hf0 : (f : K) ≠ 0) (hg0 : (g : K) ≠ 0)
    (hIJ : I.map (Subring.inclusion (le_centerLocalization v R)) =
      J.map (Subring.inclusion (le_centerLocalization v R))) :
    centerLocalization v (chart R I f) = centerLocalization v (chart R J g) := by
  have hRc : ∀ r ∈ centerLocalization v R, v r ≤ 1 := fun r hr =>
    valuation_le_one_of_mem_centerLocalization v hR hr
  have hf' := isMinimal_map v (le_centerLocalization v R) hRc hf
  have hg' := isMinimal_map v (le_centerLocalization v R) hRc hg
  rw [hIJ] at hf'
  rw [← centerLocalization_chart_centerLocalization v I f,
    ← centerLocalization_chart_centerLocalization v J g, hIJ]
  exact centerLocalization_chart_eq_of_isMinimal v hf' hg' hf0 hg0

end Charts

/-! ### Propositions 14.21.3, part 2, and 14.21.5, part 2, for `A' ⊇ A[θ]` -/

section ChartsIntegralClosure

variable {A K L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

omit [IsDomain A] [IsIntegrallyClosed A] in
/-- The image of `A` lies in `A[θ]`. -/
theorem range_le_adjoin (θ : L) :
    (algebraMap A L).range ≤ (Algebra.adjoin A ({θ} : Set L)).toSubring := by
  rintro _ ⟨a, rfl⟩
  exact Subalgebra.algebraMap_mem _ a

omit [IsDomain A] [IsIntegrallyClosed A] in
/-- `A[θ]` lies in the integral closure `A'` of `A` in `L` when `θ` is integral over `A`. -/
theorem adjoin_le_integralClosure_toSubring {θ : L} (hθ : IsIntegral A θ) :
    (Algebra.adjoin A ({θ} : Set L)).toSubring ≤ (integralClosure A L).toSubring :=
  adjoin_le_integralClosure hθ

/-- **Proposition 14.21.3, part 2, the local ring.** Under the hypotheses of `derivative_mul_mem_adjoin`, let `v` be a valuation of `L` with `v Δ = 1`. Then the local ring of `A'` at the center of `v` is the local ring of `A[θ]` at the center of `v`. In the handbook `v Δ = 1` is `ν'(Q'(θ)) = 0`, from Lemma 14.21.1, part 2. -/
theorem centerLocalization_integralClosure_eq {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) (hvΔ : v (aeval θ (derivative (minpoly K θ))) = 1) :
    centerLocalization v (integralClosure A L).toSubring =
      centerLocalization v (Algebra.adjoin A ({θ} : Set L)).toSubring :=
  centerLocalization_eq_of_mul_mem v (adjoin_le_integralClosure_toSubring hθ)
    (derivative_mem_adjoin A K hθ) hvΔ fun _ hb => derivative_mul_mem_adjoin A K hgen hθ hb

/-- **Proposition 14.21.5, part 2.** Under the hypotheses of `centerLocalization_integralClosure_eq`, let `R` be the image of `A` in `L`, let `I` be an ideal of `R` and let `f ∈ R`. Then `𝒪(A', IA', v)` is the local ring of `C[θ] = R[I/f]·A[θ]` at the center of `v`. -/
theorem centerLocalization_chart_integralClosure {θ : L}
    (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤) (hθ : IsIntegral A θ)
    (hvΔ : v (aeval θ (derivative (minpoly K θ))) = 1)
    (I : Ideal (algebraMap A L).range) (f : (algebraMap A L).range) :
    centerLocalization v (chart (integralClosure A L).toSubring
      (I.map (Subring.inclusion ((range_le_adjoin θ).trans
        (adjoin_le_integralClosure_toSubring hθ))))
      (Subring.inclusion ((range_le_adjoin θ).trans (adjoin_le_integralClosure_toSubring hθ)) f)) =
      centerLocalization v (chart _ I f ⊔ (Algebra.adjoin A ({θ} : Set L)).toSubring) :=
  centerLocalization_chart_map_eq v (range_le_adjoin θ) (adjoin_le_integralClosure_toSubring hθ)
    (derivative_mem_adjoin A K hθ) hvΔ (fun _ hb => derivative_mul_mem_adjoin A K hgen hθ hb) I f

end ChartsIntegralClosure

/-! ### Proposition 14.21.8: stability under the Galois group -/

section Galois

variable {A K L : Type*} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L]

/-- **Proposition 14.21.8, part 1, first step.** The integral closure `B'` of `B` in `L` is stable under each automorphism `g` of `L` over `K`, for each `B` with `B → K → L`. -/
theorem integralClosure_map_algEquiv (g : L ≃ₐ[K] L) :
    (integralClosure A L).toSubring.map (g : L →+* L) = (integralClosure A L).toSubring := by
  have key : ∀ (σ : L ≃ₐ[K] L) (x : L), IsIntegral A x → IsIntegral A (σ x) := fun σ x hx =>
    hx.map (σ.restrictScalars A)
  ext x
  simp only [Subring.mem_map, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact key g y hy
  · intro hx
    exact ⟨g.symm x, key g.symm x hx, g.apply_symm_apply x⟩

variable (K) in
/-- The ring `C*` of Proposition 14.21.8, part 2: the subring of `L` that the rings `g(C)` with `g ∈ Gal(L/K)` generate. -/
def hull (C : Subring L) : Subring L :=
  ⨆ g : L ≃ₐ[K] L, C.map (g : L →+* L)

/-- Each ring `g(C)` lies in `C*`. -/
theorem map_le_hull (C : Subring L) (g : L ≃ₐ[K] L) : C.map (g : L →+* L) ≤ hull K C :=
  le_iSup (fun g : L ≃ₐ[K] L => C.map (g : L →+* L)) g

/-- The ring `C` lies in `C*`. -/
theorem le_hull (C : Subring L) : C ≤ hull K C := by
  intro x hx
  refine map_le_hull C (1 : L ≃ₐ[K] L) ?_
  exact Subring.mem_map.2 ⟨x, hx, rfl⟩

/-- Each `h ∈ Gal(L/K)` maps `C*` into `C*`. -/
theorem hull_le_comap (C : Subring L) (h : L ≃ₐ[K] L) :
    hull K C ≤ (hull K C).comap (h : L →+* L) := by
  refine iSup_le fun g => ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
  exact map_le_hull C (h * g) (Subring.mem_map.2 ⟨y, hy, rfl⟩)

/-- **Proposition 14.21.8, part 2, stability.** `g(C*) = C*` for each `g ∈ Gal(L/K)`. -/
theorem map_hull (C : Subring L) (h : L ≃ₐ[K] L) : (hull K C).map (h : L →+* L) = hull K C := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hull_le_comap C h hx
  · intro x hx
    refine ⟨h.symm x, hull_le_comap C h.symm hx, h.apply_symm_apply x⟩

/-- **Proposition 14.21.8, part 2, the local ring.** Let `v` be a valuation of `L`, and let `T` be the local ring of `C` at the center of `v`. If `g(C) ⊆ T` for each `g ∈ Gal(L/K)`, then `C*` has the local ring `T` at the center of `v`. The finite generation of `C*` is not stated. -/
theorem centerLocalization_hull {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (C : Subring L)
    (hC : ∀ g : L ≃ₐ[K] L, C.map (g : L →+* L) ≤ centerLocalization v C) :
    centerLocalization v (hull K C) = centerLocalization v C :=
  centerLocalization_eq_of_le v (le_hull C) (iSup_le hC)

end Galois

/-! ### Lemma 14.21.10: a descended model agrees with its conjugates -/

section Conjugates

variable {K : Type*} [Field K]

/-- Equal primes give equal localizations. -/
theorem locAt_congr (B : Subring K) {P P' : Ideal B} [P.IsPrime] [P'.IsPrime] (h : P = P') :
    locAt B P = locAt B P' := by
  subst h
  rfl

/-- An element of `B \ 𝔮` is a unit in `B_𝔮`, so it lies outside each prime of `B_𝔮`. -/
theorem inclusion_notMem_of_notMem (B : Subring K) (Q : Ideal B) [Q.IsPrime]
    (P : Ideal (locAt B Q)) [hP : P.IsPrime] {t : B} (ht : t ∉ Q) :
    Subring.inclusion (le_locAt B Q) t ∉ P := by
  intro htP
  have ht0 : (t : K) ≠ 0 := fun h0 => ht (by
    have : t = 0 := Subtype.ext h0
    rw [this]
    exact Q.zero_mem)
  have hinv : (t : K)⁻¹ ∈ locAt B Q := ⟨1, t, ht, by simp [inv_mul_cancel₀ ht0]⟩
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : locAt B Q) = ⟨(t : K)⁻¹, hinv⟩ * Subring.inclusion (le_locAt B Q) t :=
    Subtype.ext (show (1 : K) = (t : K)⁻¹ * (t : K) by rw [inv_mul_cancel₀ ht0])
  rw [h1]
  exact P.mul_mem_left _ htP

/-- The transitivity of localization: `(B_𝔮)_P = B_{P ∩ B}` for a prime `P` of `B_𝔮`. -/
theorem locAt_locAt (B : Subring K) (Q : Ideal B) [Q.IsPrime] (P : Ideal (locAt B Q))
    [hP : P.IsPrime] :
    locAt (locAt B Q) P = locAt B (P.comap (Subring.inclusion (le_locAt B Q))) := by
  refine le_antisymm ?_ (locAt_comap_le (le_locAt B Q) P)
  rintro x ⟨a, s, hs, hx⟩
  obtain ⟨a₁, t₁, ht₁, ha⟩ := a.2
  obtain ⟨s₁, t₂, ht₂, hs₁⟩ := s.2
  refine ⟨a₁ * t₂, s₁ * t₁, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_mul]
    refine fun hmem => (hP.mem_or_mem hmem).elim (fun h1 => ?_)
      (inclusion_notMem_of_notMem B Q P ht₁)
    have hs₁' : Subring.inclusion (le_locAt B Q) s₁ = s * Subring.inclusion (le_locAt B Q) t₂ :=
      Subtype.ext hs₁.symm
    rw [hs₁'] at h1
    exact (hP.mem_or_mem h1).elim hs (inclusion_notMem_of_notMem B Q P ht₂)
  · push_cast
    rw [← ha, ← hs₁, ← hx]
    ring

/-- **Lemma 14.21.10, in an abstract form.** Let `T₁ = B_{𝔮₁}` and `T₂ = B_{𝔮₂}` be localizations of a subring `B` of `K` at primes, let `P₁` and `P₂` be primes of `T₁` and `T₂`, and let `V` be a valuation ring of `K` with `x ∈ Pᵢ ↔ x ∈ 𝔪_V` for `x ∈ Tᵢ`. This holds if `V` dominates `(Tᵢ)_{Pᵢ}`. Then `(T₁)_{P₁} = (T₂)_{P₂}`. In the handbook `B = B'` is `G`-stable, `T₁ = T = B'_{𝔫'}` and `T₂ = g(T) = B'_{g(𝔫')}` (`map_locAt`). -/
theorem locAt_locAt_eq_of_dominates (B : Subring K) (Q₁ Q₂ : Ideal B) [Q₁.IsPrime] [Q₂.IsPrime]
    (P₁ : Ideal (locAt B Q₁)) (P₂ : Ideal (locAt B Q₂)) [P₁.IsPrime] [P₂.IsPrime]
    (V : ValuationSubring K) (h₁ : ∀ x : locAt B Q₁, x ∈ P₁ ↔ V.valuation (x : K) < 1)
    (h₂ : ∀ x : locAt B Q₂, x ∈ P₂ ↔ V.valuation (x : K) < 1) :
    locAt (locAt B Q₁) P₁ = locAt (locAt B Q₂) P₂ := by
  rw [locAt_locAt, locAt_locAt]
  refine locAt_congr B ?_
  ext b
  rw [Ideal.mem_comap, Ideal.mem_comap, h₁, h₂]
  rfl

/-- **Lemma 14.21.10, the conjugate.** Let `σ` be an automorphism of `K` with `σ(B) = B`, and let `𝔮` be a prime of `B`. Then `σ(B_𝔮)` is the localization of `B` at the prime `σ(𝔮)`, the set of `b ∈ B` with `σ⁻¹(b) ∈ 𝔮`. -/
theorem map_locAt (σ : K ≃+* K) (B : Subring K) (hB : ∀ x, x ∈ B ↔ σ x ∈ B) (Q : Ideal B)
    [Q.IsPrime] :
    (locAt B Q).map (σ : K →+* K) =
      locAt B (Q.comap (σ.restrict B B hB).symm) := by
  ext x
  rw [Subring.mem_map]
  constructor
  · rintro ⟨y, ⟨a, s, hs, hy⟩, rfl⟩
    refine ⟨σ.restrict B B hB a, σ.restrict B B hB s, ?_, ?_⟩
    · rw [Ideal.mem_comap]
      simpa using hs
    · show σ y * σ (s : K) = σ (a : K)
      rw [← hy, map_mul]
  · rintro ⟨a, s, hs, hx⟩
    refine ⟨σ.symm x, ⟨(σ.restrict B B hB).symm a, (σ.restrict B B hB).symm s, hs, ?_⟩,
      σ.apply_symm_apply x⟩
    show σ.symm x * σ.symm (s : K) = σ.symm (a : K)
    rw [← hx, map_mul]

end Conjugates

end Singularity.T0EquivariantDescent
