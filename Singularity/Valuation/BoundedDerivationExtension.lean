/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Etale.Kaehler
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.T5SwapLemma

/-!
# Bounded derivations of a simple transcendental extension, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678). It proves general facts on the derivations of a field `B(t)` in an algebraically closed valued field `Ω`, for `t` transcendental over `B`. They are the steps of Theorem B of the referee report on the henselian good pairs (B2.24.4 to B2.24.6 of the external note N1). They do not refer to the data of Target T5.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value. A derivation `D` is bounded if `v(D z) ≤ v(e) * v(z)` for a nonzero `e`. In additive notation this is `ν(D z) ≥ ν(z) - C`.

## Main results

* `exists_derivation_adjoin`: the construction. Let `t` be transcendental over `E`, let `d` be a derivation of `E` and let `a ∈ E`. Then the field `E(t)` has a derivation that extends `d` and sends `t` to `a`. The field `E(t)` is the field of rational functions over `E`, and the derivation of `E[X]` that sends `P` to `P^d + a P'` extends to its fraction field, which is formally étale over `E[X]`.
* `valuation_eval_derivative_mul_le`: the logarithmic derivative of a polynomial. If `v(y) ≤ v(s - β)` for each root `β` of `P`, then `v(P'(s) y) ≤ v(P(s))`. The proof writes `P'/P = Σ 1/(X - β)`.
* `valuation_derivation_mul_le_of_eq_one`: Lemma 9.4.2 of the handbook for one element (B2.24.4 of the note). Let `D` be zero on `B` with `D t = 1`, and let the distance of `t` from `B^ac` be finite: `v(y) ≤ v(t - a)` for each `a` algebraic over `B`. Then `v(D z) v(y) ≤ v(z)` for each `z ∈ B(t)`.
* `valuation_derivation_mul_le_of_eq_zero`: Theorem A of the referee report (B2.24.5 of the note). Let `D` map `B` to `B` with `v(D z) c ≤ d v(z)` on `B`, and let `D t = 0`. Let `t` have the algebraic point condition over `B` (the strict inequality of Lemma 9.6.1, part 1) and a finite distance `v(y) ≤ v(t - b)` for `b ∈ B`. Then `v(D z) c v(y) ≤ d v(t) v(z)` for each `z ∈ B(t)`. The proof takes `c₀ ∈ B` nearer to `t` than each root of `P` and of `P^D`, and uses the chain rule `D(P(c₀)) = P^D(c₀) + P'(c₀) D(c₀)` in `B`.
* `exists_bound_of_forall`: a bound `v(D z) c ≤ d v(z)` with `c ≠ 0` gives a bound `v(D z) ≤ v(e) v(z)` with `e` in the field, if the field has a nonzero element of value less than 1 and the value group is archimedean.

## References

* The handbook, Volume 9, Lemma 9.4.2 and Lemma 9.6.1.
* The referee report on the henselian good pairs of the external note N1, Part 3, Theorem A (B2.24.4 to B2.24.6).
-/

open Polynomial IntermediateField

namespace Singularity

namespace BoundedDerivationExtension

/-! ### The construction of the derivations -/

section Construction

/-- **The extension of a derivation to a localization.** A `k`-derivation `D` of `R` extends to a `k`-derivation of the localization `A = M⁻¹ R`, since `A` is formally étale over `R` and `Ω[A/k] = A ⊗_R Ω[R/k]`. This is a copy of `Singularity.localizationDerivation` of `Singularity/Valuation/T7Coordinates.lean`, so that this file does not import the files of Target T7. -/
noncomputable def localizationDerivation {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A] (M : Submonoid R)
    [IsLocalization M A] (D : Derivation k R R) : Derivation k A A :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) M
  ((((Algebra.linearMap R A).compDer D).liftKaehlerDifferential.liftBaseChange A) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R A).symm.toLinearMap).compDer
    (KaehlerDifferential.D k A)

/-- The extension of `D` to the localization agrees with `D` on `R`. -/
theorem localizationDerivation_algebraMap {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A] (M : Submonoid R)
    [IsLocalization M A] (D : Derivation k R R) (r : R) :
    localizationDerivation M D (algebraMap R A r) = algebraMap R A (D r) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) M
  change (((Algebra.linearMap R A).compDer D).liftKaehlerDifferential.liftBaseChange A)
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R A).symm
        (KaehlerDifferential.D k A (algebraMap R A r))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- The derivation `P ↦ P^d + a P'` of `E[X]`. Here `P^d` applies `d` to each coefficient of `P`. -/
noncomputable def polyDerivation (d : Derivation k E E) (a : E[X]) : Derivation k E[X] E[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs +
    a • (derivative' : Derivation E E[X] E[X]).restrictScalars k

theorem coeff_polyDerivation (d : Derivation k E E) (a P : E[X]) (n : ℕ) :
    (polyDerivation d a P).coeff n = d (P.coeff n) + (a * derivative P).coeff n :=
  rfl

theorem polyDerivation_C (d : Derivation k E E) (a : E[X]) (e : E) :
    polyDerivation d a (C e) = C (d e) := by
  ext n
  rw [coeff_polyDerivation, derivative_C, mul_zero, coeff_zero, add_zero, coeff_C, coeff_C]
  split_ifs <;> simp

theorem polyDerivation_X (d : Derivation k E E) (a : E[X]) : polyDerivation d a X = a := by
  ext n
  rw [coeff_polyDerivation, derivative_X, mul_one, coeff_X]
  split_ifs <;> simp

/-- The extension of a derivation of `E[X]` to the field `RatFunc E` of rational functions. The field `RatFunc E` is the fraction field of `E[X]`. -/
noncomputable def ratFuncDerivation (D : Derivation k E[X] E[X]) :
    Derivation k (RatFunc E) (RatFunc E) :=
  localizationDerivation (nonZeroDivisors E[X]) D

/-- The extension `ratFuncDerivation D` agrees with `D` on `E[X]`. -/
theorem ratFuncDerivation_algebraMap (D : Derivation k E[X] E[X]) (P : E[X]) :
    ratFuncDerivation D (algebraMap E[X] (RatFunc E) P) = algebraMap E[X] (RatFunc E) (D P) :=
  localizationDerivation_algebraMap _ D P

/-- A derivation moved along a ring isomorphism `φ : K ≃ R`. It is linear over `k` if it is zero on the image of `k` in `K`. -/
noncomputable def transportDerivation {K R : Type*} [CommRing K] [Algebra k K] [CommRing R]
    [Algebra k R] (φ : K ≃+* R) (D : Derivation k R R)
    (hk : ∀ c : k, D (φ (algebraMap k K c)) = 0) : Derivation k K K :=
  Derivation.mk'
    { toFun := fun z => φ.symm (D (φ z))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c z => by
        rw [Algebra.smul_def c z, map_mul, Derivation.leibniz, hk, smul_zero, add_zero,
          smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, RingHom.id_apply,
          Algebra.smul_def c] }
    fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul,
        map_add, RingEquiv.symm_apply_apply]

theorem transportDerivation_apply {K R : Type*} [CommRing K] [Algebra k K] [CommRing R]
    [Algebra k R] (φ : K ≃+* R) (D : Derivation k R R)
    (hk : ∀ c : k, D (φ (algebraMap k K c)) = 0) (z : K) :
    transportDerivation φ D hk z = φ.symm (D (φ z)) :=
  rfl

end Construction

section Adjoin

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The ring isomorphism between two intermediate fields with the same elements. -/
def ringEquivOfMem {E : IntermediateField k Ω} {K : IntermediateField k Ω}
    {L : IntermediateField E Ω} (h : ∀ x, x ∈ K ↔ x ∈ L) : K ≃+* L where
  toFun z := ⟨z, (h z).1 z.2⟩
  invFun z := ⟨z, (h z).2 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **The derivations of a simple transcendental extension.** Let `t` be transcendental over `E`, and let `K = E(t)`. Let `d` be a derivation of `E` over `k`, and let `a ∈ E`. Then `K` has a derivation `D` over `k` with `D = d` on `E` and `D t = a`. -/
theorem exists_derivation_adjoin (E : IntermediateField k Ω) {t : Ω} (ht : Transcendental E t)
    (d : Derivation k E E) (a : E) {K : IntermediateField k Ω}
    (hK : K = (adjoin E {t}).restrictScalars k) :
    ∃ D : Derivation k K K, (∀ (z : K) (e : E), (z : Ω) = e → (D z : Ω) = d e) ∧
      ∀ z : K, (z : Ω) = t → (D z : Ω) = a := by
  have hmem : ∀ x, x ∈ K ↔ x ∈ adjoin E {t} := fun x => by
    rw [hK, mem_restrictScalars]
  set ψ : K ≃+* adjoin E {t} := ringEquivOfMem hmem
  set φ : K ≃+* RatFunc E := ψ.trans (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv
  have hφE : ∀ (z : K) (e : E), (z : Ω) = e → φ z = algebraMap E (RatFunc E) e := by
    intro z e hze
    have h1 : ψ z = algebraMap E (adjoin E {t}) e := Subtype.ext hze
    change (RatFunc.algEquivOfTranscendental t ht).symm (ψ z) = _
    rw [h1, ← (RatFunc.algEquivOfTranscendental t ht).commutes e, AlgEquiv.symm_apply_apply]
  have hφt : ∀ z : K, (z : Ω) = t → φ z = RatFunc.X := by
    intro z hz
    change (RatFunc.algEquivOfTranscendental t ht).symm (ψ z) = _
    apply (RatFunc.algEquivOfTranscendental t ht).injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [RatFunc.algEquivOfTranscendental_X]
    exact hz
  have hEK : ∀ e : E, (e : Ω) ∈ K := fun e => (hmem _).2 (IntermediateField.algebraMap_mem _ e)
  have hsymm : ∀ e : E, ((φ.symm (algebraMap E (RatFunc E) e) : K) : Ω) = e := by
    intro e
    have h := hφE ⟨e, hEK e⟩ e rfl
    rw [← h, RingEquiv.symm_apply_apply]
  set D₀ := ratFuncDerivation (polyDerivation d (C a))
  have hD₀ : ∀ e : E, D₀ (algebraMap E (RatFunc E) e) = algebraMap E (RatFunc E) (d e) := by
    intro e
    rw [IsScalarTower.algebraMap_apply E E[X] (RatFunc E), ratFuncDerivation_algebraMap,
      algebraMap_eq, polyDerivation_C, IsScalarTower.algebraMap_apply E E[X] (RatFunc E),
      algebraMap_eq]
  have hk : ∀ c : k, D₀ (φ (algebraMap k K c)) = 0 := by
    intro c
    rw [hφE _ (algebraMap k E c) rfl, hD₀, Derivation.map_algebraMap, map_zero]
  refine ⟨transportDerivation φ D₀ hk, fun z e hze => ?_, fun z hz => ?_⟩
  · rw [transportDerivation_apply, hφE z e hze, hD₀, hsymm]
  · rw [transportDerivation_apply, hφt z hz, ← RatFunc.algebraMap_X,
      ratFuncDerivation_algebraMap,
      polyDerivation_X, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply, hsymm]

end Adjoin

/-! ### The chain rule for polynomials -/

section ChainRule

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The polynomial `P^D`: the derivation `D` is applied to each coefficient of `P`. -/
noncomputable def coeffDeriv (D : Derivation k K K) (P : K[X]) : K[X] :=
  PolynomialModule.equivPolynomialSelf (D.mapCoeffs P)

theorem coeff_coeffDeriv (D : Derivation k K K) (P : K[X]) (n : ℕ) :
    (coeffDeriv D P).coeff n = D (P.coeff n) :=
  rfl

theorem coeffDeriv_add (D : Derivation k K K) (P Q : K[X]) :
    coeffDeriv D (P + Q) = coeffDeriv D P + coeffDeriv D Q := by
  ext n
  simp only [coeff_coeffDeriv, coeff_add, map_add]

theorem coeffDeriv_monomial (D : Derivation k K K) (n : ℕ) (c : K) :
    coeffDeriv D (monomial n c) = monomial n (D c) := by
  ext i
  rw [coeff_coeffDeriv, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

/-- **The chain rule.** `D(P(x)) = P^D(x) + P'(x) D(x)`. -/
theorem derivation_eval (D : Derivation k K K) (P : K[X]) (x : K) :
    D (P.eval x) = (coeffDeriv D P).eval x + (derivative P).eval x * D x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [eval_add, map_add, hP, hQ, coeffDeriv_add, derivative_add, eval_add, eval_add]
    ring
  | monomial n c =>
    rw [coeffDeriv_monomial, eval_monomial, eval_monomial, derivative_monomial, eval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    ring

end ChainRule

/-! ### Polynomials with coefficients in a subfield -/

section Coefficients

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- A polynomial over `Ω` with coefficients in `B` is the image of a polynomial over `B`. -/
theorem exists_map_eq {B : IntermediateField k Ω} {P : Polynomial Ω}
    (hP : ∀ n, P.coeff n ∈ B) :
    ∃ Q : B[X], Q.map (algebraMap B Ω) = P := by
  have h : P ∈ lifts (algebraMap B Ω) :=
    (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, hP n⟩, rfl⟩
  exact (lifts_iff_set_range P).1 h

/-- A root of a polynomial with coefficients in `B` is algebraic over `B`. -/
theorem isAlgebraic_of_mem_roots {B : IntermediateField k Ω} {P : Polynomial Ω}
    (hP : ∀ n, P.coeff n ∈ B) {β : Ω} (hβ : β ∈ P.roots) : IsAlgebraic B β := by
  obtain ⟨Q, rfl⟩ := exists_map_eq hP
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at hβ
  refine ⟨Q, hQ, ?_⟩
  rw [aeval_def, ← eval_map]
  exact (mem_roots'.1 hβ).2

/-- The value of a polynomial with coefficients in `B` at a point of `B` is in `B`. -/
theorem eval_mem {B : IntermediateField k Ω} {P : Polynomial Ω}
    (hP : ∀ n, P.coeff n ∈ B) {c : Ω} (hc : c ∈ B) : P.eval c ∈ B := by
  obtain ⟨Q, rfl⟩ := exists_map_eq hP
  rw [eval_map, show c = algebraMap B Ω ⟨c, hc⟩ from rfl, eval₂_at_apply]
  exact (Q.eval ⟨c, hc⟩).2

variable {K : IntermediateField k Ω}

/-- The value in `Ω` of `P(z)` for `P` over `K`. -/
theorem coe_eval (P : K[X]) (z : K) :
    ((P.eval z : K) : Ω) = (P.map (algebraMap K Ω)).eval (z : Ω) := by
  rw [eval_map]
  exact (eval₂_at_apply (algebraMap K Ω) z).symm

end Coefficients

/-! ### The logarithmic derivative of a polynomial -/

section LogDerivative

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- The logarithmic derivative of a product of linear factors. -/
theorem valuation_eval_derivative_prod_mul_le (S : Multiset Ω) {s y : Ω}
    (h : ∀ β ∈ S, W.valuation y ≤ W.valuation (s - β)) :
    W.valuation ((derivative (S.map fun a => X - C a).prod).eval s * y) ≤
      W.valuation ((S.map fun a => X - C a).prod.eval s) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons β S ih =>
    have hβ := h β (Multiset.mem_cons_self β S)
    have ih' := ih fun γ hγ => h γ (Multiset.mem_cons_of_mem hγ)
    set Q := (S.map fun a => X - C a).prod
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C,
      add_mul]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, map_mul, mul_comm (W.valuation (s - β))]
      exact mul_le_mul' le_rfl hβ
    · rw [mul_assoc, map_mul, map_mul]
      exact mul_le_mul' le_rfl ih'

/-- **The logarithmic derivative of a polynomial.** Let `Ω` be algebraically closed. If `v(y) ≤ v(s - β)` for each root `β` of `P`, then `v(P'(s) y) ≤ v(P(s))`. In additive notation, `ν(P'(s)) ≥ ν(P(s)) - max_β ν(s - β)`. -/
theorem valuation_eval_derivative_mul_le [IsAlgClosed Ω] (P : Polynomial Ω) {s y : Ω}
    (h : ∀ β ∈ P.roots, W.valuation y ≤ W.valuation (s - β)) :
    W.valuation ((derivative P).eval s * y) ≤ W.valuation (P.eval s) := by
  have hP := (IsAlgClosed.splits P).eq_prod_roots
  rw [hP, derivative_C_mul]
  simp only [eval_mul, eval_C]
  rw [mul_assoc, map_mul, map_mul]
  exact mul_le_mul' le_rfl (valuation_eval_derivative_prod_mul_le _ h)

end LogDerivative

/-! ### The quotient rule -/

section Quotient

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K)

/-- **The bound of a quotient.** If `v(D a) c ≤ d v(a)` and `v(D b) c ≤ d v(b)`, then `v(D(a / b)) c ≤ d v(a / b)`. -/
theorem valuation_derivation_div_mul_le {c d : Γ₀} {a b : K} (ha : v (D a) * c ≤ d * v a)
    (hb : v (D b) * c ≤ d * v b) : v (D (a / b)) * c ≤ d * v (a / b) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hvb : v b ≠ 0 := (Valuation.ne_zero_iff v).2 hb0
  have key : v (b • D a - a • D b) * c ≤ d * (v a * v b) := by
    calc v (b • D a - a • D b) * c ≤ max (v (b • D a)) (v (a • D b)) * c :=
          mul_le_mul' (Valuation.map_sub v _ _) le_rfl
      _ ≤ d * (v a * v b) := by
        rcases le_total (v (b • D a)) (v (a • D b)) with hle | hle
        · rw [max_eq_right hle, smul_eq_mul, map_mul, mul_assoc]
          calc v a * (v (D b) * c) ≤ v a * (d * v b) := mul_le_mul' le_rfl hb
            _ = d * (v a * v b) := by rw [mul_left_comm]
        · rw [max_eq_left hle, smul_eq_mul, map_mul, mul_assoc]
          calc v b * (v (D a) * c) ≤ v b * (d * v a) := mul_le_mul' le_rfl ha
            _ = d * (v a * v b) := by rw [mul_left_comm, mul_comm (v b)]
  rw [Derivation.leibniz_div, smul_eq_mul, map_mul, mul_assoc, map_pow, map_inv₀]
  calc (v b)⁻¹ ^ 2 * (v (b • D a - a • D b) * c) ≤ (v b)⁻¹ ^ 2 * (d * (v a * v b)) :=
        mul_le_mul' le_rfl key
    _ = d * v (a / b) := by
      rw [map_div₀, div_eq_mul_inv, sq]
      calc (v b)⁻¹ * (v b)⁻¹ * (d * (v a * v b))
          = d * (v a * (v b)⁻¹) * ((v b)⁻¹ * v b) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = d * (v a * (v b)⁻¹) := by rw [inv_mul_cancel₀ hvb, mul_one]

end Quotient

/-! ### The bounds on `B(t)` -/

section Bounds

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {K : IntermediateField k Ω}

/-- **From polynomials to the field `B(t)`.** If the bound `v(D z) c ≤ d v(z)` holds for each `z = P(t)` with `P` over `B`, then it holds on `B(t)`. -/
theorem forall_mem_adjoin_of_forall_eval (D : Derivation k K K) {B : IntermediateField k Ω}
    (hBK : B ≤ K) {t : K} {c d : W.ValueGroup}
    (h : ∀ P : K[X], (∀ n, ((P.coeff n : K) : Ω) ∈ B) →
      W.valuation ((D (P.eval t) : K) : Ω) * c ≤ d * W.valuation ((P.eval t : K) : Ω))
    (z : K) (hz : (z : Ω) ∈ adjoin B {(t : Ω)}) :
    W.valuation ((D z : K) : Ω) * c ≤ d * W.valuation (z : Ω) := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff B _).1 hz
  set ι : B →+* K := (IntermediateField.inclusion hBK).toRingHom
  have hcoe : ∀ q : B[X], (((q.map ι).eval t : K) : Ω) = aeval (t : Ω) q := by
    intro q
    rw [coe_eval, Polynomial.map_map, aeval_def, eval_map]
    rfl
  have hcoeff : ∀ (q : B[X]) n, (((q.map ι).coeff n : K) : Ω) ∈ B := by
    intro q n
    rw [coeff_map]
    exact (q.coeff n).2
  have hz' : z = (r.map ι).eval t / (s.map ι).eval t := by
    apply Subtype.ext
    rw [IntermediateField.coe_div, hcoe, hcoe]
    exact hrs
  rw [hz']
  exact valuation_derivation_div_mul_le (W.valuation.comap (algebraMap K Ω)) D
    (h _ (hcoeff r)) (h _ (hcoeff s))

variable [IsAlgClosed Ω]

/-- **Lemma 9.4.2 of the handbook, for one element** (B2.24.4 of the note N1). Let `D` be a derivation of `K` that is zero on `B ⊆ K` with `D t = 1`. Let the distance of `t` from `B^ac` be finite: `v(y) ≤ v(t - a)` for each `a` algebraic over `B`. Then `v(D z) v(y) ≤ v(z)` for each `z ∈ B(t)`. In additive notation, `ν(D z) ≥ ν(z) - dist(t, B^ac)`. -/
theorem valuation_derivation_mul_le_of_eq_one (D : Derivation k K K) {B : IntermediateField k Ω}
    (hBK : B ≤ K) (hD : ∀ z : K, (z : Ω) ∈ B → D z = 0) {t : K} (ht : D t = 1) {y : Ω}
    (hy : ∀ a : Ω, IsAlgebraic B a → W.valuation y ≤ W.valuation ((t : Ω) - a)) (z : K)
    (hz : (z : Ω) ∈ adjoin B {(t : Ω)}) :
    W.valuation ((D z : K) : Ω) * W.valuation y ≤ 1 * W.valuation (z : Ω) := by
  refine forall_mem_adjoin_of_forall_eval D hBK (fun P hP => ?_) z hz
  have h0 : coeffDeriv D P = 0 := Polynomial.ext fun n => by
    rw [coeff_coeffDeriv, coeff_zero]
    exact hD _ (hP n)
  rw [derivation_eval, h0, eval_zero, zero_add, ht, mul_one, one_mul, coe_eval, coe_eval,
    ← map_mul, ← derivative_map]
  refine valuation_eval_derivative_mul_le _ fun β hβ => hy β (isAlgebraic_of_mem_roots ?_ hβ)
  intro n
  rw [coeff_map]
  exact hP n

/-- **Theorem A of the referee report** (B2.24.5 of the note N1: a bounded derivation extends, bounded, across an element of transcendental type). Let `B ⊆ K`, and let `D` be a derivation of `K` that maps `B` to `B`, with `v(D z) c ≤ d v(z)` for `z ∈ B`, and with `D t = 0`. Let `t` have the algebraic point condition over `B` (for each `a` algebraic over `B` some `b ∈ B` has `v(t - b) < v(t - a)`; this is the strict inequality of Lemma 9.6.1, part 1, of the handbook), and let `v(y) ≤ v(t - b)` for each `b ∈ B`. Then `v(D z) c v(y) ≤ d v(t) v(z)` for each `z ∈ B(t)`. In additive notation the constant grows by `dist(t, B) - ν(t)`.

The proof takes `c₀ ∈ B` nearer to `t` than `0` and each root of `P` and of `P^D`. Then `P(c₀)`, `P^D(c₀)` and `c₀` have the values of `P(t)`, `P^D(t) = D(P(t))` and `t`, and the chain rule `P^D(c₀) = D(P(c₀)) - P'(c₀) D(c₀)` in `B` gives the bound. -/
theorem valuation_derivation_mul_le_of_eq_zero (D : Derivation k K K) {B : IntermediateField k Ω}
    (hBK : B ≤ K) (hDB : ∀ z : K, (z : Ω) ∈ B → ((D z : K) : Ω) ∈ B)
    {c d : W.ValueGroup}
    (hbd : ∀ z : K, (z : Ω) ∈ B →
      W.valuation ((D z : K) : Ω) * c ≤ d * W.valuation (z : Ω))
    {t : K} (ht : D t = 0) (hapc : T5SwapLemma.AlgebraicPointCondition W B (t : Ω)) {y : Ω}
    (hy : ∀ b ∈ B, W.valuation y ≤ W.valuation ((t : Ω) - b)) (z : K)
    (hz : (z : Ω) ∈ adjoin B {(t : Ω)}) :
    W.valuation ((D z : K) : Ω) * (c * W.valuation y) ≤
      (d * W.valuation (t : Ω)) * W.valuation (z : Ω) := by
  refine forall_mem_adjoin_of_forall_eval D hBK (fun P hP => ?_) z hz
  set R := coeffDeriv D P
  set Pω := P.map (algebraMap K Ω)
  set Rω := R.map (algebraMap K Ω)
  have hPω : ∀ n, Pω.coeff n ∈ B := fun n => by rw [coeff_map]; exact hP n
  have hRω : ∀ n, Rω.coeff n ∈ B := fun n => by
    rw [coeff_map, coeff_coeffDeriv]; exact hDB _ (hP n)
  have hDP : D (P.eval t) = R.eval t := by rw [derivation_eval, ht, mul_zero, add_zero]
  -- a point `c₀ ∈ B` nearer to `t` than `0` and the roots of `P` and `P^D`
  have halg : ∀ β ∈ (0 : Ω) ::ₘ (Pω.roots + Rω.roots), IsAlgebraic B β := by
    intro β hβ
    rcases Multiset.mem_cons.1 hβ with rfl | hβ
    · exact isAlgebraic_zero
    rcases Multiset.mem_add.1 hβ with hβ | hβ
    · exact isAlgebraic_of_mem_roots hPω hβ
    · exact isAlgebraic_of_mem_roots hRω hβ
  obtain ⟨c₀, hc₀B, hc₀⟩ :=
    T5ExactDistance.exists_forall_valuation_sub_lt (w := W.valuation)
      (M := B) _ fun β hβ => hapc β (halg β hβ)
  have hc₀0 : W.valuation ((t : Ω) - c₀) < W.valuation (t : Ω) := by
    simpa using hc₀ 0 (Multiset.mem_cons_self _ _)
  have hc₀P : ∀ β ∈ Pω.roots, W.valuation ((t : Ω) - c₀) < W.valuation ((t : Ω) - β) :=
    fun β hβ => hc₀ β (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inl hβ)))
  have hc₀R : ∀ β ∈ Rω.roots, W.valuation ((t : Ω) - c₀) < W.valuation ((t : Ω) - β) :=
    fun β hβ => hc₀ β (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inr hβ)))
  set c' : K := ⟨c₀, hBK hc₀B⟩
  have hvc : W.valuation (c₀ : Ω) = W.valuation (t : Ω) := by
    have := Valuation.map_sub_eq_of_lt_left W.valuation hc₀0
    rwa [sub_sub_cancel] at this
  have hvP : W.valuation (Pω.eval c₀) = W.valuation (Pω.eval (t : Ω)) :=
    T5SwapLemma.valuation_eval_eq Pω hc₀P
  have hvR : W.valuation (Rω.eval c₀) = W.valuation (Rω.eval (t : Ω)) :=
    T5SwapLemma.valuation_eval_eq Rω hc₀R
  -- the roots of `P` are far from `c₀`
  have hroot : ∀ β ∈ Pω.roots, W.valuation y ≤ W.valuation (c₀ - β) := by
    intro β hβ
    have h1 : W.valuation (c₀ - β) = W.valuation ((t : Ω) - β) := by
      rw [show c₀ - β = ((t : Ω) - β) - ((t : Ω) - c₀) by ring]
      exact Valuation.map_sub_eq_of_lt_left _ (hc₀P β hβ)
    obtain ⟨b, hb, hlt⟩ := hapc β (isAlgebraic_of_mem_roots hPω hβ)
    rw [h1]
    exact (hy b hb).trans hlt.le
  have hyt : W.valuation y ≤ W.valuation (t : Ω) := by
    simpa using hy 0 B.zero_mem
  -- the chain rule at `c₀`
  have hchain : R.eval c' = D (P.eval c') - (derivative P).eval c' * D c' := by
    rw [derivation_eval]; ring
  have hPc : ((P.eval c' : K) : Ω) ∈ B := by rw [coe_eval]; exact eval_mem hPω hc₀B
  have hA := hbd _ hPc
  have hc := hbd c' hc₀B
  have hP' : W.valuation (((derivative P).eval c' : K) : Ω) * W.valuation y ≤
      W.valuation ((P.eval c' : K) : Ω) := by
    rw [coe_eval, coe_eval, ← map_mul, ← derivative_map]
    exact valuation_eval_derivative_mul_le _ hroot
  have hRc : W.valuation ((R.eval c' : K) : Ω) * (c * W.valuation y) ≤
      d * W.valuation (t : Ω) * W.valuation ((P.eval c' : K) : Ω) := by
    rw [hchain, AddSubgroupClass.coe_sub, IntermediateField.coe_mul]
    calc W.valuation (((D (P.eval c') : K) : Ω) - (((derivative P).eval c' : K) : Ω) *
          ((D c' : K) : Ω)) * (c * W.valuation y)
        ≤ max (W.valuation ((D (P.eval c') : K) : Ω))
            (W.valuation ((((derivative P).eval c' : K) : Ω) * ((D c' : K) : Ω))) *
              (c * W.valuation y) := mul_le_mul' (Valuation.map_sub _ _ _) le_rfl
      _ ≤ d * W.valuation (t : Ω) * W.valuation ((P.eval c' : K) : Ω) := by
        rcases le_total (W.valuation ((D (P.eval c') : K) : Ω))
          (W.valuation ((((derivative P).eval c' : K) : Ω) * ((D c' : K) : Ω))) with hle | hle
        · rw [max_eq_right hle, map_mul]
          calc W.valuation (((derivative P).eval c' : K) : Ω) * W.valuation ((D c' : K) : Ω) *
                (c * W.valuation y)
              = (W.valuation (((derivative P).eval c' : K) : Ω) * W.valuation y) *
                  (W.valuation ((D c' : K) : Ω) * c) := by
                    simp only [mul_comm, mul_assoc, mul_left_comm]
            _ ≤ W.valuation ((P.eval c' : K) : Ω) * (d * W.valuation (c₀ : Ω)) :=
                mul_le_mul' hP' hc
            _ = d * W.valuation (t : Ω) * W.valuation ((P.eval c' : K) : Ω) := by
                rw [hvc]; simp only [mul_comm, mul_left_comm]
        · rw [max_eq_left hle]
          calc W.valuation ((D (P.eval c') : K) : Ω) * (c * W.valuation y)
              = (W.valuation ((D (P.eval c') : K) : Ω) * c) * W.valuation y := by
                simp only [mul_comm, mul_assoc, mul_left_comm]
            _ ≤ (d * W.valuation ((P.eval c' : K) : Ω)) * W.valuation (t : Ω) :=
                mul_le_mul' hA hyt
            _ = d * W.valuation (t : Ω) * W.valuation ((P.eval c' : K) : Ω) := by
              simp only [mul_comm, mul_left_comm]
  rw [hDP]
  rw [coe_eval, coe_eval] at hRc
  rw [coe_eval, coe_eval]
  change W.valuation (Rω.eval c₀) * _ ≤ _ * W.valuation (Pω.eval c₀) at hRc
  rwa [hvR, hvP] at hRc

end Bounds

/-! ### A bound with an element of the field -/

section Element

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {K : IntermediateField k Ω}

/-- **A bound with an element of `K`.** Let `v(D z) v(y₁) ≤ v(y₂) v(z)` for each `z ∈ K`, with `y₁ ≠ 0`. Let `K` have a nonzero element `g` with `v(g) < 1`, and let the value group be archimedean. Then there is `e ≠ 0` in `K` with `w(D z) ≤ w(e) w(z)` for each `z`, for the valuation `w = W ∩ K`. -/
theorem exists_bound_of_forall
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (D : Derivation k K K) {y₁ y₂ : Ω} (hy₁ : y₁ ≠ 0)
    (h : ∀ z : K, W.valuation ((D z : K) : Ω) * W.valuation y₁ ≤
      W.valuation y₂ * W.valuation (z : Ω))
    {g : K} (hg : g ≠ 0) (hg1 : W.valuation (g : Ω) < 1) :
    ∃ e : K, e ≠ 0 ∧ ∀ z, (W.comap (algebraMap K Ω)).valuation (D z) ≤
      (W.comap (algebraMap K Ω)).valuation e * (W.comap (algebraMap K Ω)).valuation z := by
  have hv₁ : W.valuation y₁ ≠ 0 := (Valuation.ne_zero_iff _).2 hy₁
  rcases eq_or_ne y₂ 0 with rfl | hy₂
  · refine ⟨1, one_ne_zero, fun z => ?_⟩
    have h0 := h z
    rw [map_zero, zero_mul] at h0
    have hDz : D z = 0 := by
      have : W.valuation ((D z : K) : Ω) = 0 :=
        (mul_eq_zero.1 (le_antisymm h0 zero_le)).resolve_right hv₁
      exact Subtype.ext ((Valuation.zero_iff _).1 this)
    rw [hDz, map_zero]
    exact zero_le
  obtain ⟨n, hn⟩ := harch (g : Ω) (y₁ / y₂) hg1 (div_ne_zero hy₁ hy₂)
  have hgn : (g : Ω) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg)
  refine ⟨(g ^ n)⁻¹, inv_ne_zero (pow_ne_zero _ hg), fun z => ?_⟩
  rw [← map_mul, T1DescentAssembly.valuation_le_iff_of_comap_eq rfl]
  change W.valuation ((D z : K) : Ω) ≤ W.valuation ((((g ^ n)⁻¹ * z : K)) : Ω)
  rw [IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow, map_mul,
    map_inv₀, map_pow]
  have hvg : W.valuation (g : Ω) ^ n ≠ 0 := by
    rw [← map_pow]; exact (Valuation.ne_zero_iff _).2 hgn
  have key : W.valuation y₂ * (W.valuation (g : Ω) ^ n) < W.valuation y₁ := by
    rw [map_div₀] at hn
    calc W.valuation y₂ * W.valuation (g : Ω) ^ n < W.valuation y₂ *
          (W.valuation y₁ / W.valuation y₂) :=
          mul_lt_mul_of_pos_left hn (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy₂))
      _ = W.valuation y₁ := mul_div_cancel₀ _ ((Valuation.ne_zero_iff _).2 hy₂)
  have h1 := h z
  rw [le_inv_mul_iff₀ (zero_lt_iff.2 hvg)]
  refine (mul_le_mul_iff_right₀ (zero_lt_iff.2 hv₁)).1 ?_
  calc W.valuation y₁ * (W.valuation (g : Ω) ^ n * W.valuation ((D z : K) : Ω))
      = W.valuation (g : Ω) ^ n * (W.valuation ((D z : K) : Ω) * W.valuation y₁) := by
        simp only [mul_comm, mul_left_comm]
    _ ≤ W.valuation (g : Ω) ^ n * (W.valuation y₂ * W.valuation (z : Ω)) :=
        mul_le_mul' le_rfl h1
    _ = (W.valuation y₂ * W.valuation (g : Ω) ^ n) * W.valuation (z : Ω) := by
      simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ W.valuation y₁ * W.valuation (z : Ω) := mul_le_mul' key.le le_rfl

end Element

end BoundedDerivationExtension

end Singularity
