/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.LogJacobianCriterionField
import Mathlib.FieldTheory.Perfect

/-!
# The log-Jacobian criterion at the origin of affine space

Let `k` be a perfect field of characteristic `p`, let `σ` be a finite type, let `L` be the local ring of `k[x_i : i ∈ σ]` at the origin (`OriginLocalRing σ k`), and let `K` be the fraction field of `k[x_i : i ∈ σ]`. The file `LogJacobianCriterionField.lean` proves Theorem 4.4.16 of Volume 5, Chapter 4 of the handbook with three hypotheses on a field that contains the local ring: `hext`, `hdetE` and `hconstE`. This file proves the three hypotheses for `L` and `K`, with the coordinates `x_i` and the derivations `originDerivation i`. So a principal log-Jacobian ideal of `f ∈ L` with a nonzero generator makes `f` foliated monomial, with no other hypothesis.

## Main definitions

* `Singularity.fractionDerivation`: the partial derivative `∂ / ∂ x_i` of the fraction field `K`.
* `Singularity.originLocalRing_fractionRing_isScalarTower`: the scalar tower `k → L → K`.

## Main results

* `Singularity.exists_pow_eq_of_pderiv_eq_zero`: over a perfect field of characteristic `p`, a polynomial with all partial derivatives zero is a `p`-th power.
* `Singularity.derivation_eq_zero_of_isLocalization`: a derivation of a localization that is zero on the base ring is zero.
* `Singularity.fractionDerivation_algebraMap_originLocalRing`: `fractionDerivation i` extends `originDerivation i` (the hypothesis `hext`).
* `Singularity.fractionRing_derivation_eq_zero`: a `k`-derivation of `K` that kills all the `x_i` is zero (the hypothesis `hdetE`).
* `Singularity.exists_pow_eq_of_fractionDerivation_eq_zero`: an element of `K` that all `fractionDerivation j` kill is a `p`-th power (the hypothesis `hconstE`).
* `Singularity.isFoliatedMonomial_origin_of_derivLogJacobian_eq_span`: if the log-Jacobian ideal of `f ∈ L` is principal with a nonzero generator, then `f` is foliated monomial for `K`.

## The proof

The field `K` is a localization of `k[x]`, so it is formally étale over `k[x]`. The derivation `pderiv i` of `k[x]` extends to `K` by the base change of the module of Kähler differentials, as in `originDerivation`. Two derivations of a localization that agree on the base ring are equal, by the quotient rule. This gives `hext` and `hdetE`. For `hconstE`, write `g = a / b` with polynomials `a` and `b ≠ 0`. Then `g = a * b ^ (p - 1) / b ^ p`, and the derivations kill `b ^ p`. So all the partial derivatives of `a * b ^ (p - 1)` are zero. Then each exponent of each monomial of `a * b ^ (p - 1)` is divisible by `p`, each coefficient is a `p`-th power because `k` is perfect, and the Frobenius map is additive. So `a * b ^ (p - 1) = q ^ p` and `g = (q / b) ^ p`. The regular system of parameters `x_i` of `L` is `isRegularSystemOfParameters_X`.

## What is not proved

* The file treats only the local ring of affine space at the origin over a perfect field. The general regular local ring essentially of finite type over a perfect field is not treated.
* All the coordinates are parameters. Coordinates that are units with residues that form a `p`-basis of the residue field (residual coordinates) are not treated.
* The existence of a model with a principal log-Jacobian ideal in dimension 4 is open, and this file does not prove it.
* Local uniformization in positive characteristic and dimension 4 or more is open, and this file does not prove it.

## References

* Volume 5, Chapter 4 of the handbook, Lemma 4.4.1, Lemma 4.4.5 and Theorem 4.4.16.
* H. Matsumura, *Commutative Ring Theory*, Section 26 (`p`-bases and derivations).
-/

open MvPolynomial Singularity.Algebra

namespace Singularity

section Polynomial

variable {σ k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

omit [Fact p.Prime] [PerfectRing k p] in
/-- In characteristic `p`, if all the partial derivatives of a polynomial `g` are zero, then `p` divides each exponent of each monomial of `g`. -/
theorem dvd_of_mem_support_of_pderiv_eq_zero {g : MvPolynomial σ k}
    (h : ∀ j, pderiv j g = 0) {m : σ →₀ ℕ} (hm : m ∈ g.support) (j : σ) : p ∣ m j := by
  by_contra hn
  have hj : m j ≠ 0 := fun h0 => hn (h0 ▸ dvd_zero p)
  set m0 := m - Finsupp.single j 1
  have hm0 : m0 + Finsupp.single j 1 = m := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp [m0]
      omega
    · simp [m0, Ne.symm hij]
  have h1 := coeff_pderiv (i := j) g m0
  rw [h j, hm0, show (0 : MvPolynomial σ k).coeff m0 = 0 from rfl] at h1
  have h2 : ((m0 j : k) + 1) = (m j : k) := by
    rw [← hm0]
    simp
  rw [h2] at h1
  have h3 : (m j : k) ≠ 0 := fun h0 => hn ((CharP.cast_eq_zero_iff k p _).mp h0)
  exact (MvPolynomial.mem_support_iff.mp hm) ((mul_eq_zero.mp h1.symm).resolve_right h3)

/-- **A polynomial with all partial derivatives zero is a `p`-th power** over a perfect field `k` of characteristic `p`. Each exponent is divisible by `p`, each coefficient is a `p`-th power, and the Frobenius map is additive. -/
theorem exists_pow_eq_of_pderiv_eq_zero {g : MvPolynomial σ k} (h : ∀ j, pderiv j g = 0) :
    ∃ q : MvPolynomial σ k, q ^ p = g := by
  refine ⟨∑ m ∈ g.support, monomial (Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) m)
    ((frobeniusEquiv k p).symm (g.coeff m)), ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [← support_sum_monomial_coeff g]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : p • Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) m = m := by
    ext i
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (dvd_of_mem_support_of_pderiv_eq_zero p h hm i)
  rw [monomial_pow, hm', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

end Polynomial

section Localization

variable {k R S M : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] (N : Submonoid R) [IsLocalization N S] [AddCommGroup M]
  [Module S M] [Module k M] [IsScalarTower k S M]

include N in
omit [Algebra k R] [IsScalarTower k R S] [IsScalarTower k S M] in
/-- A derivation of a localization `S` of `R` that is zero on the image of `R` is zero (the quotient rule). -/
theorem derivation_eq_zero_of_isLocalization (δ : Derivation k S M)
    (h : ∀ r : R, δ (algebraMap R S r) = 0) : δ = 0 := by
  ext z
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective N z
  have h1 := congrArg δ (IsLocalization.mk'_spec S r s)
  rw [Derivation.leibniz, h, h, smul_zero, zero_add] at h1
  obtain ⟨u, hu⟩ := IsLocalization.map_units S s
  rw [← hu] at h1
  rw [Derivation.zero_apply, ← one_smul S (δ (IsLocalization.mk' S r s)), ← u.inv_mul, mul_smul,
    h1, smul_zero]

end Localization

section Fraction

variable {σ k : Type*} [Field k]

/-- The scalar tower `k → L → K` for the local ring `L` of `k[x_i : i ∈ σ]` at the origin and the fraction field `K` of `k[x_i : i ∈ σ]`. -/
instance originLocalRing_fractionRing_isScalarTower :
    IsScalarTower k (OriginLocalRing σ k) (FractionRing (MvPolynomial σ k)) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (OriginLocalRing σ k),
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The partial derivative `∂ / ∂ x_i` of the fraction field `K` of `k[x_i : i ∈ σ]`. It extends `MvPolynomial.pderiv i`. The field `K` is a localization of the polynomial ring, so it is formally étale over it, and the construction is the one of `originDerivation`. -/
noncomputable def fractionDerivation (i : σ) :
    Derivation k (FractionRing (MvPolynomial σ k)) (FractionRing (MvPolynomial σ k)) :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing (MvPolynomial σ k))
    (nonZeroDivisors (MvPolynomial σ k))
  ((((Algebra.linearMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))).compDer
    (pderiv i)).liftKaehlerDifferential.liftBaseChange (FractionRing (MvPolynomial σ k))) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial σ k)
      (FractionRing (MvPolynomial σ k))).symm.toLinearMap).compDer (KaehlerDifferential.D k _)

/-- The derivation `fractionDerivation i` extends `MvPolynomial.pderiv i`. -/
theorem fractionDerivation_algebraMap (i : σ) (g : MvPolynomial σ k) :
    fractionDerivation i (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) g) =
      algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (pderiv i g) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing (MvPolynomial σ k))
    (nonZeroDivisors (MvPolynomial σ k))
  simp only [fractionDerivation, Derivation.coe_comp, LinearMap.coe_comp, Function.comp_apply,
    Derivation.coeFn_coe, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.linearMap_apply]

/-- **The extension of `originDerivation i` to the fraction field** (the hypothesis `hext`). The derivation `fractionDerivation i` maps the image of `r ∈ L` to the image of `originDerivation i r`. -/
theorem fractionDerivation_algebraMap_originLocalRing (i : σ) (r : OriginLocalRing σ k) :
    fractionDerivation i (algebraMap (OriginLocalRing σ k) (FractionRing (MvPolynomial σ k)) r) =
      algebraMap (OriginLocalRing σ k) (FractionRing (MvPolynomial σ k)) (originDerivation i r) := by
  have h := derivation_eq_zero_of_isLocalization (originIdeal σ k).primeCompl
    ((fractionDerivation i).compAlgebraMap (OriginLocalRing σ k) -
      (Algebra.linearMap (OriginLocalRing σ k) (FractionRing (MvPolynomial σ k))).compDer
        (originDerivation i)) fun g => by
    simp only [Derivation.sub_apply, Derivation.compAlgebraMap_apply, Derivation.coe_comp,
      LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe,
      LinearMap.coe_restrictScalars, Algebra.linearMap_apply, originDerivation_algebraMap]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      fractionDerivation_algebraMap, sub_self]
  have h1 := DFunLike.congr_fun h r
  simp only [Derivation.sub_apply, Derivation.compAlgebraMap_apply, Derivation.coe_comp,
    LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe,
    LinearMap.coe_restrictScalars, Algebra.linearMap_apply, Derivation.zero_apply] at h1
  exact sub_eq_zero.mp h1

/-- **A derivation of the fraction field is determined by its values on the variables** (the hypothesis `hdetE`). A `k`-derivation of the fraction field of `k[x_i : i ∈ σ]` that kills the images of all the `x_i` in `L` is zero. -/
theorem fractionRing_derivation_eq_zero
    (δ : Derivation k (FractionRing (MvPolynomial σ k)) (FractionRing (MvPolynomial σ k)))
    (h : ∀ j, δ (algebraMap (OriginLocalRing σ k) (FractionRing (MvPolynomial σ k))
      (algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (X j))) = 0) : δ = 0 := by
  refine derivation_eq_zero_of_isLocalization (nonZeroDivisors (MvPolynomial σ k)) δ fun g => ?_
  exact derivation_eq_zero_of_forall_mem_vars (D := δ.compAlgebraMap (MvPolynomial σ k))
    fun i _ => by
      rw [Derivation.compAlgebraMap_apply, IsScalarTower.algebraMap_apply (MvPolynomial σ k)
        (OriginLocalRing σ k)]
      exact h i

/-- **The common constants of the partial derivatives are `p`-th powers** (the hypothesis `hconstE`). Let `k` be a perfect field of characteristic `p`. An element `g` of the fraction field of `k[x_i : i ∈ σ]` that all `fractionDerivation j` kill is a `p`-th power. Write `g = a / b`. Then `g = a * b ^ (p - 1) / b ^ p`, and all the partial derivatives of `a * b ^ (p - 1)` are zero. -/
theorem exists_pow_eq_of_fractionDerivation_eq_zero (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {g : FractionRing (MvPolynomial σ k)}
    (h : ∀ j, fractionDerivation j g = 0) : ∃ c, c ^ p = g := by
  set φ := algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  have : CharP (FractionRing (MvPolynomial σ k)) p :=
    charP_of_injective_algebraMap (algebraMap k (FractionRing (MvPolynomial σ k))).injective p
  have hp := (Fact.out : p.Prime).one_le
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ k)) g
  set g := IsLocalization.mk' (FractionRing (MvPolynomial σ k)) a b
  have hb : φ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hspec : g * φ b = φ a := IsLocalization.mk'_spec _ a b
  have hφ : φ (a * b ^ (p - 1)) = g * φ b ^ p := by
    rw [map_mul, map_pow, ← hspec, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
  have hd : ∀ j, pderiv j (a * (b : MvPolynomial σ k) ^ (p - 1)) = 0 := fun j => by
    apply IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
    rw [map_zero, ← fractionDerivation_algebraMap, hφ, Derivation.leibniz,
      derivation_pow_char (p := p), h j, smul_zero, smul_zero, add_zero]
  obtain ⟨q, hq⟩ := exists_pow_eq_of_pderiv_eq_zero p hd
  refine ⟨φ q / φ b, ?_⟩
  rw [div_pow, ← map_pow, hq, hφ, mul_div_assoc, div_self (pow_ne_zero p hb), mul_one]

end Fraction

section Criterion

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- **The log-Jacobian criterion at the origin of affine space** (Theorem 4.4.16 of Volume 5, Chapter 4 of the handbook, for the local ring `L` of `k[x_i : i ∈ σ]` at the origin). Let `k` be a perfect field of characteristic `p`, and let `Δ` be a set of indices. If the log-Jacobian ideal of `f ∈ L` for the coordinates `x_i` and the derivations `∂ / ∂ x_i` is principal with a nonzero generator, then `f` is foliated monomial for the fraction field `K` of `k[x_i : i ∈ σ]`. -/
theorem isFoliatedMonomial_origin_of_derivLogJacobian_eq_span (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectField k] (Δ : Finset σ) {f g : OriginLocalRing σ k} (hg : g ≠ 0)
    (hJ : derivLogJacobian originDerivation
        (fun i => algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (X i)) Δ f =
      Ideal.span {g}) :
    IsFoliatedMonomial p (FractionRing (MvPolynomial σ k)) f := by
  classical
  have : CharP (OriginLocalRing σ k) p :=
    charP_of_injective_algebraMap (algebraMap k (OriginLocalRing σ k)).injective p
  exact isFoliatedMonomial_of_derivLogJacobian_eq_span p (FractionRing (MvPolynomial σ k))
    (IsFractionRing.injective (OriginLocalRing σ k) (FractionRing (MvPolynomial σ k)))
    fractionDerivation fractionDerivation_algebraMap_originLocalRing
    fractionRing_derivation_eq_zero (fun _ => exists_pow_eq_of_fractionDerivation_eq_zero p)
    originDerivation_X originLocalRing_derivation_eq_zero (isRegularSystemOfParameters_X σ k)
    (algebraMap_X_injective σ k) hg hJ

end Criterion

end Singularity
