/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Singularity.Algebra.DerivationIdealPow

/-!
# Derivations of a localization and of an adic completion

Let `k` be a ring, let `A` be a `k`-algebra and let `D` be a `k`-derivation of `A`. This file extends `D` to each localization of `A` and to the `I`-adic completion of `A`, for each ideal `I`. For the polynomial ring `k[x_i : i ∈ σ]` and a prime `P`, this gives the partial derivatives `∂ / ∂ x_i` on the completion of the local ring at `P`. These derivations are the input of the Jacobian criterion in the completion (`Singularity.Algebra.isRegularLocalRing_localization_quotient_of_derivations`), which shows that the formal fibres of `k[x_i : i ∈ σ]` are regular in characteristic `0` (Matsumura, Theorem 32.4 for a field of characteristic `0`).

## Main results

* `Singularity.Algebra.localizationDerivation`, `Singularity.Algebra.localizationDerivation_algebraMap`: the extension of `D` to a localization of `A`.
* `Singularity.Algebra.adicCompletionDerivation`, `Singularity.Algebra.adicCompletionDerivation_of`, `Singularity.Algebra.adicCompletionDerivation_algebraMap`: the extension of `D` to the `I`-adic completion of `A`.
* `Singularity.Algebra.localizationPDeriv`, `Singularity.Algebra.completionPDeriv`: the partial derivative `∂ / ∂ x_i` on the local ring `L` of `k[x_i : i ∈ σ]` at a prime `P`, and on the completion `L̂` of `L` at its maximal ideal.
* `Singularity.Algebra.localizationPDeriv_algebraMap`, `Singularity.Algebra.completionPDeriv_algebraMap`: these derivations extend `MvPolynomial.pderiv i`.

## The construction

A localization `S` of `A` is formally étale over `A`, so `S ⊗_A Ω_{A/k}` is `Ω_{S/k}` (`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`). The derivation `D` gives an `A`-linear map `Ω_{A/k} → S`, its base change is an `S`-linear map `Ω_{S/k} → S`, and the composite with the universal derivation of `S` is the extension of `D`.

For the completion, the Leibniz rule gives `D (I ^ (n + 1)) ⊆ I ^ n` (`Singularity.derivation_mem_pow_succ`). An element `x` of the completion is a compatible family of classes `x_n ∈ A ⧸ I ^ n`. Let `a` be a lift of `x_{n+1}` to `A`. The class of `D a` in `A ⧸ I ^ n` does not depend on the lift, and it is the term of index `n` of the extension of `D` at `x`. Every lift of `x_{n+1}` is also a lift of `x_m` for each `m ≤ n + 1`, so the family is compatible. The sum, the scalar multiple and the Leibniz rule are checked on lifts, term by term.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AdicCompletion

namespace Singularity.Algebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

section Localization

variable (M : Submonoid A) (S : Type*) [CommRing S] [Algebra A S] [Algebra k S]
  [IsScalarTower k A S] [IsLocalization M S]

/-- The extension of a derivation `D` of `A` to a localization `S` of `A`. The ring `S` is formally étale over `A`, so `S ⊗_A Ω_{A/k} = Ω_{S/k}`, and the base change of the map `Ω_{A/k} → S` given by `D` is a map `Ω_{S/k} → S`. -/
noncomputable def localizationDerivation (D : Derivation k A A) : Derivation k S S :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := S) M
  ((((Algebra.linearMap A S).compDer D).liftKaehlerDifferential.liftBaseChange S) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A S).symm.toLinearMap).compDer
      (KaehlerDifferential.D k S)

/-- The derivation `localizationDerivation M S D` extends `D`. -/
theorem localizationDerivation_algebraMap (D : Derivation k A A) (a : A) :
    localizationDerivation M S D (algebraMap A S a) = algebraMap A S (D a) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := S) M
  simp only [localizationDerivation, Derivation.coe_comp, LinearMap.coe_comp,
    Function.comp_apply, Derivation.coeFn_coe, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.linearMap_apply]

end Localization

/-! ### Adic completions -/

section Completion

variable (I : Ideal A) (D : Derivation k A A)

/-- Membership in `I ^ n • ⊤`, the ideal in the definition of the completion, is membership in `I ^ n`. -/
theorem mem_pow_smul_top_iff {n : ℕ} {a : A} : a ∈ (I ^ n • ⊤ : Ideal A) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

/-- A lift of the term of index `n` of an element of the completion is a lift of each term of smaller index. -/
theorem mk_eq_val_of_le {x : AdicCompletion I A} {m n : ℕ} (hmn : m ≤ n) {a : A}
    (ha : Ideal.Quotient.mk (I ^ n • ⊤ : Ideal A) a = x.val n) :
    Ideal.Quotient.mk (I ^ m • ⊤ : Ideal A) a = x.val m := by
  rw [← x.property hmn, ← ha]
  rfl

/-- The term of index `n` of the extension of `D` at `x`: the class of `D a` in `A ⧸ I ^ n`, for a lift `a` of the term of index `n + 1` of `x`. -/
noncomputable def adicCompletionDerivationAux (x : AdicCompletion I A) (n : ℕ) :
    A ⧸ (I ^ n • ⊤ : Ideal A) :=
  Ideal.Quotient.mk _ (D (Ideal.Quotient.mk_surjective (x.val (n + 1))).choose)

/-- The term of index `n` of the extension of `D` does not depend on the lift. -/
theorem adicCompletionDerivationAux_eq (x : AdicCompletion I A) (n : ℕ) (a : A)
    (ha : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal A) a = x.val (n + 1)) :
    adicCompletionDerivationAux I D x n = Ideal.Quotient.mk _ (D a) := by
  have hc := (Ideal.Quotient.mk_surjective (x.val (n + 1))).choose_spec
  have h := Ideal.Quotient.eq.mp (hc.trans ha.symm)
  rw [mem_pow_smul_top_iff] at h
  refine Ideal.Quotient.eq.mpr ?_
  rw [← map_sub, mem_pow_smul_top_iff]
  exact derivation_mem_pow_succ D I n _ h

/-- The extension of `D` at `x`, as an element of the completion. -/
noncomputable def adicCompletionDerivationFun (x : AdicCompletion I A) : AdicCompletion I A :=
  ⟨adicCompletionDerivationAux I D x, fun {m n} hmn => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
    rw [adicCompletionDerivationAux_eq I D x n a ha,
      adicCompletionDerivationAux_eq I D x m a (mk_eq_val_of_le I (Nat.succ_le_succ hmn) ha)]
    rfl⟩

theorem adicCompletionDerivationFun_val (x : AdicCompletion I A) (n : ℕ) (a : A)
    (ha : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal A) a = x.val (n + 1)) :
    (adicCompletionDerivationFun I D x).val n = Ideal.Quotient.mk _ (D a) :=
  adicCompletionDerivationAux_eq I D x n a ha

/-- The extension of a derivation `D` of `A` to the `I`-adic completion of `A`. The term of index `n` of its value at `x` is the class of `D a` in `A ⧸ I ^ n`, for a lift `a` of the term of index `n + 1` of `x`. -/
noncomputable def adicCompletionDerivation :
    Derivation k (AdicCompletion I A) (AdicCompletion I A) :=
  Derivation.mk'
    { toFun := adicCompletionDerivationFun I D
      map_add' := fun x y => by
        ext n
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (n + 1))
        have hab : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal A) (a + b) =
            (x + y).val (n + 1) := by
          rw [map_add, ha, hb]
          rfl
        rw [val_add_apply, adicCompletionDerivationFun_val I D _ n _ hab,
          adicCompletionDerivationFun_val I D _ n _ ha,
          adicCompletionDerivationFun_val I D _ n _ hb, map_add, map_add]
      map_smul' := fun c x => by
        ext n
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
        have hca : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal A) (c • a) =
            (c • x).val (n + 1) := by
          rw [val_smul_apply, ← ha]
          rfl
        rw [RingHom.id_apply, val_smul_apply, adicCompletionDerivationFun_val I D _ n _ hca,
          adicCompletionDerivationFun_val I D _ n _ ha, Derivation.map_smul]
        rfl }
    fun x y => by
      ext n
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (n + 1))
      have hab : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal A) (a * b) =
          (x * y).val (n + 1) := by
        rw [map_mul, ha, hb]
        rfl
      change (adicCompletionDerivationFun I D (x * y)).val n =
        (x * adicCompletionDerivationFun I D y + y * adicCompletionDerivationFun I D x).val n
      rw [val_add_apply, val_mul, val_mul, adicCompletionDerivationFun_val I D _ n _ hab,
        adicCompletionDerivationFun_val I D _ n _ ha,
        adicCompletionDerivationFun_val I D _ n _ hb, ← mk_eq_val_of_le I n.le_succ ha,
        ← mk_eq_val_of_le I n.le_succ hb, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]

/-- The term of index `n` of `adicCompletionDerivation I D x` is the class of `D a`, for a lift `a` of the term of index `n + 1` of `x`. -/
theorem adicCompletionDerivation_val (x : AdicCompletion I A) (n : ℕ) (a : A)
    (ha : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal A) a = x.val (n + 1)) :
    (adicCompletionDerivation I D x).val n = Ideal.Quotient.mk _ (D a) :=
  adicCompletionDerivationFun_val I D x n a ha

/-- The derivation `adicCompletionDerivation I D` extends `D`. -/
theorem adicCompletionDerivation_of (a : A) :
    adicCompletionDerivation I D (of I A a) = of I A (D a) := by
  ext n
  rw [adicCompletionDerivation_val I D _ n a (of_apply I A a (n + 1)).symm, of_apply]
  rfl

/-- The derivation `adicCompletionDerivation I D` extends `D`, in terms of `algebraMap`. -/
theorem adicCompletionDerivation_algebraMap (a : A) :
    adicCompletionDerivation I D (algebraMap A (AdicCompletion I A) a) =
      algebraMap A (AdicCompletion I A) (D a) := by
  rw [algebraMap_apply, algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply, adicCompletionDerivation_of]

end Completion

/-! ### Partial derivatives on the completion of a local ring of a polynomial ring -/

section Polynomial

variable {σ : Type*} (P : Ideal (MvPolynomial σ k)) [P.IsPrime]

/-- The partial derivative `∂ / ∂ x_i` on the local ring `L` of `k[x_i : i ∈ σ]` at a prime `P`. -/
noncomputable def localizationPDeriv (i : σ) :
    Derivation k (Localization.AtPrime P) (Localization.AtPrime P) :=
  localizationDerivation P.primeCompl (Localization.AtPrime P) (MvPolynomial.pderiv i)

/-- The derivation `localizationPDeriv P i` extends `MvPolynomial.pderiv i`. -/
theorem localizationPDeriv_algebraMap (i : σ) (f : MvPolynomial σ k) :
    localizationPDeriv P i (algebraMap (MvPolynomial σ k) (Localization.AtPrime P) f) =
      algebraMap (MvPolynomial σ k) (Localization.AtPrime P) (MvPolynomial.pderiv i f) :=
  localizationDerivation_algebraMap P.primeCompl (Localization.AtPrime P) _ f

/-- The partial derivative `∂ / ∂ x_i` on the completion `L̂` of the local ring `L` of `k[x_i : i ∈ σ]` at a prime `P`, at the maximal ideal of `L`. -/
noncomputable def completionPDeriv (i : σ) :
    Derivation k
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P))
        (Localization.AtPrime P)) :=
  adicCompletionDerivation (IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (localizationPDeriv P i)

/-- The derivation `completionPDeriv P i` extends `MvPolynomial.pderiv i`. -/
theorem completionPDeriv_algebraMap (i : σ) (f : MvPolynomial σ k) :
    completionPDeriv P i (algebraMap (MvPolynomial σ k)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P))
        (Localization.AtPrime P)) f) =
      algebraMap (MvPolynomial σ k)
        (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P))
          (Localization.AtPrime P)) (MvPolynomial.pderiv i f) := by
  rw [algebraMap_apply, algebraMap_apply, completionPDeriv, adicCompletionDerivation_of,
    localizationPDeriv_algebraMap]

end Polynomial

end Singularity.Algebra
