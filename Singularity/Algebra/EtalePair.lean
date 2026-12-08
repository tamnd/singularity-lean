/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Smooth.Flat

/-!
# Standard étale algebras of a polynomial that need not be monic

Let `f, g ∈ R[X]` be polynomials such that `f'` is invertible in `R[X][1/g] / (f)`, in the form `f' p₁ + f p₂ = g^n`. The algebra `R[X][Y] / (f, Y g - 1) = R[X][1/g] / (f)` is étale over `R`, hence flat. Mathlib's `StandardEtalePair` asks for `f` to be monic. Its proof of formal étaleness does not use this, and this file repeats that proof without it. The monic condition is only needed there to make the algebra finite over `R[1/…]`, which is not used here.

Handbook: Volume 10, Step 1 of the proof of Proposition 13.3.4. There the polynomial is a unit Hensel datum `H`, not monic in general, with `H'(0)` a unit. The book shows that `(R[X] / (H))` localized at `(m_R, X)` is flat over `R` by the local flatness criterion [Mat, Theorem 22.5]. The Lean proof uses instead that `R[X][1/H'] / (H)` is étale over `R` (`Singularity.Algebra.EtalePair.flat`), so that criterion is not needed.

## Main definitions

* `Singularity.Algebra.EtalePair R`: a pair `f, g ∈ R[X]` with `f' p₁ + f p₂ = g^n`.
* `Singularity.Algebra.EtalePair.Ring`: the algebra `R[X][Y] / (f, Y g - 1)`.
* `Singularity.Algebra.EtalePair.lift`: the map to `S` sending `X` to a root `x` of `f` with `g(x)` a unit.

## Main results

* `Singularity.Algebra.EtalePair.instEtale`: the algebra is étale over `R`.
* `Singularity.Algebra.EtalePair.flat`: the algebra is flat over `R`.
* `Singularity.Algebra.EtalePair.exists_eq_mul_pow`: every element is `p(X) / g(X)^n`.
-/

universe u

open Polynomial

open scoped Bivariate

noncomputable section

namespace Singularity.Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

variable (R) in
/-- A pair `f, g ∈ R[X]` such that `f'` is invertible in `R[X][1/g] / (f)`, without asking `f` to be monic (as in Mathlib's `StandardEtalePair`). Step 1 of the proof of Proposition 13.3.4 of Volume 10 applies it to a unit Hensel datum `f = H` and `g = H'`. -/
structure EtalePair : Type _ where
  /-- The polynomial to be quotiented out. -/
  f : R[X]
  /-- The polynomial to be inverted. -/
  g : R[X]
  /-- `f'` is invertible in `R[X][1/g] / (f)`. -/
  cond : ∃ p₁ p₂ n, derivative f * p₁ + f * p₂ = g ^ n

namespace EtalePair

variable (P : EtalePair R)

/-- The algebra `R[X][Y] / (f, Y g - 1) = R[X][1/g] / (f)` of an `EtalePair`. -/
protected def Ring := R[X][Y] ⧸ Ideal.span {C P.f, Y * C P.g - 1}
  deriving CommRing, Algebra R

/-- The class of `X` in `R[X][Y] / (f, Y g - 1)`. -/
protected def X : P.Ring := Ideal.Quotient.mk _ (C .X)

/-- There is a map from `R[X][Y] / (f, Y g - 1)` to `S` sending `X` to `x` if and only if `f(x) = 0` and `g(x)` is a unit. -/
def HasMap (x : S) : Prop :=
  aeval x P.f = 0 ∧ IsUnit (aeval x P.g)

/-- The map `R[X][Y] / (f, Y g - 1) → S` sending `X` to `x`, for `x` with `f(x) = 0` and `g(x)` a unit. -/
def lift (x : S) (h : P.HasMap x) : P.Ring →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (aevalAeval x ↑(h.2.unit⁻¹))
    (Ideal.span_le (I := RingHom.ker _).mpr (by simp [Set.pair_subset_iff, h.1]))

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma lift_X (x : S) (h : P.HasMap x) : P.lift x h P.X = x := by
  simp [lift, EtalePair.Ring, EtalePair.X]

variable {P} in
lemma HasMap.map {T : Type*} [CommRing T] [Algebra R T] {x : S} (h : P.HasMap x)
    (f : S →ₐ[R] T) : P.HasMap (f x) :=
  ⟨by simp [aeval_algHom, h.1], by simpa [aeval_algHom] using h.2.map f⟩

set_option backward.isDefEq.respectTransparency false in
lemma aeval_X_eq : aeval (R := R) P.X = (Ideal.Quotient.mkₐ _ _).comp Polynomial.CAlgHom := by
  ext; simp [EtalePair.Ring, EtalePair.X]

set_option backward.isDefEq.respectTransparency false in
lemma aeval_X_g_mul_mk_Y : aeval P.X P.g * Ideal.Quotient.mk _ .X = 1 := by
  rw [aeval_X_eq]
  dsimp [EtalePair.Ring]
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), ← sub_eq_zero, ← map_sub, mul_comm]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

set_option backward.isDefEq.respectTransparency false in
lemma aeval_X_f : aeval P.X P.f = 0 := by
  rw [aeval_X_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))

variable {P} in
lemma hasMap_X : P.HasMap P.X :=
  ⟨P.aeval_X_f, IsUnit.of_mul_eq_one _ P.aeval_X_g_mul_mk_Y⟩

set_option backward.isDefEq.respectTransparency false in
variable {P} in
@[ext]
lemma hom_ext {f g : P.Ring →ₐ[R] S} (H : f P.X = g P.X) : f = g := by
  have H : (f.comp (Ideal.Quotient.mkₐ R _)).comp CAlgHom =
    (g.comp (Ideal.Quotient.mkₐ R _)).comp CAlgHom := Polynomial.algHom_ext (by simpa)
  refine Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext' H ?_)
  change f.toMonoidHom (Ideal.Quotient.mk _ .X) = g.toMonoidHom (Ideal.Quotient.mk _ .X)
  rw [← show (↑P.hasMap_X.2.unit⁻¹ : P.Ring) = Ideal.Quotient.mk _ .X from
    Units.mul_eq_one_iff_inv_eq.mp P.aeval_X_g_mul_mk_Y, ← Units.coe_map_inv, ← Units.coe_map_inv]
  congr 2
  ext
  simpa [P.aeval_X_eq] using! congr($H _)

/-- Maps out of `R[X][Y] / (f, Y g - 1)` correspond to the `x` with `f(x) = 0` and `g(x)` a unit. -/
@[simps]
def homEquiv : (P.Ring →ₐ[R] S) ≃ { x : S // P.HasMap x } where
  toFun f := ⟨f P.X, hasMap_X.map f⟩
  invFun x := P.lift x.1 x.2
  left_inv f := P.hom_ext (by simp)
  right_inv x := by simp

lemma existsUnique_hasMap_of_hasMap_quotient_of_sq_eq_bot
    (I : Ideal S) (hI : I ^ 2 = ⊥) (x : S) (hx : P.HasMap (Ideal.Quotient.mk I x)) :
    ∃! ε, ε ∈ I ∧ P.HasMap (x + ε) := by
  have hf := Ideal.Quotient.eq_zero_iff_mem.mp
    ((aeval_algHom_apply (Ideal.Quotient.mkₐ R I) _ _).symm.trans hx.1)
  obtain ⟨⟨_, a, ha, -⟩, rfl⟩ := hx.2
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp_rw [← Ideal.Quotient.mkₐ_eq_mk R, aeval_algHom_apply, ← map_mul, ← map_one
    (Ideal.Quotient.mkₐ R I), Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
  obtain ⟨p₁, p₂, n, e⟩ := P.cond
  apply_fun aeval x at e
  simp only [map_add, map_mul, map_pow] at e
  obtain ⟨ε, hεI, b, hb⟩ : ∃ ε ∈ I, ∃ b, aeval x (derivative P.f) * b = 1 + ε := by
    refine ⟨_, ?_, (a ^ n * aeval x p₁), sub_eq_iff_eq_add'.mp rfl⟩
    convert_to (aeval x P.g * a) ^ n - 1 - aeval x P.f * (a ^ n * aeval x p₂) ∈ I
    · linear_combination a ^ n * e
    · exact sub_mem (Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ _) ha) (I.mul_mem_right _ hf)
  have : aeval x P.f ^ 2 = 0 := hI.le (Ideal.pow_mem_pow hf 2)
  have : aeval x P.f * ε = 0 := ((pow_two _).symm.trans hI).le (Ideal.mul_mem_mul hf hεI)
  refine ⟨aeval x P.f * -b, ⟨I.mul_mem_right _ hf, ?_, ?_⟩, ?_⟩
  · rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ (by grind)]; grind
  · rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩, ← Ideal.Quotient.mkₐ_eq_mk R,
      ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right _ hf), add_zero]
    exact hx.2
  · rintro ε' ⟨hε'I, hε', hε''⟩
    rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ (hI.le (Ideal.pow_mem_pow hε'I 2))] at hε'
    have : ε * ε' = 0 := ((pow_two _).symm.trans hI).le (Ideal.mul_mem_mul hεI hε'I)
    grind

/-- The algebra `R[X][Y] / (f, Y g - 1)` is formally étale over `R`, with the proof of Mathlib's `StandardEtalePair`, which does not use that `f` is monic. -/
instance : Algebra.FormallyEtale R P.Ring := by
  refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun S _ _ I hI ↦ ?_
  rw [← P.homEquiv.symm.bijective.of_comp_iff, ← P.homEquiv.bijective.of_comp_iff']
  suffices ∀ x, P.HasMap (Ideal.Quotient.mk I x) → ∃! a : { x : S // P.HasMap x }, a - x ∈ I by
    simpa [Function.bijective_iff_existsUnique, Ideal.Quotient.mk_surjective.forall,
      Subtype.ext_iff, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  intro x hx
  obtain ⟨ε, ⟨hεI, hε⟩, H⟩ := P.existsUnique_hasMap_of_hasMap_quotient_of_sq_eq_bot I hI _ hx
  exact ⟨⟨x + ε, hε⟩, by simpa, fun y hy ↦
    Subtype.ext (sub_eq_iff_eq_add'.mp (H _ ⟨hy, by simpa using y.2⟩))⟩

/-- The algebra `R[X][Y] / (f, Y g - 1)` is étale over `R`. -/
instance instEtale : Algebra.Etale R P.Ring where
  finitePresentation := .quotient (Submodule.fg_span (by simp))

/-- The algebra `R[X][Y] / (f, Y g - 1)` is flat over `R`, being étale (Step 1 of the proof of Proposition 13.3.4 of Volume 10, without [Mat, Theorem 22.5]). -/
theorem flat : Module.Flat R P.Ring :=
  inferInstance

/-- The inverse of `g(X)` in `R[X][Y] / (f, Y g - 1)`, the class of `Y`. -/
def invG : P.Ring := Ideal.Quotient.mk _ .X

lemma aeval_X_g_mul_invG : aeval P.X P.g * P.invG = 1 :=
  P.aeval_X_g_mul_mk_Y

/-- Every element of `R[X][Y] / (f, Y g - 1)` is `p(X) / g(X)^n` for a polynomial `p ∈ R[X]`. -/
theorem exists_eq_mul_pow (e : P.Ring) : ∃ (p : R[X]) (n : ℕ), e = aeval P.X p * P.invG ^ n := by
  let π : R[X][Y] →ₐ[R] P.Ring := Ideal.Quotient.mkₐ R _
  obtain ⟨q, rfl⟩ : ∃ q, π q = e := Ideal.Quotient.mkₐ_surjective R _ e
  have hg : aeval P.X P.g * P.invG = 1 := P.aeval_X_g_mul_invG
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨p₁, n₁, e₁⟩ := h₁
    obtain ⟨p₂, n₂, e₂⟩ := h₂
    refine ⟨p₁ * P.g ^ n₂ + p₂ * P.g ^ n₁, n₁ + n₂, ?_⟩
    have h₁ : (aeval P.X P.g * P.invG) ^ n₁ = 1 := by rw [hg, one_pow]
    have h₂ : (aeval P.X P.g * P.invG) ^ n₂ = 1 := by rw [hg, one_pow]
    rw [map_add, e₁, e₂, map_add, map_mul, map_mul, map_pow, map_pow]
    linear_combination (-(aeval P.X p₁ * P.invG ^ n₁)) * h₂ +
      (-(aeval P.X p₂ * P.invG ^ n₂)) * h₁
  | monomial i a =>
    refine ⟨a, i, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, P.aeval_X_eq]
    rfl

end EtalePair

end Singularity.Algebra
