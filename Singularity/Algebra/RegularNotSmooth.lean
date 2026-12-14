/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Example.ImperfectField
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# A regular curve that is not smooth

This file proves map node SG0000000C: smoothness is too strong a condition over an imperfect field. Let `p` be a prime and let `k = 𝔽_p(t)`. Let `k' = k[s] / (s^p - t)`. This is a field, because `t` is not a `p`-th power in `k`. The ring `A = k'[Y]` is a polynomial ring in one variable over a field. Thus `A` is a regular ring of dimension `1`, and `A` is of finite type over `k`. But `A` is not smooth over `k`.

The proof of the last claim uses the infinitesimal lifting property of a formally smooth algebra. Let `K` be a field of characteristic `p`, let `a` be an element of `K`, and let `f = X^p - a`. Let `B = K[X] / (f^2)` and let `I` be the ideal of `B` that `f` generates. Then `I^2 = 0` and `B / I` is `K[X] / (f)`. Suppose that `S` is a formally smooth `K`-algebra, and that `K[X] / (f)` is a retract of `S`. Then the map `K[X] / (f) → B / I` lifts to a `K`-algebra map `K[X] / (f) → B`. The image of the root is `X + c f` for some polynomial `c`. Its `p`-th power is `a` in `B`. In characteristic `p` this gives that `f^2` divides `f + c^p f^p`, thus `f^2` divides `f`. This is not possible, because `f` is not zero and not a unit. The ring `k'` is a retract of `A = k'[Y]` through the constants and the evaluation at `0`.

## Main results

* `Singularity.not_formallySmooth_of_retraction`: a `K`-algebra that has `K[X] / (X^p - a)` as a retract is not formally smooth.
* `Singularity.not_formallySmooth_polynomial_adjoinRoot`: the polynomial ring over `K[X] / (X^p - a)` is not formally smooth over `K`.
* `Singularity.irreducible_X_pow_sub_C_ratFunc`: the polynomial `X^p - t` over `𝔽_p(t)` is irreducible.
* `Singularity.exists_regular_not_smooth`: over `𝔽_p(t)` there is a regular ring of finite type of dimension `1` that is not smooth.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

namespace Singularity

open Polynomial

section Retraction

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K)

/-- Let `K` be a field of characteristic `p`, let `a` be an element of `K`, and let `f = X^p - a`. Let `S` be a `K`-algebra such that `K[X] / (f)` is a retract of `S`. Then `S` is not formally smooth over `K`. This form takes a polynomial `f` together with the equality `f = X^p - a`. -/
theorem not_formallySmooth_of_retraction_of_eq (f : K[X]) (hfX : f = X ^ p - C a)
    {S : Type*} [CommRing S] [Algebra K S] (i : AdjoinRoot f →ₐ[K] S) (r : S →ₐ[K] AdjoinRoot f)
    (hri : ∀ x, r (i x) = x) : ¬ Algebra.FormallySmooth K S := by
  intro hS
  have hp : p.Prime := Fact.out
  have hf0 : f ≠ 0 := by
    rw [hfX]
    exact X_pow_sub_C_ne_zero hp.pos a
  have hfu : ¬ IsUnit f := by
    intro h
    have h0 := natDegree_eq_zero_of_isUnit h
    rw [hfX, natDegree_X_pow_sub_C] at h0
    exact hp.ne_zero h0
  have hroot : AdjoinRoot.root f ^ p = AdjoinRoot.of f a := by
    have h : AdjoinRoot.mk f (X ^ p - C a) = 0 := AdjoinRoot.mk_eq_zero.mpr (by rw [hfX])
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    exact sub_eq_zero.mp h
  let I : Ideal (AdjoinRoot (f ^ 2)) := Ideal.span {AdjoinRoot.mk (f ^ 2) f}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, ← map_pow, AdjoinRoot.mk_self]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hx : f.eval₂ (Algebra.ofId K (AdjoinRoot (f ^ 2) ⧸ I) : K →+* AdjoinRoot (f ^ 2) ⧸ I)
      (Ideal.Quotient.mk I (AdjoinRoot.root (f ^ 2))) = 0 := by
    have h1 : f.eval₂ (Algebra.ofId K (AdjoinRoot (f ^ 2) ⧸ I) : K →+* AdjoinRoot (f ^ 2) ⧸ I)
        (Ideal.Quotient.mk I (AdjoinRoot.root (f ^ 2))) =
        aeval (Ideal.Quotient.mkₐ K I (AdjoinRoot.root (f ^ 2))) f := rfl
    rw [h1, aeval_algHom_apply, AdjoinRoot.aeval_eq, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective K S I hI
    ((AdjoinRoot.liftAlgHom f (Algebra.ofId K (AdjoinRoot (f ^ 2) ⧸ I)) _ hx).comp r)
  have h1 := AlgHom.congr_fun hψ (i (AdjoinRoot.root f))
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hri, AdjoinRoot.liftAlgHom_root,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨c', rfl⟩ := AdjoinRoot.mk_surjective c
  have hg : ψ (i (AdjoinRoot.root f)) = AdjoinRoot.mk (f ^ 2) (X + c' * f) := by
    rw [map_add, map_mul, AdjoinRoot.mk_X]
    linear_combination -hc
  have hpow : ψ (i (AdjoinRoot.root f)) ^ p = AdjoinRoot.mk (f ^ 2) (C a) := by
    rw [← map_pow, ← map_pow, hroot, ← AdjoinRoot.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_C]
  rw [hg, ← map_pow, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero, add_pow_char,
    add_sub_right_comm, ← hfX] at hpow
  have h2 : f ^ 2 ∣ (c' * f) ^ p := by
    rw [mul_pow]
    exact Dvd.dvd.mul_left (pow_dvd_pow f hp.two_le) _
  have h3 : f ^ 2 ∣ f ^ 1 := by
    rw [pow_one]
    exact (dvd_add_left h2).mp hpow
  have h4 := (pow_dvd_pow_iff hf0 hfu).mp h3
  omega

/-- Let `K` be a field of characteristic `p` and let `a` be an element of `K`. Let `S` be a `K`-algebra such that `K[X] / (X^p - a)` is a retract of `S`. Then `S` is not formally smooth over `K`. -/
theorem not_formallySmooth_of_retraction {S : Type*} [CommRing S] [Algebra K S]
    (i : AdjoinRoot (X ^ p - C a) →ₐ[K] S) (r : S →ₐ[K] AdjoinRoot (X ^ p - C a))
    (hri : ∀ x, r (i x) = x) : ¬ Algebra.FormallySmooth K S :=
  not_formallySmooth_of_retraction_of_eq p a _ rfl i r hri

/-- Let `K` be a field of characteristic `p` and let `a` be an element of `K`. Then the polynomial ring in one variable over `K[X] / (X^p - a)` is not formally smooth over `K`. The ring `K[X] / (X^p - a)` is a retract of it, through the constants and the evaluation at `0`. -/
theorem not_formallySmooth_polynomial_adjoinRoot :
    ¬ Algebra.FormallySmooth K (AdjoinRoot (X ^ p - C a))[X] :=
  not_formallySmooth_of_retraction p a (CAlgHom (R := K))
    ((aeval (0 : AdjoinRoot (X ^ p - C a))).restrictScalars K) (fun x => by simp)

end Retraction

/-- Let `p` be a prime. Then the polynomial `X^p - t` over `𝔽_p(t)` is irreducible, because `t` is not a `p`-th power. -/
theorem irreducible_X_pow_sub_C_ratFunc (p : ℕ) [Fact p.Prime] :
    Irreducible (X ^ p - C (RatFunc.X : RatFunc (ZMod p))) :=
  X_pow_sub_C_irreducible_of_prime Fact.out fun b => Example.X_ne_pow (Fact.out : p.Prime).two_le b

/-- The irreducibility of `X^p - t` over `𝔽_p(t)` as an instance. With it, `𝔽_p(t)[s] / (s^p - t)` is a field. -/
instance fact_irreducible_X_pow_sub_C_ratFunc (p : ℕ) [Fact p.Prime] :
    Fact (Irreducible (X ^ p - C (RatFunc.X : RatFunc (ZMod p)))) :=
  ⟨irreducible_X_pow_sub_C_ratFunc p⟩

/-- Map node SG0000000C. Let `p` be a prime and let `k = 𝔽_p(t)`. Then there is a `k`-algebra `A` of finite type such that `A` is a regular ring of dimension `1` and `A` is not smooth over `k`. The example is `A = k'[Y]` with the field `k' = k[s] / (s^p - t)`. -/
theorem exists_regular_not_smooth (p : ℕ) [Fact p.Prime] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (RatFunc (ZMod p)) A),
      Algebra.FiniteType (RatFunc (ZMod p)) A ∧ ringKrullDim A = 1 ∧ IsRegularRing A ∧
        ¬ Algebra.Smooth (RatFunc (ZMod p)) A := by
  refine ⟨(AdjoinRoot (X ^ p - C (RatFunc.X : RatFunc (ZMod p))))[X], inferInstance,
    inferInstance, ?_, ?_, inferInstance, ?_⟩
  · exact Algebra.FiniteType.trans (S := AdjoinRoot (X ^ p - C (RatFunc.X : RatFunc (ZMod p))))
      inferInstance inferInstance
  · rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  · intro h
    exact not_formallySmooth_polynomial_adjoinRoot p RatFunc.X h.formallySmooth

end Singularity
