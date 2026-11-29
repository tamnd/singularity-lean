/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Hypersurface
import Singularity.Algebra.RegularLocus
import Singularity.Example.ImperfectField
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The Jacobian criterion over `𝔽_p(t)`: the maximal ideal and the base change

This file proves the two remaining claims of Volume 1, Example 1.8.19 of the handbook. Let `K` be a field, let `P = K[x, y]` and let `f = y^2 - x^p + t` with `t ∈ K`. The derivation steps of the example are in `Singularity.Algebra.SamuelExamples`.

The first claim is that `n = (x^p - t, y)` is a maximal ideal of `P` that contains `f`, if `t` is not a `p`-th power in `K`. The proof follows the handbook. The map `P → K[x]` with `x ↦ x` and `y ↦ 0` is surjective, and `n` is the inverse image of `(x^p - t)`. The polynomial `x^p - t` is irreducible, so `(x^p - t)` is maximal in the principal ideal domain `K[x]`. For `K = F(t)`, the variable `t` is not a `p`-th power by `Singularity.Example.X_ne_pow`.

The second claim is that regularity is not stable under the base change to a field that contains `a` with `a^p = t`. Over such a field, `f = y^2 - (x - a)^p`, and `f` is in `m^2` for `m = (x - a, y)`, because `p ≥ 2`. The local ring `P_m` is regular, so `P_m/(f)` is not regular by Proposition 1.2.10 (`Singularity.Algebra.isRegularLocalRing_quotient_iff`). The ring `P_m/(f)` is isomorphic to the local ring of `P/(f)` at `m/(f)` (`Singularity.Algebra.localizationQuotientEquiv`), so this local ring is not regular. The handbook asks for an odd prime `p`, but the proof only needs `p ≥ 2`.

## Main results

* `Singularity.Algebra.isMaximal_span_aeval_X_zero_X_one`: if `q ∈ K[x]` is irreducible, then `(q(x), y)` is a maximal ideal of `K[x, y]`.
* `Singularity.Algebra.isMaximal_example_1_8_19`: if `t` is not a `p`-th power, then `n = (x^p - t, y)` is maximal.
* `Singularity.Algebra.mem_span_example_1_8_19`: the polynomial `f` is in `n`.
* `Singularity.Algebra.isMaximal_example_1_8_19_ratFunc`: the case `K = F(t)`.
* `Singularity.Algebra.not_isRegularLocalRing_quotient_localization_of_mem_sq` and `Singularity.Algebra.not_isRegularLocalRing_localization_quotient_of_mem_sq`: if `R` is a regular domain, `q` is a prime ideal and `0 ≠ F ∈ q^2`, then `R_q/(F)` and `(R/(F))_(q/(F))` are not regular.
* `Singularity.Algebra.not_isRegularLocalRing_quotient_example_1_8_19_baseChange` and `Singularity.Algebra.not_isRegularLocalRing_localization_example_1_8_19_baseChange`: in characteristic `p`, if `a^p = t`, then the local ring of `K[x, y]/(f)` at `(x - a, y)` is not regular.

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Cambridge University Press (1986).
-/

namespace Singularity.Algebra

open IsLocalRing Ideal MvPolynomial

section Maximal

variable {K : Type*} [Field K]

/-- Let `q ∈ K[x]` be irreducible. Then the ideal `(q(x), y)` of `K[x, y]` is maximal. -/
theorem isMaximal_span_aeval_X_zero_X_one {q : Polynomial K} (hq : Irreducible q) :
    (span {Polynomial.aeval (X 0) q, X 1} : Ideal (MvPolynomial (Fin 2) K)).IsMaximal := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K,
      ψ = MvPolynomial.aeval ![Polynomial.X, 0] := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K,
      ι = Polynomial.aeval (X 0) := ⟨_, rfl⟩
  rw [← hι]
  have hψ0 : ψ (X 0) = Polynomial.X := by simp [hψ]
  have hψ1 : ψ (X 1) = 0 := by simp [hψ]
  have hι0 : ι Polynomial.X = X 0 := by rw [hι, Polynomial.aeval_X]
  have hψι : ∀ g : Polynomial K, ψ (ι g) = g := by
    intro g
    rw [hι, ← Polynomial.aeval_algHom_apply, hψ0, Polynomial.aeval_X_left_apply]
  have hX1 : (X 1 : MvPolynomial (Fin 2) K) ∈ span {ι q, X 1} := Ideal.subset_span (by simp)
  have hmk : (Ideal.Quotient.mkₐ K (span {(X 1 : MvPolynomial (Fin 2) K)})).comp (ι.comp ψ) =
      Ideal.Quotient.mkₐ K (span {(X 1 : MvPolynomial (Fin 2) K)}) := by
    refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, hψ0, hι0]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, hψ1, map_zero, map_zero,
        Ideal.Quotient.mkₐ_eq_mk, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
  have hcomap : span {ι q, X 1} = Ideal.comap ψ (span {q}) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro g hg
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_comap, hψι]
        exact Ideal.mem_span_singleton_self q
      · rw [SetLike.mem_coe, Ideal.mem_comap, hψ1]
        exact zero_mem _
    · intro g hg
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hg
      obtain ⟨h, hh⟩ := hg
      have h1 : g - ι (ψ g) ∈ span {(X 1 : MvPolynomial (Fin 2) K)} := by
        rw [← Ideal.Quotient.eq]
        have := congrArg (fun φ => φ g) hmk
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
        exact this.symm
      have h2 : span {(X 1 : MvPolynomial (Fin 2) K)} ≤ span {ι q, X 1} :=
        (Ideal.span_singleton_le_iff_mem _).mpr hX1
      have h3 : ι (ψ g) ∈ span {ι q, X 1} := by
        rw [hh, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      have := add_mem (h2 h1) h3
      rwa [sub_add_cancel] at this
  have hsurj : Function.Surjective ψ := fun g => ⟨ι g, hψι g⟩
  have := PrincipalIdealRing.isMaximal_of_irreducible hq
  rw [hcomap]
  exact Ideal.comap_isMaximal_of_surjective ψ hsurj

/-- Volume 1, Example 1.8.19 of the handbook: let `p` be a prime and let `t ∈ K` have no `p`-th root in `K`. Then the ideal `n = (x^p - t, y)` of `K[x, y]` is maximal. -/
theorem isMaximal_example_1_8_19 {p : ℕ} (hp : p.Prime) {t : K} (ht : ∀ b : K, b ^ p ≠ t) :
    (span {X 0 ^ p - C t, X 1} : Ideal (MvPolynomial (Fin 2) K)).IsMaximal := by
  have h := isMaximal_span_aeval_X_zero_X_one (X_pow_sub_C_irreducible_of_prime hp ht)
  have e : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (Polynomial.X ^ p - Polynomial.C t) =
      X 0 ^ p - C t := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rwa [e] at h

/-- Volume 1, Example 1.8.19 of the handbook: the polynomial `f = y^2 - x^p + t` is in the ideal `n = (x^p - t, y)`. -/
theorem mem_span_example_1_8_19 (p : ℕ) (t : K) :
    (X 1 ^ 2 - X 0 ^ p + C t : MvPolynomial (Fin 2) K) ∈
      span {X 0 ^ p - C t, (X 1 : MvPolynomial (Fin 2) K)} := by
  rw [show (X 1 ^ 2 - X 0 ^ p + C t : MvPolynomial (Fin 2) K) = X 1 * X 1 - (X 0 ^ p - C t) by
    ring]
  exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) (Ideal.subset_span (by simp))

/-- Volume 1, Example 1.8.19 of the handbook, for `K = F(t)` with `F` a field: the ideal `n = (x^p - t, y)` of `K[x, y]` is maximal. The case `F = 𝔽_p` is the case of the handbook. -/
theorem isMaximal_example_1_8_19_ratFunc (F : Type*) [Field F] {p : ℕ} (hp : p.Prime) :
    (span {X 0 ^ p - C (RatFunc.X : RatFunc F), X 1} :
      Ideal (MvPolynomial (Fin 2) (RatFunc F))).IsMaximal :=
  isMaximal_example_1_8_19 hp (Singularity.Example.X_ne_pow hp.two_le)

/-- The ideal `(x - a, y)` of `K[x, y]` is maximal. -/
instance isMaximal_span_X_sub_C_X (a : K) :
    (span {X 0 - C a, X 1} : Ideal (MvPolynomial (Fin 2) K)).IsMaximal := by
  have h := isMaximal_span_aeval_X_zero_X_one (Polynomial.irreducible_X_sub_C a)
  have e : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (Polynomial.X - Polynomial.C a) =
      X 0 - C a := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rwa [e] at h

end Maximal

section General

variable {R : Type*} [CommRing R] [IsDomain R] [IsRegularRing R]

/-- Let `R` be a regular domain, let `q` be a prime ideal of `R` and let `F ∈ q^2` with `F ≠ 0`. Then `R_q/(F)` is not a regular local ring. This is a consequence of Volume 1, Proposition 1.2.10 of the handbook. -/
theorem not_isRegularLocalRing_quotient_localization_of_mem_sq (q : Ideal R) [q.IsPrime]
    {F : R} (hF2 : F ∈ q ^ 2) (hF0 : F ≠ 0) :
    ¬ IsRegularLocalRing
      (Localization.AtPrime q ⧸ span {algebraMap R (Localization.AtPrime q) F}) := by
  have hS2 : algebraMap R (Localization.AtPrime q) F ∈
      maximalIdeal (Localization.AtPrime q) ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hF2
  have hS1 : algebraMap R (Localization.AtPrime q) F ∈ maximalIdeal (Localization.AtPrime q) :=
    Ideal.pow_le_self two_ne_zero hS2
  have hS0 : algebraMap R (Localization.AtPrime q) F ≠ 0 := by
    intro h
    apply hF0
    exact IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors
      (h.trans (map_zero _).symm)
  intro hreg
  exact (isRegularLocalRing_quotient_iff (Localization.AtPrime q) hS1 hS0).2.mp hreg hS2

/-- Let `R` be a regular domain, let `q` be a prime ideal of `R` and let `F ∈ q^2` with `F ≠ 0`. Then the local ring of `R/(F)` at the prime `q/(F)` is not a regular local ring. -/
theorem not_isRegularLocalRing_localization_quotient_of_mem_sq (q : Ideal R) [q.IsPrime]
    {F : R} (hF2 : F ∈ q ^ 2) (hF0 : F ≠ 0) (n : Ideal (R ⧸ span {F})) [n.IsPrime]
    (hn : n = q.map (Ideal.Quotient.mk (span {F}))) :
    ¬ IsRegularLocalRing (Localization.AtPrime n) := by
  subst hn
  intro hreg
  have hle : span {F} ≤ q :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_le_self two_ne_zero hF2)
  have e : (span {F}).map (algebraMap R (Localization.AtPrime q)) =
      span {algebraMap R (Localization.AtPrime q) F} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact not_isRegularLocalRing_quotient_localization_of_mem_sq q hF2 hF0
    (IsRegularLocalRing.of_ringEquiv
      ((localizationQuotientEquiv (span {F}) q hle).trans (Ideal.quotEquivOfEq e)))

end General

section BaseChange

variable {K : Type*} [Field K]

/-- Volume 1, Example 1.8.19 of the handbook: for `p ≥ 2`, the polynomial `y^2 - (x - a)^p` is in `m^2`, where `m = (x - a, y)`. -/
theorem sq_sub_pow_mem_span_sq (a : K) {p : ℕ} (hp : 2 ≤ p) :
    (X 1 ^ 2 - (X 0 - C a) ^ p : MvPolynomial (Fin 2) K) ∈
      span {X 0 - C a, (X 1 : MvPolynomial (Fin 2) K)} ^ 2 :=
  sub_mem (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
    (Ideal.pow_le_pow_right hp (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) p))

/-- The polynomial `y^2 - (x - a)^p` is not zero, for `p ≠ 0`. -/
theorem sq_sub_pow_ne_zero (a : K) {p : ℕ} (hp : p ≠ 0) :
    (X 1 ^ 2 - (X 0 - C a) ^ p : MvPolynomial (Fin 2) K) ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.eval ![a, 1]) h
  simp [zero_pow hp] at h'

/-- Volume 1, Example 1.8.19 of the handbook: in characteristic `p`, if `a^p = t`, then `y^2 - x^p + t = y^2 - (x - a)^p`. -/
theorem sq_sub_pow_add_C_eq_of_pow_eq (p : ℕ) [Fact p.Prime] [CharP K p] {a t : K}
    (ha : a ^ p = t) :
    (X 1 ^ 2 - X 0 ^ p + C t : MvPolynomial (Fin 2) K) = X 1 ^ 2 - (X 0 - C a) ^ p := by
  rw [sub_pow_char, ← map_pow, ha]
  ring

/-- Volume 1, Example 1.8.19 of the handbook: let `p ≥ 2` and let `m = (x - a, y)`. Then `S/(f)` is not a regular local ring, where `S` is the local ring of `K[x, y]` at `m` and `f = y^2 - (x - a)^p`. -/
theorem not_isRegularLocalRing_quotient_sq_sub_pow (a : K) {p : ℕ} (hp : 2 ≤ p) :
    ¬ IsRegularLocalRing
      (Localization.AtPrime (span {X 0 - C a, X 1} : Ideal (MvPolynomial (Fin 2) K)) ⧸
        span {(algebraMap (MvPolynomial (Fin 2) K)
          (Localization.AtPrime (span {X 0 - C a, X 1} : Ideal (MvPolynomial (Fin 2) K)))
          (X 1 ^ 2 - (X 0 - C a) ^ p))}) :=
  not_isRegularLocalRing_quotient_localization_of_mem_sq _ (sq_sub_pow_mem_span_sq a hp)
    (sq_sub_pow_ne_zero a (by omega))

/-- Volume 1, Example 1.8.19 of the handbook: let `K` have characteristic `p`, let `a ∈ K` and let `t = a^p`. Let `S` be the local ring of `K[x, y]` at `m = (x - a, y)`, and let `f = y^2 - x^p + t`. Then `S/(f)` is not a regular local ring. -/
theorem not_isRegularLocalRing_quotient_example_1_8_19_baseChange (p : ℕ) [Fact p.Prime]
    [CharP K p] {a t : K} (ha : a ^ p = t) :
    ¬ IsRegularLocalRing
      (Localization.AtPrime (span {X 0 - C a, X 1} : Ideal (MvPolynomial (Fin 2) K)) ⧸
        span {(algebraMap (MvPolynomial (Fin 2) K)
          (Localization.AtPrime (span {X 0 - C a, X 1} : Ideal (MvPolynomial (Fin 2) K)))
          (X 1 ^ 2 - X 0 ^ p + C t))}) := by
  rw [sq_sub_pow_add_C_eq_of_pow_eq p ha]
  exact not_isRegularLocalRing_quotient_sq_sub_pow a (Fact.out : p.Prime).two_le

/-- Volume 1, Example 1.8.19 of the handbook: in characteristic `p`, if `a^p = t`, then the image of `m = (x - a, y)` in `K[x, y]/(f)` is a maximal ideal, for `f = y^2 - x^p + t`. -/
theorem isMaximal_map_example_1_8_19_baseChange (p : ℕ) [Fact p.Prime] [CharP K p] {a t : K}
    (ha : a ^ p = t) :
    ((span {X 0 - C a, X 1} : Ideal (MvPolynomial (Fin 2) K)).map
      (Ideal.Quotient.mk (span {X 1 ^ 2 - X 0 ^ p + C t}))).IsMaximal := by
  refine Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem, sq_sub_pow_add_C_eq_of_pow_eq p ha]
  exact Ideal.pow_le_self two_ne_zero (sq_sub_pow_mem_span_sq a (Fact.out : p.Prime).two_le)

/-- Volume 1, Example 1.8.19 of the handbook: let `K` have characteristic `p`, let `a ∈ K` and let `t = a^p`. Let `A = K[x, y]/(f)` with `f = y^2 - x^p + t`, and let `n` be the image of `m = (x - a, y)` in `A`. Then the local ring `A_n` is not a regular local ring. So `A ⊗_k K` is not regular at this point, for `k = 𝔽_p(t)` and `K = k(a)`. -/
theorem not_isRegularLocalRing_localization_example_1_8_19_baseChange (p : ℕ) [Fact p.Prime]
    [CharP K p] {a t : K} (ha : a ^ p = t)
    (n : Ideal (MvPolynomial (Fin 2) K ⧸ span {X 1 ^ 2 - X 0 ^ p + C t})) [n.IsPrime]
    (hn : n = (span {X 0 - C a, X 1} : Ideal (MvPolynomial (Fin 2) K)).map
      (Ideal.Quotient.mk (span {X 1 ^ 2 - X 0 ^ p + C t}))) :
    ¬ IsRegularLocalRing (Localization.AtPrime n) := by
  have e := sq_sub_pow_add_C_eq_of_pow_eq p ha
  have hF2 : (X 1 ^ 2 - X 0 ^ p + C t : MvPolynomial (Fin 2) K) ∈
      span {X 0 - C a, (X 1 : MvPolynomial (Fin 2) K)} ^ 2 := by
    rw [e]
    exact sq_sub_pow_mem_span_sq a (Fact.out : p.Prime).two_le
  have hF0 : (X 1 ^ 2 - X 0 ^ p + C t : MvPolynomial (Fin 2) K) ≠ 0 := by
    rw [e]
    exact sq_sub_pow_ne_zero a (Fact.out : p.Prime).ne_zero
  exact not_isRegularLocalRing_localization_quotient_of_mem_sq _ hF2 hF0 n hn

end BaseChange

end Singularity.Algebra
