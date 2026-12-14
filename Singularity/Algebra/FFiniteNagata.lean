/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FFiniteRegularLocus
import Singularity.Algebra.RegularUFD
import Singularity.Statements.Excellent

/-!
# F-finite Noetherian rings are Nagata rings

This file proves the part of Theorem 3.4.5 of Volume 10 of the handbook, the theorem of Kunz [Kunz76, Theorem 2.5], that the book uses besides J-2: finiteness of normalization. Let `A` be an F-finite Noetherian ring of characteristic `p`. Then `A` is a Nagata ring: for each domain `D` that is a quotient of `A`, and each finite extension `L` of the field of fractions of `D`, the integral closure of `D` in `L` is a finite `D`-module. This is the finiteness of normalization that Appendix A.1.7 draws from A.1.2 for rings and schemes of finite type over an F-finite ring.

## Main results

* `Singularity.Algebra.exists_frobenius_fixed`: for an F-finite domain `A` with field of fractions `K`, there are `D ≠ 0` in `A` and a map `β : K → K` with `β (z ^ p * y) = z * β y`, `β (A) ⊆ A` and `β D = D`.
* `Singularity.Algebra.exists_pow_mul_mem_of_isIntegral`: if `A_c` is regular, each element `x` of `K` integral over `A` has some `c ^ n` with `c ^ n x ∈ A`. `Singularity.Algebra.exists_pow_mul_adjoin_mem_of_isIntegral` gives one `c ^ t` with `c ^ t A[x] ⊆ A`.
* `Singularity.Algebra.finite_integralClosure_of_isFFinite`: an F-finite Noetherian domain is N-1, its integral closure in its field of fractions is finite.
* `Singularity.Algebra.isJapanese_of_isFFinite`: an F-finite Noetherian domain is Japanese (N-2).
* `Singularity.Algebra.isNagataRing_of_isFFinite`: an F-finite Noetherian ring of characteristic `p` is a Nagata ring.

## The proof

Let `A` be an F-finite Noetherian domain with field of fractions `K` and integral closure `A'`. By J-1 (`Singularity.Algebra.isJ1_of_isFFinite`) the regular locus of `A` is open. It contains the generic point, so it contains a basic open set `D(c)` with `c ≠ 0`. For each prime `P` with `c ∉ P` the ring `A_P` is regular, hence factorial, hence integrally closed. So each `x ∈ A'` lies in `A_P` for all such `P`, and some power of `c` multiplies `x` into `A`. Since `A[x]` is a finite `A`-module, one power `c ^ t` multiplies all of `A[x]` into `A`.

Next, `K` is a vector space over itself through the Frobenius, and there is a functional `α₀` with `α₀ (z ^ p * y) = z * α₀ y` and `α₀ 1 = 1`. Since `A` is finite over `A ^ p`, a common denominator `g ≠ 0` of the values of `α₀` on generators gives `α₁ = g α₀` with `α₁ (A) ⊆ A` and `α₁ 1 = g`. The map `β y = α₁ (g ^ (p - 2) * y)` then has `β (g ^ 2) = α₁ (g ^ p) = g α₁ 1 = g ^ 2`. Put `D = g ^ 2`. The iterates of `β` satisfy `β^[f] (z ^ (p ^ f) * y) = z * β^[f] y`.

For `x ∈ A'` with `c ^ t A[x] ⊆ A`, take `f = t` and `q = p ^ f ≥ t`. The element `(c x) ^ q D = c ^ (q - t) D (c ^ t x ^ q)` lies in `A`, so `β^[f]` of it lies in `A`, and it equals `c x β^[f] D = c x D`. So `c D A' ⊆ A`. Multiplication by `c D` embeds `A'` into `A` as an `A`-module, and `A` is Noetherian, so `A'` is finite.

For a finite extension `L` of `K`, scale a basis of `L` over `K` to elements integral over `A`, and let `B` be the `A`-algebra they generate. Then `B` is a finite `A`-algebra and a domain with field of fractions `L`, so it is F-finite and Noetherian, and by the first part its integral closure in `L` is finite over `B`. This is the integral closure of `A` in `L`, and it is finite over `A`. A quotient of an F-finite Noetherian ring is F-finite and Noetherian, so `A` is a Nagata ring.

## References

* [Kunz76] E. Kunz, On Noetherian rings of characteristic p, Amer. J. Math. 98 (1976).
* [Stacks] The Stacks project authors, *The Stacks project*.
-/

universe u

namespace Singularity.Algebra

open FrobeniusPushforward

open scoped Pointwise

section Frobenius

variable {A : Type u} [CommRing A] [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]
  {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]

/-- Let `A` be an F-finite domain of characteristic `p` with field of fractions `K`. There are `D ≠ 0` in `A` and a map `β : K → K`, linear over the Frobenius in the sense that `β (z ^ p * y) = z * β y`, that maps `A` into `A` and fixes `D`. The map `β` comes from a functional on `K` viewed as a vector space over itself through the Frobenius, scaled by a common denominator `g` of its values on generators of `A` over `A ^ p`, and `D = g ^ 2`. -/
theorem exists_frobenius_fixed (hA : IsFFinite A p) :
    ∃ (D : A) (β : K → K), D ≠ 0 ∧ (∀ z y, β (z ^ p * y) = z * β y) ∧
      (∀ a : A, ∃ b : A, β (algebraMap A K a) = algebraMap A K b) ∧
      β (algebraMap A K D) = algebraMap A K D := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective A K) p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- A functional `φ` on `F_* K` with `φ 1 = 1`.
  have h1 : (of K p 1 : FrobeniusPushforward K p) ≠ 0 := fun h =>
    one_ne_zero ((of K p).injective (h.trans (map_zero (of K p)).symm))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K h1
  set α₀ : K → K := fun y => φ (of K p y) with hα₀
  have hα₀mul (z y : K) : α₀ (z ^ p * y) = z * α₀ y := by
    simp only [hα₀]
    rw [← smul_of, map_smul, smul_eq_mul]
  have hα₀add (y y' : K) : α₀ (y + y') = α₀ y + α₀ y' := by
    simp only [hα₀, map_add]
  have hα₀zero : α₀ 0 = 0 := by simp only [hα₀, map_zero]
  -- Generators of `F_* A` over `A` and a common denominator `g` of their values.
  have : Module.Finite A (FrobeniusPushforward A p) := hA
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := FrobeniusPushforward A p)
  obtain ⟨g, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun i : Fin n => α₀ (algebraMap A K ((of A p).symm (s i))))
  have hint : ∀ w : FrobeniusPushforward A p,
      IsLocalization.IsInteger A ((g : A) • α₀ (algebraMap A K ((of A p).symm w))) := by
    intro w
    have hw : w ∈ Submodule.span A (Set.range s) := hs ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact hg i
    | zero =>
      rw [map_zero, map_zero, hα₀zero, smul_zero]
      exact IsLocalization.isInteger_zero
    | add w w' _ _ hw hw' =>
      rw [map_add, map_add, hα₀add, smul_add]
      exact IsLocalization.isInteger_add hw hw'
    | smul a w _ hw =>
      rw [symm_smul, map_mul, map_pow, hα₀mul, ← mul_smul_comm, ← Algebra.smul_def]
      exact IsLocalization.isInteger_smul hw
  have hg0 : (g : A) ≠ 0 := nonZeroDivisors.ne_zero g.2
  refine ⟨(g : A) ^ 2, fun y => algebraMap A K g * α₀ (algebraMap A K g ^ (p - 2) * y),
    pow_ne_zero 2 hg0, ?_, ?_, ?_⟩
  · intro z y
    simp only
    rw [show algebraMap A K g ^ (p - 2) * (z ^ p * y) =
      z ^ p * (algebraMap A K g ^ (p - 2) * y) by ring, hα₀mul]
    ring
  · intro a
    obtain ⟨b, hb⟩ := hint (of A p ((g : A) ^ (p - 2) * a))
    refine ⟨b, ?_⟩
    rw [hb, RingEquiv.symm_apply_apply, map_mul, map_pow, Algebra.smul_def]
  · have h1' : α₀ 1 = 1 := hφ
    simp only
    rw [map_pow, ← pow_add, Nat.sub_add_cancel hp2, ← mul_one (algebraMap A K g ^ p), hα₀mul, h1']
    ring

omit [Fact p.Prime] in
/-- The iterates of a map `β` with `β (z ^ p * y) = z * β y` satisfy `β^[f] (z ^ (p ^ f) * y) = z * β^[f] y`. -/
theorem iterate_frobenius_mul {β : K → K} (hβ : ∀ z y, β (z ^ p * y) = z * β y) (f : ℕ)
    (z y : K) : β^[f] (z ^ (p ^ f) * y) = z * β^[f] y := by
  induction f generalizing z y with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, pow_mul, hβ, ih]

omit [IsDomain A] [IsFractionRing A K] in
/-- The iterates of a map `β : K → K` that maps `A` into `A` map `A` into `A`. -/
theorem iterate_mem_range {β : K → K}
    (hβA : ∀ a : A, ∃ b : A, β (algebraMap A K a) = algebraMap A K b) (f : ℕ) (a : A) :
    ∃ b : A, β^[f] (algebraMap A K a) = algebraMap A K b := by
  induction f generalizing a with
  | zero => exact ⟨a, rfl⟩
  | succ f ih =>
    obtain ⟨b, hb⟩ := hβA a
    rw [Function.iterate_succ_apply, hb]
    exact ih b

end Frobenius

section Conductor

variable {A : Type u} [CommRing A] [IsDomain A] {K : Type u} [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- Let `c ∈ A` be such that `A_P` is regular for each prime `P` with `c ∉ P`. If `x ∈ K` is integral over `A`, then `c ^ n x ∈ A` for some `n`. Indeed `A_P` is a factorial domain, hence integrally closed, so `x ∈ A_P`: some `s ∉ P` has `s x ∈ A`. So the ideal of the `a` with `a x ∈ A` lies in no prime that avoids `c`, and `c` lies in its radical. -/
theorem exists_pow_mul_mem_of_isIntegral {c : A}
    (hc : ∀ (P : Ideal A) [P.IsPrime], c ∉ P → IsRegularLocalRing (Localization.AtPrime P))
    {x : K} (hx : IsIntegral A x) :
    ∃ n : ℕ, ∃ b : A, algebraMap A K b = algebraMap A K (c ^ n) * x := by
  let J : Ideal A := (LinearMap.range (Algebra.linearMap A K)).comap
    ((LinearMap.mulRight A x).comp (Algebra.linearMap A K))
  have hJ (a : A) : a ∈ J ↔ ∃ b : A, algebraMap A K b = algebraMap A K a * x := by
    simp [J]
  suffices hcJ : c ∈ J.radical by
    obtain ⟨n, hn⟩ := hcJ
    exact ⟨n, (hJ _).1 hn⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hJP, hP⟩
  by_contra hcP
  have := hc P hcP
  have := isDomain_of_isRegularLocalRing (Localization.AtPrime P)
  have := uniqueFactorizationMonoid_of_isRegularLocalRing (Localization.AtPrime P)
  have hle := Ideal.primeCompl_le_nonZeroDivisors P
  let : Algebra (Localization.AtPrime P) K :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ P.primeCompl (nonZeroDivisors A) hle
  have : IsScalarTower A (Localization.AtPrime P) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hle
  have : IsFractionRing (Localization.AtPrime P) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl _ _
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Localization.AtPrime P)).1
    hx.tower_top
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  dsimp only at hy
  refine s.2 (hJP ((hJ _).2 ⟨a, ?_⟩))
  rw [← hy, IsScalarTower.algebraMap_apply A (Localization.AtPrime P) K a,
    IsScalarTower.algebraMap_apply A (Localization.AtPrime P) K s, ← map_mul,
    IsLocalization.mk'_spec']

/-- Under the hypothesis of `exists_pow_mul_mem_of_isIntegral`, one power `c ^ t` multiplies all of `A[x]` into `A`, because `A[x]` is a finite `A`-module. -/
theorem exists_pow_mul_adjoin_mem_of_isIntegral {c : A}
    (hc : ∀ (P : Ideal A) [P.IsPrime], c ∉ P → IsRegularLocalRing (Localization.AtPrime P))
    {x : K} (hx : IsIntegral A x) :
    ∃ t : ℕ, ∀ y ∈ Algebra.adjoin A {x},
      ∃ b : A, algebraMap A K b = algebraMap A K (c ^ t) * y := by
  classical
  obtain ⟨S, hS⟩ := hx.fg_adjoin_singleton
  have hint (y : K) (hy : y ∈ Algebra.adjoin A {x}) : IsIntegral A y :=
    IsIntegral.of_mem_of_fg _ hx.fg_adjoin_singleton _ hy
  choose! n hn using fun y (hy : y ∈ Algebra.adjoin A {x}) =>
    exists_pow_mul_mem_of_isIntegral hc (hint y hy)
  refine ⟨S.sup n, fun y hy => ?_⟩
  rw [← Subalgebra.mem_toSubmodule, ← hS] at hy
  induction hy using Submodule.span_induction with
  | mem y hyS =>
    have hyA : y ∈ Algebra.adjoin A {x} := by
      rw [← Subalgebra.mem_toSubmodule, ← hS]
      exact Submodule.subset_span hyS
    obtain ⟨b, hb⟩ := hn y hyA
    refine ⟨c ^ (S.sup n - n y) * b, ?_⟩
    rw [map_mul, hb, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hyS)]
  | zero => exact ⟨0, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨b, hb⟩ := hy
    obtain ⟨b', hb'⟩ := hy'
    exact ⟨b + b', by rw [map_add, hb, hb', mul_add]⟩
  | smul a y _ hy =>
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, hb, Algebra.smul_def]; ring⟩

end Conductor

section Nagata

variable {A : Type u} [CommRing A] [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

/-- The regular locus of an F-finite Noetherian domain contains a basic open set `D(c)` with `c ≠ 0`: it is open (J-1), and it contains the generic point, whose local ring is a field. -/
theorem exists_ne_zero_isRegularLocalRing [IsNoetherianRing A] (hA : IsFFinite A p) :
    ∃ c : A, c ≠ 0 ∧
      ∀ (P : Ideal A) [P.IsPrime], c ∉ P → IsRegularLocalRing (Localization.AtPrime P) := by
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ regularLocus A := by
    rw [mem_regularLocus]
    have h : IsField (Localization.AtPrime (⊥ : Ideal A)) := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
        Ideal.map_bot]
    let := h.toField
    infer_instance
  obtain ⟨_, ⟨c, rfl⟩, hcbot, hcU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hbot
      (isJ1_of_isFFinite hA)
  refine ⟨c, fun h => ?_, fun P _ hcP =>
    hcU ((PrimeSpectrum.mem_basicOpen c ⟨P, ‹_›⟩).2 hcP)⟩
  exact (PrimeSpectrum.mem_basicOpen c _).1 hcbot (h ▸ Submodule.zero_mem _)

/-- **An F-finite Noetherian domain is N-1** (Theorem 3.4.5, finiteness of normalization). Let `A` be an F-finite Noetherian domain of characteristic `p` with field of fractions `K`. Then the integral closure of `A` in `K` is a finite `A`-module. With `c ≠ 0` such that `A_c` is regular and `β`, `D` from `exists_frobenius_fixed`, each `x` in the integral closure has `c D x ∈ A`: for `c ^ t A[x] ⊆ A` and `q = p ^ t`, the element `(c x) ^ q D` lies in `A`, and `β^[t]` maps it to `c x D`. -/
theorem finite_integralClosure_of_isFFinite [IsNoetherianRing A] {K : Type u} [Field K]
    [Algebra A K] [IsFractionRing A K] (hA : IsFFinite A p) :
    Module.Finite A (integralClosure A K) := by
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_isRegularLocalRing hA
  obtain ⟨D, β, hD0, hβ, hβA, hβD⟩ := exists_frobenius_fixed (K := K) hA
  have key (x : K) (hx : x ∈ integralClosure A K) :
      ∃ b : A, algebraMap A K b = algebraMap A K (c * D) * x := by
    obtain ⟨t, ht⟩ := exists_pow_mul_adjoin_mem_of_isIntegral hc hx
    have htq : t ≤ p ^ t := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    obtain ⟨b₀, hb₀⟩ := ht (x ^ p ^ t)
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton A x) _)
    obtain ⟨b, hb⟩ := iterate_mem_range hβA t (c ^ (p ^ t - t) * D * b₀)
    refine ⟨b, ?_⟩
    have hc' : algebraMap A K c ^ (p ^ t - t) * algebraMap A K c ^ t =
        algebraMap A K c ^ p ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htq]
    have h : algebraMap A K (c ^ (p ^ t - t) * D * b₀) =
        (algebraMap A K c * x) ^ p ^ t * algebraMap A K D := by
      rw [map_mul, map_mul, hb₀, map_pow, map_pow, mul_pow, ← hc']
      ring
    rw [← hb, h, iterate_frobenius_mul hβ, Function.iterate_fixed hβD, map_mul]
    ring
  have hcD : algebraMap A K (c * D) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (mul_ne_zero hc0 hD0)
  let R := LinearMap.range (Algebra.linearMap A K)
  let f : integralClosure A K →ₗ[A] R := LinearMap.codRestrict R
    ((LinearMap.mulLeft A (algebraMap A K (c * D))).comp (integralClosure A K).val.toLinearMap)
    (fun x => by
      obtain ⟨b, hb⟩ := key x x.2
      exact ⟨b, hb⟩)
  have hf : Function.Injective f := fun x y h => by
    have h' : algebraMap A K (c * D) * (x : K) = algebraMap A K (c * D) * y :=
      congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ hcD h')
  have := isNoetherian_of_injective f hf
  infer_instance

/-- **An F-finite Noetherian domain is Japanese (N-2)** (Theorem 3.4.5, finiteness of normalization). Let `A` be an F-finite Noetherian domain of characteristic `p` and `L` a finite extension of its field of fractions `K`. Then the integral closure of `A` in `L` is a finite `A`-module. Scale a basis of `L` over `K` by some `y ≠ 0` in `A` to elements integral over `A`, and let `B` be the `A`-algebra they generate. Then `B` is a finite `A`-algebra, so F-finite and Noetherian, and its field of fractions is `L`. The integral closure of `A` in `L` is that of `B`, which is finite over `B` (`finite_integralClosure_of_isFFinite`), hence over `A`. -/
theorem isJapanese_of_isFFinite [IsNoetherianRing A] (hA : IsFFinite A p) : IsJapanese A := by
  intro L _ _ _ _ _
  classical
  set K := FractionRing A
  let b := Module.finBasis K L
  have : Algebra.IsAlgebraic A L :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff A K L).2 (.of_finite K z)⟩
  obtain ⟨y, hy0, hyint⟩ := Algebra.IsAlgebraic.exists_integral_multiples A (Finset.univ.image b)
  let B : Subalgebra A L := Algebra.adjoin A (Set.range fun i => y • b i)
  have hBfg : B.toSubmodule.FG := fg_adjoin_of_finite (Set.finite_range _) (by
    rintro _ ⟨i, rfl⟩
    exact hyint _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  have : Module.Finite A B := Module.Finite.iff_fg.2 hBfg
  have : IsNoetherianRing B := isNoetherian_of_tower A inferInstance
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hAB : Function.Injective (algebraMap A B) := fun a a' h => hAL (congrArg Subtype.val h)
  have : CharP B p := charP_of_injective_algebraMap hAB p
  have hB : IsFFinite B p := hA.of_finite
  have : FaithfulSMul B L := ⟨fun h => Subtype.ext (by simpa using h 1)⟩
  have : IsFractionRing B L := by
    refine IsFractionRing.of_field B L fun z => ?_
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
      (fun i => b.repr z i)
    choose a ha using hd
    have hdy : algebraMap A L ((d : A) * y) ≠ 0 :=
      (map_ne_zero_iff _ hAL).2 (mul_ne_zero (nonZeroDivisors.ne_zero d.2) hy0)
    have hmem : algebraMap A L ((d : A) * y) * z ∈ B := by
      rw [← b.sum_repr z, Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      have hi : algebraMap A L ((d : A) * y) * (b.repr z i • b i) = a i • (y • b i) := by
        simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply A K L, ha i, map_mul]
        ring
      rw [hi]
      exact Subalgebra.smul_mem B
        (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => y • b i) i)) (a i)
    refine ⟨(⟨_, hmem⟩ : B), algebraMap A B ((d : A) * y), ?_⟩
    change z = algebraMap A L ((d : A) * y) * z / algebraMap A L ((d : A) * y)
    rw [mul_div_cancel_left₀ _ hdy]
  have hfin := finite_integralClosure_of_isFFinite (A := B) (K := L) hB
  obtain ⟨T, hT⟩ := (Module.Finite.iff_fg (N := (integralClosure B L).toSubmodule)).1 hfin
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := B)
  have hspan := Submodule.span_smul_of_span_eq_top hs (T : Set L)
  have hle : (integralClosure A L).toSubmodule ≤ Submodule.span A (Set.range s • (T : Set L)) := by
    intro x hx
    rw [hspan, Submodule.restrictScalars_mem, hT]
    exact (hx : IsIntegral A x).tower_top
  have : Module.Finite A (Submodule.span A (Set.range s • (T : Set L))) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span ((Set.finite_range s).smul T.finite_toSet))
  have := isNoetherian_of_le hle
  infer_instance

/-- **F-finite Noetherian rings are Nagata rings** (Theorem 3.4.5, the finiteness of normalization; [Kunz76, Theorem 2.5]). Let `A` be an F-finite Noetherian ring of characteristic `p`. Then `A` is a Nagata ring: each domain `D` that is a quotient of `A` is F-finite and Noetherian, hence Japanese by `isJapanese_of_isFFinite`. -/
theorem isNagataRing_of_isFFinite {A : Type u} [CommRing A] [IsNoetherianRing A] (p : ℕ)
    [Fact p.Prime] [CharP A p] (h : IsFFinite A p) : IsNagataRing A := by
  refine ⟨inferInstance, fun D _ _ _ hD => ?_⟩
  have : CharP D p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (algebraMap A D) p, CharP.cast_eq_zero, map_zero])
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hD
  exact isJapanese_of_isFFinite (h.of_surjective (algebraMap A D) hD)

end Nagata

end Singularity.Algebra
