/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.QuadraticTransform
import Singularity.Algebra.RegularOrderMul
import Singularity.Algebra.Regular
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Filtration

/-!
# The factorization theorem of Zariski and Abhyankar

This file is Target T8, box D2 of milestone S16 (#686). It is the Lean form of Volume 9, Lemma 12.5.3 and Theorem 12.5.4 of the handbook.

Let `A ⊆ T` be regular local rings of dimension 2 with the same fraction field `K`, and let `T` dominate `A`. Then `T` is reached from `A` by a finite sequence of quadratic transforms `A = A_0 ⊆ A_1 ⊆ ... ⊆ A_n = T`. Each `A_(i+1)` is the localization of the chart `A_i[𝔪_i/x]` at the prime `𝔫_T ∩ A_i[𝔪_i/x]`. This is [Abh56, Theorem 3] and [CP19, Proposition 4.2].

## Main results

* `uniqueFactorizationMonoid_of_ringKrullDim_eq_two`: a regular local ring of dimension 2 is a unique factorization domain.
* `surjective_of_maximalIdeal_le_radical`: let `A → T` be an injective local map of local domains of dimension 2, with `A` a unique factorization domain, and with each element of `T` a fraction of elements of `A`. If `𝔪_A T` has radical `𝔫_T`, then `A = T`.
* `exists_mul_eq_of_not_surjective`: in the same setting with `A` and `T` regular, let `𝔪_A = (x, y)`. If `A ≠ T`, then `y/x ∈ T` or `x/y ∈ T`. So `𝔪_A T` is principal, and `x` or `y` generates it.
* `IsQuadraticTransform`: Volume 5, Definition 1.1.2, for local subrings of a field `K`.
* `exists_isQuadraticTransform_of_ne`: Volume 9, Lemma 12.5.3. If `A ≠ T`, then a quadratic transform `B` of `A` is dominated by `T` and is a regular local ring of dimension 2.
* `exists_quadraticTransform_chain`: Volume 9, Theorem 12.5.4. `Relation.ReflTransGen IsQuadraticTransform A T`.
* `exists_regular_quadraticTransform_chain`: the same, with each ring of the chain dominated by `T` and a regular local ring of dimension 2.

## The choices

The proof is the proof of Abhyankar, in the form of [HS06, Theorem 14.5.2]. It does not use valuations, and it does not use the theorem of Zariski on quasi-finite algebras that the handbook proof of Lemma 12.5.3 uses. The steps are as follows.

1. The ring `A` is a unique factorization domain. A prime of height 1 is principal: modulo a generator `t` of `𝔪_A` that is not in the prime, the ring is a discrete valuation ring, and the lemma of Nakayama lifts a generator.
2. Write `f x = z x'` and `f y = z y'` in `T`, with `x'` and `y'` coprime. If `x'` or `y'` is a unit, then `y/x ∈ T` or `x/y ∈ T`. If `z` is a unit, then `𝔪_A T` has radical `𝔫_T`, and so `A = T`. If not, write `z = a/b`. The order of `a` in `A` is then larger than the order of `x b`, which is not possible. This uses that `x'` and `y'` form a regular sequence in `T`.
3. Let `y/x ∈ T`. Then the chart `A[𝔪_A/x]` is in `T`. Let `B` be its localization at `𝔫_T ∩ A[𝔪_A/x]`. By Volume 5, Proposition 1.1.3, `B` is a discrete valuation ring or a regular local ring of dimension 2. A discrete valuation ring is not dominated by a different local ring with the same fraction field, so `B` has dimension 2.
4. Let `𝔫_T = (u, w)`. Fix `b ∈ T` with `b, u b ∈ A`, and let `k` be the order of `b` in `T`. If `u ∉ A`, then `b ∈ 𝔪_A`, and so `b/x ∈ B` is a denominator for `u` over `B` of order at most `k - 1`. The same is true for `w`. The sum of the two orders goes down at each step. This sum is the natural number invariant of the induction. When `u, w ∈ A`, step 2 gives `A = T`.

The handbook proof of Theorem 12.5.4 uses a valuation `v` that dominates `T` and Volume 5, Theorem 1.2.6. This file does not use them. The induction on the orders of the denominators of `u` and `w` replaces them.

The definition `IsQuadraticTransform A B` asks for a prime `P` of the chart `A[𝔪_A/x]` with `x ∈ 𝔪_A \ 𝔪_A²`, and for `B = A[𝔪_A/x]_P` to dominate `A`. The theorem gives each step with `P = 𝔫_T ∩ A[𝔪_A/x]`, as in the statement above.

The chart `A[𝔪_A/x]` in `K` is `quadraticChartSubring`. The file transfers the results of `Singularity.Algebra.QuadraticTransform` from the abstract chart `blowupChart` to this subring with the ring isomorphism `chartEquiv`.

## References

* [Abh56] S. S. Abhyankar, *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956), 321 to 348, Theorem 3.
* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019), Proposition 4.2.
* [HS06] C. Huneke and I. Swanson, *Integral closure of ideals, rings, and modules*, Cambridge University Press (2006), Theorem 14.5.2.
* J. Lipman, *Rational singularities with applications to algebraic surfaces and unique factorization*, Publ. Math. IHES 36 (1969).
* The handbook, Volume 9, Lemma 12.5.3 and Theorem 12.5.4 (`content/09-open/12-the-patching-statement/05-dimension-two-in-full.md`), and Volume 5, Definition 1.1.2 and Proposition 1.1.3.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

open IsLocalRing Ideal

section Pair

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

omit [IsRegularLocalRing S] in
theorem span_range_fin_cons_eq_pair (x y : S) :
    span (Set.range (Fin.cons x (fun _ => y) : Fin (1 + 1) → S)) = span {x, y} := by
  rw [Fin.range_cons, Set.range_const]

theorem exists_span_pair_eq_maximalIdeal (hd : ringKrullDim S = 2) :
    ∃ x y : S, maximalIdeal S = span {x, y} := by
  obtain ⟨x, hx, hx2, -⟩ := exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes
    (R := S) (by rw [hd]; exact compareOfLessAndEq_eq_lt.mp rfl)
  obtain ⟨d, y, hdy, hg⟩ := exists_fin_cons_span_eq_maximalIdeal hx hx2
  have hd1 : d = 1 := by
    rw [hd] at hdy
    have : ((d + 1 : ℕ) : WithBot ℕ∞) = ((1 + 1 : ℕ) : WithBot ℕ∞) := by rw [← hdy]; rfl
    have := Nat.cast_injective this
    omega
  subst hd1
  refine ⟨x, y 0, ?_⟩
  rw [hg, ← span_range_fin_cons_eq_pair]
  congr 3
  funext i
  exact (Fin.fin_one_eq_zero i) ▸ rfl

end Pair

section UFD

theorem maximalIdeal_height_eq_two {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (hd : ringKrullDim S = 2) : (maximalIdeal S).height = 2 := by
  have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
  rw [hd, ← WithBot.coe_ofNat] at h
  exact WithBot.coe_injective h

variable {S : Type u} [CommRing S] [IsRegularLocalRing S]

theorem isPrincipal_of_height_eq_one [IsDomain S] (hd : ringKrullDim S = 2) (P : Ideal S)
    [hP : P.IsPrime] (hP1 : P.height = 1) : P.IsPrincipal := by
  obtain ⟨x, y, hxy⟩ := exists_span_pair_eq_maximalIdeal hd
  have hd' : ringKrullDim S = (1 + 1 : ℕ) := by rw [hd]; rfl
  have hg := hxy.trans (span_range_fin_cons_eq_pair x y).symm
  have hPm : ¬ maximalIdeal S ≤ P := by
    intro h
    have heq : P = maximalIdeal S := le_antisymm (le_maximalIdeal hP.ne_top) h
    have := maximalIdeal_height_eq_two hd
    rw [← heq, hP1] at this
    exact absurd this (by decide)
  obtain ⟨t, htm, ht2, htP⟩ : ∃ t ∈ maximalIdeal S, t ∉ maximalIdeal S ^ 2 ∧ t ∉ P := by
    by_cases hx : x ∈ P
    · by_cases hy : y ∈ P
      · exact absurd (hxy ▸ (span_le.mpr (by
          rintro z (rfl | rfl)
          · exact hx
          · exact hy))) hPm
      · exact ⟨y, mem_maximalIdeal_of_span_fin_cons hg 0, notMem_maximalIdeal_sq_of_span hd' hg 1,
          hy⟩
    · exact ⟨x, x_mem_maximalIdeal_of_span_fin_cons hg, x_notMem_maximalIdeal_sq_of_span hd' hg,
        hx⟩
  obtain ⟨hreg, hdim⟩ := quotient_span_singleton htm ht2
  have hdim1 : ringKrullDim (S ⧸ span {t}) = 1 := by
    rw [hd] at hdim
    obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (S ⧸ span {t})
    rw [hm] at hdim ⊢
    have : ((m + 1 : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdim
    have := Nat.cast_injective this
    rw [show m = 1 by omega]
    rfl
  have : IsDomain (S ⧸ span {t}) := isDomain_of_isRegularLocalRing _
  have hdvr := (isRegularLocalRing_iff_isDiscreteValuationRing hdim1).mp hreg
  obtain ⟨g, hg'⟩ := (IsPrincipalIdealRing.principal (P.map (Ideal.Quotient.mk (span {t})))).principal
  have hgmem : g ∈ P.map (Ideal.Quotient.mk (span {t})) := by
    rw [hg']; exact Submodule.mem_span_singleton_self g
  obtain ⟨p, hpP, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hgmem
  refine ⟨⟨p, le_antisymm ?_ ((span_singleton_le_iff_mem _).mpr hpP)⟩⟩
  have hfg : P.FG := IsNoetherian.noetherian P
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (I := span {t}) ?_ ?_
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (span_singleton_le_iff_mem _).mpr htm
  · intro q hq
    have hmq : Ideal.Quotient.mk (span {t}) q ∈ P.map (Ideal.Quotient.mk (span {t})) :=
      Ideal.mem_map_of_mem _ hq
    rw [hg', Submodule.mem_span_singleton] at hmq
    obtain ⟨r, hr⟩ := hmq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq, mem_span_singleton'] at hr
    obtain ⟨s, hs⟩ := hr
    have hsP : s ∈ P := by
      have : s * t ∈ P := by rw [hs]; exact P.sub_mem (P.mul_mem_left _ hpP) hq
      exact (hP.mem_or_mem this).resolve_right htP
    have : q = r * p + t * -s := by rw [mul_neg, mul_comm t s, hs]; ring
    rw [this]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_mul (mem_span_singleton_self t) (P.neg_mem hsP)

/-- A regular local ring of dimension 2 is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_of_ringKrullDim_eq_two [IsDomain S] (hd : ringKrullDim S = 2) :
    UniqueFactorizationMonoid S :=
  UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one.mpr
    fun P _ hP1 => isPrincipal_of_height_eq_one hd P hP1

end UFD

section Coprime

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- In a Noetherian local ring of dimension 2, the maximal ideal is not in the radical of a
principal ideal `(t)` with `t ∈ 𝔪`. This is the principal ideal theorem of Krull. -/
theorem not_maximalIdeal_le_radical_span_singleton (hd : ringKrullDim A = 2) {t : A}
    (ht : t ∈ maximalIdeal A) : ¬ maximalIdeal A ≤ (span {t}).radical := by
  intro h
  have hmin : maximalIdeal A ∈ (span {t}).minimalPrimes := by
    refine ⟨⟨inferInstance, (span_singleton_le_iff_mem _).mpr ht⟩, fun q hq _ => ?_⟩
    exact h.trans (hq.1.radical_le_iff.mpr hq.2)
  have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (span {t}) _ hmin
  rw [maximalIdeal_height_eq_two hd] at h1
  exact absurd h1 (by decide)

variable [IsDomain A] [UniqueFactorizationMonoid A]

/-- In a local unique factorization domain of dimension 2, two coprime elements `a, b` with
`b ∈ 𝔪 \ {0}` generate an ideal with radical `𝔪`. -/
theorem maximalIdeal_le_radical_span_pair (hd : ringKrullDim A = 2) {a b : A}
    (hab : IsRelPrime a b) (hb0 : b ≠ 0) : maximalIdeal A ≤ (span {a, b}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hle, hP⟩ => ?_
  by_contra hmP
  have hlt : P < maximalIdeal A :=
    lt_of_le_of_ne (le_maximalIdeal hP.ne_top) (fun h => hmP (h ▸ le_rfl))
  have hbP : b ∈ P := hle (subset_span (Set.mem_insert_of_mem _ rfl))
  have haP : a ∈ P := hle (subset_span (Set.mem_insert _ _))
  have hP0 : P ≠ ⊥ := fun h => hb0 (by rw [h] at hbP; simpa using hbP)
  obtain ⟨π, hπP, hπ⟩ := hP.exists_mem_prime_of_ne_bot hP0
  have : (span {π}).IsPrime := (span_singleton_prime hπ.ne_zero).mpr hπ
  have heq : span {π} = P := by
    by_contra hne
    have h1 : span {π} < P := lt_of_le_of_ne ((span_singleton_le_iff_mem _).mpr hπP) hne
    have h0 : (⊥ : Ideal A) < span {π} :=
      bot_lt_iff_ne_bot.mpr (by rw [Ne, span_singleton_eq_bot]; exact hπ.ne_zero)
    have e1 := height_add_one_le_of_lt_of_isPrime h0
    have e2 := height_add_one_le_of_lt_of_isPrime h1
    have e3 := height_add_one_le_of_lt_of_isPrime hlt
    rw [maximalIdeal_height_eq_two hd] at e3
    have : (3 : ℕ∞) ≤ 2 :=
      calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
        _ ≤ (⊥ : Ideal A).height + 1 + 1 + 1 := by gcongr; exact zero_le
        _ ≤ 2 := (add_le_add (add_le_add e1 le_rfl |>.trans e2) le_rfl).trans e3
    exact absurd this (by decide)
  have hπa : π ∣ a := mem_span_singleton.mp (heq ▸ haP)
  have hπb : π ∣ b := mem_span_singleton.mp (heq ▸ hbP)
  exact hπ.not_isUnit (hab hπa hπb)

end Coprime

section Birational

variable {A T : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
  [UniqueFactorizationMonoid A] [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [IsDomain T]

/-- **The key lemma.** Let `A → T` be an injective local map of local domains of dimension 2,
with `A` a unique factorization domain and `T` Noetherian. Assume that each element of `T` is a
fraction of elements of `A`, and that `𝔪_A T` has radical `𝔫`. Then `A → T` is surjective. -/
theorem surjective_of_maximalIdeal_le_radical (hA : ringKrullDim A = 2) (hT : ringKrullDim T = 2)
    (f : A →+* T) [IsLocalHom f] (hf : Function.Injective f)
    (hbir : ∀ ξ : T, ∃ a b : A, b ≠ 0 ∧ f b * ξ = f a)
    (hrad : maximalIdeal T ≤ ((maximalIdeal A).map f).radical) : Function.Surjective f := by
  intro ξ
  obtain ⟨a0, b0, hb0, h0⟩ := hbir ξ
  obtain ⟨a, b, c, hab, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a0 b0 hb0
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hb0
  have hb0' : b ≠ 0 := right_ne_zero_of_mul hb0
  have hfc : f c ≠ 0 := fun h => hc0 (hf (h.trans (map_zero f).symm))
  have h1 : f b * ξ = f a := by
    apply mul_left_cancel₀ hfc
    rw [map_mul, map_mul] at h0
    rw [← h0]
    ring
  by_cases hbu : IsUnit b
  · refine ⟨a * ↑hbu.unit⁻¹, ?_⟩
    rw [map_mul, ← h1, mul_comm (f b), mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one,
      mul_one]
  · exfalso
    have hbm : b ∈ maximalIdeal A := (mem_maximalIdeal b).mpr hbu
    have hfbm : f b ∈ maximalIdeal T :=
      (mem_maximalIdeal _).mpr fun h => hbu (isUnit_of_map_unit f b h)
    apply not_maximalIdeal_le_radical_span_singleton hT hfbm
    refine hrad.trans (radical_le_radical_iff.mpr ?_)
    refine (map_mono (maximalIdeal_le_radical_span_pair hA hab hb0')).trans ?_
    refine (map_radical_le f).trans (radical_mono ?_)
    rw [map_span, Set.image_pair, span_le]
    rintro z (rfl | rfl)
    · exact mem_span_singleton.mpr ⟨ξ, by rw [← h1, mul_comm]⟩
    · exact mem_span_singleton_self _

end Birational

section Forms

open Finset

variable {T : Type u} [CommRing T]

/-- Multiplication by `x` of a form of degree `k` in `x, y`. -/
theorem exists_sum_antidiagonal_mul_left {x y a : T} {k : ℕ} (c : ℕ × ℕ → T)
    (ha : a = ∑ p ∈ antidiagonal k, c p * (x ^ p.1 * y ^ p.2)) :
    ∃ c' : ℕ × ℕ → T, x * a = ∑ p ∈ antidiagonal (k + 1), c' p * (x ^ p.1 * y ^ p.2) := by
  refine ⟨fun p => if p.1 = 0 then 0 else c (p.1 - 1, p.2), ?_⟩
  rw [Nat.sum_antidiagonal_succ, ha, mul_sum]
  dsimp only
  rw [ite_eq_left rfl, zero_mul, zero_add]
  refine sum_congr rfl fun p _ => ?_
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  ring

/-- Multiplication by `y` of a form of degree `k` in `x, y`. -/
theorem exists_sum_antidiagonal_mul_right {x y a : T} {k : ℕ} (c : ℕ × ℕ → T)
    (ha : a = ∑ p ∈ antidiagonal k, c p * (x ^ p.1 * y ^ p.2)) :
    ∃ c' : ℕ × ℕ → T, y * a = ∑ p ∈ antidiagonal (k + 1), c' p * (x ^ p.1 * y ^ p.2) := by
  refine ⟨fun p => if p.2 = 0 then 0 else c (p.1, p.2 - 1), ?_⟩
  rw [Nat.sum_antidiagonal_succ', ha, mul_sum]
  dsimp only
  rw [ite_eq_left rfl, zero_mul, zero_add]
  refine sum_congr rfl fun p _ => ?_
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  ring

/-- An element of `(x, y)^k` is a form of degree `k` in `x, y`. -/
theorem exists_sum_antidiagonal_of_mem_pow {x y a : T} {k : ℕ} (ha : a ∈ span {x, y} ^ k) :
    ∃ c : ℕ × ℕ → T, a = ∑ p ∈ antidiagonal k, c p * (x ^ p.1 * y ^ p.2) := by
  induction k generalizing a with
  | zero => exact ⟨fun _ => a, by simp⟩
  | succ k ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb d hd => ?_) (fun a a' ha ha' => ?_)
    · obtain ⟨c, hc⟩ := ih hb
      obtain ⟨r, s, rfl⟩ := mem_span_pair.mp hd
      obtain ⟨c1, h1⟩ := exists_sum_antidiagonal_mul_left c hc
      obtain ⟨c2, h2⟩ := exists_sum_antidiagonal_mul_right c hc
      refine ⟨fun p => r * c1 p + s * c2 p, ?_⟩
      have : b * (r * x + s * y) = r * (x * b) + s * (y * b) := by ring
      rw [this, h1, h2, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      ring
    · obtain ⟨c, rfl⟩ := ha
      obtain ⟨c', rfl⟩ := ha'
      exact ⟨fun p => c p + c' p, by rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring⟩

/-- A form of degree `k` with coefficients in an ideal `I` is in `I (x, y)^k`. -/
theorem sum_antidiagonal_mem_mul_pow {x y : T} {I : Ideal T} {k : ℕ} {c : ℕ × ℕ → T}
    (hc : ∀ p ∈ antidiagonal k, c p ∈ I) :
    ∑ p ∈ antidiagonal k, c p * (x ^ p.1 * y ^ p.2) ∈ I * span {x, y} ^ k := by
  refine Ideal.sum_mem _ fun p hp => ?_
  have hpk : p.1 + p.2 = k := mem_antidiagonal.mp hp
  have hx : x ^ p.1 ∈ span {x, y} ^ p.1 :=
    Ideal.pow_mem_pow (subset_span (Set.mem_insert x {y})) p.1
  have hy : y ^ p.2 ∈ span {x, y} ^ p.2 :=
    Ideal.pow_mem_pow (subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))) p.2
  have hxy : x ^ p.1 * y ^ p.2 ∈ span {x, y} ^ k := by
    rw [← hpk, pow_add]
    exact Ideal.mul_mem_mul hx hy
  exact Ideal.mul_mem_mul (hc p hp) hxy

variable [IsDomain T] [DecompositionMonoid T]

/-- **Coprime elements form a regular sequence.** Let `x, y` be coprime, with `x ≠ 0`. If a form
of degree `k` in `x, y` vanishes, then its coefficients are in `(x, y)`. -/
theorem mem_span_pair_of_sum_antidiagonal_eq_zero {x y : T} (hxy : IsRelPrime x y) (hx : x ≠ 0) :
    ∀ (k : ℕ) (g : ℕ × ℕ → T), ∑ p ∈ antidiagonal k, g p * (x ^ p.1 * y ^ p.2) = 0 →
      ∀ p ∈ antidiagonal k, g p ∈ span {x, y} := by
  intro k
  induction k with
  | zero =>
    intro g hg p hp
    rw [Nat.antidiagonal_zero, sum_singleton] at hg
    simp only [pow_zero, mul_one] at hg
    rw [Nat.antidiagonal_zero, mem_singleton] at hp
    rw [hp, hg]
    exact zero_mem _
  | succ k ih =>
    intro g hg p hp
    rw [Nat.sum_antidiagonal_succ] at hg
    simp only [pow_zero, one_mul] at hg
    have hS : ∑ q ∈ antidiagonal k, g (q.1 + 1, q.2) * (x ^ (q.1 + 1) * y ^ q.2) =
        x * ∑ q ∈ antidiagonal k, g (q.1 + 1, q.2) * (x ^ q.1 * y ^ q.2) := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [hS] at hg
    have hdvd : x ∣ g (0, k + 1) * y ^ (k + 1) :=
      ⟨-∑ q ∈ antidiagonal k, g (q.1 + 1, q.2) * (x ^ q.1 * y ^ q.2), by
        linear_combination hg⟩
    obtain ⟨h, hh⟩ := (hxy.pow_right (n := k + 1)).dvd_of_dvd_mul_right hdvd
    set g' : ℕ × ℕ → T := fun q => g (q.1 + 1, q.2) + if q.1 = 0 then h * y else 0
    have hg' : ∑ q ∈ antidiagonal k, g' q * (x ^ q.1 * y ^ q.2) = 0 := by
      apply mul_left_cancel₀ hx
      rw [mul_zero, ← hg, hh]
      simp only [g', add_mul, sum_add_distrib, mul_add, ite_mul, zero_mul]
      rw [sum_ite, sum_const_zero, add_zero]
      have : filter (fun q : ℕ × ℕ => q.1 = 0) (antidiagonal k) = {(0, k)} := by
        ext q
        simp only [mem_filter, mem_antidiagonal, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          ext <;> simp_all
        · rintro rfl
          simp
      rw [this, sum_singleton]
      ring
    have key := ih g' hg'
    rcases p with ⟨i, j⟩
    rcases i with _ | i
    · have hj : j = k + 1 := by simpa using mem_antidiagonal.mp hp
      subst hj
      rw [hh]
      exact mul_mem_right _ _ (subset_span (Set.mem_insert _ _))
    · have hq : (i, j) ∈ antidiagonal k := by
        rw [mem_antidiagonal] at hp ⊢
        simp only at hp ⊢
        omega
      have h1 := key _ hq
      have h2 : g (i + 1, j) = g' (i, j) - if i = 0 then h * y else 0 := by
        simp only [g']; ring
      rw [h2]
      refine sub_mem h1 ?_
      split_ifs
      · exact mul_mem_left _ _ (subset_span (Set.mem_insert_of_mem _ rfl))
      · exact zero_mem _

end Forms

section Order

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- A nonzero element of a Noetherian local ring has an order: it is in `𝔪^p` and not in
`𝔪^(p+1)` for some `p`. This is the intersection theorem of Krull. -/
theorem exists_mem_pow_notMem_pow_succ {b : A} (hb : b ≠ 0) :
    ∃ p : ℕ, b ∈ maximalIdeal A ^ p ∧ b ∉ maximalIdeal A ^ (p + 1) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ p : ℕ, b ∈ maximalIdeal A ^ p := by
    intro p
    induction p with
    | zero => simp
    | succ p ih => exact hcon p ih
  apply hb
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    (maximalIdeal.isMaximal A).ne_top, Ideal.mem_iInf]
  exact hall

end Order

section Principal

open Finset

variable {A T : Type u} [CommRing A] [IsLocalRing A] [CommRing T] [IsLocalRing T] [IsDomain T]

omit [IsLocalRing A] [IsLocalRing T] [IsDomain T] in
theorem map_sum_antidiagonal (f : A →+* T) {x y : A} {z x' y' : T} (hx : z * x' = f x)
    (hy : z * y' = f y) (k : ℕ) (c : ℕ × ℕ → A) :
    f (∑ p ∈ antidiagonal k, c p * (x ^ p.1 * y ^ p.2)) =
      z ^ k * ∑ p ∈ antidiagonal k, f (c p) * (x' ^ p.1 * y' ^ p.2) := by
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, map_mul, map_mul, map_pow, map_pow, ← hx, ← hy, mul_pow, mul_pow,
    pow_add]
  ring

/-- **The order argument.** Let `A → T` be a local map, with `𝔪_A = (x, y)` and
`x = z x'`, `y = z y'` in `T`, where `x', y' ∈ 𝔫` are coprime. Let `a ∈ 𝔪_A^k \ 𝔪_A^(k+1)` and
`b ∈ 𝔪_A^k`. Then `a` is not `b s` with `s ∈ 𝔫`. -/
theorem false_of_eq_mul_of_mem_pow [DecompositionMonoid T] (f : A →+* T) [IsLocalHom f] {x y : A}
    (hxy : maximalIdeal A = span {x, y}) {z x' y' : T} (hz : z ≠ 0) (hx : z * x' = f x)
    (hy : z * y' = f y) (hrel : IsRelPrime x' y') (hx0 : x' ≠ 0) (hxm : x' ∈ maximalIdeal T)
    (hym : y' ∈ maximalIdeal T) {a b : A} {k : ℕ} (ha : a ∈ maximalIdeal A ^ k)
    (ha' : a ∉ maximalIdeal A ^ (k + 1)) (hb : b ∈ maximalIdeal A ^ k) {s : T}
    (hs : s ∈ maximalIdeal T) (hab : f a = f b * s) : False := by
  rw [hxy] at ha hb
  obtain ⟨c, rfl⟩ := exists_sum_antidiagonal_of_mem_pow ha
  obtain ⟨d, rfl⟩ := exists_sum_antidiagonal_of_mem_pow hb
  obtain ⟨p, hp, hcp⟩ : ∃ p ∈ antidiagonal k, c p ∉ maximalIdeal A := by
    by_contra hcon
    push Not at hcon
    have := sum_antidiagonal_mem_mul_pow (x := x) (y := y) hcon
    rw [hxy, ← pow_succ'] at this
    exact ha' (hxy ▸ this)
  rw [map_sum_antidiagonal f hx hy, map_sum_antidiagonal f hx hy, mul_assoc, sum_mul] at hab
  have hsum : ∑ q ∈ antidiagonal k, (f (c q) - f (d q) * s) * (x' ^ q.1 * y' ^ q.2) = 0 := by
    have := mul_left_cancel₀ (pow_ne_zero k hz) hab
    simp only [sub_mul, sum_sub_distrib, this]
    rw [sub_eq_zero]
    exact sum_congr rfl fun q _ => by ring
  have hmem := mem_span_pair_of_sum_antidiagonal_eq_zero hrel hx0 k _ hsum p hp
  have hle : span {x', y'} ≤ maximalIdeal T := by
    rw [span_le]
    rintro w (rfl | rfl)
    · exact hxm
    · exact hym
  have hfc : f (c p) ∈ maximalIdeal T := by
    have := add_mem (hle hmem) (mul_mem_left _ (f (d p)) hs)
    rwa [sub_add_cancel] at this
  exact hcp ((mem_maximalIdeal _).mpr fun h =>
    (mem_maximalIdeal _).mp hfc (h.map f))

variable [IsRegularLocalRing A] [IsRegularLocalRing T]

/-- **The principal lemma.** Let `A → T` be an injective local map of regular local rings of
dimension 2, with each element of `T` a fraction of elements of `A`. Let `𝔪_A = (x, y)`. If
`A → T` is not surjective, then `y/x ∈ T` or `x/y ∈ T`. -/
theorem exists_mul_eq_of_not_surjective (hA : ringKrullDim A = 2) (hT : ringKrullDim T = 2)
    (f : A →+* T) [IsLocalHom f] (hf : Function.Injective f)
    (hbir : ∀ ξ : T, ∃ a b : A, b ≠ 0 ∧ f b * ξ = f a) (hns : ¬ Function.Surjective f) {x y : A}
    (hxy : maximalIdeal A = span {x, y}) : (∃ t, f x * t = f y) ∨ (∃ t, f y * t = f x) := by
  have : IsDomain A := isDomain_of_isRegularLocalRing A
  have : UniqueFactorizationMonoid A := uniqueFactorizationMonoid_of_ringKrullDim_eq_two hA
  have : UniqueFactorizationMonoid T := uniqueFactorizationMonoid_of_ringKrullDim_eq_two hT
  have hd' : ringKrullDim A = (1 + 1 : ℕ) := by rw [hA]; rfl
  have hg := hxy.trans (span_range_fin_cons_eq_pair x y).symm
  have hx2 : x ∉ maximalIdeal A ^ 2 := x_notMem_maximalIdeal_sq_of_span hd' hg
  have hxm : x ∈ maximalIdeal A := x_mem_maximalIdeal_of_span_fin_cons hg
  have hy0 : y ≠ 0 := by
    intro h
    exact notMem_maximalIdeal_sq_of_span hd' hg 1 (by simp [h])
  have hfx0 : f x ≠ 0 := fun h => x_ne_zero_of_span hd' hg (hf (h.trans (map_zero f).symm))
  have hfy0 : f y ≠ 0 := fun h => hy0 (hf (h.trans (map_zero f).symm))
  obtain ⟨x', y', z, hrel, hx, hy⟩ := UniqueFactorizationMonoid.exists_reduced_factors (f x) hfx0 (f y)
  by_cases hxu : IsUnit x'
  · left
    refine ⟨y' * ↑hxu.unit⁻¹, ?_⟩
    rw [← hx, ← hy, mul_comm y', ← mul_assoc, mul_assoc z, IsUnit.mul_val_inv, mul_one]
  by_cases hyu : IsUnit y'
  · right
    refine ⟨x' * ↑hyu.unit⁻¹, ?_⟩
    rw [← hx, ← hy, mul_comm x', ← mul_assoc, mul_assoc z, IsUnit.mul_val_inv, mul_one]
  exfalso
  have hz0 : z ≠ 0 := left_ne_zero_of_mul (hx.symm ▸ hfx0)
  have hx0 : x' ≠ 0 := right_ne_zero_of_mul (hx.symm ▸ hfx0)
  have hy0' : y' ≠ 0 := right_ne_zero_of_mul (hy.symm ▸ hfy0)
  have hx'm : x' ∈ maximalIdeal T := (mem_maximalIdeal _).mpr hxu
  have hy'm : y' ∈ maximalIdeal T := (mem_maximalIdeal _).mpr hyu
  by_cases hzu : IsUnit z
  · apply hns
    refine surjective_of_maximalIdeal_le_radical hA hT f hf hbir
      ((maximalIdeal_le_radical_span_pair hT hrel hy0').trans (radical_mono ?_))
    rw [hxy, map_span, Set.image_pair, span_le]
    rintro w (rfl | rfl)
    · refine mem_span_pair.mpr ⟨↑hzu.unit⁻¹, 0, ?_⟩
      rw [zero_mul, add_zero, ← hx, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    · refine mem_span_pair.mpr ⟨0, ↑hzu.unit⁻¹, ?_⟩
      rw [zero_mul, zero_add, ← hy, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  have hzm : z ∈ maximalIdeal T := (mem_maximalIdeal _).mpr hzu
  obtain ⟨a, b, hb0, hab⟩ := hbir z
  obtain ⟨p, hbp, hbp'⟩ := exists_mem_pow_notMem_pow_succ hb0
  have hap : ∀ k ≤ p + 1, a ∈ maximalIdeal A ^ k := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      by_contra ha'
      exact false_of_eq_mul_of_mem_pow f hxy hz0 hx hy hrel hx0 hx'm hy'm (ih (by omega)) ha'
        (Ideal.pow_le_pow_right (by omega) hbp) hzm hab.symm
  have hxb : x * b ∈ maximalIdeal A ^ (p + 1) := by
    rw [pow_succ']
    exact mul_mem_mul hxm hbp
  have hxb' : x * b ∉ maximalIdeal A ^ (p + 1 + 1) := by
    have := mul_notMem_maximalIdeal_pow_succ (p := 1) (q := p) (by rwa [pow_one]) hx2 hbp'
    rwa [show 1 + p + 1 = p + 1 + 1 by omega] at this
  refine false_of_eq_mul_of_mem_pow f hxy hz0 hx hy hrel hx0 hx'm hy'm hxb hxb' (hap _ le_rfl)
    hx'm ?_
  rw [map_mul, ← hab, ← hx]
  ring

end Principal

section Field

variable {K : Type u} [Field K]

open LocalSubring

/-- **The chart `A[𝔪_A/x]`** inside `K`. It is the subring of `K` that `A` and the fractions
`a/x` with `a ∈ 𝔪_A` generate. -/
def quadraticChartSubring (A : LocalSubring K) (x : A.toSubring) : Subring K :=
  (Algebra.adjoin A.toSubring ((fun a : A.toSubring => (a : K) / x) ''
    (maximalIdeal A.toSubring : Set A.toSubring))).toSubring

theorem div_mem_quadraticChartSubring {A : LocalSubring K} (x : A.toSubring) {a : A.toSubring}
    (ha : a ∈ maximalIdeal A.toSubring) : (a : K) / x ∈ quadraticChartSubring A x :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem le_quadraticChartSubring (A : LocalSubring K) (x : A.toSubring) :
    A.toSubring ≤ quadraticChartSubring A x :=
  fun a ha => Subalgebra.algebraMap_mem _ (⟨a, ha⟩ : A.toSubring)

/-- **A quadratic transform**, Volume 5, Definition 1.1.2. The local subring `B` of `K` is a
quadratic transform of `A` if `B` dominates `A` and `B` is the localization of the chart
`A[𝔪_A/x]` at a prime, for some `x ∈ 𝔪_A \ 𝔪_A²`. -/
def IsQuadraticTransform (A B : LocalSubring K) : Prop :=
  A ≤ B ∧ ∃ x ∈ maximalIdeal A.toSubring, x ∉ maximalIdeal A.toSubring ^ 2 ∧
    ∃ (P : Ideal (quadraticChartSubring A x)) (_ : P.IsPrime),
      B = ofPrime (quadraticChartSubring A x) P

section Transfer

variable (A : LocalSubring K) {x : A.toSubring} (hx : (x : K) ≠ 0)

/-- The map `A_x → K`. -/
noncomputable def awayToField : Localization.Away x →ₐ[A.toSubring] K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers x) (f := Algebra.ofId A.toSubring K) (by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.mpr (by simpa [Algebra.ofId_apply] using pow_ne_zero n hx))

theorem awayToField_algebraMap (a : A.toSubring) :
    awayToField A hx (algebraMap A.toSubring (Localization.Away x) a) = a :=
  (awayToField A hx).commutes a

theorem awayToField_invSelf :
    awayToField A hx (IsLocalization.Away.invSelf x) = (x : K)⁻¹ := by
  have h := congrArg (awayToField A hx)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away x) x)
  rw [map_mul, map_one, awayToField_algebraMap] at h
  exact eq_inv_of_mul_eq_one_right h

theorem awayToField_injective : Function.Injective (awayToField A hx) := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; rfl)
  change Function.Injective (IsLocalization.lift _)
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(algebraMap_away_injective hx0).eq_iff]
  exact Subtype.coe_injective.eq_iff.symm

theorem map_blowupChart_eq : (blowupChart A.toSubring x).map (awayToField A hx) =
    Algebra.adjoin A.toSubring ((fun a : A.toSubring => (a : K) / x) ''
      (maximalIdeal A.toSubring : Set A.toSubring)) := by
  rw [blowupChart, AlgHom.map_adjoin, Set.image_image]
  congr 2
  funext a
  rw [map_mul, awayToField_algebraMap, awayToField_invSelf, div_eq_mul_inv]

/-- The chart `blowupChart A x` of the abstract ring `A` is the chart `A[𝔪_A/x]` inside `K`. -/
noncomputable def chartEquiv : blowupChart A.toSubring x ≃+* quadraticChartSubring A x :=
  ((Subalgebra.equivMapOfInjective _ _ (awayToField_injective A hx)).trans
    (Subalgebra.equivOfEq _ _ (map_blowupChart_eq A hx))).toRingEquiv

theorem coe_chartEquiv (w : blowupChart A.toSubring x) :
    (chartEquiv A hx w : K) = awayToField A hx w :=
  rfl

/-- The localization of `blowupChart A x` at the prime that matches `P`. -/
noncomputable def ofPrimeRingEquiv (P : Ideal (quadraticChartSubring A x)) [P.IsPrime] :
    Localization.AtPrime (P.comap (chartEquiv A hx : blowupChart A.toSubring x →+* _)) ≃+*
      (ofPrime (quadraticChartSubring A x) P).toSubring :=
  IsLocalization.ringEquivOfRingEquiv
    (M := (P.comap (chartEquiv A hx : blowupChart A.toSubring x →+* _)).primeCompl)
    (T := P.primeCompl) _ _ (chartEquiv A hx) (by
    ext s
    rw [Submonoid.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hs
      refine ⟨(chartEquiv A hx).symm s, ?_, (chartEquiv A hx).apply_symm_apply s⟩
      change (chartEquiv A hx) ((chartEquiv A hx).symm s) ∉ P
      rw [RingEquiv.apply_symm_apply]
      exact hs)

end Transfer

/-- **Volume 5, Proposition 1.1.3**, in `K`. Let `A` be a regular local ring of dimension 2,
with `𝔪_A = (x, y)`, and let `P` be a prime of `A[𝔪_A/x]` that contains `x`. Then the
localization at `P` is a regular local ring of dimension 1 or 2. -/
theorem ofPrime_quadraticChartSubring {A : LocalSubring K} [IsRegularLocalRing A.toSubring]
    (hA : ringKrullDim A.toSubring = 2) {x y : A.toSubring}
    (hxy : maximalIdeal A.toSubring = span {x, y}) (P : Ideal (quadraticChartSubring A x))
    [P.IsPrime] (hxP : (⟨x, le_quadraticChartSubring A x x.2⟩ : quadraticChartSubring A x) ∈ P) :
    IsRegularLocalRing (ofPrime (quadraticChartSubring A x) P).toSubring ∧
      (ringKrullDim (ofPrime (quadraticChartSubring A x) P).toSubring = 1 ∨
        ringKrullDim (ofPrime (quadraticChartSubring A x) P).toSubring = 2) := by
  have hd' : ringKrullDim A.toSubring = (1 + 1 : ℕ) := by rw [hA]; rfl
  have hg := hxy.trans (span_range_fin_cons_eq_pair x y).symm
  have hx0 : (x : K) ≠ 0 := fun h => x_ne_zero_of_span hd' hg (Subtype.ext h)
  set e := ofPrimeRingEquiv A hx0 P
  set 𝔫 := P.comap (chartEquiv A hx0 : blowupChart A.toSubring x →+* _)
  have hreg := isRegularLocalRing_quadraticChart hd' hg 𝔫
  refine ⟨IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime 𝔫) e, ?_⟩
  have hx𝔫 : algebraMap A.toSubring (blowupChart A.toSubring x) x ∈ 𝔫 := by
    change chartEquiv A hx0 _ ∈ P
    convert hxP using 1
    exact Subtype.ext (awayToField_algebraMap A hx0 x)
  rw [← ringKrullDim_eq_of_ringEquiv (R := Localization.AtPrime 𝔫) e]
  rcases quadraticChart_prime_cases hd' hg 𝔫 hx𝔫 with h𝔫 | ⟨h, h𝔫, hmon, -⟩
  · left
    have := isDomain_quadraticChart hd' hg
    have := isDiscreteValuationRing_quadraticChart hd' hg 𝔫 h𝔫
    exact IsDiscreteValuationRing.ringKrullDim_eq_one (Localization.AtPrime 𝔫)
  · right
    exact ringKrullDim_quadraticChart hd' hg h 𝔫 h𝔫 hmon.ne_zero

/-- Let `C ⊆ T` be a subring of a local subring `T` of `K`. Then `T` dominates the localization
of `C` at `𝔫_T ∩ C`. -/
theorem ofPrime_le_of_le {C : Subring K} {T : LocalSubring K} (h : C ≤ T.toSubring) :
    ofPrime C ((maximalIdeal T.toSubring).comap (Subring.inclusion h)) ≤ T := by
  set P := (maximalIdeal T.toSubring).comap (Subring.inclusion h)
  have hunit : ∀ c : C, c ∉ P → IsUnit (Subring.inclusion h c) := fun c hc => by
    by_contra hn
    exact hc ((mem_maximalIdeal _).mpr hn)
  have key : ∀ w : (ofPrime C P).toSubring, ∃ a s : C, s ∉ P ∧ (w : K) * s = a ∧
      w * algebraMap C _ s = algebraMap C _ a := by
    intro w
    obtain ⟨⟨a, s⟩, hw⟩ := IsLocalization.surj P.primeCompl w
    exact ⟨a, s, s.2, congrArg Subtype.val hw, hw⟩
  have hle : (ofPrime C P).toSubring ≤ T.toSubring := by
    intro w hw
    obtain ⟨a, s, hs, hws, -⟩ := key ⟨w, hw⟩
    obtain ⟨u, hu⟩ := hunit s hs
    have h1 : (s : K) * ((↑u⁻¹ : T.toSubring) : K) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rwa [hu] at this
    have : w = (((Subring.inclusion h a : T.toSubring) * ↑u⁻¹ : T.toSubring) : K) := by
      change w = (a : K) * ((↑u⁻¹ : T.toSubring) : K)
      rw [← hws, mul_assoc, h1, mul_one]
    rw [this]
    exact Subtype.mem _
  refine ⟨hle, ⟨fun w hw => ?_⟩⟩
  obtain ⟨a, s, hs, hws, hws'⟩ := key w
  have ha : a ∉ P := by
    intro haP
    apply (mem_maximalIdeal _).mp haP
    have : Subring.inclusion h a = Subring.inclusion hle w * Subring.inclusion h s :=
      Subtype.ext hws.symm
    rw [this]
    exact hw.mul (hunit s hs)
  have hu : IsUnit (w * algebraMap C _ s) := by
    rw [hws']
    exact IsLocalization.map_units (M := P.primeCompl) _ ⟨a, ha⟩
  exact isUnit_of_mul_isUnit_left hu

/-- A subring of `K` that contains a subring with fraction field `K` has fraction field `K`. -/
theorem isFractionRing_of_le {A B : Subring K} (h : A ≤ B) [IsFractionRing A K] :
    IsFractionRing B K := by
  refine (isLocalization_iff (nonZeroDivisors B) K).mpr
    ⟨fun b => ?_, fun z => ?_, fun {a b} hab => ?_⟩
  · refine isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.coe_ne_zero b ?_
    exact Subtype.ext h0
  · obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
    refine ⟨⟨Subring.inclusion h a, ⟨Subring.inclusion h s, mem_nonZeroDivisors_of_ne_zero ?_⟩⟩,
      hz⟩
    intro h0
    exact nonZeroDivisors.coe_ne_zero s
      (Subring.inclusion_injective h (h0.trans (map_zero _).symm))
  · exact ⟨1, by rw [Subtype.ext hab]⟩

end Field

section Factorization

variable {K : Type u} [Field K]

open LocalSubring

/-- The data of the map `A → T` for local subrings `A ≤ T` of `K`. -/
theorem birational_of_le {A T : LocalSubring K} (hAT : A ≤ T) [IsFractionRing A.toSubring K]
    (ξ : T.toSubring) : ∃ a b : A.toSubring, b ≠ 0 ∧
      Subring.inclusion hAT.1 b * ξ = Subring.inclusion hAT.1 a := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A.toSubring) (ξ : K)
  refine ⟨a, s, nonZeroDivisors.coe_ne_zero s, Subtype.ext ?_⟩
  change (s : K) * ξ = a
  rw [mul_comm]
  exact h

/-- If `A ≤ T` and the generators `u, w` of `𝔫_T` are in `A`, then `A = T`. -/
theorem eq_of_mem_of_mem {A T : LocalSubring K} (hAT : A ≤ T) [IsFractionRing A.toSubring K]
    [IsRegularLocalRing A.toSubring] [IsRegularLocalRing T.toSubring]
    (hA : ringKrullDim A.toSubring = 2) (hT : ringKrullDim T.toSubring = 2)
    {u w : T.toSubring} (huw : maximalIdeal T.toSubring = span {u, w})
    (hu : (u : K) ∈ A.toSubring) (hw : (w : K) ∈ A.toSubring) : A = T := by
  obtain ⟨hle, hloc⟩ := hAT
  have : IsDomain A.toSubring := isDomain_of_isRegularLocalRing _
  have : UniqueFactorizationMonoid A.toSubring := uniqueFactorizationMonoid_of_ringKrullDim_eq_two hA
  set f := Subring.inclusion hle
  have hmem : ∀ v : T.toSubring, v ∈ maximalIdeal T.toSubring → (hv : (v : K) ∈ A.toSubring) →
      v ∈ (maximalIdeal A.toSubring).map f := by
    intro v hv hvA
    have : (⟨v, hvA⟩ : A.toSubring) ∈ maximalIdeal A.toSubring :=
      (mem_maximalIdeal _).mpr fun h => (mem_maximalIdeal _).mp hv (h.map f)
    exact mem_map_of_mem f this
  have hsurj := surjective_of_maximalIdeal_le_radical hA hT f (Subring.inclusion_injective hle)
    (birational_of_le ⟨hle, hloc⟩) (by
      rw [huw, span_le]
      rintro v (rfl | rfl)
      · exact le_radical (hmem _ (huw ▸ subset_span (Set.mem_insert _ _)) hu)
      · exact le_radical (hmem _ (huw ▸ subset_span (Set.mem_insert_of_mem _ rfl)) hw))
  refine toSubring_injective (le_antisymm hle fun t ht => ?_)
  obtain ⟨a, ha⟩ := hsurj ⟨t, ht⟩
  have hat : ((f a : T.toSubring) : K) = t := congrArg Subtype.val ha
  rw [← hat]
  exact a.2

/-- **The first step.** Let `A ≤ T` be local subrings of `K` that are regular local rings of
dimension 2, with `A` of fraction field `K` and `A ≠ T`. Then there is a quadratic transform `B`
of `A` that is dominated by `T` and is a regular local ring of dimension 2. -/
theorem exists_isQuadraticTransform_of_ne {A T : LocalSubring K} (hAT : A ≤ T)
    [IsFractionRing A.toSubring K] [IsRegularLocalRing A.toSubring]
    [IsRegularLocalRing T.toSubring] (hA : ringKrullDim A.toSubring = 2)
    (hT : ringKrullDim T.toSubring = 2) (hne : A ≠ T) :
    ∃ x : A.toSubring, x ∈ maximalIdeal A.toSubring ∧ (x : K) ≠ 0 ∧
      ∃ B : LocalSubring K, IsQuadraticTransform A B ∧ B ≤ T ∧
        IsRegularLocalRing B.toSubring ∧ ringKrullDim B.toSubring = 2 ∧
        ∀ a ∈ maximalIdeal A.toSubring, (a : K) / x ∈ B.toSubring := by
  obtain ⟨hle, hloc⟩ := hAT
  set f := Subring.inclusion hle
  have hns : ¬ Function.Surjective f := by
    intro hs
    refine hne (toSubring_injective (le_antisymm hle fun t ht => ?_))
    obtain ⟨a, ha⟩ := hs ⟨t, ht⟩
    have hat : ((f a : T.toSubring) : K) = t := congrArg Subtype.val ha
    rw [← hat]
    exact a.2
  have hd' : ringKrullDim A.toSubring = (1 + 1 : ℕ) := by rw [hA]; rfl
  -- The step for a pair `x, y` with `y/x ∈ T`.
  have step : ∀ x y : A.toSubring, maximalIdeal A.toSubring = span {x, y} →
      ∀ t : T.toSubring, f x * t = f y →
      ∃ x : A.toSubring, x ∈ maximalIdeal A.toSubring ∧ (x : K) ≠ 0 ∧
        ∃ B : LocalSubring K, IsQuadraticTransform A B ∧ B ≤ T ∧
          IsRegularLocalRing B.toSubring ∧ ringKrullDim B.toSubring = 2 ∧
          ∀ a ∈ maximalIdeal A.toSubring, (a : K) / x ∈ B.toSubring := by
    intro x y hxy t ht
    have hg := hxy.trans (span_range_fin_cons_eq_pair x y).symm
    have hxm : x ∈ maximalIdeal A.toSubring := x_mem_maximalIdeal_of_span_fin_cons hg
    have hx2 : x ∉ maximalIdeal A.toSubring ^ 2 := x_notMem_maximalIdeal_sq_of_span hd' hg
    have hx0 : (x : K) ≠ 0 := fun h => x_ne_zero_of_span hd' hg (Subtype.ext h)
    have htK : (x : K) * t = y := congrArg Subtype.val ht
    -- The chart is in `T`.
    let T' : Subalgebra A.toSubring K :=
      { T.toSubring with algebraMap_mem' := fun a => hle a.2 }
    have hCT : quadraticChartSubring A x ≤ T.toSubring := by
      have : Algebra.adjoin A.toSubring ((fun a : A.toSubring => (a : K) / x) ''
          (maximalIdeal A.toSubring : Set A.toSubring)) ≤ T' := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨a, ha, rfl⟩
        rw [SetLike.mem_coe, hxy] at ha
        obtain ⟨r, s, hrs⟩ := mem_span_pair.mp ha
        have : (a : K) / x = r + s * t := by
          rw [← hrs]
          push_cast
          rw [← htK]
          field_simp
        change (a : K) / x ∈ T.toSubring
        rw [this]
        exact add_mem (hle r.2) (mul_mem (hle s.2) t.2)
      exact this
    set P := (maximalIdeal T.toSubring).comap (Subring.inclusion hCT)
    set B := ofPrime (quadraticChartSubring A x) P
    have hBT : B ≤ T := ofPrime_le_of_le hCT
    have hAB' : A.toSubring ≤ B.toSubring :=
      (le_quadraticChartSubring A x).trans (le_ofPrime _ P)
    have hAB : A ≤ B := by
      refine ⟨hAB', ⟨fun a ha => ?_⟩⟩
      have h1 : IsUnit (Subring.inclusion hBT.1 (Subring.inclusion hAB' a)) := ha.map _
      exact hloc.map_nonunit a h1
    have hxP : (⟨x, le_quadraticChartSubring A x x.2⟩ : quadraticChartSubring A x) ∈ P := by
      change Subring.inclusion hCT _ ∈ maximalIdeal T.toSubring
      exact (mem_maximalIdeal _).mpr fun h =>
        (mem_maximalIdeal _).mp hxm (hloc.map_nonunit x h)
    obtain ⟨hreg, hdim⟩ := ofPrime_quadraticChartSubring hA hxy P hxP
    refine ⟨x, hxm, hx0, B, ⟨hAB, x, hxm, hx2, P, inferInstance, rfl⟩, hBT, hreg, ?_,
      fun a ha => le_ofPrime _ P (div_mem_quadraticChartSubring x ha)⟩
    rcases hdim with h1 | h2
    · exfalso
      -- `B` is a discrete valuation ring, so it is a maximal local subring.
      have hdvr := (isRegularLocalRing_iff_isDiscreteValuationRing h1).mp hreg
      have : IsFractionRing B.toSubring K := isFractionRing_of_le hAB'
      have hTB : T.toSubring ≤ B.toSubring := by
        intro ξ hξ
        rcases ValuationRing.isInteger_or_isInteger B.toSubring ξ with ⟨b, hb⟩ | ⟨b, hb⟩
        · rw [← hb]
          exact b.2
        · by_cases hξ0 : ξ = 0
          · rw [hξ0]
            exact zero_mem _
          by_cases hbu : IsUnit b
          · obtain ⟨v, rfl⟩ := hbu
            have : ξ = ((↑v⁻¹ : B.toSubring) : K) := by
              have h1 := congrArg Subtype.val v.mul_inv
              change ((v : B.toSubring) : K) * _ = 1 at h1
              change ((v : B.toSubring) : K) = ξ⁻¹ at hb
              rw [hb] at h1
              rw [← one_mul ((↑v⁻¹ : B.toSubring) : K), ← mul_inv_cancel₀ hξ0, mul_assoc, h1,
                mul_one]
            rw [this]
            exact Subtype.mem _
          · exfalso
            apply hbu
            apply hBT.2.map_nonunit b
            refine IsUnit.of_mul_eq_one ⟨ξ, hξ⟩ (Subtype.ext ?_)
            change ((b : B.toSubring) : K) * ξ = 1
            change ((b : B.toSubring) : K) = ξ⁻¹ at hb
            rw [hb, inv_mul_cancel₀ hξ0]
      have heq : T.toSubring = B.toSubring := le_antisymm hTB hBT.1
      have := ringKrullDim_eq_of_ringEquiv (RingEquiv.subringCongr heq)
      rw [hT, h1] at this
      exact absurd this (by decide)
    · exact h2
  have : IsDomain A.toSubring := isDomain_of_isRegularLocalRing _
  obtain ⟨x, y, hxy⟩ := exists_span_pair_eq_maximalIdeal hA
  have : IsLocalHom f := hloc
  rcases exists_mul_eq_of_not_surjective hA hT f (Subring.inclusion_injective hle)
    (birational_of_le ⟨hle, hloc⟩) hns hxy with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact step x y hxy t ht
  · exact step y x (hxy.trans (by rw [Set.pair_comm])) t ht

/-- One step of the descent: a denominator of `u` over `A` gives a denominator of `u` over
`B = A[𝔪_A/x]_P`, of smaller order in `T` if `u ∉ A`. -/
theorem exists_denominator_of_le {A B T : LocalSubring K} (hAT : A ≤ T) (hBT : B ≤ T)
    (hAB : A.toSubring ≤ B.toSubring) {x : A.toSubring} (hxm : x ∈ maximalIdeal A.toSubring)
    (hx0 : (x : K) ≠ 0) (hdiv : ∀ a ∈ maximalIdeal A.toSubring, (a : K) / x ∈ B.toSubring)
    {u b : T.toSubring} (hu : u ∈ maximalIdeal T.toSubring) (hbA : (b : K) ∈ A.toSubring)
    (hubA : ((u * b : T.toSubring) : K) ∈ A.toSubring) {k : ℕ}
    (hbk : b ∉ maximalIdeal T.toSubring ^ (k + 1)) :
    ∃ b' : T.toSubring, ∃ k' : ℕ, (b' : K) ∈ B.toSubring ∧
      ((u * b' : T.toSubring) : K) ∈ B.toSubring ∧ b' ∉ maximalIdeal T.toSubring ^ (k' + 1) ∧
      k' ≤ k ∧ ((u : K) ∉ A.toSubring → k' + 1 ≤ k) := by
  by_cases huA : (u : K) ∈ A.toSubring
  · exact ⟨b, k, hAB hbA, hAB hubA, hbk, le_rfl, fun h => absurd huA h⟩
  obtain ⟨hle, hloc⟩ := hAT
  have hnu : ∀ a : A.toSubring, Subring.inclusion hle a ∈ maximalIdeal T.toSubring →
      a ∈ maximalIdeal A.toSubring := fun a ha =>
    (mem_maximalIdeal _).mpr fun h => (mem_maximalIdeal _).mp ha (h.map _)
  have hbm : (⟨b, hbA⟩ : A.toSubring) ∈ maximalIdeal A.toSubring := by
    refine (mem_maximalIdeal _).mpr fun ⟨v, hv⟩ => huA ?_
    have h1 : (u : K) = ((u * b : T.toSubring) : K) * ((↑v⁻¹ : A.toSubring) : K) := by
      have := congrArg Subtype.val v.mul_inv
      rw [hv] at this
      change (b : K) * _ = 1 at this
      change (u : K) = (u : K) * b * _
      rw [mul_assoc, this, mul_one]
    rw [h1]
    exact mul_mem hubA (Subtype.mem _)
  have hbT : b ∈ maximalIdeal T.toSubring :=
    (mem_maximalIdeal _).mpr fun h => (mem_maximalIdeal _).mp hbm (hloc.map_nonunit _ h)
  have hubm : (⟨_, hubA⟩ : A.toSubring) ∈ maximalIdeal A.toSubring :=
    hnu _ (mul_mem_right _ _ hu)
  have hxT : Subring.inclusion hle x ∈ maximalIdeal T.toSubring :=
    (mem_maximalIdeal _).mpr fun h => (mem_maximalIdeal _).mp hxm (hloc.map_nonunit _ h)
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k
    · exact absurd (by rwa [zero_add, pow_one]) hbk
    · exact ⟨k, rfl⟩
  have hb'B := hdiv _ hbm
  have hub'B := hdiv _ hubm
  refine ⟨⟨(b : K) / x, hBT.1 hb'B⟩, k, hb'B, ?_, ?_, by omega, fun _ => le_rfl⟩
  · change (u : K) * ((b : K) / x) ∈ B.toSubring
    rw [← mul_div_assoc]
    exact hub'B
  · intro hk
    apply hbk
    have : b = Subring.inclusion hle x * ⟨(b : K) / x, hBT.1 hb'B⟩ := by
      apply Subtype.ext
      change (b : K) = x * ((b : K) / x)
      field_simp
    rw [this, pow_succ' _ (k + 1)]
    exact mul_mem_mul hxT hk

/-- **The theorem of Zariski and Abhyankar**, [Abh56, Theorem 3], [CP19, Proposition 4.2]. Let
`A ≤ T` be local subrings of a field `K` that are regular local rings of dimension 2, with `K`
the fraction field of `A`. Then `T` is reached from `A` by a finite sequence of quadratic
transforms. Each ring in the sequence is dominated by `T` and is a regular local ring of
dimension 2. -/
theorem exists_regular_quadraticTransform_chain {A T : LocalSubring K} (hAT : A ≤ T)
    [IsFractionRing A.toSubring K] [IsRegularLocalRing A.toSubring]
    [IsRegularLocalRing T.toSubring] (hA : ringKrullDim A.toSubring = 2)
    (hT : ringKrullDim T.toSubring = 2) :
    Relation.ReflTransGen (fun B C : LocalSubring K => IsQuadraticTransform B C ∧ C ≤ T ∧
      IsRegularLocalRing C.toSubring ∧ ringKrullDim C.toSubring = 2) A T := by
  obtain ⟨u, w, huw⟩ := exists_span_pair_eq_maximalIdeal hT
  have hum : u ∈ maximalIdeal T.toSubring := huw ▸ subset_span (Set.mem_insert _ _)
  have hwm : w ∈ maximalIdeal T.toSubring := huw ▸ subset_span (Set.mem_insert_of_mem _ rfl)
  suffices H : ∀ N : ℕ, ∀ A : LocalSubring K, A ≤ T → IsFractionRing A.toSubring K →
      IsRegularLocalRing A.toSubring → ringKrullDim A.toSubring = 2 →
      ∀ b e : T.toSubring, ∀ k l : ℕ, k + l ≤ N → (b : K) ∈ A.toSubring →
        ((u * b : T.toSubring) : K) ∈ A.toSubring → b ∉ maximalIdeal T.toSubring ^ (k + 1) →
        (e : K) ∈ A.toSubring → ((w * e : T.toSubring) : K) ∈ A.toSubring →
        e ∉ maximalIdeal T.toSubring ^ (l + 1) →
        Relation.ReflTransGen (fun B C : LocalSubring K => IsQuadraticTransform B C ∧ C ≤ T ∧
          IsRegularLocalRing C.toSubring ∧ ringKrullDim C.toSubring = 2) A T by
    have hden : ∀ v : T.toSubring, ∃ b : T.toSubring, ∃ k : ℕ, (b : K) ∈ A.toSubring ∧
        ((v * b : T.toSubring) : K) ∈ A.toSubring ∧ b ∉ maximalIdeal T.toSubring ^ (k + 1) := by
      intro v
      obtain ⟨a, s, hs0, hs⟩ := birational_of_le hAT v
      have hs0' : Subring.inclusion hAT.1 s ≠ 0 := fun h =>
        hs0 (Subring.inclusion_injective hAT.1 (h.trans (map_zero _).symm))
      obtain ⟨k, -, hk⟩ := exists_mem_pow_notMem_pow_succ hs0'
      refine ⟨Subring.inclusion hAT.1 s, k, s.2, ?_, hk⟩
      rw [mul_comm, hs]
      exact a.2
    obtain ⟨b, k, hbA, hubA, hbk⟩ := hden u
    obtain ⟨e, l, heA, hweA, hel⟩ := hden w
    exact H (k + l) A hAT inferInstance inferInstance hA b e k l le_rfl hbA hubA hbk heA hweA hel
  intro N
  induction N with
  | zero =>
    intro A hAT hfr hreg hA b e k l hkl hbA hubA hbk heA hweA hel
    by_cases hboth : (u : K) ∈ A.toSubring ∧ (w : K) ∈ A.toSubring
    · rw [eq_of_mem_of_mem hAT hA hT huw hboth.1 hboth.2]
    have hne : A ≠ T := by
      rintro rfl
      exact hboth ⟨u.2, w.2⟩
    obtain ⟨x, hxm, hx0, B, hAB, hBT, -, -, hdiv⟩ := exists_isQuadraticTransform_of_ne hAT hA hT hne
    obtain ⟨-, k', -, -, -, -, hk'⟩ :=
      exists_denominator_of_le hAT hBT hAB.1.1 hxm hx0 hdiv hum hbA hubA hbk
    obtain ⟨-, l', -, -, -, -, hl'⟩ :=
      exists_denominator_of_le hAT hBT hAB.1.1 hxm hx0 hdiv hwm heA hweA hel
    exfalso
    by_cases hu : (u : K) ∈ A.toSubring
    · have := hl' fun hw => hboth ⟨hu, hw⟩
      omega
    · have := hk' hu
      omega
  | succ N ih =>
    intro A hAT hfr hreg hA b e k l hkl hbA hubA hbk heA hweA hel
    by_cases hboth : (u : K) ∈ A.toSubring ∧ (w : K) ∈ A.toSubring
    · rw [eq_of_mem_of_mem hAT hA hT huw hboth.1 hboth.2]
    have hne : A ≠ T := by
      rintro rfl
      exact hboth ⟨u.2, w.2⟩
    obtain ⟨x, hxm, hx0, B, hAB, hBT, hregB, hB, hdiv⟩ :=
      exists_isQuadraticTransform_of_ne hAT hA hT hne
    obtain ⟨b', k', hb'B, hub'B, hb'k, hk'k, hk'⟩ :=
      exists_denominator_of_le hAT hBT hAB.1.1 hxm hx0 hdiv hum hbA hubA hbk
    obtain ⟨e', l', he'B, hwe'B, he'l, hl'l, hl'⟩ :=
      exists_denominator_of_le hAT hBT hAB.1.1 hxm hx0 hdiv hwm heA hweA hel
    have hlt : k' + l' ≤ N := by
      by_cases hu : (u : K) ∈ A.toSubring
      · have := hl' fun hw => hboth ⟨hu, hw⟩
        omega
      · have := hk' hu
        omega
    exact Relation.ReflTransGen.head ⟨hAB, hBT, hregB, hB⟩ (ih B hBT (isFractionRing_of_le hAB.1.1) hregB hB b' e'
      k' l' hlt hb'B hub'B hb'k he'B hwe'B he'l)

/-- **The theorem of Zariski and Abhyankar**, [Abh56, Theorem 3], [CP19, Proposition 4.2]. Let
`A ≤ T` be local subrings of a field `K` that are regular local rings of dimension 2, with `K`
the fraction field of `A`. Then `T` is reached from `A` by a finite sequence of quadratic
transforms. -/
theorem exists_quadraticTransform_chain {A T : LocalSubring K} (hAT : A ≤ T)
    [IsFractionRing A.toSubring K] [IsRegularLocalRing A.toSubring]
    [IsRegularLocalRing T.toSubring] (hA : ringKrullDim A.toSubring = 2)
    (hT : ringKrullDim T.toSubring = 2) : Relation.ReflTransGen IsQuadraticTransform A T :=
  Relation.ReflTransGen.mono (r := fun B C : LocalSubring K => IsQuadraticTransform B C ∧ C ≤ T ∧
      IsRegularLocalRing C.toSubring ∧ ringKrullDim C.toSubring = 2) (p := IsQuadraticTransform)
    (fun _ _ h => h.1) A T (exists_regular_quadraticTransform_chain hAT hA hT)

end Factorization

end Singularity.Algebra
