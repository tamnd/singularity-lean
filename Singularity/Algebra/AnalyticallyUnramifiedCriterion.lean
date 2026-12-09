/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Singularity.Algebra.HeightOneColon

/-!
# A criterion for a flat algebra over a domain to be reduced

This file proves the criterion of Nagata for a local ring to be analytically unramified, in a form for an arbitrary flat algebra. It is a step of the theorem of Nagata that a finite type algebra over a Nagata ring is a Nagata ring (Appendix A.1.7 and A.1.19 of the handbook), used for Volume 10, Theorem 6.2.4: the normalization of a quasi-excellent scheme is finite.

Let `S` be a domain, let `x ≠ 0` in `S`, and let `C` be a flat `S`-algebra in which no nonzero element is divisible by every power of `x`. Let `p₁, …, pₜ` be primes of `S` such that

1. an element `r` of `S` lies in `x S` as soon as it lies in `x S_{pᵢ}` for every `i`,
2. each `S_{pᵢ}` is a discrete valuation ring with uniformizer `πᵢ`, and `x S_{pᵢ}` contains a power of `πᵢ`,
3. each ring `C / pᵢ C` is reduced.

Then `C` is reduced. In the application `S` is a Noetherian local domain, `C` is its completion, and the `pᵢ` are the associated primes of `S / x S`.

The proof follows [Stacks, Lemma 10.162.12] and avoids associated primes of `C`. Let `y` be a nilpotent element of `C`. We show that `y ∈ x C`.

First fix `i` and write `p = pᵢ`, `π = πᵢ`. By induction on `k` there is `u ∉ p` with `u y ∈ πᵏ C`. If `u y = πᵏ c`, then `c` is nilpotent, since `π` is a nonzerodivisor on the flat algebra `C`. So `c` is zero in the reduced ring `C / p C`, that is `c ∈ p C`. Each element of `p` becomes a multiple of `π` after multiplying with an element outside `p`, so `v c ∈ π C` for some `v ∉ p`. Taking `k` with `πᵏ ∈ x S_p` gives some `u ∉ p` with `u y ∈ x C`.

So the ideal `I` of the `s` in `S` with `s y ∈ x C` lies in no `pᵢ`. By prime avoidance there is `t ∈ I` outside every `pᵢ`. By the first condition `t` is a nonzerodivisor on `S / x S`, so `x, t` is a regular sequence on `S`. Its image is a regular sequence on the flat algebra `C`, and `t y ∈ x C` gives `y ∈ x C`.

Write `y = x y'`. Then `y'` is again nilpotent, so `y` is divisible by every power of `x`, and `y = 0`.

For a Noetherian integrally closed domain `S` and `x ≠ 0`, the minimal primes over `x S` satisfy the first two conditions. The first is [Mat, Theorem 11.5] (`Singularity.exists_height_one_of_notMem_span_singleton`). For the second, a minimal prime over `x S` has height one by the principal ideal theorem, so its local ring is a one dimensional integrally closed local domain, a discrete valuation ring.

## Main results

* `Singularity.Algebra.isReduced_of_forall_exists_mul_eq`: the criterion for a flat algebra over a domain to be reduced.
* `Singularity.Algebra.isDiscreteValuationRing_of_mem_minimalPrimes`: the local ring of a Noetherian integrally closed domain at a minimal prime over a nonzero principal ideal is a discrete valuation ring.
* `Singularity.Algebra.exists_uniformizer_of_isDiscreteValuationRing`: the second condition, for a prime whose local ring is a discrete valuation ring.
* `Singularity.Algebra.isReduced_of_isIntegrallyClosed`: the criterion over a Noetherian integrally closed domain, with the minimal primes over `x S`.

## References

* [Mat80] H. Matsumura, Commutative Algebra, second edition, Theorem 70 in Section 33.
* [Mat] H. Matsumura, Commutative Ring Theory, Theorem 11.5.
* [Stacks] The Stacks project, Lemma 10.162.12 (tag 0C2A) and Lemma 10.162.13 (tag 0331).
-/

namespace Singularity.Algebra

open IsLocalRing RingTheory.Sequence

section Criterion

variable {S C : Type*} [CommRing S]

private theorem mul_notMem_of_isPrime {p : Ideal S} [hp : p.IsPrime] {u v : S} (hu : u ∉ p) (hv : v ∉ p) :
    u * v ∉ p := fun h => (hp.mem_or_mem h).elim hu hv

private theorem one_notMem_of_isPrime {p : Ideal S} [hp : p.IsPrime] : (1 : S) ∉ p := fun h =>
  hp.ne_top ((Ideal.eq_top_iff_one p).2 h)

variable [CommRing C] [Algebra S C]

/-- Let `p` be a prime of `S` and `π ∈ S` such that each element of `p` is a multiple of `π` after multiplying with an element outside `p`. Then each element of `p C` is a multiple of `π` in `C` after multiplying with an element outside `p`. -/
theorem exists_notMem_mul_eq_of_mem_map {p : Ideal S} [p.IsPrime] {π : S}
    (hπ : ∀ q ∈ p, ∃ u ∉ p, ∃ r, u * q = π * r) {c : C} (hc : c ∈ p.map (algebraMap S C)) :
    ∃ u ∉ p, ∃ d, algebraMap S C u * c = algebraMap S C π * d := by
  have hc' : c ∈ Submodule.span C (algebraMap S C '' p) := hc
  clear hc
  induction hc' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨u, hu, r, h⟩ := hπ q hq
    exact ⟨u, hu, algebraMap S C r, by rw [← map_mul, h, map_mul]⟩
  | zero => exact ⟨1, one_notMem_of_isPrime, 0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨u, hu, d, hd⟩ := hz
    obtain ⟨v, hv, e, he⟩ := hw
    refine ⟨u * v, mul_notMem_of_isPrime hu hv,
      algebraMap S C v * d + algebraMap S C u * e, ?_⟩
    rw [map_mul]
    linear_combination (algebraMap S C v) * hd + (algebraMap S C u) * he
  | smul a z _ hz =>
    obtain ⟨u, hu, d, hd⟩ := hz
    refine ⟨u, hu, a * d, ?_⟩
    rw [smul_eq_mul]
    linear_combination a * hd

variable [IsDomain S] [Module.Flat S C]

/-- A nonzero element `x` of a domain `S` is a nonzerodivisor on a flat `S`-algebra. -/
theorem mul_left_cancel_algebraMap_of_flat {x : S} (hx : x ≠ 0) {c d : C}
    (h : algebraMap S C x * c = algebraMap S C x * d) : c = d := by
  have reg : IsSMulRegular S x := fun a b hab => mul_left_cancel₀ hx hab
  exact reg.of_flat (S := C) h

/-- In a flat algebra over a domain, if `y = x c` with `x ≠ 0` and `y` nilpotent, then `c` is nilpotent. -/
theorem isNilpotent_of_eq_mul_of_flat {x : S} (hx : x ≠ 0) {y c : C} (hy : IsNilpotent y)
    (h : y = algebraMap S C x * c) : IsNilpotent c := by
  obtain ⟨n, hn⟩ := hy
  refine ⟨n, mul_left_cancel_algebraMap_of_flat (pow_ne_zero n hx) ?_⟩
  rw [map_pow, ← mul_pow, ← h, hn, mul_zero]

/-- The local step of the criterion. Let `p` be a prime of `S` and `π ≠ 0` such that each element of `p` is a multiple of `π` after multiplying with an element outside `p`, and such that `C / p C` is reduced. Then for each nilpotent `y` of `C` and each `k` there is `u ∉ p` with `u y ∈ πᵏ C`. -/
theorem exists_notMem_mul_eq_pow_of_isNilpotent {p : Ideal S} [p.IsPrime] {π : S} (hπ0 : π ≠ 0)
    (hπ : ∀ q ∈ p, ∃ u ∉ p, ∃ r, u * q = π * r) (hred : IsReduced (C ⧸ p.map (algebraMap S C)))
    {y : C} (hy : IsNilpotent y) (k : ℕ) :
    ∃ u ∉ p, ∃ c, algebraMap S C u * y = algebraMap S C π ^ k * c := by
  induction k with
  | zero => exact ⟨1, one_notMem_of_isPrime, y, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu, c, hc⟩ := ih
    have hc' : IsNilpotent c := by
      have h : IsNilpotent (algebraMap S C u * y) := (Commute.all _ _).isNilpotent_mul_left hy
      rw [hc, ← map_pow] at h
      exact isNilpotent_of_eq_mul_of_flat (pow_ne_zero k hπ0) h rfl
    have hmem : c ∈ p.map (algebraMap S C) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact IsReduced.eq_zero _ (hc'.map (Ideal.Quotient.mk _))
    obtain ⟨v, hv, d, hd⟩ := exists_notMem_mul_eq_of_mem_map hπ hmem
    refine ⟨v * u, mul_notMem_of_isPrime hv hu, d, ?_⟩
    rw [map_mul, mul_assoc, hc, pow_succ]
    linear_combination (algebraMap S C π ^ k) * hd

/-- **Nagata's criterion for reducedness of a flat algebra.** Let `S` be a domain, `x ≠ 0` in `S`, and `C` a flat `S`-algebra in which only `0` is divisible by every power of `x`. Let `pᵢ` be finitely many primes of `S` such that an element of `S` lies in `x S` when it lies in each `x S_{pᵢ}`, such that each `pᵢ S_{pᵢ}` is generated by an element `πᵢ` of `S` with a power in `x S_{pᵢ}`, and such that each `C / pᵢ C` is reduced. Then `C` is reduced. -/
theorem isReduced_of_forall_exists_mul_eq {ι : Type*} [Finite ι] {x : S} (hx : x ≠ 0)
    (hxC : ∀ c : C, (∀ n : ℕ, ∃ d, c = algebraMap S C x ^ n * d) → c = 0)
    (p : ι → Ideal S) (hp : ∀ i, (p i).IsPrime)
    (hcolon : ∀ r : S, (∀ i, ∃ u ∉ p i, ∃ a, u * r = x * a) → ∃ a, r = x * a)
    (hdvr : ∀ i, ∃ π : S, π ≠ 0 ∧ (∀ q ∈ p i, ∃ u ∉ p i, ∃ r, u * q = π * r) ∧
      ∃ e : ℕ, ∃ u ∉ p i, ∃ a, u * π ^ e = x * a)
    (hred : ∀ i, IsReduced (C ⧸ (p i).map (algebraMap S C))) : IsReduced C := by
  -- Each nilpotent element of `C` is a multiple of `x`.
  have key : ∀ y : C, IsNilpotent y → ∃ c, y = algebraMap S C x * c := by
    intro y hy
    have hloc : ∀ i, ∃ u ∉ p i, ∃ c, algebraMap S C u * y = algebraMap S C x * c := by
      intro i
      have := hp i
      obtain ⟨π, hπ0, hπ, e, v, hv, a, ha⟩ := hdvr i
      obtain ⟨u, hu, c, hc⟩ := exists_notMem_mul_eq_pow_of_isNilpotent hπ0 hπ (hred i) hy e
      refine ⟨v * u, mul_notMem_of_isPrime hv hu, algebraMap S C a * c, ?_⟩
      rw [map_mul, mul_assoc, hc, ← mul_assoc, ← map_pow, ← map_mul, ha, map_mul, mul_assoc]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · obtain ⟨a, ha⟩ := hcolon 1 fun i => isEmptyElim i
      exact ⟨algebraMap S C a * y, by rw [← mul_assoc, ← map_mul, ← ha, map_one, one_mul]⟩
    let I : Ideal S :=
      { carrier := {s | ∃ c, algebraMap S C s * y = algebraMap S C x * c}
        add_mem' := by
          rintro s s' ⟨c, hc⟩ ⟨c', hc'⟩
          exact ⟨c + c', by rw [map_add, add_mul, hc, hc', mul_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro a s ⟨c, hc⟩
          exact ⟨algebraMap S C a * c, by
            rw [smul_eq_mul, map_mul, mul_assoc, hc]
            ring⟩ }
    have hI : ∀ i, ¬ I ≤ p i := fun i h => by
      obtain ⟨u, hu, c, hc⟩ := hloc i
      exact hu (h ⟨c, hc⟩)
    have := Fintype.ofFinite ι
    obtain ⟨t, ⟨c, hc⟩, ht⟩ : ∃ t ∈ I, ∀ i, t ∉ p i := by
      by_contra! h
      have hsub : (I : Set S) ⊆ ⋃ i ∈ ((Finset.univ : Finset ι) : Set ι), (p i : Set S) := by
        intro t htI
        obtain ⟨i, hi⟩ := h t htI
        exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ i)) hi
      obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime i₀ i₀ fun i _ _ _ => hp i).1 hsub
      exact hI i hi
    -- `x, t` is a regular sequence on `S`.
    have hreg : IsWeaklyRegular S [x, t] := by
      rw [isWeaklyRegular_cons_iff]
      refine ⟨fun a b hab => mul_left_cancel₀ hx hab, ?_⟩
      rw [isWeaklyRegular_cons_iff]
      refine ⟨?_, IsWeaklyRegular.nil S _⟩
      intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab ⊢
      obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hab
      obtain ⟨w, hw⟩ := hcolon (a - b) fun i => ⟨t, ht i, z, by
        rw [smul_eq_mul] at hz
        rw [hz, smul_eq_mul, smul_eq_mul, mul_sub]⟩
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨w, trivial, hw.symm⟩
    have hregC := hreg.of_flat (S := C)
    simp only [List.map_cons, List.map_nil] at hregC
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff] at hregC
    obtain ⟨-, htC, -⟩ := hregC
    have h0 : (Submodule.Quotient.mk y : QuotSMulTop (algebraMap S C x) C) = 0 := by
      apply htC
      show algebraMap S C t • (Submodule.Quotient.mk y : QuotSMulTop (algebraMap S C x) C) =
        algebraMap S C t • 0
      rw [smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, hc,
        Submodule.Quotient.mk_eq_zero]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨c, trivial, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨c', -, hc'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h0
    exact ⟨c', hc'.symm⟩
  -- Hence each nilpotent element is divisible by every power of `x`, so it is `0`.
  have hpow : ∀ y : C, IsNilpotent y → ∀ n : ℕ, ∃ d, IsNilpotent d ∧
      y = algebraMap S C x ^ n * d := by
    intro y hy n
    induction n with
    | zero => exact ⟨y, hy, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd, h⟩ := ih
      obtain ⟨d', hd'⟩ := key d hd
      exact ⟨d', isNilpotent_of_eq_mul_of_flat hx hd hd', by rw [h, hd', pow_succ, mul_assoc]⟩
  exact ⟨fun y hy => hxC y fun n => (hpow y hy n).imp fun _ h => h.2⟩

end Criterion

section Normal

variable {S : Type*} [CommRing S] [IsDomain S]

/-- Let `S` be a Noetherian integrally closed domain and `x ≠ 0`. The local ring of `S` at a minimal prime over `x S` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_mem_minimalPrimes [IsNoetherianRing S] [IsIntegrallyClosed S]
    {x : S} (hx : x ≠ 0) {p : Ideal S} [p.IsPrime] (hp : p ∈ (Ideal.span {x}).minimalPrimes) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  let T := Localization.AtPrime p
  have hle := p.primeCompl_le_nonZeroDivisors
  have : IsDomain T := IsLocalization.isDomain_localization hle
  have : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization T p.primeCompl hle
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing p.primeCompl T inferInstance
  have hinj : Function.Injective (algebraMap S T) := IsLocalization.injective T hle
  have hxp : x ∈ p := hp.1.2 (Ideal.mem_span_singleton_self x)
  have hm : maximalIdeal T ≠ ⊥ := fun hm => by
    have := (IsLocalization.AtPrime.to_map_mem_maximal_iff T p x).2 hxp
    rw [hm, Ideal.mem_bot] at this
    exact hx (hinj (by rw [this, map_zero]))
  have hnf : ¬ IsField T := fun hf => hm (IsLocalRing.isField_iff_maximalIdeal_eq.1 hf)
  have : Ring.KrullDimLE 1 T := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p T]
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
  have h4 : IsIntegrallyClosed T ∧ ∃! P : Ideal T, P ≠ ⊥ ∧ P.IsPrime :=
    ⟨inferInstance, maximalIdeal T, ⟨hm, inferInstance⟩,
      fun P ⟨hP0, hP⟩ => IsLocalRing.eq_maximalIdeal (hP.isMaximal_of_ne_bot hP0)⟩
  exact ((IsDiscreteValuationRing.TFAE T hnf).out 1 4).2 h4

/-- Let `p` be a prime of a domain `S` such that `S_p` is a discrete valuation ring, and let `x ≠ 0`. Then there is `π ≠ 0` in `S` such that each element of `p` is a multiple of `π` after multiplying with an element outside `p`, and some power of `π` is a multiple of `x` after multiplying with an element outside `p`. -/
theorem exists_uniformizer_of_isDiscreteValuationRing {p : Ideal S} [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)] {x : S} (hx : x ≠ 0) :
    ∃ π : S, π ≠ 0 ∧ (∀ q ∈ p, ∃ u ∉ p, ∃ r, u * q = π * r) ∧
      ∃ e : ℕ, ∃ u ∉ p, ∃ a, u * π ^ e = x * a := by
  let T := Localization.AtPrime p
  have hle := p.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap S T) := IsLocalization.injective T hle
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl ϖ
  simp only at hs
  have hsu : IsUnit (algebraMap S T s) := IsLocalization.map_units T s
  refine ⟨a, ?_, ?_, ?_⟩
  · intro ha
    rw [ha, map_zero] at hs
    exact hϖ.ne_zero (hsu.mul_left_eq_zero.1 hs)
  · intro q hq
    have hqm : algebraMap S T q ∈ maximalIdeal T :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff T p q).2 hq
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hqm
    obtain ⟨z, hz⟩ := hqm
    obtain ⟨⟨b, v⟩, hv⟩ := IsLocalization.surj p.primeCompl z
    simp only at hv
    have h : algebraMap S T (q * (s * v)) = algebraMap S T (a * b) := by
      rw [map_mul, map_mul, map_mul, ← hz, ← hs, ← hv]
      ring
    exact ⟨s * v, mul_notMem_of_isPrime s.2 v.2, b, by rw [mul_comm, hinj h]⟩
  · have hx' : algebraMap S T x ≠ 0 := (map_ne_zero_iff _ hinj).2 hx
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx' hϖ
    obtain ⟨⟨b, v⟩, hv⟩ := IsLocalization.surj p.primeCompl ((u⁻¹ : Tˣ) * algebraMap S T s ^ n)
    simp only at hv
    have h : algebraMap S T (v * a ^ n) = algebraMap S T (x * b) := by
      rw [map_mul, map_mul, map_pow, ← hs, ← hv, hu]
      have : ((u⁻¹ : Tˣ) : T) * u = 1 := u.inv_mul
      linear_combination (-(ϖ ^ n * algebraMap S T s ^ n * algebraMap S T v)) * this
    exact ⟨n, v, v.2, b, hinj h⟩

/-- **Nagata's criterion over a Noetherian integrally closed domain.** Let `S` be a Noetherian integrally closed domain, `x ≠ 0` in `S`, and `C` a flat `S`-algebra in which only `0` is divisible by every power of `x`. If `C / p C` is reduced for each minimal prime `p` over `x S`, then `C` is reduced. -/
theorem isReduced_of_isIntegrallyClosed [IsNoetherianRing S] [IsIntegrallyClosed S]
    {C : Type*} [CommRing C] [Algebra S C] [Module.Flat S C] {x : S} (hx : x ≠ 0)
    (hxC : ∀ c : C, (∀ n : ℕ, ∃ d, c = algebraMap S C x ^ n * d) → c = 0)
    (hred : ∀ p ∈ (Ideal.span {x}).minimalPrimes, IsReduced (C ⧸ p.map (algebraMap S C))) :
    IsReduced C := by
  let ι := (Ideal.span {x}).minimalPrimes
  have : Finite ι := (Ideal.finite_minimalPrimes_of_isNoetherianRing S _).to_subtype
  have hp : ∀ i : ι, (i : Ideal S).IsPrime := fun i => i.2.1.1
  refine isReduced_of_forall_exists_mul_eq hx hxC (fun i : ι => (i : Ideal S)) hp ?_ ?_
    fun i => hred i.1 i.2
  · intro r hr
    by_contra hne
    have hr' : r ∉ Ideal.span {x} := fun h => by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
      exact hne ⟨a, by rw [← ha, mul_comm]⟩
    obtain ⟨P, -, -, hPmin, hPs⟩ := Singularity.exists_height_one_of_notMem_span_singleton hx hr'
    obtain ⟨u, hu, a, ha⟩ := hr ⟨P, hPmin⟩
    exact hPs u hu (Ideal.mem_span_singleton'.2 ⟨a, by rw [ha, mul_comm]⟩)
  · intro i
    have := hp i
    have := isDiscreteValuationRing_of_mem_minimalPrimes hx i.2
    exact exists_uniformizer_of_isDiscreteValuationRing hx

end Normal

end Singularity.Algebra
