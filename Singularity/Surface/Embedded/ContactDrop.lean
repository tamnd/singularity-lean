/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.Chart
import Singularity.Algebra.Regular
import Singularity.Surface.Embedded.Multiplicity
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# The order and the contact go down on the local rings of the blowup

This file proves two facts of Volume 4, Chapter 3 of the handbook (the embedded resolution of a curve on a surface) on the local rings of the chart `B = R[𝔪/x]` of the blowup of a regular local ring `R` of dimension `2` at its closed point. The first fact is Lemma 3.1.7, part 4: the strict transform of a curve of order `m` has order at most `m` at each point of the exceptional curve `E`. The second fact is Step 3 of the proof of Theorem 3.1.8: the contact of two components goes down by `1`.

Let `𝔪 = (x, y)` and let `Q` be a prime of `B` with `x ∈ Q`, that is, a point of `E` in the chart of `x`. Let `C = B_Q` be the local ring at `Q`. The ring `B` is the ring `Singularity.idealChart (maximalIdeal R) x` of the chart `Spec R[𝔪/x]` of the blowup scheme.

## Main results

* `Singularity.Algebra.div_pow_notMem_maximalIdeal_atPrime_pow_succ`: let `f ∈ 𝔪^m \ 𝔪^(m+1)`. Then the strict transform `f/x^m` is not in `𝔪_C^(m+1)`. So it has order at most `m` in `C` (Lemma 3.1.7, part 4).
* `Singularity.Algebra.blowupChart_atPrime_contact_add_one`: let `t = y/x ∈ Q` and `b ∈ 𝔪`. Then `ℓ_C(C/(t, b/x)) + 1 = ℓ_R(R/(y, b))`. Here `V(t)` is the strict transform of `V(y)` and `b/x` is the strict transform of `b` when `b` has order `1`. So the contact of the two strict transforms at `Q` is the old contact minus `1` (Theorem 3.1.8, Step 3).
* `Singularity.Algebra.algebraMap_quotient_span_atPrime_surjective` and `Singularity.Algebra.ker_algebraMap_quotient_span_atPrime`: the map `R → C/(t)` is surjective with kernel `(y)`. So `C/(t) ≅ R/(y)`.
* `Singularity.Algebra.quotient_span_right_of_dim_two` and `Singularity.Algebra.irreducible_mk_quotient_span_right_of_dim_two`: the ring `R/(y)` is a regular local ring of dimension `1`, so a discrete valuation ring, and the image of `x` is a uniformizer.
* `Singularity.Algebra.algebraMap_notMem_maximalIdeal_pow_of_totalDegree_le`: let `φ : B → κ[T]` be a surjective ring map with kernel in a prime `Q`. If `φ g ≠ 0` has degree at most `n`, then `g ∉ 𝔪_{B_Q}^(n+1)`.

## The proof

Order. By `Singularity.Algebra.blowupChartQuotientEquiv`, `B/(x) ≅ κ[T]` with `T = y/x`. Write `f = F(x, y)` with `F` a form of degree `m`, up to terms of higher degree. Then `f/x^m = F(1, T)` in `B`, and its image in `κ[T]` is a nonzero polynomial of degree at most `m`. It is not zero because `f ∉ 𝔪^(m+1)`. Suppose that `f/x^m ∈ 𝔪_C^(m+1)`. Then `s f/x^m ∈ Q^(m+1)` for some `s ∉ Q`. The ring `κ[T]` is a principal ideal domain, and the image of `Q` is a prime `(p)`. So `p^(m+1)` divides the image of `f/x^m`, and `p` is not a unit. This contradicts the degree bound.

Contact. Every `s ∉ Q` is congruent modulo `t` to an element `r` of `R`, because `B/(t) ≅ R/(y)`. Then `r` is a unit of `R`, since `x ∈ Q` and `t ∈ Q`. So `R → C/(t)` is surjective. Its kernel is `(y)`, because `r x^(k+1) = y b'` in `R` gives `r ∈ (y)` when `R/(y)` is a domain and `x ∉ (y)`. In `C` we have `b = x (b/x)`, and `x` is a uniformizer of the discrete valuation ring `C/(t) ≅ R/(y)`. Thus `ℓ(C/(t, b)) = ℓ(C/(t, b/x)) + 1`, and `ℓ(C/(t, b)) = ℓ(R/(y, b))`.

## What is not proved

The identification of the stalk of the blowup scheme at the image of `Q` with `B_Q` is not proved here. It follows from the open immersion `Singularity.Algebra.blowupSchemeChartι` and the stalks of an affine scheme, but this file works with the ring `B_Q`. The points of `E` in the other chart are covered by the same theorems with `x` and `y` exchanged, but this file does not state the exchange. The statements on the whole surface, the decrease of `τ` and of the number of triple points, and the conclusion of Theorem 3.1.8 on schemes are not proved. The order bound is proved for `dim R = 2` only, because the proof uses that `κ[T]` has one variable.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989, Theorem 14.4.
* [Har77] R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Section V.3.
-/

universe u

open IsLocalRing Ideal MvPolynomial

namespace Singularity.Algebra

/-! ### Polynomials in one variable over a field -/

section Degree

variable {K σ : Type*} [Field K]

/-- The total degree of `p^k` is `k` times the total degree of `p`. -/
theorem totalDegree_pow_of_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) (k : ℕ) :
    (p ^ k).totalDegree = k * p.totalDegree := by
  induction k with
  | zero => rw [pow_zero, zero_mul, totalDegree_one]
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hp) hp, ih, Nat.succ_mul]

/-- A nonzero polynomial that is not a unit has positive total degree. -/
theorem one_le_totalDegree_of_not_isUnit {p : MvPolynomial σ K} (hp0 : p ≠ 0)
    (hp : ¬IsUnit p) : 1 ≤ p.totalDegree := by
  by_contra h
  have h0 : p.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply hp
  rw [h0]
  refine IsUnit.map C (isUnit_iff_ne_zero.mpr fun hc => hp0 ?_)
  rw [h0, hc, map_zero]

/-- Let `φ : B → κ[T]` be a surjective ring map onto a polynomial ring in one variable over a field, and let `Q` be a prime of `B` that contains the kernel of `φ`. If `φ g ≠ 0` has degree at most `n`, then `g ∉ 𝔪^(n+1)` in `B_Q`. So the order of `g` in `B_Q` is at most `n` (Volume 4, Lemma 3.1.7, part 4 of the handbook). -/
theorem algebraMap_notMem_maximalIdeal_pow_of_totalDegree_le {B : Type*} [CommRing B]
    (φ : B →+* MvPolynomial (Fin 1) K) (hφ : Function.Surjective φ) (Q : Ideal B) [Q.IsPrime]
    (hQ : RingHom.ker φ ≤ Q) {g : B} (hg0 : φ g ≠ 0) {n : ℕ} (hgn : (φ g).totalDegree ≤ n) :
    algebraMap B (Localization.AtPrime Q) g ∉
      maximalIdeal (Localization.AtPrime Q) ^ (n + 1) := by
  have : IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
    IsPrincipalIdealRing.of_surjective (uniqueAlgEquiv K (Fin 1)).symm.toRingHom
      (uniqueAlgEquiv K (Fin 1)).symm.surjective
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl (Localization.AtPrime Q)]
  rintro ⟨s, hs, hsg⟩
  have hcomap : Ideal.comap φ (Q.map φ) = Q := by
    rw [Ideal.comap_map_of_surjective φ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr hQ
  have hq : (Q.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hQ
  have hs' : φ s ∉ Q.map φ := fun h => by
    have h' : s ∈ Ideal.comap φ (Q.map φ) := h
    rw [hcomap] at h'
    exact (Ideal.mem_primeCompl_iff.mp hs) h'
  have hmem : φ s * φ g ∈ (Q.map φ) ^ (n + 1) := by
    rw [← map_mul, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ hsg
  obtain ⟨p, hp⟩ : ∃ p, Ideal.span {p} = Q.map φ :=
    ⟨_, Submodule.IsPrincipal.span_singleton_generator (Q.map φ)⟩
  rw [← hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  rw [← hp] at hs' hq
  by_cases hp0 : p = 0
  · subst hp0
    rw [zero_pow (Nat.succ_ne_zero n), zero_dvd_iff, mul_eq_zero] at hmem
    rcases hmem with h | h
    · exact hs' (by rw [h]; exact Ideal.zero_mem _)
    · exact hg0 h
  · have hpp : Prime p := (Ideal.span_singleton_prime hp0).mp hq
    have hns : ¬p ∣ φ s := fun h => hs' (Ideal.mem_span_singleton.mpr h)
    have h1 := totalDegree_le_of_dvd_of_isDomain (hpp.pow_dvd_of_dvd_mul_left (n + 1) hns hmem) hg0
    rw [totalDegree_pow_of_ne_zero hp0] at h1
    have h2 := one_le_totalDegree_of_not_isUnit hp0 hpp.not_isUnit
    nlinarith

end Degree

variable {R : Type u} [CommRing R]

/-- The local ring `B_Q` of the chart `B = R[𝔪/x]` at a prime `Q` is a commutative ring. Instance search does not find this instance when it forms a quotient of `B_Q`, so this file adds it as a local instance. -/
noncomputable def commRingLocalizationAtPrimeBlowupChart [IsLocalRing R] (x : R)
    (Q : Ideal (blowupChart R x)) [Q.IsPrime] : CommRing (Localization.AtPrime Q) :=
  inferInstance

attribute [local instance] commRingLocalizationAtPrimeBlowupChart

/-! ### Strict transforms in the chart -/

section Chart

variable [IsLocalRing R]

/-- Let `x, y₁, ..., y_d` generate `𝔪`. For `b ∈ 𝔪`, the fraction `b/x` is a polynomial of degree at most `1` in the fractions `yᵢ/x`. -/
theorem exists_totalDegree_le_one_aeval_eq {d : ℕ} {x : R} {y : Fin d → R}
    (hg : maximalIdeal R = span (Set.range (Fin.cons x y : Fin (d + 1) → R))) {b : R}
    (hb : b ∈ maximalIdeal R) :
    ∃ G : MvPolynomial (Fin d) R, G.totalDegree ≤ 1 ∧
      aeval (fun i => algebraMap R (Localization.Away x) (y i) *
        IsLocalization.Away.invSelf x) G =
        algebraMap R (Localization.Away x) b * IsLocalization.Away.invSelf x := by
  rw [hg] at hb
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hb
  refine ⟨C (c 0) + ∑ j, C (c j.succ) * X j, ?_, ?_⟩
  · exact (totalDegree_add _ _).trans (max_le ((totalDegree_C _).le.trans zero_le_one)
      (totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
        simp only [totalDegree_C, totalDegree_X, zero_add, le_refl])))
  · symm
    simp only [Fin.sum_univ_succ, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, map_add, map_sum,
      map_mul, aeval_C, aeval_X, add_mul, Finset.sum_mul]
    rw [mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Let `x, y₁, ..., y_d` generate `𝔪`. For `f ∈ 𝔪^n`, the strict transform `f/x^n` is a polynomial of degree at most `n` in the fractions `yᵢ/x`. -/
theorem exists_totalDegree_le_aeval_eq {d : ℕ} {x : R} {y : Fin d → R}
    (hg : maximalIdeal R = span (Set.range (Fin.cons x y : Fin (d + 1) → R))) {n : ℕ} {f : R}
    (hf : f ∈ maximalIdeal R ^ n) :
    ∃ F : MvPolynomial (Fin d) R, F.totalDegree ≤ n ∧
      aeval (fun i => algebraMap R (Localization.Away x) (y i) *
        IsLocalization.Away.invSelf x) F =
        algebraMap R (Localization.Away x) f * IsLocalization.Away.invSelf x ^ n := by
  induction n generalizing f with
  | zero => exact ⟨C f, (totalDegree_C f).le, by rw [aeval_C, pow_zero, mul_one]⟩
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨F, hF, hFa⟩ := ih ha
      obtain ⟨G, hG, hGb⟩ := exists_totalDegree_le_one_aeval_eq hg hb
      refine ⟨F * G, (totalDegree_mul F G).trans (by omega), ?_⟩
      simp only [map_mul]
      rw [hFa, hGb]
      ring
    · obtain ⟨F, hF, hFa⟩ := ha
      obtain ⟨G, hG, hGb⟩ := hb
      refine ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), ?_⟩
      simp only [map_add]
      rw [hFa, hGb, add_mul]

/-- If `𝔪 = (x, y)`, then `𝔪` is generated by the pair `Fin.cons x (fun _ => y)` of the presentation of the chart. -/
theorem maximalIdeal_eq_span_range_cons {x y : R} (hg : maximalIdeal R = span {x, y}) :
    maximalIdeal R = span (Set.range (Fin.cons x (fun _ : Fin 1 => y) : Fin (1 + 1) → R)) := by
  rw [Fin.range_cons, Set.range_const, hg]

/-- In the chart `R[𝔪/x]`, each `a ∈ 𝔪` is `x` times `a/x`. -/
theorem algebraMap_eq_mul_div {x a : R} (ha : a ∈ maximalIdeal R) :
    algebraMap R (blowupChart R x) a =
      algebraMap R (blowupChart R x) x * ⟨_, div_mem_blowupChart ha⟩ := by
  apply Subtype.ext
  change algebraMap R (Localization.Away x) a = algebraMap R (Localization.Away x) x *
    (algebraMap R (Localization.Away x) a * IsLocalization.Away.invSelf x)
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

/-- Let `𝔪 = (x, y)` and `t = y/x`. Then the map `R → R[𝔪/x]/(t)` is surjective. -/
theorem algebraMap_quotient_span_div_surjective {x y : R}
    (hg : maximalIdeal R = span (Set.range (Fin.cons x (fun _ : Fin 1 => y) : Fin (1 + 1) → R)))
    (hy : y ∈ maximalIdeal R) :
    Function.Surjective (algebraMap R (blowupChart R x ⧸
      span {(⟨_, div_mem_blowupChart hy⟩ : blowupChart R x)})) := by
  have hy' : ∀ i : Fin 1, (fun _ : Fin 1 => y) i ∈ maximalIdeal R := fun _ => hy
  have hext : (Ideal.Quotient.mkₐ R
      (span {(⟨_, div_mem_blowupChart hy⟩ : blowupChart R x)})).comp (blowupChartAeval x hy') =
      (Algebra.ofId R _).comp (aeval (0 : Fin 1 → R)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, blowupChartAeval, aeval_X, aeval_X, Pi.zero_apply,
      map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)
  intro w
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨F, rfl⟩ := blowupChartAeval_surjective hg z
  refine ⟨aeval (0 : Fin 1 → R) F, ?_⟩
  have h := AlgHom.congr_fun hext F
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply] at h
  exact h.symm

/-- Let `t = y/x` and let `Q` be a prime of `R[𝔪/x]` with `x, t ∈ Q`. If `R → R[𝔪/x]/(t)` is surjective, then each `s ∉ Q` is congruent modulo `t` to a unit of `R`. -/
theorem exists_isUnit_sub_mem_span_div {x y : R} (hy : y ∈ maximalIdeal R)
    (hS : Function.Surjective (algebraMap R (blowupChart R x ⧸
      span {(⟨_, div_mem_blowupChart hy⟩ : blowupChart R x)})))
    {Q : Ideal (blowupChart R x)} (hxQ : algebraMap R (blowupChart R x) x ∈ Q)
    (htQ : (⟨_, div_mem_blowupChart hy⟩ : blowupChart R x) ∈ Q) {s : blowupChart R x}
    (hs : s ∉ Q) :
    ∃ r : R, IsUnit r ∧ ∃ β : blowupChart R x,
      β * ⟨_, div_mem_blowupChart hy⟩ = algebraMap R (blowupChart R x) r - s := by
  obtain ⟨r, hr⟩ := hS (Ideal.Quotient.mk _ s)
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] at hr
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hr
  refine ⟨r, ?_, β, hβ⟩
  rw [← notMem_maximalIdeal]
  intro hm
  apply hs
  have h1 : algebraMap R (blowupChart R x) r ∈ Q := by
    rw [algebraMap_eq_mul_div hm]
    exact Q.mul_mem_right _ hxQ
  have h2 : algebraMap R (blowupChart R x) r - s ∈ Q := by
    rw [← hβ]
    exact Q.mul_mem_left _ htQ
  have h3 := Q.sub_mem h1 h2
  rwa [sub_sub_cancel] at h3

/-- Let `t = y/x`. If `R/(y)` is a domain and `x ∉ (y)`, then an element `r` of `R` with `r ∈ t R[𝔪/x]` is in `(y)`. -/
theorem mem_span_of_algebraMap_mem_span_div [IsDomain R] {x y : R} (hx : x ∈ maximalIdeal R)
    (hy : y ∈ maximalIdeal R) [IsDomain (R ⧸ span {y})]
    (hxy : Ideal.Quotient.mk (span {y}) x ≠ 0) {r : R}
    (hr : algebraMap R (blowupChart R x) r ∈
      span {(⟨_, div_mem_blowupChart hy⟩ : blowupChart R x)}) : r ∈ span {y} := by
  have hx0 : x ≠ 0 := fun h => hxy (by rw [h, map_zero])
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hr
  have hz' := congrArg Subtype.val hz
  change (z : Localization.Away x) * (algebraMap R (Localization.Away x) y *
    IsLocalization.Away.invSelf x) = algebraMap R (Localization.Away x) r at hz'
  obtain ⟨k, b, -, hzb⟩ := (mem_blowupChart_iff hx).mp z.2
  have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away x) x
  have heq : algebraMap R (Localization.Away x) (x ^ (k + 1) * r) =
      algebraMap R (Localization.Away x) (y * b) := by
    rw [map_mul, map_mul, map_pow]
    linear_combination (-(algebraMap R (Localization.Away x) x ^ (k + 1))) * hz' +
      (algebraMap R (Localization.Away x) y * (z : Localization.Away x) *
        algebraMap R (Localization.Away x) x ^ k) * h1 +
      algebraMap R (Localization.Away x) y * hzb
  have h2 := algebraMap_away_injective hx0 heq
  have h3 : Ideal.Quotient.mk (span {y}) (x ^ (k + 1) * r) = 0 := by
    rw [h2, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul]
  rw [map_mul, map_pow, mul_eq_zero] at h3
  rcases h3 with h | h
  · exact absurd h (pow_ne_zero _ hxy)
  · exact Ideal.Quotient.eq_zero_iff_mem.mp h

private theorem mul_sub_eq_of_unit_aux {A : Type*} [CommRing A] {a c s t r r' α β ρ : A}
    (hc : c * s = a) (hα : α * t = r - a) (hβ : β * t = r' - s) (hρ : r' * ρ = 1) :
    (α - β * (r * ρ)) * t = s * (r * ρ - c) := by
  linear_combination hα - (r * ρ) * hβ + hc - r * hρ

/-- Let `𝔪 = (x, y)`, `t = y/x`, and let `Q` be a prime of `B = R[𝔪/x]` with `x, t ∈ Q`. Then the map `R → B_Q/(t)` is surjective. -/
theorem algebraMap_quotient_span_atPrime_surjective {x y : R}
    (hg : maximalIdeal R = span (Set.range (Fin.cons x (fun _ : Fin 1 => y) : Fin (1 + 1) → R)))
    (hy : y ∈ maximalIdeal R) (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (hxQ : algebraMap R (blowupChart R x) x ∈ Q)
    (htQ : (⟨_, div_mem_blowupChart hy⟩ : blowupChart R x) ∈ Q) :
    Function.Surjective (algebraMap R (Localization.AtPrime Q ⧸
      span {(algebraMap (blowupChart R x) (Localization.AtPrime Q)
        ⟨_, div_mem_blowupChart hy⟩)})) := by
  have hS := algebraMap_quotient_span_div_surjective hg hy
  intro w
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨⟨a, s⟩, hc⟩ := IsLocalization.surj Q.primeCompl c
  dsimp only at hc
  obtain ⟨r, hα⟩ := hS (Ideal.Quotient.mk _ a)
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] at hα
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp hα
  obtain ⟨r', hr', β, hβ⟩ := exists_isUnit_sub_mem_span_div hy hS hxQ htQ
    (Ideal.mem_primeCompl_iff.mp s.2)
  obtain ⟨ρ, hρ⟩ := hr'.exists_right_inv
  refine ⟨r * ρ, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq,
    ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (Localization.AtPrime Q) s),
    IsScalarTower.algebraMap_apply R (blowupChart R x) (Localization.AtPrime Q)]
  refine Ideal.mem_span_singleton'.mpr ⟨algebraMap (blowupChart R x) (Localization.AtPrime Q)
    (α - β * algebraMap R (blowupChart R x) (r * ρ)), ?_⟩
  have hα' := congrArg (algebraMap (blowupChart R x) (Localization.AtPrime Q)) hα
  have hβ' := congrArg (algebraMap (blowupChart R x) (Localization.AtPrime Q)) hβ
  rw [map_mul, map_sub] at hα' hβ'
  have hρ' : algebraMap (blowupChart R x) (Localization.AtPrime Q)
      (algebraMap R (blowupChart R x) r') *
      algebraMap (blowupChart R x) (Localization.AtPrime Q)
        (algebraMap R (blowupChart R x) ρ) = 1 := by
    rw [← map_mul, ← map_mul, hρ, map_one, map_one]
  simp only [map_sub, map_mul]
  exact mul_sub_eq_of_unit_aux hc hα' hβ' hρ'

/-- Let `𝔪 = (x, y)`, `t = y/x`, and let `Q` be a prime of `B = R[𝔪/x]` with `x, t ∈ Q`. If `R` and `R/(y)` are domains and `x ∉ (y)`, then the kernel of `R → B_Q/(t)` is `(y)`. -/
theorem ker_algebraMap_quotient_span_atPrime [IsDomain R] {x y : R}
    (hg : maximalIdeal R = span (Set.range (Fin.cons x (fun _ : Fin 1 => y) : Fin (1 + 1) → R)))
    (hy : y ∈ maximalIdeal R) [IsDomain (R ⧸ span {y})]
    (hxy : Ideal.Quotient.mk (span {y}) x ≠ 0) (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (hxQ : algebraMap R (blowupChart R x) x ∈ Q)
    (htQ : (⟨_, div_mem_blowupChart hy⟩ : blowupChart R x) ∈ Q) :
    RingHom.ker (algebraMap R (Localization.AtPrime Q ⧸
      span {(algebraMap (blowupChart R x) (Localization.AtPrime Q)
        ⟨_, div_mem_blowupChart hy⟩)})) = span {y} := by
  have hx : x ∈ maximalIdeal R := by
    rw [hg]
    exact Ideal.subset_span ⟨0, rfl⟩
  have hx0 : x ≠ 0 := fun h => hxy (by rw [h, map_zero])
  have := isDomain_blowupChart hx0
  have hS := algebraMap_quotient_span_div_surjective hg hy
  apply le_antisymm
  · intro r hr
    rw [RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem,
      IsScalarTower.algebraMap_apply R (blowupChart R x) (Localization.AtPrime Q)] at hr
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨⟨a, s⟩, hcs⟩ := IsLocalization.surj Q.primeCompl c
    dsimp only at hcs
    obtain ⟨r', hr', β, hβ⟩ := exists_isUnit_sub_mem_span_div hy hS hxQ htQ
      (Ideal.mem_primeCompl_iff.mp s.2)
    obtain ⟨ρ, hρ⟩ := hr'.exists_right_inv
    have h1 : a * ⟨_, div_mem_blowupChart hy⟩ = s * algebraMap R (blowupChart R x) r := by
      apply IsLocalization.injective (Localization.AtPrime Q)
        (Ideal.primeCompl_le_nonZeroDivisors Q)
      rw [map_mul, map_mul, ← hcs, ← hc]
      ring
    have h2 : algebraMap R (blowupChart R x) (r * r') ∈
        span {(⟨_, div_mem_blowupChart hy⟩ : blowupChart R x)} := by
      refine Ideal.mem_span_singleton'.mpr ⟨a + algebraMap R (blowupChart R x) r * β, ?_⟩
      rw [map_mul]
      linear_combination h1 + algebraMap R (blowupChart R x) r * hβ
    have h3 := mem_span_of_algebraMap_mem_span_div hx hy hxy h2
    have h4 : r = r * r' * ρ := by rw [mul_assoc, hρ, mul_one]
    rw [h4]
    exact Ideal.mul_mem_right _ _ h3
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem,
      IsScalarTower.algebraMap_apply R (blowupChart R x) (Localization.AtPrime Q),
      algebraMap_eq_mul_div hy, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end Chart

/-! ### The length of a quotient by the strict transform -/

section Length

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Let `e : S/(t) ≅ A/(v)` be an isomorphism of `A`-algebras. Then `ℓ_S(S/(t, z))` is the length of `(A/(v))/(e z)` over `A/(v)`. -/
theorem length_quotient_sup_span_eq_of_algEquiv {t : S} {v : A}
    (e : (S ⧸ span {t}) ≃ₐ[A] (A ⧸ span {v})) (z : S) :
    Module.length S (S ⧸ (span {t} ⊔ span {z})) =
      Module.length (A ⧸ span {v}) ((A ⧸ span {v}) ⧸ span {e (Ideal.Quotient.mk _ z)}) := by
  have hD : Function.Surjective (algebraMap A (A ⧸ span {v})) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  have hS : Function.Surjective (algebraMap A (S ⧸ span {t})) := by
    intro w
    obtain ⟨a, ha⟩ := hD (e w)
    exact ⟨a, e.injective (by rw [AlgEquiv.commutes, ha])⟩
  rw [length_quotient_sup_eq_length_quotient_map, Ideal.map_span, Set.image_singleton,
    ← Module.length_eq_of_surjective (S := A) hS, ← Module.length_eq_of_surjective (S := A) hD]
  exact (Ideal.quotientEquivAlg (span {Ideal.Quotient.mk (span {t}) z})
    (span {e (Ideal.Quotient.mk (span {t}) z)}) e
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)).toLinearEquiv.length_eq

/-- **The contact goes down by `1`**, abstract form. Let `e : S/(t) ≅ A/(v)` be an isomorphism of `A`-algebras, where `A/(v)` is a discrete valuation ring with uniformizer `u`. Let `b = u b'` in `S`. Then `ℓ_S(S/(t, b')) + 1 = ℓ_A(A/(v, b))` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem length_quotient_sup_span_add_one_of_algEquiv {t : S} {v : A}
    [IsDomain (A ⧸ span {v})] [IsDiscreteValuationRing (A ⧸ span {v})]
    (e : (S ⧸ span {t}) ≃ₐ[A] (A ⧸ span {v})) {u b : A} {b' : S}
    (hu : Irreducible (Ideal.Quotient.mk (span {v}) u))
    (hb : algebraMap A S b = algebraMap A S u * b') :
    Module.length S (S ⧸ (span {t} ⊔ span {b'})) + 1 =
      Module.length A (A ⧸ (span {v} ⊔ span {b})) := by
  have key : ∀ r : A, e (Ideal.Quotient.mk (span {t}) (algebraMap A S r)) =
      Ideal.Quotient.mk (span {v}) r := fun r => by
    rw [Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes, Ideal.Quotient.algebraMap_eq]
  have hb2 : Ideal.Quotient.mk (span {v}) b =
      Ideal.Quotient.mk (span {v}) u * e (Ideal.Quotient.mk (span {t}) b') := by
    have h := congrArg (fun w => e (Ideal.Quotient.mk (span {t}) w)) hb
    simp only [map_mul, key] at h
    exact h
  rw [length_quotient_sup_span_eq_of_algEquiv e, length_quotient_sup_eq_length_quotient_map
    (span {v}) (span {b}), Ideal.map_span, Set.image_singleton, hb2,
    length_quotient_span_mul_irreducible hu]

end Length

/-! ### A regular local ring of dimension 2 -/

section DimTwo

variable [IsRegularLocalRing R]

/-- Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`. Then `y ∉ 𝔪²`. -/
theorem notMem_maximalIdeal_sq_of_span_pair_right (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) : y ∉ maximalIdeal R ^ 2 := by
  have hd' : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hd]
    norm_num
  have h := notMem_maximalIdeal_sq_of_span hd' (maximalIdeal_eq_span_range_cons hg) (Fin.succ 0)
  rwa [Fin.cons_succ] at h

/-- Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`. Then `R/(y)` is a regular local ring of dimension `1`, that is, a discrete valuation ring. -/
theorem quotient_span_right_of_dim_two (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) :
    IsRegularLocalRing (R ⧸ span {y}) ∧ ringKrullDim (R ⧸ span {y}) = 1 := by
  have hd' : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hd]
    norm_num
  have hym : y ∈ maximalIdeal R := by
    rw [hg]
    exact Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  obtain ⟨hreg, hdim⟩ :=
    quotient_span_singleton hym (notMem_maximalIdeal_sq_of_span_pair_right hd hg)
  refine ⟨hreg, ?_⟩
  have := hreg
  obtain ⟨k, hk⟩ := exists_ringKrullDim_eq_natCast (R ⧸ span {y})
  rw [hk, hd'] at hdim
  have h2 : k + 1 = 1 + 1 := by exact_mod_cast hdim
  rw [hk, show k = 1 by omega, Nat.cast_one]

/-- Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`. Then the image of `x` is a uniformizer of the discrete valuation ring `R/(y)`. -/
theorem irreducible_mk_quotient_span_right_of_dim_two (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) : Irreducible (Ideal.Quotient.mk (span {y}) x) := by
  obtain ⟨hreg, hdim⟩ := quotient_span_right_of_dim_two hd hg
  have := hreg
  have := isDomain_of_isRegularLocalRing (R ⧸ span {y})
  have := (isRegularLocalRing_iff_isDiscreteValuationRing hdim).mp hreg
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, maximalIdeal_quotient_eq_map, hg,
    Ideal.map_span, Set.image_pair, Ideal.Quotient.mk_singleton_self, Set.pair_comm,
    Ideal.span_insert_zero]

/-- The image of `blowupChartAeval x hy F` under `R[𝔪/x]/(x) ≅ κ[T₁, ..., T_d]` is the reduction of `F` modulo `𝔪`. -/
theorem blowupChartQuotientEquiv_mk_blowupChartAeval {d : ℕ} (hd : ringKrullDim R = (d + 1 : ℕ))
    {x : R} {y : Fin d → R}
    (hg : maximalIdeal R = span (Set.range (Fin.cons x y : Fin (d + 1) → R)))
    (hy : ∀ i, y i ∈ maximalIdeal R) (F : MvPolynomial (Fin d) R) :
    blowupChartQuotientEquiv hd hg (Ideal.Quotient.mk _ (blowupChartAeval x hy F)) =
      MvPolynomial.map (residue R) F := by
  have hs : Function.Surjective (blowupChartQuotientHom x hy) :=
    Ideal.Quotient.mk_surjective.comp (blowupChartAeval_surjective hg)
  have h1 : Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x})
      (blowupChartAeval x hy F) =
      RingHom.quotientKerEquivOfSurjective hs (Ideal.Quotient.mk _ F) :=
    (RingHom.quotientKerEquivOfSurjective_apply_mk hs F).symm
  rw [h1]
  change ((Ideal.quotEquivOfEq (ker_blowupChartQuotientHom hd hg hy)).trans
    (RingHom.quotientKerEquivOfSurjective
      (MvPolynomial.map_surjective (residue R) residue_surjective)))
    ((RingHom.quotientKerEquivOfSurjective hs).symm
      (RingHom.quotientKerEquivOfSurjective hs (Ideal.Quotient.mk _ F))) = _
  rw [RingEquiv.symm_apply_apply, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- **The order of the strict transform is at most `m`** (Volume 4, Lemma 3.1.7, part 4 of the handbook). Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`, and let `f ∈ 𝔪^m \ 𝔪^(m+1)`. Let `Q` be a prime of the chart `B = R[𝔪/x]` with `x ∈ Q`, that is, a point of the exceptional curve. Then the strict transform `f/x^m` is not in `𝔪^(m+1)` in the local ring `B_Q`. -/
theorem div_pow_notMem_maximalIdeal_atPrime_pow_succ (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) {n : ℕ} {f : R} (hf : f ∈ maximalIdeal R ^ n)
    (hfn : f ∉ maximalIdeal R ^ (n + 1)) (Q : Ideal (blowupChart R x)) [Q.IsPrime]
    (hxQ : algebraMap R (blowupChart R x) x ∈ Q) :
    algebraMap (blowupChart R x) (Localization.AtPrime Q) ⟨_, div_pow_mem_blowupChart n hf⟩ ∉
      maximalIdeal (Localization.AtPrime Q) ^ (n + 1) := by
  have hd' : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hd]
    norm_num
  have hg' := maximalIdeal_eq_span_range_cons hg
  have hx : x ∈ maximalIdeal R := by
    rw [hg]
    exact Ideal.subset_span (Set.mem_insert x _)
  have hy : ∀ i : Fin 1, (fun _ : Fin 1 => y) i ∈ maximalIdeal R := fun _ => by
    rw [hg]
    exact Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := notMem_maximalIdeal_sq_of_span hd' hg' 0
    rw [Fin.cons_zero, h] at h0
    exact h0 (Ideal.zero_mem _)
  have := isDomain_of_isRegularLocalRing R
  obtain ⟨e, he⟩ : ∃ e, e = blowupChartQuotientEquiv hd' hg' := ⟨_, rfl⟩
  obtain ⟨F, hF, hFa⟩ := exists_totalDegree_le_aeval_eq hg' hf
  have hFB : blowupChartAeval x hy F = ⟨_, div_pow_mem_blowupChart n hf⟩ :=
    Subtype.ext ((coe_blowupChartAeval x hy F).trans hFa)
  have hsurj : Function.Surjective (e.toRingHom.comp (Ideal.Quotient.mk _)) := fun w => by
    obtain ⟨z, hz⟩ := e.surjective w
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨c, hz⟩
  refine algebraMap_notMem_maximalIdeal_pow_of_totalDegree_le
    (e.toRingHom.comp (Ideal.Quotient.mk _)) hsurj Q ?_ ?_ ?_
  · intro z hz
    rw [RingHom.mem_ker] at hz
    have hz' : Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x}) z = 0 :=
      e.injective (by rw [map_zero]; exact hz)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hz'
    obtain ⟨a, rfl⟩ := hz'
    exact Q.mul_mem_left a hxQ
  · intro h0
    have h0' : Ideal.Quotient.mk (span {algebraMap R (blowupChart R x) x})
        (⟨_, div_pow_mem_blowupChart n hf⟩ : blowupChart R x) = 0 :=
      e.injective (by rw [map_zero]; exact h0)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0'
    obtain ⟨z, hz⟩ := h0'
    have hz' := congrArg Subtype.val hz
    change (z : Localization.Away x) * algebraMap R (Localization.Away x) x =
      algebraMap R (Localization.Away x) f * IsLocalization.Away.invSelf x ^ n at hz'
    obtain ⟨k, b, hb, hzb⟩ := (mem_blowupChart_iff hx).mp z.2
    have h1 : algebraMap R (Localization.Away x) x ^ n * IsLocalization.Away.invSelf x ^ n = 1 := by
      rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    have heq : algebraMap R (Localization.Away x) (x ^ k * f) =
        algebraMap R (Localization.Away x) (x ^ (n + 1) * b) := by
      rw [map_mul, map_mul, map_pow, map_pow]
      linear_combination algebraMap R (Localization.Away x) x ^ (n + 1) * hzb -
        (algebraMap R (Localization.Away x) x ^ n * algebraMap R (Localization.Away x) x ^ k) * hz' -
        (algebraMap R (Localization.Away x) x ^ k * algebraMap R (Localization.Away x) f) * h1
    have hv := algebraMap_away_injective hx0 heq
    have hv' : x ^ k * f ∈ maximalIdeal R ^ (n + 1 + k) := by
      rw [hv, pow_add (maximalIdeal R)]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (n + 1)) hb
    exact hfn (mem_pow_of_pow_mul_mem_pow_add_of_span hd' hg' (k := n + 1) (n := k)
      (by rw [Fin.cons_zero]; exact hv'))
  · have h3 : (e (Ideal.Quotient.mk _ (blowupChartAeval x hy F))).totalDegree ≤ n := by
      rw [he, blowupChartQuotientEquiv_mk_blowupChartAeval]
      have h4 : (MvPolynomial.map (residue R) F).totalDegree ≤ F.totalDegree :=
        Finset.sup_mono (support_map_subset (residue R) F)
      exact h4.trans hF
    rw [hFB] at h3
    exact h3

/-- **The contact goes down by `1` on the local ring of the blowup** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `R` be a regular local ring of dimension `2` with `𝔪 = (x, y)`. Let `t = y/x` and let `Q` be a prime of the chart `B = R[𝔪/x]` with `x, t ∈ Q`, that is, the point where the strict transform `V(t)` of `V(y)` meets the exceptional curve. Let `C = B_Q`. Then for each `b ∈ 𝔪`, `ℓ_C(C/(t, b/x)) + 1 = ℓ_R(R/(y, b))`. -/
theorem blowupChart_atPrime_contact_add_one (hd : ringKrullDim R = 2) {x y : R}
    (hg : maximalIdeal R = span {x, y}) (hy : y ∈ maximalIdeal R) (Q : Ideal (blowupChart R x))
    [Q.IsPrime] (hxQ : algebraMap R (blowupChart R x) x ∈ Q)
    (htQ : (⟨_, div_mem_blowupChart hy⟩ : blowupChart R x) ∈ Q) {b : R}
    (hb : b ∈ maximalIdeal R) :
    Module.length (Localization.AtPrime Q) (Localization.AtPrime Q ⧸
      (span {(algebraMap (blowupChart R x) (Localization.AtPrime Q) ⟨_, div_mem_blowupChart hy⟩)} ⊔
        span {(algebraMap (blowupChart R x) (Localization.AtPrime Q)
          ⟨_, div_mem_blowupChart hb⟩)})) + 1 =
      Module.length R (R ⧸ (span {y} ⊔ span {b})) := by
  have hg' := maximalIdeal_eq_span_range_cons hg
  have := isDomain_of_isRegularLocalRing R
  obtain ⟨hreg, hdim⟩ := quotient_span_right_of_dim_two hd hg
  have := hreg
  have := isDomain_of_isRegularLocalRing (R ⧸ span {y})
  have := (isRegularLocalRing_iff_isDiscreteValuationRing hdim).mp hreg
  have hu := irreducible_mk_quotient_span_right_of_dim_two hd hg
  have hsurj : Function.Surjective (Algebra.ofId R (Localization.AtPrime Q ⧸
      span {(algebraMap (blowupChart R x) (Localization.AtPrime Q)
        ⟨_, div_mem_blowupChart hy⟩)})) :=
    algebraMap_quotient_span_atPrime_surjective hg' hy Q hxQ htQ
  have hker : RingHom.ker (Algebra.ofId R (Localization.AtPrime Q ⧸
      span {(algebraMap (blowupChart R x) (Localization.AtPrime Q)
        ⟨_, div_mem_blowupChart hy⟩)})) = span {y} :=
    ker_algebraMap_quotient_span_atPrime hg' hy hu.ne_zero Q hxQ htQ
  refine length_quotient_sup_span_add_one_of_algEquiv
    ((Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.trans
      (Ideal.quotientEquivAlgOfEq R hker)) hu ?_
  rw [IsScalarTower.algebraMap_apply R (blowupChart R x) (Localization.AtPrime Q) b,
    algebraMap_eq_mul_div hb, map_mul,
    ← IsScalarTower.algebraMap_apply R (blowupChart R x) (Localization.AtPrime Q) x]

end DimTwo

end Singularity.Algebra
