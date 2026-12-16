/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Singularity.Algebra.AnalyticallyUnramifiedCriterion
import Singularity.Frames.ClassChart
import Singularity.Frames.WallDegree
import Singularity.Frames.WallIntegral

/-!
# Homogeneous monomials of a log chart

This file proves step 1 of part (A) of item PC.4s.3c of issue #1432 (comment 7629060048): at a
homogeneous prime `y` of a graded Noetherian `D ⊆ F[t, t⁻¹]` with `D_y` integrally closed, every
log chart of `D_y` for an ideal `π` with `√π = √(J D_y)`, `J` homogeneous, can be twisted by units
into a homogeneous chart (`HomChart`).

**Gauss lemma** (`IsGraded.le_addVal_component`). Let `q` be a homogeneous prime of `D` with `D_q`
a discrete valuation ring of valuation `v`. Then `v(f_n t^n) ≥ v(f)` for every component. If not,
take `s ∉ q` with `s f ∈ q^k`, `k = v(f)`, and let `f_b t^b` be the component of least weight
among those of least value `μ < k`, and `s_a t^a` the component of least weight outside `q`. The
component of weight `a + b` of `s f` is `s_a f_b` plus terms of value `> μ`, so it has value `μ`,
against the homogeneity of `q^k` (`IsGraded.isHomogeneousPrime_pow`).

**Homogeneous height one primes** (`IsGraded.isHomogeneousPrime_of_le`). A prime `q` with `D_q` a
discrete valuation ring that contains a nonzero homogeneous ideal is homogeneous: its homogeneous
core is a nonzero prime of `D_q`, hence maximal.

**Homogeneous generators** (`exists_associated_of_component_mem`, `component_mem_span`). The
monomial `b = e^a`, `a ≠ 0`, lies only in primes of `D_y` containing `J`. So each height one prime
`P` over `b` contracts to a homogeneous prime of `D`, and the Gauss lemma in `(D_y)_P` with the
height one test (`Singularity.exists_height_one_of_notMem_span_singleton`) shows that the
components of an element of `b D_y` lie in `b D_y`. Writing `b = f / s`, the components give
`f_n t^n = u_n b` with `∑ u_n = s` a unit, so some `f_n t^n` is associated to `b`.

**Twisting** (`twistChart`, `exists_homMono`). Choose such generators `κ_a t^(d_a)` for all `a`,
and a basis `p_i - p'_i` of `ℤ^r` with `p_i, p'_i ∈ Q`. The map `c ↦ ∑ c_i (g(p_i) - g(p'_i))`
into `F^× × ℤ` is additive, and its value at `a ∈ Q` is a quotient of two products of generators,
a fraction associated to `e^a` (`isFrac_div_of_associated`). The chart with these monomials has
the same ideals, so `exists_homChart` applies.

## Main results

* `Singularity.WallQuotient.IsGraded.le_addVal_component`: the Gauss lemma for homogeneous
  primes.
* `Singularity.WallQuotient.IsGraded.isHomogeneousPrime_of_le`: a prime with a discrete valuation
  ring as local ring over a nonzero homogeneous ideal is homogeneous.
* `Singularity.WallQuotient.twistChart`: a log chart with monomials twisted by units.
* `Singularity.WallQuotient.exists_homChart_of_isHomogeneousPrime`: a homogeneous chart at every
  homogeneous prime with an integrally closed local ring, for an ideal with homogeneous radical.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial IsLocalRing IsDiscreteValuationRing

namespace Singularity.WallQuotient

variable {F : Type*} [Field F]

section Homogeneous

variable {D : Subring F[T;T⁻¹]}

theorem IsGraded.eq_sum_component (hD : IsGraded D) (x : D) :
    x = ∑ n ∈ (x : F[T;T⁻¹]).coeff.support, hD.component x n :=
  Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (sum_components _).symm)

theorem IsGraded.component_eq_zero (hD : IsGraded D) {x : D} {n : ℤ}
    (hn : n ∉ (x : F[T;T⁻¹]).coeff.support) : hD.component x n = 0 :=
  Subtype.ext (by rw [hD.coe_component, Finsupp.notMem_support_iff.1 hn, map_zero, zero_mul]; rfl)

/-- The component of weight `n` of a product. -/
theorem IsGraded.component_mul (hD : IsGraded D) (x z : D) (n : ℤ) :
    hD.component (x * z) n =
      ∑ j ∈ (x : F[T;T⁻¹]).coeff.support, hD.component x j * hD.component z (n - j) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum, hD.coe_component, MulMemClass.coe_mul]
  exact C_coeff_mul_mul_T (x : F[T;T⁻¹]) z n

theorem IsHomogeneousPrime.component_mem {I : Ideal D} (hI : IsHomogeneousPrime D I)
    (hD : IsGraded D) {x : D} (hx : x ∈ I) (n : ℤ) : hD.component x n ∈ I :=
  hI x hx n (hD x x.2 n)

theorem homCore_mono {I I' : Ideal D} (h : I ≤ I') : homCore D I ≤ homCore D I' :=
  Ideal.span_mono fun _ hx => ⟨h hx.1, hx.2⟩

theorem IsGraded.le_homCore (hD : IsGraded D) {I : Ideal D} (hI : IsHomogeneousPrime D I) :
    I ≤ homCore D I := by
  intro x hx
  rw [hD.eq_sum_component x]
  exact Ideal.sum_mem _ fun n _ => mem_homCore_of_mem (hI.component_mem hD hx n)
    (hD.coe_component x n)

theorem IsGraded.isHomogeneousPrime_of_le_homCore (hD : IsGraded D) {I : Ideal D}
    (h : I ≤ homCore D I) : IsHomogeneousPrime D I := by
  rw [le_antisymm h (homCore_le I)]
  exact hD.isHomogeneousPrime_homCore I

/-- A product of homogeneous ideals is homogeneous. -/
theorem IsGraded.isHomogeneousPrime_mul (hD : IsGraded D) {I I' : Ideal D}
    (hI : IsHomogeneousPrime D I) (hI' : IsHomogeneousPrime D I') :
    IsHomogeneousPrime D (I * I') := by
  refine hD.isHomogeneousPrime_of_le_homCore ?_
  calc I * I' ≤ homCore D I * homCore D I' :=
        Ideal.mul_mono (hD.le_homCore hI) (hD.le_homCore hI')
    _ ≤ homCore D (I * I') := by
      simp only [homCore, Ideal.span_mul_span]
      refine Ideal.span_mono ?_
      rintro _ ⟨x, ⟨hx, κ, n, hxn⟩, x', ⟨hx', κ', n', hxn'⟩, rfl⟩
      exact ⟨Ideal.mul_mem_mul hx hx', κ * κ', n + n', by
        rw [MulMemClass.coe_mul, hxn, hxn', C_mul_T_mul_C_mul_T]⟩

theorem IsGraded.isHomogeneousPrime_pow (hD : IsGraded D) {I : Ideal D}
    (hI : IsHomogeneousPrime D I) : ∀ k : ℕ, IsHomogeneousPrime D (I ^ k)
  | 0 => by
    rw [pow_zero, Ideal.one_eq_top]
    exact fun _ _ _ _ => Submodule.mem_top
  | k + 1 => by
    rw [pow_succ]
    exact hD.isHomogeneousPrime_mul (hD.isHomogeneousPrime_pow hI k) hI

end Homogeneous

section Gauss

variable {D : Subring F[T;T⁻¹]} {q : Ideal D} [q.IsPrime] {A : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Algebra D A] [IsLocalization.AtPrime A q]

theorem le_addVal_of_mem_pow {x : D} {k : ℕ} (hx : x ∈ q ^ k) :
    (k : ℕ∞) ≤ addVal A (algebraMap D A x) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  have hmem : algebraMap D A x ∈ (q ^ k).map (algebraMap D A) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal q A, hϖ.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← addVal_le_iff_dvd, addVal_pow,
    addVal_uniformizer hϖ, nsmul_one] at hmem
  exact hmem

theorem exists_mul_mem_pow_of_le_addVal {f : D} {k : ℕ}
    (h : (k : ℕ∞) ≤ addVal A (algebraMap D A f)) : ∃ s ∉ q, s * f ∈ q ^ k := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  have hmem : algebraMap D A f ∈ (q ^ k).map (algebraMap D A) := by
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal q A, hϖ.maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← addVal_le_iff_dvd, addVal_pow,
      addVal_uniformizer hϖ, nsmul_one]
    exact h
  obtain ⟨⟨⟨x, hx⟩, s⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl A).1 hmem
  refine ⟨s, s.2, ?_⟩
  rw [IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
    (show algebraMap D A (s * f) = algebraMap D A x by rw [map_mul, mul_comm]; exact he)]
  exact hx

theorem addVal_eq_zero_of_notMem {s : D} (hs : s ∉ q) : addVal A (algebraMap D A s) = 0 :=
  addVal_eq_zero_iff.2 (IsLocalization.map_units A (⟨s, hs⟩ : q.primeCompl))

variable (A) in
/-- **The Gauss lemma for homogeneous primes.** Let `q` be a homogeneous prime of a graded `D`
with `D_q` a discrete valuation ring of valuation `v`. If `v(f) ≥ k`, then `v(f_n t^n) ≥ k` for
every component of `f`. -/
theorem IsGraded.le_addVal_component (hD : IsGraded D) (hq : IsHomogeneousPrime D q) {f : D}
    {k : ℕ} (hk : (k : ℕ∞) ≤ addVal A (algebraMap D A f)) (n : ℤ) :
    (k : ℕ∞) ≤ addVal A (algebraMap D A (hD.component f n)) := by
  classical
  obtain ⟨s, hs, hsf⟩ := exists_mul_mem_pow_of_le_addVal (q := q) hk
  by_contra hlt
  rw [not_le] at hlt
  let w : ℤ → ℕ∞ := fun m => addVal A (algebraMap D A (hD.component f m))
  let vs : ℤ → ℕ∞ := fun j => addVal A (algebraMap D A (hD.component s j))
  have hw0 : ∀ m ∉ (f : F[T;T⁻¹]).coeff.support, w m = ⊤ := fun m hm => by
    simp only [w, hD.component_eq_zero hm, map_zero, AddValuation.map_zero]
  have hn : n ∈ (f : F[T;T⁻¹]).coeff.support := by
    by_contra h
    have := hw0 n h
    simp only [w] at this
    rw [this] at hlt
    exact not_top_lt hlt
  obtain ⟨b₀, hb₀, hmin⟩ := (f : F[T;T⁻¹]).coeff.support.exists_min_image w ⟨n, hn⟩
  have hμk : w b₀ < k := lt_of_le_of_lt (hmin n hn) hlt
  have hμ : w b₀ ≠ ⊤ := ne_top_of_lt hμk
  have hge : ∀ m, w b₀ ≤ w m := fun m => by
    by_cases hm : m ∈ (f : F[T;T⁻¹]).coeff.support
    · exact hmin m hm
    · rw [hw0 m hm]
      exact le_top
  have hSb : ((f : F[T;T⁻¹]).coeff.support.filter fun m => w m = w b₀).Nonempty :=
    ⟨b₀, Finset.mem_filter.2 ⟨hb₀, rfl⟩⟩
  obtain ⟨b, hbmem, hbmin⟩ : ∃ b, b ∈ (f : F[T;T⁻¹]).coeff.support.filter
      (fun m => w m = w b₀) ∧ ∀ m ∈ (f : F[T;T⁻¹]).coeff.support.filter (fun m => w m = w b₀),
        b ≤ m :=
    ⟨_, Finset.min'_mem _ hSb, fun m hm => Finset.min'_le _ m hm⟩
  have hbμ : w b = w b₀ := (Finset.mem_filter.1 hbmem).2
  have hgt : ∀ m < b, w b₀ < w m := fun m hm => by
    refine lt_of_le_of_ne (hge m) fun h => ?_
    have hmS : m ∈ (f : F[T;T⁻¹]).coeff.support := by
      by_contra h'
      rw [hw0 m h'] at h
      exact hμ h
    exact absurd (hbmin m (Finset.mem_filter.2 ⟨hmS, h.symm⟩)) (not_le.2 hm)
  have hsupp : ∀ j, hD.component s j ∉ q → j ∈ (s : F[T;T⁻¹]).coeff.support := fun j hj => by
    by_contra h
    rw [hD.component_eq_zero h] at hj
    exact hj q.zero_mem
  obtain ⟨j₀, _, hj₀⟩ := exists_component_notMem hD hs
  have hSa : ((s : F[T;T⁻¹]).coeff.support.filter fun j => hD.component s j ∉ q).Nonempty :=
    ⟨j₀, Finset.mem_filter.2 ⟨hsupp j₀ hj₀, hj₀⟩⟩
  obtain ⟨a, hamem, hamin⟩ : ∃ a, a ∈ (s : F[T;T⁻¹]).coeff.support.filter
      (fun j => hD.component s j ∉ q) ∧ ∀ j ∈ (s : F[T;T⁻¹]).coeff.support.filter
        (fun j => hD.component s j ∉ q), a ≤ j :=
    ⟨_, Finset.min'_mem _ hSa, fun j hj => Finset.min'_le _ j hj⟩
  obtain ⟨haS, haq⟩ := Finset.mem_filter.1 hamem
  have hlow : ∀ j < a, hD.component s j ∈ q := fun j hj => by
    by_contra h
    exact absurd (hamin j (Finset.mem_filter.2 ⟨hsupp j h, h⟩)) (not_le.2 hj)
  have hvs1 : ∀ j, hD.component s j ∈ q → 1 ≤ vs j := fun j hj => by
    have := le_addVal_of_mem_pow (A := A) (k := 1) (by rwa [pow_one])
    rwa [Nat.cast_one] at this
  have hmem : hD.component (s * f) (a + b) ∈ q ^ k :=
    (hD.isHomogeneousPrime_pow hq k).component_mem hD hsf (a + b)
  have hle := le_addVal_of_mem_pow (A := A) hmem
  have hsplit : algebraMap D A (hD.component (s * f) (a + b)) =
      algebraMap D A (hD.component s a * hD.component f b) +
        ∑ j ∈ (s : F[T;T⁻¹]).coeff.support.erase a,
          algebraMap D A (hD.component s j * hD.component f (a + b - j)) := by
    rw [hD.component_mul, ← Finset.add_sum_erase _ _ haS, map_add, map_sum, add_sub_cancel_left]
  have hterm : addVal A (algebraMap D A (hD.component s a * hD.component f b)) = w b₀ := by
    rw [map_mul, AddValuation.map_mul, addVal_eq_zero_of_notMem haq, zero_add]
    exact hbμ
  have hrest : w b₀ < addVal A (∑ j ∈ (s : F[T;T⁻¹]).coeff.support.erase a,
      algebraMap D A (hD.component s j * hD.component f (a + b - j))) := by
    refine AddValuation.map_lt_sum _ hμ fun j hj => ?_
    rw [map_mul, AddValuation.map_mul]
    obtain ⟨hja, -⟩ := Finset.mem_erase.1 hj
    rcases lt_or_gt_of_ne hja with h | h
    · calc w b₀ < w b₀ + 1 := (ENat.lt_add_one_iff hμ).2 le_rfl
        _ ≤ w (a + b - j) + vs j := add_le_add (hge _) (hvs1 j (hlow j h))
        _ = vs j + w (a + b - j) := add_comm _ _
    · exact lt_of_lt_of_le (hgt _ (by omega)) le_add_self
  rw [hsplit, AddValuation.map_add_eq_of_lt_left _ (hterm ▸ hrest), hterm] at hle
  exact absurd hle (not_le.2 hμk)

end Gauss

section Height

variable {D : Subring F[T;T⁻¹]} {q : Ideal D} [q.IsPrime]

/-- A prime `q` of a graded `D` such that `D_q` is a discrete valuation ring, and which contains a
nonzero homogeneous ideal `J`, is homogeneous: its homogeneous core is a nonzero prime of `D_q`. -/
theorem IsGraded.isHomogeneousPrime_of_le (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra D A] [IsLocalization.AtPrime A q] (hD : IsGraded D)
    {J : Ideal D} (hJ : IsHomogeneousPrime D J) (hJ0 : J ≠ ⊥) (hJq : J ≤ q) : IsHomogeneousPrime D q := by
  have hH := hD.isPrime_homCore q
  have hJH : J ≤ homCore D q := (hD.le_homCore hJ).trans (homCore_mono hJq)
  have hd : ∀ I : Ideal D, I ≤ q → Disjoint (q.primeCompl : Set D) I := fun I hI =>
    Set.disjoint_left.2 fun x hx hxI => Ideal.mem_primeCompl_iff.1 hx (hI hxI)
  have hP := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl A _ hH (hd _ (homCore_le q))
  have hne : (homCore D q).map (algebraMap D A) ≠ ⊥ := by
    obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    refine fun h => hx0 (IsLocalization.injective A q.primeCompl_le_nonZeroDivisors ?_)
    rw [map_zero, ← Ideal.mem_bot, ← h]
    exact Ideal.mem_map_of_mem _ (hJH hxJ)
  have heq : (homCore D q).map (algebraMap D A) = q.map (algebraMap D A) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal q A]
    exact IsLocalRing.eq_maximalIdeal (hP.isMaximal_of_ne_bot hne)
  have h := IsLocalization.under_map_of_isPrime_disjoint q.primeCompl A hH (hd _ (homCore_le q))
  rw [heq, IsLocalization.under_map_of_isPrime_disjoint q.primeCompl A ‹_› (hd q le_rfl)] at h
  rw [h]
  exact hD.isHomogeneousPrime_homCore q

end Height

section Generator

variable {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

/-- Let `b ≠ 0` in `D_y` such that the components of every element of `D` in `b D_y` lie in
`b D_y`. Then some homogeneous `κ t^d` of `D` with `κ ≠ 0` is associated to `b`. -/
theorem exists_associated_of_component_mem (hD : IsGraded D) {b : Localization.AtPrime y}
    (hb : b ≠ 0) (h : ∀ f : D, algebraMap D _ f ∈ Ideal.span {b} →
      ∀ n, algebraMap D _ (hD.component f n) ∈ Ideal.span {b}) :
    ∃ κ d, ∃ _ : C κ * T d ∈ D, κ ≠ 0 ∧ Associated (frac D y κ d) b := by
  classical
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective y.primeCompl b
  have hf : algebraMap D _ f = b * algebraMap D _ (s : D) := by
    rw [← hfs, IsLocalization.mk'_spec]
  choose u hu using fun n => Ideal.mem_span_singleton'.1 (h f (Ideal.mem_span_singleton'.2
    ⟨_, (hf.trans (mul_comm _ _)).symm⟩) n)
  have hsum : ∑ n ∈ (f : F[T;T⁻¹]).coeff.support, u n = algebraMap D _ (s : D) := by
    refine mul_left_cancel₀ hb ?_
    rw [Finset.mul_sum, ← hf]
    simp_rw [mul_comm b, hu]
    rw [← map_sum, ← hD.eq_sum_component f]
  obtain ⟨n, -, hn⟩ : ∃ n ∈ (f : F[T;T⁻¹]).coeff.support, IsUnit (u n) := by
    by_contra! hall
    have hmem : ∑ n ∈ (f : F[T;T⁻¹]).coeff.support, u n ∈ maximalIdeal _ :=
      Ideal.sum_mem _ fun n hn => (mem_maximalIdeal _).2 (hall n hn)
    rw [hsum] at hmem
    exact (mem_maximalIdeal _).1 hmem (IsLocalization.map_units _ s)
  refine ⟨(f : F[T;T⁻¹]).coeff n, n, hD f f.2 n, fun h0 => hb ?_, ?_⟩
  · have h1 : algebraMap D (Localization.AtPrime y) (hD.component f n) = 0 := by
      rw [show hD.component f n = 0 from Subtype.ext (by
        rw [hD.coe_component, h0, map_zero, zero_mul]; rfl), map_zero]
    rw [← hu n] at h1
    exact (mul_eq_zero.1 h1).resolve_left hn.ne_zero
  · rw [frac_of_mem (hD f f.2 n), show (⟨_, hD f f.2 n⟩ : D) = hD.component f n from rfl, ← hu n]
    exact ⟨hn.unit⁻¹, by rw [mul_comm (u n), mul_assoc, IsUnit.mul_val_inv, mul_one]⟩

/-- **Components stay in a principal ideal.** Let `D` be graded and Noetherian with `D_y`
integrally closed, `J` a nonzero homogeneous ideal of `D`, and `b ≠ 0` in `D_y` such that every
prime of `D_y` containing `b` contains `J`. If `f ∈ b D_y`, then every component of `f` lies in
`b D_y`. -/
theorem component_mem_span [IsNoetherianRing D] [IsIntegrallyClosed (Localization.AtPrime y)]
    (hD : IsGraded D) {J : Ideal D} (hJ : IsHomogeneousPrime D J) (hJ0 : J ≠ ⊥)
    {b : Localization.AtPrime y} (hb : b ≠ 0)
    (hbJ : ∀ P : Ideal (Localization.AtPrime y), P.IsPrime → b ∈ P →
      J ≤ P.comap (algebraMap D (Localization.AtPrime y)))
    {f : D} (hf : algebraMap D _ f ∈ Ideal.span {b}) (n : ℤ) :
    algebraMap D _ (hD.component f n) ∈ Ideal.span {b} := by
  by_contra hn
  obtain ⟨P, hP, -, hPmin, hPs⟩ := exists_height_one_of_notMem_span_singleton hb hn
  have hbP : b ∈ P := hPmin.1.2 (Ideal.mem_span_singleton_self b)
  have := Algebra.isDiscreteValuationRing_of_mem_minimalPrimes hb hPmin
  have hqh := IsGraded.isHomogeneousPrime_of_le (Localization.AtPrime P) hD hJ hJ0 (hbJ P hP hbP)
  have hinj : Function.Injective (algebraMap (Localization.AtPrime y) (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have hval : addVal (Localization.AtPrime P)
      (algebraMap (Localization.AtPrime y) (Localization.AtPrime P) b) ≠ ⊤ := by
    rw [Ne, addVal_eq_top_iff, map_eq_zero_iff _ hinj]
    exact hb
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hval
  have hfA : (k : ℕ∞) ≤ addVal (Localization.AtPrime P)
      (algebraMap D (Localization.AtPrime P) f) := by
    rw [hk, addVal_le_iff_dvd, IsScalarTower.algebraMap_apply D (Localization.AtPrime y)]
    exact map_dvd _ (Ideal.mem_span_singleton.1 hf)
  have hnA := hD.le_addVal_component (Localization.AtPrime P) hqh hfA n
  rw [hk, addVal_le_iff_dvd, IsScalarTower.algebraMap_apply D (Localization.AtPrime y)] at hnA
  obtain ⟨c, hc⟩ := hnA
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
  have he : algebraMap D _ (hD.component f n) * s = b * r := hinj (by
    rw [map_mul, map_mul, hc, mul_assoc, IsLocalization.mk'_spec])
  exact hPs s s.2 (Ideal.mem_span_singleton.2 ⟨r, by rw [mul_comm]; exact he⟩)

/-- **Division of homogeneous elements.** If `μ t^m` and `ν t^n` lie in `D`, `μ ≠ 0`, and
`μ t^m x = ν t^n` in `D_y`, then `(ν / μ) t^(n - m)` is a fraction equal to `x`. -/
theorem isFrac_div_of_mul_eq (hD : IsGraded D) {μ ν : F} {m n : ℤ} (hM : C μ * T m ∈ D)
    (hN : C ν * T n ∈ D) (hμ : μ ≠ 0) {x : Localization.AtPrime y}
    (hx : frac D y μ m * x = frac D y ν n) :
    IsFrac D y (ν / μ) (n - m) ∧ frac D y (ν / μ) (n - m) = x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl x
  rw [frac_of_mem hM, frac_of_mem hN] at hx
  have he : (⟨_, hM⟩ : D) * a = ⟨_, hN⟩ * s :=
    IsLocalization.injective (Localization.AtPrime y) y.primeCompl_le_nonZeroDivisors (by
      rw [map_mul, map_mul, ← hx, mul_assoc, IsLocalization.mk'_spec])
  obtain ⟨j, hj, hjy⟩ := exists_component_notMem hD (Ideal.mem_primeCompl_iff.mp s.2)
  have hc := congrArg (fun z : D => (z : F[T;T⁻¹]).coeff (n + j)) he
  simp only [MulMemClass.coe_mul] at hc
  change (C μ * T m * (a : F[T;T⁻¹])).coeff (n + j) =
    (C ν * T n * ((s : D) : F[T;T⁻¹])).coeff (n + j) at hc
  rw [coeff_C_mul_T_mul, coeff_C_mul_T_mul, add_sub_cancel_left] at hc
  have hfrac : IsFrac D y (ν / μ) (n - m) := ⟨⟨_, hj⟩, hjy, _, j, rfl, by
    rw [show ((s : D) : F[T;T⁻¹]).coeff j * (ν / μ) = (a : F[T;T⁻¹]).coeff (n + j - m) by
      rw [mul_div_assoc', div_eq_iff hμ]
      linear_combination -hc, show j + (n - m) = n + j - m by ring]
    exact hD a a.2 _⟩
  refine ⟨hfrac, ?_⟩
  have hM0 : algebraMap D (Localization.AtPrime y) ⟨_, hM⟩ ≠ 0 := by
    rw [← frac_of_mem hM]
    exact frac_ne_zero (isFrac_of_mem hM) hμ
  refine mul_left_cancel₀ hM0 ?_
  rw [hx, ← frac_of_mem hM, frac_mul (isFrac_of_mem hM) hfrac, mul_div_assoc',
    mul_div_cancel_left₀ _ hμ, show m + (n - m) = n by ring, frac_of_mem hN]

theorem isFrac_div_of_associated (hD : IsGraded D) {μ ν : F} {m n : ℤ} (hM : C μ * T m ∈ D)
    (hN : C ν * T n ∈ D) (hμ : μ ≠ 0) {e e' : Localization.AtPrime y}
    (hMe : Associated (frac D y μ m) e') (hNe : Associated (frac D y ν n) (e * e')) :
    IsFrac D y (ν / μ) (n - m) ∧ Associated (frac D y (ν / μ) (n - m)) e := by
  obtain ⟨u, hu⟩ := hMe
  obtain ⟨w, hw⟩ := hNe
  obtain ⟨h1, h2⟩ := isFrac_div_of_mul_eq hD hM hN hμ (x := e * (u : Localization.AtPrime y) *
      ((w⁻¹ : (Localization.AtPrime y)ˣ) : Localization.AtPrime y)) (by
    linear_combination e * ↑w⁻¹ * hu - ↑w⁻¹ * hw + frac D y ν n * w.mul_inv)
  refine ⟨h1, h2 ▸ ⟨u⁻¹ * w, ?_⟩⟩
  rw [Units.val_mul]
  linear_combination e * (↑w⁻¹ * ↑w) * u.mul_inv + e * w.inv_mul

end Generator

section Twist

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] {π : Ideal R}

omit [IsLocalRing R] [IsDomain R] in
theorem span_range_eq_of_associated {ι : Type*} {f g : ι → R}
    (h : ∀ i, Associated (f i) (g i)) : Ideal.span (Set.range f) = Ideal.span (Set.range g) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;> rintro _ ⟨i, rfl⟩
  · obtain ⟨c, hc⟩ := (h i).symm.dvd
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · obtain ⟨c, hc⟩ := (h i).dvd
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The log chart `L` with each monomial `e^a` replaced by an associated element `m a`, for a
multiplicative `m`. -/
def twistChart (L : LogChart R π) (m : L.monoid → R) (hm0 : m 0 = 1)
    (hmadd : ∀ a b, m (a + b) = m a * m b) (hm : ∀ a, Associated (L.mono a) (m a)) :
    LogChart R π where
  rank := L.rank
  monoid := L.monoid
  isToric := L.isToric
  mono := m
  mono_zero := hm0
  mono_add := hmadd
  mono_mem a := by
    obtain ⟨u, hu⟩ := hm a
    rw [← hu]
    exact mul_mem (L.mono_mem a) u.isUnit.mem_nonZeroDivisors
  not_isUnit a ha h := L.not_isUnit a ha ((hm a).isUnit_iff.2 h)
  dim := L.dim
  param := L.param
  maximalIdeal_eq := by
    rw [L.maximalIdeal_eq, span_range_eq_of_associated fun a : {a : L.monoid // a ≠ 0} => hm a]
  ringKrullDim_quotient := by
    rw [← span_range_eq_of_associated fun a : {a : L.monoid // a ≠ 0} => hm a]
    exact L.ringKrullDim_quotient
  ringKrullDim_eq := L.ringKrullDim_eq
  radical_eq := by
    obtain ⟨a₀, h₀, hrad⟩ := L.radical_eq
    exact ⟨a₀, h₀, by rw [hrad, Ideal.span_singleton_eq_span_singleton.2 (hm _)]⟩

omit [IsDomain R] in
/-- If `√π = √I`, then every prime containing a monomial `e^a` with `a ≠ 0` contains `I`. -/
theorem le_of_mono_mem (L : LogChart R π) {I : Ideal R} (hI : π.radical = I.radical)
    {a : L.monoid} (ha : a ≠ 0) {P : Ideal R} (hP : P.IsPrime) (haP : L.mono a ∈ P) : I ≤ P := by
  obtain ⟨a₀, h₀, hrad⟩ := L.radical_eq
  obtain ⟨n, hn⟩ := h₀.2 a a.2
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [zero_nsmul, zero_sub] at hn
    refine L.not_isUnit a ha (IsUnit.of_mul_eq_one (L.mono ⟨_, hn⟩) ?_)
    rw [← L.mono_add, ← L.mono_zero]
    exact congrArg L.mono (Subtype.ext (by simp))
  have hpow : L.mono ⟨a₀, h₀.1⟩ ^ n ∈ P := by
    rw [← Singularity.WallQuotient.LogChart.mono_nsmul L,
      show n • (⟨a₀, h₀.1⟩ : L.monoid) = a + ⟨_, hn⟩ from Subtype.ext (by
        simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]
        abel), L.mono_add]
    exact Ideal.mul_mem_right _ _ haP
  have h₀P := hP.mem_of_pow_mem n hpow
  intro x hx
  have hxr : x ∈ π.radical := by
    rw [hI]
    exact Ideal.le_radical hx
  rw [hrad] at hxr
  exact (hP.radical_le_iff.2 ((Ideal.span_singleton_le_iff_mem _).2 h₀P)) hxr

end Twist

section Main

variable {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime] {π : Ideal (Localization.AtPrime y)}

variable (L : LogChart (Localization.AtPrime y) π) in
/-- The pair `(g, a)` with `g = (κ, d) ∈ F^× × ℤ`: the element `κ t^d` lies in `D` and is associated
to `e^a` in `D_y`. -/
def HomAssoc (p : (Additive Fˣ × ℤ) × L.monoid) : Prop :=
  C ((Additive.toMul p.1.1 : Fˣ) : F) * T p.1.2 ∈ D ∧
    Associated (frac D y (Additive.toMul p.1.1 : Fˣ) p.1.2) (L.mono p.2)

variable (L : LogChart (Localization.AtPrime y) π) in
/-- The pairs `(g, a)` with `g` associated to `e^a`, as a submonoid. -/
def homAssoc : AddSubmonoid ((Additive Fˣ × ℤ) × L.monoid) where
  carrier := {p | HomAssoc L p}
  add_mem' {p p'} hp hp' := by
    simp only [Set.mem_ofPred_eq, HomAssoc, Prod.fst_add, Prod.snd_add, toMul_add,
      Units.val_mul] at hp hp' ⊢
    refine ⟨by rw [← C_mul_T_mul_C_mul_T]; exact D.mul_mem hp.1 hp'.1, ?_⟩
    rw [← frac_mul (isFrac_of_mem hp.1) (isFrac_of_mem hp'.1), L.mono_add]
    exact hp.2.mul_mul hp'.2
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, HomAssoc, Prod.fst_zero, Prod.snd_zero, toMul_zero,
      Units.val_one]
    exact ⟨by simp [T_zero], by rw [frac_one, L.mono_zero]⟩

/-- `∑ c_i (x_i - x'_i) + ∑ (c_i⁻ x_i + c_i⁺ x'_i) = ∑ (c_i⁺ x_i + c_i⁻ x'_i)`. -/
theorem sum_zsmul_sub_add {M ι : Type*} [AddCommGroup M] (s : Finset ι) (c : ι → ℤ)
    (x x' : ι → M) :
    ∑ i ∈ s, c i • (x i - x' i) + ∑ i ∈ s, ((-c i).toNat • x i + (c i).toNat • x' i) =
      ∑ i ∈ s, ((c i).toNat • x i + (-c i).toNat • x' i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : c i • (x i - x' i) = (((c i).toNat : ℤ) - ((-c i).toNat : ℤ)) • (x i - x' i) := by
    rw [Int.toNat_sub_toNat_neg]
  rw [h, sub_smul, natCast_zsmul, natCast_zsmul, smul_sub, smul_sub]
  abel

/-- **Homogeneous monomials.** If every `e^a` is associated to a homogeneous element of `D`, then
there is an additive `Φ : ℤ^r → F^× × ℤ` such that `Φ(a) = (κ_a, d_a)` gives a fraction
`κ_a t^(d_a)` associated to `e^a` for every `a ∈ Q`. -/
theorem exists_homMono (hD : IsGraded D) (L : LogChart (Localization.AtPrime y) π)
    (hgen : ∀ a : L.monoid, ∃ g : Additive Fˣ × ℤ, HomAssoc L (g, a)) :
    ∃ Φ : (Fin L.rank → ℤ) →+ Additive Fˣ × ℤ, ∀ a : L.monoid,
      IsFrac D y (Additive.toMul (Φ a).1 : Fˣ) (Φ a).2 ∧
        Associated (frac D y (Additive.toMul (Φ a).1 : Fˣ) (Φ a).2) (L.mono a) := by
  classical
  choose G hG using hgen
  choose p hp p' hp' hpp' using fun i : Fin L.rank => exists_sub_of_mem_closure L.monoid
    (show Pi.single i 1 ∈ AddSubgroup.closure (L.monoid : Set (Fin L.rank → ℤ)) by
      rw [L.isToric.closure_eq_top]
      exact AddSubgroup.mem_top _)
  let P : Fin L.rank → L.monoid := fun i => ⟨p i, hp i⟩
  let P' : Fin L.rank → L.monoid := fun i => ⟨p' i, hp' i⟩
  let Φ : (Fin L.rank → ℤ) →+ Additive Fˣ × ℤ :=
    { toFun := fun c => ∑ i, c i • (G (P i) - G (P' i))
      map_zero' := by simp
      map_add' := fun c c' => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  refine ⟨Φ, fun a => ?_⟩
  have hmem : ∀ i, (G (P i), P i) ∈ homAssoc L ∧ (G (P' i), P' i) ∈ homAssoc L :=
    fun i => ⟨hG _, hG _⟩
  let pos : (Additive Fˣ × ℤ) × L.monoid := ∑ i, (((a : Fin L.rank → ℤ) i).toNat •
    (G (P i), P i) + (-(a : Fin L.rank → ℤ) i).toNat • (G (P' i), P' i))
  let neg : (Additive Fˣ × ℤ) × L.monoid := ∑ i, ((-(a : Fin L.rank → ℤ) i).toNat •
    (G (P i), P i) + ((a : Fin L.rank → ℤ) i).toNat • (G (P' i), P' i))
  have hpos : HomAssoc L pos :=
    sum_mem fun i _ => add_mem (nsmul_mem (hmem i).1 _) (nsmul_mem (hmem i).2 _)
  have hneg : HomAssoc L neg :=
    sum_mem fun i _ => add_mem (nsmul_mem (hmem i).1 _) (nsmul_mem (hmem i).2 _)
  have h1 : Φ a + neg.1 = pos.1 := by
    simp only [Φ, pos, neg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_sum, Prod.fst_add,
      Prod.smul_fst]
    exact sum_zsmul_sub_add _ _ _ _
  have hsum : ∑ i, (a : Fin L.rank → ℤ) i • (p i - p' i) = a := by
    simp_rw [← hpp']
    ext j
    simp [Pi.single_apply]
  have h2 : a + neg.2 = pos.2 := by
    apply Subtype.ext
    simp only [pos, neg, P, P', Prod.snd_sum, Prod.snd_add, Prod.smul_snd, AddSubmonoid.coe_add,
      AddSubmonoid.coe_finsetSum, AddSubmonoidClass.coe_nsmul]
    rw [← sum_zsmul_sub_add, hsum]
  obtain ⟨hf, has⟩ := isFrac_div_of_associated hD hneg.1 hpos.1 (Units.ne_zero _)
    (e := L.mono a) hneg.2 (by rw [← L.mono_add, h2]; exact hpos.2)
  rw [eq_sub_of_add_eq h1, Prod.fst_sub, Prod.snd_sub, toMul_sub, Units.val_div_eq_div_val]
  exact ⟨hf, has⟩

/-- **A homogeneous chart at a homogeneous prime.** Let `D` be graded and Noetherian, `y` a
homogeneous prime with `D_y` integrally closed, and `L` a log chart of `D_y` for `π` with
`√π = √(J D_y)` for a homogeneous ideal `J` of `D`. Then `D_y` has a homogeneous chart for `π`. -/
theorem exists_homChart_of_isHomogeneousPrime [IsNoetherianRing D] (hD : IsGraded D)
    (hy : IsHomogeneousPrime D y) [IsIntegrallyClosed (Localization.AtPrime y)]
    (L : LogChart (Localization.AtPrime y) π) {J : Ideal D} (hJ : IsHomogeneousPrime D J)
    (hπ : π.radical = (J.map (algebraMap D (Localization.AtPrime y))).radical) :
    Nonempty (HomChart D y π) := by
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    obtain ⟨a₀, h₀, hrad⟩ := L.radical_eq
    have hmem : L.mono ⟨a₀, h₀.1⟩ ∈ π.radical := by
      rw [hrad]
      exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
    rw [hπ, Ideal.map_bot] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact nonZeroDivisors.ne_zero (L.mono_mem _) (IsNilpotent.eq_zero ⟨k, Ideal.mem_bot.1 hk⟩)
  have hgen : ∀ a : L.monoid, ∃ g : Additive Fˣ × ℤ, HomAssoc L (g, a) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      exact ⟨0, (homAssoc L).zero_mem⟩
    · have hb := nonZeroDivisors.ne_zero (L.mono_mem a)
      obtain ⟨κ, d, hκd, hκ, has⟩ := exists_associated_of_component_mem hD hb
        fun f hf n => component_mem_span hD hJ hJ0 hb (fun P hP hPb =>
          Ideal.map_le_iff_le_comap.1 (le_of_mono_mem L hπ ha hP hPb)) hf n
      exact ⟨(Additive.ofMul (Units.mk0 κ hκ), d), hκd, has⟩
  obtain ⟨Φ, hΦ⟩ := exists_homMono hD L hgen
  let L' := twistChart L (fun a => frac D y (Additive.toMul (Φ a).1 : Fˣ) (Φ a).2)
    (by simp only [ZeroMemClass.coe_zero, map_zero, Prod.fst_zero, Prod.snd_zero, toMul_zero,
      Units.val_one, frac_one])
    (fun a b => by
      rw [frac_mul (hΦ a).1 (hΦ b).1]
      simp only [AddSubmonoid.coe_add, map_add, Prod.fst_add, Prod.snd_add, toMul_add,
        Units.val_mul])
    (fun a => (hΦ a).2.symm)
  obtain ⟨Ch, -⟩ := exists_homChart L' ((AddMonoidHom.snd _ _).comp Φ)
    (fun a => (Additive.toMul (Φ (a : Fin L'.rank → ℤ)).1 : Fˣ)) (fun a => (hΦ a).1) (fun a => rfl)
    (S := {s | IsFrac D y s.1 s.2 ∧ frac D y s.1 s.2 ∈ maximalIdeal (Localization.AtPrime y)})
    (fun s hs => hs.1) (by
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · refine (IsLocalization.AtPrime.map_eq_maximalIdeal y (Localization.AtPrime y)).symm.le.trans
          ((Ideal.map_mono (hD.le_homCore hy)).trans ?_)
        rw [homCore, Ideal.map_span]
        refine le_sup_of_le_right (Ideal.span_mono ?_)
        rintro _ ⟨x, ⟨hxy, κ, n, hx⟩, rfl⟩
        have hmem : C κ * T n ∈ D := hx ▸ x.2
        have hfx : frac D y κ n = algebraMap D _ x := by
          rw [frac_of_mem hmem]
          exact congrArg _ (Subtype.ext hx.symm)
        refine ⟨(κ, n), ⟨isFrac_of_mem hmem, ?_⟩, hfx⟩
        rw [hfx, ← IsLocalization.AtPrime.map_eq_maximalIdeal y (Localization.AtPrime y)]
        exact Ideal.mem_map_of_mem _ hxy
      · rw [Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        exact (mem_maximalIdeal _).2 (L'.not_isUnit a a.2)
      · rw [Ideal.span_le]
        rintro _ ⟨s, hs, rfl⟩
        exact hs.2)
  exact ⟨Ch⟩

end Main

end Singularity.WallQuotient
