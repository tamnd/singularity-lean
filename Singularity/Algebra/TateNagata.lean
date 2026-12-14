/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Excellent
import Singularity.Algebra.NormalizationCharP
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Tate's lemma on Japanese rings in characteristic `p`

Let `R` be a Noetherian normal domain of characteristic `p`, and let `x ≠ 0` be an element of `R` such that `R` is `x`-adically complete and `R/xR` is a Japanese domain. This file proves that `R` is Japanese (`isJapanese_of_isAdicComplete_span_singleton`). This is the lemma of Tate in [Stacks, Tag 0322], and it is one input to the theorem that a complete local Noetherian domain is Japanese.

Let `K` be the field of fractions of `R`. By `finite_integralClosure_of_isPurelyInseparable`, it is enough to treat a finite purely inseparable extension `M` of `K`. Then `m ^ q` lies in `K` for each `m` in `M`, where `q` is a power of `p`. After an enlargement of `M`, there is `y` in `M` with `y ^ q = x`. Let `S` be the integral closure of `R` in `M`. The proof has four steps.

1. Each `s` in `S` has `s ^ q` in `R`, since `R` is normal. Hence `s` is a multiple of `y` in `S` if and only if `s ^ q` is a multiple of `x` in `R`. So `yS` is a prime ideal of `S` over the prime ideal `xR` of `R`.
2. Let `D = R/xR` and `T = S/yS`. If elements of `S` have `D`-linearly independent images in `T`, then they are `K`-linearly independent in `M`, since `R` is `x`-adically separated (`linearIndependent_of_quotient`). So the field of fractions of `T` has degree at most `[M : K]` over that of `D`, and the Japanese property of `D` makes `T` a finite `D`-module.
3. Let `g₁, ..., gₘ` in `S` lift generators of `T` over `R`. The elements `y ^ i * gⱼ` with `i < q` generate `S` modulo `xS = y ^ q S` over `R`.
4. The ring `S` is `x`-adically separated, since `s = x ^ n * a` gives that `x ^ n` divides `s ^ q` in `R`. Since `R` is `x`-adically complete, the complete Nakayama lemma shows that the elements `y ^ i * gⱼ` generate `S` over `R`.
-/

open Module
open scoped nonZeroDivisors IntermediateField

universe u

namespace Singularity.Algebra

attribute [local instance] FractionRing.liftAlgebra

section Adic

variable {R : Type*} [CommRing R]

/-- In a ring that is separated for the `x`-adic topology, an element divisible by every power of `x` is zero. -/
theorem eq_zero_of_forall_pow_dvd_of_isHausdorff {x r : R} [h : IsHausdorff (Ideal.span {x}) R]
    (hr : ∀ n : ℕ, x ^ n ∣ r) : r = 0 :=
  h.haus r fun n => SModEq.zero.mpr (by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hr n)

variable {ι : Type*} [Fintype ι]

private theorem pi_mem_smul_top {J : Ideal R} {v : ι → R} (hv : ∀ j, v j ∈ J) :
    v ∈ (J • ⊤ : Submodule R (ι → R)) := by
  classical
  rw [pi_eq_sum_univ v]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hv j) Submodule.mem_top

omit [Fintype ι] in
private theorem apply_mem_of_mem_smul_top {J : Ideal R} {v : ι → R}
    (hv : v ∈ (J • ⊤ : Submodule R (ι → R))) (j : ι) : v j ∈ J := by
  refine Submodule.smul_induction_on (p := fun w : ι → R => w j ∈ J) hv ?_ ?_
  · intro r hr w _
    exact J.mul_mem_right (w j) hr
  · intro w w' hw hw'
    exact J.add_mem hw hw'

private theorem isPrecomplete_fun (I : Ideal R) [IsPrecomplete I R] :
    IsPrecomplete I (ι → R) := by
  refine ⟨fun f hf => ?_⟩
  have hc : ∀ j : ι, ∀ {m n : ℕ}, m ≤ n →
      f m j ≡ f n j [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro j m n hmn
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact apply_mem_of_mem_smul_top (SModEq.sub_mem.mp (hf hmn)) j
  choose L hL using fun j : ι =>
    IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (f := fun k => f k j) (hc j)
  refine ⟨L, fun n => SModEq.sub_mem.mpr (pi_mem_smul_top fun j => ?_)⟩
  have h := SModEq.sub_mem.mp (hL j n)
  rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h

end Adic

section Core

variable {R : Type u} [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {M : Type u} [Field M] [Algebra K M] [Algebra R M] [IsScalarTower R K M]

omit [IsDomain R] in
include K in
private theorem algebraMap_injective_of_isFractionRing : Function.Injective (algebraMap R M) := by
  rw [IsScalarTower.algebraMap_eq R K M]
  exact (algebraMap K M).injective.comp (IsFractionRing.injective R K)

omit [IsDomain R] in
/-- Let `R` be a normal domain with field of fractions `K`, and let `M` be an extension of `K` in which the `q`-th power of each element lies in `K`. Then the `q`-th power of each element of `M` that is integral over `R` lies in `R`. -/
theorem exists_pow_eq_algebraMap_of_isIntegral [IsIntegrallyClosed R] {q : ℕ}
    (hpow : ∀ m : M, ∃ k : K, m ^ q = algebraMap K M k) {s : M} (hs : IsIntegral R s) :
    ∃ r : R, s ^ q = algebraMap R M r := by
  obtain ⟨k, hk⟩ := hpow s
  have h1 : IsIntegral R (algebraMap K M k) := hk ▸ hs.pow q
  have h2 : IsIntegral R k :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K M) (algebraMap K M).injective).mp h1
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  exact ⟨r, by rw [hk, ← IsScalarTower.algebraMap_apply]⟩

variable [IsIntegrallyClosed R] {q : ℕ} {x : R} {y : integralClosure R M}

omit [IsDomain R] in
/-- Let `y` be integral over `R` with `y ^ q = x`, and let `f` be integral over `R` with `f ^ q = r` in `R`. Then `f` is a multiple of `y` in the integral closure if and only if `r` is a multiple of `x` in `R`. -/
theorem mem_span_singleton_iff_of_pow_eq (hq : 0 < q)
    (hpow : ∀ m : M, ∃ k : K, m ^ q = algebraMap K M k) (hx : x ≠ 0)
    (hy : (y : M) ^ q = algebraMap R M x) {f : integralClosure R M} {r : R}
    (hf : (f : M) ^ q = algebraMap R M r) :
    f ∈ Ideal.span {y} ↔ r ∈ Ideal.span {x} := by
  have hinj := algebraMap_injective_of_isFractionRing (R := R) (K := K) (M := M)
  rw [Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨t, ht⟩ := exists_pow_eq_algebraMap_of_isIntegral hpow a.2
    refine ⟨t, hinj ?_⟩
    rw [map_mul, ← ht, ← hy, ← hf, MulMemClass.coe_mul, mul_pow]
  · rintro ⟨t, rfl⟩
    have hx' : algebraMap R M x ≠ 0 := (map_ne_zero_iff _ hinj).mpr hx
    have hy0 : (y : M) ≠ 0 := by
      intro h
      rw [h, zero_pow hq.ne'] at hy
      exact hx' hy.symm
    have hint : IsIntegral R ((f : M) / y) := by
      refine IsIntegral.of_pow hq ?_
      rw [div_pow, hf, hy, map_mul, mul_div_cancel_right₀ _ hx']
      exact isIntegral_algebraMap
    exact ⟨⟨_, hint⟩, Subtype.ext (div_mul_cancel₀ _ hy0)⟩

omit [IsDomain R] in
/-- If `y ^ q = x` and `xR` is prime, then `y` generates a prime ideal of the integral closure of `R` in `M`. -/
theorem isPrime_span_singleton_of_pow_eq (hq : 0 < q)
    (hpow : ∀ m : M, ∃ k : K, m ^ q = algebraMap K M k) (hx : x ≠ 0)
    (hy : (y : M) ^ q = algebraMap R M x) [hI : (Ideal.span {x}).IsPrime] :
    (Ideal.span {y}).IsPrime := by
  have key := fun (f : integralClosure R M) (r : R) (hf : (f : M) ^ q = algebraMap R M r) =>
    mem_span_singleton_iff_of_pow_eq hq hpow hx hy hf
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, key 1 1 (by rw [OneMemClass.coe_one, one_pow, map_one])]
    exact (Ideal.ne_top_iff_one _).mp hI.ne_top
  · obtain ⟨ra, ha⟩ := exists_pow_eq_algebraMap_of_isIntegral hpow a.2
    obtain ⟨rb, hb⟩ := exists_pow_eq_algebraMap_of_isIntegral hpow b.2
    rw [key a ra ha, key b rb hb]
    refine hI.mem_or_mem ?_
    rwa [key (a * b) (ra * rb) (by rw [MulMemClass.coe_mul, mul_pow, ha, hb, map_mul])] at hab

omit [IsDomain R] in
/-- If `y ^ q = x` and `xR` is prime, then the ideal `yS` lies over `xR`. -/
theorem liesOver_span_singleton_of_pow_eq (hq : 0 < q)
    (hpow : ∀ m : M, ∃ k : K, m ^ q = algebraMap K M k) (hx : x ≠ 0)
    (hy : (y : M) ^ q = algebraMap R M x) [hI : (Ideal.span {x}).IsPrime] :
    (Ideal.span {y}).LiesOver (Ideal.span {x}) := by
  refine ⟨Ideal.ext fun r => ?_⟩
  rw [Ideal.under, Ideal.mem_comap, mem_span_singleton_iff_of_pow_eq hq hpow hx hy
    (f := algebraMap R _ r) (r := r ^ q) (by rw [map_pow]; rfl), hI.pow_mem_iff_mem q hq]

omit [IsDomain R] [IsIntegrallyClosed R] in
include K in
/-- Let `y ^ q = x` with `xR` prime. If elements of the integral closure `S` of `R` in `M` have images in `S/yS` that are linearly independent over `R/xR`, and `R` is `x`-adically separated, then every relation among them with coefficients in `R` has all coefficients divisible by every power of `x`. -/
theorem pow_dvd_of_linearIndependent (hx : x ≠ 0)
    [(Ideal.span {y}).LiesOver (Ideal.span {x})] {ι : Type*} [Fintype ι]
    {s : ι → integralClosure R M}
    (hs : LinearIndependent (R ⧸ Ideal.span {x}) fun i => Ideal.Quotient.mk (Ideal.span {y}) (s i))
    (n : ℕ) : ∀ r : ι → R, ∑ i, r i • s i = 0 → ∀ i, x ^ n ∣ r i := by
  have hinj := algebraMap_injective_of_isFractionRing (R := R) (K := K) (M := M)
  have hinjS : Function.Injective (algebraMap R (integralClosure R M)) :=
    fun a b h => hinj (congrArg Subtype.val h)
  induction n with
  | zero => intro r _ i; simp
  | succ n ih =>
    intro r hr
    have hmem : ∀ i, r i ∈ Ideal.span {x} := by
      have h0 : ∑ i, Ideal.Quotient.mk (Ideal.span {x}) (r i) •
          Ideal.Quotient.mk (Ideal.span {y}) (s i) = 0 := by
        have h := congrArg (Ideal.Quotient.mk (Ideal.span {y})) hr
        rw [map_sum, map_zero] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl
      intro i
      exact Ideal.Quotient.eq_zero_iff_mem.mp (Fintype.linearIndependent_iff.mp hs _ h0 i)
    choose t ht using fun i => Ideal.mem_span_singleton'.mp (hmem i)
    have ht0 : ∑ i, t i • s i = 0 := by
      have h1 : x • ∑ i, t i • s i = 0 := by
        rw [Finset.smul_sum, ← hr]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_comm, ht i]
      rw [Algebra.smul_def, mul_eq_zero] at h1
      exact h1.resolve_left fun h => hx (hinjS (by rw [h, map_zero]))
    intro i
    rw [← ht i, pow_succ]
    exact mul_dvd_mul (ih t ht0 i) dvd_rfl

omit [IsIntegrallyClosed R] in
/-- Let `y ^ q = x` with `xR` prime, and let `R` be `x`-adically separated. If elements of the integral closure `S` of `R` in `M` have images in `S/yS` that are linearly independent over `R/xR`, then they are linearly independent over `K` in `M`. -/
theorem linearIndependent_of_quotient (hx : x ≠ 0) [IsHausdorff (Ideal.span {x}) R]
    [(Ideal.span {y}).LiesOver (Ideal.span {x})] {ι : Type*} [Fintype ι]
    {s : ι → integralClosure R M}
    (hs : LinearIndependent (R ⧸ Ideal.span {x}) fun i => Ideal.Quotient.mk (Ideal.span {y}) (s i)) :
    LinearIndependent K fun i => (s i : M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples R⁰ Finset.univ c
  choose r hr using fun i => RingHom.mem_rangeS.mp (hb i (Finset.mem_univ i))
  have hsum : ∑ i, r i • s i = 0 := by
    apply Subtype.val_injective
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    calc ∑ i, ((r i • s i : integralClosure R M) : M)
        = ∑ i, ((b : R) • c i) • (s i : M) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hr i, algebraMap_smul]
          rfl
      _ = (b : R) • ∑ i, c i • (s i : M) := by
          rw [Finset.smul_sum]
          simp_rw [smul_assoc]
      _ = 0 := by rw [hc, smul_zero]
  have hzero : r i = 0 := eq_zero_of_forall_pow_dvd_of_isHausdorff fun n =>
    pow_dvd_of_linearIndependent (K := K) hx hs n r hsum i
  have h := hr i
  rw [hzero, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)

omit [IsIntegrallyClosed R] in
/-- Let `y ^ q = x` with `xR` prime, and let `R` be `x`-adically separated. Let `S` be the integral closure of `R` in a finite extension `M` of `K`. Then the field of fractions of `S/yS` is a finite extension of the field of fractions of `R/xR`. -/
theorem finiteDimensional_fractionRing_quotient [FiniteDimensional K M] (hx : x ≠ 0)
    [IsHausdorff (Ideal.span {x}) R] [IsDomain (R ⧸ Ideal.span {x})]
    [(Ideal.span {y}).IsPrime] [(Ideal.span {y}).LiesOver (Ideal.span {x})] :
    FiniteDimensional (FractionRing (R ⧸ Ideal.span {x}))
      (FractionRing (integralClosure R M ⧸ Ideal.span {y})) := by
  have : Algebra.IsIntegral R (integralClosure R M ⧸ Ideal.span {y}) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ R _) Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral (R ⧸ Ideal.span {x}) (integralClosure R M ⧸ Ideal.span {y}) :=
    Algebra.IsIntegral.tower_top R
  have : Algebra.IsAlgebraic (R ⧸ Ideal.span {x}) (integralClosure R M ⧸ Ideal.span {y}) :=
    Algebra.IsIntegral.isAlgebraic
  have : Module.Free (FractionRing (R ⧸ Ideal.span {x}))
      (FractionRing (integralClosure R M ⧸ Ideal.span {y})) := Module.Free.of_divisionRing _ _
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, Algebra.IsAlgebraic.rank_fractionRing]
  refine lt_of_le_of_lt (rank_le (n := finrank K M) fun s hs => ?_) Cardinal.natCast_lt_aleph0
  let σ := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {y}))
  have hσ : ∀ t, Ideal.Quotient.mk (Ideal.span {y}) (σ t) = t :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  have hli := linearIndependent_of_quotient (K := K) (y := y) hx (s := fun i : s => σ i)
    (by simpa only [hσ] using hs)
  rw [← Fintype.card_coe]
  exact hli.fintype_card_le_finrank

omit [IsDomain R] [IsIntegrallyClosed R] in
/-- Let `y` lie in the integral closure `S` of `R` in `M`, with `yS` a prime ideal over `xR`. If `R/xR` is Japanese and the field of fractions of `S/yS` is finite over that of `R/xR`, then `S/yS` is a finite `R`-module. -/
theorem finite_quotient_of_isJapanese [IsNoetherianRing R] [IsDomain (R ⧸ Ideal.span {x})]
    (hJ : IsJapanese (R ⧸ Ideal.span {x})) [(Ideal.span {y}).IsPrime]
    [(Ideal.span {y}).LiesOver (Ideal.span {x})]
    [FiniteDimensional (FractionRing (R ⧸ Ideal.span {x}))
      (FractionRing (integralClosure R M ⧸ Ideal.span {y}))] :
    Module.Finite R (integralClosure R M ⧸ Ideal.span {y}) := by
  have : Algebra.IsIntegral R (integralClosure R M ⧸ Ideal.span {y}) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ R _) Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral (R ⧸ Ideal.span {x}) (integralClosure R M ⧸ Ideal.span {y}) :=
    Algebra.IsIntegral.tower_top R
  have hfin := hJ (FractionRing (integralClosure R M ⧸ Ideal.span {y}))
  have : IsNoetherian (R ⧸ Ideal.span {x}) (integralClosure (R ⧸ Ideal.span {x})
      (FractionRing (integralClosure R M ⧸ Ideal.span {y}))) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  let ι := IsScalarTower.toAlgHom (R ⧸ Ideal.span {x}) (integralClosure R M ⧸ Ideal.span {y})
    (FractionRing (integralClosure R M ⧸ Ideal.span {y}))
  let g := ι.codRestrict (integralClosure _ _) fun t => (Algebra.IsIntegral.isIntegral t).map ι
  have : Module.Finite (R ⧸ Ideal.span {x}) (integralClosure R M ⧸ Ideal.span {y}) :=
    Module.Finite.of_injective g.toLinearMap fun a b h =>
      IsFractionRing.injective _ (FractionRing (integralClosure R M ⧸ Ideal.span {y}))
        (congrArg Subtype.val h)
  exact Module.Finite.trans (R ⧸ Ideal.span {x}) _

end Core

/-- Let `R` be a Noetherian normal domain with field of fractions `K`, and let `x ≠ 0` in `R` with `R` complete for the `x`-adic topology and `R/xR` a Japanese domain. Let `M` be a finite extension of `K` such that `m ^ q` lies in `K` for each `m` in `M`, and such that `y ^ q = x` for some `y` in `M`. Then the integral closure of `R` in `M` is a finite `R`-module. -/
theorem finite_integralClosure_of_pow_eq {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {M : Type u} [Field M] [Algebra K M] [Algebra R M] [IsScalarTower R K M]
    [FiniteDimensional K M] {x : R} (hx : x ≠ 0) [IsAdicComplete (Ideal.span {x}) R]
    [IsDomain (R ⧸ Ideal.span {x})] (hJ : IsJapanese (R ⧸ Ideal.span {x})) {q : ℕ} (hq : 0 < q)
    (hpow : ∀ m : M, ∃ k : K, m ^ q = algebraMap K M k) {y : M}
    (hy : y ^ q = algebraMap R M x) : Module.Finite R (integralClosure R M) := by
  have hinj := algebraMap_injective_of_isFractionRing (R := R) (K := K) (M := M)
  let y' : integralClosure R M := ⟨y, IsIntegral.of_pow hq (hy ▸ isIntegral_algebraMap)⟩
  have hy' : (y' : M) ^ q = algebraMap R M x := hy
  have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have : (Ideal.span {y'}).IsPrime := isPrime_span_singleton_of_pow_eq hq hpow hx hy'
  have : (Ideal.span {y'}).LiesOver (Ideal.span {x}) :=
    liesOver_span_singleton_of_pow_eq hq hpow hx hy'
  have := finiteDimensional_fractionRing_quotient (K := K) (M := M) (y := y') hx
  have : Module.Finite R (integralClosure R M ⧸ Ideal.span {y'}) := finite_quotient_of_isJapanese hJ
  -- Generators of `S/yS` over `R`, lifted to `S`.
  obtain ⟨m, g₀, hg₀⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.fg_top (R := R) (M := integralClosure R M ⧸ Ideal.span {y'}))
  choose g hg using fun j => Ideal.Quotient.mk_surjective (g₀ j)
  -- Each `s` is a combination of the `y ^ i * gⱼ` with `i < k`, modulo `y ^ k`.
  have key : ∀ k : ℕ, ∀ s : integralClosure R M, ∃ c : ℕ → Fin m → R, ∃ a : integralClosure R M,
      a * y' ^ k = s - ∑ i ∈ Finset.range k, ∑ j, c i j • (y' ^ i * g j) := by
    intro k
    induction k with
    | zero => intro s; exact ⟨0, s, by simp⟩
    | succ k ih =>
      intro s
      obtain ⟨c, a, ha⟩ := ih s
      have hmem : Ideal.Quotient.mk (Ideal.span {y'}) a ∈ Submodule.span R (Set.range g₀) :=
        hg₀ ▸ Submodule.mem_top
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hmem
      have hb : a - ∑ j, d j • g j ∈ Ideal.span {y'} := by
        have h : Ideal.Quotient.mkₐ R (Ideal.span {y'}) (a - ∑ j, d j • g j) = 0 := by
          rw [map_sub, map_sum]
          simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk, hg]
          rw [hd, sub_self]
        rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hb
      have hsum : ∑ i ∈ Finset.range k, ∑ j, Function.update c k d i j • (y' ^ i * g j) =
          ∑ i ∈ Finset.range k, ∑ j, c i j • (y' ^ i * g j) :=
        Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
      have hlast : ∑ j, d j • (y' ^ k * g j) = y' ^ k * ∑ j, d j • g j := by
        rw [Finset.mul_sum]
        simp_rw [mul_smul_comm]
      refine ⟨Function.update c k d, b, ?_⟩
      rw [Finset.sum_range_succ, hsum, Function.update_self, hlast]
      linear_combination y' ^ k * hb + ha
  -- The integral closure is `x`-adically separated.
  have : IsHausdorff (Ideal.span {x}) (integralClosure R M) := ⟨fun s hs => by
    obtain ⟨r, hr⟩ := exists_pow_eq_algebraMap_of_isIntegral hpow s.2
    have hr0 : r = 0 := eq_zero_of_forall_pow_dvd_of_isHausdorff fun n => by
      have h := SModEq.zero.mp (hs n)
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists] at h
      obtain ⟨a, -, rfl⟩ := h
      obtain ⟨t, ht⟩ := exists_pow_eq_algebraMap_of_isIntegral hpow a.2
      have h' : r = x ^ (n * q) * t := hinj (by
        rw [← hr, map_mul, ← ht, map_pow, pow_mul, ← map_pow, ← mul_pow]
        congr 1
        exact Algebra.smul_def _ _)
      rw [h']
      exact Dvd.dvd.mul_right (pow_dvd_pow x (Nat.le_mul_of_pos_right n hq)) t
    have h : (s : M) ^ q = 0 := by rw [hr, hr0, map_zero]
    exact Subtype.ext (by rw [ZeroMemClass.coe_zero]; exact (pow_eq_zero_iff hq.ne').mp h)⟩
  -- The complete Nakayama lemma.
  have : IsPrecomplete (Ideal.span {x}) (Fin q × Fin m → R) := isPrecomplete_fun _
  let v : Fin q × Fin m → integralClosure R M := fun ij => y' ^ (ij.1 : ℕ) * g ij.2
  have hyq : y' ^ q = algebraMap R (integralClosure R M) x := Subtype.ext hy
  have hsurj : Function.Surjective
      ((Ideal.span {x} • ⊤ : Submodule R (integralClosure R M)).mkQ ∘ₗ
        Fintype.linearCombination R v) := by
    intro z
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨c, a, ha⟩ := key q s
    refine ⟨fun ij => c ij.1 ij.2, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨-a, Submodule.mem_top, ?_⟩
    have hf : Fintype.linearCombination R v (fun ij => c ij.1 ij.2) =
        ∑ i ∈ Finset.range q, ∑ j, c i j • (y' ^ i * g j) := by
      rw [Fintype.linearCombination_apply, Fintype.sum_prod_type,
        ← Fin.sum_univ_eq_sum_range (fun i => ∑ j, c i j • (y' ^ i * g j))]
    rw [hf, smul_neg, Algebra.smul_def, ← hyq]
    linear_combination -ha
  exact Module.Finite.of_surjective _ (surjective_of_mkQ_comp_surjective hsurj)

/-- Let `R` be a Noetherian normal domain of characteristic `p` with field of fractions `K`, and let `x ≠ 0` in `R` with `R` complete for the `x`-adic topology and `R/xR` a Japanese domain. Then the integral closure of `R` in each finite purely inseparable extension `M` of `K` is a finite `R`-module. -/
theorem finite_integralClosure_of_isAdicComplete_of_isPurelyInseparable {R : Type u} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K] {x : R} (hx : x ≠ 0)
    [IsAdicComplete (Ideal.span {x}) R] [IsDomain (R ⧸ Ideal.span {x})]
    (hJ : IsJapanese (R ⧸ Ideal.span {x})) (M : Type u) [Field M] [Algebra K M] [Algebra R M]
    [IsScalarTower R K M] [FiniteDimensional K M] [IsPurelyInseparable K M] :
    Module.Finite R (integralClosure R M) := by
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  let e := IsPurelyInseparable.exponent K M
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let Ω := AlgebraicClosure M
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap M Ω).injective p
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (algebraMap R K x)) hq
  -- The elements of `Ω` whose `p ^ e`-th power lies in `K`.
  let I₀ : IntermediateField K Ω :=
    (Subfield.comap (iterateFrobenius Ω p e) (algebraMap K Ω).fieldRange).toIntermediateField
      fun k => ⟨k ^ p ^ e, by rw [map_pow]; rfl⟩
  have hmemI₀ : ∀ z : Ω, z ∈ I₀ ↔ ∃ k : K, algebraMap K Ω k = z ^ p ^ e := fun z => Iff.rfl
  let ι : M →ₐ[K] Ω := IsScalarTower.toAlgHom K M Ω
  have hyint : IsIntegral K y := IsIntegral.of_pow hq (hy ▸ isIntegral_algebraMap)
  have : FiniteDimensional K K⟮y⟯ := IntermediateField.adjoin.finiteDimensional hyint
  have : FiniteDimensional K ι.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι).toLinearEquiv
  let M'' : IntermediateField K Ω := ι.fieldRange ⊔ K⟮y⟯
  have hle : M'' ≤ I₀ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨m, rfl⟩
      obtain ⟨k, hk⟩ := IsPurelyInseparable.exponent_def' K p m
      exact (hmemI₀ _).mpr ⟨k, by rw [← map_pow, ← hk]; rfl⟩
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact (hmemI₀ _).mpr ⟨algebraMap R K x, hy.symm⟩
  have hpow : ∀ m : M'', ∃ k : K, m ^ p ^ e = algebraMap K M'' k := fun m => by
    obtain ⟨k, hk⟩ := (hmemI₀ _).mp (hle m.2)
    exact ⟨k, Subtype.ext hk.symm⟩
  let y'' : M'' := ⟨y, le_sup_right (a := ι.fieldRange) (IntermediateField.mem_adjoin_simple_self K y)⟩
  have hy'' : y'' ^ p ^ e = algebraMap R M'' x := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hy.trans (IsScalarTower.algebraMap_apply R K Ω x).symm
  have hfin := finite_integralClosure_of_pow_eq (K := K) hx hJ hq hpow hy''
  have : IsNoetherian R (integralClosure R M'') := isNoetherian_of_isNoetherianRing_of_finite _ _
  let f : M →ₐ[R] M'' := ((IntermediateField.inclusion le_sup_left).comp
    (AlgEquiv.ofInjectiveField ι).toAlgHom).restrictScalars R
  exact Module.Finite.of_injective f.mapIntegralClosure.toLinearMap fun a b h =>
    Subtype.ext (f.injective (congrArg Subtype.val h))

/-- **Tate's lemma** [Stacks, Tag 0322], in characteristic `p`. Let `R` be a Noetherian normal domain of characteristic `p`, and let `x ≠ 0` in `R` such that `R` is complete for the `x`-adic topology and `R/xR` is a Japanese domain. Then `R` is Japanese. -/
theorem isJapanese_of_isAdicComplete_span_singleton {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R)
    (hx : x ≠ 0) [IsAdicComplete (Ideal.span {x}) R] [IsDomain (R ⧸ Ideal.span {x})]
    (hJ : IsJapanese (R ⧸ Ideal.span {x})) : IsJapanese R := by
  intro L _ _ _ _ _
  exact finite_integralClosure_of_isPurelyInseparable R (FractionRing R) L fun M _ _ _ _ _ _ =>
    finite_integralClosure_of_isAdicComplete_of_isPurelyInseparable (K := FractionRing R) p hx hJ M

end Singularity.Algebra
