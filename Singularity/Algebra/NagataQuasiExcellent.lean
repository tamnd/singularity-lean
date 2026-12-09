/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.ExcellenceCores
import Singularity.Algebra.GRingQuotient
import Singularity.Algebra.JapaneseRegularCompletion
import Singularity.Algebra.NagataCriterion
import Singularity.Algebra.RegularIntegrallyClosed
import Singularity.Scheme.RegularLocusJ2

/-!
# A quasi-excellent ring with Nagata completions is a Nagata ring

This file proves the global step of the theorem that a quasi-excellent ring is a Nagata ring (Appendix A.1.19 of the handbook, and the first clause of Volume 10, Theorem 6.2.4). Let `D` be a Noetherian domain that is J-2 and whose localizations at maximal ideals are Japanese. Then `D` is Japanese. A quasi-excellent ring `A` all of whose quotient domains have Nagata completions at their maximal ideals is then a Nagata ring, by the local step `Singularity.Algebra.IsGRing.isJapanese_of_isNagataRing_adicCompletion`.

Let `K` be the field of fractions of `D`, `L` a finite extension of `K` and `M` the integral closure of `D` in `L`. The proof checks the two hypotheses of Nagata's criterion `Singularity.Algebra.module_finite_of_isSMulRegular_of_forall_isMaximal`.

First, `M` is finite after inverting one nonzero `f ∈ D`. There is a subalgebra `B₀` of `L` that is a finite `D`-module with field of fractions `L`. Since `D` is J-2, the regular locus of `B₀` is open. It contains the generic point, so it contains a basic open set `D(g)` with `g ≠ 0`. For each prime `P` of `B₀` with `g ∉ P`, the ring `(B₀)_P` is regular, hence integrally closed. So for `c ∈ L` integral over `B₀`, the ideal of `x ∈ B₀` with `x c ∈ B₀` is contained in no prime avoiding `g`, and `g ^ n c ∈ B₀` for some `n`. As `B₀` is integral over `D`, a nonzero `f ∈ D` is a multiple of `g` in `B₀`.

Second, at a maximal ideal `m` of `D`, the integral closure of `D_m` in `L` is finite because `D_m` is Japanese. Clearing the denominators of finitely many generators gives a finitely generated `D`-submodule `N` of `M` with `s c ∈ N` for every `c ∈ M` and some `s ∉ m`.

## Main results

* `Singularity.Algebra.exists_fg_forall_smul_mem_integralClosure`: if the integral closure of a localization `M⁻¹D` in `L` is finite, a finitely generated submodule of the integral closure of `D` contains `s c` for every `c` and some `s ∈ M`.
* `Singularity.Algebra.exists_ne_zero_forall_isInteger_pow_smul`: for a domain `B` with open regular locus and field of fractions `L`, there is `g ≠ 0` with `g ^ n c ∈ B` for each `c ∈ L` integral over `B` and some `n`.
* `Singularity.Algebra.isJapanese_of_isJ2`: a Noetherian J-2 domain whose localizations at maximal ideals are Japanese is Japanese.
* `Singularity.Algebra.isJapanese_of_isGRing_of_isJ2`: a Noetherian domain that is a G-ring and J-2, and whose completions at maximal ideals are Nagata rings, is Japanese.
* `Singularity.Algebra.IsQuasiExcellent.isNagataRing`: a quasi-excellent ring whose quotient domains have Nagata completions at their maximal ideals is a Nagata ring.

## References

* [Mat80] H. Matsumura, Commutative Algebra, second edition, Theorem 78 in Section 34.
* [Stacks] The Stacks project, Lemma 10.162.9 (tag 0BI1) and Lemma 15.52.5 (tag 07QV).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing nonZeroDivisors

/-- Let `Dₘ` be the localization of `D` at a submonoid `S`, and let `L` be a `Dₘ`-algebra such that the integral closure of `Dₘ` in `L` is a finite `Dₘ`-module. Then a finitely generated `D`-submodule `N` of the integral closure of `D` in `L` contains `s • c` for every `c` and some `s ∈ S`. Each generator `y` of the integral closure of `Dₘ` has a multiple `t y` integral over `D`, and the coefficients of `c` in these generators have a common denominator. -/
theorem exists_fg_forall_smul_mem_integralClosure {D Dₘ L : Type u} [CommRing D] [CommRing Dₘ]
    [CommRing L] [Algebra D Dₘ] [Algebra D L] [Algebra Dₘ L] [IsScalarTower D Dₘ L]
    (S : Submonoid D) [IsLocalization S Dₘ] [Module.Finite Dₘ (integralClosure Dₘ L)] :
    ∃ N : Submodule D (integralClosure D L), N.FG ∧
      ∀ c : integralClosure D L, ∃ s ∈ S, s • c ∈ N := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := Dₘ) (M := integralClosure Dₘ L)
  choose t ht using fun y : integralClosure Dₘ L =>
    IsIntegral.exists_multiple_integral_of_isLocalization S (y : L) y.2
  let t₀ : D := ∏ y ∈ T, (t y : D)
  have ht₀ : t₀ ∈ S := Submonoid.prod_mem _ fun y _ => (t y).2
  have hint : ∀ y ∈ T, IsIntegral D (t₀ • (y : L)) := fun y hy => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun y => (t y : D)) hy
    have h1 := ht y
    rw [Submonoid.smul_def] at h1
    have h2 : t₀ = (t y : D) * e := he
    rw [h2, mul_comm, mul_smul]
    exact Subalgebra.smul_mem (integralClosure D L) h1 e
  let gen : T → integralClosure D L := fun y => ⟨t₀ • (y.1 : L), hint y.1 y.2⟩
  refine ⟨Submodule.span D (Set.range gen), Submodule.fg_span (Set.finite_range gen),
    fun c => ?_⟩
  have hc : IsIntegral Dₘ (c : L) := c.2.tower_top
  have hcmem : (⟨c, hc⟩ : integralClosure Dₘ L) ∈
      Submodule.span Dₘ (T : Set (integralClosure Dₘ L)) := hT ▸ Submodule.mem_top
  obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.1 hcmem
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples S T a
  choose b hb using hu
  refine ⟨(u : D) * t₀, S.mul_mem u.2 ht₀, ?_⟩
  have hcL : (c : L) = ∑ y ∈ T, algebraMap Dₘ L (a y) * (y : L) := by
    have := congrArg Subtype.val ha
    simpa [Algebra.smul_def] using this.symm
  have key : ((u : D) * t₀) • c = ∑ y ∈ T.attach, b y.1 y.2 • gen y := by
    apply Subtype.ext
    simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, gen]
    rw [Algebra.smul_def, hcL, Finset.mul_sum, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hby : algebraMap D L (b y.1 y.2) = algebraMap D L (u : D) * algebraMap Dₘ L (a y.1) := by
      rw [IsScalarTower.algebraMap_apply D Dₘ L, hb y.1 y.2, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply]
    rw [Algebra.smul_def, Algebra.smul_def, hby, map_mul]
    ring
  rw [key]
  exact Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

/-- Let `B` be a domain whose regular locus is open, with field of fractions `L`. Then there is `g ≠ 0` in `B` such that for each `c ∈ L` integral over `B`, some `g ^ n • c` lies in `B`. The regular locus contains the generic point, hence a basic open set `D(g)`. At a prime `P` with `g ∉ P` the ring `B_P` is regular, hence integrally closed, so `c ∈ B_P`. So the ideal of `x ∈ B` with `x • c ∈ B` lies in no prime avoiding `g`, and `g` lies in its radical. -/
theorem exists_ne_zero_forall_isInteger_pow_smul {B L : Type u} [CommRing B] [IsDomain B]
    [Field L] [Algebra B L] [IsFractionRing B L] (hB : IsOpen (regularLocus B)) :
    ∃ g : B, g ≠ 0 ∧ ∀ c : L, IsIntegral B c →
      ∃ n : ℕ, IsLocalization.IsInteger B (g ^ n • c) := by
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∈ regularLocus B := by
    rw [mem_regularLocus]
    have hm : maximalIdeal (Localization.AtPrime (⊥ : Ideal B)) = ⊥ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    let := (isField_iff_maximalIdeal_eq.2 hm).toField
    infer_instance
  obtain ⟨_, ⟨g, rfl⟩, hgmem, hgsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hbot hB
  have hg0 : g ≠ 0 := fun h => (PrimeSpectrum.mem_basicOpen g _).1 hgmem (h ▸ Ideal.zero_mem _)
  refine ⟨g, hg0, fun c hc => ?_⟩
  let K := FractionRing B
  let e : L ≃ₐ[B] K := IsLocalization.algEquiv B⁰ L K
  have hcK : IsIntegral B (e c) := hc.map e
  let I : Ideal B :=
    { carrier := {x | IsLocalization.IsInteger B (x • e c)}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, add_smul] at hx hy ⊢
        exact IsLocalization.isInteger_add hx hy
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, zero_smul]
        exact IsLocalization.isInteger_zero
      smul_mem' := fun a x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_smul] at hx ⊢
        exact IsLocalization.isInteger_smul hx }
  have hgI : g ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hIP, hP⟩
    by_contra hgP
    have hreg : IsRegularLocalRing (Localization.AtPrime P) :=
      hgsub ((PrimeSpectrum.mem_basicOpen g ⟨P, hP⟩).2 hgP)
    have := isIntegrallyClosed_of_isRegularLocalRing (Localization.AtPrime P)
    have hc' : IsIntegral (Localization.AtPrime P) (e c) := hcK.tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).1 this hc'
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.mk'_surjective P.primeCompl y
    replace hrt : IsLocalization.mk' (Localization.AtPrime P) r t = y := hrt
    have htI : (t : B) ∈ I := by
      refine ⟨r, ?_⟩
      rw [Algebra.smul_def, ← hy, ← hrt, IsScalarTower.algebraMap_apply B (Localization.AtPrime P) K,
        IsScalarTower.algebraMap_apply B (Localization.AtPrime P) K (t : B), ← map_mul,
        IsLocalization.mk'_spec']
    exact t.2 (hIP htI)
  obtain ⟨n, hn⟩ := hgI
  obtain ⟨r, hr⟩ := hn
  refine ⟨n, r, ?_⟩
  apply e.injective
  rw [AlgEquiv.commutes, map_smul]
  exact hr

/-- Let `K` and `K'` be fields with algebra maps to a field `L` such that the image of `K` lies in the image of `K'`. If `L` is a finite extension of `K`, then it is a finite extension of `K'`. -/
theorem module_finite_of_range_le {K K' L : Type u} [Field K] [Field K'] [Field L] [Algebra K L]
    [Algebra K' L] [Module.Finite K L]
    (h : (algebraMap K L).range ≤ (algebraMap K' L).range) : Module.Finite K' L := by
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := K) (M := L)
  refine ⟨⟨T, eq_top_iff.2 ?_⟩⟩
  rintro x -
  have hx : x ∈ Submodule.span K (T : Set L) := hT ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul k y _ hy =>
    obtain ⟨k', hk'⟩ := h ⟨k, rfl⟩
    rw [Algebra.smul_def, ← hk', ← Algebra.smul_def]
    exact Submodule.smul_mem _ k' hy

section Japanese

attribute [local instance] FractionRing.liftAlgebra

/-- Let `D` be a Noetherian domain that is J-2, and assume that `D_m` is Japanese for every maximal ideal `m`. Then `D` is Japanese ([Stacks, Tag 0BI1] and [Mat80, Theorem 78]). For a finite extension `L` of the field of fractions, the integral closure of `D` in `L` is finite after inverting a nonzero `f ∈ D`, by the openness of the regular locus of a finite `D`-subalgebra of `L` with field of fractions `L`, and it is finite at every maximal ideal. Nagata's criterion concludes. -/
theorem isJapanese_of_isJ2 {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D]
    (hJ : IsJ2 D) (hloc : ∀ (m : Ideal D) [m.IsMaximal], IsJapanese (Localization.AtPrime m)) :
    IsJapanese D := by
  intro L _ _ _ _ _
  have hinj : Function.Injective (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq D (FractionRing D) L]
    exact (algebraMap (FractionRing D) L).injective.comp (IsFractionRing.injective D _)
  obtain ⟨B₀, hB₀, hB₀loc⟩ := exists_finite_subalgebra_isLocalization D L
  have : IsFractionRing B₀ L := by
    refine IsLocalization.of_le (M := Algebra.algebraMapSubmonoid B₀ D⁰) _ ?_ fun r hr => ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero ha (hinj ?_)
      rw [map_zero]
      exact congrArg Subtype.val h0
    · exact isUnit_iff_ne_zero.2 fun h0 => nonZeroDivisors.ne_zero hr (Subtype.ext h0)
  -- The element `g` from the regular locus of `B₀`, and a nonzero multiple `f ∈ D`.
  obtain ⟨g, hg0, hg⟩ := exists_ne_zero_forall_isInteger_pow_smul (L := L) (hJ B₀)
  have hgint : IsIntegral D g := Algebra.IsIntegral.isIntegral g
  obtain ⟨f, hfmem, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hg0 (Ideal.mem_span_singleton_self g) hgint)
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hfmem)
  have hB₀le : B₀ ≤ integralClosure D L := fun b hb =>
    (Algebra.IsIntegral.isIntegral (⟨b, hb⟩ : B₀)).map B₀.val
  let ι : B₀ →ₗ[D] integralClosure D L := (Subalgebra.inclusion hB₀le).toLinearMap
  have hreg : IsSMulRegular (integralClosure D L) f := fun x y hxy => by
    have h1 : algebraMap D L f * x = algebraMap D L f * y := by
      simpa [Algebra.smul_def] using congrArg Subtype.val hxy
    exact Subtype.ext (mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 hf0) h1)
  refine module_finite_of_isSMulRegular_of_forall_isMaximal hreg (N₀ := LinearMap.range ι)
    (by rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map ι) (fun c => ?_)
    (fun m _ => ?_)
  · obtain ⟨n, b, hb⟩ := hg c (c.2.tower_top)
    refine ⟨n, ⟨h ^ n * b, Subtype.ext ?_⟩⟩
    change ((h ^ n * b : B₀) : L) = f ^ n • (c : L)
    have hfg : algebraMap D L f = (h : L) * (g : L) := by
      rw [IsScalarTower.algebraMap_apply D B₀ L, ← hh]
      rfl
    have hb' : (b : L) = (g : L) ^ n * c := by
      rw [Algebra.smul_def, map_pow] at hb
      exact hb
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Algebra.smul_def, map_pow, hfg, hb']
    ring
  · let Dₘ := Localization.AtPrime m
    have hunit : ∀ s : m.primeCompl, IsUnit (algebraMap D L s) := fun s =>
      isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 fun h0 => s.2 (h0 ▸ m.zero_mem))
    let : Algebra Dₘ L := (IsLocalization.lift (M := m.primeCompl) hunit).toAlgebra
    have : IsScalarTower D Dₘ L :=
      IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq hunit x).symm
    have : FaithfulSMul Dₘ L := by
      rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj m.primeCompl x
      have ha : algebraMap D L a = 0 := by
        rw [IsScalarTower.algebraMap_apply D Dₘ L, ← hs, map_mul, hx, zero_mul]
      rw [(map_eq_zero_iff _ hinj).1 ha, map_zero] at hs
      exact (IsLocalization.map_units Dₘ s).mul_left_eq_zero.1 hs
    have : Module.Finite (FractionRing Dₘ) L := by
      refine module_finite_of_range_le (K := FractionRing D) ?_
      rintro _ ⟨k, rfl⟩
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective D⁰ k
      refine ⟨algebraMap Dₘ (FractionRing Dₘ) (algebraMap D Dₘ a) /
        algebraMap Dₘ (FractionRing Dₘ) (algebraMap D Dₘ s), ?_⟩
      dsimp only
      rw [map_div₀, IsFractionRing.mk'_eq_div, map_div₀,
        ← IsScalarTower.algebraMap_apply Dₘ (FractionRing Dₘ) L,
        ← IsScalarTower.algebraMap_apply Dₘ (FractionRing Dₘ) L,
        ← IsScalarTower.algebraMap_apply D Dₘ L, ← IsScalarTower.algebraMap_apply D Dₘ L,
        ← IsScalarTower.algebraMap_apply D (FractionRing D) L,
        ← IsScalarTower.algebraMap_apply D (FractionRing D) L]
    have : Module.Finite Dₘ (integralClosure Dₘ L) := hloc m L
    obtain ⟨N, hN, hNm⟩ := exists_fg_forall_smul_mem_integralClosure (Dₘ := Dₘ) (L := L)
      m.primeCompl
    exact ⟨N, hN, fun c => by
      obtain ⟨s, hs, hsc⟩ := hNm c
      exact ⟨s, hs, hsc⟩⟩

end Japanese

/-- Let `D` be a Noetherian domain that is a G-ring and J-2. If the completion of `D_m` is a Nagata ring for every maximal ideal `m`, then `D` is Japanese. Each `D_m` is a local G-ring, so it is Japanese by the local step. -/
theorem isJapanese_of_isGRing_of_isJ2 {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D]
    (hG : IsGRing D) (hJ : IsJ2 D)
    (hC : ∀ (m : Ideal D) [m.IsMaximal], IsNagataRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))) :
    IsJapanese D :=
  isJapanese_of_isJ2 hJ fun m _ =>
    (hG.of_isLocalization m.primeCompl (Localization.AtPrime m)).isJapanese_of_isNagataRing_adicCompletion
      (hC m)

/-- **A quasi-excellent ring is a Nagata ring, given the complete case** (Appendix A.1.19, and the first clause of Volume 10, Theorem 6.2.4). Let `A` be a quasi-excellent ring, and assume that for each quotient domain `D` of `A` and each maximal ideal `m` of `D`, the completion of `D_m` is a Nagata ring. Then `A` is a Nagata ring. Each quotient domain `D` is Noetherian, a G-ring and J-2. -/
theorem IsQuasiExcellent.isNagataRing {A : Type u} [CommRing A] (hA : IsQuasiExcellent A)
    (hC : ∀ (D : Type u) [CommRing D] [IsDomain D] [Algebra A D],
      Function.Surjective (algebraMap A D) → ∀ (m : Ideal D) [m.IsMaximal], IsNagataRing
        (AdicCompletion (maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))) :
    IsNagataRing A := by
  have := hA.isNoetherianRing
  refine ⟨this, fun D _ _ _ hsurj => ?_⟩
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hsurj
  have : Algebra.FiniteType A D :=
    Algebra.FiniteType.of_surjective (Algebra.ofId A D) hsurj
  exact isJapanese_of_isGRing_of_isJ2 (hA.isGRing.of_surjective (algebraMap A D) hsurj)
    (hA.isJ2.of_finiteType D) (hC D hsurj)

end Singularity.Algebra
