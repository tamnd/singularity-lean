/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Regular.SMul
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Finiteness is local when it holds after inverting a regular element

This file proves the globalization step of Nagata's criterion for the finiteness of the normalization (Appendix A.1.19 of the handbook, and Volume 10, Theorem 6.2.4, first clause). Let `A` be a Noetherian ring, let `M` be an `A`-module and let `f ∈ A` be a nonzerodivisor on `M`. Assume that `M` is finite after inverting `f`, in the form: there is a finitely generated submodule `N₀` of `M` with `f ^ n • c ∈ N₀` for every `c ∈ M` and some `n`. Assume also that `M` is finite at every maximal ideal `m`, in the form: there is a finitely generated submodule `N` of `M` such that for every `c ∈ M` some `s ∉ m` has `s • c ∈ N`. Then `M` is a finite `A`-module.

In the application, `A` is a Noetherian domain, `M` is the integral closure of `A` in a finite extension of its fraction field, and `f` is a nonzero element with `A_f` normal.

The proof has two steps.

First, the local step. Let `p` be a prime ideal, and let `B` be a finitely generated submodule of `M` such that every `c ∈ M` has some `s ∉ p` with `s • c ∈ B`. The submodule `T = {c ∈ M | f • c ∈ B}` is finitely generated, since `c ↦ f • c` maps it injectively into `B`, and `B` is Noetherian. Taking the product of the elements `s` for finitely many generators of `T` gives one `s ∉ p` with `s • T ⊆ B`. By induction on `k`, if `f ^ k • c ∈ B` then `s ^ k • c ∈ B`: from `f ^ k • (f • c) ∈ B` we get `s ^ k • (f • c) ∈ B`, so `s ^ k • c ∈ T` and `s ^ (k + 1) • c ∈ B`. With `B = N₀ ⊔ N`, every `c ∈ M` has `s ^ k • c ∈ B` for some `k`, with `s` independent of `c`.

Second, the global step. The elements `s` obtained for all maximal ideals generate the unit ideal, so finitely many of them `s₁, …, sᵣ` do. Let `B` be the sum of the corresponding submodules. For `c ∈ M`, the ideal `{a | a • c ∈ B}` contains a power of each `sᵢ`, so its radical is the unit ideal, and `c ∈ B`. Thus `M = B` is finitely generated.

## Main results

* `Singularity.Algebra.exists_forall_pow_smul_mem_of_isSMulRegular`: the local step. For a prime `p` and a finitely generated submodule `B` that is `M` near `p`, there is one `s ∉ p` with `s ^ k • c ∈ B` whenever `f ^ k • c ∈ B`.
* `Singularity.Algebra.module_finite_of_isSMulRegular_of_forall_isMaximal`: the globalization step of Nagata's criterion. If `M` is finite after inverting a nonzerodivisor `f` and finite at each maximal ideal, then `M` is finite.
* `Singularity.Algebra.exists_fg_forall_smul_mem_of_isLocalizedModule`: if a localization `Mₚ` of `M` at a submonoid `S` is finite, then a finitely generated submodule of `M` contains `s • c` for every `c ∈ M` and some `s ∈ S`.
* `Singularity.Algebra.module_finite_of_isSMulRegular_of_finite_localizedModule`: the same criterion with localized modules: if `M_f` is finite over `A_f` and `M_m` is finite over `A_m` for every maximal ideal `m`, then `M` is finite.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Lemma 4 in Section 31 (the proof of Theorem 31.5 there).
* [Stacks] The Stacks project, Lemma 10.162.9 (tag 0BI1) and Lemma 10.23.2.
-/

universe u v

namespace Singularity

namespace Algebra

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]

/-- The local step of the globalization. Let `A` be Noetherian, `f ∈ A` a nonzerodivisor on `M`, `p` a prime ideal and `B` a finitely generated submodule of `M` such that every `c ∈ M` has some `s ∉ p` with `s • c ∈ B`. Then one `s ∉ p` works uniformly on the `f`-power torsion of `M ⧸ B`: if `f ^ k • c ∈ B` then `s ^ k • c ∈ B`. -/
theorem exists_forall_pow_smul_mem_of_isSMulRegular [IsNoetherianRing A] {f : A}
    (hf : IsSMulRegular M f) {B : Submodule A M} (hB : B.FG) {p : Ideal A} (hp : p.IsPrime)
    (hloc : ∀ c : M, ∃ s ∉ p, s • c ∈ B) :
    ∃ s ∉ p, ∀ (k : ℕ) (c : M), f ^ k • c ∈ B → s ^ k • c ∈ B := by
  classical
  -- `T = {c | f • c ∈ B}` maps injectively into `B` by `c ↦ f • c`.
  let T : Submodule A M := B.comap (f • LinearMap.id)
  have hT : ∀ c : M, c ∈ T ↔ f • c ∈ B := fun c => Iff.rfl
  have : IsNoetherian A B := isNoetherian_of_fg_of_noetherian B hB
  let φ : T →ₗ[A] B :=
    LinearMap.codRestrict B ((f • LinearMap.id).comp T.subtype) (fun x => x.2)
  have hφ : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val hxy
  have : IsNoetherian A T := isNoetherian_of_injective φ hφ
  have hTfg : T.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨S, hS⟩ := hTfg
  -- One `s ∉ p` that sends the generators of `T` into `B`.
  choose g hgp hgB using hloc
  refine ⟨∏ x ∈ S, g x, ?_, ?_⟩
  · intro h
    have := hp
    obtain ⟨x, -, hx⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp h
    exact hgp x hx
  have hsT : ∀ c ∈ T, (∏ x ∈ S, g x) • c ∈ B := by
    have hle : T ≤ B.comap ((∏ x ∈ S, g x) • LinearMap.id) := by
      rw [← hS, Submodule.span_le]
      intro x hx
      change (∏ x ∈ S, g x) • x ∈ B
      rw [← Finset.prod_erase_mul S g hx, mul_smul]
      exact B.smul_mem _ (hgB x)
    intro c hc
    exact hle hc
  intro k
  induction k with
  | zero => intro c hc; simpa using hc
  | succ k ih =>
    intro c hc
    have h1 : f ^ k • (f • c) ∈ B := by rwa [← mul_smul, ← pow_succ]
    have h2 : f • ((∏ x ∈ S, g x) ^ k • c) ∈ B := by
      rw [smul_comm]
      exact ih _ h1
    have h3 := hsT _ ((hT _).mpr h2)
    rwa [← mul_smul, ← pow_succ'] at h3

/-- The globalization step of Nagata's criterion. Let `A` be a Noetherian ring, `M` an `A`-module and `f ∈ A` a nonzerodivisor on `M`. Assume that a finitely generated submodule `N₀` contains `f ^ n • c` for every `c ∈ M` and some `n` (so `M` is finite after inverting `f`), and that for every maximal ideal `m` a finitely generated submodule `N` contains `s • c` for every `c ∈ M` and some `s ∉ m` (so `M` is finite at `m`). Then `M` is a finite `A`-module. -/
theorem module_finite_of_isSMulRegular_of_forall_isMaximal [IsNoetherianRing A] {f : A}
    (hf : IsSMulRegular M f) {N₀ : Submodule A M} (hN₀ : N₀.FG)
    (htors : ∀ c : M, ∃ n : ℕ, f ^ n • c ∈ N₀)
    (hloc : ∀ m : Ideal A, m.IsMaximal →
      ∃ N : Submodule A M, N.FG ∧ ∀ c : M, ∃ s ∉ m, s • c ∈ N) :
    Module.Finite A M := by
  classical
  have key : ∀ m : Ideal A, m.IsMaximal →
      ∃ B : Submodule A M, B.FG ∧ ∃ s ∉ m, ∀ c : M, ∃ k : ℕ, s ^ k • c ∈ B := by
    intro m hm
    obtain ⟨N, hN, hNm⟩ := hloc m hm
    obtain ⟨s, hs, H⟩ := exists_forall_pow_smul_mem_of_isSMulRegular hf (hN₀.sup hN) hm.isPrime
      (fun c => by
        obtain ⟨s, hs, h⟩ := hNm c
        exact ⟨s, hs, Submodule.mem_sup_right h⟩)
    refine ⟨N₀ ⊔ N, hN₀.sup hN, s, hs, fun c => ?_⟩
    obtain ⟨k, hk⟩ := htors c
    exact ⟨k, H k c (Submodule.mem_sup_left hk)⟩
  choose B hBfg s hs hB using key
  -- The elements `s` generate the unit ideal, so finitely many of them do.
  let S : Set A := {a | ∃ (m : Ideal A) (hm : m.IsMaximal), a = s m hm}
  have hspan : Ideal.span S = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact hs m hm (hle (Ideal.subset_span ⟨m, hm, rfl⟩))
  obtain ⟨t, htS, ht⟩ := (Ideal.span_eq_top_iff_finite S).mp hspan
  have hmem : ∀ a ∈ t, ∃ (m : Ideal A) (hm : m.IsMaximal), a = s m hm := fun a ha => htS ha
  choose mm hmm hmeq using hmem
  let Bt : Submodule A M := t.attach.sup fun a => B (mm a.1 a.2) (hmm a.1 a.2)
  have hBt : Bt.FG := Submodule.fg_finset_sup _ _ fun a _ => hBfg _ _
  have htop : Bt = ⊤ := by
    refine eq_top_iff.mpr fun c _ => ?_
    -- The ideal of `a` with `a • c ∈ Bt` has radical the unit ideal.
    let I : Ideal A := Bt.comap (LinearMap.toSpanSingleton A M c)
    have hI : ∀ a : A, a ∈ I ↔ a • c ∈ Bt := fun a => Iff.rfl
    have hrad : Ideal.span (t : Set A) ≤ I.radical := by
      rw [Ideal.span_le]
      intro a ha
      obtain ⟨k, hk⟩ := hB (mm a ha) (hmm a ha) c
      refine ⟨k, (hI _).mpr ?_⟩
      have hle : B (mm a ha) (hmm a ha) ≤ Bt :=
        Finset.le_sup (f := fun a : t => B (mm a.1 a.2) (hmm a.1 a.2))
          (Finset.mem_attach t ⟨a, ha⟩)
      rw [hmeq a ha]
      exact hle hk
    rw [ht, top_le_iff, Ideal.radical_eq_top] at hrad
    have h1 : (1 : A) ∈ I := hrad ▸ Submodule.mem_top
    simpa using (hI 1).mp h1
  exact ⟨htop ▸ hBt⟩

/-- A finite localization is generated by a finitely generated submodule up to denominators. Let `g : M → Mₚ` be a localization of `M` at a submonoid `S`, with `Mₚ` finite over the localization `Rₚ` of `A` at `S`. Then a finitely generated submodule `N` of `M` contains `s • c` for every `c ∈ M` and some `s ∈ S`. -/
theorem exists_fg_forall_smul_mem_of_isLocalizedModule {Rₚ Mₚ : Type*} [CommRing Rₚ]
    [Algebra A Rₚ] [AddCommGroup Mₚ] [Module A Mₚ] [Module Rₚ Mₚ] [IsScalarTower A Rₚ Mₚ]
    (S : Submonoid A) [IsLocalization S Rₚ] (g : M →ₗ[A] Mₚ) [IsLocalizedModule S g]
    [Module.Finite Rₚ Mₚ] :
    ∃ N : Submodule A M, N.FG ∧ ∀ c : M, ∃ s ∈ S, s • c ∈ N := by
  classical
  obtain ⟨T, hT⟩ := ‹Module.Finite Rₚ Mₚ›.fg_top
  choose x hx using IsLocalizedModule.surj S g
  let N : Submodule A M := Submodule.span A ((fun t => (x t).1) '' (T : Set Mₚ))
  refine ⟨N, Submodule.fg_span (T.finite_toSet.image _), fun c => ?_⟩
  -- The localization of `N` is all of `Mₚ`.
  have hNtop : N.localized' Rₚ S g = ⊤ := by
    rw [eq_top_iff, ← hT, Submodule.span_le]
    intro t ht
    refine ⟨(x t).1, Submodule.subset_span ⟨t, ht, rfl⟩, (x t).2, ?_⟩
    rw [IsLocalizedModule.mk'_eq_iff]
    exact (hx t).symm
  have hc : g c ∈ N.localized' Rₚ S g := hNtop ▸ Submodule.mem_top
  obtain ⟨m, hm, s, hms⟩ := hc
  rw [IsLocalizedModule.mk'_eq_iff, ← LinearMap.map_smul_of_tower] at hms
  obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := g) hms
  refine ⟨u * s, S.mul_mem u.2 s.2, ?_⟩
  have : ((u : A) * (s : A)) • c = u • m := by
    rw [hu, mul_smul]
    rfl
  rw [this]
  exact N.smul_of_tower_mem u hm

/-- The globalization step of Nagata's criterion, with localized modules. Let `A` be a Noetherian ring, `M` an `A`-module and `f ∈ A` a nonzerodivisor on `M`. If `M_f` is finite over `A_f` and `M_m` is finite over `A_m` for every maximal ideal `m`, then `M` is a finite `A`-module. -/
theorem module_finite_of_isSMulRegular_of_finite_localizedModule [IsNoetherianRing A] {f : A}
    (hf : IsSMulRegular M f)
    (hfin : Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) M))
    (hloc : ∀ (m : Ideal A) [m.IsMaximal],
      Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) :
    Module.Finite A M := by
  obtain ⟨N₀, hN₀, htors⟩ := exists_fg_forall_smul_mem_of_isLocalizedModule
    (Rₚ := Localization.Away f) (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) M)
  refine module_finite_of_isSMulRegular_of_forall_isMaximal hf hN₀ (fun c => ?_) (fun m hm => ?_)
  · obtain ⟨s, ⟨n, rfl⟩, hs⟩ := htors c
    exact ⟨n, hs⟩
  · have := hloc m
    obtain ⟨N, hN, hNm⟩ := exists_fg_forall_smul_mem_of_isLocalizedModule
      (Rₚ := Localization.AtPrime m) m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl M)
    exact ⟨N, hN, fun c => hNm c⟩

end Algebra

end Singularity
