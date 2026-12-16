/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FlatLocal
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The map of the completions of a local map

Let `S → T` be a map of Noetherian local rings with `m_S T = m_T`. This file gives the map `Ŝ → T̂` of the completions and the facts on it that the completion steps of the handbook use: in the proof of Theorem 9.87.5 of Volume 9 (the isolation criterion), and in Step 1 of the proof of Theorem 9.1.4 of Volume 10, where `S` is the localization of `κ[Q ⊕ ℕ^c]` at `𝔫` and `T` is the completion of a log regular local ring.

## Main definitions

* `completionMap`: the map `Ŝ → T̂` of the completions.

## Main results

* `completionMap_surjective`: if the residue field of `T` is the image of `S`, the map `Ŝ → T̂` is surjective.
* `injective_of_ringKrullDim_le`: a surjection from a domain of finite dimension onto a ring of at least the same dimension is injective.
* `flat_of_completionMap_bijective`, `isRegularLocalRing_of_completionMap_bijective`: if `Ŝ → T̂` is bijective, then `T` is flat over `S`, and `S` is regular when `T` is regular.
* `completionMap_bijective`: if `Ŝ` is a domain and `S`, `Ŝ`, `T`, `T̂` have the same dimension, the map `Ŝ → T̂` is bijective.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity.Algebra

/-! ### The map of the completions -/

section CompletionMap

variable {S : Type*} {T : Type*} [CommRing S] [IsLocalRing S] [CommRing T] [IsLocalRing T]
  [Algebra S T]

/-- If `m_S T = m_T`, then `m_S^n` maps into `m_T^n`. -/
theorem pow_le_comap (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T) (n : ℕ) :
    maximalIdeal S ^ n ≤ (maximalIdeal T ^ n).comap (Algebra.ofId S T) := by
  intro x hx
  have : algebraMap S T x ∈ (maximalIdeal S ^ n).map (algebraMap S T) :=
    Ideal.mem_map_of_mem _ hx
  rwa [Ideal.map_pow, hmap] at this

/-- **The map `Ŝ → T̂` of the completions.** Let `S → T` be a map of local rings with `m_S T = m_T`. The maps `Ŝ → S / m_S^n → T / m_T^n` are compatible, so they give a map `Ŝ → T̂` of `S`-algebras. -/
noncomputable def completionMap (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T) :
    AdicCompletion (maximalIdeal S) S →ₐ[S] AdicCompletion (maximalIdeal T) T :=
  AdicCompletion.liftAlgHom (maximalIdeal T)
    (fun n => (Ideal.quotientMapₐ (maximalIdeal T ^ n) (Algebra.ofId S T)
      (pow_le_comap hmap n)).comp (AdicCompletion.evalₐ (maximalIdeal S) n))
    (fun {m n} hle => by
      ext x
      obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
      have h := AdicCompletion.Ideal.mk_eq_mk (maximalIdeal S) hle c
      rw [Ideal.Quotient.eq] at h
      simp only [AlgHom.comp_apply, AdicCompletion.evalₐ_mk, Ideal.quotient_map_mkₐ,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]
      rw [Ideal.Quotient.eq]
      have := pow_le_comap hmap m h
      simpa [map_sub] using this)

omit [IsLocalRing S] in
theorem algebraMap_completion_apply (s : S) :
    algebraMap S (AdicCompletion (maximalIdeal T) T) s =
      algebraMap T (AdicCompletion (maximalIdeal T) T) (algebraMap S T s) := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply]
  rfl

omit [IsLocalRing S] in
instance isScalarTower_completion :
    IsScalarTower S T (AdicCompletion (maximalIdeal T) T) :=
  IsScalarTower.of_algebraMap_eq fun s => algebraMap_completion_apply (T := T) s

variable [IsNoetherianRing S] [IsNoetherianRing T]

/-- The map `Ŝ → T̂` maps the maximal ideal of `Ŝ` onto the maximal ideal of `T̂`. -/
theorem map_maximalIdeal_completionMap
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T) :
    (maximalIdeal (AdicCompletion (maximalIdeal S) S)).map (completionMap hmap).toRingHom =
      maximalIdeal (AdicCompletion (maximalIdeal T) T) := by
  have hcomp : (completionMap hmap).toRingHom.comp
      (algebraMap S (AdicCompletion (maximalIdeal S) S)) =
      (algebraMap T (AdicCompletion (maximalIdeal T) T)).comp (algebraMap S T) := by
    refine RingHom.ext fun s => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes]
    exact algebraMap_completion_apply (T := T) s
  rw [AdicCompletion.maximalIdeal_eq_map (R := S), Ideal.map_map, hcomp, ← Ideal.map_map, hmap,
    ← AdicCompletion.maximalIdeal_eq_map]

/-- **The map `Ŝ → T̂` is surjective.** Let `S → T` be a map of Noetherian local rings with `m_S T = m_T`, such that each element of `T` is congruent modulo `m_T` to an element of `S`. Then `Ŝ → T̂` is surjective. This is (S4) for the `Ŝ`-module `T̂`, which is separated, and the generator `1` of `T̂ / m_S T̂`. -/
theorem completionMap_surjective
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T)
    (hres : ∀ t : T, ∃ s : S, t - algebraMap S T s ∈ maximalIdeal T) :
    Function.Surjective (completionMap hmap) := by
  have hm := map_maximalIdeal_completionMap hmap
  have : IsHausdorff ((maximalIdeal (AdicCompletion (maximalIdeal S) S)).map
      (completionMap hmap).toRingHom) (AdicCompletion (maximalIdeal T) T) := by
    rw [hm]
    infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal (AdicCompletion _ S))
    (completionMap hmap).toRingHom fun z => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (maximalIdeal T) y)
  obtain ⟨s, hs⟩ := hres t
  refine ⟨algebraMap S _ s, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, hm, AdicCompletion.maximalIdeal_eq_map,
    ← AdicCompletion.ker_evalOneₐ_eq_map _ (maximalIdeal T).fg_of_isNoetherianRing,
    RingHom.mem_ker]
  have h1 : (completionMap hmap).toRingHom (algebraMap S _ s) =
      AdicCompletion.of (maximalIdeal T) T (algebraMap S T s) := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
      AdicCompletion.algebraMap_apply]
  rw [h1]
  change AdicCompletion.evalOneₐ (maximalIdeal T) (_ - y) = 0
  rw [map_sub, AdicCompletion.evalOneₐ_of, ← ht, sub_eq_zero, Ideal.Quotient.eq,
    ← neg_mem_iff, neg_sub]
  exact hs

end CompletionMap

/-! ### The injectivity of the map -/

/-- **A surjection from a domain onto a ring of the same finite dimension is injective.** Let `R` be a domain of finite dimension, and let `φ : R → R'` be a surjective ring map with `dim R ≤ dim R'`. Then `φ` is injective. -/
theorem injective_of_ringKrullDim_le {R R' : Type*} [CommRing R] [IsDomain R] [CommRing R']
    (φ : R →+* R') (hφ : Function.Surjective φ) (hfin : ringKrullDim R < ⊤)
    (hdim : ringKrullDim R ≤ ringKrullDim R') : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
  by_contra hx0
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0)
  have h2 : ringKrullDim R' ≤ ringKrullDim (R ⧸ Ideal.span {x}) := by
    refine ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (Ideal.span {x}) φ fun a ha => ?_) ?_
    · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hx, mul_zero]
    · intro y
      obtain ⟨a, rfl⟩ := hφ y
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have h3 : ringKrullDim R + 1 ≤ ringKrullDim R :=
    le_trans (add_le_add (hdim.trans h2) le_rfl) h1
  have hbot : ringKrullDim R ≠ ⊥ :=
    ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := R))
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hbot
  rw [← hd] at h3 hfin
  have hd' : d ≠ ⊤ := fun h => by simp [h] at hfin
  lift d to ℕ using hd'
  have h4 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : ℕ) := by
    exact_mod_cast h3
  have h5 : d + 1 ≤ d := by
    exact_mod_cast h4
  omega

/-! ### The completion step -/

section Step

variable {S : Type*} {T : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [CommRing T]
  [IsLocalRing T] [IsNoetherianRing T] [Algebra S T]

/-- **If `Ŝ → T̂` is bijective, then `T` is flat over `S`.** The ring `Ŝ ≅ T̂` is flat over `S`, and `T → T̂` is faithfully flat, so `T` is flat over `S` by `flat_of_faithfullyFlat_of_flat`. -/
theorem flat_of_completionMap_bijective
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T)
    (hbij : Function.Bijective (completionMap hmap)) : Module.Flat S T := by
  let e := AlgEquiv.ofBijective (completionMap hmap) hbij
  have : Module.Flat S (AdicCompletion (maximalIdeal T) T) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv.symm
  have : Module.FaithfullyFlat T (AdicCompletion (maximalIdeal T) T) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact flat_of_faithfullyFlat_of_flat S T (AdicCompletion (maximalIdeal T) T)

/-- **The completion step, for abstract local rings.** Let `S → T` be a map of Noetherian local rings with `m_S T = m_T`, such that each element of `T` is congruent modulo `m_T` to an element of `S`. Suppose that `Ŝ` is a domain of dimension `dim S`, that `dim T̂ = dim T` and that `dim S = dim T`. Then `Ŝ → T̂` is bijective. So `T` is flat over `S`, and `S` is regular when `T` is regular. -/
theorem completionMap_bijective
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T)
    (hres : ∀ t : T, ∃ s : S, t - algebraMap S T s ∈ maximalIdeal T)
    [IsDomain (AdicCompletion (maximalIdeal S) S)]
    (hdS : ringKrullDim (AdicCompletion (maximalIdeal S) S) = ringKrullDim S)
    (hdT : ringKrullDim (AdicCompletion (maximalIdeal T) T) = ringKrullDim T)
    (hdim : ringKrullDim S = ringKrullDim T) :
    Function.Bijective (completionMap hmap) := by
  have hsurj := completionMap_surjective hmap hres
  refine ⟨injective_of_ringKrullDim_le (completionMap hmap).toRingHom hsurj ?_ ?_, hsurj⟩
  · rw [hdS]
    exact ringKrullDim_lt_top
  · rw [hdS, hdT, hdim]

end Step

/-- **If `Ŝ → T̂` is bijective and `T` is regular, then `S` is regular.** The rings `S`, `Ŝ ≅ T̂` and `T` have the same embedding dimension, and `dim S = dim T`. -/
theorem isRegularLocalRing_of_completionMap_bijective {S : Type*} {T : Type*} [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [CommRing T] [IsRegularLocalRing T] [Algebra S T]
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T)
    (hbij : Function.Bijective (completionMap hmap)) (hdim : ringKrullDim S = ringKrullDim T) :
    IsRegularLocalRing S := by
  let e := (AlgEquiv.ofBijective (completionMap hmap) hbij).toRingEquiv
  rw [isRegularLocalRing_iff, hdim, ← AdicCompletion.spanFinrank_maximalIdeal_eq,
    ← Ideal.spanFinrank_map_eq_of_ringEquiv e, map_ringEquiv_maximalIdeal e,
    AdicCompletion.spanFinrank_maximalIdeal_eq, IsRegularLocalRing.spanFinrank_maximalIdeal]


end Singularity.Algebra
