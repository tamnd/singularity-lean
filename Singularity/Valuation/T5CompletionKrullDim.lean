/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CompletionFlatness
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.GoingDown

/-!
# The dimension of the completion of a Noetherian local ring, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It proves the named statement `Singularity.T5CompletionFlatness.CompletionKrullDim`: a Noetherian local ring `A` and its completion `Â` have the same dimension [Mat, Theorem 15.1 and its corollaries], [Stacks, Tag 07NV]. The handbook uses this fact without a name in the proof of Theorem 9.87.5. So `CompletionFlatness` and the isolation criterion (Theorem 9.87.5) now follow from the single named statement `CompletionNormal` (part of (S5)).

The proof has two parts.

1. **The completion is Noetherian** (`isNoetherianRing_adicCompletion`) [Mat, Theorem 8.12], [AM, Theorem 10.26]. Mathlib does not have this fact. Let `x_1, ..., x_n` generate the maximal ideal `m` of `A`, and let `P = A[X_1, ..., X_n]` with the ideal `I = (X_1, ..., X_n)`. The map `P → A` with `X_i ↦ x_i` sends `I` onto `m`, so it gives a map `P̂ → Â` of the completions (`adicMap`). This map is surjective by (S4) (`adicMap_surjective`). Mathlib identifies `P̂` with the ring of power series `A[[X_1, ..., X_n]]`, and this ring is Noetherian. So `Â` is Noetherian.
2. **The dimension formula for a flat local map.** The map `A → Â` is flat (`AdicCompletion.flat_of_isNoetherian` of Mathlib), so it has going down. For a map with going down and a prime `P` of `Â` over the prime `p` of `A`, Mathlib proves `ht P = ht p + ht (P / p Â)` (`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`, [Mat, Theorem 15.1]). For `P = m_Â` and `p = m`, we have `m Â = m_Â`, so the last term is the height of the zero ideal of the residue field, which is `0`. So `dim Â = ht m_Â = ht m = dim A`.

## Main definitions

* `adicMap`: the map `Â → B̂` of completions for a map `A → B` that sends `I` into `J`.

## Main results

* `adicMap_surjective`: the map `Â → B̂` is surjective if `B` is local, `I B = m_B` and the residue field of `B` is the image of `A`.
* `isNoetherianRing_adicCompletion`: the completion of a Noetherian local ring is Noetherian.
* `ringKrullDim_adicCompletion`, `completionKrullDim`: **the named statement `CompletionKrullDim`.**
* `completionFlatness_of_completionNormal'`, `isolationCriterion_of_completionNormal'`, `isRegularLocalRing_of_completionNormal'`: `CompletionNormal` alone gives `CompletionFlatness`, Theorem 9.87.5 (the isolation criterion), with the repair R2 (b), and the regularity of `S` in the completion step.

## References

* The handbook, Volume 9, Theorem 9.87.5.
* [Mat] H. Matsumura, *Commutative ring theory*, Theorem 8.12 and Theorem 15.1.
* [AM] M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Theorem 10.26 and Corollary 11.19.
* [Stacks] The Stacks project, Tag 07NV.
-/

open IsLocalRing

namespace Singularity

namespace T5CompletionKrullDim

open T5RationalKrasnerTower T5IsolationCriterion T5CompletionFlatness

universe u v w

/-! ### The map of completions -/

section AdicMap

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) (J : Ideal B)

/-- If `I B ⊆ J`, then `I^n` maps into `J^n`. -/
theorem pow_le_comap_pow (h : I.map (algebraMap A B) ≤ J) (n : ℕ) :
    I ^ n ≤ (J ^ n).comap (Algebra.ofId A B) := by
  intro x hx
  have : algebraMap A B x ∈ (I ^ n).map (algebraMap A B) := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h n this

/-- **The map `Â → B̂` of completions.** Let `A → B` be a ring map that sends the ideal `I` into the ideal `J`. The maps `Â → A / I^n → B / J^n` are compatible, so they give a map `Â → B̂` of `A`-algebras. -/
noncomputable def adicMap (h : I.map (algebraMap A B) ≤ J) :
    AdicCompletion I A →ₐ[A] AdicCompletion J B :=
  AdicCompletion.liftAlgHom J
    (fun n => (Ideal.quotientMapₐ (J ^ n) (Algebra.ofId A B)
      (pow_le_comap_pow I J h n)).comp (AdicCompletion.evalₐ I n))
    (fun {m n} hle => by
      ext x
      obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
      have h' := AdicCompletion.Ideal.mk_eq_mk I hle c
      rw [Ideal.Quotient.eq] at h'
      simp only [AlgHom.comp_apply, AdicCompletion.evalₐ_mk, Ideal.quotient_map_mkₐ,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]
      rw [Ideal.Quotient.eq]
      have := pow_le_comap_pow I J h m h'
      simpa [map_sub] using this)

omit [Algebra A B] in
theorem algebraMap_adicCompletion_apply [Algebra A B] (a : A) :
    algebraMap A (AdicCompletion J B) a = AdicCompletion.of J B (algebraMap A B a) :=
  AdicCompletion.algebraMap_apply _ _

/-- **The map `Â → B̂` is surjective.** Let `A → B` be a ring map with `B` Noetherian and local, and let `I` be a finitely generated ideal of `A` with `I B = m_B`. If each element of `B` is congruent modulo `m_B` to an element of `A`, then `Â → B̂` is surjective. This is (S4) for the `Â`-module `B̂`, which is separated, and the generator `1` of `B̂ / I B̂`. -/
theorem adicMap_surjective [IsNoetherianRing B] [IsLocalRing B] (hI : I.FG)
    (hmap : I.map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) :
    Function.Surjective (adicMap I (maximalIdeal B) hmap.le) := by
  have := AdicCompletion.isAdicComplete_self I hI
  set f := adicMap I (maximalIdeal B) hmap.le
  have hcomp : (f : AdicCompletion I A →+* AdicCompletion (maximalIdeal B) B).comp
      (algebraMap A (AdicCompletion I A)) =
      (algebraMap B (AdicCompletion (maximalIdeal B) B)).comp (algebraMap A B) := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.commutes]
    exact algebraMap_adicCompletion_apply (maximalIdeal B) a
  have hm : (I.map (algebraMap A (AdicCompletion I A))).map
      (f : AdicCompletion I A →+* AdicCompletion (maximalIdeal B) B) =
      maximalIdeal (AdicCompletion (maximalIdeal B) B) := by
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hmap, ← AdicCompletion.maximalIdeal_eq_map]
  have : IsHausdorff ((I.map (algebraMap A (AdicCompletion I A))).map
      (f : AdicCompletion I A →+* AdicCompletion (maximalIdeal B) B))
      (AdicCompletion (maximalIdeal B) B) := by
    rw [hm]
    infer_instance
  refine surjective_of_mk_map_comp_surjective (I := I.map (algebraMap A (AdicCompletion I A)))
    (f : AdicCompletion I A →+* AdicCompletion (maximalIdeal B) B) fun z => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (maximalIdeal B) y)
  obtain ⟨s, hs⟩ := hres t
  refine ⟨algebraMap A _ s, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, hm, AdicCompletion.maximalIdeal_eq_map,
    ← AdicCompletion.ker_evalOneₐ_eq_map _ (maximalIdeal B).fg_of_isNoetherianRing,
    RingHom.mem_ker]
  have h1 : (f : AdicCompletion I A →+* AdicCompletion (maximalIdeal B) B) (algebraMap A _ s) =
      AdicCompletion.of (maximalIdeal B) B (algebraMap A B s) := by
    rw [AlgHom.coe_toRingHom, AlgHom.commutes]
    exact algebraMap_adicCompletion_apply (maximalIdeal B) s
  rw [h1]
  change AdicCompletion.evalOneₐ (maximalIdeal B) (_ - y) = 0
  rw [map_sub, AdicCompletion.evalOneₐ_of, ← ht, sub_eq_zero, Ideal.Quotient.eq,
    ← neg_mem_iff, neg_sub]
  exact hs

end AdicMap

/-! ### The completion is Noetherian -/

/-- **The completion of a Noetherian local ring is Noetherian** [Mat, Theorem 8.12], [AM, Theorem 10.26]. Let the finite set `s` generate the maximal ideal of `A`. The map `A[X_s] → A` with `X_x ↦ x` gives a surjection from the completion `A[[X_s]]` of `A[X_s]` onto `Â`, and `A[[X_s]]` is Noetherian. -/
theorem isNoetherianRing_adicCompletion (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : IsNoetherianRing (AdicCompletion (maximalIdeal A) A) := by
  obtain ⟨s, hs⟩ := (maximalIdeal A).fg_of_isNoetherianRing
  let _ : Algebra (MvPolynomial s A) A :=
    (MvPolynomial.aeval (Subtype.val : s → A)).toRingHom.toAlgebra
  have hX : (algebraMap (MvPolynomial s A) A ∘ MvPolynomial.X) = Subtype.val :=
    funext fun i => MvPolynomial.aeval_X _ i
  have hmap : (MvPolynomial.idealOfVars s A).map (algebraMap (MvPolynomial s A) A) =
      maximalIdeal A := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp, hX]
    convert hs using 2
    ext x
    simp
  have hres : ∀ b : A, ∃ p : MvPolynomial s A,
      b - algebraMap (MvPolynomial s A) A p ∈ maximalIdeal A := fun b => by
    refine ⟨MvPolynomial.C b, ?_⟩
    have : algebraMap (MvPolynomial s A) A (MvPolynomial.C b) = b := MvPolynomial.aeval_C _ b
    rw [this, sub_self]
    exact Ideal.zero_mem _
  have hsurj := adicMap_surjective _ (MvPolynomial.idealOfVars_fg s A) hmap hres
  have : IsNoetherianRing (AdicCompletion (MvPolynomial.idealOfVars s A) (MvPolynomial s A)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv s A).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ _ hsurj

/-! ### The dimension of the completion -/

/-- **A Noetherian local ring and its completion have the same dimension** [Mat, Theorem 15.1], [Stacks, Tag 07NV]. The map `A → Â` is flat, so it has going down, and `m_A Â = m_Â`. So `ht m_Â = ht m_A + ht (m_Â / m_A Â) = ht m_A`. -/
theorem ringKrullDim_adicCompletion (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim A := by
  have := isNoetherianRing_adicCompletion A
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    (maximalIdeal (AdicCompletion (maximalIdeal A) A))
  have hle : maximalIdeal (AdicCompletion (maximalIdeal A) A) ≤
      (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) :=
    AdicCompletion.maximalIdeal_eq_map.le
  have hne : (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ≠ ⊤ := by
    rw [← AdicCompletion.maximalIdeal_eq_map]
    exact (maximalIdeal.isMaximal _).ne_top
  have : Nontrivial (AdicCompletion (maximalIdeal A) A ⧸
      (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A))) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  rw [Ideal.map_mk_eq_bot_of_le hle, Ideal.height_bot, add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A), h]

/-- **The named statement `CompletionKrullDim` holds.** -/
theorem completionKrullDim : CompletionKrullDim.{u} := fun A _ _ _ =>
  ringKrullDim_adicCompletion A

/-! ### The completion step and the isolation criterion -/

/-- **The completion step of the proof of Theorem 9.87.5, from `CompletionNormal` alone.** The named statement `CompletionNormal` (part of (S5)) gives `CompletionFlatness`. -/
theorem completionFlatness_of_completionNormal' {k : Type w} [Field k]
    (h5 : CompletionNormal.{u, w} k) : CompletionFlatness.{u, v, w} k :=
  completionFlatness_of_completionNormal h5 completionKrullDim completionKrullDim

/-- **Theorem 9.87.5 of the handbook (the isolation criterion), with the repair R2 (b), from `CompletionNormal` alone.** -/
theorem isolationCriterion_of_completionNormal' {k : Type w} {F : Type u} {Ω : Type v}
    [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (h5 : CompletionNormal.{u, w} k) (W : ValuationSubring Ω) :
    IsolationCriterion k F W :=
  isolationCriterion_of_completionNormal h5 completionKrullDim completionKrullDim W

/-- **Regularity in the completion step, from `CompletionNormal` alone.** Under the hypotheses of `CompletionFlatness`, the named statement `CompletionNormal` gives that `S` is a regular local ring. This is `isRegularLocalRing_of_completionNormal` with `completionKrullDim` for `S` and for `T`. -/
theorem isRegularLocalRing_of_completionNormal' {k : Type w} [Field k]
    (h5 : CompletionNormal.{u, w} k) (S : Type u) (T : Type v) [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [IsLocalRing S] [CommRing T] [IsRegularLocalRing T] [Algebra k S]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] (hS : Algebra.EssFiniteType k S)
    (hres : ∀ a : T, ∃ c : k, a - algebraMap k T c ∈ maximalIdeal T)
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T)
    (hdim : ringKrullDim S = ringKrullDim T) : IsRegularLocalRing S :=
  isRegularLocalRing_of_completionNormal h5 completionKrullDim completionKrullDim S T hS hres hmap
    hdim

end T5CompletionKrullDim

end Singularity
