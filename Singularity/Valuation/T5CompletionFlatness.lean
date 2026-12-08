/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompletionMap
import Singularity.Valuation.T5IsolationCriterion
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# The completion step of the isolation criterion, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It proves the named statement `Singularity.T5IsolationCriterion.CompletionFlatness`, the completion step of the proof of Theorem 9.87.5 of the handbook (the isolation criterion), from two smaller named statements. Each of them is one standard fact of commutative algebra that is not in Mathlib.

* `CompletionNormal k` is the part of (S5) that the proof uses: the completion of a normal local domain essentially of finite type over `k` is a normal domain [EGA4, Scholie 7.8.3 (v)], [Mat, Section 32]. The ring is excellent, because it is essentially of finite type over a field, and the completion of an excellent normal local ring is normal.
* `CompletionKrullDim` says that a Noetherian local ring and its completion have the same dimension [Mat, Theorem 15.1], [AM, Corollary 11.19]. The handbook uses this fact without a name, in the sentences "`T̂` is a regular local domain of dimension `dim T`" and "`Ŝ_1` is a domain, of dimension `dim S_1`".

Everything else in the completion step is in Lean, with the results of Mathlib on adic completions.

1. (S4) [Mat, Theorem 8.4] is in Lean (`span_eq_top_of_isPrecomplete`), as the handbook states it, from `surjective_of_mkQ_comp_surjective` of Mathlib.
2. A local map `S → T` with `m_S T = m_T` gives a map `Ŝ → T̂` of the completions (`completionMap`). This map and the facts of items 3 and 4 are in `Singularity.Algebra.CompletionMap`. If the residue field of `T` is the image of `S`, this map is surjective (`completionMap_surjective`). This is (S4) for the module `T̂` and the generator `1`.
3. A surjection from a domain of finite dimension onto a ring of the same dimension is injective (`injective_of_ringKrullDim_le`). So `CompletionNormal` and `CompletionKrullDim` make `Ŝ → T̂` bijective.
4. If `Ŝ → T̂` is bijective, then `T` is flat over `S` (`flat_of_completionMap_bijective`). Indeed, `Ŝ` is flat over `S` (`AdicCompletion.flat_of_isNoetherian` of Mathlib) and `T → T̂` is faithfully flat, and flatness descends along a faithfully flat map (`flat_of_flat_of_faithfullyFlat`). Also `S` is regular when `T` is regular (`isRegularLocalRing_of_completionMap_bijective`), because `Ŝ` and `S` have the same embedding dimension (`AdicCompletion.spanFinrank_maximalIdeal_eq` of Mathlib).

The statement (S4) is true as the handbook states it. The part of (S5) that the proof uses is true. The statement `CompletionFlatness` needs the hypothesis that `S` is normal: for the local ring `S` of a nodal curve at the node and the local ring `T` of its normalization at one of the two points over the node, `S → T` is local with `m_S T = m_T`, equal residue fields and `dim S = dim T = 1`, but `T` is not flat over `S`. The statement `CompletionFlatness` has this hypothesis.

Mathlib has no henselization of a local ring and no excellent rings. So Lemma 9.87.3 and Proposition 9.87.4, which use the henselization (S1) and the ascent of normality (S3), and the other direction of Theorem 9.87.5, which uses the isolated rings of Proposition 9.86.8, stay out of Lean. The flatness that this file proves replaces the henselization in the direction of Theorem 9.87.5 that Target T5 uses.

## Main definitions

* `CompletionNormal k`: the completion of a normal local domain essentially of finite type over `k` is a normal domain (part of (S5)). This is a named statement, not an axiom.
* `CompletionKrullDim`: a Noetherian local ring and its completion have the same dimension. This is a named statement, not an axiom.

## Main results

* `span_eq_top_of_isPrecomplete`: **(S4)** [Mat, Theorem 8.4].
* `flat_of_flat_of_faithfullyFlat`: flatness descends along a faithfully flat map.
* `completionFlatness_of_completionNormal`: **the completion step of the proof of Theorem 9.87.5.** `CompletionNormal` and `CompletionKrullDim` give `CompletionFlatness`.
* `isolationCriterion_of_completionNormal`: **Theorem 9.87.5 of the handbook, with the repair R2 (b),** from `CompletionNormal` and `CompletionKrullDim`.

## References

* The handbook, Volume 9, Theorem 9.87.5, with (S4) and (S5).
* [Mat] H. Matsumura, *Commutative ring theory*, Theorem 8.4, Theorem 15.1 and Section 32.
* [EGA4] A. Grothendieck, *Éléments de géométrie algébrique IV*, Scholie 7.8.3.
* [AM] M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Corollary 11.19.
-/

open IsLocalRing

namespace Singularity

namespace T5CompletionFlatness

open T5RationalKrasnerTower T5IsolationCriterion
open Singularity.Algebra (completionMap completionMap_bijective flat_of_completionMap_bijective
  isRegularLocalRing_of_completionMap_bijective)

universe u v w

/-! ### The named statements -/

/-- **The completion of a normal local ring essentially of finite type over a field is normal (part of (S5) of the handbook).** Let `k` be a field and let `S` be a normal local domain, essentially of finite type over `k`. Then the completion `Ŝ` of `S` is a normal domain. The ring `S` is excellent, because it is essentially of finite type over a field, and the completion of an excellent normal local ring is normal [EGA4, Scholie 7.8.3 (v)], [Mat, Section 32]. Mathlib has no excellent rings, so this is a named statement. It is not an axiom. -/
def CompletionNormal (k : Type w) [Field k] : Prop :=
  ∀ (S : Type u) [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsLocalRing S] [Algebra k S],
    Algebra.EssFiniteType k S →
    IsDomain (AdicCompletion (maximalIdeal S) S) ∧
      IsIntegrallyClosed (AdicCompletion (maximalIdeal S) S)

/-- **The dimension of the completion.** A Noetherian local ring `A` and its completion `Â` have the same dimension [Mat, Theorem 15.1, for the flat local map `A → Â` with closed fibre a field], [AM, Corollary 11.19]. Mathlib does not have this fact, so this is a named statement. It is not an axiom. -/
def CompletionKrullDim : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A],
    ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim A

/-! ### The statement (S4) -/

/-- If `J` is an ideal of `A` and `ι` is finite, then `x ∈ J • A^ι` if and only if every coordinate of `x` lies in `J`. -/
theorem mem_smul_top_pi_iff {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Ideal A) (x : ι → A) : x ∈ J • (⊤ : Submodule A (ι → A)) ↔ ∀ i, x i ∈ J := by
  constructor
  · intro hx i
    refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun a b ha hb => ?_)
    · exact J.mul_mem_right (m i) hr
    · exact J.add_mem ha hb
  · intro h
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : (Pi.single i (x i) : ι → A) = x i • (Pi.single i 1 : ι → A) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hi]
    exact Submodule.smul_mem_smul (h i) Submodule.mem_top

/-- If `A` is precomplete for `J`, then so is `A^ι` for a finite set `ι`. -/
theorem isPrecomplete_pi {A : Type*} [CommRing A] (J : Ideal A) [IsPrecomplete J A]
    (ι : Type*) [Finite ι] : IsPrecomplete J (ι → A) := by
  classical
  have := Fintype.ofFinite ι
  have hA : ∀ (n : ℕ) (a b : A), a ≡ b [SMOD (J ^ n • ⊤ : Submodule A A)] ↔ a - b ∈ J ^ n := by
    intro n a b
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hP : ∀ (n : ℕ) (a b : ι → A),
      a ≡ b [SMOD (J ^ n • ⊤ : Submodule A (ι → A))] ↔ ∀ i, a i - b i ∈ J ^ n := by
    intro n a b
    rw [SModEq.sub_mem, mem_smul_top_pi_iff]
    rfl
  rw [isPrecomplete_iff]
  intro f hf
  have hc : ∀ i, ∃ L : A, ∀ n, f n i ≡ L [SMOD (J ^ n • ⊤ : Submodule A A)] := fun i =>
    IsPrecomplete.prec inferInstance fun {m n} hmn => (hA m _ _).mpr ((hP m _ _).mp (hf hmn) i)
  choose L hL using hc
  exact ⟨L, fun n => (hP n _ _).mpr fun i => (hA n _ _).mp (hL i n)⟩

/-- **(S4) of the handbook [Mat, Theorem 8.4].** Let `A` be precomplete for an ideal `J`, and let `M` be an `A`-module that is separated for the `J`-adic topology. If `M / J M` is generated by the images of finitely many elements `y_i`, then `M` is generated by the `y_i`. -/
theorem span_eq_top_of_isPrecomplete {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (J : Ideal A) [IsPrecomplete J A] [IsHausdorff J M] {ι : Type*} [Fintype ι] (y : ι → M)
    (hy : ∀ m : M, ∃ c : ι → A, m - ∑ i, c i • y i ∈ J • (⊤ : Submodule A M)) :
    Submodule.span A (Set.range y) = ⊤ := by
  have := isPrecomplete_pi J ι
  let f : (ι → A) →ₗ[A] M := Fintype.linearCombination A y
  have hf : Function.Surjective f := by
    refine surjective_of_mkQ_comp_surjective (I := J) fun z => ?_
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨c, hc⟩ := hy m
    refine ⟨c, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, ← neg_mem_iff, neg_sub]
    simpa [f, Fintype.linearCombination_apply] using hc
  rw [← Fintype.range_linearCombination]
  exact LinearMap.range_eq_top.mpr hf

/-! ### Descent of flatness -/

/-- **Flatness descends along a faithfully flat map.** Let `A → B → C` be ring maps. If `C` is faithfully flat over `B` and flat over `A`, then `B` is flat over `A`. -/
theorem flat_of_flat_of_faithfullyFlat (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.FaithfullyFlat B C] [Module.Flat A C] : Module.Flat A B := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  have hbc : ⇑(f.baseChange B) = ⇑(f.lTensor B) := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b n => rfl
  rw [← hbc, ← Module.FaithfullyFlat.lTensor_injective_iff_injective B C (f.baseChange B)]
  let eN := TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C N
  let eP := TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C P
  have key : ∀ x, eP ((f.baseChange B).lTensor C x) = f.lTensor C (eN x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c z =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
      | tmul b n =>
        simp [eN, eP, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          LinearMap.baseChange_tmul]
  have hinj : Function.Injective (eP ∘ (f.baseChange B).lTensor C) := by
    have : eP ∘ (f.baseChange B).lTensor C = f.lTensor C ∘ eN := funext key
    rw [this]
    exact (Module.Flat.lTensor_preserves_injective_linearMap f hf).comp eN.injective
  exact hinj.of_comp

/-- **The completion step of the proof of Theorem 9.87.5 of the handbook.** The named statements `CompletionNormal` (part of (S5)) and `CompletionKrullDim` give `CompletionFlatness`. Let `S → T` be a local map of local rings essentially of finite type over `k`, with `S` a normal domain, `T` regular with residue field `k`, `m_S T = m_T` and `dim S = dim T`. Then `Ŝ → T̂` is bijective, so `T` is flat over `S`. -/
theorem completionFlatness_of_completionNormal {k : Type w} [Field k]
    (h5 : CompletionNormal.{u, w} k) (hdS : CompletionKrullDim.{u})
    (hdT : CompletionKrullDim.{v}) : CompletionFlatness.{u, v, w} k := by
  intro S T _ _ _ _ _ _ _ _ _ _ _ hS hT hres hmap hdim
  have : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing k S
  have hres' : ∀ t : T, ∃ s : S, t - algebraMap S T s ∈ maximalIdeal T := fun t => by
    obtain ⟨c, hc⟩ := hres t
    exact ⟨algebraMap k S c, by rwa [← IsScalarTower.algebraMap_apply]⟩
  have := (h5 S hS).1
  exact flat_of_completionMap_bijective hmap
    (completionMap_bijective hmap hres' (hdS S) (hdT T) hdim)

/-- **Regularity in the completion step.** Under the hypotheses of `CompletionFlatness`, the named statements `CompletionNormal` and `CompletionKrullDim` give that `S` is a regular local ring. This is the sentence "Hence `Ŝ_1` is regular, and so `S_1` is regular" of the proof of Theorem 9.87.5. -/
theorem isRegularLocalRing_of_completionNormal {k : Type w} [Field k]
    (h5 : CompletionNormal.{u, w} k) (hdS : CompletionKrullDim.{u})
    (hdT : CompletionKrullDim.{v}) (S : Type u) (T : Type v) [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [IsLocalRing S] [CommRing T] [IsRegularLocalRing T] [Algebra k S]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] (hS : Algebra.EssFiniteType k S)
    (hres : ∀ a : T, ∃ c : k, a - algebraMap k T c ∈ maximalIdeal T)
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T)
    (hdim : ringKrullDim S = ringKrullDim T) : IsRegularLocalRing S := by
  have : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing k S
  have hres' : ∀ t : T, ∃ s : S, t - algebraMap S T s ∈ maximalIdeal T := fun t => by
    obtain ⟨c, hc⟩ := hres t
    exact ⟨algebraMap k S c, by rwa [← IsScalarTower.algebraMap_apply]⟩
  have := (h5 S hS).1
  exact isRegularLocalRing_of_completionMap_bijective hmap
    (completionMap_bijective hmap hres' (hdS S) (hdT T) hdim) hdim

/-- **Theorem 9.87.5 of the handbook (the isolation criterion), with the repair R2 (b).** The named statements `CompletionNormal` (part of (S5)) and `CompletionKrullDim` give `IsolationCriterion k F W`. -/
theorem isolationCriterion_of_completionNormal {k : Type w} {F : Type u} {Ω : Type v}
    [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (h5 : CompletionNormal.{u, w} k) (hdF : CompletionKrullDim.{u})
    (hdΩ : CompletionKrullDim.{v}) (W : ValuationSubring Ω) : IsolationCriterion k F W :=
  isolationCriterion_of_completionFlatness (completionFlatness_of_completionNormal h5 hdF hdΩ) W

end T5CompletionFlatness

end Singularity
