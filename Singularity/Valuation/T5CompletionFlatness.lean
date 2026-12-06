/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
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
2. A local map `S → T` with `m_S T = m_T` gives a map `Ŝ → T̂` of the completions (`completionMap`). If the residue field of `T` is the image of `S`, this map is surjective (`completionMap_surjective`). This is (S4) for the module `T̂` and the generator `1`.
3. A surjection from a domain of finite dimension onto a ring of the same dimension is injective (`injective_of_ringKrullDim_le`). So `CompletionNormal` and `CompletionKrullDim` make `Ŝ → T̂` bijective.
4. If `Ŝ → T̂` is bijective, then `T` is flat over `S` (`flat_of_completionMap_bijective`). Indeed, `Ŝ` is flat over `S` (`AdicCompletion.flat_of_isNoetherian` of Mathlib) and `T → T̂` is faithfully flat, and flatness descends along a faithfully flat map (`flat_of_flat_of_faithfullyFlat`). Also `S` is regular when `T` is regular (`isRegularLocalRing_of_completionMap_bijective`), because `Ŝ` and `S` have the same embedding dimension (`AdicCompletion.spanFinrank_maximalIdeal_eq` of Mathlib).

The statement (S4) is true as the handbook states it. The part of (S5) that the proof uses is true. The statement `CompletionFlatness` needs the hypothesis that `S` is normal: for the local ring `S` of a nodal curve at the node and the local ring `T` of its normalization at one of the two points over the node, `S → T` is local with `m_S T = m_T`, equal residue fields and `dim S = dim T = 1`, but `T` is not flat over `S`. The statement `CompletionFlatness` has this hypothesis.

Mathlib has no henselization of a local ring and no excellent rings. So Lemma 9.87.3 and Proposition 9.87.4, which use the henselization (S1) and the ascent of normality (S3), and the other direction of Theorem 9.87.5, which uses the isolated rings of Proposition 9.86.8, stay out of Lean. The flatness that this file proves replaces the henselization in the direction of Theorem 9.87.5 that Target T5 uses.

## Main definitions

* `CompletionNormal k`: the completion of a normal local domain essentially of finite type over `k` is a normal domain (part of (S5)). This is a named statement, not an axiom.
* `CompletionKrullDim`: a Noetherian local ring and its completion have the same dimension. This is a named statement, not an axiom.
* `completionMap`: the map `Ŝ → T̂` of the completions.

## Main results

* `span_eq_top_of_isPrecomplete`: **(S4)** [Mat, Theorem 8.4].
* `completionMap_surjective`: the map `Ŝ → T̂` is surjective.
* `flat_of_flat_of_faithfullyFlat`: flatness descends along a faithfully flat map.
* `flat_of_completionMap_bijective`, `isRegularLocalRing_of_completionMap_bijective`: if `Ŝ → T̂` is bijective, then `T` is flat over `S`, and `S` is regular when `T` is regular.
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

/-! ### Descent of flatness and the injectivity of the map -/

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

/-- **If `Ŝ → T̂` is bijective, then `T` is flat over `S`.** The ring `Ŝ ≅ T̂` is flat over `S`, and `T → T̂` is faithfully flat, so `T` is flat over `S` by `flat_of_flat_of_faithfullyFlat`. -/
theorem flat_of_completionMap_bijective
    (hmap : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T)
    (hbij : Function.Bijective (completionMap hmap)) : Module.Flat S T := by
  let e := AlgEquiv.ofBijective (completionMap hmap) hbij
  have : Module.Flat S (AdicCompletion (maximalIdeal T) T) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv.symm
  have : Module.FaithfullyFlat T (AdicCompletion (maximalIdeal T) T) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact flat_of_flat_of_faithfullyFlat S T (AdicCompletion (maximalIdeal T) T)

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
