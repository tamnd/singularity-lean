/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Embedded
import Singularity.Algebra.Regular
import Singularity.Algebra.RegularLocus

/-!
# Elements with a regular quotient extend to a regular system of parameters

Let `(R, 𝔪)` be a regular local ring and let `g_1, ..., g_m` be elements of `R` such that `R / (g_1, ..., g_m)` is a regular local ring of dimension `dim R - m`. Then the `g_i` are distinct, and they are members of a regular system of parameters of `R`. This is the converse of Corollary 1.2.7 of Volume 1 of the handbook ([Mat89, Theorem 14.2], Stacks tag 00NQ). The case `m = 1` is `exists_isRegularSystemOfParameters_eq_span_singleton`. The `g_i` lie in `𝔪`, since `R / (g_1, ..., g_m)` is local.

## Main results

* `Singularity.exists_finset_maximalIdeal_eq_sup_span`: if `R / I` is local, then `𝔪 = I + (t)` for a set `t` with at most as many elements as the maximal ideal of `R / I` needs generators.
* `Singularity.exists_isRegularSystemOfParameters_range_subset`: the local form.
* `Singularity.exists_isRegularSystemOfParameters_localization_range_subset`: the form at a prime `p` of a ring `A` with `A_p` regular, for elements `g_i` of `A` such that `A_p / (g) A_p` is regular of dimension `dim A_p - m`.
* `Singularity.exists_isRegularSystemOfParameters_localization_quotient_range_subset`: the same with the hypothesis on the localization `(A / (g))_p` of the quotient. If `A` and `A / (g)` are regular rings, the two regularity hypotheses hold by instances.

## The proof

Let `I = (g_1, ..., g_m)` and `n = dim R / I`. The maximal ideal of `R / I` has `n` generators. Their lifts `y_1, ..., y_n`, together with the `g_i`, generate `𝔪`. These are at most `m + n = dim R` elements, and `𝔪` needs at least `dim R` generators. So the `g_i` and the `y_j` are `dim R` distinct elements, and they form a regular system of parameters.

## References

* [Mat89] H. Matsumura, *Commutative ring theory*, 1989.
* [Sta] The Stacks project authors, *The Stacks project*.
-/

open IsLocalRing Ideal

universe u

namespace Singularity

variable {R : Type u} [CommRing R]

/-- Let `I` be an ideal of a local ring `R` such that `R / I` is a Noetherian local ring. Then `𝔪 = I + (t)` for a finite set `t` with at most as many elements as the maximal ideal of `R / I` needs generators: lift a minimal set of generators. -/
theorem exists_finset_maximalIdeal_eq_sup_span [IsLocalRing R] (I : Ideal R)
    [IsLocalRing (R ⧸ I)] [IsNoetherianRing (R ⧸ I)] :
    ∃ t : Finset R, t.card ≤ (maximalIdeal (R ⧸ I)).spanFinrank ∧
      maximalIdeal R = I ⊔ span (t : Set R) := by
  classical
  obtain ⟨u, hucard, huspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (R ⧸ I)).fg_of_isNoetherianRing
  have huspan : span (u : Set (R ⧸ I)) = maximalIdeal (R ⧸ I) := huspan
  set f := Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
  have hf : ⇑(Ideal.Quotient.mk I) ∘ f = id := Function.comp_surjInv _
  refine ⟨u.image f, Finset.card_image_le.trans hucard.le, ?_⟩
  have hmap : (I ⊔ span (u.image f : Set R)).map (Ideal.Quotient.mk I) =
      maximalIdeal (R ⧸ I) := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Finset.coe_image,
      ← Set.image_comp, hf, Set.image_id, huspan]
  rw [← IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (K := maximalIdeal (R ⧸ I))), ← hmap,
    Ideal.comap_map_mk le_sup_left]

/-- Let `R` be a regular local ring and let `g_i ∈ R`, indexed by a finite type `ι`, be such that `R / (g)` is a regular local ring of dimension `dim R - #ι`. Then the `g_i` are distinct members of a regular system of parameters of `R` ([Mat89, Theorem 14.2], Stacks tag 00NQ). -/
theorem exists_isRegularSystemOfParameters_range_subset [IsRegularLocalRing R] {ι : Type*}
    [Fintype ι] (g : ι → R) [IsRegularLocalRing (R ⧸ span (Set.range g))]
    (h : ringKrullDim (R ⧸ span (Set.range g)) + Fintype.card ι = ringKrullDim R) :
    ∃ s : Finset R, IsRegularSystemOfParameters s ∧ Set.range g ⊆ s ∧ Function.Injective g := by
  classical
  obtain ⟨t, htcard, ht⟩ := exists_finset_maximalIdeal_eq_sup_span (span (Set.range g))
  set s := Finset.univ.image g ∪ t
  have hspan : span (s : Set R) = maximalIdeal R := by
    rw [ht, Finset.coe_union, span_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  obtain ⟨n, hn⟩ := Algebra.exists_ringKrullDim_eq_natCast (R ⧸ span (Set.range g))
  have hQ : (maximalIdeal (R ⧸ span (Set.range g))).spanFinrank = n := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ span (Set.range g))
    rw [hn] at this
    exact_mod_cast this
  have hR : (maximalIdeal R).spanFinrank = n + Fintype.card ι := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [← h, hn] at this
    exact_mod_cast this
  have hle : (maximalIdeal R).spanFinrank ≤ s.card := by
    rw [← hspan]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans_eq
      (Set.ncard_coe_finset s)
  have hs : s.card ≤ (Finset.univ.image g).card + t.card := Finset.card_union_le _ _
  have himg : (Finset.univ.image g).card ≤ Finset.univ.card := Finset.card_image_le
  rw [Finset.card_univ] at himg
  have hcard : (Finset.univ.image g).card = (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    omega
  refine ⟨s, ⟨hspan, ?_⟩, ?_, Set.injOn_univ.mp ?_⟩
  · rw [show s.card = (maximalIdeal R).spanFinrank by omega]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  · rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem g
      (Finset.mem_univ i)))
  · simpa using Finset.card_image_iff.mp hcard

variable {A : Type u} [CommRing A]

/-- The form at a prime. Let `p` be a prime of a ring `A` such that `A_p` is a regular local ring, and let `g_i ∈ A`, indexed by a finite type `ι`, be such that `A_p / (g) A_p` is a regular local ring of dimension `dim A_p - #ι`. Then the images of the `g_i` in `A_p` are distinct members of a regular system of parameters of `A_p`. The `g_i` lie in `p`. -/
theorem exists_isRegularSystemOfParameters_localization_range_subset (p : Ideal A) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] {ι : Type*} [Fintype ι] (g : ι → A)
    [IsRegularLocalRing
      (Localization.AtPrime p ⧸ (span (Set.range g)).map (algebraMap A (Localization.AtPrime p)))]
    (h : ringKrullDim (Localization.AtPrime p ⧸
        (span (Set.range g)).map (algebraMap A (Localization.AtPrime p))) + Fintype.card ι =
      ringKrullDim (Localization.AtPrime p)) :
    ∃ s : Finset (Localization.AtPrime p), IsRegularSystemOfParameters s ∧
      (∀ i, algebraMap A (Localization.AtPrime p) (g i) ∈ s) ∧
      Function.Injective fun i => algebraMap A (Localization.AtPrime p) (g i) := by
  have e : (span (Set.range g)).map (algebraMap A (Localization.AtPrime p)) =
      span (Set.range fun i => algebraMap A (Localization.AtPrime p) (g i)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e] at h
  have : IsRegularLocalRing (Localization.AtPrime p ⧸
      span (Set.range fun i => algebraMap A (Localization.AtPrime p) (g i))) := by
    rw [← e]
    infer_instance
  obtain ⟨s, hs, hgs, hinj⟩ := exists_isRegularSystemOfParameters_range_subset _ h
  exact ⟨s, hs, fun i => hgs ⟨i, rfl⟩, hinj⟩

/-- The form at a prime, with the hypothesis on the quotient. Let `p` be a prime of a ring `A` such that `A_p` is a regular local ring, and let `g_i ∈ p`, indexed by a finite type `ι`, be such that the localization of `A / (g)` at `p` is a regular local ring of dimension `dim A_p - #ι`. Then the images of the `g_i` in `A_p` are distinct members of a regular system of parameters of `A_p`. The localization of `A / (g)` at `p` is `A_p / (g) A_p` (`Algebra.localizationQuotientEquiv`). -/
theorem exists_isRegularSystemOfParameters_localization_quotient_range_subset (p : Ideal A)
    [p.IsPrime] [IsRegularLocalRing (Localization.AtPrime p)] {ι : Type*} [Fintype ι]
    (g : ι → A) (hg : ∀ i, g i ∈ p) [(p.map (Ideal.Quotient.mk (span (Set.range g)))).IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (p.map (Ideal.Quotient.mk (span (Set.range g)))))]
    (h : ringKrullDim (Localization.AtPrime (p.map (Ideal.Quotient.mk (span (Set.range g))))) +
        Fintype.card ι = ringKrullDim (Localization.AtPrime p)) :
    ∃ s : Finset (Localization.AtPrime p), IsRegularSystemOfParameters s ∧
      (∀ i, algebraMap A (Localization.AtPrime p) (g i) ∈ s) ∧
      Function.Injective fun i => algebraMap A (Localization.AtPrime p) (g i) := by
  have e := Algebra.localizationQuotientEquiv (span (Set.range g)) p
    (span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i))
  have := IsRegularLocalRing.of_ringEquiv e
  rw [ringKrullDim_eq_of_ringEquiv e] at h
  exact exists_isRegularSystemOfParameters_localization_range_subset p g h

end Singularity
