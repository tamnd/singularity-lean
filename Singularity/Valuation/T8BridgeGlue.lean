/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8RelativeNagata
import Singularity.Valuation.T8RemovalModel

/-!
# The gluing step of the bridge in the language of models

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). It is the gluing step of Lemma 12.14.10 and of Proposition 12.14.11 of Volume 9 of the handbook (Steps 1 and 2 of the proof), in the language of the models of Zariski.

Let `X` be a model with integrally closed charts, let `Ũ` be an open set of `X`, given by a model `U` with `HasLocalRingsIn U X`, and let `F ⊆ K` be a finite set with a nonzero element. Let `N` be the set of the centers on `U` where the ideal that `F` generates is not principal, and let `Z` be the closure of `N` in `X`. The center of a valuation `V` on `X` lies in `Z` if and only if `T8RemovalModel.IsInNonPrincipalClosure V U X F`.

1. The open set `X \ Z` is a model `X°` (`exists_complementModel`). Its charts are the basic open sets `D(s)` of the charts `C` of `X`. Here `D(s)` is `C[1/s]`, and the file uses its normalization, which is the same ring because `C` is integrally closed. A valuation has a center on `X°` if and only if it has a center on `X` outside `Z`.
2. The gluing (`isModel_glue`). Let `W_U` be a model with integrally closed charts that dominates `U` and that is an isomorphism over `Ũ \ Z`. Then `W₀ = W_U ∪ X°` is a model with integrally closed charts that dominates `X`. Outside `Z`, the model `W₀` has the local rings of `X`.

With the theorem of Nagata (`T8RelativeNagata.exists_relativeCompletion`), the model `W₀` has a complete normal model over `X` that agrees with `W_U` above `W_U` and with `X` outside `Z` (`exists_completion_glue`). If `W_U` is a weak principalization of `F` over `Ũ`, this gives the conclusion of `T8RemovalModel.WeakPrincipalizationFourModel` (`weakPrincipalizationFourModel_conclusion_of_glue`).

## The proof of part 1

The set `Z` is closed. This is the step that needs care, because the closure of a set of points is not in general the set of the specializations of its points. Here it is so, because `N` is closed in `Ũ` and `Ũ` is noetherian.
* For a chart `A` of `U`, the locus in `Spec A` where `F` is not principal is the closed set `V(I)` of the ideal `I = Σ_f Π_g (A : g/f)` (`not_isPrincipalAtCenter_iff`). Here `(A : z)` is the ideal of the denominators of `z` (`denIdeal`), and `z` is in the local ring at a prime `P` if and only if `(A : z) ⊄ P` (`mem_centerLocalRing_iff_not_le`).
* `I` has finitely many minimal primes, and each is the center of a valuation (theorem of Chevalley). Each point of `V(I)` is a specialization of one of these generic points (`exists_generic`). So the center of `V` on `X` lies in `Z` if and only if it is a specialization of one of finitely many generic points `ν` (`isInNonPrincipalClosure_iff_of_generic`).
* On a chart `C` of `X` that `V` contains, the center of `V` specializes the center of `ν` if and only if `ν` contains `C` and the center of `ν` on `C` is in the center of `V` (`centerSpecializes_iff`). So `Z ∩ Spec C = V(J)` for the product `J` of the centers of the generic points `ν ⊇ C`. The ideal `J` is finitely generated, and the generators `s` of `J` give the basic open sets `D(s)` that cover `Spec C \ Z` (`exists_finset_basicOpen`).

## Main definitions

* `denIdeal A z`: the ideal of the elements `a ∈ A` with `a z ∈ A`.
* `nonPrincipalIdeal A F`: the ideal of `A` that cuts out the locus where `F` is not principal.
* `basicChart C s`: the normalization of `C[1/s]`.

## Main results

* `not_isPrincipalAtCenter_iff`: the non-principal locus of `F` in a chart is closed.
* `isInNonPrincipalClosure_iff_of_generic`: the closure `Z` is the set of the specializations of finitely many points.
* `exists_finset_basicOpen`: the openness of `X \ Z`. For each chart `C` of `X`, finitely many basic open sets `D(s)` of `Spec C` cover `Spec C \ Z`.
* `exists_complementModel`: part 1. The open set `X \ Z` is a model.
* `isModel_glue`: part 2. The gluing `W_U ∪ X°` is a model that dominates `X`, with the local rings of `X` outside `Z`.
* `exists_completion_glue`: parts 1 and 2 with the relative theorem of Nagata.
* `weakPrincipalizationFourModel_conclusion_of_glue`: a weak principalization over `Ũ` gives the conclusion of `WeakPrincipalizationFourModel` over `X`.

## References

* The handbook, Volume 9, Section 12.14, Lemma 12.14.10 and Proposition 12.14.11.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962), 1-10.
-/

universe u

namespace Singularity.T8BridgeGlue

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion
  T8CompactnessIdeal T8RemovalModel

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The non-principal locus of a chart is closed -/

section Ideal

/-- The ideal of the denominators of `z` in the chart `A`: the elements `a ∈ A` with `a z ∈ A`. -/
def denIdeal (A : Subalgebra k K) (z : K) : Ideal A where
  carrier := {a | (a : K) * z ∈ A}
  add_mem' {a b} ha hb := by
    change ((a + b : A) : K) * z ∈ A
    have h : ((a + b : A) : K) * z = (a : K) * z + (b : K) * z := by push_cast; ring
    rw [h]
    exact A.add_mem ha hb
  zero_mem' := by
    change ((0 : A) : K) * z ∈ A
    simp
  smul_mem' c a ha := by
    change ((c * a : A) : K) * z ∈ A
    have h : ((c * a : A) : K) * z = (c : K) * ((a : K) * z) := by push_cast; ring
    rw [h]
    exact A.mul_mem c.2 ha

theorem mem_denIdeal {A : Subalgebra k K} {z : K} {a : A} : a ∈ denIdeal A z ↔ (a : K) * z ∈ A :=
  Iff.rfl

/-- Let `A ⊆ V`. An element `z` of `K` is in the local ring of `A` at the center of `V` if and only if the ideal of the denominators of `z` is not in the center. -/
theorem mem_centerLocalRing_iff_not_le {V : ValuationSubring K} {A : Subalgebra k K}
    (h : ∀ a : A, (a : K) ∈ V) {z : K} :
    z ∈ centerLocalRing V A ↔ ¬ denIdeal A z ≤ valuationCenter V A h := by
  constructor
  · rintro ⟨a, ha, s, hs, hs0, hsV, rfl⟩ hle
    have hmem : (⟨s, hs⟩ : A) ∈ denIdeal A (a / s) := by
      rw [mem_denIdeal]
      change s * (a / s) ∈ A
      rwa [mul_div_cancel₀ a hs0]
    exact not_mem_valuationCenter_of_inv_mem (s := ⟨s, hs⟩) hs0 hsV (hle hmem)
  · intro hle
    obtain ⟨t, ht, htP⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    obtain ⟨ht0, htV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter htP
    exact ⟨(t : K) * z, ht, t, t.2, ht0, htV, (mul_div_cancel_left₀ z ht0).symm⟩

/-- The ideal of `A` that cuts out the locus where the ideal that `F` generates is not principal: the sum over the nonzero `f ∈ F` of the products over `g ∈ F` of the ideals of the denominators of `g / f`. -/
def nonPrincipalIdeal (A : Subalgebra k K) (F : Finset K) : Ideal A :=
  ⨆ f : {f : K // f ∈ F ∧ f ≠ 0}, ∏ g ∈ F, denIdeal A (g / f)

/-- The non-principal locus of `F` in the chart `A` is closed: `F` is not principal at the center of `V` on `A` if and only if `nonPrincipalIdeal A F` is in the center. -/
theorem not_isPrincipalAtCenter_iff {V : ValuationSubring K} {A : Subalgebra k K}
    (h : ∀ a : A, (a : K) ∈ V) {F : Finset K} :
    ¬ IsPrincipalAtCenter V A F ↔ nonPrincipalIdeal A F ≤ valuationCenter V A h := by
  rw [nonPrincipalIdeal, iSup_le_iff]
  constructor
  · intro hn f
    by_contra hf
    rw [Ideal.IsPrime.prod_le inferInstance] at hf
    push Not at hf
    exact hn ⟨f, f.2.1, f.2.2, fun g hg => (mem_centerLocalRing_iff_not_le h).mpr (hf g hg)⟩
  · rintro hle ⟨f, hf, hf0, hg⟩
    obtain ⟨g, hg', hle'⟩ := (Ideal.IsPrime.prod_le inferInstance).mp (hle ⟨f, hf, hf0⟩)
    exact (mem_centerLocalRing_iff_not_le h).mp (hg g hg') hle'

end Ideal

/-! ### The closure of the non-principal locus -/

section Closure

/-- Let `A ⊆ V` and `A ⊆ μ`. If the center of `μ` on `A` is in the center of `V`, then the local ring of `A` at the center of `V` is in the local ring at the center of `μ`. -/
theorem centerLocalRing_subset_of_le {V μ : ValuationSubring K} {A : Subalgebra k K}
    (hV : ∀ a : A, (a : K) ∈ V) (hμ : ∀ a : A, (a : K) ∈ μ)
    (hle : valuationCenter μ A hμ ≤ valuationCenter V A hV) :
    centerLocalRing V A ⊆ centerLocalRing μ A := by
  rintro z ⟨a, ha, s, hs, hs0, hsV, rfl⟩
  have hsP : (⟨s, hs⟩ : A) ∉ valuationCenter V A hV := not_mem_valuationCenter_of_inv_mem hs0 hsV
  exact ⟨a, ha, s, hs, hs0,
    (ne_zero_and_inv_mem_of_not_mem_valuationCenter fun h' => hsP (hle h')).2, rfl⟩

/-- Let `A ⊆ V` and `A ⊆ μ`. If the local ring of `A` at the center of `V` is in the local ring at the center of `μ`, then the center of `μ` on `A` is in the center of `V`. -/
theorem le_of_centerLocalRing_subset {V μ : ValuationSubring K} {A : Subalgebra k K}
    (hV : ∀ a : A, (a : K) ∈ V) (hμ : ∀ a : A, (a : K) ∈ μ)
    (h : centerLocalRing V A ⊆ centerLocalRing μ A) :
    valuationCenter μ A hμ ≤ valuationCenter V A hV := by
  intro c hc
  by_contra hcV
  obtain ⟨hc0, hcinv⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter hcV
  have h1 : (c : K)⁻¹ ∈ centerLocalRing V A :=
    ⟨1, A.one_mem, c, c.2, hc0, hcinv, (one_div _).symm⟩
  exact not_mem_valuationCenter_of_inv_mem hc0
    (centerLocalRing_subset_valuationSubring hμ (h h1)) hc

/-- The generic points of the non-principal locus of `F` in an affine model `A`. There is a finite set `G` of valuations, each containing `A` with `F` not principal at its center, such that each center on `A` where `F` is not principal is a specialization of the center of some `ν ∈ G`. The centers of the members of `G` are the minimal primes of `nonPrincipalIdeal A F`. -/
theorem exists_generic_chart {A : Subalgebra k K} (hA : IsAffineModel A) (F : Finset K) :
    ∃ G : Set (ValuationSubring K), G.Finite ∧
      (∀ ν ∈ G, ∃ _ : ∀ a : A, (a : K) ∈ ν, ¬ IsPrincipalAtCenter ν A F) ∧
      ∀ μ : ValuationSubring K, (∀ a : A, (a : K) ∈ μ) → ¬ IsPrincipalAtCenter μ A F →
        ∃ ν ∈ G, ∃ _ : ∀ a : A, (a : K) ∈ ν, centerLocalRing μ A ⊆ centerLocalRing ν A := by
  classical
  have : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  have hex : ∀ q ∈ (nonPrincipalIdeal A F).minimalPrimes, ∃ ν : ValuationSubring K,
      ∃ h : ∀ a : A, (a : K) ∈ ν, valuationCenter ν A h = q := by
    intro q hq
    have hqp : q.IsPrime := hq.1.1
    obtain ⟨ν, -, hAν, hmem⟩ := @exists_valuationSubring_of_isPrime K _ A.toSubring q hqp
    refine ⟨ν, fun a => hAν a.2, ?_⟩
    ext b
    rw [mem_valuationCenter_iff']
    exact (hmem b).symm
  choose! ν hν hνq using hex
  refine ⟨ν '' (nonPrincipalIdeal A F).minimalPrimes,
    ((nonPrincipalIdeal A F).finite_minimalPrimes_of_isNoetherianRing A).image ν, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hν q hq, (not_isPrincipalAtCenter_iff (hν q hq)).mpr ?_⟩
    rw [hνq q hq]
    exact hq.1.2
  · intro μ h hn
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le ((not_isPrincipalAtCenter_iff h).mp hn)
    refine ⟨ν q, ⟨q, hq, rfl⟩, hν q hq, centerLocalRing_subset_of_le h (hν q hq) ?_⟩
    rw [hνq q hq]
    exact hqle

/-- The generic points of the non-principal locus of `F` on a model `U`: a finite set `G` of valuations with a center on `U` where `F` is not principal, such that each center on `U` where `F` is not principal is a specialization of the center of some `ν ∈ G`. -/
theorem exists_generic {U : Set (Subalgebra k K)} (hU : IsModel k U) (F : Finset K) :
    ∃ G : Set (ValuationSubring K), G.Finite ∧
      (∀ ν ∈ G, ∃ A ∈ U, ∃ _ : ∀ a : A, (a : K) ∈ ν, ¬ IsPrincipalAtCenter ν A F) ∧
      ∀ μ : ValuationSubring K, ∀ A ∈ U, (∀ a : A, (a : K) ∈ μ) →
        ¬ IsPrincipalAtCenter μ A F →
        ∃ ν ∈ G, ∃ _ : ∀ a : A, (a : K) ∈ ν, centerLocalRing μ A ⊆ centerLocalRing ν A := by
  choose! G hGf hG1 hG2 using fun A (hA : A ∈ U) => exists_generic_chart (hU.2.2.1 A hA) F
  refine ⟨⋃ A ∈ U, G A, hU.2.1.biUnion hGf, ?_, ?_⟩
  · intro ν hν
    obtain ⟨A, hA, hνA⟩ := Set.mem_iUnion₂.mp hν
    obtain ⟨h, hn⟩ := hG1 A hA ν hνA
    exact ⟨A, hA, h, hn⟩
  · intro μ A hA h hn
    obtain ⟨ν, hν, h', hsub⟩ := hG2 A hA μ h hn
    exact ⟨ν, Set.mem_iUnion₂.mpr ⟨A, hA, hν⟩, h', hsub⟩

/-- The closure `Z` of the non-principal locus is the set of the specializations of the generic points. Let `G` be a set of valuations as in `exists_generic`. Then the center of `V` on `X` lies in `Z` if and only if it is a specialization of the center of some `ν ∈ G`. -/
theorem isInNonPrincipalClosure_iff_of_generic {U X : Set (Subalgebra k K)} {F : Finset K}
    (hX : IsModel k X) (hUX : HasLocalRingsIn U X) {G : Set (ValuationSubring K)}
    (hG1 : ∀ ν ∈ G, ∃ A ∈ U, ∃ _ : ∀ a : A, (a : K) ∈ ν, ¬ IsPrincipalAtCenter ν A F)
    (hG2 : ∀ μ : ValuationSubring K, ∀ A ∈ U, (∀ a : A, (a : K) ∈ μ) →
      ¬ IsPrincipalAtCenter μ A F →
      ∃ ν ∈ G, ∃ _ : ∀ a : A, (a : K) ∈ ν, centerLocalRing μ A ⊆ centerLocalRing ν A)
    (V : ValuationSubring K) :
    IsInNonPrincipalClosure V U X F ↔ ∃ ν ∈ G, CenterSpecializes V ν X := by
  constructor
  · rintro ⟨μ, ⟨A, hA, hAμ, hn⟩, C, hC, C', hC', hCV, hC'μ, hsub⟩
    obtain ⟨ν, hν, hAν, hμν⟩ := hG2 μ A hA hAμ hn
    obtain ⟨B, hB, hBμ, hAB⟩ := hUX A hA μ hAμ
    obtain ⟨B', hB', hB'ν, hAB'⟩ := hUX A hA ν hAν
    refine ⟨ν, hν, C, hC, B', hB', hCV, hB'ν, ?_⟩
    calc centerLocalRing V C ⊆ centerLocalRing μ C' := hsub
      _ = centerLocalRing μ B := centerLocalRing_eq_of_isModel hX hC' hB hC'μ hBμ
      _ = centerLocalRing μ A := hAB.symm
      _ ⊆ centerLocalRing ν A := hμν
      _ = centerLocalRing ν B' := hAB'
  · rintro ⟨ν, hν, hspec⟩
    obtain ⟨A, hA, hAν, hn⟩ := hG1 ν hν
    exact ⟨ν, ⟨A, hA, hAν, hn⟩, hspec⟩

/-- Let `V` contain the chart `C` of the model `X`. The center of `V` on `X` is a specialization of the center of `ν` if and only if `ν` contains `C` and the center of `ν` on `C` is in the center of `V` on `C`. -/
theorem centerSpecializes_iff {X : Set (Subalgebra k K)} (hX : IsModel k X)
    {V ν : ValuationSubring K} {C : Subalgebra k K} (hC : C ∈ X) (hCV : ∀ c : C, (c : K) ∈ V) :
    CenterSpecializes V ν X ↔
      ∃ h : ∀ c : C, (c : K) ∈ ν, valuationCenter ν C h ≤ valuationCenter V C hCV := by
  constructor
  · rintro ⟨C₁, hC₁, C', hC', hC₁V, hC'ν, hsub⟩
    have hsub' : centerLocalRing V C ⊆ centerLocalRing ν C' := by
      rw [centerLocalRing_eq_of_isModel hX hC hC₁ hCV hC₁V]
      exact hsub
    have hCν : ∀ c : C, (c : K) ∈ ν := fun c =>
      centerLocalRing_subset_valuationSubring hC'ν
        (hsub' (Monomialization.subset_centerLocalRing V C c.2))
    refine ⟨hCν, le_of_centerLocalRing_subset hCV hCν ?_⟩
    rw [centerLocalRing_eq_of_isModel hX hC hC' hCν hC'ν]
    exact hsub'
  · rintro ⟨h, hle⟩
    exact ⟨C, hC, C, hC, hCV, h, centerLocalRing_subset_of_le hCV h hle⟩

/-- **The openness of `X \ Z`.** Let `C` be a chart of the model `X`. There is a finite set `S` of nonzero elements of `C` such that a valuation `V ⊇ C` is not in the closure `Z` of the non-principal locus if and only if some `s ∈ S` is a unit of `V`. So the basic open sets `D(s)` for `s ∈ S` cover `Spec C \ Z`, and each valuation that contains `C[1/s]` is not in `Z`. The elements of `S` generate the ideal of `Z ∩ Spec C`. -/
theorem exists_finset_basicOpen {U X : Set (Subalgebra k K)} {F : Finset K} (hX : IsModel k X)
    (hU : IsModel k U) (hUX : HasLocalRingsIn U X) {C : Subalgebra k K} (hC : C ∈ X) :
    ∃ S : Finset K, (∀ s ∈ S, s ∈ C ∧ s ≠ 0) ∧ ∀ V : ValuationSubring K,
      (∀ c : C, (c : K) ∈ V) → (¬ IsInNonPrincipalClosure V U X F ↔ ∃ s ∈ S, s⁻¹ ∈ V) := by
  classical
  obtain ⟨G, hGf, hG1, hG2⟩ := exists_generic hU F
  have : IsNoetherianRing C := isNoetherianRing_of_fg (hX.2.2.1 C hC).1
  set J : Ideal C := ∏ ν ∈ hGf.toFinset,
    if h : ∀ c : C, (c : K) ∈ ν then valuationCenter ν C h else ⊤ with hJ
  obtain ⟨S₀, hS₀⟩ := (IsNoetherian.noetherian J : J.FG)
  refine ⟨(S₀.image Subtype.val).filter (· ≠ 0), ?_, fun V hCV => ?_⟩
  · intro s hs
    obtain ⟨hs', hs0⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs'
    exact ⟨t.2, hs0⟩
  have hJV : J ≤ valuationCenter V C hCV ↔ IsInNonPrincipalClosure V U X F := by
    rw [isInNonPrincipalClosure_iff_of_generic hX hUX hG1 hG2, hJ,
      Ideal.IsPrime.prod_le inferInstance]
    constructor
    · rintro ⟨ν, hν, hle⟩
      rw [Set.Finite.mem_toFinset] at hν
      by_cases h : ∀ c : C, (c : K) ∈ ν
      · rw [dite_eq_left h] at hle
        exact ⟨ν, hν, (centerSpecializes_iff hX hC hCV).mpr ⟨h, hle⟩⟩
      · rw [dite_eq_right h, top_le_iff] at hle
        exact absurd hle (Ideal.IsPrime.ne_top inferInstance)
    · rintro ⟨ν, hν, hspec⟩
      obtain ⟨h, hle⟩ := (centerSpecializes_iff hX hC hCV).mp hspec
      exact ⟨ν, hGf.mem_toFinset.mpr hν, by rw [dite_eq_left h]; exact hle⟩
  rw [← hJV, ← hS₀, Submodule.span_le]
  constructor
  · intro hn
    obtain ⟨t, ht, htP⟩ := Set.not_subset.mp hn
    obtain ⟨ht0, htV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter htP
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht, ht0⟩, htV⟩
  · rintro ⟨s, hs, hsV⟩ hsub
    obtain ⟨hs', hs0⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
    exact not_mem_valuationCenter_of_inv_mem hs0 hsV (hsub ht)

/-- If `A` has the fraction field `K` and `V` is all of `K`, then the local ring of `A` at the center of `V` is `K`. -/
theorem mem_centerLocalRing_of_forall_mem {V : ValuationSubring K} {A : Subalgebra k K}
    (hA : IsFractionRing A K) (h : ∀ z : K, z ∈ V) (z : K) : z ∈ centerLocalRing V A := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨x, x.2, y, y.2, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy, h _, rfl⟩

/-- The trivial valuation is not in the closure of the non-principal locus: the generic point of `X` is not in `Z`. A specialization of the generic point is the generic point, and `F` is principal there because it has a nonzero element. -/
theorem not_isInNonPrincipalClosure_top {U X : Set (Subalgebra k K)} {F : Finset K}
    (hX : IsModel k X) (hU : IsModel k U) (hF : ∃ f ∈ F, f ≠ 0) :
    ¬ IsInNonPrincipalClosure ⊤ U X F := by
  rintro ⟨μ, ⟨A, hA, -, hn⟩, C, hC, C', -, -, hC'μ, hsub⟩
  have hall : ∀ z : K, z ∈ μ := fun z =>
    centerLocalRing_subset_valuationSubring hC'μ (hsub (mem_centerLocalRing_of_forall_mem
      (hX.2.2.1 C hC).2 (fun _ => ValuationSubring.mem_top _) z))
  obtain ⟨f, hf, hf0⟩ := hF
  exact hn ⟨f, hf, hf0, fun g _ => mem_centerLocalRing_of_forall_mem (hU.2.2.1 A hA).2 hall _⟩

end Closure

/-! ### The basic open sets -/

section Basic

/-- The basic open set `D(s)` of `Spec C`, as a chart: the normalization of `C[1/s]`. If `C` is integrally closed, it is `C[1/s]`. -/
def basicChart (C : Subalgebra k K) (s : K) : Subalgebra k K :=
  normalizationChart (C ⊔ Algebra.adjoin k (({s⁻¹} : Finset K) : Set K))

theorem le_basicChart (C : Subalgebra k K) (s : K) : C ≤ basicChart C s :=
  le_sup_left.trans (le_normalizationChart _)

/-- A valuation contains `D(s)` if and only if it contains `C` and `s` is a unit of it. -/
theorem forall_mem_basicChart_iff {C : Subalgebra k K} {s : K} {V : ValuationSubring K} :
    (∀ d : basicChart C s, (d : K) ∈ V) ↔ (∀ c : C, (c : K) ∈ V) ∧ s⁻¹ ∈ V := by
  constructor
  · intro h
    exact ⟨fun c => h ⟨c, le_basicChart C s c.2⟩, h ⟨s⁻¹, le_normalizationChart _
      (Algebra.mem_sup_right (Algebra.subset_adjoin (by simp)))⟩⟩
  · rintro ⟨hC, hs⟩
    refine normalizationChart_subset (sup_subset_valuationSubring hC
      (forall_mem_adjoin (fun c => hC ⟨_, C.algebraMap_mem c⟩) fun y hy => ?_))
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hs

theorem isAffineModel_basicChart {C : Subalgebra k K} (hC : IsAffineModel C) (s : K) :
    IsAffineModel (basicChart C s) :=
  isAffineModel_normalizationChart (isAffineModel_sup hC (Subalgebra.fg_adjoin_finset _))

theorem isIntegrallyClosed_basicChart {C : Subalgebra k K} (hC : IsAffineModel C) (s : K) :
    IsIntegrallyClosed (basicChart C s) :=
  isIntegrallyClosed_normalizationChart (isAffineModel_sup hC (Subalgebra.fg_adjoin_finset _)).2

/-- Let `C` be integrally closed, with fraction field `K`, and let `s ∈ C` be nonzero. If `V` contains `D(s)`, then `D(s)` and `C` have the same local ring at the center of `V`. So `D(s)` is an open set of `Spec C`. -/
theorem centerLocalRing_basicChart {C : Subalgebra k K} (hC : IsFractionRing C K)
    [IsIntegrallyClosed C] {s : K} (hs : s ∈ C) (hs0 : s ≠ 0) {V : ValuationSubring K}
    (hV : ∀ d : basicChart C s, (d : K) ∈ V) :
    centerLocalRing V (basicChart C s) = centerLocalRing V C := by
  have hCV := (forall_mem_basicChart_iff.mp hV).1
  refine centerLocalRing_eq_of_le (le_basicChart C s) ?_
  refine normalizationChart_subset_centerLocalRing hC
    (isIntegrallyClosed_centerLocalSubalgebra C hCV) fun x hx => ?_
  refine sup_adjoin_le_centerLocalSubalgebra (I := {s⁻¹}) (fun y hy => ?_)
    (fun d => hV ⟨d, le_normalizationChart _ d.2⟩) hx
  rw [Finset.mem_singleton.mp hy, inv_inv]
  exact ⟨inv_ne_zero hs0, hs⟩

end Basic

/-! ### Part 1: the open set `X \ Z` -/

section Complement

/-- **Part 1** (Lemma 12.14.10 and Step 1 of Proposition 12.14.11 of Volume 9). Let `X` be a model with integrally closed charts, let `U` be a model with its local rings in `X`, and let `F` have a nonzero element. Let `Z` be the closure in `X` of the locus in `U` where `F` is not principal. Then the open set `X \ Z` is a model `X°`.
* `X°` is a model with integrally closed charts, and it has its local rings in `X`.
* Each chart of `X°` is a basic open set `D(s)` of a chart `C` of `X`, with `s ∈ C` nonzero.
* A valuation has a center on `X°` if and only if it has a center on `X` that is not in `Z`. -/
theorem exists_complementModel {U X : Set (Subalgebra k K)} {F : Finset K} (hX : IsModel k X)
    (hXic : ∀ C ∈ X, IsIntegrallyClosed C) (hU : IsModel k U) (hUX : HasLocalRingsIn U X)
    (hF : ∃ f ∈ F, f ≠ 0) :
    ∃ X₀ : Set (Subalgebra k K), IsModel k X₀ ∧ HasLocalRingsIn X₀ X ∧
      (∀ D ∈ X₀, IsIntegrallyClosed D) ∧
      (∀ D ∈ X₀, ∃ C ∈ X, ∃ s ∈ C, s ≠ 0 ∧ D = basicChart C s) ∧
      ∀ V : ValuationSubring K,
        HasCenterOn V X₀ ↔ HasCenterOn V X ∧ ¬ IsInNonPrincipalClosure V U X F := by
  classical
  choose! S hS hSiff using fun C (hC : C ∈ X) => exists_finset_basicOpen (F := F) hX hU hUX hC
  set X₀ : Set (Subalgebra k K) := ⋃ C ∈ X, ⋃ s ∈ S C, {basicChart C s} with hX₀
  have hmem : ∀ D, D ∈ X₀ ↔ ∃ C ∈ X, ∃ s ∈ S C, D = basicChart C s := by
    intro D
    simp only [hX₀, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  have hcenter : ∀ V : ValuationSubring K,
      HasCenterOn V X₀ ↔ HasCenterOn V X ∧ ¬ IsInNonPrincipalClosure V U X F := by
    intro V
    constructor
    · rintro ⟨D, hD, hDV⟩
      obtain ⟨C, hC, s, hs, rfl⟩ := (hmem D).mp hD
      obtain ⟨hCV, hsV⟩ := forall_mem_basicChart_iff.mp hDV
      exact ⟨⟨C, hC, hCV⟩, (hSiff C hC V hCV).mpr ⟨s, hs, hsV⟩⟩
    · rintro ⟨⟨C, hC, hCV⟩, hn⟩
      obtain ⟨s, hs, hsV⟩ := (hSiff C hC V hCV).mp hn
      exact ⟨basicChart C s, (hmem _).mpr ⟨C, hC, s, hs, rfl⟩,
        forall_mem_basicChart_iff.mpr ⟨hCV, hsV⟩⟩
  have hloc : HasLocalRingsIn X₀ X := by
    intro D hD V hDV
    obtain ⟨C, hC, s, hs, rfl⟩ := (hmem D).mp hD
    have := hXic C hC
    exact ⟨C, hC, (forall_mem_basicChart_iff.mp hDV).1,
      centerLocalRing_basicChart (hX.2.2.1 C hC).2 (hS C hC s hs).1 (hS C hC s hs).2 hDV⟩
  refine ⟨X₀, ⟨?_, ?_, ?_, ?_⟩, hloc, ?_, ?_, hcenter⟩
  · obtain ⟨C₀, hC₀⟩ := hX.1
    obtain ⟨D, hD, -⟩ := (hcenter ⊤).mpr
      ⟨⟨C₀, hC₀, fun _ => ValuationSubring.mem_top _⟩, not_isInNonPrincipalClosure_top hX hU hF⟩
    exact ⟨D, hD⟩
  · exact hX.2.1.biUnion fun C _ => (S C).finite_toSet.biUnion fun s _ => Set.finite_singleton _
  · intro D hD
    obtain ⟨C, hC, s, -, rfl⟩ := (hmem D).mp hD
    exact isAffineModel_basicChart (hX.2.2.1 C hC) s
  · intro D hD D' hD' V hDV hD'V
    obtain ⟨C, hC, hCV, hDC⟩ := hloc D hD V hDV
    obtain ⟨C', hC', hC'V, hD'C'⟩ := hloc D' hD' V hD'V
    calc (D : Set K) ⊆ centerLocalRing V D := Monomialization.subset_centerLocalRing V D
      _ = centerLocalRing V C := hDC
      _ = centerLocalRing V C' := centerLocalRing_eq_of_isModel hX hC hC' hCV hC'V
      _ = centerLocalRing V D' := hD'C'.symm
  · intro D hD
    obtain ⟨C, hC, s, -, rfl⟩ := (hmem D).mp hD
    exact isIntegrallyClosed_basicChart (hX.2.2.1 C hC) s
  · intro D hD
    obtain ⟨C, hC, s, hs, rfl⟩ := (hmem D).mp hD
    exact ⟨C, hC, s, (hS C hC s hs).1, (hS C hC s hs).2, rfl⟩

end Complement

/-! ### Part 2: the gluing -/

section Glue

/-- Outside `Z`, each local ring of `W_U ∪ X°` is a local ring of `X`. Over `U`, the model `W_U` has the local rings of `U`, and `U` has its local rings in `X`. The model `X°` has its local rings in `X`. -/
theorem exists_centerLocalRing_eq_of_not_mem {U X W X₀ : Set (Subalgebra k K)} {F : Finset K}
    (hUX : HasLocalRingsIn U X) (hWdom : ModelDominates W U)
    (hiso : ∀ V : ValuationSubring K, HasCenterOn V U → ¬ IsInNonPrincipalClosure V U X F →
      ∀ C ∈ W, ∀ B ∈ U, (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
        centerLocalRing V C = centerLocalRing V B)
    (hX₀X : HasLocalRingsIn X₀ X) {V : ValuationSubring K}
    (hn : ¬ IsInNonPrincipalClosure V U X F) {C : Subalgebra k K} (hC : C ∈ W ∪ X₀)
    (hCV : ∀ c : C, (c : K) ∈ V) :
    ∃ D ∈ X, (∀ d : D, (d : K) ∈ V) ∧ centerLocalRing V C = centerLocalRing V D := by
  rcases hC with hC | hC
  · obtain ⟨B, hB, hBC⟩ := hWdom C hC V hCV
    have hBV : ∀ b : B, (b : K) ∈ V := fun b =>
      centerLocalRing_subset_valuationSubring hCV (hBC b.2)
    obtain ⟨D, hD, hDV, hBD⟩ := hUX B hB V hBV
    exact ⟨D, hD, hDV, (hiso V ⟨B, hB, hBV⟩ hn C hC B hB hCV hBV).trans hBD⟩
  · exact hX₀X C hC V hCV

/-- **Part 2** (Step 2 of the proof of Proposition 12.14.11 of Volume 9). Let `X` be a model and let `U` be a model with its local rings in `X`. Let `Z` be the closure in `X` of the locus in `U` where `F` is not principal. Let `W_U` be a model with integrally closed charts that dominates `U`, with the local rings of `U` at each valuation with a center on `U` outside `Z`. Let `X°` be a model with integrally closed charts and its local rings in `X`, whose valuations are not in `Z`, as in `exists_complementModel`. Then the gluing `W₀ = W_U ∪ X°` has these properties.
* `W₀` is a model with integrally closed charts.
* `W₀` dominates `X`.
* At each valuation outside `Z`, the model `W₀` has the local rings of `X`.

The hypothesis on `W_U` says that `W_U → U` is an isomorphism over `Ũ \ Z`. It follows from an isomorphism over `Ũ \ N`, where `N ⊆ Z` is the non-principal locus. -/
theorem isModel_glue {U X W X₀ : Set (Subalgebra k K)} {F : Finset K} (hX : IsModel k X)
    (hUX : HasLocalRingsIn U X) (hW : IsModel k W) (hWic : ∀ A ∈ W, IsIntegrallyClosed A)
    (hWdom : ModelDominates W U)
    (hiso : ∀ V : ValuationSubring K, HasCenterOn V U → ¬ IsInNonPrincipalClosure V U X F →
      ∀ C ∈ W, ∀ B ∈ U, (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
        centerLocalRing V C = centerLocalRing V B)
    (hX₀ : IsModel k X₀) (hX₀X : HasLocalRingsIn X₀ X) (hX₀ic : ∀ D ∈ X₀, IsIntegrallyClosed D)
    (hX₀c : ∀ V : ValuationSubring K, HasCenterOn V X₀ → ¬ IsInNonPrincipalClosure V U X F) :
    IsModel k (W ∪ X₀) ∧ (∀ A ∈ W ∪ X₀, IsIntegrallyClosed A) ∧ ModelDominates (W ∪ X₀) X ∧
      ∀ V : ValuationSubring K, ¬ IsInNonPrincipalClosure V U X F → ∀ C ∈ W ∪ X₀, ∀ D ∈ X,
        (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V D := by
  have key := fun {V : ValuationSubring K} (hn : ¬ IsInNonPrincipalClosure V U X F)
    {C : Subalgebra k K} (hC : C ∈ W ∪ X₀) (hCV : ∀ c : C, (c : K) ∈ V) =>
    exists_centerLocalRing_eq_of_not_mem hUX hWdom hiso hX₀X hn hC hCV
  refine ⟨⟨hW.1.mono Set.subset_union_left, hW.2.1.union hX₀.2.1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro A (hA | hA)
    · exact hW.2.2.1 A hA
    · exact hX₀.2.2.1 A hA
  · intro A hA A' hA' V hAV hA'V
    by_cases hn : IsInNonPrincipalClosure V U X F
    · have hA1 : A ∈ W := hA.resolve_right fun h => hX₀c V ⟨A, h, hAV⟩ hn
      have hA'1 : A' ∈ W := hA'.resolve_right fun h => hX₀c V ⟨A', h, hA'V⟩ hn
      exact hW.2.2.2 A hA1 A' hA'1 V hAV hA'V
    · obtain ⟨D, hD, hDV, hAD⟩ := key hn hA hAV
      obtain ⟨D', hD', hD'V, hA'D'⟩ := key hn hA' hA'V
      calc (A : Set K) ⊆ centerLocalRing V A := Monomialization.subset_centerLocalRing V A
        _ = centerLocalRing V D := hAD
        _ = centerLocalRing V D' := centerLocalRing_eq_of_isModel hX hD hD' hDV hD'V
        _ = centerLocalRing V A' := hA'D'.symm
  · rintro A (hA | hA)
    · exact hWic A hA
    · exact hX₀ic A hA
  · rintro A (hA | hA) V hAV
    · obtain ⟨B, hB, hBA⟩ := hWdom A hA V hAV
      have hBV : ∀ b : B, (b : K) ∈ V := fun b =>
        centerLocalRing_subset_valuationSubring hAV (hBA b.2)
      obtain ⟨D, hD, -, hBD⟩ := hUX B hB V hBV
      refine ⟨D, hD, ?_⟩
      calc (D : Set K) ⊆ centerLocalRing V D := Monomialization.subset_centerLocalRing V D
        _ = centerLocalRing V B := hBD.symm
        _ ⊆ centerLocalRing V A := centerLocalRing_subset_of_subset hBA
    · obtain ⟨D, hD, -, hAD⟩ := hX₀X A hA V hAV
      refine ⟨D, hD, ?_⟩
      calc (D : Set K) ⊆ centerLocalRing V D := Monomialization.subset_centerLocalRing V D
        _ = centerLocalRing V A := hAD.symm
  · intro V hn C hC D hD hCV hDV
    obtain ⟨D₁, hD₁, hD₁V, hCD₁⟩ := key hn hC hCV
    exact hCD₁.trans (centerLocalRing_eq_of_isModel hX hD₁ hD hD₁V hDV)

/-- **Parts 1 and 2 with the theorem of Nagata** (Proposition 12.14.11 of Volume 9, Steps 1 to 3). Let `X` be a complete normal model, let `U` be a model with its local rings in `X`, and let `F` have a nonzero element. Let `W_U` be a model with integrally closed charts that dominates `U` and is an isomorphism over `Ũ \ Z`. Then there is a complete normal model `W` that dominates `X`, with the local rings of `W_U` at the valuations with a center on `W_U`, and with the local rings of `X` at the valuations outside `Z`. -/
theorem exists_completion_glue (hN : NagataCompactification k K)
    {U X W : Set (Subalgebra k K)} {F : Finset K} (hX : IsCompleteNormalModel k X)
    (hU : IsModel k U) (hUX : HasLocalRingsIn U X) (hF : ∃ f ∈ F, f ≠ 0) (hW : IsModel k W)
    (hWic : ∀ A ∈ W, IsIntegrallyClosed A) (hWdom : ModelDominates W U)
    (hiso : ∀ V : ValuationSubring K, HasCenterOn V U → ¬ IsInNonPrincipalClosure V U X F →
      ∀ C ∈ W, ∀ B ∈ U, (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
        centerLocalRing V C = centerLocalRing V B) :
    ∃ W' : Set (Subalgebra k K), IsCompleteNormalModel k W' ∧ ModelDominates W' X ∧
      (∀ V : ValuationSubring K, HasCenterOn V W → ∀ C ∈ W', ∀ A ∈ W,
        (∀ c : C, (c : K) ∈ V) → (∀ a : A, (a : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V A) ∧
      ∀ V : ValuationSubring K, ¬ IsInNonPrincipalClosure V U X F → ∀ C ∈ W', ∀ D ∈ X,
        (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V D := by
  have hXm : IsModel k X := isModel_of_isCompleteNormalModel hX
  obtain ⟨X₀, hX₀, hX₀X, hX₀ic, -, hX₀c⟩ :=
    exists_complementModel hXm (fun C hC => (hX.2.1 C hC).2) hU hUX hF
  obtain ⟨hW₀, hW₀ic, hW₀X, hW₀loc⟩ := isModel_glue hXm hUX hW hWic hWdom hiso hX₀ hX₀X hX₀ic
    fun V hV => ((hX₀c V).mp hV).2
  obtain ⟨W', hW', hW'X, hloc⟩ := T8RelativeNagata.exists_relativeCompletion hN hX hW₀ hW₀ic hW₀X
  refine ⟨W', hW', hW'X, fun V ⟨A₀, hA₀, hA₀V⟩ C hC A hA hCV hAV =>
    hloc V ⟨A₀, Or.inl hA₀, hA₀V⟩ C hC A (Or.inl hA) hCV hAV, fun V hn C hC D hD hCV hDV => ?_⟩
  obtain ⟨E, hE, hEV⟩ := (hX₀c V).mpr ⟨⟨D, hD, hDV⟩, hn⟩
  exact (hloc V ⟨E, Or.inr hE, hEV⟩ C hC E (Or.inr hE) hCV hEV).trans
    (hW₀loc V hn E (Or.inr hE) D hD hEV hDV)

/-- **The conclusion of `WeakPrincipalizationFourModel` from a weak principalization over `Ũ`.** Let `X`, `U` and `F` be as in `WeakPrincipalizationFourModel`. Let `W_U` be a model with integrally closed charts that dominates `U`, with these properties.
* Over `U`, the model `W_U` is regular, and `F` is principal at each center on `W_U`. In particular, each valuation with a center on `U` has a center on `W_U`.
* `W_U → U` is an isomorphism over `Ũ \ Z`.

Then, with the theorem of Nagata, there is a model `W` as in the conclusion of `WeakPrincipalizationFourModel` for `X`, `U` and `F`. So the model form of weak principalization reduces to a weak principalization over the regular open set `Ũ`. -/
theorem weakPrincipalizationFourModel_conclusion_of_glue (hN : NagataCompactification k K)
    {U X W : Set (Subalgebra k K)} {F : Finset K} (hX : IsCompleteNormalModel k X)
    (hU : IsModel k U) (hUX : HasLocalRingsIn U X) (hF : ∃ f ∈ F, f ≠ 0) (hW : IsModel k W)
    (hWic : ∀ A ∈ W, IsIntegrallyClosed A) (hWdom : ModelDominates W U)
    (hWreg : ∀ V : ValuationSubring K, HasCenterOn V U → HasRegularCenterOn V W ∧
      ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C F)
    (hiso : ∀ V : ValuationSubring K, HasCenterOn V U → ¬ IsInNonPrincipalClosure V U X F →
      ∀ C ∈ W, ∀ B ∈ U, (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
        centerLocalRing V C = centerLocalRing V B) :
    ∃ W' : Set (Subalgebra k K), IsCompleteNormalModel k W' ∧ ModelDominates W' X ∧
      (∀ V : ValuationSubring K, HasCenterOn V U → HasRegularCenterOn V W' ∧
        ∀ C ∈ W', (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C F) ∧
      ∀ V : ValuationSubring K, ¬ IsInNonPrincipalClosure V U X F → ∀ C ∈ W', ∀ D ∈ X,
        (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V D := by
  obtain ⟨W', hW', hW'X, hloc, hiso'⟩ :=
    exists_completion_glue hN hX hU hUX hF hW hWic hWdom hiso
  refine ⟨W', hW', hW'X, fun V hV => ?_, hiso'⟩
  obtain ⟨⟨A, hA, hAV, hreg⟩, hprin⟩ := hWreg V hV
  have hWV : HasCenterOn V W := ⟨A, hA, hAV⟩
  obtain ⟨C₀, hC₀, hC₀V⟩ := hW'.2.2.1 V (algebraMap_mem_of_hasCenterOn hV)
  refine ⟨⟨C₀, hC₀, hC₀V, isRegularLocalRing_of_centerLocalRing_eq hAV hC₀V
    (hloc V hWV C₀ hC₀ A hA hC₀V hAV).symm hreg⟩, fun C hC hCV => ?_⟩
  obtain ⟨f, hf, hf0, hg⟩ := hprin A hA hAV
  refine ⟨f, hf, hf0, fun g hgF => ?_⟩
  rw [hloc V hWV C hC A hA hCV hAV]
  exact hg g hgF

end Glue

end Singularity.T8BridgeGlue
