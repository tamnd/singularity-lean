/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataClosed

/-!
# Finitely many generic points of the bad locus

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It gives the generic points of the closed set `D_U \ D_B` that Vojta uses in the proofs of Theorem 2.4 and of Lemmas 3.2 and 3.3. File L5 of the plan of box E9n.

Let `U` be a model and let `B` be an affine model. The bad locus of `B` on `U` is the set of the centers on `U` of the valuations that do not contain `B` (`badLocus`). It is the part of `U` where the rational map `U ⇢ Spec B` is not defined.

## Main results

* `not_forall_mem_iff_le_commonDenIdeal`: let `B = k[S]`, and let `U ∪ {B}` be separated. On a chart `C` of `U`, a valuation `V ⊇ C` does not contain `B` if and only if the center of `V` on `C` contains the ideal `commonDenIdeal C S` of the common denominators of `S`. So the bad locus is closed in each chart.
* `exists_generic_ideal`: the zero set of an ideal of an affine chart has finitely many generic points. They are the centers of valuations at the minimal primes of the ideal (theorem of Chevalley).
* `exists_generic_badLocus`: the bad locus of `B` on `U` is the closure of the centers of finitely many valuations that are not all of `K`.
* `centerSpecializes_of_hasLocalRingsIn` and `centerSpecializes_iff_of_hasLocalRingsIn`: a specialization on an open submodel `U` of `X` is a specialization on `X`, and the converse holds for two points of `U`.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, proofs of Theorem 2.4 and of Lemmas 3.2 and 3.3.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
-/

open IsLocalRing

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Completion
  T8FundamentalRoute

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The bad locus and its ideal on a chart -/

section BadLocus

/-- The bad locus of the affine model `B` on the model `X`: the valuations `μ` with a center on `X` that do not contain `B`. Their centers on `X` are the points where the rational map `X ⇢ Spec B` is not defined. -/
def badLocus (X : Set (Subalgebra k K)) (B : Subalgebra k K) (μ : ValuationSubring K) : Prop :=
  HasCenterOn μ X ∧ ¬ ∀ b : B, (b : K) ∈ μ

/-- A valuation with a center on `X` is not in the bad locus of `B` if and only if it contains `B`. -/
theorem not_badLocus_iff {X : Set (Subalgebra k K)} {B : Subalgebra k K} {V : ValuationSubring K}
    (hV : HasCenterOn V X) : ¬ badLocus X B V ↔ ∀ b : B, (b : K) ∈ V :=
  ⟨fun h => not_not.mp fun hn => h ⟨hV, hn⟩, fun h hb => hb.2 h⟩

/-- The trivial valuation is not in the bad locus: it contains each element of `K`. -/
theorem ne_top_of_badLocus {X : Set (Subalgebra k K)} {B : Subalgebra k K}
    {μ : ValuationSubring K} (h : badLocus X B μ) : μ ≠ ⊤ := by
  rintro rfl
  exact h.2 fun b => ValuationSubring.mem_top _

/-- The ideal of the common denominators of the finite set `S` in the chart `C`: the elements `a ∈ C` with `a s ∈ C` for each `s ∈ S`. -/
def commonDenIdeal (C : Subalgebra k K) (S : Finset K) : Ideal C where
  carrier := {a | ∀ s ∈ S, (a : K) * s ∈ C}
  add_mem' {a b} ha hb s hs := by
    show ((a : K) + b) * s ∈ C
    rw [add_mul]
    exact C.add_mem (ha s hs) (hb s hs)
  zero_mem' s _ := by
    show (0 : K) * s ∈ C
    rw [zero_mul]
    exact C.zero_mem
  smul_mem' c a ha s hs := by
    show ((c : K) * a) * s ∈ C
    rw [mul_assoc]
    exact C.mul_mem c.2 (ha s hs)

theorem mem_commonDenIdeal {C : Subalgebra k K} {S : Finset K} {a : C} :
    a ∈ commonDenIdeal C S ↔ ∀ s ∈ S, (a : K) * s ∈ C :=
  Iff.rfl

/-- Let `C ⊆ V`. If the ideal of the common denominators of `S` is not in the center of `V` on `C`, then each element of `S` is in the local ring of `C` at the center of `V`. Take `a` in the ideal with `a` a unit of `V`, and write `s = (a s)/a`. -/
theorem mem_centerLocalRing_of_not_le_commonDenIdeal {V : ValuationSubring K}
    {C : Subalgebra k K} (hCV : ∀ c : C, (c : K) ∈ V) {S : Finset K}
    (h : ¬ commonDenIdeal C S ≤ valuationCenter V C hCV) : ∀ s ∈ S, s ∈ centerLocalRing V C := by
  intro s hs
  obtain ⟨a, ha, haP⟩ := IsConcreteLE.not_le_iff_exists.mp h
  obtain ⟨ha0, haV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter haP
  exact ⟨(a : K) * s, ha s hs, a, a.2, ha0, haV, (mul_div_cancel_left₀ s ha0).symm⟩

/-- Let `C ⊆ V`. If each element of `S` is in the local ring of `C` at the center of `V`, then the ideal of the common denominators of `S` is not in the center of `V` on `C`. Write `s = a_s / t_s` with `t_s` a unit of `V`. The product of the `t_s` is in the ideal and is a unit of `V`. -/
theorem not_le_commonDenIdeal_of_mem_centerLocalRing {V : ValuationSubring K}
    {C : Subalgebra k K} (hCV : ∀ c : C, (c : K) ∈ V) {S : Finset K}
    (h : ∀ s ∈ S, s ∈ centerLocalRing V C) : ¬ commonDenIdeal C S ≤ valuationCenter V C hCV := by
  classical
  choose! a ha t ht ht0 htV hst using h
  have hTC : ∏ s ∈ S, t s ∈ C := prod_mem fun s hs => ht s hs
  have hT0 : ∏ s ∈ S, t s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s hs => ht0 s hs
  have hTV : (∏ s ∈ S, t s)⁻¹ ∈ V := by
    rw [← Finset.prod_inv_distrib]
    exact prod_mem fun s hs => htV s hs
  have hmem : (⟨_, hTC⟩ : C) ∈ commonDenIdeal C S := by
    intro s hs
    show (∏ s ∈ S, t s) * s ∈ C
    have heq : (∏ s ∈ S, t s) * s = a s * ∏ s' ∈ S.erase s, t s' := by
      rw [← Finset.mul_prod_erase S t hs, ← (eq_div_iff (ht0 s hs)).mp (hst s hs)]
      ring
    rw [heq]
    exact C.mul_mem (ha s hs) (prod_mem fun s' hs' => ht s' (Finset.mem_of_mem_erase hs'))
  exact fun hle => not_mem_valuationCenter_of_inv_mem (s := ⟨_, hTC⟩) hT0 hTV (hle hmem)

/-- **The bad locus is closed in each chart.** Let `B = k[S]`, and let `U ∪ {B}` be separated: at each valuation that contains a chart `C` of `U` and `B`, the ring `B` lies in the local ring of `C`. Let `V` contain the chart `C` of `U`. Then `V` does not contain `B` if and only if the center of `V` on `C` contains the ideal of the common denominators of `S`. -/
theorem not_forall_mem_iff_le_commonDenIdeal {U : Set (Subalgebra k K)} {B : Subalgebra k K}
    (hUB : ∀ C ∈ U, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) →
      (∀ b : B, (b : K) ∈ V) → (B : Set K) ⊆ centerLocalRing V C)
    {S : Finset K} (hS : Algebra.adjoin k (S : Set K) = B) {C : Subalgebra k K} (hC : C ∈ U)
    {V : ValuationSubring K} (hCV : ∀ c : C, (c : K) ∈ V) :
    (¬ ∀ b : B, (b : K) ∈ V) ↔ commonDenIdeal C S ≤ valuationCenter V C hCV := by
  constructor
  · intro hn
    by_contra hle
    have hloc := mem_centerLocalRing_of_not_le_commonDenIdeal hCV hle
    subst hS
    exact hn (forall_mem_adjoin (fun c => hCV ⟨_, C.algebraMap_mem c⟩) fun x hx =>
      centerLocalRing_subset_valuationSubring hCV (hloc x hx))
  · intro hle hB
    refine not_le_commonDenIdeal_of_mem_centerLocalRing hCV (fun s hs => ?_) hle
    exact hUB C hC V hCV hB (hS ▸ Algebra.subset_adjoin hs)

end BadLocus

/-! ### Generic points -/

section Generic

/-- Let `V` contain the chart `C` of the model `X`. The center of `V` on `X` is a specialization of the center of `ν` if and only if `ν` contains `C` and the center of `ν` on `C` is in the center of `V` on `C`. -/
theorem centerSpecializes_iff_valuationCenter_le {X : Set (Subalgebra k K)} (hX : IsModel k X)
    {V ν : ValuationSubring K} {C : Subalgebra k K} (hC : C ∈ X) (hCV : ∀ c : C, (c : K) ∈ V) :
    CenterSpecializes V ν X ↔
      ∃ h : ∀ c : C, (c : K) ∈ ν, valuationCenter ν C h ≤ valuationCenter V C hCV := by
  rw [centerSpecializes_iff_valuation hX hC hCV]
  constructor
  · rintro ⟨h, htr⟩
    refine ⟨h, fun x hx => ?_⟩
    rw [mem_valuationCenter_iff'] at hx ⊢
    exact htr x x.2 hx
  · rintro ⟨h, hle⟩
    refine ⟨h, fun x hx hxν => ?_⟩
    have hmem : (⟨x, hx⟩ : C) ∈ valuationCenter ν C h := mem_valuationCenter_iff'.mpr hxν
    exact mem_valuationCenter_iff'.mp (hle hmem)

/-- **Generic points of a closed set of a chart.** Let `A` be an affine model and let `J` be an ideal of `A`. There is a finite set `G` of valuations that contain `A`, with centers on `A` that contain `J`, such that each center on `A` that contains `J` contains the center of some `ν ∈ G`. The centers of the members of `G` are the minimal primes of `J`, and each prime of `A` is the center of a valuation (theorem of Chevalley). -/
theorem exists_generic_ideal {A : Subalgebra k K} (hA : IsAffineModel A) (J : Ideal A) :
    ∃ G : Set (ValuationSubring K), G.Finite ∧
      (∀ ν ∈ G, ∃ h : ∀ a : A, (a : K) ∈ ν, J ≤ valuationCenter ν A h) ∧
      ∀ μ : ValuationSubring K, ∀ h : ∀ a : A, (a : K) ∈ μ, J ≤ valuationCenter μ A h →
        ∃ ν ∈ G, ∃ h' : ∀ a : A, (a : K) ∈ ν, valuationCenter ν A h' ≤ valuationCenter μ A h := by
  classical
  have : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  have hex : ∀ q ∈ J.minimalPrimes, ∃ ν : ValuationSubring K,
      ∃ h : ∀ a : A, (a : K) ∈ ν, valuationCenter ν A h = q := by
    intro q hq
    have hqp : q.IsPrime := hq.1.1
    obtain ⟨ν, -, hAν, hmem⟩ := @exists_valuationSubring_of_isPrime K _ A.toSubring q hqp
    refine ⟨ν, fun a => hAν a.2, ?_⟩
    ext b
    rw [mem_valuationCenter_iff']
    exact (hmem b).symm
  choose! ν hν hνq using hex
  refine ⟨ν '' J.minimalPrimes, (J.finite_minimalPrimes_of_isNoetherianRing A).image ν, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hν q hq, ?_⟩
    rw [hνq q hq]
    exact hq.1.2
  · intro μ h hle
    obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le hle
    refine ⟨ν q, ⟨q, hq, rfl⟩, hν q hq, ?_⟩
    rw [hνq q hq]
    exact hqle

/-- **The generic points of the bad locus.** Let `U` be a model, let `B` be an affine model, and let `U ∪ {B}` be separated. Then there is a finite set `Φ` of valuations in the bad locus of `B` on `U`, none of them all of `K`, such that a valuation with a center on `U` is in the bad locus if and only if its center is a specialization of the center of some `μ ∈ Φ`. So the bad locus is the closure of finitely many points. On each chart `C` of `U`, the members of `Φ` are the generic points of the zero set of the ideal of the common denominators of the generators of `B` (`not_forall_mem_iff_le_commonDenIdeal`). -/
theorem exists_generic_badLocus {U : Set (Subalgebra k K)} (hU : IsModel k U)
    {B : Subalgebra k K} (hB : IsAffineModel B)
    (hUB : ∀ C ∈ U, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) →
      (∀ b : B, (b : K) ∈ V) → (B : Set K) ⊆ centerLocalRing V C) :
    ∃ Φ : Finset (ValuationSubring K), (∀ μ ∈ Φ, badLocus U B μ) ∧ (∀ μ ∈ Φ, μ ≠ ⊤) ∧
      ∀ V : ValuationSubring K, HasCenterOn V U →
        (badLocus U B V ↔ ∃ μ ∈ Φ, CenterSpecializes V μ U) := by
  obtain ⟨S, hS⟩ := hB.1
  have hchar := fun C (hC : C ∈ U) V (hCV : ∀ c : C, (c : K) ∈ V) =>
    not_forall_mem_iff_le_commonDenIdeal hUB hS hC hCV
  choose! G hGf hG1 hG2 using fun C (hC : C ∈ U) =>
    exists_generic_ideal (hU.2.2.1 C hC) (commonDenIdeal C S)
  have hfin : (⋃ C ∈ U, G C).Finite := hU.2.1.biUnion hGf
  have hbad : ∀ μ ∈ hfin.toFinset, badLocus U B μ := by
    intro μ hμ
    obtain ⟨C, hC, hμC⟩ := Set.mem_iUnion₂.mp (hfin.mem_toFinset.mp hμ)
    obtain ⟨h, hle⟩ := hG1 C hC μ hμC
    exact ⟨⟨C, hC, h⟩, (hchar C hC μ h).mpr hle⟩
  refine ⟨hfin.toFinset, hbad, fun μ hμ => ne_top_of_badLocus (hbad μ hμ), ?_⟩
  rintro V ⟨C, hC, hCV⟩
  constructor
  · rintro ⟨-, hn⟩
    obtain ⟨ν, hν, h', hle⟩ := hG2 C hC V hCV ((hchar C hC V hCV).mp hn)
    exact ⟨ν, hfin.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨C, hC, hν⟩),
      (centerSpecializes_iff_valuationCenter_le hU hC hCV).mpr ⟨h', hle⟩⟩
  · rintro ⟨μ, hμ, hspec⟩
    obtain ⟨h, hle⟩ := (centerSpecializes_iff_valuationCenter_le hU hC hCV).mp hspec
    exact ⟨⟨C, hC, hCV⟩, (hchar C hC V hCV).mpr
      (((hchar C hC μ h).mp (hbad μ hμ).2).trans hle)⟩

end Generic

/-! ### Specializations on an open submodel -/

section Open

/-- Let `U` have its local rings in `X`. If the center of `V` on `U` is a specialization of the center of `μ`, then the same holds on `X`. -/
theorem centerSpecializes_of_hasLocalRingsIn {U X : Set (Subalgebra k K)}
    (hUX : HasLocalRingsIn U X) {V μ : ValuationSubring K} (h : CenterSpecializes V μ U) :
    CenterSpecializes V μ X := by
  obtain ⟨C, hC, C', hC', hCV, hC'μ, hsub⟩ := h
  obtain ⟨D, hD, hDV, hCD⟩ := hUX C hC V hCV
  obtain ⟨D', hD', hD'μ, hC'D'⟩ := hUX C' hC' μ hC'μ
  refine ⟨D, hD, D', hD', hDV, hD'μ, ?_⟩
  rw [← hCD, ← hC'D']
  exact hsub

/-- Let `U` have its local rings in the model `X`, and let `V` and `μ` have centers on `U`. Then the center of `V` on `U` is a specialization of the center of `μ` if and only if the same holds on `X`. -/
theorem centerSpecializes_iff_of_hasLocalRingsIn {U X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hUX : HasLocalRingsIn U X) {V μ : ValuationSubring K} (hV : HasCenterOn V U)
    (hμ : HasCenterOn μ U) : CenterSpecializes V μ U ↔ CenterSpecializes V μ X := by
  refine ⟨centerSpecializes_of_hasLocalRingsIn hUX, ?_⟩
  rintro ⟨D, hD, D', hD', hDV, hD'μ, hsub⟩
  obtain ⟨C, hC, hCV⟩ := hV
  obtain ⟨C', hC', hC'μ⟩ := hμ
  obtain ⟨E, hE, hEV, hCE⟩ := hUX C hC V hCV
  obtain ⟨E', hE', hE'μ, hC'E'⟩ := hUX C' hC' μ hC'μ
  refine ⟨C, hC, C', hC', hCV, hC'μ, ?_⟩
  rw [hCE, hC'E', centerLocalRing_eq_of_isModel hX hE hD hEV hDV,
    centerLocalRing_eq_of_isModel hX hE' hD' hE'μ hD'μ]
  exact hsub

end Open

end Singularity.T8Nagata
