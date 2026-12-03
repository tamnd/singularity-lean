/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Compactness
import Singularity.Statements.Principalization

/-!
# Compactness for an ideal: a finite cover on which the ideal is invertible

This file is a part of the Lean work on Target T8. It proves box C2 of milestone S16 (#686), which is Proposition 2.9.2, part 2, of Volume 9 of the handbook. Let `X` be a model of `K/k`, and let `I` be a nonzero ideal sheaf on `X`. Assume that each valuation of `K/k` with a center on `X` has embedded local uniformization (Definition 2.9.1, part 3). Then there are finitely many models `X_1, ..., X_m`, proper and birational over `X`, with this property: each valuation with a center on `X` has a regular center on some `X_i`, and the ideal `I 𝒪_{X_i}` is invertible at this center. Part 1 of the proposition (box C1) is in `Singularity/Valuation/T8Compactness.lean`, and this file follows its proof.

## Main definitions

* `IsPrincipalAtCenter V A F`: the ideal that the finite set `F` generates is principal at the center of `V` on the chart `A`, and one element of `F` generates it.
* `IsNonzeroIdealOn X I`: the function `I` gives a nonzero ideal sheaf on the model `X` by a finite set of generators on each chart.
* `regularPrincipalCenterSet A F`: the points of the Zariski-Riemann space `ZR(K/k)` with a regular center on `Spec A` at which `F` generates a principal ideal.

## Main results

* `isInvertibleAt_of_isPrincipalAtCenter`: `IsPrincipalAtCenter` gives an invertible ideal of the local ring `A_P` at the center, in the sense of `Singularity.IsInvertibleAt`.
* `isOpen_setOf_isPrincipalAtCenter`, `isOpen_regularPrincipalCenterSet`: the sets of valuations where the ideal is principal, and where in addition the center is regular, are open in `ZR(K/k)`.
* `exists_regular_isPrincipalAtCenter`: the step for one valuation. Embedded local uniformization gives an affine model with a regular center at which the ideal is principal.
* `exists_finset_regularPrincipalCenter_of_isModel`: box C2 with affine models. There are finitely many affine models `A_1, ..., A_m`, each of them over a chart `B_i` of `X`, such that each valuation with a center on `X` has a regular center on some `Spec A_i`, and the ideal of `B_i` is principal at this center.
* `exists_finset_isProperBirational_isPrincipalAtCenter`, `exists_finset_isProperBirational_isInvertibleAt`: box C2 with models (Proposition 2.9.2, part 2).

## The choices

The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`: a model is a finite set of charts, and each chart is an affine model of `K/k`. A coherent ideal sheaf `I` on a model `X` is given on each chart `B` by a finite set of generators `I B ⊆ B` (`IsNonzeroIdealOn`). The ideal sheaf is nonzero, so on each chart one generator is not zero. The theorems do not need the condition that the ideals of two charts agree on the overlap. The conclusion names the chart `B` of `X` whose ideal is used. If the ideals agree on the overlaps, then the ideal of `B` at the center is the stalk of `I`, and it does not depend on `B`.

The embedded form of local uniformization is `Singularity.T8Statements.HasEmbeddedLocalUniformization`. It is a hypothesis of the theorems, not an axiom. It takes the generators `f_1, ..., f_q` of the ideal with `ν(f_1) ≤ ... ≤ ν(f_q)`, and it gives `f_1 ∣ f_i` at the regular center. So `I A_P = f_1 A_P` (Volume 9, Section 2.9, Exercise 5). The proof sorts the nonzero generators by their values (`List.mergeSort`).

The statement that `I` is principal at the center of `V` on the chart `A` is `IsPrincipalAtCenter`: there is `f ∈ F` with `f ≠ 0` such that `g / f` is in the local ring of `A` at the center of `V` for each `g ∈ F`. The local ring is `Singularity.centerLocalRing V A`, a set of fractions in `K`. This form makes the openness simple. If `g / f = a / s` with `a, s ∈ A` and `s` a unit of `V`, then the same fraction works for each valuation `μ` with `s⁻¹ ∈ μ`. So the set of these valuations is a neighbourhood of `V` in `ZR(K/k)`. This is the open set `D(s)` of the proof in the handbook. The theorem `isInvertibleAt_of_isPrincipalAtCenter` shows that the condition is the invertibility of the ideal `I A_P` of the local ring `A_P` in the sense of `Singularity.IsInvertibleAt` of `Singularity/Statements/Principalization.lean`, the notion that `WeakPrincipalizationFour` uses.

The proposition of the handbook gives open sets `U_i` of the models `X_i`. As in `Singularity/Valuation/T8Compactness.lean`, the theorems here give the property for each valuation instead. The set `U_i` is the set of the centers of the valuations of `regularPrincipalCenterSet A_i (I B_i)`, and this set of valuations is open (`isOpen_regularPrincipalCenterSet`).

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977.
* The handbook, Volume 3, Theorem 1.5.3 (the Zariski-Riemann space is quasi-compact).
* The handbook, Volume 9, Definition 2.9.1, Proposition 2.9.2 and Section 2.9, Exercise 5.
-/

open IsLocalRing TopologicalSpace

namespace Singularity.T8CompactnessIdeal

open T8Statements T8Models T8Compactness

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Principal ideals at the center -/

section Principal

/-- The ideal generated by the finite set `F` of `K` is principal at the center of `V` on the chart `A`, with a generator in `F`: there is `f ∈ F` with `f ≠ 0` such that `g / f` is in the local ring of `A` at the center of `V` for each `g ∈ F`. If `F ⊆ A ⊆ V`, then `F A_P = f A_P` for the center `P = m_V ∩ A` (`isInvertibleAt_of_isPrincipalAtCenter`). -/
def IsPrincipalAtCenter (V : ValuationSubring K) (A : Subalgebra k K) (F : Finset K) : Prop :=
  ∃ f ∈ F, f ≠ 0 ∧ ∀ g ∈ F, g / f ∈ centerLocalRing V A

/-- An element `s` of `A` that is not in the center `m_V ∩ A` is not zero, and its inverse is in `V`. -/
theorem ne_zero_and_inv_mem_of_not_mem_valuationCenter {V : ValuationSubring K}
    {A : Subalgebra k K} {h : ∀ a : A, (a : K) ∈ V} {s : A} (hs : s ∉ valuationCenter V A h) :
    (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ V := by
  rw [mem_valuationCenter_iff'] at hs
  have heq : V.valuation (s : K) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (h s)) (not_lt.mp hs)
  have hs0 : (s : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at heq
    exact zero_ne_one heq
  refine ⟨hs0, ?_⟩
  rw [← V.valuation_le_one_iff, map_inv₀, heq, inv_one]

/-- An element `s ≠ 0` of `A` with `s⁻¹ ∈ V` is not in the center `m_V ∩ A`. -/
theorem not_mem_valuationCenter_of_inv_mem {V : ValuationSubring K} {A : Subalgebra k K}
    {h : ∀ a : A, (a : K) ∈ V} {s : A} (hs0 : (s : K) ≠ 0) (hs : (s : K)⁻¹ ∈ V) :
    s ∉ valuationCenter V A h := by
  rw [mem_valuationCenter_iff']
  intro hlt
  have hle : V.valuation (s : K)⁻¹ ≤ 1 := (V.valuation_le_one_iff _).mpr hs
  have h3 := mul_lt_one_of_lt_of_le hlt hle
  rw [← map_mul, mul_inv_cancel₀ hs0, map_one] at h3
  exact lt_irrefl _ h3

/-- A chart `A ⊆ V` maps injectively to its local ring `A_P` at the center of `V`. -/
theorem injective_algebraMap_localization {V : ValuationSubring K} {A : Subalgebra k K}
    (h : ∀ a : A, (a : K) ∈ V) :
    Function.Injective (algebraMap A (Localization.AtPrime (valuationCenter V A h))) :=
  IsLocalization.injective (Localization.AtPrime (valuationCenter V A h))
    (Ideal.primeCompl_le_nonZeroDivisors (valuationCenter V A h))

/-- Let `f, g ∈ A` with `f ≠ 0`. If `f` divides `g` in the local ring `A_P` at the center of `V`, then `g / f` is in the local ring of `A` at the center of `V`, as a subset of `K`. -/
theorem div_mem_centerLocalRing_of_dvd {V : ValuationSubring K} {A : Subalgebra k K}
    (h : ∀ a : A, (a : K) ∈ V) {f g : A} (hf : (f : K) ≠ 0)
    (hfg : algebraMap A (Localization.AtPrime (valuationCenter V A h)) f ∣
      algebraMap A (Localization.AtPrime (valuationCenter V A h)) g) :
    (g : K) / f ∈ centerLocalRing V A := by
  obtain ⟨c, hc⟩ := hfg
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (valuationCenter V A h).primeCompl c
  have hgs : g * (s : A) = f * a := by
    apply injective_algebraMap_localization h
    rw [map_mul, map_mul, hc, mul_assoc, hs]
  obtain ⟨hs0, hsV⟩ :=
    ne_zero_and_inv_mem_of_not_mem_valuationCenter (Ideal.mem_primeCompl_iff.mp s.2)
  refine ⟨a, a.2, ((s : A) : K), (s : A).2, hs0, hsV, ?_⟩
  rw [div_eq_div_iff hf hs0]
  have hK : (g : K) * ((s : A) : K) = f * a := congrArg Subtype.val hgs
  rw [hK, mul_comm]

/-- Let `f, g ∈ A` with `f ≠ 0`. If `g / f` is in the local ring of `A` at the center of `V`, then `f` divides `g` in the local ring `A_P` at the center. -/
theorem dvd_of_div_mem_centerLocalRing {V : ValuationSubring K} {A : Subalgebra k K}
    (h : ∀ a : A, (a : K) ∈ V) {f g : A} (hf : (f : K) ≠ 0)
    (hfg : (g : K) / f ∈ centerLocalRing V A) :
    algebraMap A (Localization.AtPrime (valuationCenter V A h)) f ∣
      algebraMap A (Localization.AtPrime (valuationCenter V A h)) g := by
  obtain ⟨a, ha, s, hs, hs0, hsV, heq⟩ := hfg
  rw [div_eq_div_iff hf hs0] at heq
  have hsP : (⟨s, hs⟩ : A) ∉ valuationCenter V A h := not_mem_valuationCenter_of_inv_mem hs0 hsV
  have hu : IsUnit (algebraMap A (Localization.AtPrime (valuationCenter V A h)) ⟨s, hs⟩) :=
    IsLocalization.map_units _ (⟨⟨s, hs⟩, hsP⟩ : (valuationCenter V A h).primeCompl)
  have hA : g * ⟨s, hs⟩ = ⟨a, ha⟩ * f := Subtype.ext heq
  refine hu.dvd_mul_right.mp ?_
  rw [← map_mul, hA, map_mul]
  exact dvd_mul_left _ _

/-- Let `F ⊆ A ⊆ V`. If `F` generates a principal ideal at the center of `V` on `A`, then the ideal `F A_P` of the local ring `A_P` at the center is invertible: it is generated by one nonzerodivisor. -/
theorem isInvertibleAt_of_isPrincipalAtCenter {V : ValuationSubring K} {A : Subalgebra k K}
    (h : ∀ a : A, (a : K) ∈ V) {F : Finset K} (hF : (F : Set K) ⊆ A)
    (hP : IsPrincipalAtCenter V A F) :
    IsInvertibleAt ((Ideal.span {a : A | (a : K) ∈ F}).map
      (algebraMap A (Localization.AtPrime (valuationCenter V A h)))) := by
  obtain ⟨f, hfF, hf0, hdiv⟩ := hP
  let f' : A := ⟨f, hF hfF⟩
  refine ⟨algebraMap A _ f', ?_, le_antisymm ?_ ?_⟩
  · refine mem_nonZeroDivisors_of_ne_zero fun h0 => hf0 ?_
    have hf' : f' = 0 :=
      injective_algebraMap_localization h (h0.trans (map_zero _).symm)
    exact congrArg Subtype.val hf'
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro a ha
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    exact dvd_of_div_mem_centerLocalRing h (f := f') hf0 (hdiv a ha)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (show ((f' : A) : K) ∈ F from hfF))

end Principal

/-! ### Openness -/

section Open

/-- The set of the valuations `w` of `K/k` such that `F` generates a principal ideal at the center of `w` on `A` is open in `ZR(K/k)`. If `g / f = a / s` with `s⁻¹ ∈ w`, then the same fraction works on the basic open set of the valuations that contain the elements `s⁻¹`. -/
theorem isOpen_setOf_isPrincipalAtCenter (A : Subalgebra k K) (F : Finset K) :
    IsOpen {w : ZariskiRiemann k K | IsPrincipalAtCenter w.toValuationSubring A F} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  rintro w ⟨f, hfF, hf0, hdiv⟩
  have hdiv' : ∀ g ∈ F, ∃ a ∈ A, ∃ s ∈ A, s ≠ 0 ∧ s⁻¹ ∈ w.toValuationSubring ∧
      g / f = a / s := hdiv
  choose! a ha s hs hs0 hsw hgs using hdiv'
  refine ⟨ZariskiRiemann.basicOpen (F.image fun g => (s g)⁻¹), ?_,
    ZariskiRiemann.isOpen_basicOpen _, ?_⟩
  · intro u hu
    exact ⟨f, hfF, hf0, fun g hg => ⟨a g, ha g hg, s g, hs g hg, hs0 g hg,
      hu _ (Finset.mem_image_of_mem _ hg), hgs g hg⟩⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    exact hsw g hg

/-- The points of `ZR(K/k)` with a regular center on `Spec A` at which the finite set `F` generates a principal ideal. -/
def regularPrincipalCenterSet (A : Subalgebra k K) (F : Finset K) : Set (ZariskiRiemann k K) :=
  regularCenterSet A ∩ {w | IsPrincipalAtCenter w.toValuationSubring A F}

/-- For a finitely generated `k`-subalgebra `A` of `K`, the set `regularPrincipalCenterSet A F` is open in `ZR(K/k)`. -/
theorem isOpen_regularPrincipalCenterSet (A : Subalgebra k K) (hA : A.FG) (F : Finset K) :
    IsOpen (regularPrincipalCenterSet A F) :=
  (T8RegularLocus.isOpen_regularCenterSet A hA).inter (isOpen_setOf_isPrincipalAtCenter A F)

end Open

/-! ### One valuation -/

section One

/-- The step for one valuation. Let `V` have embedded local uniformization, let `s ⊆ V` be finite, and let `F ⊆ V` be a finite set with a nonzero element. Then there is an affine model `A` with `s ⊆ A ⊆ V` such that the center of `V` on `Spec A` is regular and `F` generates a principal ideal at this center. Apply the embedded form to the nonzero elements of `F`, sorted by their values. The first of them divides the others. -/
theorem exists_regular_isPrincipalAtCenter {V : ValuationSubring K}
    (hV : HasEmbeddedLocalUniformization k V) (s : Finset K) (hs : ∀ x ∈ s, x ∈ V)
    (F : Finset K) (hFV : ∀ g ∈ F, g ∈ V) (hF : ∃ g ∈ F, g ≠ 0) :
    ∃ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V), IsAffineModel A ∧ (s : Set K) ⊆ A ∧
      IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) ∧
      IsPrincipalAtCenter V A F := by
  classical
  let le : K → K → Bool := fun x y => decide (V.valuation y ≤ V.valuation x)
  let l : List K := ((F.filter (· ≠ 0)).toList).mergeSort le
  have hsorted : l.Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) _
  have hmem : ∀ x, x ∈ l ↔ x ∈ F ∧ x ≠ 0 := by
    intro x
    simp only [l, List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter]
  obtain ⟨g₀, hg₀F, hg₀⟩ := hF
  have hlen : 0 < l.length := List.length_pos_of_mem ((hmem g₀).mpr ⟨hg₀F, hg₀⟩)
  have hmono : ∀ i j : Fin l.length, i ≤ j → V.valuation (l.get j) ≤ V.valuation (l.get i) := by
    intro i j hij
    rcases hij.lt_or_eq with hij | rfl
    · have := List.pairwise_iff_get.mp hsorted i j hij
      simpa only [le, decide_eq_true_eq] using this
    · exact le_rfl
  obtain ⟨A, h, hfA, hmod, hsA, hreg, -, -, -, hdvd⟩ :=
    hV s hs l.length (fun i => l.get i) (fun i => hFV _ ((hmem _).mp (List.get_mem _ _)).1)
      (fun i => ((hmem _).mp (List.get_mem _ _)).2) hmono
  refine ⟨A, h, hmod, hsA, hreg, l.get ⟨0, hlen⟩, ((hmem _).mp (List.get_mem _ _)).1,
    ((hmem _).mp (List.get_mem _ _)).2, fun g hg => ?_⟩
  by_cases hg0 : g = 0
  · subst hg0
    rw [zero_div]
    exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp, by simp⟩
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((hmem g).mpr ⟨hg, hg0⟩)
    exact div_mem_centerLocalRing_of_dvd h (f := ⟨_, hfA ⟨0, hlen⟩⟩) (g := ⟨_, hfA j⟩)
      ((hmem _).mp (List.get_mem _ _)).2 (hdvd _ _ (Nat.zero_le _))

end One

/-! ### Box C2: the finite cover on which the ideal is invertible -/

section Cover

variable (X : Set (Subalgebra k K)) in
/-- The function `I` gives a nonzero ideal sheaf on the model `X` by generators on each chart: for each chart `B` of `X`, the finite set `I B` is contained in `B` and has an element that is not zero. The ideal sheaf on `Spec B` is the ideal of `B` generated by `I B`. -/
def IsNonzeroIdealOn (I : Subalgebra k K → Finset K) : Prop :=
  ∀ B ∈ X, (I B : Set K) ⊆ B ∧ ∃ g ∈ I B, g ≠ 0

/-- Box C2 with affine models (Volume 9, Proposition 2.9.2, part 2). Let `X` be a model of `K/k`, and let `I` be a nonzero ideal sheaf on `X`. Assume that each valuation with a center on `X` has embedded local uniformization. Then there are finitely many pairs `(A_i, B_i)`, with `A_i` an affine model of `K/k` and `B_i ⊆ A_i` a chart of `X`, such that each valuation with a center on `X` has a regular center on some `Spec A_i`, and the ideal `I B_i` is principal at this center. -/
theorem exists_finset_regularPrincipalCenter_of_isModel {X : Set (Subalgebra k K)}
    (hX : IsModel k X) {I : Subalgebra k K → Finset K} (hI : IsNonzeroIdealOn X I)
    (hELU : ∀ V : ValuationSubring K, HasCenterOn V X → HasEmbeddedLocalUniformization k V) :
    ∃ t : Finset (Subalgebra k K × Subalgebra k K),
      (∀ p ∈ t, IsAffineModel p.1 ∧ p.2 ∈ X ∧ p.2 ≤ p.1) ∧
      ∀ V : ValuationSubring K, HasCenterOn V X →
        ∃ p ∈ t, ∃ h : ∀ a : p.1, (a : K) ∈ V,
          IsRegularLocalRing (Localization.AtPrime (valuationCenter V p.1 h)) ∧
          IsPrincipalAtCenter V p.1 (I p.2) := by
  classical
  have hex : ∀ w : {w : ZariskiRiemann k K // HasCenterOn w.toValuationSubring X},
      ∃ p : Subalgebra k K × Subalgebra k K, (IsAffineModel p.1 ∧ p.2 ∈ X ∧ p.2 ≤ p.1) ∧
        w.1 ∈ regularPrincipalCenterSet p.1 (I p.2) := by
    rintro ⟨w, hw⟩
    obtain ⟨B, hB, hBw⟩ := id hw
    obtain ⟨s, hs⟩ := (hX.2.2.1 B hB).1
    have hsw : ∀ x ∈ s, x ∈ w.toValuationSubring := fun x hx =>
      hBw ⟨x, hs ▸ Algebra.subset_adjoin hx⟩
    obtain ⟨hIB, hI0⟩ := hI B hB
    obtain ⟨A, h, hA, hsA, hreg, hprin⟩ := exists_regular_isPrincipalAtCenter (hELU _ hw) s hsw
      (I B) (fun g hg => hBw ⟨g, hIB hg⟩) hI0
    refine ⟨(A, B), ⟨hA, hB, ?_⟩, ⟨h, hreg⟩, hprin⟩
    rw [← hs]
    exact Algebra.adjoin_le hsA
  choose p hp hwp using hex
  obtain ⟨t, ht⟩ := (isCompact_setOf_hasCenterOn hX.2.1).elim_finite_subcover
    (fun w => regularPrincipalCenterSet (p w).1 (I (p w).2))
    (fun w => isOpen_regularPrincipalCenterSet _ (hp w).1.1 _)
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwp ⟨w, hw⟩⟩)
  refine ⟨t.image p, fun q hq => ?_, fun V hV => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
    exact hp w
  · have hmem : ZariskiRiemann.mk (A := k) V (algebraMap_mem_of_hasCenterOn hV) ∈
        {w : ZariskiRiemann k K | HasCenterOn w.toValuationSubring X} := hV
    obtain ⟨w, hw, hwV⟩ := Set.mem_iUnion₂.mp (ht hmem)
    obtain ⟨⟨h, hreg⟩, hprin⟩ := hwV
    exact ⟨p w, Finset.mem_image_of_mem p hw, h, hreg, hprin⟩

/-- Box C2 with models (Volume 9, Proposition 2.9.2, part 2). Let `X` be a model of `K/k`, and let `I` be a nonzero ideal sheaf on `X`. Assume that each valuation with a center on `X` has embedded local uniformization. Then there are finitely many models `W_1, ..., W_m`, proper and birational over `X`, with this property. For each valuation `V` with a center on `X`, there are an `i`, a chart `A` of `W_i` and a chart `B ⊆ A` of `X` such that the center of `V` on `Spec A` is regular and the ideal `I B` is principal at this center. -/
theorem exists_finset_isProperBirational_isPrincipalAtCenter {X : Set (Subalgebra k K)}
    (hX : IsModel k X) {I : Subalgebra k K → Finset K} (hI : IsNonzeroIdealOn X I)
    (hELU : ∀ V : ValuationSubring K, HasCenterOn V X → HasEmbeddedLocalUniformization k V) :
    ∃ L : Finset (Set (Subalgebra k K)), (∀ W ∈ L, IsModel k W ∧ IsProperBirational W X) ∧
      ∀ V : ValuationSubring K, HasCenterOn V X →
        ∃ W ∈ L, ∃ A ∈ W, ∃ B ∈ X, B ≤ A ∧ ∃ h : ∀ a : A, (a : K) ∈ V,
          IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) ∧
          IsPrincipalAtCenter V A (I B) := by
  classical
  obtain ⟨t, ht, hV⟩ := exists_finset_regularPrincipalCenter_of_isModel hX hI hELU
  have hex : ∀ p ∈ t, ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W X ∧
      p.1 ∈ W := by
    intro p hp
    obtain ⟨hAa, hB, hBA⟩ := ht p hp
    exact exists_isProperBirational_mem hX hB hBA hAa.1
  choose! W hW hWX hAW using hex
  refine ⟨t.image W, fun W' hW' => ?_, fun V hVX => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hW'
    exact ⟨hW p hp, hWX p hp⟩
  · obtain ⟨p, hp, h, hreg, hprin⟩ := hV V hVX
    exact ⟨W p, Finset.mem_image_of_mem W hp, p.1, hAW p hp, p.2, (ht p hp).2.1, (ht p hp).2.2,
      h, hreg, hprin⟩

/-- Box C2 with models and invertible ideals (Volume 9, Proposition 2.9.2, part 2). The same as `exists_finset_isProperBirational_isPrincipalAtCenter`, with the conclusion that the ideal `I B 𝒪_{W_i}` at the center of `V` is invertible (`Singularity.IsInvertibleAt`): it is generated by one nonzerodivisor of the local ring `A_P`. -/
theorem exists_finset_isProperBirational_isInvertibleAt {X : Set (Subalgebra k K)}
    (hX : IsModel k X) {I : Subalgebra k K → Finset K} (hI : IsNonzeroIdealOn X I)
    (hELU : ∀ V : ValuationSubring K, HasCenterOn V X → HasEmbeddedLocalUniformization k V) :
    ∃ L : Finset (Set (Subalgebra k K)), (∀ W ∈ L, IsModel k W ∧ IsProperBirational W X) ∧
      ∀ V : ValuationSubring K, HasCenterOn V X →
        ∃ W ∈ L, ∃ A ∈ W, ∃ B ∈ X, B ≤ A ∧ ∃ h : ∀ a : A, (a : K) ∈ V,
          IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) ∧
          IsInvertibleAt ((Ideal.span {a : A | (a : K) ∈ I B}).map
            (algebraMap A (Localization.AtPrime (valuationCenter V A h)))) := by
  obtain ⟨L, hL, hV⟩ := exists_finset_isProperBirational_isPrincipalAtCenter hX hI hELU
  refine ⟨L, hL, fun V hVX => ?_⟩
  obtain ⟨W, hW, A, hA, B, hB, hBA, h, hreg, hprin⟩ := hV V hVX
  exact ⟨W, hW, A, hA, B, hB, hBA, h, hreg,
    isInvertibleAt_of_isPrincipalAtCenter h (fun x hx => hBA ((hI B hB).1 hx)) hprin⟩

end Cover

end Singularity.T8CompactnessIdeal
