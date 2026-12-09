/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataQdom
import Singularity.Valuation.T8NagataBlowup

/-!
# Pullbacks, products and towers of blowups of models

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It gives the operations on the ideal sheaves of `Singularity.T8Nagata.IsIdealSheaf` that the proof uses, and the towers of blowups. File L3 of the plan of box E9n.

An ideal sheaf on a model `X` is a finite set `I C` of elements of `K` for each chart `C` of `X`. The ideal that `I C` generates in the local ring of `C` at the center of a valuation `V` is `spanAt V C (I C)`. This file shows that `spanAt` is closed under sums and under products with elements of the local ring, and that it grows with the chart. Then the operations on ideal sheaves are chart by chart:

* the pullback of `I` to a model `W` whose charts contain charts of `X` (`pullbackIdeal`);
* the product `C ↦ I C * J C` and the finite products;
* the sum `C ↦ I C ∪ J C` and the finite sums.

## Main results

* `isIdealSheaf_pullbackIdeal`: the pullback of an ideal sheaf is an ideal sheaf.
* `modelDominates_blowupModel_pullbackIdeal`: the blowup of `W` along the pullback dominates the blowup of `X`.
* `hasLocalRingsIn_join_of_quasiDominates`, `hasLocalRingsIn_join_of_modelDominates`: if `W` quasi-dominates `X`, then the join of `W` and `X` is an open submodel of `W`. If `W` dominates `X`, then the join and `W` are the same up to local rings.
* `modelDominates_blowupModel_mul`: Vojta, Lemma 1.4. The blowup along the product `I J` dominates the blowup along `I`. At a valuation `V`, let `f ∈ I C` and `g ∈ J C` have minimal value. Then `fg` has minimal value in `I C * J C`, and `x / f = (x g) / (f g)` for each `x ∈ I C`.
* `IsAdmissibleBlowup`: the towers of blowups along ideal sheaves that are principal at the centers of the valuations with a center on a submodel `U`. A tower is a model, proper and birational over the base (`IsAdmissibleBlowup.isModel`, `IsAdmissibleBlowup.isProperBirational`), it does not change `U` (`IsAdmissibleBlowup.hasLocalRingsIn`), and two towers make a tower (`IsAdmissibleBlowup.trans`). With towers, the proof does not need Vojta, Proposition 1.5 (a composite of blowups is a blowup).

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Section 1, Lemma 1.4.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
-/

open IsLocalRing
open scoped Pointwise

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The ideal generated at the center -/

section SpanAt

variable {V : ValuationSubring K} {C D : Subalgebra k K} {S T : Finset K}

/-- The element `0` is in the ideal that `S` generates. -/
theorem zero_mem_spanAt (V : ValuationSubring K) (C : Subalgebra k K) (S : Finset K) :
    (0 : K) ∈ spanAt V C S :=
  ⟨fun _ => 0, fun _ _ => Monomialization.subset_centerLocalRing V C C.zero_mem, by simp⟩

/-- The ideal that `S` generates is closed under sums. -/
theorem add_mem_spanAt {x y : K} (hx : x ∈ spanAt V C S) (hy : y ∈ spanAt V C S) :
    x + y ∈ spanAt V C S := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun s => c s + d s, fun s hs => ?_, ?_⟩
  · have h : c s + d s ∈ centerLocalSubalgebra V C := add_mem (hc s hs) (hd s hs)
    exact h
  · rw [← Finset.sum_add_distrib]
    simp only [add_mul]

/-- The ideal that `S` generates is closed under the products with the elements of the local ring. -/
theorem mul_mem_spanAt {a x : K} (ha : a ∈ centerLocalRing V C) (hx : x ∈ spanAt V C S) :
    a * x ∈ spanAt V C S := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun s => a * c s, fun s hs => ?_, ?_⟩
  · have h : a * c s ∈ centerLocalSubalgebra V C := mul_mem ha (hc s hs)
    exact h
  · rw [Finset.mul_sum]
    simp only [mul_assoc]

/-- The ideal that `S` generates is closed under finite sums. -/
theorem sum_mem_spanAt {ι : Type*} (t : Finset ι) {f : ι → K}
    (h : ∀ i ∈ t, f i ∈ spanAt V C S) : ∑ i ∈ t, f i ∈ spanAt V C S :=
  Finset.sum_induction f (· ∈ spanAt V C S) (fun _ _ => add_mem_spanAt)
    (zero_mem_spanAt V C S) h

/-- Let the local ring of `C` be contained in the local ring of `D` at the center of `V`. If each element of `S` is in the ideal that `T` generates on `D`, then the ideal that `S` generates on `C` is contained in the ideal that `T` generates on `D`. -/
theorem spanAt_subset (hCD : centerLocalRing V C ⊆ centerLocalRing V D)
    (hST : ∀ s ∈ S, s ∈ spanAt V D T) : spanAt V C S ⊆ spanAt V D T := by
  rintro _ ⟨c, hc, rfl⟩
  exact sum_mem_spanAt S fun s hs => mul_mem_spanAt (hCD (hc s hs)) (hST s hs)

/-- The ideal that `S` generates grows with the chart. -/
theorem spanAt_mono (hCD : C ≤ D) : spanAt V C S ⊆ spanAt V D S :=
  spanAt_subset (centerLocalRing_mono V hCD) fun _ hs => mem_spanAt_of_mem hs

/-- The ideal that `S` generates grows with `S`. -/
theorem spanAt_mono_right (hST : S ⊆ T) : spanAt V C S ⊆ spanAt V C T :=
  spanAt_subset subset_rfl fun _ hs => mem_spanAt_of_mem (hST hs)

/-- The product of an element of the ideal that `S` generates and an element of the ideal that `T` generates is in the ideal that `S * T` generates. -/
theorem mul_mem_spanAt_mul [DecidableEq K] {a b : K} (ha : a ∈ spanAt V C S)
    (hb : b ∈ spanAt V C T) : a * b ∈ spanAt V C (S * T) := by
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨d, hd, rfl⟩ := hb
  rw [Finset.sum_mul]
  refine sum_mem_spanAt S fun s hs => ?_
  rw [Finset.mul_sum]
  refine sum_mem_spanAt T fun t ht => ?_
  have hst : c s * s * (d t * t) = c s * d t * (s * t) := by ring
  have hcd : c s * d t ∈ centerLocalSubalgebra V C := mul_mem (hc s hs) (hd t ht)
  rw [hst]
  exact mul_mem_spanAt hcd (mem_spanAt_of_mem (Finset.mul_mem_mul hs ht))

end SpanAt

/-! ### Principal ideals at the center -/

section Principal

variable {V : ValuationSubring K} {C D : Subalgebra k K} {S T : Finset K}

/-- An ideal that is principal at the center of `V` on `C` is principal on each larger chart. -/
theorem IsPrincipalAtCenter.mono (h : IsPrincipalAtCenter V C S) (hCD : C ≤ D) :
    IsPrincipalAtCenter V D S := by
  obtain ⟨f, hf, hf0, hdiv⟩ := h
  exact ⟨f, hf, hf0, fun g hg => centerLocalRing_mono V hCD (hdiv g hg)⟩

/-- The product of two ideals that are principal at the center of `V` is principal, with the product of the generators. -/
theorem IsPrincipalAtCenter.mul [DecidableEq K] (hS : IsPrincipalAtCenter V C S)
    (hT : IsPrincipalAtCenter V C T) : IsPrincipalAtCenter V C (S * T) := by
  obtain ⟨f, hf, hf0, hdiv⟩ := hS
  obtain ⟨f', hf', hf'0, hdiv'⟩ := hT
  refine ⟨f * f', Finset.mul_mem_mul hf hf', mul_ne_zero hf0 hf'0, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
  rw [mul_div_mul_comm]
  have h : a / f * (b / f') ∈ centerLocalSubalgebra V C := mul_mem (hdiv a ha) (hdiv' b hb)
  exact h

/-- The ideal `{1}` is principal at the center of each valuation. -/
theorem isPrincipalAtCenter_one (V : ValuationSubring K) (C : Subalgebra k K) :
    IsPrincipalAtCenter V C 1 := by
  refine ⟨1, Finset.mem_one.mpr rfl, one_ne_zero, fun x hx => ?_⟩
  rw [Finset.mem_one.mp hx, div_one]
  exact Monomialization.subset_centerLocalRing V C C.one_mem

/-- A finite product of ideals that are principal at the center of `V` is principal. -/
theorem isPrincipalAtCenter_prod [DecidableEq K] {ι : Type*} (s : Finset ι)
    {I : ι → Finset K} (h : ∀ i ∈ s, IsPrincipalAtCenter V C (I i)) :
    IsPrincipalAtCenter V C (∏ i ∈ s, I i) :=
  Finset.prod_induction I (IsPrincipalAtCenter V C) (fun _ _ => IsPrincipalAtCenter.mul)
    (isPrincipalAtCenter_one V C) h

end Principal

/-! ### Products and sums of ideal sheaves -/

section Operations

variable {X : Set (Subalgebra k K)}

/-- The product of two ideal sheaves, chart by chart, is an ideal sheaf. -/
theorem isIdealSheaf_mul [DecidableEq K] {I J : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf X I) (hJ : IsIdealSheaf X J) : IsIdealSheaf X (fun C => I C * J C) := by
  refine ⟨fun C hC => ?_, fun V C hC C' hC' hCV hC'V x hx => ?_⟩
  · obtain ⟨f, hf, hf0⟩ := hI.1 C hC
    obtain ⟨g, hg, hg0⟩ := hJ.1 C hC
    exact ⟨f * g, Finset.mul_mem_mul hf hg, mul_ne_zero hf0 hg0⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    exact mul_mem_spanAt_mul (hI.2 V C hC C' hC' hCV hC'V a ha) (hJ.2 V C hC C' hC' hCV hC'V b hb)

/-- A finite product of ideal sheaves, chart by chart, is an ideal sheaf. The empty product is the ideal sheaf `{1}`. -/
theorem isIdealSheaf_prod [DecidableEq K] {ι : Type*} (s : Finset ι)
    {I : ι → Subalgebra k K → Finset K} (hI : ∀ i ∈ s, IsIdealSheaf X (I i)) :
    IsIdealSheaf X (fun C => ∏ i ∈ s, I i C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact isIdealSheaf_const ⟨1, Finset.mem_one.mpr rfl, one_ne_zero⟩
  | insert i s hi ih =>
    have heq : (fun C => ∏ j ∈ insert i s, I j C) = fun C => I i C * ∏ j ∈ s, I j C :=
      funext fun C => Finset.prod_insert hi
    rw [heq]
    exact isIdealSheaf_mul (hI i (Finset.mem_insert_self i s))
      (ih fun j hj => hI j (Finset.mem_insert_of_mem hj))

/-- The sum of two ideal sheaves, chart by chart, is an ideal sheaf. -/
theorem isIdealSheaf_union [DecidableEq K] {I J : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf X I) (hJ : IsIdealSheaf X J) : IsIdealSheaf X (fun C => I C ∪ J C) := by
  refine ⟨fun C hC => ?_, fun V C hC C' hC' hCV hC'V x hx => ?_⟩
  · obtain ⟨f, hf, hf0⟩ := hI.1 C hC
    exact ⟨f, Finset.mem_union_left _ hf, hf0⟩
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact spanAt_mono_right Finset.subset_union_left (hI.2 V C hC C' hC' hCV hC'V x hx)
    · exact spanAt_mono_right Finset.subset_union_right (hJ.2 V C hC C' hC' hCV hC'V x hx)

/-- A finite sum of ideal sheaves, chart by chart, is an ideal sheaf, if the family is not empty. -/
theorem isIdealSheaf_biUnion [DecidableEq K] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {I : ι → Subalgebra k K → Finset K} (hI : ∀ i ∈ s, IsIdealSheaf X (I i)) :
    IsIdealSheaf X (fun C => s.biUnion fun i => I i C) := by
  refine ⟨fun C hC => ?_, fun V C hC C' hC' hCV hC'V x hx => ?_⟩
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨f, hf, hf0⟩ := (hI i hi).1 C hC
    exact ⟨f, Finset.mem_biUnion.mpr ⟨i, hi, hf⟩, hf0⟩
  · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact spanAt_mono_right (Finset.subset_biUnion_of_mem (fun i => I i C') hi)
      ((hI i hi).2 V C hC C' hC' hCV hC'V x hx)

end Operations

/-! ### Pullbacks of ideal sheaves -/

section Pullback

open Classical in
/-- The pullback of the ideal sheaf `I` on `X` to a chart `D`: the set `I C` for a chart `C ≤ D` of `X`, chosen once and for all. It is empty if `D` contains no chart of `X`. Up to the ideal that it generates at the center of a valuation, it does not depend on the choice (`spanAt_pullbackIdeal`). -/
noncomputable def pullbackIdeal (X : Set (Subalgebra k K)) (I : Subalgebra k K → Finset K)
    (D : Subalgebra k K) : Finset K :=
  if h : ∃ C ∈ X, C ≤ D then I h.choose else ∅

/-- If the chart `D` contains a chart of `X`, then the pullback of `I` to `D` is `I C` for a chart `C ≤ D` of `X`. -/
theorem exists_pullbackIdeal_eq {X : Set (Subalgebra k K)} (I : Subalgebra k K → Finset K)
    {D : Subalgebra k K} (h : ∃ C ∈ X, C ≤ D) :
    ∃ C ∈ X, C ≤ D ∧ pullbackIdeal X I D = I C := by
  classical
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  rw [pullbackIdeal, dite_eq_left h]

/-- Let `C ≤ D` be a chart of `X` and let `V` contain `D`. Then the pullback of `I` to `D` and the set `I C` generate the same ideal in the local ring of `D` at the center of `V`. -/
theorem spanAt_pullbackIdeal {X : Set (Subalgebra k K)} {I : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf X I) {V : ValuationSubring K} {C D : Subalgebra k K} (hC : C ∈ X)
    (hCD : C ≤ D) (hDV : ∀ d : D, (d : K) ∈ V) :
    (∀ g ∈ I C, g ∈ spanAt V D (pullbackIdeal X I D)) ∧
      ∀ g ∈ pullbackIdeal X I D, g ∈ spanAt V D (I C) := by
  obtain ⟨C₀, hC₀, hC₀D, heq⟩ := exists_pullbackIdeal_eq I ⟨C, hC, hCD⟩
  have hCV : ∀ c : C, (c : K) ∈ V := fun c => hDV ⟨c, hCD c.2⟩
  have hC₀V : ∀ c : C₀, (c : K) ∈ V := fun c => hDV ⟨c, hC₀D c.2⟩
  rw [heq]
  exact ⟨fun g hg => spanAt_mono hC₀D (hI.2 V C hC C₀ hC₀ hCV hC₀V g hg),
    fun g hg => spanAt_mono hCD (hI.2 V C₀ hC₀ C hC hC₀V hCV g hg)⟩

/-- The pullback of an ideal sheaf on `X` to a set of charts `W` is an ideal sheaf on `W`, if each chart of `W` contains a chart of `X`. -/
theorem isIdealSheaf_pullbackIdeal {X W : Set (Subalgebra k K)} {I : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf X I) (hW : ∀ D ∈ W, ∃ C ∈ X, C ≤ D) :
    IsIdealSheaf W (pullbackIdeal X I) := by
  refine ⟨fun D hD => ?_, fun V D hD D' hD' hDV hD'V g hg => ?_⟩
  · obtain ⟨C, hC, -, heq⟩ := exists_pullbackIdeal_eq I (hW D hD)
    rw [heq]
    exact hI.1 C hC
  · obtain ⟨C, hC, hCD, heq⟩ := exists_pullbackIdeal_eq I (hW D hD)
    obtain ⟨C', hC', hC'D', heq'⟩ := exists_pullbackIdeal_eq I (hW D' hD')
    rw [heq] at hg
    rw [heq']
    exact spanAt_mono hC'D' (hI.2 V C hC C' hC' (fun c => hDV ⟨c, hCD c.2⟩)
      (fun c => hD'V ⟨c, hC'D' c.2⟩) g hg)

/-- Let `V` contain a chart `D` that contains a chart of `X`. If `I` is principal at the center of `V` on each chart of `X` that `V` contains, then the pullback of `I` is principal at the center of `V` on `D`. -/
theorem isPrincipalAtCenter_pullbackIdeal {X : Set (Subalgebra k K)}
    {I : Subalgebra k K → Finset K} {V : ValuationSubring K} {D : Subalgebra k K}
    (hD : ∃ C ∈ X, C ≤ D) (hDV : ∀ d : D, (d : K) ∈ V)
    (hprin : ∀ C ∈ X, (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C (I C)) :
    IsPrincipalAtCenter V D (pullbackIdeal X I D) := by
  obtain ⟨C, hC, hCD, heq⟩ := exists_pullbackIdeal_eq I hD
  rw [heq]
  exact IsPrincipalAtCenter.mono (hprin C hC fun c => hDV ⟨c, hCD c.2⟩) hCD

/-- The blowup of `W` along the pullback of `I` dominates the blowup of `X` along `I`. The chart `D ⊔ k[h/g : h ∈ I C]` contains the chart `C ⊔ k[h/g : h ∈ I C]`, for the chosen chart `C ≤ D` of `X`. -/
theorem modelDominates_blowupModel_pullbackIdeal (X W : Set (Subalgebra k K))
    (I : Subalgebra k K → Finset K) :
    ModelDominates (blowupModel W (pullbackIdeal X I)) (blowupModel X I) := by
  rintro _ ⟨D, -, g, hg, hg0, rfl⟩ V -
  by_cases h : ∃ C ∈ X, C ≤ D
  · obtain ⟨C, hC, hCD, heq⟩ := exists_pullbackIdeal_eq I h
    rw [heq] at hg ⊢
    refine ⟨C ⊔ projectiveChart k (I C) g, ⟨C, hC, g, hg, hg0, rfl⟩, ?_⟩
    exact fun x hx => Monomialization.subset_centerLocalRing V _ (sup_le_sup_right hCD _ hx)
  · classical
    rw [pullbackIdeal, dite_eq_right h] at hg
    exact absurd hg (Finset.notMem_empty g)

end Pullback

/-! ### Joins and dominations -/

section Join

/-- If `W` quasi-dominates `X`, then the join of `W` and `X` has its local rings in `W`. So the join is the open submodel of `W` where the rational map `W ⇢ X` is defined. At a chart `D ⊔ A` of the join, the chart `A` of `X` is in the local ring of `D`, so `D ⊔ A` and `D` have the same local ring. -/
theorem hasLocalRingsIn_join_of_quasiDominates {W X : Set (Subalgebra k K)}
    (h : QuasiDominates W X) : HasLocalRingsIn (join W X) W := by
  rintro _ ⟨D, hD, A, hA, rfl⟩ V hV
  have hDV : ∀ d : D, (d : K) ∈ V := fun d => hV ⟨d, le_sup_left (a := D) (b := A) d.2⟩
  have hAV : ∀ a : A, (a : K) ∈ V := fun a => hV ⟨a, le_sup_right (a := D) (b := A) a.2⟩
  refine ⟨D, hD, hDV, ?_⟩
  exact (centerLocalRing_subset_of_subset (sup_subset_centerLocalRing
    (Monomialization.subset_centerLocalRing V D) (h V A hA D hD hAV hDV))).antisymm
    (centerLocalRing_mono V le_sup_left)

/-- If `W` dominates `X`, then `W` has its local rings in the join of `W` and `X`. At a chart `D` of `W`, the domination gives a chart `A` of `X` in the local ring of `D`, so `D ⊔ A` and `D` have the same local ring. -/
theorem hasLocalRingsIn_join_left_of_modelDominates {W X : Set (Subalgebra k K)}
    (h : ModelDominates W X) : HasLocalRingsIn W (join W X) := by
  intro D hD V hDV
  obtain ⟨A, hA, hAD⟩ := h D hD V hDV
  refine ⟨D ⊔ A, sup_mem_join hD hA,
    sup_subset_valuationSubring hDV fun a => centerLocalRing_subset_valuationSubring hDV (hAD a.2),
    ?_⟩
  exact (centerLocalRing_mono V le_sup_left).antisymm (centerLocalRing_subset_of_subset
    (sup_subset_centerLocalRing (Monomialization.subset_centerLocalRing V D) hAD))

/-- If `W` dominates the model `X`, then `W` and the join of `W` and `X` have the same local rings: each has its local rings in the other. -/
theorem hasLocalRingsIn_join_of_modelDominates {W X : Set (Subalgebra k K)} (hX : IsModel k X)
    (h : ModelDominates W X) :
    HasLocalRingsIn W (join W X) ∧ HasLocalRingsIn (join W X) W :=
  ⟨hasLocalRingsIn_join_left_of_modelDominates h,
    hasLocalRingsIn_join_of_quasiDominates (quasiDominates_of_modelDominates hX h)⟩

end Join

/-! ### Vojta, Lemma 1.4 -/

section Product

/-- **Vojta, Lemma 1.4.** The blowup of `X` along the product `C ↦ I C * J C` dominates the blowup of `X` along `I`. Let `V` contain the chart `C ⊔ k[x/g : x ∈ I C * J C]` of the first blowup. Take `f ∈ I C` and `f' ∈ J C` of minimal value. Then `g / (f f')` is a unit of the local ring of this chart, and `x / f = (x f' / g) / (f f' / g)` for each `x ∈ I C`. So the chart `C ⊔ k[x/f : x ∈ I C]` of the second blowup is in this local ring. The proof needs no condition on `X`, `I` or `J`. -/
theorem modelDominates_blowupModel_mul [DecidableEq K] (X : Set (Subalgebra k K))
    (I J : Subalgebra k K → Finset K) :
    ModelDominates (blowupModel X (fun C => I C * J C)) (blowupModel X I) := by
  rintro _ ⟨C, hC, g, hg, hg0, rfl⟩ V -
  dsimp only at hg ⊢
  obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨a, ha, ha0, hamin⟩ := exists_div_mem_of_finset V ⟨a₀, ha₀, left_ne_zero_of_mul hg0⟩
  obtain ⟨b, hb, hb0, hbmin⟩ := exists_div_mem_of_finset V ⟨b₀, hb₀, right_ne_zero_of_mul hg0⟩
  have hD : ∀ x ∈ I C * J C, x / (a₀ * b₀) ∈
      centerLocalRing V (C ⊔ projectiveChart k (I C * J C) (a₀ * b₀)) := fun x hx =>
    Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_right (div_mem_projectiveChart hx _))
  have hab : a * b ∈ I C * J C := Finset.mul_mem_mul ha hb
  have hinv : (a * b / (a₀ * b₀))⁻¹ ∈ V := by
    rw [inv_div, mul_div_mul_comm]
    exact mul_mem (hamin a₀ ha₀) (hbmin b₀ hb₀)
  refine ⟨C ⊔ projectiveChart k (I C) a, ⟨C, hC, a, ha, ha0, rfl⟩, ?_⟩
  refine sup_subset_centerLocalRing
    (fun x hx => Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_left hx)) ?_
  have hle : projectiveChart k (I C) a ≤
      centerLocalSubalgebra V (C ⊔ projectiveChart k (I C * J C) (a₀ * b₀)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h := div_mem_centerLocalRing (hD _ (Finset.mul_mem_mul hx hb)) (hD _ hab)
      (div_ne_zero (mul_ne_zero ha0 hb0) hg0) hinv
    rwa [div_div_div_cancel_right₀ hg0, mul_div_mul_right _ _ hb0] at h
  exact hle

/-- Vojta, Lemma 1.4, for the second factor. The blowup of `X` along the product `C ↦ I C * J C` dominates the blowup of `X` along `J`. -/
theorem modelDominates_blowupModel_mul_right [DecidableEq K] (X : Set (Subalgebra k K))
    (I J : Subalgebra k K → Finset K) :
    ModelDominates (blowupModel X (fun C => I C * J C)) (blowupModel X J) := by
  have heq : (fun C => I C * J C) = fun C => J C * I C := funext fun C => mul_comm _ _
  rw [heq]
  exact modelDominates_blowupModel_mul X J I

/-- Vojta, Lemma 1.4, for a finite product. The blowup of `X` along the product `C ↦ ∏ j ∈ s, I j C` dominates the blowup of `X` along `I i` for each `i ∈ s`. -/
theorem modelDominates_blowupModel_prod [DecidableEq K] (X : Set (Subalgebra k K)) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (I : ι → Subalgebra k K → Finset K) {i : ι} (hi : i ∈ s) :
    ModelDominates (blowupModel X (fun C => ∏ j ∈ s, I j C)) (blowupModel X (I i)) := by
  have heq : (fun C => ∏ j ∈ s, I j C) = fun C => I i C * ∏ j ∈ s.erase i, I j C :=
    funext fun C => (Finset.mul_prod_erase s (fun j => I j C) hi).symm
  rw [heq]
  exact modelDominates_blowupModel_mul X (I i) _

end Product

/-! ### Towers of blowups -/

section Tower

variable (U X : Set (Subalgebra k K)) in
/-- The model `X'` is a tower of blowups of `X` along ideal sheaves that are principal at the centers of the valuations with a center on `U`. Such blowups do not change `U` (`IsAdmissibleBlowup.hasLocalRingsIn`). Vojta calls a blowup along an ideal sheaf whose zero locus does not meet `U` a `U`-admissible blowup. -/
inductive IsAdmissibleBlowup : Set (Subalgebra k K) → Prop
  /-- The model `X` is a tower of length zero over itself. -/
  | refl : IsAdmissibleBlowup X
  /-- The blowup of a tower along an ideal sheaf that is principal at the centers of the valuations with a center on `U` is a tower. -/
  | step {X' : Set (Subalgebra k K)} {I : Subalgebra k K → Finset K}
      (h : IsAdmissibleBlowup X') (hI : IsIdealSheaf X' I)
      (hprin : ∀ V : ValuationSubring K, HasCenterOn V U → ∀ C ∈ X',
        (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C (I C)) :
      IsAdmissibleBlowup (blowupModel X' I)

namespace IsAdmissibleBlowup

variable {U X X' X'' : Set (Subalgebra k K)}

/-- A single blowup along an ideal sheaf that is principal at the centers of the valuations with a center on `U` is a tower. -/
theorem single {I : Subalgebra k K → Finset K} (hI : IsIdealSheaf X I)
    (hprin : ∀ V : ValuationSubring K, HasCenterOn V U → ∀ C ∈ X,
      (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C (I C)) :
    IsAdmissibleBlowup U X (blowupModel X I) :=
  refl.step hI hprin

/-- A tower of blowups of a model is a model. -/
theorem isModel (h : IsAdmissibleBlowup U X X') (hX : IsModel k X) : IsModel k X' := by
  induction h with
  | refl => exact hX
  | step _ hI _ ih => exact isModel_blowupModel ih hI

/-- A tower of blowups of `X` is proper and birational over `X`. -/
theorem isProperBirational (h : IsAdmissibleBlowup U X X') : IsProperBirational X' X := by
  induction h with
  | refl => exact ⟨modelDominates_refl X, fun _ hV => hV⟩
  | step _ hI _ ih => exact isProperBirational_trans (isProperBirational_blowupModel hI) ih

/-- A valuation has a center on a tower of blowups of `X` if and only if it has a center on `X`. -/
theorem hasCenterOn_iff (h : IsAdmissibleBlowup U X X') {V : ValuationSubring K} :
    HasCenterOn V X' ↔ HasCenterOn V X :=
  ⟨hasCenterOn_of_modelDominates h.isProperBirational.1, h.isProperBirational.2 V⟩

/-- A tower of blowups does not change `U`: if `U` has its local rings in `X`, then `U` has its local rings in the tower. -/
theorem hasLocalRingsIn (h : IsAdmissibleBlowup U X X') (hUX : HasLocalRingsIn U X) :
    HasLocalRingsIn U X' := by
  induction h with
  | refl => exact hUX
  | step _ _ hprin ih => exact hasLocalRingsIn_blowupModel ih hprin

/-- A tower over a tower is a tower. -/
theorem trans (h₁ : IsAdmissibleBlowup U X X') (h₂ : IsAdmissibleBlowup U X' X'') :
    IsAdmissibleBlowup U X X'' := by
  induction h₂ with
  | refl => exact h₁
  | step _ hI hprin ih => exact ih.step hI hprin

/-- A tower for `U` is a tower for each `U'` whose valuations with a center have a center on `U`. -/
theorem mono {U' : Set (Subalgebra k K)} (h : IsAdmissibleBlowup U X X')
    (hU : ∀ V : ValuationSubring K, HasCenterOn V U' → HasCenterOn V U) :
    IsAdmissibleBlowup U' X X' := by
  induction h with
  | refl => exact refl
  | step _ hI hprin ih => exact ih.step hI fun V hV => hprin V (hU V hV)

end IsAdmissibleBlowup

end Tower

end Singularity.T8Nagata
