/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataBlowup
import Singularity.Valuation.T8FundamentalRoute

/-!
# Closures, zero loci and their complements in a model

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It gives the closed sets of a model and Vojta, Lemma 1.1. File L4 of the plan of box E9n.

A closed set of a model `X` is given in two ways.

* As the closure of a set of points. A point of `X` is the center of a valuation. The center of `V` is in the closure of the centers of the valuations `μ` with the property `P` if the center of `V` is a specialization of the center of such a `μ` (`IsInClosure`). For a finite set of points, this is the closure.
* As the zero locus of an ideal sheaf `I`. The center of `V` is in the zero locus if, on a chart `C ⊆ V`, each element of `I C` has value less than 1 (`IsInZeroLocus`). For an ideal sheaf, this does not depend on the chart (`isInZeroLocus_iff`).

## Main results

* `exists_idealOfClosure`: the closure of the centers of finitely many valuations `μ ≠ K` is the zero locus of an ideal sheaf `I` with `I C ⊆ C`. On a chart `C`, the ideal is the set of the elements of `C` that have value less than 1 at each `μ` that contains `C`. It is finitely generated, because `C` is noetherian. The ideals of two charts agree at the center of `V`: let `g` be in the ideal of `C`. Write `g = a/s` with `a` and `s` in `C'` and `s` a unit at `V`. For each `μ` that contains `C'` but not `C`, the center of `μ` on `C'` is not a generization of the center of `V`, so some `t ∈ C'` has value less than 1 at `μ` and is a unit at `V`. With the product `t` of these elements, `t a` is in the ideal of `C'`, and `g = (t a)/(t s)`.
* `exists_complementModel_zeroLocus`: the complement of the zero locus of an ideal sheaf `I` with `I C ⊆ C` is an open submodel. Its charts are the basic open sets `C[1/g]` for `g ∈ I C`.
* `isInClosure_of_modelDominates`: a domination `X' → X` maps the closure in `X'` into the closure in `X`.
* `exists_not_isInClosure_blowupModel_sup`: Vojta, Lemma 1.1. Let `I_1, ..., I_n` be ideal sheaves on `X`, and let `X'` be the blowup of `X` along the sum `J`. Each point of `X'` has a neighbourhood that does not meet the inverse image of `Z(I_i) \ Z(J)` for some `i`. Let `V` have a center on `X'`, and let `g` be an element of `J` of minimal value at `V`, with `g ∈ I_i`. Near the center of `V` on `X'`, each element of `J` is a multiple of `g`. So `I_i` and `J` have the same zero locus there.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Lemma 1.1 and Section 1.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
-/

open IsLocalRing

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Completion
  T8FundamentalRoute

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Facts on values -/

section Value

/-- If `x` has value less than 1 and `y ∈ V`, then `x y` has value less than 1. -/
theorem valuation_mul_lt_one_of_mem {V : ValuationSubring K} {x y : K}
    (hx : V.valuation x < 1) (hy : y ∈ V) : V.valuation (x * y) < 1 := by
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le hx ((V.valuation_le_one_iff y).mpr hy)

/-- An element of `V` with value not less than 1 is a unit of `V`. -/
theorem ne_zero_and_inv_mem_of_not_lt {V : ValuationSubring K} {x : K} (hx : x ∈ V)
    (h : ¬ V.valuation x < 1) : x ≠ 0 ∧ x⁻¹ ∈ V := by
  have h1 : V.valuation x = 1 := le_antisymm ((V.valuation_le_one_iff x).mpr hx) (not_lt.mp h)
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, map_zero] at h1
    exact zero_ne_one h1
  · rw [← V.valuation_le_one_iff, map_inv₀, h1, inv_one]

/-- A unit of `V` does not have value less than 1. -/
theorem not_lt_of_inv_mem {V : ValuationSubring K} {x : K} (hx0 : x ≠ 0) (hx : x⁻¹ ∈ V) :
    ¬ V.valuation x < 1 := by
  intro hlt
  have h := valuation_mul_lt_one_of_mem hlt hx
  rw [mul_inv_cancel₀ hx0, map_one] at h
  exact lt_irrefl _ h

/-- Let the factors of a product be in `V`. If one factor has value less than 1, then the product has value less than 1. -/
theorem valuation_prod_lt_one {V : ValuationSubring K} {ι : Type*} {s : Finset ι} {f : ι → K}
    {i : ι} (hi : i ∈ s) (hfi : V.valuation (f i) < 1) (hf : ∀ j ∈ s, f j ∈ V) :
    V.valuation (∏ j ∈ s, f j) < 1 := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  exact valuation_mul_lt_one_of_mem hfi (prod_mem fun j hj => hf j (Finset.mem_of_mem_erase hj))

/-- Let `V` contain `C`, and let each element of `S` have value less than 1. Then each element of the ideal that `S` generates at the center of `V` has value less than 1. -/
theorem valuation_lt_one_of_mem_spanAt {V : ValuationSubring K} {C : Subalgebra k K}
    (hCV : ∀ c : C, (c : K) ∈ V) {S : Finset K} (hS : ∀ s ∈ S, V.valuation s < 1) {z : K}
    (hz : z ∈ spanAt V C S) : V.valuation z < 1 := by
  obtain ⟨c, hc, rfl⟩ := hz
  refine Valuation.map_sum_lt _ one_ne_zero fun s hs => ?_
  rw [mul_comm]
  exact valuation_mul_lt_one_of_mem (hS s hs)
    (centerLocalRing_subset_valuationSubring hCV (hc s hs))

/-- The ideal that `S` generates grows with `S`. The same fact is `spanAt_mono_right` of file L3. -/
private theorem spanAt_mono_closed {V : ValuationSubring K} {C : Subalgebra k K}
    {S T : Finset K} (h : S ⊆ T) : spanAt V C S ⊆ spanAt V C T := by
  classical
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨fun x => if x ∈ S then c x else 0, fun x _ => ?_, ?_⟩
  · dsimp only
    split_ifs with hx
    · exact hc x hx
    · exact Monomialization.subset_centerLocalRing V C C.zero_mem
  · rw [← Finset.sum_subset h (f := fun x => (if x ∈ S then c x else 0) * x)
      fun x _ hx => by simp [hx]]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]

end Value

/-! ### Closures and zero loci -/

section Closure

/-- The center of `V` on the model `X` is in the closure of the centers of the valuations with the property `P`: it is a specialization of the center of some `μ` with `P μ`. -/
def IsInClosure (V : ValuationSubring K) (X : Set (Subalgebra k K))
    (P : ValuationSubring K → Prop) : Prop :=
  ∃ μ : ValuationSubring K, P μ ∧ CenterSpecializes V μ X

/-- The center of `V` on the model `X` is in the zero locus of the ideal sheaf `I`: on some chart `C ⊆ V` of `X`, each element of `I C` has value less than 1. -/
def IsInZeroLocus (V : ValuationSubring K) (X : Set (Subalgebra k K))
    (I : Subalgebra k K → Finset K) : Prop :=
  ∃ C ∈ X, (∀ c : C, (c : K) ∈ V) ∧ ∀ g ∈ I C, V.valuation g < 1

/-- For an ideal sheaf, the zero locus does not depend on the chart. If `V` contains the chart `C`, then the center of `V` is in the zero locus if and only if each element of `I C` has value less than 1. -/
theorem isInZeroLocus_iff {X : Set (Subalgebra k K)} {I : Subalgebra k K → Finset K}
    (hI : IsIdealSheaf X I) {V : ValuationSubring K} {C : Subalgebra k K} (hC : C ∈ X)
    (hCV : ∀ c : C, (c : K) ∈ V) : IsInZeroLocus V X I ↔ ∀ g ∈ I C, V.valuation g < 1 :=
  ⟨fun ⟨C', hC', hC'V, h⟩ g hg =>
    valuation_lt_one_of_mem_spanAt hC'V h (hI.2 V C hC C' hC' hCV hC'V g hg),
    fun h => ⟨C, hC, hCV, h⟩⟩

/-- Let `V` contain the chart `C` of the model `X`. The center of `V` is a specialization of the center of `μ` if and only if `μ` contains `C` and each element of `C` with value less than 1 at `μ` has value less than 1 at `V`. -/
theorem centerSpecializes_iff_valuation {X : Set (Subalgebra k K)} (hX : IsModel k X)
    {V μ : ValuationSubring K} {C : Subalgebra k K} (hC : C ∈ X) (hCV : ∀ c : C, (c : K) ∈ V) :
    CenterSpecializes V μ X ↔
      (∀ c : C, (c : K) ∈ μ) ∧ ∀ x ∈ C, μ.valuation x < 1 → V.valuation x < 1 := by
  constructor
  · rintro ⟨C₁, hC₁, C', -, hC₁V, hC'μ, hsub⟩
    have hsub' : centerLocalRing V C ⊆ centerLocalRing μ C' := by
      rw [centerLocalRing_eq_of_isModel hX hC hC₁ hCV hC₁V]
      exact hsub
    have hCμ : ∀ c : C, (c : K) ∈ μ := fun c =>
      centerLocalRing_subset_valuationSubring hC'μ
        (hsub' (Monomialization.subset_centerLocalRing V C c.2))
    refine ⟨hCμ, fun x hx hxμ => ?_⟩
    by_contra hxV
    obtain ⟨hx0, hxinv⟩ := ne_zero_and_inv_mem_of_not_lt (hCV ⟨x, hx⟩) hxV
    have h1 : x⁻¹ ∈ centerLocalRing V C := ⟨1, C.one_mem, x, hx, hx0, hxinv, (one_div x).symm⟩
    exact not_lt_of_inv_mem hx0 (centerLocalRing_subset_valuationSubring hC'μ (hsub' h1)) hxμ
  · rintro ⟨hCμ, htr⟩
    refine ⟨C, hC, C, hC, hCV, hCμ, ?_⟩
    rintro _ ⟨a, ha, s, hs, hs0, hsV, rfl⟩
    exact ⟨a, ha, s, hs, hs0, (ne_zero_and_inv_mem_of_not_lt (hCμ ⟨s, hs⟩)
      fun hlt => not_lt_of_inv_mem hs0 hsV (htr s hs hlt)).2, rfl⟩

/-- A domination `X' → X` maps the closure in `X'` into the closure in `X`. Let the center of `V` on `X'` be a specialization of the center of `μ`. Let `C₁ ⊆ V` be a chart of `X'`, and let `A` be a chart of `X` in the local ring of `C₁` at the center of `V`. Then `A` is contained in `V` and in `μ`. If `s ∈ A` is a unit at `V`, then `1/s` is in the local ring of `C₁` at the center of `V`, so it is in `μ`. -/
theorem isInClosure_of_modelDominates {X X' : Set (Subalgebra k K)}
    {P : ValuationSubring K → Prop} (h : ModelDominates X' X) {V : ValuationSubring K}
    (hV : IsInClosure V X' P) : IsInClosure V X P := by
  obtain ⟨μ, hPμ, C₁, hC₁, C', -, hC₁V, hC'μ, hsub⟩ := hV
  obtain ⟨A, hA, hAC₁⟩ := h C₁ hC₁ V hC₁V
  have hAV : ∀ a : A, (a : K) ∈ V := fun a =>
    centerLocalRing_subset_valuationSubring hC₁V (hAC₁ a.2)
  have hAμ : ∀ a : A, (a : K) ∈ μ := fun a =>
    centerLocalRing_subset_valuationSubring hC'μ (hsub (hAC₁ a.2))
  refine ⟨μ, hPμ, A, hA, A, hA, hAV, hAμ, ?_⟩
  rintro _ ⟨a, ha, s, hs, hs0, hsV, rfl⟩
  have hs1 : 1 / s ∈ centerLocalRing V C₁ :=
    div_mem_centerLocalRing (Monomialization.subset_centerLocalRing V C₁ C₁.one_mem) (hAC₁ hs) hs0 hsV
  have hsμ : s⁻¹ ∈ μ := by
    rw [← one_div]
    exact centerLocalRing_subset_valuationSubring hC'μ (hsub hs1)
  exact ⟨a, ha, s, hs, hs0, hsμ, rfl⟩

end Closure

/-! ### The ideal of a closure -/

section IdealOfClosure

/-- The ideal of the closure of the centers of the valuations of `Φ` on the chart `C`: the elements of `C` with value less than 1 at each `μ ∈ Φ` that contains `C`. -/
def closureIdeal (Φ : Finset (ValuationSubring K)) (C : Subalgebra k K) : Ideal C where
  carrier := {x | ∀ μ ∈ Φ, (∀ c : C, (c : K) ∈ μ) → μ.valuation (x : K) < 1}
  add_mem' {a b} ha hb μ hμ hCμ := by
    show μ.valuation ((a : K) + b) < 1
    exact Valuation.map_add_lt _ (ha μ hμ hCμ) (hb μ hμ hCμ)
  zero_mem' μ _ _ := by
    show μ.valuation (0 : K) < 1
    rw [map_zero]
    exact zero_lt_one
  smul_mem' c x hx μ hμ hCμ := by
    show μ.valuation ((c : K) * x) < 1
    rw [mul_comm]
    exact valuation_mul_lt_one_of_mem (hx μ hμ hCμ) (hCμ c)

theorem mem_closureIdeal {Φ : Finset (ValuationSubring K)} {C : Subalgebra k K} {x : C} :
    x ∈ closureIdeal Φ C ↔ ∀ μ ∈ Φ, (∀ c : C, (c : K) ∈ μ) → μ.valuation (x : K) < 1 :=
  Iff.rfl

/-- Let `S` be a finite set of `C` that generates the ideal `J`. Let `x ∈ J`, and let `u` be in the local ring of `C` at the center of `V`. Then `u x` is in the ideal that `S` generates at the center of `V`. -/
theorem mul_mem_spanAt_of_mem_span [DecidableEq K] {V : ValuationSubring K}
    {C : Subalgebra k K} {S : Finset C} {x : C} (hx : x ∈ Ideal.span (S : Set C)) {u : K}
    (hu : u ∈ centerLocalRing V C) : u * x ∈ spanAt V C (S.image Subtype.val) := by
  classical
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hx
  have hc : ∀ t : C, (fun z => if h : z ∈ C then u * (f ⟨z, h⟩ : K) else 0) (t : K) =
      u * (f t : K) := fun t => by simp
  refine ⟨fun z => if h : z ∈ C then u * (f ⟨z, h⟩ : K) else 0, fun z hz => ?_, ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    rw [hc t]
    exact (centerLocalSubalgebra V C).mul_mem hu (Monomialization.subset_centerLocalRing V C (f _).2)
  · rw [Finset.sum_image fun a _ b _ h => Subtype.ext h, ← hf,
      AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hc t, smul_eq_mul, Subalgebra.coe_mul, mul_assoc]

/-- Let `μ ≠ K` contain the chart `C`, and let `K` be the fraction field of `C`. Then some element of `C` that is not zero has value less than 1 at `μ`. Take `z ∉ μ` and write `z⁻¹ = a/b` with `a` and `b` in `C`. -/
theorem exists_ne_zero_valuation_lt_one {C : Subalgebra k K} (hC : IsFractionRing C K)
    {μ : ValuationSubring K} (hμ : μ ≠ ⊤) (hCμ : ∀ c : C, (c : K) ∈ μ) :
    ∃ a ∈ C, a ≠ 0 ∧ μ.valuation a < 1 := by
  obtain ⟨z, hz⟩ : ∃ z : K, z ∉ μ := by
    by_contra h
    exact hμ (eq_top_iff.mpr fun z _ => not_not.mp fun hz => h ⟨z, hz⟩)
  have hz0 : z ≠ 0 := fun h0 => hz (h0 ▸ μ.zero_mem)
  have hzinv : z⁻¹ ∈ μ := (μ.mem_or_inv_mem z).resolve_left hz
  have hzlt : μ.valuation z⁻¹ < 1 := by
    by_contra hn
    have h := (ne_zero_and_inv_mem_of_not_lt hzinv hn).2
    rw [inv_inv] at h
    exact hz h
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := C) z⁻¹
  have hb0 : (b : K) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hab' : (a : K) = z⁻¹ * b := by
    rw [← hab]
    exact (div_mul_cancel₀ _ hb0).symm
  refine ⟨a, a.2, ?_, ?_⟩
  · rw [hab']
    exact mul_ne_zero (inv_ne_zero hz0) hb0
  · rw [hab']
    exact valuation_mul_lt_one_of_mem hzlt (hCμ b)

/-- **The ideal of a closure.** Let `Φ` be a finite set of valuations that are not all of `K`. Then there is an ideal sheaf `I` on `X`, with `I C ⊆ C` for each chart `C`, whose zero locus is the closure of the centers of the valuations of `Φ`. The set `I C` generates the ideal `closureIdeal Φ C`, so its elements vanish exactly at the specializations of the centers on `C`. The proof of the agreement between two charts `C` and `C'` at `V` is in the docstring of the file. -/
theorem exists_idealOfClosure {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (Φ : Finset (ValuationSubring K)) (hΦ : ∀ μ ∈ Φ, μ ≠ ⊤) :
    ∃ I : Subalgebra k K → Finset K, IsIdealSheaf X I ∧ (∀ C ∈ X, (I C : Set K) ⊆ C) ∧
      ∀ V : ValuationSubring K, HasCenterOn V X →
        (IsInZeroLocus V X I ↔ ∃ μ ∈ Φ, CenterSpecializes V μ X) := by
  classical
  have hfg : ∀ C ∈ X, ∃ S : Finset C, Ideal.span (S : Set C) = closureIdeal Φ C := by
    intro C hC
    have : IsNoetherianRing C := isNoetherianRing_of_fg (hX.2.2.1 C hC).1
    exact (IsNoetherian.noetherian (closureIdeal Φ C) : (closureIdeal Φ C).FG)
  choose! S hS using hfg
  have hmemI : ∀ C ∈ X, ∀ g ∈ (S C).image Subtype.val,
      ∃ x : C, x ∈ closureIdeal Φ C ∧ (x : K) = g := by
    intro C hC g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨t, ?_, rfl⟩
    rw [← hS C hC]
    exact Ideal.subset_span ht
  have hspan : ∀ C ∈ X, ∀ V : ValuationSubring K, ∀ x : C, x ∈ closureIdeal Φ C →
      ∀ u ∈ centerLocalRing V C, u * x ∈ spanAt V C ((S C).image Subtype.val) := by
    intro C hC V x hx u hu
    rw [← hS C hC] at hx
    exact mul_mem_spanAt_of_mem_span hx hu
  refine ⟨fun C => (S C).image Subtype.val, ⟨fun C hC => ?_, ?_⟩, ?_, ?_⟩
  · -- A generator that is not zero: the product of elements that vanish at each `μ`.
    have hne : ∀ μ ∈ Φ, ∃ a ∈ C, a ≠ 0 ∧ ((∀ c : C, (c : K) ∈ μ) → μ.valuation a < 1) := by
      intro μ hμ
      by_cases hCμ : ∀ c : C, (c : K) ∈ μ
      · obtain ⟨a, ha, ha0, hlt⟩ :=
          exists_ne_zero_valuation_lt_one (hX.2.2.1 C hC).2 (hΦ μ hμ) hCμ
        exact ⟨a, ha, ha0, fun _ => hlt⟩
      · exact ⟨1, C.one_mem, one_ne_zero, fun h => absurd h hCμ⟩
    choose! a haC ha0 halt using hne
    have hpC : ∏ μ ∈ Φ, a μ ∈ C := prod_mem fun μ hμ => haC μ hμ
    have hp : (⟨_, hpC⟩ : C) ∈ closureIdeal Φ C := fun μ hμ hCμ =>
      valuation_prod_lt_one hμ (halt μ hμ hCμ) fun ν hν => hCμ ⟨a ν, haC ν hν⟩
    have hp0 : ∏ μ ∈ Φ, a μ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ hμ => ha0 μ hμ
    by_contra hall
    have hbot : closureIdeal Φ C = ⊥ := by
      rw [← hS C hC, Ideal.span_eq_bot]
      intro t ht
      by_contra ht0
      exact hall ⟨t, Finset.mem_image_of_mem _ ht, fun h => ht0 (Subtype.ext h)⟩
    rw [hbot, Ideal.mem_bot] at hp
    exact hp0 (congrArg Subtype.val hp)
  · -- The ideals of two charts agree at the center of `V`.
    intro V C hC C' hC' hCV hC'V g hg
    obtain ⟨x, hx, rfl⟩ := hmemI C hC g hg
    obtain ⟨a, ha, s, hs, hs0, hsV, hxa⟩ := hX.2.2.2 C hC C' hC' V hCV hC'V x.2
    have ht : ∀ μ ∈ Φ, ∃ t ∈ C', t ≠ 0 ∧ t⁻¹ ∈ V ∧
        ((∀ c : C', (c : K) ∈ μ) → ¬ (∀ c : C, (c : K) ∈ μ) → μ.valuation t < 1) := by
      intro μ _
      by_cases h : (∀ c : C', (c : K) ∈ μ) ∧ ¬ (∀ c : C, (c : K) ∈ μ)
      · by_contra hne
        refine h.2 fun c => ?_
        obtain ⟨b, hb, r, hr, hr0, hrV, hbr⟩ := hX.2.2.2 C hC C' hC' V hCV hC'V c.2
        have hr' : ¬ μ.valuation r < 1 := fun hlt => hne ⟨r, hr, hr0, hrV, fun _ _ => hlt⟩
        rw [hbr, div_eq_mul_inv]
        exact mul_mem (h.1 ⟨b, hb⟩) (ne_zero_and_inv_mem_of_not_lt (h.1 ⟨r, hr⟩) hr').2
      · refine ⟨1, C'.one_mem, one_ne_zero, ?_, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
        rw [inv_one]
        exact V.one_mem
    choose! t htC ht0 htV htμ using ht
    have hTC : ∏ μ ∈ Φ, t μ ∈ C' := prod_mem fun μ hμ => htC μ hμ
    have hT0 : ∏ μ ∈ Φ, t μ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ hμ => ht0 μ hμ
    have hTV : (∏ μ ∈ Φ, t μ)⁻¹ ∈ V := by
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun μ hμ => htV μ hμ
    have hmem : (⟨(∏ μ ∈ Φ, t μ) * a, C'.mul_mem hTC ha⟩ : C') ∈ closureIdeal Φ C' := by
      intro μ hμ hC'μ
      show μ.valuation ((∏ μ ∈ Φ, t μ) * a) < 1
      by_cases hCμ : ∀ c : C, (c : K) ∈ μ
      · have hga : a = (x : K) * s := by rw [hxa, div_mul_cancel₀ a hs0]
        rw [mul_comm, hga]
        exact valuation_mul_lt_one_of_mem
          (valuation_mul_lt_one_of_mem (hx μ hμ hCμ) (hC'μ ⟨s, hs⟩)) (hC'μ ⟨_, hTC⟩)
      · exact valuation_mul_lt_one_of_mem (valuation_prod_lt_one hμ (htμ μ hμ hC'μ hCμ)
          fun ν hν => hC'μ ⟨t ν, htC ν hν⟩) (hC'μ ⟨a, ha⟩)
    have hu : ((∏ μ ∈ Φ, t μ) * s)⁻¹ ∈ centerLocalRing V C' :=
      ⟨1, C'.one_mem, (∏ μ ∈ Φ, t μ) * s, C'.mul_mem hTC hs, mul_ne_zero hT0 hs0,
        by rw [mul_inv]; exact mul_mem hTV hsV, (one_div _).symm⟩
    have h := hspan C' hC' V _ hmem _ hu
    convert h using 1
    show (x : K) = ((∏ μ ∈ Φ, t μ) * s)⁻¹ * ((∏ μ ∈ Φ, t μ) * a)
    rw [hxa]
    field_simp
  · intro C _ g hg
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hg
    exact t.2
  · intro V hV
    constructor
    · rintro ⟨C, hC, hCV, hvan⟩
      by_contra hno
      have ht : ∀ μ ∈ Φ, ∃ t ∈ C, ¬ V.valuation t < 1 ∧
          ((∀ c : C, (c : K) ∈ μ) → μ.valuation t < 1) := by
        intro μ hμ
        by_cases hCμ : ∀ c : C, (c : K) ∈ μ
        · by_contra hne
          refine hno ⟨μ, hμ, (centerSpecializes_iff_valuation hX hC hCV).mpr
            ⟨hCμ, fun y hy hyμ => ?_⟩⟩
          by_contra hyV
          exact hne ⟨y, hy, hyV, fun _ => hyμ⟩
        · refine ⟨1, C.one_mem, ?_, fun h => absurd h hCμ⟩
          rw [map_one]
          exact lt_irrefl 1
      choose! t htC htV htμ using ht
      have hTC : ∏ μ ∈ Φ, t μ ∈ C := prod_mem fun μ hμ => htC μ hμ
      have hmem : (⟨_, hTC⟩ : C) ∈ closureIdeal Φ C := fun μ hμ hCμ =>
        valuation_prod_lt_one hμ (htμ μ hμ hCμ) fun ν hν => hCμ ⟨t ν, htC ν hν⟩
      have hle : closureIdeal Φ C ≤ valuationCenter V C hCV := by
        rw [← hS C hC, Ideal.span_le]
        intro y hy
        rw [SetLike.mem_coe, mem_valuationCenter_iff']
        exact hvan _ (Finset.mem_image_of_mem _ hy)
      have hlt : V.valuation (∏ μ ∈ Φ, t μ) < 1 := mem_valuationCenter_iff'.mp (hle hmem)
      have h1 : V.valuation (∏ μ ∈ Φ, t μ) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun μ hμ =>
          le_antisymm ((V.valuation_le_one_iff _).mpr (hCV ⟨t μ, htC μ hμ⟩)) (not_lt.mp (htV μ hμ))
      rw [h1] at hlt
      exact lt_irrefl _ hlt
    · rintro ⟨μ, hμ, hspec⟩
      obtain ⟨C, hC, hCV⟩ := hV
      obtain ⟨hCμ, htr⟩ := (centerSpecializes_iff_valuation hX hC hCV).mp hspec
      refine ⟨C, hC, hCV, fun g hg => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hmemI C hC g hg
      exact htr x x.2 (hx μ hμ hCμ)

end IdealOfClosure

/-! ### The complement of a zero locus -/

section Complement

/-- **The complement of a zero locus.** Let `I` be an ideal sheaf on `X` with `I C ⊆ C` for each chart `C`. Then the complement of the zero locus of `I` is an open submodel `X₀` of `X`. Its charts are the basic open sets `C[1/g]` for `C` a chart of `X` and `g ∈ I C` with `g ≠ 0`. A valuation contains `C[1/g]` if and only if it contains `C` and `g` is a unit of it. -/
theorem exists_complementModel_zeroLocus {X : Set (Subalgebra k K)}
    {I : Subalgebra k K → Finset K} (hX : IsModel k X) (hI : IsIdealSheaf X I)
    (hIC : ∀ C ∈ X, (I C : Set K) ⊆ C) :
    ∃ X₀ : Set (Subalgebra k K), IsModel k X₀ ∧ HasLocalRingsIn X₀ X ∧
      ∀ V : ValuationSubring K, HasCenterOn V X₀ ↔ HasCenterOn V X ∧ ¬ IsInZeroLocus V X I := by
  obtain ⟨X₀, hmem⟩ : ∃ X₀ : Set (Subalgebra k K), ∀ D, D ∈ X₀ ↔ ∃ C ∈ X, ∃ g ∈ I C,
      g ≠ 0 ∧ D = C ⊔ Algebra.adjoin k (({g⁻¹} : Finset K) : Set K) :=
    ⟨_, fun _ => Iff.rfl⟩
  have hloc : HasLocalRingsIn X₀ X := by
    intro D hD V hDV
    obtain ⟨C, hC, g, hg, hg0, rfl⟩ := (hmem D).mp hD
    have hI1 : ∀ y ∈ ({g⁻¹} : Finset K), y ≠ 0 ∧ y⁻¹ ∈ C := by
      intro y hy
      rw [Finset.mem_singleton.mp hy, inv_inv]
      exact ⟨inv_ne_zero hg0, hIC C hC hg⟩
    exact ⟨C, hC, fun c => hDV ⟨c, Algebra.mem_sup_left c.2⟩,
      centerLocalRing_eq_of_le le_sup_left fun x hx =>
        sup_adjoin_le_centerLocalSubalgebra hI1 hDV hx⟩
  have hcenter : ∀ V : ValuationSubring K,
      HasCenterOn V X₀ ↔ HasCenterOn V X ∧ ¬ IsInZeroLocus V X I := by
    intro V
    constructor
    · rintro ⟨D, hD, hDV⟩
      obtain ⟨C, hC, g, hg, hg0, rfl⟩ := (hmem D).mp hD
      have hCV : ∀ c : C, (c : K) ∈ V := fun c => hDV ⟨c, Algebra.mem_sup_left c.2⟩
      have hgV : g⁻¹ ∈ V :=
        hDV ⟨g⁻¹, Algebra.mem_sup_right (Algebra.subset_adjoin (by simp))⟩
      exact ⟨⟨C, hC, hCV⟩, fun hZ =>
        not_lt_of_inv_mem hg0 hgV ((isInZeroLocus_iff hI hC hCV).mp hZ g hg)⟩
    · rintro ⟨⟨C, hC, hCV⟩, hZ⟩
      obtain ⟨g, hg, hgV⟩ : ∃ g ∈ I C, ¬ V.valuation g < 1 := by
        by_contra h
        exact hZ ⟨C, hC, hCV, fun g hg => Classical.byContradiction fun hn => h ⟨g, hg, hn⟩⟩
      obtain ⟨hg0, hginv⟩ := ne_zero_and_inv_mem_of_not_lt (hCV ⟨g, hIC C hC hg⟩) hgV
      refine ⟨_, (hmem _).mpr ⟨C, hC, g, hg, hg0, rfl⟩, sup_subset_valuationSubring hCV
        (forall_mem_adjoin (fun c => hCV ⟨_, C.algebraMap_mem c⟩) fun y hy => ?_)⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
      rw [hy]
      exact hginv
  refine ⟨X₀, ⟨?_, ?_, ?_, ?_⟩, hloc, hcenter⟩
  · obtain ⟨C, hC⟩ := hX.1
    obtain ⟨g, hg, hg0⟩ := hI.1 C hC
    exact ⟨_, (hmem _).mpr ⟨C, hC, g, hg, hg0, rfl⟩⟩
  · have hsub : X₀ ⊆ ⋃ C ∈ X,
        (fun g => C ⊔ Algebra.adjoin k (({g⁻¹} : Finset K) : Set K)) '' (I C : Set K) := by
      intro D hD
      obtain ⟨C, hC, g, hg, -, rfl⟩ := (hmem D).mp hD
      exact Set.mem_biUnion hC ⟨g, hg, rfl⟩
    exact (hX.2.1.biUnion fun C _ => (I C).finite_toSet.image _).subset hsub
  · intro D hD
    obtain ⟨C, hC, g, -, -, rfl⟩ := (hmem D).mp hD
    exact isAffineModel_sup (hX.2.2.1 C hC) (Subalgebra.fg_adjoin_finset _)
  · intro D hD D' hD' V hDV hD'V
    obtain ⟨C, hC, hCV, hDC⟩ := hloc D hD V hDV
    obtain ⟨C', hC', hC'V, hD'C'⟩ := hloc D' hD' V hD'V
    calc (D : Set K) ⊆ centerLocalRing V D := Monomialization.subset_centerLocalRing V D
      _ = centerLocalRing V C := hDC
      _ = centerLocalRing V C' := centerLocalRing_eq_of_isModel hX hC hC' hCV hC'V
      _ = centerLocalRing V D' := hD'C'.symm

end Complement

/-! ### Vojta, Lemma 1.1 -/

section Sum

/-- The union of finitely many ideal sheaves, chart by chart, is an ideal sheaf. It is the sum of the ideal sheaves. The same fact is `isIdealSheaf_biUnion` of file L3. -/
private theorem isIdealSheaf_biUnion_closed [DecidableEq K] {X : Set (Subalgebra k K)}
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {I : ι → Subalgebra k K → Finset K}
    (hI : ∀ i ∈ s, IsIdealSheaf X (I i)) : IsIdealSheaf X (fun C => s.biUnion fun i => I i C) := by
  obtain ⟨i₀, hi₀⟩ := hs
  refine ⟨fun C hC => ?_, fun V C hC C' hC' hCV hC'V g hg => ?_⟩
  · obtain ⟨g, hg, hg0⟩ := (hI i₀ hi₀).1 C hC
    exact ⟨g, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hg⟩, hg0⟩
  · obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp hg
    exact spanAt_mono_closed (Finset.subset_biUnion_of_mem (fun i => I i C') hi)
      ((hI i hi).2 V C hC C' hC' hCV hC'V g hgi)

/-- **Vojta, Lemma 1.1.** Let `I_i` for `i ∈ s` be finitely many ideal sheaves on the model `X`, and let `X'` be the blowup of `X` along their sum `J`. For each valuation `V` with a center on `X`, there is an `i ∈ s` such that the center of `V` on `X'` is not in the closure of the centers of the valuations `μ` with the center on `X` in `Z(I_i) \ Z(J)`.

Let `C ⊆ V` be a chart of `X` and let `g ∈ J C` have minimal value at `V`, with `g ∈ I_i C`. Then `V` contains the chart `D = C ⊔ k[h/g : h ∈ J C]` of `X'`. Let the center of `V` on `X'` be a specialization of the center of `μ`. Then `μ` contains `D`. If the center of `μ` on `X` is in `Z(I_i)`, then `g` has value less than 1 at `μ`. Each `h ∈ J C` is `g · (h/g)` with `h/g ∈ μ`, so the center of `μ` is also in `Z(J)`. -/
theorem exists_not_isInClosure_blowupModel_sup [DecidableEq K] {X : Set (Subalgebra k K)}
    (hX : IsModel k X) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (I : ι → Subalgebra k K → Finset K) (hI : ∀ i ∈ s, IsIdealSheaf X (I i))
    {V : ValuationSubring K} (hV : HasCenterOn V X) :
    ∃ i ∈ s, ¬ IsInClosure V (blowupModel X (fun C => s.biUnion fun i => I i C))
      (fun μ => IsInZeroLocus μ X (I i) ∧
        ¬ IsInZeroLocus μ X (fun C => s.biUnion fun i => I i C)) := by
  have hJ : IsIdealSheaf X (fun C => s.biUnion fun i => I i C) := isIdealSheaf_biUnion_closed hs hI
  have hX' := isModel_blowupModel hX hJ
  obtain ⟨C, hC, hCV⟩ := hV
  obtain ⟨g, hg, hg0, hmin⟩ := exists_div_mem_of_finset V (hJ.1 C hC)
  obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp hg
  refine ⟨i, hi, ?_⟩
  rintro ⟨μ, ⟨⟨C₁, hC₁, hC₁μ, hvan⟩, hnot⟩, D₁, hD₁, D₂, -, hD₁V, hD₂μ, hsub⟩
  have hDV := (centerLocalRing_blowupModel (I := fun C => s.biUnion fun i => I i C) hCV hmin).1
  have hD : C ⊔ projectiveChart k (s.biUnion fun i => I i C) g ∈
      blowupModel X (fun C => s.biUnion fun i => I i C) := ⟨C, hC, g, hg, hg0, rfl⟩
  have hDμ : ∀ d : (C ⊔ projectiveChart k (s.biUnion fun i => I i C) g : Subalgebra k K),
      (d : K) ∈ μ := fun d =>
    centerLocalRing_subset_valuationSubring hD₂μ (hsub (hX'.2.2.2 _ hD D₁ hD₁ V hDV hD₁V d.2))
  have hCμ : ∀ c : C, (c : K) ∈ μ := fun c => hDμ ⟨c, Algebra.mem_sup_left c.2⟩
  have hgμ : μ.valuation g < 1 :=
    valuation_lt_one_of_mem_spanAt hC₁μ hvan ((hI i hi).2 μ C hC C₁ hC₁ hCμ hC₁μ g hgi)
  refine hnot ⟨C, hC, hCμ, fun h hh => ?_⟩
  have hhg : h / g ∈ μ := hDμ ⟨h / g, Algebra.mem_sup_right (div_mem_projectiveChart hh g)⟩
  have hlt := valuation_mul_lt_one_of_mem hgμ hhg
  rwa [mul_div_cancel₀ h hg0] at hlt

end Sum

end Singularity.T8Nagata
