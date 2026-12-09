/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Completion
import Singularity.Valuation.T8CompactnessIdeal

/-!
# Ideal sheaves on a model and their blowups

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It gives the blowup of an ideal in the language of models. File L2 of the plan of box E9n.

Let `X` be a model of `K/k`. An ideal sheaf on `X` is given chart by chart: for each chart `C` of `X`, a finite set `I C` of elements of `K`. The elements can be fractions, so the ideal sheaf can be fractional. The sets must agree at the local rings: if a valuation `V` contains two charts `C` and `C'`, then each element of `I C` is a combination of the elements of `I C'` with coefficients in the local ring of `C'` at the center of `V` (`IsIdealSheaf`).

The blowup of `X` along `I` has the charts `C ⊔ k[h/g : h ∈ I C]` for `C` a chart of `X` and `g ∈ I C` with `g ≠ 0` (`blowupModel`). If `I` is constant with value `R`, then this is the model `extendModel X R` of `Singularity.T8Compactness`.

## Main results

* `isModel_blowupModel`: the blowup of a model along an ideal sheaf is a model. The proof of separatedness is the only real step. Let `V` contain the charts for `(C, g)` and `(C', g')`. Then `g'/g ∈ V`, because `g'` is a combination of the elements of `I C`. Thus `g/g'` is a unit of the local ring of the chart for `(C', g')`, and `h/g = (h/g')/(g/g')` for each `h ∈ I C`.
* `isProperBirational_blowupModel`: the blowup is proper and birational over `X`. Take `g ∈ I C` with the largest value.
* `centerLocalRing_blowupModel`, `centerLocalRing_blowupModel_eq_of_min`: the local ring of the blowup at the center of `V`, for a generator `g` of minimal value. It does not depend on the choice of `g`.
* `hasLocalRingsIn_blowupModel`: if the ideal sheaf is principal at the centers of the valuations with a center on a submodel `U`, then the local rings of `U` are local rings of the blowup. The blowup does not change `U`.
* `modelDominates_blowupModel_projModel`: Vojta, Lemma 2.3. The blowup of `X` along a finite set `S` dominates the projective closure `projModel k S`. With `S = insert 1 T`, the ideal is principal on a submodel `U` on which the elements of `T` are regular. Thus the blowup does not change `U`, and the map from `U` to `Spec k[T]` extends to the blowup. The three cases of Vojta are not necessary in this language.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Lemma 2.3 and Section 1.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
-/

open IsLocalRing

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Two facts on the local ring at the center -/

section LocalRing

/-- Let `a` and `s` be in the local ring of `B` at the center of `V`, with `s ≠ 0` and `s⁻¹ ∈ V`. Then `a / s` is in this local ring: `s` is a unit of the local ring. -/
theorem div_mem_centerLocalRing {V : ValuationSubring K} {B : Subalgebra k K} {a s : K}
    (ha : a ∈ centerLocalRing V B) (hs : s ∈ centerLocalRing V B) (hs0 : s ≠ 0)
    (hsV : s⁻¹ ∈ V) : a / s ∈ centerLocalRing V B := by
  obtain ⟨a₁, ha₁, t₁, ht₁, ht₁0, ht₁V, rfl⟩ := ha
  obtain ⟨a₂, ha₂, t₂, ht₂, ht₂0, ht₂V, rfl⟩ := hs
  have ha₂0 : a₂ ≠ 0 := by
    rintro rfl
    exact hs0 (zero_div _)
  refine ⟨a₁ * t₂, B.mul_mem ha₁ ht₂, t₁ * a₂, B.mul_mem ht₁ ha₂, mul_ne_zero ht₁0 ha₂0, ?_,
    div_div_div_eq _ _ _ _⟩
  have h : a₂⁻¹ = (a₂ / t₂)⁻¹ * t₂⁻¹ := by
    rw [inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ ht₂0, one_div]
  rw [mul_inv, h]
  exact mul_mem ht₁V (mul_mem hsV ht₂V)

/-- Let `S` be a finite set of `K` with an element that is not zero. For each valuation `V`, an element `g ∈ S` of the largest value is not zero, and `s / g ∈ V` for each `s ∈ S`. -/
theorem exists_div_mem_of_finset (V : ValuationSubring K) {S : Finset K}
    (hS : ∃ g ∈ S, g ≠ 0) : ∃ g ∈ S, g ≠ 0 ∧ ∀ s ∈ S, s / g ∈ V := by
  obtain ⟨g₀, hg₀, hg₀0⟩ := hS
  obtain ⟨g, hg, hmax⟩ := S.exists_max_image (fun x => V.valuation x) ⟨g₀, hg₀⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h : V.valuation g₀ ≤ V.valuation 0 := hmax g₀ hg₀
    rw [map_zero] at h
    exact hg₀0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hvg : 0 < V.valuation g := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg0)
  refine ⟨g, hg, hg0, fun s hs => ?_⟩
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hvg]
  exact hmax s hs

end LocalRing

/-! ### Ideal sheaves given chart by chart -/

section IdealSheaf

/-- The elements `∑ c_s s` of `K`, with `s ∈ S` and `c_s` in the local ring of `C` at the center of `V`. This is the ideal that `S` generates in this local ring, as a subset of `K`. -/
def spanAt (V : ValuationSubring K) (C : Subalgebra k K) (S : Finset K) : Set K :=
  {z | ∃ c : K → K, (∀ s ∈ S, c s ∈ centerLocalRing V C) ∧ z = ∑ s ∈ S, c s * s}

/-- Each element of `S` is in the ideal that `S` generates. -/
theorem mem_spanAt_of_mem {V : ValuationSubring K} {C : Subalgebra k K} {S : Finset K} {g : K}
    (hg : g ∈ S) : g ∈ spanAt V C S := by
  classical
  refine ⟨fun s => if s = g then 1 else 0, fun s _ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Monomialization.subset_centerLocalRing V C C.one_mem
    · exact Monomialization.subset_centerLocalRing V C C.zero_mem
  · simp [hg]

/-- Let `x` be in the ideal that `S` generates at the center of `V` on `C`, and let `C ≤ D`. If `s / g` is in the local ring of `D` at the center of `V` for each `s ∈ S`, then `x / g` is also in it. -/
theorem div_mem_centerLocalRing_of_mem_spanAt {V : ValuationSubring K} {C D : Subalgebra k K}
    (hCD : C ≤ D) {S : Finset K} {x g : K} (hx : x ∈ spanAt V C S)
    (hS : ∀ s ∈ S, s / g ∈ centerLocalRing V D) : x / g ∈ centerLocalRing V D := by
  obtain ⟨c, hc, rfl⟩ := hx
  rw [Finset.sum_div]
  have h : ∑ s ∈ S, c s * s / g ∈ centerLocalSubalgebra V D := by
    refine Subalgebra.sum_mem _ fun s hs => ?_
    rw [mul_div_assoc]
    exact Subalgebra.mul_mem _ (centerLocalRing_mono V hCD (hc s hs)) (hS s hs)
  exact h

variable (X : Set (Subalgebra k K)) in
/-- The function `I` is an ideal sheaf on the model `X`, given by generators on each chart. For each chart `C` of `X`, the finite set `I C` has an element that is not zero. If a valuation `V` contains two charts `C` and `C'`, then each element of `I C` is in the ideal that `I C'` generates in the local ring of `C'` at the center of `V`. The elements of `I C` need not be in `C`, so the ideal sheaf can be fractional. -/
def IsIdealSheaf (I : Subalgebra k K → Finset K) : Prop :=
  (∀ C ∈ X, ∃ g ∈ I C, g ≠ 0) ∧
  ∀ V : ValuationSubring K, ∀ C ∈ X, ∀ C' ∈ X, (∀ c : C, (c : K) ∈ V) →
    (∀ c : C', (c : K) ∈ V) → ∀ g ∈ I C, g ∈ spanAt V C' (I C')

/-- A constant finite set with an element that is not zero is an ideal sheaf on each model. -/
theorem isIdealSheaf_const {X : Set (Subalgebra k K)} {R : Finset K} (hR : ∃ g ∈ R, g ≠ 0) :
    IsIdealSheaf X (fun _ => R) :=
  ⟨fun _ _ => hR, fun _ _ _ _ _ _ _ _ hg => mem_spanAt_of_mem hg⟩

end IdealSheaf

/-! ### The blowup -/

section Blowup

/-- The blowup of `X` along the ideal sheaf `I`: the charts `C ⊔ k[h/g : h ∈ I C]` for `C` a chart of `X` and `g ∈ I C` with `g ≠ 0`. -/
def blowupModel (X : Set (Subalgebra k K)) (I : Subalgebra k K → Finset K) :
    Set (Subalgebra k K) :=
  {D | ∃ C ∈ X, ∃ g ∈ I C, g ≠ 0 ∧ D = C ⊔ projectiveChart k (I C) g}

theorem mem_blowupModel {X : Set (Subalgebra k K)} {I : Subalgebra k K → Finset K}
    {D : Subalgebra k K} :
    D ∈ blowupModel X I ↔ ∃ C ∈ X, ∃ g ∈ I C, g ≠ 0 ∧ D = C ⊔ projectiveChart k (I C) g :=
  Iff.rfl

/-- Each chart of the blowup contains a chart of `X`. -/
theorem exists_le_of_mem_blowupModel {X : Set (Subalgebra k K)}
    {I : Subalgebra k K → Finset K} {D : Subalgebra k K} (hD : D ∈ blowupModel X I) :
    ∃ C ∈ X, C ≤ D := by
  obtain ⟨C, hC, -, -, -, rfl⟩ := hD
  exact ⟨C, hC, le_sup_left⟩

/-- The model `extendModel X R` is the blowup of `X` along the constant ideal sheaf `R`. -/
theorem extendModel_eq_blowupModel (X : Set (Subalgebra k K)) (R : Finset K) :
    extendModel X R = blowupModel X (fun _ => R) :=
  rfl

/-- On a chart `C ⊔ k[h/g : h ∈ I C]` of the blowup, the ideal that `I C` generates is principal at the center of each valuation, with the generator `g`. This is the exceptional divisor. -/
theorem isPrincipalAtCenter_sup_projectiveChart (V : ValuationSubring K) (C : Subalgebra k K)
    {S : Finset K} {g : K} (hg : g ∈ S) (hg0 : g ≠ 0) :
    IsPrincipalAtCenter V (C ⊔ projectiveChart k S g) S :=
  ⟨g, hg, hg0, fun _ hh =>
    Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_right (div_mem_projectiveChart hh g))⟩

/-- The blowup of a model along an ideal sheaf is a model. Let `V` contain the charts for `(C, g)` and `(C', g')`. Then `g'/g ∈ V`, because `g'` is a combination of the elements `h` of `I C` with coefficients in `V`, and `h/g ∈ V`. Thus `g/g'` is a unit of the local ring of the chart for `(C', g')`. Each `h ∈ I C` is a combination of the elements of `I C'`, so `h/g'` is in this local ring, and `h/g = (h/g')/(g/g')`. -/
theorem isModel_blowupModel {X : Set (Subalgebra k K)} {I : Subalgebra k K → Finset K}
    (hX : IsModel k X) (hI : IsIdealSheaf X I) : IsModel k (blowupModel X I) := by
  obtain ⟨C₀, hC₀⟩ := hX.1
  obtain ⟨g₀, hg₀, hg₀0⟩ := hI.1 C₀ hC₀
  refine ⟨⟨_, C₀, hC₀, g₀, hg₀, hg₀0, rfl⟩, ?_, ?_, ?_⟩
  · have hsub : blowupModel X I ⊆
        ⋃ C ∈ X, (fun g => C ⊔ projectiveChart k (I C) g) '' (I C : Set K) := by
      rintro _ ⟨C, hC, g, hg, -, rfl⟩
      exact Set.mem_biUnion hC ⟨g, hg, rfl⟩
    exact (hX.2.1.biUnion fun C _ => (I C).finite_toSet.image _).subset hsub
  · classical
    rintro _ ⟨C, hC, g, -, -, rfl⟩
    refine isAffineModel_sup (hX.2.2.1 C hC) ?_
    rw [projectiveChart, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  · rintro _ ⟨C, hC, g, hg, hg0, rfl⟩ _ ⟨C', hC', g', hg', hg'0, rfl⟩ V hD hD'
    have hCV : ∀ c : C, (c : K) ∈ V := fun c => hD ⟨c, Algebra.mem_sup_left c.2⟩
    have hC'V : ∀ c : C', (c : K) ∈ V := fun c => hD' ⟨c, Algebra.mem_sup_left c.2⟩
    have hO : ∀ s ∈ I C, s / g ∈ centerLocalRing V (C ⊔ projectiveChart k (I C) g) :=
      fun s hs => Monomialization.subset_centerLocalRing V _
        (Algebra.mem_sup_right (div_mem_projectiveChart hs g))
    have hO' : ∀ s ∈ I C', s / g' ∈ centerLocalRing V (C' ⊔ projectiveChart k (I C') g') :=
      fun s hs => Monomialization.subset_centerLocalRing V _
        (Algebra.mem_sup_right (div_mem_projectiveChart hs g'))
    have hg'g : g' / g ∈ V := centerLocalRing_subset_valuationSubring hD
      (div_mem_centerLocalRing_of_mem_spanAt le_sup_left
        (hI.2 V C' hC' C hC hC'V hCV g' hg') hO)
    have hgg' : g / g' ∈ centerLocalRing V (C' ⊔ projectiveChart k (I C') g') :=
      div_mem_centerLocalRing_of_mem_spanAt le_sup_left (hI.2 V C hC C' hC' hCV hC'V g hg) hO'
    have hle : C ⊔ projectiveChart k (I C) g ≤
        centerLocalSubalgebra V (C' ⊔ projectiveChart k (I C') g') := by
      refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
      · exact centerLocalRing_mono V le_sup_left (hX.2.2.2 C hC C' hC' V hCV hC'V hx)
      · rintro _ ⟨x, hx, rfl⟩
        have hxg' : x / g' ∈ centerLocalRing V (C' ⊔ projectiveChart k (I C') g') :=
          div_mem_centerLocalRing_of_mem_spanAt le_sup_left
            (hI.2 V C hC C' hC' hCV hC'V x hx) hO'
        have h := div_mem_centerLocalRing hxg' hgg' (div_ne_zero hg0 hg'0) (by rwa [inv_div])
        rwa [div_div_div_cancel_right₀ hg'0] at h
    exact fun x hx => hle hx

/-- The blowup of `X` along an ideal sheaf is proper and birational over `X`. Each chart of the blowup contains a chart of `X`. For a valuation `V` that contains a chart `C` of `X`, take `g ∈ I C` with the largest value. Then `h/g ∈ V` for each `h ∈ I C`, so `V` contains the chart for `(C, g)`. -/
theorem isProperBirational_blowupModel {X : Set (Subalgebra k K)}
    {I : Subalgebra k K → Finset K} (hI : IsIdealSheaf X I) :
    IsProperBirational (blowupModel X I) X := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨C, hC, g, -, -, rfl⟩ V -
    exact ⟨C, hC, fun x hx => Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_left hx)⟩
  · rintro V ⟨C, hC, hCV⟩
    obtain ⟨g, hg, hg0, hmin⟩ := exists_div_mem_of_finset V (hI.1 C hC)
    let Vk : Subalgebra k K :=
      { V.toSubring with algebraMap_mem' := fun c => hCV (algebraMap k C c) }
    have hle : C ⊔ projectiveChart k (I C) g ≤ Vk := by
      refine sup_le (fun x hx => hCV ⟨x, hx⟩) (Algebra.adjoin_le ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact hmin x hx
    exact ⟨_, ⟨C, hC, g, hg, hg0, rfl⟩, fun a => hle a.2⟩

/-- A valuation has a center on the blowup if and only if it has a center on `X`. -/
theorem hasCenterOn_blowupModel_iff {X : Set (Subalgebra k K)}
    {I : Subalgebra k K → Finset K} (hI : IsIdealSheaf X I) {V : ValuationSubring K} :
    HasCenterOn V (blowupModel X I) ↔ HasCenterOn V X := by
  refine ⟨fun ⟨D, hD, hDV⟩ => ?_, (isProperBirational_blowupModel hI).2 V⟩
  obtain ⟨C, hC, hCD⟩ := exists_le_of_mem_blowupModel hD
  exact ⟨C, hC, fun c => hDV ⟨c, hCD c.2⟩⟩

/-- The local ring of the blowup at the center of `V`. Let `V` contain the chart `C`, and let `g ∈ I C` be an element of minimal value, with `g ≠ 0`. Then `V` contains the chart `D = C ⊔ k[h/g : h ∈ I C]` of the blowup, the local ring of `C` at the center of `V` is contained in that of `D`, and `h/g` is in the local ring of `D` for each `h ∈ I C`. -/
theorem centerLocalRing_blowupModel {I : Subalgebra k K → Finset K} {V : ValuationSubring K}
    {C : Subalgebra k K} (hCV : ∀ c : C, (c : K) ∈ V) {g : K} (hmin : ∀ h ∈ I C, h / g ∈ V) :
    (∀ d : (C ⊔ projectiveChart k (I C) g : Subalgebra k K), (d : K) ∈ V) ∧
      centerLocalRing V C ⊆ centerLocalRing V (C ⊔ projectiveChart k (I C) g) ∧
      ∀ h ∈ I C, h / g ∈ centerLocalRing V (C ⊔ projectiveChart k (I C) g) := by
  refine ⟨?_, centerLocalRing_mono V le_sup_left, fun h hh =>
    Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_right (div_mem_projectiveChart hh g))⟩
  let Vk : Subalgebra k K :=
    { V.toSubring with algebraMap_mem' := fun c => hCV (algebraMap k C c) }
  have hle : C ⊔ projectiveChart k (I C) g ≤ Vk := by
    refine sup_le (fun x hx => hCV ⟨x, hx⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hmin x hx
  exact fun a => hle a.2

/-- The local ring of the blowup at the center of `V` does not depend on the choice of a generator of minimal value. Let `g, g' ∈ I C` be two elements of minimal value. Then `g'/g ∈ V`, and `h/g = (h/g')/(g/g')` for each `h ∈ I C`. -/
theorem centerLocalRing_blowupModel_eq_of_min {I : Subalgebra k K → Finset K}
    {V : ValuationSubring K} {C : Subalgebra k K} {g g' : K} (hg : g ∈ I C) (hg' : g' ∈ I C)
    (hg0 : g ≠ 0) (hg'0 : g' ≠ 0) (hmin : ∀ h ∈ I C, h / g ∈ V)
    (hmin' : ∀ h ∈ I C, h / g' ∈ V) :
    centerLocalRing V (C ⊔ projectiveChart k (I C) g) =
      centerLocalRing V (C ⊔ projectiveChart k (I C) g') := by
  have key : ∀ {g g' : K}, g ∈ I C → g ≠ 0 → g' ≠ 0 → (∀ h ∈ I C, h / g ∈ V) → g' ∈ I C →
      centerLocalRing V (C ⊔ projectiveChart k (I C) g) ⊆
        centerLocalRing V (C ⊔ projectiveChart k (I C) g') := by
    intro g g' hg hg0 hg'0 hmin hg'
    refine centerLocalRing_subset_of_subset (sup_subset_centerLocalRing ?_ ?_)
    · exact fun x hx => Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_left hx)
    · have hle : projectiveChart k (I C) g ≤
          centerLocalSubalgebra V (C ⊔ projectiveChart k (I C) g') := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨x, hx, rfl⟩
        have h : x / g' / (g / g') ∈ centerLocalRing V (C ⊔ projectiveChart k (I C) g') :=
          div_mem_centerLocalRing
            (Monomialization.subset_centerLocalRing V _
              (Algebra.mem_sup_right (div_mem_projectiveChart hx g')))
            (Monomialization.subset_centerLocalRing V _
              (Algebra.mem_sup_right (div_mem_projectiveChart hg g')))
            (div_ne_zero hg0 hg'0) (by rw [inv_div]; exact hmin g' hg')
        rwa [div_div_div_cancel_right₀ hg'0] at h
      exact hle
  exact (key hg hg0 hg'0 hmin hg').antisymm (key hg' hg'0 hg0 hmin' hg)

/-- Let `U` have its local rings in `X`. Assume that the ideal sheaf `I` is principal at the center of each valuation with a center on `U`. Then `U` has its local rings in the blowup of `X` along `I`: the blowup does not change `U`. Let `V` contain a chart `D` of `U`, and let `C ⊆ V` be a chart of `X` with the same local ring. If `f ∈ I C` generates the ideal at the center of `V`, then the chart `C ⊔ k[h/f : h ∈ I C]` is contained in the local ring of `C`, so it has the same local ring. -/
theorem hasLocalRingsIn_blowupModel {X U : Set (Subalgebra k K)}
    {I : Subalgebra k K → Finset K} (hUX : HasLocalRingsIn U X)
    (hprin : ∀ V : ValuationSubring K, HasCenterOn V U → ∀ C ∈ X,
      (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C (I C)) :
    HasLocalRingsIn U (blowupModel X I) := by
  intro D hD V hDV
  obtain ⟨C, hC, hCV, hDC⟩ := hUX D hD V hDV
  obtain ⟨f, hf, hf0, hdiv⟩ := hprin V ⟨D, hD, hDV⟩ C hC hCV
  have hsub : ((C ⊔ projectiveChart k (I C) f : Subalgebra k K) : Set K) ⊆
      centerLocalRing V C := by
    refine sup_subset_centerLocalRing (Monomialization.subset_centerLocalRing V C) ?_
    have hle : projectiveChart k (I C) f ≤ centerLocalSubalgebra V C := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hdiv x hx
    exact hle
  refine ⟨_, ⟨C, hC, f, hf, hf0, rfl⟩, fun d => centerLocalRing_subset_valuationSubring hCV
    (hsub d.2), ?_⟩
  rw [hDC]
  exact (centerLocalRing_mono V le_sup_left).antisymm (centerLocalRing_subset_of_subset hsub)

/-- Vojta, Lemma 2.3. The blowup of `X` along a constant finite set `S` dominates the projective closure `projModel k S` of `Spec k[S]`: the chart `C ⊔ k[x/g : x ∈ S]` of the blowup contains the chart `k[x/g : x ∈ S]` of the projective closure. With `S = insert 1 T`, the ideal is principal at each center where the elements of `T` are regular, with the generator `1`. So `hasLocalRingsIn_blowupModel` shows that the blowup does not change the locus where the map to `Spec k[T]` is defined. -/
theorem modelDominates_blowupModel_projModel (X : Set (Subalgebra k K)) (S : Finset K) :
    ModelDominates (blowupModel X (fun _ => S)) (projModel k S) := by
  rintro _ ⟨C, -, g, hg, hg0, rfl⟩ V -
  exact ⟨_, ⟨g, hg, hg0, rfl⟩,
    fun x hx => Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_right hx)⟩

/-- The other half of Vojta, Lemma 2.3. Let the elements of `T` be in the local ring of `C` at the center of `V`. Then the ideal that `insert 1 T` generates is principal at this center, with the generator `1`. -/
theorem isPrincipalAtCenter_insert_one [DecidableEq K] {V : ValuationSubring K}
    {C : Subalgebra k K} {T : Finset K} (hT : ∀ x ∈ T, x ∈ centerLocalRing V C) :
    IsPrincipalAtCenter V C (insert 1 T) := by
  refine ⟨1, Finset.mem_insert_self 1 T, one_ne_zero, fun x hx => ?_⟩
  rw [div_one]
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Monomialization.subset_centerLocalRing V C C.one_mem
  · exact hT x hx

end Blowup

end Singularity.T8Nagata
