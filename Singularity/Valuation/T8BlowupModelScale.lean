/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataBlowup

/-!
# A twist of the ideal does not change the blowup of a model

This file is a part of the Lean work on Target T8. It proves step B2 of the plan for the projective bridge `Singularity.T8KernelsQP.WeakPrincipalizationProjBridge` of box S5b of milestone S16 (#686).

Let `X` be a model of `K/k`, and let `I` and `I'` be two ideal sheaves on `X`, given by generators on each chart (`Singularity.T8Nagata.blowupModel`). Assume that `I'` is `I` up to a nonzero factor at each center. That is, for each chart `C` of `X` and each valuation `V ⊇ C`, there is `u ≠ 0` in `K` such that the ideal that `I' C` generates in the local ring of `C` at the center of `V` is `u` times the ideal that `I C` generates (`IsScaledAtCenters`). The factor can change with `C` and `V`. For schemes, this says that `I'` is the product of `I` with an invertible sheaf. Then the blowups of `X` along `I` and along `I'` have the same local rings. This is the model form of [Har77, Chapter II, Lemma 7.9]: the twist of an ideal by an invertible sheaf does not change its blowup. The last step of the proof of Lemma 12.7.6 of Volume 9 of the handbook uses this fact.

The proof is local. Let `V` contain the chart `D = C ⊔ k[h/g : h ∈ I C]` of the first blowup. Then `g` has the minimal value in `I C`. Take `g' ∈ I' C` of minimal value, and let `L` be the local ring of `D` at the center of `V`. For each `h'` in the ideal of `I'`, we have `h' = u x` with `x` in the ideal of `I`, so `h' / (u g) = x / g` is in `L`. In particular `g' / (u g)` is in `L`. Its inverse `u g / g'` is in `V`, because `u g` is in the ideal of `I'` and `g'` has the minimal value. So `g' / (u g)` is a unit of `L`, and `h' / g' = (h' / (u g)) / (g' / (u g))` is in `L`. Thus the chart `C ⊔ k[h'/g' : h' ∈ I' C]` of the second blowup is in `L`. The same argument with `I` and `I'` exchanged gives the other inclusion.

## Main definitions

* `IsScaledAtCenters X I I'`: the ideal sheaf `I'` is `I` up to a nonzero factor at each center on `X`.

## Main results

* `add_mem_spanAt`, `mul_mem_spanAt`, `sum_mul_mem_spanAt`, `spanAt_subset_of_forall_mem`: the set `spanAt V C S` is the ideal that `S` generates in the local ring of `C` at the center of `V`.
* `spanAt_eq_smul_iff`: a test for `spanAt V C S' = u • spanAt V C S` on the generators.
* `spanAt_image_mul`: the ideal of `u S` is `u` times the ideal of `S`.
* `projectiveChart_le_centerLocalSubalgebra`: the key step above.
* `centerLocalRing_sup_projectiveChart_eq`: the two charts at the center of `V` have the same local ring.
* `hasLocalRingsIn_blowupModel_of_isScaledAtCenters`, `hasLocalRingsIn_blowupModel_and`: each local ring of one blowup is a local ring of the other blowup.
* `centerLocalRing_blowupModel_eq_of_isScaledAtCenters`: on a model, the local rings of the two blowups at the center of each valuation are equal.
* `modelDominates_blowupModel_and`: the two blowups dominate each other.

## The statement of the plan

The plan states the hypothesis as "the two ideal sheaves have `spanAt` equal up to a nonzero factor at each center", and the conclusion as "their blowups have the same local rings". Here the hypothesis is asked only at the centers of the valuations that contain a chart. The conclusion is in three forms: `HasLocalRingsIn` in both directions, the equality of the local rings at each center, and `ModelDominates` in both directions. The statement needed no fix.

## References

* The handbook, Volume 9, Lemma 12.7.6.
* [Har77] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Math. 52, Springer, 1977, Chapter II, Lemma 7.9.
-/

open scoped Pointwise

universe u

namespace Singularity.T8BlowupModelScale

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Nagata

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The ideal at the center -/

section Span

variable {V : ValuationSubring K} {C : Subalgebra k K}

/-- The element `0` is in the ideal that `S` generates. -/
theorem zero_mem_spanAt (S : Finset K) : (0 : K) ∈ spanAt V C S :=
  ⟨fun _ => 0, fun _ _ => (centerLocalSubalgebra V C).zero_mem, by simp⟩

/-- The ideal that `S` generates is closed under addition. -/
theorem add_mem_spanAt {S : Finset K} {x y : K} (hx : x ∈ spanAt V C S)
    (hy : y ∈ spanAt V C S) : x + y ∈ spanAt V C S := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨c + d, fun s hs => (centerLocalSubalgebra V C).add_mem (hc s hs) (hd s hs), ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The ideal that `S` generates is closed under the multiplication by the elements of the local ring. -/
theorem mul_mem_spanAt {S : Finset K} {a x : K} (ha : a ∈ centerLocalRing V C)
    (hx : x ∈ spanAt V C S) : a * x ∈ spanAt V C S := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun s => a * c s, fun s hs => (centerLocalSubalgebra V C).mul_mem ha (hc s hs), ?_⟩
  rw [Finset.mul_sum]
  simp only [mul_assoc]

/-- Let each `f s` be in the ideal that `S'` generates, and let each `c s` be in the local ring. Then the sum of the `c s * f s` for `s ∈ S` is in this ideal. -/
theorem sum_mul_mem_spanAt {S S' : Finset K} {c f : K → K}
    (hc : ∀ s ∈ S, c s ∈ centerLocalRing V C) (hf : ∀ s ∈ S, f s ∈ spanAt V C S') :
    ∑ s ∈ S, c s * f s ∈ spanAt V C S' :=
  Finset.sum_induction _ (· ∈ spanAt V C S') (fun _ _ => add_mem_spanAt) (zero_mem_spanAt S')
    fun s hs => mul_mem_spanAt (hc s hs) (hf s hs)

/-- If each element of `S` is in the ideal that `S'` generates, then the ideal that `S` generates is in the ideal that `S'` generates. -/
theorem spanAt_subset_of_forall_mem {S S' : Finset K} (h : ∀ s ∈ S, s ∈ spanAt V C S') :
    spanAt V C S ⊆ spanAt V C S' := by
  rintro _ ⟨c, hc, rfl⟩
  exact sum_mul_mem_spanAt (f := id) hc h

/-- **The test on the generators.** Let `u ≠ 0`. The ideal that `S'` generates is `u` times the ideal that `S` generates if and only if `s / u` is in the ideal of `S` for each `s ∈ S'`, and `u s` is in the ideal of `S'` for each `s ∈ S`. -/
theorem spanAt_eq_smul_iff {S S' : Finset K} {u : K} (hu : u ≠ 0) :
    spanAt V C S' = u • spanAt V C S ↔
      (∀ s ∈ S', u⁻¹ * s ∈ spanAt V C S) ∧ ∀ s ∈ S, u * s ∈ spanAt V C S' := by
  refine ⟨fun h => ⟨fun s hs => ?_, fun s hs => ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · have hmem := mem_spanAt_of_mem (V := V) (C := C) hs
    rw [h, Set.mem_smul_set_iff_inv_smul_mem₀ hu, smul_eq_mul] at hmem
    exact hmem
  · rw [h]
    exact Set.smul_mem_smul_set (mem_spanAt_of_mem hs)
  · ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hu, smul_eq_mul]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hsum : ∀ s ∈ S', u⁻¹ * (c s * s) = c s * (u⁻¹ * s) := fun _ _ => by ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hsum]
      exact sum_mul_mem_spanAt hc h₁
    · rintro ⟨c, hc, hx⟩
      have hx' : x = u * ∑ s ∈ S, c s * s := by rw [← hx, mul_inv_cancel_left₀ hu]
      have hsum : ∀ s ∈ S, u * (c s * s) = c s * (u * s) := fun _ _ => by ring
      rw [hx', Finset.mul_sum, Finset.sum_congr rfl hsum]
      exact sum_mul_mem_spanAt hc h₂

/-- The ideal that `u S` generates is `u` times the ideal that `S` generates, for `u ≠ 0`. -/
theorem spanAt_image_mul [DecidableEq K] (S : Finset K) {u : K} (hu : u ≠ 0) :
    spanAt V C (S.image (u * ·)) = u • spanAt V C S := by
  refine (spanAt_eq_smul_iff hu).mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [inv_mul_cancel_left₀ hu]
    exact mem_spanAt_of_mem ht
  · exact mem_spanAt_of_mem (Finset.mem_image_of_mem _ hs)

end Span

/-! ### Two ideal sheaves that agree up to a factor -/

section Scale

variable (X : Set (Subalgebra k K)) in
/-- The ideal sheaf `I'` on `X` is the ideal sheaf `I` up to a nonzero factor at each center. For each chart `C` of `X` and each valuation `V ⊇ C`, there is `u ≠ 0` in `K` such that the ideal that `I' C` generates in the local ring of `C` at the center of `V` is `u` times the ideal that `I C` generates. The factor `u` can change with `C` and `V`. For schemes, `I'` is the product of `I` with an invertible sheaf. -/
def IsScaledAtCenters (I I' : Subalgebra k K → Finset K) : Prop :=
  ∀ V : ValuationSubring K, ∀ C ∈ X, (∀ c : C, (c : K) ∈ V) →
    ∃ u : K, u ≠ 0 ∧ spanAt V C (I' C) = u • spanAt V C (I C)

/-- Each ideal sheaf is itself up to the factor `1`. -/
theorem IsScaledAtCenters.refl (X : Set (Subalgebra k K)) (I : Subalgebra k K → Finset K) :
    IsScaledAtCenters X I I :=
  fun _ _ _ _ => ⟨1, one_ne_zero, (one_smul K _).symm⟩

/-- If `I'` is `I` up to the factor `u`, then `I` is `I'` up to the factor `u⁻¹`. -/
theorem IsScaledAtCenters.symm {X : Set (Subalgebra k K)} {I I' : Subalgebra k K → Finset K}
    (h : IsScaledAtCenters X I I') : IsScaledAtCenters X I' I := by
  intro V C hC hCV
  obtain ⟨u, hu, hspan⟩ := h V C hC hCV
  refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
  rw [hspan, smul_smul, inv_mul_cancel₀ hu, one_smul]

/-- The factors multiply: if `I'` is `I` up to `u` and `I''` is `I'` up to `u'`, then `I''` is `I` up to `u' u`. -/
theorem IsScaledAtCenters.trans {X : Set (Subalgebra k K)}
    {I I' I'' : Subalgebra k K → Finset K} (h : IsScaledAtCenters X I I')
    (h' : IsScaledAtCenters X I' I'') : IsScaledAtCenters X I I'' := by
  intro V C hC hCV
  obtain ⟨u, hu, hspan⟩ := h V C hC hCV
  obtain ⟨u', hu', hspan'⟩ := h' V C hC hCV
  exact ⟨u' * u, mul_ne_zero hu' hu, by rw [hspan', hspan, smul_smul]⟩

/-- The ideal sheaf `C ↦ u C · I C` is `I` up to a factor, if each `u C` is not zero. -/
theorem isScaledAtCenters_image_mul [DecidableEq K] (X : Set (Subalgebra k K))
    (I : Subalgebra k K → Finset K) {u : Subalgebra k K → K} (hu : ∀ C ∈ X, u C ≠ 0) :
    IsScaledAtCenters X I fun C => (I C).image (u C * ·) :=
  fun _ C hC _ => ⟨u C, hu C hC, spanAt_image_mul (I C) (hu C hC)⟩

/-- **The key step.** Let `C ⊆ V`, let `g ∈ S` be nonzero, and let `g' ∈ S'` be nonzero of minimal value in `S'`. Let `u ≠ 0`, and let the ideal that `S'` generates at the center of `V` on `C` be `u` times the ideal that `S` generates. Then the chart `k[h/g' : h ∈ S']` is in the local ring of the chart `C ⊔ k[h/g : h ∈ S]` at the center of `V`. The file docstring gives the proof. -/
theorem projectiveChart_le_centerLocalSubalgebra {V : ValuationSubring K} {C : Subalgebra k K}
    (hCV : ∀ c : C, (c : K) ∈ V) {S S' : Finset K} {g g' u : K} (hg : g ∈ S) (hg0 : g ≠ 0)
    (hg' : g' ∈ S') (hg'0 : g' ≠ 0) (hmin' : ∀ h ∈ S', h / g' ∈ V) (hu : u ≠ 0)
    (hspan : spanAt V C S' = u • spanAt V C S) :
    projectiveChart k S' g' ≤ centerLocalSubalgebra V (C ⊔ projectiveChart k S g) := by
  have hug : u * g ≠ 0 := mul_ne_zero hu hg0
  have hO : ∀ s ∈ S, s / g ∈ centerLocalRing V (C ⊔ projectiveChart k S g) := fun s hs =>
    Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_right (div_mem_projectiveChart hs g))
  have hdiv : ∀ x ∈ spanAt V C S',
      x / (u * g) ∈ centerLocalRing V (C ⊔ projectiveChart k S g) := by
    intro x hx
    rw [hspan, Set.mem_smul_set] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [smul_eq_mul, mul_div_mul_left y g hu]
    exact div_mem_centerLocalRing_of_mem_spanAt le_sup_left hy hO
  have hD'V := (centerLocalRing_blowupModel (I := fun _ => S') hCV hmin').1
  have hugV : u * g / g' ∈ V := by
    have hmem : u * g ∈ spanAt V C S' := by
      rw [hspan]
      exact Set.smul_mem_smul_set (mem_spanAt_of_mem hg)
    exact centerLocalRing_subset_valuationSubring hD'V
      (div_mem_centerLocalRing_of_mem_spanAt le_sup_left hmem fun s hs =>
        Monomialization.subset_centerLocalRing V _
          (Algebra.mem_sup_right (div_mem_projectiveChart hs g')))
  refine Algebra.adjoin_le ?_
  rintro _ ⟨h, hh, rfl⟩
  have h3 := div_mem_centerLocalRing (hdiv h (mem_spanAt_of_mem hh))
    (hdiv g' (mem_spanAt_of_mem hg')) (div_ne_zero hg'0 hug) (by rwa [inv_div])
  rwa [div_div_div_cancel_right₀ hug] at h3

/-- **The local rings of the two charts.** Let `C ⊆ V`. Let `g ∈ S` and `g' ∈ S'` be nonzero elements of minimal value in `S` and in `S'`. If the ideal that `S'` generates at the center of `V` on `C` is `u` times the ideal that `S` generates, with `u ≠ 0`, then the charts `C ⊔ k[h/g : h ∈ S]` and `C ⊔ k[h/g' : h ∈ S']` have the same local ring at the center of `V`. -/
theorem centerLocalRing_sup_projectiveChart_eq {V : ValuationSubring K} {C : Subalgebra k K}
    (hCV : ∀ c : C, (c : K) ∈ V) {S S' : Finset K} {g g' u : K} (hg : g ∈ S) (hg0 : g ≠ 0)
    (hmin : ∀ h ∈ S, h / g ∈ V) (hg' : g' ∈ S') (hg'0 : g' ≠ 0)
    (hmin' : ∀ h ∈ S', h / g' ∈ V) (hu : u ≠ 0) (hspan : spanAt V C S' = u • spanAt V C S) :
    centerLocalRing V (C ⊔ projectiveChart k S g) =
      centerLocalRing V (C ⊔ projectiveChart k S' g') := by
  have hspan' : spanAt V C S = u⁻¹ • spanAt V C S' := by
    rw [hspan, smul_smul, inv_mul_cancel₀ hu, one_smul]
  have key : ∀ {S S' : Finset K} {g g' u : K}, g ∈ S → g ≠ 0 → g' ∈ S' → g' ≠ 0 →
      (∀ h ∈ S', h / g' ∈ V) → u ≠ 0 → spanAt V C S' = u • spanAt V C S →
      centerLocalRing V (C ⊔ projectiveChart k S' g') ⊆
        centerLocalRing V (C ⊔ projectiveChart k S g) := by
    intro S S' g g' u hg hg0 hg' hg'0 hmin' hu hspan
    refine centerLocalRing_subset_of_subset (sup_subset_centerLocalRing ?_ ?_)
    · exact fun x hx => Monomialization.subset_centerLocalRing V _ (Algebra.mem_sup_left hx)
    · exact projectiveChart_le_centerLocalSubalgebra hCV hg hg0 hg' hg'0 hmin' hu hspan
  exact (key hg' hg'0 hg hg0 hmin (inv_ne_zero hu) hspan').antisymm
    (key hg hg0 hg' hg'0 hmin' hu hspan)

/-- **Step B2.** Let `I'` be `I` up to a nonzero factor at each center on `X`, and let `I' C` have a nonzero element for each chart `C` of `X`. Then each local ring of the blowup of `X` along `I` is a local ring of the blowup along `I'`. Let `V` contain the chart `C ⊔ k[h/g : h ∈ I C]`. Then `g` has the minimal value in `I C`. Take `g' ∈ I' C` of minimal value. Then `V` contains the chart `C ⊔ k[h/g' : h ∈ I' C]`, and the two charts have the same local ring at the center of `V`. -/
theorem hasLocalRingsIn_blowupModel_of_isScaledAtCenters {X : Set (Subalgebra k K)}
    {I I' : Subalgebra k K → Finset K} (hI' : ∀ C ∈ X, ∃ g ∈ I' C, g ≠ 0)
    (h : IsScaledAtCenters X I I') : HasLocalRingsIn (blowupModel X I) (blowupModel X I') := by
  rintro _ ⟨C, hC, g, hg, hg0, rfl⟩ V hDV
  have hCV : ∀ c : C, (c : K) ∈ V := fun c => hDV ⟨c, Algebra.mem_sup_left c.2⟩
  have hmin : ∀ x ∈ I C, x / g ∈ V := fun x hx =>
    hDV ⟨x / g, Algebra.mem_sup_right (div_mem_projectiveChart hx g)⟩
  obtain ⟨g', hg', hg'0, hmin'⟩ := exists_div_mem_of_finset V (hI' C hC)
  obtain ⟨u, hu, hspan⟩ := h V C hC hCV
  exact ⟨_, ⟨C, hC, g', hg', hg'0, rfl⟩, (centerLocalRing_blowupModel hCV hmin').1,
    centerLocalRing_sup_projectiveChart_eq hCV hg hg0 hmin hg' hg'0 hmin' hu hspan⟩

/-- **Step B2, both directions.** Let `I` and `I'` have a nonzero element on each chart of `X`, and let `I'` be `I` up to a nonzero factor at each center. Then the blowups of `X` along `I` and along `I'` have the same local rings: each local ring of one blowup is a local ring of the other. -/
theorem hasLocalRingsIn_blowupModel_and {X : Set (Subalgebra k K)}
    {I I' : Subalgebra k K → Finset K} (hI : ∀ C ∈ X, ∃ g ∈ I C, g ≠ 0)
    (hI' : ∀ C ∈ X, ∃ g ∈ I' C, g ≠ 0) (h : IsScaledAtCenters X I I') :
    HasLocalRingsIn (blowupModel X I) (blowupModel X I') ∧
      HasLocalRingsIn (blowupModel X I') (blowupModel X I) :=
  ⟨hasLocalRingsIn_blowupModel_of_isScaledAtCenters hI' h,
    hasLocalRingsIn_blowupModel_of_isScaledAtCenters hI h.symm⟩

/-- **Step B2, the form with the local rings.** Let `X` be a model, let `I` and `I'` be ideal sheaves on `X`, and let `I'` be `I` up to a nonzero factor at each center. Let `V` contain a chart `D` of the blowup along `I` and a chart `D'` of the blowup along `I'`. Then `D` and `D'` have the same local ring at the center of `V`. The blowup along `I'` is a model, so its charts that `V` contains have the same local ring. -/
theorem centerLocalRing_blowupModel_eq_of_isScaledAtCenters {X : Set (Subalgebra k K)}
    (hX : IsModel k X) {I I' : Subalgebra k K → Finset K} (hI' : IsIdealSheaf X I')
    (h : IsScaledAtCenters X I I') {V : ValuationSubring K} {D D' : Subalgebra k K}
    (hD : D ∈ blowupModel X I) (hD' : D' ∈ blowupModel X I') (hDV : ∀ d : D, (d : K) ∈ V)
    (hD'V : ∀ d : D', (d : K) ∈ V) : centerLocalRing V D = centerLocalRing V D' := by
  obtain ⟨E, hE, hEV, hDE⟩ :=
    hasLocalRingsIn_blowupModel_of_isScaledAtCenters hI'.1 h D hD V hDV
  rw [hDE]
  exact centerLocalRing_eq_of_isModel (isModel_blowupModel hX hI') hE hD' hEV hD'V

/-- If each local ring of `Y` is a local ring of `W`, then `Y` dominates `W`. -/
theorem modelDominates_of_localRings {Y W : Set (Subalgebra k K)}
    (h : HasLocalRingsIn Y W) : ModelDominates Y W := by
  intro D hD V hDV
  obtain ⟨C, hC, -, heq⟩ := h D hD V hDV
  refine ⟨C, hC, fun c hc => ?_⟩
  rw [heq]
  exact Monomialization.subset_centerLocalRing V C hc

/-- **Step B2, the form with domination.** Under the hypotheses of `hasLocalRingsIn_blowupModel_and`, the two blowups dominate each other: they are the same model up to the identity of `K`. -/
theorem modelDominates_blowupModel_and {X : Set (Subalgebra k K)}
    {I I' : Subalgebra k K → Finset K} (hI : ∀ C ∈ X, ∃ g ∈ I C, g ≠ 0)
    (hI' : ∀ C ∈ X, ∃ g ∈ I' C, g ≠ 0) (h : IsScaledAtCenters X I I') :
    ModelDominates (blowupModel X I) (blowupModel X I') ∧
      ModelDominates (blowupModel X I') (blowupModel X I) :=
  ⟨modelDominates_of_localRings (hasLocalRingsIn_blowupModel_and hI hI' h).1,
    modelDominates_of_localRings (hasLocalRingsIn_blowupModel_and hI hI' h).2⟩

end Scale

end Singularity.T8BlowupModelScale
