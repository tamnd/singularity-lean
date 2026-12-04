/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataExtend

/-!
# Chow's lemma and the gluing of two compactifications

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It proves Corollary 2.5 (the lemma of Chow) and Proposition 2.8 (the gluing of two compactifications) of Vojta in the language of models. File L10 of the plan of box E9n.

Both results use the theorem of Deligne in the form of Vojta, Theorem 2.4, for an open immersion (file L9 of the plan): let `U` be an open submodel of the models `X` and `Y`. Then a tower of blowups `X'` of `X` that does not change `U` quasi-dominates `Y`. In this file, this statement is an explicit hypothesis `hD` of the theorems with the suffix `_of_deligne`.

* The lemma of Chow. Let `A` be a chart of a model `X`, with `A = k[s]`. The projective closure `projModel k (insert 1 s)` is a complete model that has `A` as a chart. The theorem of Deligne with `U = {A}` gives a tower of blowups of the projective closure that quasi-dominates `X`. The tower is complete, because a blowup is proper.
* The lift of a tower. Let `X₁'` quasi-dominate `X₂`, and let `X₂'` be a tower of blowups of `X₂`. Then a tower `X₁''` of blowups of `X₁'` has, at each valuation `V` with a center on `X₁''` and on `X₂'`, the local ring of the compositum `C ⊔ B` of the charts `C` of `X₁'` and `B` of `X₂'` (`exists_lift_admissible`). In the language of schemes, `X₁''` is the closure of the graph of `X₁' ⇢ X₂'`. The proof is an induction on the tower. At each step, pull the ideal sheaf back to the join of `X₁''` and the tower of `X₂`, which is an open submodel of `X₁''`. Then extend it to `X₁''` with Vojta, Lemma 1.2 (`exists_extension_idealSheaf_frac`), and blow up. The two blowups have the same local ring at `V`, because the two ideals are equal at the center of `V`.
* The gluing. Let `X` be an open submodel of the models `M₁` and `M₂`. The theorem of Deligne gives towers `X₁'` of `M₁` and `X₂'` of `M₂` with `X₁' ⇢ M₂` and `X₂' ⇢ M₁`. Lift the tower `X₂'` to `X₁'` and the tower `X₁'` to `X₂'`. The two lifts have the same local rings, those of the composita of the charts of `X₁'` and `X₂'`. Thus they quasi-dominate each other, and their union is a model (Vojta, Lemma 2.7). In Vojta, the third blowup of the proof of Proposition 2.8 is trivial. Here, this is the equality of the two compositum local rings.

## Main results

* `exists_lift_admissible`: the lift of a tower of blowups along a quasi-domination.
* `exists_complete_chart_quasiDominates_of_deligne`: Vojta, Corollary 2.5.
* `exists_glue_two_of_deligne`: Vojta, Proposition 2.8.
* `exists_glue_of_deligne`: Vojta, Proposition 2.8, for a finite family of models.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Theorem 2.4, Corollary 2.5, Lemma 2.7 and Proposition 2.8.
* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007), 205-257.
-/

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Local rings of the charts of blowups -/

section LocalRing

/-- Let the charts `E` and `E'` have the same local ring at the center of `V`. Then `E ⊔ P` and `E' ⊔ P` have the same local ring at the center of `V`, for each subalgebra `P`. -/
theorem centerLocalRing_sup_eq_of_centerLocalRing_eq {V : ValuationSubring K}
    {E E' : Subalgebra k K} (h : centerLocalRing V E = centerLocalRing V E')
    (P : Subalgebra k K) : centerLocalRing V (E ⊔ P) = centerLocalRing V (E' ⊔ P) := by
  have key : ∀ {E E' : Subalgebra k K}, centerLocalRing V E = centerLocalRing V E' →
      centerLocalRing V (E ⊔ P) ⊆ centerLocalRing V (E' ⊔ P) := by
    intro E E' h
    refine centerLocalRing_subset_of_subset (sup_subset_centerLocalRing ?_ ?_)
    · exact (Fidelity.centerLocalRing_subset V E).trans
        (h.subset.trans (centerLocalRing_mono V le_sup_left))
    · exact fun x hx => Fidelity.centerLocalRing_subset V _ (Algebra.mem_sup_right hx)
  exact (key h).antisymm (key h.symm)

/-- Let `S` and `T` generate the same ideal at the center of `V` on the chart `E`. Let `g ∈ S` and `f ∈ T` be not zero, and let `V` contain the charts `E ⊔ k[s/g : s ∈ S]` and `E ⊔ k[t/f : t ∈ T]`. Then these two charts have the same local ring at the center of `V`. Each `t ∈ T` is in the ideal of `S`, so `t/g` is in the local ring of the first chart. Also `g/f ∈ V`, because `g` is in the ideal of `T`. Thus `t/f = (t/g)/(f/g)` is in the local ring of the first chart. -/
theorem centerLocalRing_sup_projectiveChart_eq_of_spanAt_eq {V : ValuationSubring K}
    {E : Subalgebra k K} {S T : Finset K} (h : spanAt V E S = spanAt V E T) {g f : K}
    (hg : g ∈ S) (hf : f ∈ T) (hg0 : g ≠ 0) (hf0 : f ≠ 0)
    (hgV : ∀ d : (E ⊔ projectiveChart k S g : Subalgebra k K), (d : K) ∈ V)
    (hfV : ∀ d : (E ⊔ projectiveChart k T f : Subalgebra k K), (d : K) ∈ V) :
    centerLocalRing V (E ⊔ projectiveChart k S g) =
      centerLocalRing V (E ⊔ projectiveChart k T f) := by
  have key : ∀ {S T : Finset K} {g f : K}, spanAt V E S = spanAt V E T → g ∈ S → f ∈ T →
      g ≠ 0 → f ≠ 0 → (∀ d : (E ⊔ projectiveChart k S g : Subalgebra k K), (d : K) ∈ V) →
      (∀ d : (E ⊔ projectiveChart k T f : Subalgebra k K), (d : K) ∈ V) →
      centerLocalRing V (E ⊔ projectiveChart k T f) ⊆
        centerLocalRing V (E ⊔ projectiveChart k S g) := by
    intro S T g f h hg hf hg0 hf0 _ hfV
    have hOS : ∀ s ∈ S, s / g ∈ centerLocalRing V (E ⊔ projectiveChart k S g) := fun s hs =>
      Fidelity.centerLocalRing_subset V _ (Algebra.mem_sup_right (div_mem_projectiveChart hs g))
    have hOT : ∀ t ∈ T, t / f ∈ centerLocalRing V (E ⊔ projectiveChart k T f) := fun t ht =>
      Fidelity.centerLocalRing_subset V _ (Algebra.mem_sup_right (div_mem_projectiveChart ht f))
    have hdiv : ∀ t ∈ T, t / g ∈ centerLocalRing V (E ⊔ projectiveChart k S g) := by
      intro t ht
      refine div_mem_centerLocalRing_of_mem_spanAt le_sup_left ?_ hOS
      rw [h]
      exact mem_spanAt_of_mem ht
    have hgf : g / f ∈ V := by
      refine centerLocalRing_subset_valuationSubring hfV
        (div_mem_centerLocalRing_of_mem_spanAt le_sup_left ?_ hOT)
      rw [← h]
      exact mem_spanAt_of_mem hg
    refine centerLocalRing_subset_of_subset (sup_subset_centerLocalRing
      (fun x hx => Fidelity.centerLocalRing_subset V _ (Algebra.mem_sup_left hx)) ?_)
    have hle : projectiveChart k T f ≤ centerLocalSubalgebra V (E ⊔ projectiveChart k S g) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := div_mem_centerLocalRing (hdiv t ht) (hdiv f hf) (div_ne_zero hf0 hg0)
        (by rw [inv_div]; exact hgf)
      rwa [div_div_div_cancel_right₀ hg0] at h1
    exact hle
  exact (key h hg hf hg0 hf0 hgV hfV).antisymm (key h.symm hf hg hf0 hg0 hfV hgV)

end LocalRing

/-! ### The lift of a tower of blowups -/

section Lift

/-- One step of the lift of a tower. Let `X₁''` and `X₂'` be models, and let each valuation with a center on `X₁''` have a center on `X₁'`. Assume that `X₁''` has the local ring of `C ⊔ B` at each valuation that contains charts `C` of `X₁'` and `B` of `X₂'`. Let `I` be an ideal sheaf on `X₂'` that is principal at the centers on `U`, and let each valuation with a center on `U` have a center on `X₂'`. Then there is an ideal sheaf `J` on `X₁''` that is principal at the centers on `U`, such that the blowups of `X₁''` along `J` and of `X₂'` along `I` have the same property.

The model `X₁''` quasi-dominates `X₂'`, so the join `W` of `X₁''` and `X₂'` is an open submodel of `X₁''`. Pull `I` back to `W` and extend it to `X₁''` with Vojta, Lemma 1.2. At a valuation `V` that contains the charts `D` of `X₁''` and `B` of `X₂'`, the ideals of `J D` and of `I B` are equal at the center of `V`. So the blowups of `D` along `J D` and of `C ⊔ B` along `I B` have the same local ring there. -/
theorem exists_lift_step {X₁' X₁'' X₂' U : Set (Subalgebra k K)} (hX₁'' : IsModel k X₁'')
    (hX₂' : IsModel k X₂') (hdom : ∀ V : ValuationSubring K, HasCenterOn V X₁'' → HasCenterOn V X₁')
    (hUX₂' : ∀ V : ValuationSubring K, HasCenterOn V U → HasCenterOn V X₂')
    (hinv : ∀ V : ValuationSubring K, ∀ D ∈ X₁'', ∀ C ∈ X₁', ∀ B ∈ X₂',
      (∀ d : D, (d : K) ∈ V) → (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
        centerLocalRing V D = centerLocalRing V (C ⊔ B))
    {I : Subalgebra k K → Finset K} (hI : IsIdealSheaf X₂' I)
    (hprin : ∀ V : ValuationSubring K, HasCenterOn V U → ∀ C ∈ X₂',
      (∀ c : C, (c : K) ∈ V) → IsPrincipalAtCenter V C (I C)) :
    ∃ J : Subalgebra k K → Finset K, IsIdealSheaf X₁'' J ∧
      (∀ V : ValuationSubring K, HasCenterOn V U → ∀ D ∈ X₁'',
        (∀ d : D, (d : K) ∈ V) → IsPrincipalAtCenter V D (J D)) ∧
      ∀ V : ValuationSubring K, ∀ D ∈ blowupModel X₁'' J, ∀ C ∈ X₁', ∀ B ∈ blowupModel X₂' I,
        (∀ d : D, (d : K) ∈ V) → (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
          centerLocalRing V D = centerLocalRing V (C ⊔ B) := by
  -- The model `X₁''` quasi-dominates `X₂'`.
  have hq : QuasiDominates X₁'' X₂' := by
    intro V B hB D hD hBV hDV
    obtain ⟨C, hC, hCV⟩ := hdom V ⟨D, hD, hDV⟩
    rw [hinv V D hD C hC B hB hDV hCV hBV]
    exact fun x hx => Fidelity.centerLocalRing_subset V _ (Algebra.mem_sup_right hx)
  have hW : IsModel k (join X₁'' X₂') := isModel_join hX₁'' hX₂'
  have hWX : HasLocalRingsIn (join X₁'' X₂') X₁'' := hasLocalRingsIn_join_of_quasiDominates hq
  have hWB : ∀ E ∈ join X₁'' X₂', ∃ B ∈ X₂', B ≤ E := by
    rintro _ ⟨D, -, B, hB, rfl⟩
    exact ⟨B, hB, le_sup_right⟩
  obtain ⟨J, hJ, hJeq⟩ :=
    exists_extension_idealSheaf_frac hX₁'' hW hWX (isIdealSheaf_pullbackIdeal hI hWB)
  -- The local rings of `D` and `D ⊔ B` are equal.
  have hloc : ∀ V : ValuationSubring K, ∀ D ∈ X₁'', ∀ B ∈ X₂', (∀ d : D, (d : K) ∈ V) →
      (∀ b : B, (b : K) ∈ V) → centerLocalRing V D = centerLocalRing V (D ⊔ B) :=
    fun V D hD B hB hDV hBV => centerLocalRing_eq_of_hasLocalRingsIn hX₁'' hWX hD
      (sup_mem_join hD hB) hDV (sup_subset_valuationSubring hDV hBV)
  -- The ideals of `J D` and of `I B` are equal at the center of `V`.
  have hspan : ∀ V : ValuationSubring K, ∀ D ∈ X₁'', ∀ B ∈ X₂', (∀ d : D, (d : K) ∈ V) →
      (∀ b : B, (b : K) ∈ V) → spanAt V D (J D) = spanAt V D (I B) := by
    intro V D hD B hB hDV hBV
    have hDBV := sup_subset_valuationSubring hDV hBV
    rw [hJeq V D hD (D ⊔ B) (sup_mem_join hD hB) hDV hDBV,
      ← spanAt_congr (hloc V D hD B hB hDV hBV) (I B)]
    obtain ⟨h1, h2⟩ := spanAt_pullbackIdeal hI hB le_sup_right hDBV
    exact (spanAt_subset subset_rfl h2).antisymm (spanAt_subset subset_rfl h1)
  refine ⟨J, hJ, fun V hVU D hD hDV => ?_, ?_⟩
  · -- The ideal sheaf `J` is principal at the centers on `U`.
    obtain ⟨B, hB, hBV⟩ := hUX₂' V hVU
    have hDBV := sup_subset_valuationSubring hDV hBV
    exact isPrincipalAtCenter_of_spanAt_eq hDV (hloc V D hD B hB hDV hBV)
      (hJeq V D hD (D ⊔ B) (sup_mem_join hD hB) hDV hDBV)
      (isPrincipalAtCenter_pullbackIdeal ⟨B, hB, le_sup_right⟩ hDBV
        fun C hC hCV => hprin V hVU C hC hCV)
  · -- The blowups have the local rings of the composita.
    rintro V _ ⟨D, hD, g, hg, hg0, rfl⟩ C hC _ ⟨B, hB, f, hf, hf0, rfl⟩ hD'V hCV hB'V
    have hDV : ∀ d : D, (d : K) ∈ V := fun d => hD'V ⟨d, Algebra.mem_sup_left d.2⟩
    have hBV : ∀ b : B, (b : K) ∈ V := fun b => hB'V ⟨b, Algebra.mem_sup_left b.2⟩
    have hPV : ∀ p : projectiveChart k (I B) f, (p : K) ∈ V :=
      fun p => hB'V ⟨p, Algebra.mem_sup_right p.2⟩
    calc centerLocalRing V (D ⊔ projectiveChart k (J D) g)
        = centerLocalRing V (D ⊔ projectiveChart k (I B) f) :=
          centerLocalRing_sup_projectiveChart_eq_of_spanAt_eq
            (hspan V D hD B hB hDV hBV) hg hf hg0 hf0 hD'V (sup_subset_valuationSubring hDV hPV)
      _ = centerLocalRing V (C ⊔ B ⊔ projectiveChart k (I B) f) :=
          centerLocalRing_sup_eq_of_centerLocalRing_eq (hinv V D hD C hC B hB hDV hCV hBV) _
      _ = centerLocalRing V (C ⊔ (B ⊔ projectiveChart k (I B) f)) := by rw [sup_assoc]

/-- **The lift of a tower of blowups.** Let `X₁'` quasi-dominate the model `X₂`, and let `U` be an open submodel of `X₂`. Let `X₂'` be a tower of blowups of `X₂` that does not change `U`. Then there is a tower `X₁''` of blowups of `X₁'` that does not change `U`, with the local ring of `C ⊔ B` at each valuation `V` that contains a chart `D` of `X₁''`, a chart `C` of `X₁'` and a chart `B` of `X₂'`. In the language of schemes, `X₁''` is the closure of the graph of `X₁' ⇢ X₂'`.

The proof is an induction on the tower. For the tower of length zero, take `X₁'' = X₁'`: the chart `B` of `X₂` is in the local ring of `C` by the quasi-domination. The step is `exists_lift_step`. -/
theorem exists_lift_admissible {X₁' X₂ X₂' U : Set (Subalgebra k K)}
    (hX₁' : IsModel k X₁') (hX₂ : IsModel k X₂) (hq : QuasiDominates X₁' X₂)
    (hUX₂ : HasLocalRingsIn U X₂) (h : IsAdmissibleBlowup U X₂ X₂') :
    ∃ X₁'' : Set (Subalgebra k K), IsAdmissibleBlowup U X₁' X₁'' ∧
      ∀ V : ValuationSubring K, ∀ D ∈ X₁'', ∀ C ∈ X₁', ∀ B ∈ X₂',
        (∀ d : D, (d : K) ∈ V) → (∀ c : C, (c : K) ∈ V) → (∀ b : B, (b : K) ∈ V) →
          centerLocalRing V D = centerLocalRing V (C ⊔ B) := by
  induction h with
  | refl =>
    refine ⟨X₁', IsAdmissibleBlowup.refl, fun V D hD C hC B hB hDV hCV hBV => ?_⟩
    rw [centerLocalRing_eq_of_isModel hX₁' hD hC hDV hCV]
    exact (centerLocalRing_mono V le_sup_left).antisymm (centerLocalRing_subset_of_subset
      (sup_subset_centerLocalRing (Fidelity.centerLocalRing_subset V C) (hq V B hB C hC hBV hCV)))
  | step h hI hprin ih =>
    obtain ⟨X₁'', hX₁'', hinv⟩ := ih
    have hUX₂' : ∀ V : ValuationSubring K, HasCenterOn V U → HasCenterOn V _ := by
      rintro V ⟨D, hD, hDV⟩
      obtain ⟨C, hC, hCV, -⟩ := hUX₂ D hD V hDV
      exact h.hasCenterOn_iff.mpr ⟨C, hC, hCV⟩
    obtain ⟨J, hJ, hJprin, hJinv⟩ := exists_lift_step (hX₁''.isModel hX₁') (h.isModel hX₂)
      (fun V hV => hX₁''.hasCenterOn_iff.mp hV) hUX₂' hinv hI hprin
    exact ⟨_, hX₁''.step hJ hJprin, hJinv⟩

end Lift

/-! ### The lemma of Chow and the gluing, from the theorem of Deligne -/

section Glue

/-- If `Y ⊆ W`, then `Y` has its local rings in `W`. -/
private theorem hasLocalRingsIn_of_subset' {Y W : Set (Subalgebra k K)} (h : Y ⊆ W) :
    HasLocalRingsIn Y W :=
  fun D hD _ hDV => ⟨D, h hD, hDV, rfl⟩

/-- **Vojta, Corollary 2.5 (the lemma of Chow), from the theorem of Deligne.** Let `A` be a chart of the model `X`. Then there is a complete model `Y` that has `Spec A` as an open submodel and that quasi-dominates `X`. Write `A = k[s]`. The projective closure `P = projModel k (insert 1 s)` is a complete model with the chart `A`. The theorem of Deligne `hD`, with `U = {A}`, gives a tower `Y` of blowups of `P` that does not change `A` and that quasi-dominates `X`. Each valuation over `k` has a center on `P`, so it has a center on `Y`. -/
private theorem exists_complete_chart_quasiDominates_of_deligne
    (hD : ∀ X U Y : Set (Subalgebra k K), IsModel k X → IsModel k U → IsModel k Y →
      HasLocalRingsIn U X → HasLocalRingsIn U Y →
        ∃ X' : Set (Subalgebra k K), IsAdmissibleBlowup U X X' ∧ QuasiDominates X' Y)
    {X : Set (Subalgebra k K)} (hX : IsModel k X) {A : Subalgebra k K} (hA : A ∈ X) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ HasLocalRingsIn {A} Y ∧ QuasiDominates Y X ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V Y := by
  classical
  have hAa := hX.2.2.1 A hA
  obtain ⟨s, hs⟩ := hAa.1
  have h1 : (1 : K) ∈ insert 1 s := Finset.mem_insert_self 1 s
  have hAP : A ∈ projModel k (insert 1 s) :=
    ⟨1, h1, one_ne_zero, by rw [projectiveChart_insert_one, hs]⟩
  have hP : IsModel k (projModel k (insert 1 s)) := by
    refine isModel_projModel h1 hAa ?_
    rw [← hs, Finset.coe_insert]
    exact Algebra.adjoin_mono (Set.subset_insert _ _)
  have hAP' : HasLocalRingsIn {A} (projModel k (insert 1 s)) :=
    hasLocalRingsIn_of_subset' (Set.singleton_subset_iff.mpr hAP)
  obtain ⟨Y, hY, hYX⟩ := hD _ _ X hP (isModel_singleton hAa) hX hAP'
    (hasLocalRingsIn_of_subset' (Set.singleton_subset_iff.mpr hA))
  exact ⟨Y, hY.isModel hP, hY.hasLocalRingsIn hAP', hYX,
    fun V hV => hY.hasCenterOn_iff.mpr (hasCenterOn_projModel h1 hV)⟩

/-- **Vojta, Proposition 2.8, from the theorem of Deligne.** Let `X` be an open submodel of the models `M₁` and `M₂`. Then there is a model `M` with the open submodel `X` such that each valuation with a center on `M₁` or on `M₂` has a center on `M`.

The theorem of Deligne `hD` gives a tower `X₁'` of `M₁` that quasi-dominates `M₂`, and a tower `X₂'` of `M₂` that quasi-dominates `M₁`. Lift the tower `X₂'` to `X₁'` and the tower `X₁'` to `X₂'` (`exists_lift_admissible`). At a valuation `V` with a center on the two lifts, both lifts have the local ring of the compositum of the charts of `X₁'` and `X₂'` at `V`. Thus they quasi-dominate each other, and their union `M` is a model (Vojta, Lemma 2.7). Towers do not change `X`, and they are proper. -/
private theorem exists_glue_two_of_deligne
    (hD : ∀ X U Y : Set (Subalgebra k K), IsModel k X → IsModel k U → IsModel k Y →
      HasLocalRingsIn U X → HasLocalRingsIn U Y →
        ∃ X' : Set (Subalgebra k K), IsAdmissibleBlowup U X X' ∧ QuasiDominates X' Y)
    {X M₁ M₂ : Set (Subalgebra k K)} (hX : IsModel k X)
    (hM₁ : IsModel k M₁) (hM₂ : IsModel k M₂) (h₁ : HasLocalRingsIn X M₁)
    (h₂ : HasLocalRingsIn X M₂) :
    ∃ M : Set (Subalgebra k K), IsModel k M ∧ HasLocalRingsIn X M ∧
      (∀ V : ValuationSubring K, HasCenterOn V M₁ → HasCenterOn V M) ∧
      ∀ V : ValuationSubring K, HasCenterOn V M₂ → HasCenterOn V M := by
  obtain ⟨X₁', hX₁', hq₁⟩ := hD M₁ X M₂ hM₁ hX hM₂ h₁ h₂
  obtain ⟨X₂', hX₂', hq₂⟩ := hD M₂ X M₁ hM₂ hX hM₁ h₂ h₁
  have hm₁ := hX₁'.isModel hM₁
  have hm₂ := hX₂'.isModel hM₂
  obtain ⟨X₁'', hX₁'', hinv₁⟩ := exists_lift_admissible hm₁ hM₂ hq₁ h₂ hX₂'
  obtain ⟨X₂'', hX₂'', hinv₂⟩ := exists_lift_admissible hm₂ hM₁ hq₂ h₁ hX₁'
  have ht₁ := hX₁'.trans hX₁''
  have ht₂ := hX₂'.trans hX₂''
  -- The two lifts quasi-dominate each other.
  have hq₁₂ : QuasiDominates X₁'' X₂'' := by
    intro V E hE D hD hEV hDV
    obtain ⟨C, hC, hCV⟩ := hX₁''.hasCenterOn_iff.mp ⟨D, hD, hDV⟩
    obtain ⟨B, hB, hBV⟩ := hX₂''.hasCenterOn_iff.mp ⟨E, hE, hEV⟩
    rw [hinv₁ V D hD C hC B hB hDV hCV hBV, sup_comm, ← hinv₂ V E hE B hB C hC hEV hBV hCV]
    exact Fidelity.centerLocalRing_subset V E
  have hq₂₁ : QuasiDominates X₂'' X₁'' := by
    intro V D hD E hE hDV hEV
    obtain ⟨C, hC, hCV⟩ := hX₁''.hasCenterOn_iff.mp ⟨D, hD, hDV⟩
    obtain ⟨B, hB, hBV⟩ := hX₂''.hasCenterOn_iff.mp ⟨E, hE, hEV⟩
    rw [hinv₂ V E hE B hB C hC hEV hBV hCV, sup_comm, ← hinv₁ V D hD C hC B hB hDV hCV hBV]
    exact Fidelity.centerLocalRing_subset V D
  refine ⟨X₁'' ∪ X₂'', isModel_union_of_quasiDominates (ht₁.isModel hM₁) (ht₂.isModel hM₂)
    hq₁₂ hq₂₁, fun D hD V hDV => ?_, fun V hV => ?_, fun V hV => ?_⟩
  · obtain ⟨C, hC, hCV, heq⟩ := ht₁.hasLocalRingsIn h₁ D hD V hDV
    exact ⟨C, Or.inl hC, hCV, heq⟩
  · obtain ⟨A, hA, hAV⟩ := ht₁.hasCenterOn_iff.mpr hV
    exact ⟨A, Or.inl hA, hAV⟩
  · obtain ⟨A, hA, hAV⟩ := ht₂.hasCenterOn_iff.mpr hV
    exact ⟨A, Or.inr hA, hAV⟩

/-- **Vojta, Proposition 2.8, for a finite family, from the theorem of Deligne.** Let `X` be an open submodel of the models `M i` for `i ∈ s`. Then there is a model `N` with the open submodel `X` such that each valuation with a center on some `M i` has a center on `N`. The proof is an induction on `s` with `exists_glue_two_of_deligne`. For `s = ∅`, take `N = X`. -/
private theorem exists_glue_of_deligne
    (hD : ∀ X U Y : Set (Subalgebra k K), IsModel k X → IsModel k U → IsModel k Y →
      HasLocalRingsIn U X → HasLocalRingsIn U Y →
        ∃ X' : Set (Subalgebra k K), IsAdmissibleBlowup U X X' ∧ QuasiDominates X' Y)
    {X : Set (Subalgebra k K)} (hX : IsModel k X) {ι : Type*}
    (s : Finset ι) (M : ι → Set (Subalgebra k K)) (hM : ∀ i ∈ s, IsModel k (M i))
    (hXM : ∀ i ∈ s, HasLocalRingsIn X (M i)) :
    ∃ N : Set (Subalgebra k K), IsModel k N ∧ HasLocalRingsIn X N ∧
      ∀ i ∈ s, ∀ V : ValuationSubring K, HasCenterOn V (M i) → HasCenterOn V N := by
  classical
  revert hM hXM
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨X, hX, hasLocalRingsIn_of_subset' subset_rfl,
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    intro hM hXM
    obtain ⟨N, hN, hXN, hNc⟩ := ih (fun j hj => hM j (Finset.mem_insert_of_mem hj))
      (fun j hj => hXM j (Finset.mem_insert_of_mem hj))
    obtain ⟨N', hN', hXN', hc₁, hc₂⟩ := exists_glue_two_of_deligne hD hX hN
      (hM i (Finset.mem_insert_self i s)) hXN (hXM i (Finset.mem_insert_self i s))
    refine ⟨N', hN', hXN', fun j hj V hV => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hc₂ V hV
    · exact hc₁ V (hNc j hj V hV)

end Glue

end Singularity.T8Nagata
