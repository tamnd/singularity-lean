/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataGeneric
import Singularity.Valuation.T8NagataQdom

/-!
# The pieces of the proof of the theorem of Nagata

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It gives the pieces `M_A = X ∪ (Y \ G)` of the proof of Theorem 4.1 of Vojta. File L12 of the plan of box E9n.

Let `X` be a model and let `A` be a chart of `X`. Let `Y` be a model that contains `Spec A` as an open submodel (`HasLocalRingsIn {A} Y`) and that quasi-dominates `X` (the rational map `Y ⇢ X` has a closed graph). Let `G` be the closure in `Y` of the centers of the valuations in the bad locus of `A` on `X`, that is, the closure of the points of the graph where `Y ⇢ X` does not map into `Spec A`. Then the union of `X` and the open submodel `Y \ G` of `Y` is a model. In the proof of Theorem 4.1 of Vojta, `Y` is a blowup of a compactification of `Spec A` (Lemma 3.2), and the pieces `M_A` are glued with Proposition 2.8.

The proof has three steps.

* The bad locus of `A` on the join of `Y` and `X` is the closure of finitely many points (`exists_generic_badLocus` of file L5). So the closure `G` in `Y` is the closure of the centers of finitely many valuations (`exists_generic_isInClosure_badLocus`).
* The ideal of `G` (`exists_idealOfClosure` of file L4) gives the complement `Y \ G` as an open submodel of `Y` (`exists_complementModel_isInClosure_badLocus`).
* `Y \ G` quasi-dominates `X`, because it is open in `Y` (Vojta, Lemma 2.2 (b)). `X` quasi-dominates `Y \ G`: a valuation with a center on `Y \ G` is not in the bad locus, so it contains `A`, and the two local rings are both the local ring of `A`. So `X ∪ (Y \ G)` is a model by Vojta, Lemma 2.7 (`exists_piece`).

## Main results

* `centerSpecializes_self` and `CenterSpecializes.trans`: the specialization of centers on a model is reflexive and transitive.
* `exists_generic_isInClosure_badLocus`: the closure in `Y` of the bad locus of `A` on `X` is the closure of the centers of finitely many valuations that are not `K`.
* `exists_complementModel_isInClosure_badLocus`: the complement of this closure in `Y` is an open submodel of `Y`.
* `quasiDominates_complementModel`: if `Spec A` is open in `Y`, then `X` quasi-dominates the complement.
* `exists_piece`: the piece `M_A = X ∪ (Y \ G)` is a model that contains `X` and has a center at each valuation with a center on `Y \ G`.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Lemma 2.2, Lemma 2.7 and the proof of Theorem 4.1.
-/

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Specialization of centers -/

section Specialization

/-- The center of `V` on `X` is a specialization of itself. -/
theorem centerSpecializes_self {X : Set (Subalgebra k K)} {V : ValuationSubring K}
    (hV : HasCenterOn V X) : CenterSpecializes V V X := by
  obtain ⟨C, hC, hCV⟩ := hV
  exact ⟨C, hC, C, hC, hCV, hCV, subset_rfl⟩

/-- The specialization of centers on a model is transitive. The center of `μ` on the model has one local ring, so the two inclusions of local rings compose. -/
theorem CenterSpecializes.trans {X : Set (Subalgebra k K)} (hX : IsModel k X)
    {V μ ν : ValuationSubring K} (h₁ : CenterSpecializes V μ X) (h₂ : CenterSpecializes μ ν X) :
    CenterSpecializes V ν X := by
  obtain ⟨C, hC, C', hC', hCV, hC'μ, hsub₁⟩ := h₁
  obtain ⟨D, hD, D', hD', hDμ, hD'ν, hsub₂⟩ := h₂
  refine ⟨C, hC, D', hD', hCV, hD'ν, ?_⟩
  rw [centerLocalRing_eq_of_isModel hX hC' hD hC'μ hDμ] at hsub₁
  exact hsub₁.trans hsub₂

/-- A domination `X' → X` maps a specialization of centers on `X'` to a specialization on `X`. -/
theorem CenterSpecializes.of_modelDominates {X X' : Set (Subalgebra k K)}
    (h : ModelDominates X' X) {V μ : ValuationSubring K} (hspec : CenterSpecializes V μ X') :
    CenterSpecializes V μ X := by
  obtain ⟨ν, rfl, hν⟩ :=
    isInClosure_of_modelDominates (P := fun ν => ν = μ) h ⟨μ, rfl, hspec⟩
  exact hν

end Specialization

/-! ### The closure of the bad locus -/

section Closure

/-- Let `A` be a chart of the model `X`. Then the join of `Y` and `X` and the chart `A` are separated: if `V` contains a chart `C ⊔ D` of the join and `A`, then `A` lies in the local ring of `C ⊔ D` at the center of `V`. Since `X` is separated, `A` lies in the local ring of `D`, which lies in the local ring of `C ⊔ D`. -/
theorem subset_centerLocalRing_join {X Y : Set (Subalgebra k K)} (hX : IsModel k X)
    {A : Subalgebra k K} (hA : A ∈ X) :
    ∀ E ∈ join Y X, ∀ V : ValuationSubring K, (∀ e : E, (e : K) ∈ V) →
      (∀ a : A, (a : K) ∈ V) → (A : Set K) ⊆ centerLocalRing V E := by
  rintro _ ⟨C, -, D, hD, rfl⟩ V hV hAV
  have hDV : ∀ d : D, (d : K) ∈ V := fun d => hV ⟨d, le_sup_right (a := C) (b := D) d.2⟩
  exact (hX.2.2.2 A hA D hD V hAV hDV).trans (centerLocalRing_mono V le_sup_right)

/-- A valuation is in the bad locus of `A` on the join of `Y` and `X` if and only if it has a center on `Y` and it is in the bad locus of `A` on `X`. -/
theorem badLocus_join_iff {X Y : Set (Subalgebra k K)} {A : Subalgebra k K}
    {μ : ValuationSubring K} : badLocus (join Y X) A μ ↔ HasCenterOn μ Y ∧ badLocus X A μ := by
  rw [badLocus, badLocus, hasCenterOn_join_iff, and_assoc]

/-- **The closure of the bad locus has finitely many generic points.** Let `A` be a chart of the model `X`, and let `Y` be a model. There is a finite set `Φ` of valuations that are not `K` such that, for each valuation `V` with a center on `Y`, the center of `V` on `Y` is in the closure of the bad locus of `A` on `X` if and only if it is a specialization of the center of some `μ ∈ Φ`.

The set `Φ` is the set of the generic points of the bad locus of `A` on the join of `Y` and `X` (`exists_generic_badLocus`). If `μ` is in the bad locus of `A` on `X` and has a center on `Y`, then `μ` is in the bad locus on the join. So the center of `μ` on the join is a specialization of the center of some `ν ∈ Φ`, and the same holds on `Y`, because the join dominates `Y`. -/
theorem exists_generic_isInClosure_badLocus {X Y : Set (Subalgebra k K)} (hX : IsModel k X)
    {A : Subalgebra k K} (hA : A ∈ X) (hY : IsModel k Y) :
    ∃ Φ : Finset (ValuationSubring K), (∀ μ ∈ Φ, μ ≠ ⊤) ∧
      ∀ V : ValuationSubring K, HasCenterOn V Y →
        (IsInClosure V Y (badLocus X A) ↔ ∃ μ ∈ Φ, CenterSpecializes V μ Y) := by
  obtain ⟨Φ, hΦbad, hΦtop, hΦ⟩ := exists_generic_badLocus (isModel_join hY hX)
    (hX.2.2.1 A hA) (subset_centerLocalRing_join hX hA)
  refine ⟨Φ, hΦtop, fun V _ => ⟨?_, ?_⟩⟩
  · rintro ⟨μ, hμ, hVμ⟩
    obtain ⟨-, -, C', hC', -, hC'μ, -⟩ := id hVμ
    have hμY : HasCenterOn μ Y := ⟨C', hC', hC'μ⟩
    obtain ⟨ν, hν, hμν⟩ := (hΦ μ (badLocus_join_iff.mpr ⟨hμY, hμ⟩).1).mp
      (badLocus_join_iff.mpr ⟨hμY, hμ⟩)
    exact ⟨ν, hν, CenterSpecializes.trans hY hVμ
      (CenterSpecializes.of_modelDominates (modelDominates_join_left Y X) hμν)⟩
  · rintro ⟨μ, hμ, hVμ⟩
    exact ⟨μ, (badLocus_join_iff.mp (hΦbad μ hμ)).2, hVμ⟩

/-- **The complement of the closure of the bad locus.** Let `A` be a chart of the model `X`, and let `Y` be a model. The complement in `Y` of the closure of the bad locus of `A` on `X` is an open submodel `Y₀` of `Y`. Take the ideal of the closure of the generic points (`exists_idealOfClosure`) and the complement of its zero locus (`exists_complementModel_zeroLocus`). -/
theorem exists_complementModel_isInClosure_badLocus {X Y : Set (Subalgebra k K)}
    (hX : IsModel k X) {A : Subalgebra k K} (hA : A ∈ X) (hY : IsModel k Y) :
    ∃ Y₀ : Set (Subalgebra k K), IsModel k Y₀ ∧ HasLocalRingsIn Y₀ Y ∧
      ∀ V : ValuationSubring K,
        HasCenterOn V Y₀ ↔ HasCenterOn V Y ∧ ¬ IsInClosure V Y (badLocus X A) := by
  obtain ⟨Φ, hΦtop, hΦ⟩ := exists_generic_isInClosure_badLocus hX hA hY
  obtain ⟨I, hI, hIC, hZ⟩ := exists_idealOfClosure hY Φ hΦtop
  obtain ⟨Y₀, hY₀, hY₀Y, hcen⟩ := exists_complementModel_zeroLocus hY hI hIC
  refine ⟨Y₀, hY₀, hY₀Y, fun V => ?_⟩
  rw [hcen V]
  exact and_congr_right fun hV => not_congr ((hZ V hV).trans (hΦ V hV).symm)

end Closure

/-! ### The pieces -/

section Piece

/-- Let `A` be a chart of the model `X`, let `Y` be a model with `Spec A` open in `Y`, and let `Y₀` be an open submodel of `Y` whose valuations are not in the closure in `Y` of the bad locus of `A` on `X`. Then `X` quasi-dominates `Y₀`.

Let `V` contain a chart `C` of `X` and a chart `D` of `Y₀`. The center of `V` on `Y` is not in the closure of the bad locus, so `V` is not in the bad locus, and `V` contains `A`. So the local ring of `D` at the center of `V` is a local ring of `Y`, and it is the local ring of `A`, since `Spec A` is open in `Y`. The local ring of `A` is the local ring of `C`, since `X` is separated. -/
theorem quasiDominates_complementModel {X Y Y₀ : Set (Subalgebra k K)} (hX : IsModel k X)
    {A : Subalgebra k K} (hA : A ∈ X) (hY : IsModel k Y) (hAY : HasLocalRingsIn {A} Y)
    (hY₀Y : HasLocalRingsIn Y₀ Y)
    (hY₀ : ∀ V : ValuationSubring K, HasCenterOn V Y₀ → ¬ IsInClosure V Y (badLocus X A)) :
    QuasiDominates X Y₀ := by
  intro V D hD C hC hDV hCV
  obtain ⟨C₂, hC₂, hC₂V, hDC₂⟩ := hY₀Y D hD V hDV
  have hAV : ∀ a : A, (a : K) ∈ V := by
    by_contra hn
    exact hY₀ V ⟨D, hD, hDV⟩
      ⟨V, ⟨⟨C, hC, hCV⟩, hn⟩, centerSpecializes_self ⟨C₂, hC₂, hC₂V⟩⟩
  obtain ⟨C₁, hC₁, hC₁V, hAC₁⟩ := hAY A rfl V hAV
  calc (D : Set K) ⊆ centerLocalRing V D := Monomialization.subset_centerLocalRing V D
    _ = centerLocalRing V C₂ := hDC₂
    _ = centerLocalRing V C₁ := centerLocalRing_eq_of_isModel hY hC₂ hC₁ hC₂V hC₁V
    _ = centerLocalRing V A := hAC₁.symm
    _ = centerLocalRing V C := centerLocalRing_eq_of_isModel hX hA hC hAV hCV

/-- **The pieces `M_A` of the proof of Theorem 4.1 of Vojta.** Let `A` be a chart of the model `X`, and let `Y` be a model that quasi-dominates `X` and contains `Spec A` as an open submodel. Then there is a model `M` that contains `X` up to local rings, with a center at each valuation that has a center on `Y` outside the closure of the bad locus of `A` on `X`.

The model is `M = X ∪ Y₀`, with `Y₀` the complement in `Y` of the closure of the bad locus (`exists_complementModel_isInClosure_badLocus`). The model `Y₀` quasi-dominates `X` since it is open in `Y` (Vojta, Lemma 2.2 (b)), and `X` quasi-dominates `Y₀` (`quasiDominates_complementModel`). So `M` is a model by Vojta, Lemma 2.7. -/
theorem exists_piece {X Y : Set (Subalgebra k K)} (hX : IsModel k X) {A : Subalgebra k K}
    (hA : A ∈ X) (hY : IsModel k Y) (hAY : HasLocalRingsIn {A} Y)
    (hq : QuasiDominates Y X) :
    ∃ M : Set (Subalgebra k K), IsModel k M ∧ HasLocalRingsIn X M ∧
      ∀ V : ValuationSubring K, HasCenterOn V Y → ¬ IsInClosure V Y (badLocus X A) →
        HasCenterOn V M := by
  obtain ⟨Y₀, hY₀, hY₀Y, hcen⟩ := exists_complementModel_isInClosure_badLocus hX hA hY
  refine ⟨X ∪ Y₀, isModel_union_of_quasiDominates hX hY₀
    (quasiDominates_complementModel hX hA hY hAY hY₀Y fun V hV => ((hcen V).mp hV).2)
    (hq.of_hasLocalRingsIn hY₀Y), fun D hD V hDV => ⟨D, Or.inl hD, hDV, rfl⟩,
    fun V hV hn => ?_⟩
  obtain ⟨D, hD, hDV⟩ := (hcen V).mpr ⟨hV, hn⟩
  exact ⟨D, Or.inr hD, hDV⟩

end Piece

end Singularity.T8Nagata
