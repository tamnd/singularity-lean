/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.CurveCase
import Singularity.Alteration.Moduli.StableCurves

/-!
# The induction step of the theorem of de Jong

This file proves the formal part of the induction step of Volume 8, Section 2.3 of the handbook. Let `X` be a proper integral variety over a field `k` of dimension `d ≥ 2`, and let `Z` be a closed subset of `X` with `Z ≠ X`. Sections 2.3 and 2.4 replace `X` by an alteration `β : C ⟶ X` that is a stable pointed curve `g : C ⟶ Y` with sections `τ i` over a proper integral variety `Y` of dimension `d - 1`. The curve `g` is smooth over the complement of a closed set `D` of `Y` with `D ≠ Y`. The theorem for `(Y, D)` gives a regular alteration `ψ : Y₁ ⟶ Y`, an open immersion `j : Y₁ ⟶ Ybar` and a divisor `D'` with strict normal crossings on `Ybar`. The base change `C₁ = C ×_Y Y₁` is a stable pointed curve over `Y₁` that is smooth outside `ψ⁻¹(D)`, and the projection `C₁ ⟶ C` is an alteration. The last blowups of Section 2.4 (Situation A) resolve `C₁`. Lemma 2.3.1 then carries the solution down to `C` and to `X`.

The geometric inputs that Mathlib cannot give are explicit hypotheses.

* `Singularity.StableFibration M k X f Z` holds the data of Steps 1 to 6 of Section 2.3 and of Proposition 2.4.2: the base `Y`, the stable curve `g`, the alteration `β`, the set `D`, and two facts about them (Lemma 2.3.2 and the integrality of the base changes of `C`).
* `Singularity.SituationAResolution M k` is the statement of the last blowups of Section 2.4: a stable pointed curve over a regular base with a divisor with strict normal crossings, smooth outside this divisor, has a solution of the theorem of de Jong for the marked set.

From these hypotheses, this file proves the base change and the descent along alterations in full.

## Main results

* `Singularity.morphismRestrict_of_isPullback`: a property of morphisms that is stable under base change passes from `g ∣_ U` to the restriction of a base change of `g` over the preimage of `U`.
* `Singularity.IsAlteration.pullback_fst`: the base change of an alteration `ψ : Y₁ ⟶ Y` along a dominant morphism `g : C ⟶ Y` is an alteration of `C`, if `C` and `C ×_Y Y₁` are integral.
* `Singularity.range_pullback_section`: the image of the pulled back section of `C ×_Y Y₁ ⟶ Y₁` is the preimage of the image of the section of `C ⟶ Y`.
* `Singularity.StableFibration.deJongSolution`: **the induction step**. From the theorem of de Jong for `(Y, D)` and the hypothesis `SituationAResolution`, the theorem of de Jong holds for `(X, Z)`.
* `Singularity.deJongSolution_of_stableFibration`: **the induction**. If each proper integral variety of dimension at least 2 has the data `StableFibration`, and `SituationAResolution` holds, then the theorem of de Jong holds for each proper integral variety of finite dimension over `k`. The base case is the curve case `Singularity.deJongSolution_of_dim_le_one`.

## What is not proved

* Step 1 of Section 2.3: the change to an algebraically closed field.
* Steps 2 to 6 of Section 2.3 and Proposition 2.4.2: the existence of the data `StableFibration`. This includes the projection to a variety of dimension `d - 1`, the stable reduction of Hypothesis 2.2.5, and the enlargement of `Z` in Lemma 2.3.2.
* The integrality of the base change of `C` along an alteration of `Y` (Lemma 2.3.5). It is the field `isIntegral_pullback` of `StableFibration`.
* Situation A of Section 2.4: the blowups at the nodes that make the total space regular. It is the hypothesis `SituationAResolution`. The algebra of one node is in `Singularity.Alteration.NodeBlowup.Regular`, but the global blowup is not formalized.
* The finiteness of the dimension of a variety. The induction assumes `topologicalKrullDim X ≤ n` for a natural number `n`.
* The case of a variety that is not proper over `k`. As in `Singularity.deJongSolution_of_dim_le_one`, the induction assumes `IsProper f`.

## References

* [dJ96] A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996), Section 4.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

section BaseChange

/-- Let `P` be a property of morphisms that is stable under base change, and let `W` be the pullback of `f : X ⟶ S` and `g : Y ⟶ S`, with projection `p : W ⟶ X`. If `g ∣_ U` has `P` for an open set `U` of `S`, then the restriction of `p` over `f⁻¹(U)` has `P`. -/
theorem morphismRestrict_of_isPullback (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {W X Y S : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ S}
    {g : Y ⟶ S} (H : IsPullback p q f g) (U : S.Opens) (hU : P (g ∣_ U)) :
    P (p ∣_ f ⁻¹ᵁ U) := by
  have hle : p ⁻¹ᵁ f ⁻¹ᵁ U = q ⁻¹ᵁ g ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
  have H' := Scheme.Hom.isPullback_resLE H (US := U) (UT := g ⁻¹ᵁ U) (UX := f ⁻¹ᵁ U)
    (UY := p ⁻¹ᵁ f ⁻¹ᵁ U) le_rfl le_rfl (by rw [← hle, inf_idem])
  have hg : P (g.resLE U (g ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact hU
  have := MorphismProperty.of_isPullback (P := P) H'.flip hg
  rwa [Scheme.Hom.resLE_eq_morphismRestrict] at this

/-- **The base change of an alteration** (Volume 8, Section 2.3, the alteration `C₁ ⟶ C`). Let `ψ : Y₁ ⟶ Y` be an alteration and let `g : C ⟶ Y` be dominant. If `C` and `C ×_Y Y₁` are integral, then the projection `C ×_Y Y₁ ⟶ C` is an alteration. It is proper by base change. It is surjective, since `ψ` is proper and dominant and so surjective. It is finite over the open set `g⁻¹(U)`, where `ψ` is finite over `U`, and this set is nonempty because `g` is dominant. -/
theorem IsAlteration.pullback_fst {C Y Y₁ : Scheme.{u}} {ψ : Y₁ ⟶ Y} (hψ : IsAlteration ψ)
    (g : C ⟶ Y) [IsDominant g] [IsIntegral C] [IsIntegral (pullback g ψ)] :
    IsAlteration (pullback.fst g ψ) := by
  have := hψ.proper
  have := hψ.dominant
  have : Surjective ψ := Surjective.of_universallyClosed_of_isDominant ψ
  obtain ⟨U, hU, hfin⟩ := hψ.finite_over
  refine ⟨‹_›, ‹_›, inferInstance, inferInstance, g ⁻¹ᵁ U, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := g.denseRange.exists_mem_open U.isOpen hU
    exact ⟨c, hc⟩
  · exact morphismRestrict_of_isPullback @IsFinite (IsPullback.of_hasPullback g ψ) U hfin

/-- **The image of a pulled back section.** Let `τ` be a section of `g : C ⟶ Y`, let `ψ : Y₁ ⟶ Y`, and let `τ₁` be the section of `C ×_Y Y₁ ⟶ Y₁` induced by `τ`. Then the image of `τ₁` is the preimage of the image of `τ` under the projection `C ×_Y Y₁ ⟶ C`. The square with `ψ`, `τ₁`, `τ` and the projection is a pullback, so a point over a point of the image of `τ` comes from `Y₁`. -/
theorem range_pullback_section {C Y Y₁ : Scheme.{u}} {g : C ⟶ Y} {ψ : Y₁ ⟶ Y} {τ : Y ⟶ C}
    (hτ : τ ≫ g = 𝟙 Y) {τ₁ : Y₁ ⟶ pullback g ψ} (h₁ : τ₁ ≫ pullback.fst g ψ = ψ ≫ τ)
    (h₂ : τ₁ ≫ pullback.snd g ψ = 𝟙 Y₁) :
    Set.range τ₁ = pullback.fst g ψ ⁻¹' Set.range τ := by
  have s : IsPullback ψ (τ₁ ≫ pullback.snd g ψ) (τ ≫ g) ψ := by
    rw [h₂, hτ]
    exact IsPullback.of_id_snd
  have H : IsPullback ψ τ₁ τ (pullback.fst g ψ) :=
    IsPullback.of_bot s h₁.symm (IsPullback.of_hasPullback g ψ)
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨ψ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h₁]
  · rintro ⟨c, hc⟩
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback H c z hc
    exact ⟨w, hw⟩

end BaseChange

section Step

variable (M : StableCurveModuli.{u}) (k : Type u) [Field k]

/-- **Situation A as a named hypothesis** (Volume 8, Section 2.4, the last blowups). Let `Ybar` be a proper regular integral scheme over `k` with a divisor `D'` with strict normal crossings, let `j : Y₁ ⟶ Ybar` be an open immersion, and let `D₁` be the closed set of `Y₁` with `D'` supported on `j(D₁) ∪ (Ybar \ j(Y₁))`. Let `g : C ⟶ Y₁` be a stable pointed curve with sections `τ i`, with `C` integral, that is smooth over `Y₁ \ D₁`. If the set of marked points `⋃ τ i(Y₁) ∪ g⁻¹(D₁)` is closed and not all of `C`, then the theorem of de Jong holds for `C` and this set.

This is a consequence of the theorem of de Jong (Theorem 1.2.1), so it is not a false hypothesis. In de Jong's proof it is the construction of Section 2.4: blowups at the singular points of `C`, which are nodes over the divisor, give a regular model in which the marked set is a divisor with strict normal crossings. Mathlib has no global blowups, so the construction is not formalized. -/
def SituationAResolution : Prop :=
  ∀ (Y₁ Ybar : Scheme.{u}) (j : Y₁ ⟶ Ybar) (q : Ybar ⟶ Spec (.of k))
    (D' : Ybar.IdealSheafData) (D₁ : Set Y₁) (C : Scheme.{u}) (g : C ⟶ Y₁) {n : ℕ}
    (τ : Fin n → (Y₁ ⟶ C)), IsOpenImmersion j → IsIntegral Ybar → IsProper q →
      IsRegularScheme Ybar → (D'.support : Set Ybar) = j '' D₁ ∪ (Set.range j)ᶜ →
      IsSncDivisor D' → IsIntegral C → M.IsStable g τ →
      (∃ V : Y₁.Opens, (V : Set Y₁) = D₁ᶜ ∧ Smooth (g ∣_ V)) →
      IsClosed ((⋃ i, Set.range (τ i)) ∪ g ⁻¹' D₁) →
      (⋃ i, Set.range (τ i)) ∪ g ⁻¹' D₁ ≠ Set.univ →
      DeJongSolution k C (g ≫ j ≫ q) ((⋃ i, Set.range (τ i)) ∪ g ⁻¹' D₁)

/-- **The reduction data of Sections 2.3 and 2.4** for a proper integral variety `X` over `k` and a closed set `Z`. The data are a proper integral variety `Y` over `k` of dimension one less than `X`, a closed set `D` of `Y` with `D ≠ Y`, a stable pointed curve `g : C ⟶ Y` with sections `τ i` that is smooth over `Y \ D`, and an alteration `β : C ⟶ X` over `k`. The marked set `⋃ τ i(Y) ∪ g⁻¹(D)` is closed and not all of `C`.

Two fields are facts of the handbook about these data. The field `isIntegral_pullback` is Lemma 2.3.5: the base change of `C` along an alteration of `Y` is integral. The field `enlarge` is Lemma 2.3.2: a solution for the marked set is a solution for `β⁻¹(Z)`, since `β⁻¹(Z)` is a union of components of the marked set. -/
structure StableFibration (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (Z : Set X) where
  /-- The base of the curve. -/
  Y : Scheme.{u}
  /-- The structure morphism of the base. -/
  toBase : Y ⟶ Spec (.of k)
  /-- The base is a variety. -/
  isVariety : IsVariety Y toBase
  /-- The base is integral. -/
  isIntegral : IsIntegral Y
  /-- The base is proper over `k`. -/
  isProper : IsProper toBase
  /-- The dimension of the base is one less than the dimension of `X`. -/
  dim_le : ∀ n : ℕ, topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞) →
    topologicalKrullDim Y ≤ n
  /-- The closed set of the base outside of which the curve is smooth. -/
  D : Set Y
  isClosed_D : IsClosed D
  D_ne_univ : D ≠ Set.univ
  /-- The total space of the curve. -/
  C : Scheme.{u}
  /-- The stable curve. -/
  g : C ⟶ Y
  /-- The number of sections. -/
  n : ℕ
  /-- The sections. -/
  τ : Fin n → (Y ⟶ C)
  isStable : M.IsStable g τ
  smooth : ∃ V : Y.Opens, (V : Set Y) = Dᶜ ∧ Smooth (g ∣_ V)
  /-- The alteration of `X`. -/
  β : C ⟶ X
  isAlteration : IsAlteration β
  comm : g ≫ toBase = β ≫ f
  isClosed_marked : IsClosed ((⋃ i, Set.range (τ i)) ∪ g ⁻¹' D)
  marked_ne_univ : (⋃ i, Set.range (τ i)) ∪ g ⁻¹' D ≠ Set.univ
  /-- Lemma 2.3.5: the base change of `C` along an alteration of `Y` is integral. -/
  isIntegral_pullback : ∀ {Y₁ : Scheme.{u}} (ψ : Y₁ ⟶ Y), IsAlteration ψ →
    IsIntegral (pullback g ψ)
  /-- Lemma 2.3.2: a solution for the marked set is a solution for `β⁻¹(Z)`. -/
  enlarge : DeJongSolution k C (β ≫ f) ((⋃ i, Set.range (τ i)) ∪ g ⁻¹' D) →
    DeJongSolution k C (β ≫ f) (β ⁻¹' Z)

variable {M k}

/-- **The induction step** (Volume 8, Section 2.3). Let `F` be reduction data for `(X, Z)`, with base `Y` and closed set `D`. If the theorem of de Jong holds for `(Y, D)` and Situation A can be resolved, then the theorem of de Jong holds for `(X, Z)`.

The proof: the solution for `(Y, D)` gives an alteration `ψ : Y₁ ⟶ Y` and a regular compactification `Ybar` of `Y₁` with a divisor with strict normal crossings over `D`. The base change `C₁ = C ×_Y Y₁` is a stable pointed curve over `Y₁` that is smooth over `Y₁ \ ψ⁻¹(D)`, and its marked set is the preimage of the marked set of `C`. The hypothesis `SituationAResolution` gives a solution for `C₁`. The projection `C₁ ⟶ C` is an alteration, so Lemma 2.3.1 gives a solution for the marked set of `C`. Lemma 2.3.2 gives a solution for `β⁻¹(Z)`, and Lemma 2.3.1 for `β` gives a solution for `(X, Z)`. -/
theorem StableFibration.deJongSolution {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {Z : Set X}
    (F : StableFibration M k X f Z) (hA : SituationAResolution M k)
    (hY : DeJongSolution k F.Y F.toBase F.D) : DeJongSolution k X f Z := by
  obtain ⟨Y₁, Ybar, ψ, j, q, D', hψ, hj, hcomm, hint, hprop, hreg, hsupp, hsnc⟩ := hY
  obtain ⟨τ₁, h₁, h₂, hst⟩ := M.exists_isStable_pullback F.isStable ψ
  have : IsIntegral F.C := F.isAlteration.integral_source
  have : IsIntegral (pullback F.g ψ) := F.isIntegral_pullback ψ hψ
  have : Surjective F.g := M.surjective F.isStable
  have hp : IsAlteration (pullback.fst F.g ψ) := hψ.pullback_fst F.g
  have hset : pullback.fst F.g ψ ⁻¹' ((⋃ i, Set.range (F.τ i)) ∪ F.g ⁻¹' F.D) =
      (⋃ i, Set.range (τ₁ i)) ∪ pullback.snd F.g ψ ⁻¹' (ψ ⁻¹' F.D) := by
    rw [Set.preimage_union, Set.preimage_iUnion]
    congr 1
    · exact Set.iUnion_congr fun i =>
        (range_pullback_section (M.section_comp F.isStable i) (h₁ i) (h₂ i)).symm
    · ext x
      simp only [Set.mem_preimage]
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hmor : pullback.snd F.g ψ ≫ j ≫ q = pullback.fst F.g ψ ≫ F.β ≫ f := by
    rw [hcomm, ← Category.assoc, ← pullback.condition, Category.assoc, F.comm]
  obtain ⟨V, hV, hsm⟩ := F.smooth
  have hsm₁ : Smooth (pullback.snd F.g ψ ∣_ ψ ⁻¹ᵁ V) :=
    morphismRestrict_of_isPullback @Smooth (IsPullback.of_hasPullback F.g ψ).flip V hsm
  have hV₁ : ((ψ ⁻¹ᵁ V : Y₁.Opens) : Set Y₁) = (ψ ⁻¹' F.D)ᶜ := by
    rw [← Set.preimage_compl, ← hV]
    rfl
  have hclosed : IsClosed ((⋃ i, Set.range (τ₁ i)) ∪ pullback.snd F.g ψ ⁻¹' (ψ ⁻¹' F.D)) := by
    rw [← hset]
    exact F.isClosed_marked.preimage (pullback.fst F.g ψ).continuous
  have hne : (⋃ i, Set.range (τ₁ i)) ∪ pullback.snd F.g ψ ⁻¹' (ψ ⁻¹' F.D) ≠ Set.univ := by
    rw [← hset]
    exact hp.preimage_ne_univ F.isClosed_marked F.marked_ne_univ
  have hS := hA Y₁ Ybar j q D' (ψ ⁻¹' F.D) (pullback F.g ψ) (pullback.snd F.g ψ) τ₁ hj hint
    hprop hreg hsupp hsnc inferInstance hst ⟨ψ ⁻¹ᵁ V, hV₁, hsm₁⟩ hclosed hne
  rw [hmor, ← hset] at hS
  exact DeJongSolution.of_isAlteration F.isAlteration
    (F.enlarge (DeJongSolution.of_isAlteration hp hS))

/-- **The induction** (Volume 8, Sections 2.3 and 2.4). Assume that each proper integral variety `X` over `k` of dimension greater than 1, with a closed set `Z ≠ X`, has reduction data `StableFibration`, and that Situation A can be resolved. Then the theorem of de Jong holds for each proper integral variety over `k` of dimension at most `n`, for each `n`. The proof is induction on `n`. The base case, dimension at most 1, is the curve case `deJongSolution_of_dim_le_one`. The step is `StableFibration.deJongSolution`. -/
theorem deJongSolution_of_stableFibration (hA : SituationAResolution M k)
    (hF : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X]
      [IsProper f], 1 < topologicalKrullDim X → ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
        Nonempty (StableFibration M k X f Z))
    (n : ℕ) (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X]
    [IsProper f] (hX : topologicalKrullDim X ≤ n) (Z : Set X) (hZ : IsClosed Z)
    (hZne : Z ≠ Set.univ) : DeJongSolution k X f Z := by
  induction n generalizing X with
  | zero => exact deJongSolution_of_dim_le_one X f (hX.trans (by simp)) Z hZ hZne
  | succ n ih =>
    by_cases h1 : topologicalKrullDim X ≤ 1
    · exact deJongSolution_of_dim_le_one X f h1 Z hZ hZne
    · obtain ⟨F⟩ := hF X f (lt_of_not_ge h1) Z hZ hZne
      have := F.isVariety
      have := F.isIntegral
      have := F.isProper
      exact F.deJongSolution hA
        (ih F.Y F.toBase (F.dim_le n hX) F.D F.isClosed_D F.D_ne_univ)

end Step

end Singularity
