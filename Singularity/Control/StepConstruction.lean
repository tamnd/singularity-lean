/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Control.Step
import Singularity.Link.Models

/-!
# The construction of the step

This file proves Proposition 9.3.5(1) and (2) of Volume 10 of the handbook in the form that the rest of the proof uses: for admissible ideals `s` and `J` there is an admissible ideal `s'`, the step `step(s, J)`, whose normalized blowups have the property `IsStepAt` at every point of the link. The proof is the one in the book.

Let `g₀ : Z₀ ⟶ X` be the normalized blowup along `s`, and let `𝔗₀` be the ideal on `Z₀` that contains `J 𝒪_{Z₀}` and whose stalk at every log regular point is the Taylor coefficient ideal of `J` (Proposition 9.3.5(1) and the extension in the proof of 9.3.5(2)). Its support lies over the support of `π`, so it is nowhere dense, because `g₀` preserves generic points (Proposition 6.2.5(1)). Proposition 6.2.10(1) gives an ideal `t` on `X` with `t 𝒪_{Z₀} = s^d 𝔗₀` and support inside the support of `π`, and the step is `s' = s t`.

Let `f : Y ⟶ X` be a normalized blowup along `s t`. Then `(s t) 𝒪_Y` is invertible, so `s 𝒪_Y` is invertible by fact (b) of the proof of Proposition 6.1.6, and `f` factors through every normalized blowup `g : Z ⟶ X` along `s` (Proposition 6.2.5(2)), say `f = q ≫ g`. Two normalized blowups along `s` are isomorphic over `X`, by the uniqueness in Proposition 6.2.5(2), and the transport of log charts along the isomorphism of local rings shows that `Tc_R(J) 𝒪_Y = 𝔗₀ 𝒪_Y`. So `(s t) 𝒪_Y = (s 𝒪_Y)^(d + 1) Tc_R(J) 𝒪_Y`, and fact (b) shows that `Tc_R(J) 𝒪_Y` is principal. Every point of `Z` over a point `w` of the link is the restriction along `q` of the given point of `Y` over `w`, because `g` is proper and an isomorphism off the support of `π` (Proposition 7.3.5).

The inputs from Chapter 6 and Proposition 9.3.5(1) enter as named hypotheses with the statements of the book.

## Main definitions

* `PreservesGenericPoints h`: `h` maps generic points of irreducible components to generic points of irreducible components.
* `NormalizedBlowupUniversal`: Proposition 6.2.5(1) and (2), the universal property of the normalized blowup, as a named hypothesis.
* `NormalizedBlowupComposition`: Proposition 6.2.10(1), the composition of normalized blowups, as a named hypothesis.
* `NormalizedBlowupIsoOffSupport`: the remark after Definition 6.2.2, a normalized blowup of a normal scheme is an isomorphism off the support of the ideal, as a named hypothesis.
* `TaylorIdealSheaf p π s J`: Proposition 9.3.5(1) with the extension `𝔗₀` of its proof, as a named hypothesis.

## Main results

* `BethPoint.LiesOver.comp`: lying over is compatible with composition.
* `PreservesGenericPoints.isNowhereDense_preimage`: the inverse image of a closed nowhere dense set under a morphism to an irreducible scheme that preserves generic points is nowhere dense.
* `stalkIdeal_map_eq_taylorCoeffIdeal`: the Taylor ideal sheaf on one normalized blowup gives the Taylor coefficient ideals on an isomorphic one.
* `exists_isStepAt`: Proposition 9.3.5(1) and (2), the step exists and has the property `IsStepAt` at every point of the link.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X Y Z : Scheme.{u}}

/-- The morphism `h : W ⟶ X` preserves generic points (before Proposition 6.2.5 of Volume 10 of the handbook): it maps the generic point of every irreducible component of `W` to the generic point of an irreducible component of `X`. -/
def PreservesGenericPoints {W : Scheme.{u}} (h : W ⟶ X) : Prop :=
  ∀ x : W, closure ({x} : Set W) ∈ irreducibleComponents W →
    closure ({h x} : Set X) ∈ irreducibleComponents X

/-- Proposition 6.2.5(1) and (2) of Volume 10 of the handbook, the universal property of the normalized blowup, as a named hypothesis. Let `X` be a reduced Noetherian scheme, `J` an ideal sheaf whose support is nowhere dense and `ρ : Y ⟶ X` a normalized blowup along `J`.

1. The ideal `J 𝒪_Y` is invertible, and `ρ` preserves generic points.
2. Let `W` be a normal locally Noetherian scheme and `h : W ⟶ X` a morphism that preserves generic points. If `J 𝒪_W` is invertible, there is a unique morphism `k : W ⟶ Y` with `k ≫ ρ = h`. Conversely, if such a `k` exists, then `J 𝒪_W` is invertible.

A scheme is normal when its local rings are integrally closed domains. The more precise form of statement 1, that exactly one point lies over each generic point, and statement 3 are not used here. -/
def NormalizedBlowupUniversal : Prop :=
  ∀ (X : Scheme.{u}) [IsReduced X] [IsNoetherian X] (J : X.IdealSheafData),
    IsNowhereDense (J.support : Set X) → ∀ (Y : Scheme.{u}) (ρ : Y ⟶ X), IsNormalizedBlowup ρ J →
      (IsInvertibleInverseImage ρ J ∧ PreservesGenericPoints ρ) ∧
      ∀ (W : Scheme.{u}) [IsLocallyNoetherian W],
        (∀ x : W, IsDomain (W.presheaf.stalk x) ∧ IsIntegrallyClosed (W.presheaf.stalk x)) →
        ∀ h : W ⟶ X, PreservesGenericPoints h →
          (IsInvertibleInverseImage h J → ∃! k : W ⟶ Y, k ≫ ρ = h) ∧
          ((∃ k : W ⟶ Y, k ≫ ρ = h) → IsInvertibleInverseImage h J)

/-- Proposition 6.2.10(1) of Volume 10 of the handbook for the scheme `X`, the composition of normalized blowups, as a named hypothesis. Let `J` be an ideal sheaf on `X` whose support is nowhere dense, `g : Z ⟶ X` a normalized blowup along `J`, and `J'` an ideal sheaf on `Z` whose support is nowhere dense. There is `d₀` such that for every `d ≥ d₀` the ideal `J''_d = g_*(J^d J')` of `𝒪_X` satisfies `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`. The book proves it when `X` is a normal quasi-excellent Noetherian scheme. Statements 2 to 4 of the proposition are not used here. -/
def NormalizedBlowupComposition (X : Scheme.{u}) : Prop :=
  ∀ J : X.IdealSheafData, IsNowhereDense (J.support : Set X) →
    ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g J →
    ∀ J' : Z.IdealSheafData, IsNowhereDense (J'.support : Set Z) →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ J'' : X.IdealSheafData,
      (∀ z : Z, pullbackIdealAt g J'' z = pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      (J''.support : Set X) ⊆ (J.support : Set X) ∪ g '' (J'.support : Set Z)

/-- The remark after Definition 6.2.2 of Volume 10 of the handbook, as a named hypothesis: over the complement of the support of `J` a normalized blowup `ρ` of a normal Noetherian scheme along `J` is an isomorphism, since the blowup is an isomorphism there and the normalization is formed locally. -/
def NormalizedBlowupIsoOffSupport : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X],
    (∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ J : X.IdealSheafData, IsNowhereDense (J.support : Set X) →
    ∀ (Y : Scheme.{u}) (ρ : Y ⟶ X), IsNormalizedBlowup ρ J → IsIso (ρ ∣_ supportCompl J)

/-- Proposition 9.3.5(1) of Volume 10 of the handbook with the extension `𝔗₀` from the proof of Proposition 9.3.5(2), as a named hypothesis for the ideals `s` and `J`. For every normalized blowup `g : Z ⟶ X` along `s` there is an ideal sheaf `𝔗₀` on `Z` that contains `J 𝒪_Z` and whose stalk at every log regular point `z` is the Taylor coefficient ideal `Tc_{𝒪_{Z,z}}(J)`, for every log chart for `π 𝒪_{Z,z}`, every choice of lifts of an absolute `p`-basis of the residue field and every log Taylor map. The book proves it for `X` of finite type over an F-finite field of characteristic `p`, from Theorem 9.1.4 and Lemmas 9.1.5 and 9.1.6. The theorem `taylorIdealSheaf_of_taylorIdealOnLocus` derives it from Proposition 9.3.5(1) in the form of the book. -/
def TaylorIdealSheaf (p : ℕ) (π s J : X.IdealSheafData) : Prop :=
  ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g s → ∃ T : Z.IdealSheafData,
    (∀ z : Z, pullbackIdealAt g J z ≤ stalkIdeal T z) ∧
    ∀ (z : Z) (C : LogChart (Z.presheaf.stalk z) (pullbackIdealAt g π z)) (n : ℕ)
      (b : Fin n → Z.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g J z)

/-- If `w'` lies over `w''` along `q` and `w''` lies over `w` along `g`, then `w'` lies over `w` along `q ≫ g`. -/
theorem BethPoint.LiesOver.comp {q : Y ⟶ Z} {g : Z ⟶ X} {w' : BethPoint Y} {w'' : BethPoint Z}
    {w : BethPoint X} (h₁ : w'.LiesOver q w'') (h₂ : w''.LiesOver g w) :
    w'.LiesOver (q ≫ g) w := by
  obtain ⟨hc₁, hs₁⟩ := h₁
  obtain ⟨hc₂, hs₂⟩ := h₂
  refine ⟨by rw [Scheme.Hom.comp_apply, hc₁, hc₂], fun U hU s => ?_⟩
  have hU' : w''.centre ∈ g ⁻¹ᵁ U := by
    show g w''.centre ∈ U
    rw [hc₂]
    exact hU
  rw [← hs₂ U hU s, ← hs₁ (g ⁻¹ᵁ U) hU' (g.app U s)]
  rfl

/-- The source of a normalized blowup is normal: its local rings are integrally closed domains. -/
theorem IsNormalizedBlowup.isNormal {I : X.IdealSheafData} {f : Y ⟶ X}
    (h : IsNormalizedBlowup f I) (y : Y) :
    IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y) := by
  obtain ⟨B, b, ν, -, hν, -⟩ := h
  exact ⟨hν.isDomain y, hν.isIntegrallyClosed y⟩

/-- If `h : W ⟶ X` preserves generic points and `X` is irreducible, the inverse image of a closed nowhere dense subset of `X` is nowhere dense. A point of an open set in the inverse image is a specialization of the generic point of an irreducible component, which then lies in the open set and maps to the generic point of `X`. -/
theorem PreservesGenericPoints.isNowhereDense_preimage [IrreducibleSpace X] {W : Scheme.{u}}
    {h : W ⟶ X} (hh : PreservesGenericPoints h) {F : Set X} (hF : IsClosed F)
    (hFn : IsNowhereDense F) : IsNowhereDense (h ⁻¹' F) := by
  rw [(hF.preimage h.continuous).isNowhereDense_iff]
  rw [hF.isNowhereDense_iff] at hFn
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
    isIrreducible_singleton
  have hCi : IsIrreducible C := hC.1
  have hη : closure ({hCi.genericPoint} : Set W) = C :=
    hCi.closure_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  have hηx : hCi.genericPoint ⤳ x := specializes_iff_mem_closure.mpr (by rw [hη]; exact hxC rfl)
  have hηF : h hCi.genericPoint ∈ F :=
    interior_subset (s := h ⁻¹' F) (hηx.mem_open isOpen_interior hx)
  have hcomp := hh _ (by rw [hη]; exact hC)
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hcomp
  have huniv : (Set.univ : Set X) ⊆ F := by
    rw [← hcomp]
    exact closure_minimal (Set.singleton_subset_iff.mpr hηF) hF
  rw [Set.univ_subset_iff.mp huniv, interior_univ] at hFn
  exact Set.univ_nonempty.ne_empty hFn

/-- The support of a product of ideal sheaves lies in the union of the supports. -/
theorem idealSheaf_support_mul_subset (I K : X.IdealSheafData) :
    ((I * K).support : Set X) ⊆ (I.support : Set X) ∪ K.support := by
  intro x hx
  by_cases hI : x ∈ I.support
  · exact Or.inl hI
  · right
    have hI' : stalkIdeal I x = ⊤ := not_not.mp (mt stalkIdeal_ne_top_iff.mp hI)
    have hx' : stalkIdeal (I * K) x ≠ ⊤ := stalkIdeal_ne_top_iff.mpr hx
    rw [stalkIdeal_mul, hI', Ideal.top_mul] at hx'
    exact stalkIdeal_ne_top_iff.mp hx'

/-- If the inverse image of `J` at `z` is not the unit ideal, then `g z` lies in the support of `J`. -/
theorem mem_support_of_pullbackIdealAt_ne_top {g : Z ⟶ X} {J : X.IdealSheafData} {z : Z}
    (h : pullbackIdealAt g J z ≠ ⊤) : g z ∈ J.support := by
  refine stalkIdeal_ne_top_iff.mp fun hJ => h ?_
  rw [pullbackIdealAt, hJ, Ideal.map_top]

/-- The inverse image of a product is the product of the inverse images. -/
theorem pullbackIdealAt_mul (f : Y ⟶ X) (I K : X.IdealSheafData) (y : Y) :
    pullbackIdealAt f (I * K) y = pullbackIdealAt f I y * pullbackIdealAt f K y := by
  simp only [pullbackIdealAt, stalkIdeal_mul, Ideal.map_mul]

/-- Let `k : Z ⟶ Z₀` be an isomorphism with `k ≫ g₀ = g`, and let `𝔗₀` be an ideal sheaf on `Z₀` whose stalk at every log regular point is the Taylor coefficient ideal of `J 𝒪_{Z₀}`. Then the stalk of `𝔗₀ 𝒪_Z` at a log regular point `z` of `Z` is the Taylor coefficient ideal of `J 𝒪_Z`, computed with any data at `z`. The data at `z` are transported to `k z` along the isomorphism of local rings. -/
theorem stalkIdeal_map_eq_taylorCoeffIdeal {Z₀ : Scheme.{u}} {p : ℕ} {π J : X.IdealSheafData}
    {g : Z ⟶ X} {g₀ : Z₀ ⟶ X} (k : Z ⟶ Z₀) [IsIso k] (hk : k ≫ g₀ = g)
    {T : Z₀.IdealSheafData}
    (hT : ∀ (z : Z₀) (C : LogChart (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z)) (n : ℕ)
      (b : Fin n → Z₀.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z₀.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g₀ J z))
    (z : Z) (C : LogChart (Z.presheaf.stalk z) (pullbackIdealAt g π z)) (n : ℕ)
    (b : Fin n → Z.presheaf.stalk z)
    (hb : ∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    (τ : Z.presheaf.stalk z →+*
      MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin n) (Z.presheaf.stalk z))
    (hτ : IsLogTaylorMap C b τ) :
    (stalkIdeal T (k z)).map (k.stalkMap z).hom = taylorCoeffIdeal τ (pullbackIdealAt g J z) := by
  let e := (asIso (k.stalkMap z)).commRingCatIsoToRingEquiv
  have hpb : ∀ I : X.IdealSheafData,
      pullbackIdealAt g I z = (pullbackIdealAt g₀ I (k z)).map (k.stalkMap z).hom := fun I => by
    rw [← hk]
    exact pullbackIdealAt_comp k g₀ I z
  have hψ : ∀ I : X.IdealSheafData,
      (pullbackIdealAt g I z).map e.symm = pullbackIdealAt g₀ I (k z) := fun I => by
    rw [hpb]
    exact Ideal.map_of_equiv e
  have h := hT (k z) (C.mapEquiv e.symm (hψ π)) n (fun m => e.symm (b m))
    (exists_isAbsolutePBasis_mapEquiv e.symm hb) (taylorMapEquiv e.symm τ)
    (hτ.mapEquiv e.symm (hψ π))
  have h₂ : taylorCoeffIdeal (taylorMapEquiv e.symm τ) ((pullbackIdealAt g J z).map e.symm) =
      (taylorCoeffIdeal τ (pullbackIdealAt g J z)).map e.symm :=
    taylorCoeffIdeal_mapEquiv e.symm τ _
  rw [← hψ J] at h
  rw [h.trans h₂]
  exact Ideal.map_of_equiv e.symm

/-- Proposition 9.3.5(1) and (2) of Volume 10 of the handbook, the step. Let `X` be an integral normal Noetherian scheme, `π` an ideal sheaf whose support is nowhere dense, and `s` and `J` admissible ideals. Given Propositions 6.2.5(1), (2) and 6.2.10(1) (which the book proves for quasi-excellent `X`), the remark after Definition 6.2.2 and Proposition 9.3.5(1), there is an admissible ideal `s'`, the step `step(s, J)`, such that every normalized blowup along `s'` has the property `IsStepAt` at every point of the link `L(X, π)`. When `s` has no normalized blowup the property holds for `s' = s`, since it quantifies over the normalized blowups along `s`. -/
theorem exists_isStepAt [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) (hJ : IsAdmissible π J)
    (hU : NormalizedBlowupUniversal.{u}) (hC : NormalizedBlowupComposition X)
    (hI : NormalizedBlowupIsoOffSupport.{u}) (hT : TaylorIdealSheaf p π s J) :
    ∃ s' : X.IdealSheafData, IsAdmissible π s' ∧ ∀ (Y : Scheme.{u}) (f : Y ⟶ X),
      IsNormalizedBlowup f s' → ∀ w : LinkPoint X π, IsStepAt p f π s J w.toBethPoint := by
  by_cases hex : ∃ (Z₀ : Scheme.{u}) (g₀ : Z₀ ⟶ X), IsNormalizedBlowup g₀ s
  swap
  · exact ⟨s, hs, fun Y f _ w Z g hg => absurd ⟨Z, g, hg⟩ hex⟩
  obtain ⟨Z₀, g₀, hg₀⟩ := hex
  have := hg₀.isLocallyNoetherian
  have hsN : IsNowhereDense (s.support : Set X) := hπ.mono hs
  obtain ⟨T, hJT, hTτ⟩ := hT Z₀ g₀ hg₀
  obtain ⟨hinv₀, hgen₀⟩ := (hU X s hsN Z₀ g₀ hg₀).1
  have hTsupp : (T.support : Set Z₀) ⊆ g₀ ⁻¹' (π.support : Set X) := by
    intro z hz
    refine hJ (mem_support_of_pullbackIdealAt_ne_top fun h => stalkIdeal_ne_top_iff.mpr hz ?_)
    rw [eq_top_iff, ← h]
    exact hJT z
  have hTN : IsNowhereDense (T.support : Set Z₀) :=
    (hgen₀.isNowhereDense_preimage π.support.isClosed hπ).mono hTsupp
  obtain ⟨d, hd⟩ := hC s hsN Z₀ g₀ hg₀ T hTN
  obtain ⟨t, ht, htsupp⟩ := hd d le_rfl
  have htadm : IsAdmissible π t := by
    intro x hx
    rcases htsupp hx with hx | ⟨z, hz, rfl⟩
    · exact hs hx
    · exact hTsupp hz
  have hadm : IsAdmissible π (s * t) := (idealSheaf_support_mul_subset s t).trans (Set.union_subset hs htadm)
  refine ⟨s * t, hadm, ?_⟩
  intro Y f hf w Z g hg w₀ hw₀ C n b hb τ hτ w' hw'
  have := hf.isLocallyNoetherian
  have := hg.isLocallyNoetherian
  obtain ⟨hinvf, hgenf⟩ := (hU X (s * t) (hπ.mono hadm) Y f hf).1
  obtain ⟨hinvg, hgeng⟩ := (hU X s hsN Z g hg).1
  have hinvfs : IsInvertibleInverseImage f s := fun y => by
    obtain ⟨a, ha, h⟩ := hinvf y
    have h' : pullbackIdealAt f s y * pullbackIdealAt f t y = Ideal.span {a} := by
      rw [← pullbackIdealAt_mul]
      exact h
    exact exists_eq_span_singleton_of_mul_eq_span_singleton ha h'
  obtain ⟨q, hq⟩ := (((hU X s hsN Z g hg).2 Y hf.isNormal f hgenf).1 hinvfs).exists
  obtain ⟨k, hk⟩ := (((hU X s hsN Z₀ g₀ hg₀).2 Z hg.isNormal g hgeng).1 hinvg).exists
  obtain ⟨k', hk'⟩ := (((hU X s hsN Z g hg).2 Z₀ hg₀.isNormal g₀ hgen₀).1 hinv₀).exists
  have hkk' : k ≫ k' = 𝟙 Z :=
    (((hU X s hsN Z g hg).2 Z hg.isNormal g hgeng).1 hinvg).unique
      (by rw [Category.assoc, hk', hk]) (Category.id_comp g)
  have hk'k : k' ≫ k = 𝟙 Z₀ :=
    (((hU X s hsN Z₀ g₀ hg₀).2 Z₀ hg₀.isNormal g₀ hgen₀).1 hinv₀).unique
      (by rw [Category.assoc, hk, hk']) (Category.id_comp g₀)
  have : IsIso k := ⟨⟨k', hkk', hk'k⟩⟩
  have hcq : (w'.comap q).LiesOver g w.toBethPoint := by
    have h := (BethPoint.liesOver_comap q w').comp (BethPoint.liesOver_comap g (w'.comap q))
    rw [hq] at h
    rw [← h.eq hw']
    exact BethPoint.liesOver_comap g (w'.comap q)
  have hw₀q : w₀ = w'.comap q := by
    have := hg.isProper
    have := hI X hnormal s hsN Z g hg
    obtain ⟨v₁, hv₁, hv₁'⟩ := LinkPoint.exists_comap_eq_of_liesOver hw₀
    obtain ⟨v₂, hv₂, hv₂'⟩ := LinkPoint.exists_comap_eq_of_liesOver hcq
    have hv : v₁ = v₂ := LinkPoint.comap_injective g (U := supportCompl s)
      (fun x hx => show x ∈ (s.support : Set X)ᶜ from fun hxs => hx (hs hxs))
      (hv₁'.trans hv₂'.symm)
    rw [← hv₁, ← hv₂, hv]
  subst hw₀q
  have hpbq : ∀ I : X.IdealSheafData, pullbackIdealAt f I w'.centre =
      (pullbackIdealAt g I (q w'.centre)).map (q.stalkMap w'.centre).hom := fun I => by
    rw [← hq]
    exact pullbackIdealAt_comp q g I w'.centre
  have hpbk : ∀ (I : X.IdealSheafData) (x : Z),
      pullbackIdealAt g I x = (pullbackIdealAt g₀ I (k x)).map (k.stalkMap x).hom := fun I x => by
    rw [← hk]
    exact pullbackIdealAt_comp k g₀ I x
  refine ⟨(q.stalkMap w'.centre).hom, fun x => rfl, (hpbq J).symm, ?_⟩
  have hTk := stalkIdeal_map_eq_taylorCoeffIdeal k hk hTτ (q w'.centre) C n b hb τ hτ
  obtain ⟨a, ha, h⟩ := hinvf w'.centre
  have h' : pullbackIdealAt f (s * t) w'.centre = Ideal.span {a} := h
  rw [pullbackIdealAt_mul, hpbq t, hpbk t, ht, Ideal.map_mul, Ideal.map_pow, ← hpbk s, hTk,
    Ideal.map_mul, Ideal.map_pow, ← hpbq s] at h'
  obtain ⟨x₁, hx₁, h₁⟩ := exists_eq_span_singleton_of_mul_eq_span_singleton' ha h'
  obtain ⟨x₂, -, h₂⟩ := exists_eq_span_singleton_of_mul_eq_span_singleton' hx₁ h₁
  exact ⟨x₂, h₂.trans Ideal.submodule_span_eq.symm⟩

end Singularity
