/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.IntegralClosurePow
import Singularity.Control.ChartEquiv
import Singularity.Control.NormalizedBlowupComposition
import Singularity.Control.Step
import Singularity.Link.Models
import Singularity.Scheme.GenericPoints
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.NormalizedBlowupLift

/-!
# The construction of the step

This file proves Proposition 9.3.5(1) and (2) of Volume 10 of the handbook in the form that the rest of the proof uses: for admissible ideals `s` and `J` there is an admissible ideal `s'`, the step `step(s, J)`, whose normalized blowups have the property `IsStepAt` at every point of the link. The proof is the one in the book.

Let `g₀ : Z₀ ⟶ X` be the normalized blowup along `s`, and let `𝔗₀` be the ideal on `Z₀` that contains `J 𝒪_{Z₀}` and whose stalk at every log regular point is the Taylor coefficient ideal of `J` (Proposition 9.3.5(1) and the extension in the proof of 9.3.5(2)). Its support lies over the support of `π`, so it is nowhere dense, because `g₀` preserves generic points (Proposition 6.2.5(1)). Proposition 6.2.10(1) gives an ideal `t` on `X` with `t 𝒪_{Z₀} = s^d 𝔗₀` and support inside the support of `π`, and the step is `s' = s t`.

Let `f : Y ⟶ X` be a normalized blowup along `s t`. Then `(s t) 𝒪_Y` is invertible, so `s 𝒪_Y` is invertible by fact (b) of the proof of Proposition 6.1.6, and `f` factors through every normalized blowup `g : Z ⟶ X` along `s` (Proposition 6.2.5(2)), say `f = q ≫ g`. Two normalized blowups along `s` are isomorphic over `X`, by the uniqueness in Proposition 6.2.5(2), and the transport of log charts along the isomorphism of local rings shows that `Tc_R(J) 𝒪_Y = 𝔗₀ 𝒪_Y`. So `(s t) 𝒪_Y = (s 𝒪_Y)^(d + 1) Tc_R(J) 𝒪_Y`, and fact (b) shows that `Tc_R(J) 𝒪_Y` is principal. Every point of `Z` over a point `w` of the link is the restriction along `q` of the given point of `Y` over `w`, because `g` is proper and an isomorphism off the support of `π` (Proposition 7.3.5).

Proposition 6.2.5(1) and (2) is proved (`IsNormalizedBlowup.universalProperty`), and so is Proposition 6.2.10(1) for `X` locally of finite type over a field (`normalizedBlowupComposition`). The Taylor ideal `𝔗₀` is an argument here. Proposition 9.3.5(1) is proved in `Singularity.Control.TaylorLocus`, which puts the pieces together in `exists_isStepAt_of_finiteType`.

## Main results

* `BethPoint.LiesOver.comp`: lying over is compatible with composition.
* `PreservesGenericPoints.isNowhereDense_preimage`: the inverse image of a closed nowhere dense set under a morphism to an irreducible scheme that preserves generic points is nowhere dense.
* `stalkIdeal_map_eq_taylorCoeffIdeal`: the Taylor ideal sheaf on one normalized blowup gives the Taylor coefficient ideals on an isomorphic one, and on an open subscheme of it.
* `stalkIdeal_map_mem_Icc_taylorCoeffIdeal`: the same transport for an ideal sheaf between the Taylor coefficient ideals and their integral closures.
* `isStepAt_of_pullbackIdealAt_eq_mul_of_le`: Proposition 9.3.5(2) with a further factor, for a factor between the Taylor ideal and its integral closure at the log regular points.
* `isStepAt_of_pullbackIdealAt_eq_mul`: Proposition 9.3.5(2) when `t 𝒪_{Z₀} = (s 𝒪_{Z₀})^d 𝔗₀ 𝔗'` at the log regular points, with a further factor `𝔗'`, as in the proof of Proposition 9.3.8.
* `isStepAt_of_pullbackIdealAt_eq`: Proposition 9.3.5(2), a normalized blowup along `s t` has the property `IsStepAt` at every point of the link.
* `exists_step_of_isNormalizedBlowup`: Proposition 9.3.5(1) and (2) over a given normalized blowup along `s` and a given Taylor ideal on it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X Y Z : Scheme.{u}}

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

/-- Let `k : Z ⟶ Z₀` be an open immersion, for example an isomorphism, with `k ≫ g₀ = g`, and let `𝔗₀` be an ideal sheaf on `Z₀` whose stalk at every log regular point is the Taylor coefficient ideal of `J 𝒪_{Z₀}`. Then the stalk of `𝔗₀ 𝒪_Z` at a log regular point `z` of `Z` is the Taylor coefficient ideal of `J 𝒪_Z`, computed with any data at `z`. The data at `z` are transported to `k z` along the isomorphism of local rings. -/
theorem stalkIdeal_map_eq_taylorCoeffIdeal {Z₀ : Scheme.{u}} {p : ℕ} {π J : X.IdealSheafData}
    {g : Z ⟶ X} {g₀ : Z₀ ⟶ X} (k : Z ⟶ Z₀) [IsOpenImmersion k] (hk : k ≫ g₀ = g)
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

/-- The form of `stalkIdeal_map_eq_taylorCoeffIdeal` for an ideal sheaf between the Taylor coefficient ideals and their integral closures. Let `k : Z ⟶ Z₀` be an open immersion with `k ≫ g₀ = g`, and let `𝔓` be an ideal sheaf on `Z₀` whose stalk at every log regular point lies between the Taylor coefficient ideal `T` of `J 𝒪_{Z₀}` and its integral closure. Then the stalk of `𝔓 𝒪_Z` at a log regular point `z` of `Z` lies between the Taylor coefficient ideal of `J 𝒪_Z` at `z` and its integral closure. -/
theorem stalkIdeal_map_mem_Icc_taylorCoeffIdeal {Z₀ : Scheme.{u}} {p : ℕ}
    {π J : X.IdealSheafData} {g : Z ⟶ X} {g₀ : Z₀ ⟶ X} (k : Z ⟶ Z₀) [IsOpenImmersion k]
    (hk : k ≫ g₀ = g) {T : Z₀.IdealSheafData}
    (hT : ∀ (z : Z₀) (C : LogChart (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z)) (n : ℕ)
      (b : Fin n → Z₀.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z₀.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → taylorCoeffIdeal τ (pullbackIdealAt g₀ J z) ≤ stalkIdeal T z ∧
        stalkIdeal T z ≤ Algebra.integralClosurePow (taylorCoeffIdeal τ (pullbackIdealAt g₀ J z)) 1)
    (z : Z) (C : LogChart (Z.presheaf.stalk z) (pullbackIdealAt g π z)) (n : ℕ)
    (b : Fin n → Z.presheaf.stalk z)
    (hb : ∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    (τ : Z.presheaf.stalk z →+*
      MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin n) (Z.presheaf.stalk z))
    (hτ : IsLogTaylorMap C b τ) :
    taylorCoeffIdeal τ (pullbackIdealAt g J z) ≤ (stalkIdeal T (k z)).map (k.stalkMap z).hom ∧
      (stalkIdeal T (k z)).map (k.stalkMap z).hom ≤
        Algebra.integralClosurePow (taylorCoeffIdeal τ (pullbackIdealAt g J z)) 1 := by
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
  have h1 : (taylorCoeffIdeal τ (pullbackIdealAt g J z)).map e.symm ≤ stalkIdeal T (k z) :=
    h₂.symm.le.trans h.1
  have h2 : stalkIdeal T (k z) ≤
      Algebra.integralClosurePow ((taylorCoeffIdeal τ (pullbackIdealAt g J z)).map e.symm) 1 :=
    h.2.trans (Algebra.integralClosurePow_mono h₂.le 1)
  have hback : ((taylorCoeffIdeal τ (pullbackIdealAt g J z)).map e.symm).map
      (k.stalkMap z).hom = taylorCoeffIdeal τ (pullbackIdealAt g J z) :=
    Ideal.map_of_equiv e.symm
  refine ⟨?_, ?_⟩
  · calc taylorCoeffIdeal τ (pullbackIdealAt g J z)
        = ((taylorCoeffIdeal τ (pullbackIdealAt g J z)).map e.symm).map (k.stalkMap z).hom :=
          hback.symm
      _ ≤ (stalkIdeal T (k z)).map (k.stalkMap z).hom := Ideal.map_mono h1
  · refine (Ideal.map_mono h2).trans ?_
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' := Algebra.map_mem_integralClosurePow (k.stalkMap z).hom hx
    rw [hback] at hx'
    exact hx'

/-- Proposition 9.3.5(2) of Volume 10 of the handbook with a further factor, for a factor between the Taylor coefficient ideal and its integral closure. Let `X` be an integral normal Noetherian scheme, `π` an ideal sheaf and `s` and `J` ideal sheaves with `s` admissible. Let `g₀ : Z₀ ⟶ X` be a normalized blowup along `s`, `𝔓` an ideal sheaf on `Z₀` whose stalk at every log regular point lies between the Taylor coefficient ideal `T` of `J 𝒪_{Z₀}` and its integral closure, `𝔗'` any ideal sheaf on `Z₀`, and `t` an ideal sheaf on `X` with `t 𝒪_{Z₀} = (s 𝒪_{Z₀})^d 𝔓 𝔗'` at the log regular points of `Z₀`. If the support of `s t` lies in that of `π`, then every normalized blowup along `s t` has the property `IsStepAt` at every point of the link `L(X, π)`. The inverse image of `s t` is invertible, so the inverse image `(x)` of `𝔓` is invertible by fact (b) of the proof of Proposition 6.1.6. The ideal `T R'` lies in `(x)`, and `x` is integral over `T R'`, so `T R' = (x)` by property (g) of Definition 6.2.1. -/
theorem isStepAt_of_pullbackIdealAt_eq_mul_of_le [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) {Z₀ : Scheme.{u}} {g₀ : Z₀ ⟶ X} (hg₀ : IsNormalizedBlowup g₀ s)
    {T : Z₀.IdealSheafData}
    (hTτ : ∀ (z : Z₀) (C : LogChart (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z)) (n : ℕ)
      (b : Fin n → Z₀.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z₀.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → taylorCoeffIdeal τ (pullbackIdealAt g₀ J z) ≤ stalkIdeal T z ∧
        stalkIdeal T z ≤ Algebra.integralClosurePow (taylorCoeffIdeal τ (pullbackIdealAt g₀ J z)) 1)
    {T' : Z₀.IdealSheafData} {t : X.IdealSheafData} {d : ℕ}
    (ht : ∀ z : Z₀, IsLogRegular (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z) →
      pullbackIdealAt g₀ t z = pullbackIdealAt g₀ s z ^ d * (stalkIdeal T z * stalkIdeal T' z))
    (hadm : IsAdmissible π (s * t)) (Y : Scheme.{u}) (f : Y ⟶ X)
    (hf : IsNormalizedBlowup f (s * t)) (w : LinkPoint X π) :
    IsStepAt p f π s J w.toBethPoint := by
  intro Z g hg w₀ hw₀ C n b hb τ hτ w' hw'
  have hsN : IsNowhereDense (s.support : Set X) := hπ.mono hs
  have := hg₀.isLocallyNoetherian
  obtain ⟨hinv₀, hgen₀⟩ := (hg₀.universalProperty hsN).1
  have := hf.isLocallyNoetherian
  have := hg.isLocallyNoetherian
  obtain ⟨hinvf, hgenf⟩ := (hf.universalProperty (hπ.mono hadm)).1
  obtain ⟨hinvg, hgeng⟩ := (hg.universalProperty hsN).1
  have hinvfs : IsInvertibleInverseImage f s := fun y => by
    obtain ⟨a, ha, h⟩ := hinvf y
    have h' : pullbackIdealAt f s y * pullbackIdealAt f t y = Ideal.span {a} := by
      rw [← pullbackIdealAt_mul]
      exact h
    exact exists_eq_span_singleton_of_mul_eq_span_singleton ha h'
  obtain ⟨q, hq⟩ := (((hg.universalProperty hsN).2 Y hf.isNormal f hgenf).1 hinvfs).exists
  obtain ⟨k, hk⟩ := (((hg₀.universalProperty hsN).2 Z hg.isNormal g hgeng).1 hinvg).exists
  obtain ⟨k', hk'⟩ := (((hg.universalProperty hsN).2 Z₀ hg₀.isNormal g₀ hgen₀).1 hinv₀).exists
  have hkk' : k ≫ k' = 𝟙 Z :=
    (((hg.universalProperty hsN).2 Z hg.isNormal g hgeng).1 hinvg).unique
      (by rw [Category.assoc, hk', hk]) (Category.id_comp g)
  have hk'k : k' ≫ k = 𝟙 Z₀ :=
    (((hg₀.universalProperty hsN).2 Z₀ hg₀.isNormal g₀ hgen₀).1 hinv₀).unique
      (by rw [Category.assoc, hk, hk']) (Category.id_comp g₀)
  have : IsIso k := ⟨⟨k', hkk', hk'k⟩⟩
  have hcq : (w'.comap q).LiesOver g w.toBethPoint := by
    have h := (BethPoint.liesOver_comap q w').comp (BethPoint.liesOver_comap g (w'.comap q))
    rw [hq] at h
    rw [← h.eq hw']
    exact BethPoint.liesOver_comap g (w'.comap q)
  have hw₀q : w₀ = w'.comap q := by
    have := hg.isProper
    have := hg.isIso_restrict_supportCompl fun x => (hnormal x).2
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
  have hTk := stalkIdeal_map_mem_Icc_taylorCoeffIdeal k hk hTτ (q w'.centre) C n b hb τ hτ
  obtain ⟨a, ha, h⟩ := hinvf w'.centre
  have h' : pullbackIdealAt f (s * t) w'.centre = Ideal.span {a} := h
  have hlog : IsLogRegular (Z₀.presheaf.stalk (k (q w'.centre)))
      (pullbackIdealAt g₀ π (k (q w'.centre))) := by
    let e := (asIso (k.stalkMap (q w'.centre))).commRingCatIsoToRingEquiv
    have hψ : (pullbackIdealAt g π (q w'.centre)).map e.symm =
        pullbackIdealAt g₀ π (k (q w'.centre)) := by
      rw [hpbk]
      exact Ideal.map_of_equiv e
    exact ⟨C.mapEquiv e.symm hψ⟩
  rw [pullbackIdealAt_mul, hpbq t, hpbk t, ht _ hlog] at h'
  simp only [Ideal.map_mul, Ideal.map_pow] at h'
  rw [← hpbk s, ← hpbq s] at h'
  obtain ⟨x₁, hx₁, h₁⟩ := exists_eq_span_singleton_of_mul_eq_span_singleton' ha h'
  obtain ⟨x₂, hx₂, h₂⟩ := exists_eq_span_singleton_of_mul_eq_span_singleton' hx₁ h₁
  obtain ⟨x₃, hx₃, h₃⟩ := exists_eq_span_singleton_of_mul_eq_span_singleton hx₂ h₂
  -- `Tc_R(J) R'` lies in the invertible ideal `(x₃)`, and `x₃` is integral over it
  obtain ⟨B, b', ν, -, hν, -⟩ := hf
  have := hν.isDomain w'.centre
  have hle : (taylorCoeffIdeal τ (pullbackIdealAt g J (q w'.centre))).map
      (q.stalkMap w'.centre).hom ^ 1 ≤ Ideal.span {x₃} := by
    rw [pow_one, ← h₃]
    exact Ideal.map_mono hTk.1
  have hmem : x₃ ∈ Algebra.integralClosurePow ((taylorCoeffIdeal τ
      (pullbackIdealAt g J (q w'.centre))).map (q.stalkMap w'.centre).hom) 1 := by
    have hx : x₃ ∈ ((stalkIdeal T (k (q w'.centre))).map (k.stalkMap (q w'.centre)).hom).map
        (q.stalkMap w'.centre).hom := by
      rw [h₃]
      exact Ideal.mem_span_singleton_self x₃
    refine (Ideal.map_le_iff_le_comap.2 fun y hy => ?_) ((Ideal.map_mono hTk.2) hx)
    exact Algebra.map_mem_integralClosurePow (q.stalkMap w'.centre).hom hy
  exact ⟨x₃, ((pow_one _).symm.trans (Algebra.pow_eq_span_singleton_of_mem_integralClosurePow
    (nonZeroDivisors.ne_zero hx₃) hle hmem)).trans Ideal.submodule_span_eq.symm⟩



/-- Proposition 9.3.5(2) of Volume 10 of the handbook with a further factor, the form used in the proof of Proposition 9.3.8. Let `X` be an integral normal Noetherian scheme, `π` an ideal sheaf and `s` and `J` ideal sheaves with `s` admissible. Let `g₀ : Z₀ ⟶ X` be a normalized blowup along `s`, `𝔗₀` an ideal sheaf on `Z₀` whose stalk at every log regular point is the Taylor coefficient ideal of `J 𝒪_{Z₀}` (Proposition 9.3.5(1)), `𝔗'` any ideal sheaf on `Z₀`, and `t` an ideal sheaf on `X` with `t 𝒪_{Z₀} = (s 𝒪_{Z₀})^d 𝔗₀ 𝔗'` at the log regular points of `Z₀`. If the support of `s t` lies in that of `π`, then every normalized blowup along `s t` has the property `IsStepAt` at every point of the link `L(X, π)`. This is `isStepAt_of_pullbackIdealAt_eq_mul_of_le` with `𝔓 = 𝔗₀`. -/
theorem isStepAt_of_pullbackIdealAt_eq_mul [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) {Z₀ : Scheme.{u}} {g₀ : Z₀ ⟶ X} (hg₀ : IsNormalizedBlowup g₀ s)
    {T : Z₀.IdealSheafData}
    (hTτ : ∀ (z : Z₀) (C : LogChart (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z)) (n : ℕ)
      (b : Fin n → Z₀.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z₀.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g₀ J z))
    {T' : Z₀.IdealSheafData} {t : X.IdealSheafData} {d : ℕ}
    (ht : ∀ z : Z₀, IsLogRegular (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z) →
      pullbackIdealAt g₀ t z = pullbackIdealAt g₀ s z ^ d * (stalkIdeal T z * stalkIdeal T' z))
    (hadm : IsAdmissible π (s * t)) (Y : Scheme.{u}) (f : Y ⟶ X)
    (hf : IsNormalizedBlowup f (s * t)) (w : LinkPoint X π) :
    IsStepAt p f π s J w.toBethPoint :=
  isStepAt_of_pullbackIdealAt_eq_mul_of_le hnormal hπ hs hg₀
    (fun z C n b hb τ hτ => by
      rw [hTτ z C n b hb τ hτ]
      exact ⟨le_rfl, Algebra.le_integralClosurePow_one _⟩) ht hadm Y f hf w

/-- Proposition 9.3.5(2) of Volume 10 of the handbook, the property of the step `s t`. Let `X` be an integral normal Noetherian scheme, `π` an ideal sheaf and `s` and `J` ideal sheaves with `s` admissible. Let `g₀ : Z₀ ⟶ X` be a normalized blowup along `s`, `𝔗₀` an ideal sheaf on `Z₀` whose stalk at every log regular point is the Taylor coefficient ideal of `J 𝒪_{Z₀}` (Proposition 9.3.5(1)), and `t` an ideal sheaf on `X` with `t 𝒪_{Z₀} = (s 𝒪_{Z₀})^d 𝔗₀` (Proposition 6.2.10(1)). If the support of `s t` lies in that of `π`, then every normalized blowup along `s t` has the property `IsStepAt` at every point of the link `L(X, π)`. This is `isStepAt_of_pullbackIdealAt_eq_mul` with the unit ideal as the further factor. -/
theorem isStepAt_of_pullbackIdealAt_eq [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) {Z₀ : Scheme.{u}} {g₀ : Z₀ ⟶ X} (hg₀ : IsNormalizedBlowup g₀ s)
    {T : Z₀.IdealSheafData}
    (hTτ : ∀ (z : Z₀) (C : LogChart (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z)) (n : ℕ)
      (b : Fin n → Z₀.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z₀.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g₀ J z))
    {t : X.IdealSheafData} {d : ℕ}
    (ht : ∀ z : Z₀, pullbackIdealAt g₀ t z = pullbackIdealAt g₀ s z ^ d * stalkIdeal T z)
    (hadm : IsAdmissible π (s * t)) (Y : Scheme.{u}) (f : Y ⟶ X)
    (hf : IsNormalizedBlowup f (s * t)) (w : LinkPoint X π) :
    IsStepAt p f π s J w.toBethPoint :=
  isStepAt_of_pullbackIdealAt_eq_mul hnormal hπ hs hg₀ hTτ (T' := ⊤)
    (fun z _ => by rw [ht z, stalkIdeal_top, Ideal.mul_top]) hadm Y f hf w

/-- Let `g₀ : Z₀ ⟶ X` be a morphism, `J` admissible for `π`, and `𝔗₀` an ideal sheaf on `Z₀` that contains `J 𝒪_{Z₀}`. Then the support of `𝔗₀` lies over the support of `π`. -/
theorem support_subset_preimage_of_pullbackIdealAt_le {Z₀ : Scheme.{u}} {g₀ : Z₀ ⟶ X}
    {π J : X.IdealSheafData} (hJ : IsAdmissible π J) {T : Z₀.IdealSheafData}
    (hJT : ∀ z : Z₀, pullbackIdealAt g₀ J z ≤ stalkIdeal T z) :
    (T.support : Set Z₀) ⊆ g₀ ⁻¹' (π.support : Set X) := by
  intro z hz
  refine hJ (mem_support_of_pullbackIdealAt_ne_top fun h => stalkIdeal_ne_top_iff.mpr hz ?_)
  rw [eq_top_iff, ← h]
  exact hJT z

/-- Proposition 9.3.5(1) and (2) of Volume 10 of the handbook, the step, over a given normalized blowup. Let `X` be an integral normal Noetherian scheme locally of finite type over a field `k`, `π` an ideal sheaf whose support is nowhere dense, `s` and `J` admissible ideals, `g₀ : Z₀ ⟶ X` a normalized blowup along `s`, and `𝔗₀` an ideal sheaf on `Z₀` that contains `J 𝒪_{Z₀}` and whose stalk at every log regular point is the Taylor coefficient ideal of `J 𝒪_{Z₀}`. By Proposition 6.2.10(1) (`normalizedBlowupComposition`), there are `d` and an ideal sheaf `t` with `t 𝒪_{Z₀} = (s 𝒪_{Z₀})^d 𝔗₀` and `V(t) ⊆ V(s) ∪ g₀(V(𝔗₀))`, such that the step `s t` is admissible and every normalized blowup along `s t` has the property `IsStepAt` at every point of the link. -/
theorem exists_step_of_isNormalizedBlowup [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) (hJ : IsAdmissible π J) (k : Type u) [Field k]
    (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] {Z₀ : Scheme.{u}} {g₀ : Z₀ ⟶ X} (hg₀ : IsNormalizedBlowup g₀ s) {T : Z₀.IdealSheafData}
    (hJT : ∀ z : Z₀, pullbackIdealAt g₀ J z ≤ stalkIdeal T z)
    (hTτ : ∀ (z : Z₀) (C : LogChart (Z₀.presheaf.stalk z) (pullbackIdealAt g₀ π z)) (n : ℕ)
      (b : Fin n → Z₀.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z₀.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g₀ J z)) :
    ∃ (t : X.IdealSheafData) (d : ℕ),
      (∀ z : Z₀, pullbackIdealAt g₀ t z = pullbackIdealAt g₀ s z ^ d * stalkIdeal T z) ∧
      (t.support : Set X) ⊆ (s.support : Set X) ∪ g₀ '' (T.support : Set Z₀) ∧
      IsAdmissible π (s * t) ∧ ∀ (Y : Scheme.{u}) (f : Y ⟶ X),
        IsNormalizedBlowup f (s * t) → ∀ w : LinkPoint X π, IsStepAt p f π s J w.toBethPoint := by
  have := hg₀.isLocallyNoetherian
  have hsN : IsNowhereDense (s.support : Set X) := hπ.mono hs
  have hTsupp := support_subset_preimage_of_pullbackIdealAt_le hJ hJT
  have hTN : IsNowhereDense (T.support : Set Z₀) :=
    ((hg₀.universalProperty hsN).1.2.isNowhereDense_preimage π.support.isClosed hπ).mono hTsupp
  obtain ⟨d, hd⟩ :=
    normalizedBlowupComposition (.of_field h) (fun x => (hnormal x).2) s hsN Z₀ g₀ hg₀ T hTN
  obtain ⟨ht, htsupp⟩ := hd d le_rfl
  set t := compositeIdeal g₀ s T d
  have htadm : IsAdmissible π t := by
    intro x hx
    rcases htsupp hx with hx | ⟨z, hz, rfl⟩
    · exact hs hx
    · exact hTsupp hz
  have hadm : IsAdmissible π (s * t) :=
    (idealSheaf_support_mul_subset s t).trans (Set.union_subset hs htadm)
  exact ⟨t, d, ht, htsupp, hadm, fun Y f hf w =>
    isStepAt_of_pullbackIdealAt_eq hnormal hπ hs hg₀ hTτ ht hadm Y f hf w⟩

end Singularity
