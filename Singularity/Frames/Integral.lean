/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ComponentGlue
import Singularity.Frames.ComponentNormalization
import Singularity.Frames.Descent
import Singularity.Frames.OneNormalizedBlowup
import Singularity.Reduction.StrongResolution
import Singularity.Scheme.NormalizedBlowupIntegralClosure

/-!
# Reduction to normal integral pairs

This file proves Proposition 8.1.10 of Volume 10 in the form of its proof in Section 12.2: if every pair `(Y, C)` over `k` with `Y` normal and integral of dimension at most `n` has a strong resolution, then so does every pair `(X, B)` of dimension at most `n` (`OB_n(k)`).

Let `ν : X̃ ⟶ X` be the normalization, the disjoint union of the normalizations `Y_Z` of the irreducible components of `X`, and `π` the inverse image of `B` on `X̃`. The proof in the book has four steps.

1. The normalized blowup `X₁` of `X̃` along `π` has normal integral components, and the inverse image of `π` on `X₁` is invertible and contains the singular locus.
2. The hypothesis resolves each component of `X₁` by one blowup, and the blowup is a normalized blowup because its source is regular.
3. The composition lemma for normalized blowups (Proposition 6.2.10) and Lemma 12.2.2 make the composite `W ⟶ X̃` the blowup along an ideal `J` whose support lies in the support of `π`.
4. Proposition 12.2.6 descends `W ⟶ X̃` to `X`.

Steps 1 to 3 run on each `Y_Z` (`NormalOneBlowupInDim.exists_isBlowup_of_isIntegral`), the blowups glue over `X̃` (`exists_isBlowup_sigma`), and Step 4 is `OneBlowup.strongResolution_of_resolution_X1`.

## Main results

* `Singularity.IsBlowup.isNormalizedBlowup`: a blowup with regular source is a normalized blowup.
* `Singularity.NormalOneBlowupInDim.exists_isBlowup_of_isIntegral`: Steps 1 to 3 on a normal integral piece.
* `Singularity.NormalOneBlowupInDim.oneBlowupInDim`: Proposition 8.1.10.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open Scheme.IdealSheafData
open Singularity.Components Singularity.Reduction

universe u

namespace Singularity

/-- A blowup `b : W ⟶ X` along `I` with regular source is the normalized blowup along `I`: the local rings of `W` are regular, hence factorial domains (`Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing`) and so integrally closed, so the identity of `W` is the normalization of `W`. -/
theorem IsBlowup.isNormalizedBlowup {X W : Scheme.{u}} {b : W ⟶ X} {I : X.IdealSheafData}
    (hb : IsBlowup b I) (hW : IsRegularScheme W) : IsNormalizedBlowup b I := by
  refine ⟨W, b, 𝟙 W, hb, ⟨fun w => ?_, fun w => ?_, inferInstance, ⊤, by simp, by simp,
    inferInstance⟩, Category.id_comp b⟩
  · have := hW w
    exact Algebra.isDomain_of_isRegularLocalRing _
  · have := hW w
    have := Algebra.isDomain_of_isRegularLocalRing (W.presheaf.stalk w)
    have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing (W.presheaf.stalk w)
    infer_instance

/-- Steps 1 to 3 of the proof of Proposition 8.1.10 of Volume 10 on one normal integral piece. Let `Y` be a normal integral variety over `k` of dimension at most `n` (a component of the normalization) and `D` an ideal sheaf on `Y` with nowhere dense support off which `Y` is regular (the ideal `π`). If every normal integral pair over `k` of dimension at most `n` has a strong resolution, then there is a blowup `h : W ⟶ Y` along an ideal sheaf `L` with support in that of `D`, such that `W` is regular, the preimage of the support of `D` is the support of an snc divisor, and the inverse image of `D` on `W` is invertible.

Step 1 is the normalized blowup `p₁ : Y₁ ⟶ Y` along `D` (`exists_normalizedBlowup_model`). Step 2 resolves the pair `(Y₁, D 𝒪_{Y₁})` by a blowup `W ⟶ Y₁`, which is a normalized blowup since `W` is regular (`IsBlowup.isNormalizedBlowup`). Step 3 makes the composite the normalized blowup along an ideal `K` over the support of `D` (`IsNormalizedBlowup.exists_comp_of_support_subset`, Proposition 6.2.10), hence the blowup along the integral closure of a power of `K` (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`, Lemma 12.2.2). -/
theorem NormalOneBlowupInDim.exists_isBlowup_of_isIntegral {n : ℕ} {k : Type u} [Field k]
    (hN : NormalOneBlowupInDim.{u} n k) {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsVariety Y f]
    [IsIntegral Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hn : topologicalKrullDim Y ≤ n) {D : Y.IdealSheafData}
    (hDn : IsNowhereDense (D.support : Set Y)) (hreg : (D.support : Set Y)ᶜ ⊆ regularLocus Y) :
    ∃ (W : Scheme.{u}) (h : W ⟶ Y) (L : Y.IdealSheafData), IsBlowup h L ∧
      (L.support : Set Y) ⊆ D.support ∧ IsRegularScheme W ∧
      (∃ E : W.IdealSheafData, (E.support : Set W) = h.base ⁻¹' D.support ∧ IsSncDivisor E) ∧
      IsInvertibleInverseImage h D := by
  have : IsNoetherian Y := isNoetherian_of_isVariety f
  have := IsVariety.finiteType (f := f)
  obtain ⟨Y₁, p₁, hp₁, -, _, _, hY₁, hdim, hreg₁⟩ := exists_normalizedBlowup_model f hY hDn hreg
  have := hp₁.isLocallyNoetherian
  have hC := hp₁.isNowhereDense_support_comap hDn
  obtain ⟨W, h, J, hres⟩ := hN Y₁ (p₁ ≫ f) hY₁ (hdim.trans hn) (D.comap p₁)
    (Set.compl_subset_comm.1 hreg₁) ((D.comap p₁).support.isClosed.isNowhereDense_iff.1 hC)
  obtain ⟨K, hK, hKD⟩ := hp₁.exists_comp_of_support_subset f hY D.support.isClosed hDn subset_rfl
    (fun y hy => (mem_support_comap p₁ D y).1 (hres.support_subset hy))
    (hres.isBlowup.isNormalizedBlowup hres.regular)
  obtain ⟨e, he, hbl⟩ := hK.exists_isBlowup_integralClosurePowSheaf (.of_field f) hY (hDn.mono hKD)
  obtain ⟨E, hE, hsnc⟩ := hres.snc
  have hdom : ∀ w, IsDomain (W.presheaf.stalk w) := fun w => by
    have := hres.regular w
    exact Algebra.isDomain_of_isRegularLocalRing _
  refine ⟨W, h ≫ p₁, integralClosurePowSheaf K e, (hbl e le_rfl).1, ?_, hres.regular,
    ⟨E, ?_, hsnc⟩, hK.preservesGenericPoints.isInvertibleInverseImage_of_comp hdom hDn
      (hp₁.isInvertibleInverseImage hDn) h rfl⟩
  · rw [support_integralClosurePowSheaf K he.ne']
    exact hKD
  · rw [hE]
    ext w
    exact mem_support_comap p₁ D (h w)

/-- **Proposition 8.1.10** of Volume 10. If every pair `(Y, C)` over `k` with `Y` normal and integral of dimension at most `n` has a strong resolution (`NormalOneBlowupInDim n k`), then every pair `(X, B)` over `k` of dimension at most `n` has one (`OneBlowupInDim n k`).

The normalization `ν : X̃ ⟶ X` is the disjoint union of the normalizations `Y_Z` of the components of `X` (`exists_isNormalization_sigmaDesc`). Each `Y_Z` is a normal integral variety of dimension at most `n`, and the inverse image of `B` on it has nowhere dense support off which `Y_Z` is regular (`IsNormalization.componentVariety`). Steps 1 to 3 (`NormalOneBlowupInDim.exists_isBlowup_of_isIntegral`) give blowups `W_Z ⟶ Y_Z`, which glue to a blowup `W ⟶ X̃` along an ideal `J` over the support of `π = B 𝒪_X̃` (`exists_isBlowup_sigma`). Step 4 is Proposition 12.2.6 (`OneBlowup.strongResolution_of_resolution_X1`) with a power of `π` inside the conductor (`OneBlowup.exists_pow_comap_le_comap_conductorSheaf`). -/
theorem NormalOneBlowupInDim.oneBlowupInDim {n : ℕ} {k : Type u} [Field k]
    (hN : NormalOneBlowupInDim.{u} n k) : OneBlowupInDim.{u} n k := by
  intro X f _ hX B hB hint
  have : IsNoetherian X := isNoetherian_of_isVariety f
  have := IsVariety.reduced (f := f)
  have : Finite (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨Y, νc, hνc, hν⟩ := exists_isNormalization_sigmaDesc f
  have hι : ∀ Z, Sigma.ι Y Z ≫ (Sigma.desc fun Z => νc Z ≫ X.irreducibleComponentι Z.1 Z.2) =
      νc Z ≫ X.irreducibleComponentι Z.1 Z.2 := fun Z => Sigma.ι_comp_desc _ Z
  generalize (Sigma.desc fun Z => νc Z ≫ X.irreducibleComponentι Z.1 Z.2) = ν at hν hι
  have := hν.isFinite
  have := hν.isLocallyNoetherian
  have := OneBlowup.isIso_restrict_supportCompl_of_isNormalization hν hB
  obtain ⟨s, hs, hQe⟩ := OneBlowup.exists_pow_comap_le_comap_conductorSheaf hν hB
  have hregX := compl_support_comap_subset_regularLocus_of_isIso (f := ν) (I := B) subset_rfl
    (Set.compl_subset_comm.1 hB)
  -- Steps 1 to 3 on each component `Y Z` of the normalization.
  have hcomp (Z : irreducibleComponents X) :
      ∃ (W : Scheme.{u}) (h : W ⟶ Y Z) (L : (Y Z).IdealSheafData), IsBlowup h L ∧
        (L.support : Set (Y Z)) ⊆ ((B.comap ν).comap (Sigma.ι Y Z)).support ∧
        IsRegularScheme W ∧ (∃ E : W.IdealSheafData,
          (E.support : Set W) = h.base ⁻¹' ((B.comap ν).comap (Sigma.ι Y Z)).support ∧
          IsSncDivisor E) ∧
        IsInvertibleInverseImage h ((B.comap ν).comap (Sigma.ι Y Z)) := by
    have := (hνc Z).isIntegral
    obtain ⟨_, hdim, hDn⟩ := (hνc Z).componentVariety f hint
    simp only [← Scheme.IdealSheafData.comap_comp, hι Z]
    exact hN.exists_isBlowup_of_isIntegral ((νc Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f)
      (hνc Z).isIntegrallyClosed (hdim.trans hX) hDn fun y hy =>
        mem_regularLocus_of_isIso_stalkMap (Sigma.ι Y Z) y (hregX fun h => hy (by
          rw [← hι Z, Scheme.IdealSheafData.comap_comp]
          exact (mem_support_comap _ _ y).2 h))
  choose W h L hbl hLD hW hE hhπ using hcomp
  choose E hEs hsnc using hE
  -- The blowups `h Z` glue to the blowup `b` of `∐ Y` along an ideal `J`.
  obtain ⟨W', b, J, -, hb, hJπ, hW', ⟨E', hEs', hsnc'⟩, hbπ, -⟩ :=
    exists_isBlowup_sigma hbl hLD hW hEs hsnc hhπ
  have := hb.isProper
  obtain ⟨𝔞, h𝔞, hbl𝔞, hpre⟩ := OneBlowup.strongResolution_of_resolution_X1 hν.surjective
    (Set.ext fun x => mem_support_comap ν B x) hs (fun x => stalkIdeal_pow _ _ x)
    (fun x => stalkIdeal_mul _ _ x) hQe hJπ hb hbπ
  exact ⟨W', b ≫ ν, 𝔞, hbl𝔞, h𝔞.le, hW', inferInstance, E', by rw [hpre, hEs'], hsnc'⟩

end Singularity
