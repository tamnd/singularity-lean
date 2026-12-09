/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricSubdivisionIso
import Singularity.Scheme.ToricNormal

/-!
# Toric varieties are normal varieties

Let `Σ` be a fan and `k` a field. The chart lemmas, the structure morphism `X_Σ → Spec k`, its finite type and the quasi-compactness of `X_Σ` hold over any commutative ring `k`, and `X_Σ` is Noetherian over any Noetherian ring `k`. This file proves the basic properties of the toric variety `X_Σ` (`Singularity.Fan.toricVariety`) that Volume 10 of the handbook uses without comment, for instance in the proof of Corollary 6.5.4(3): `X_Σ` is an integral Noetherian scheme, of finite type over `k`, whose local rings are integrally closed.

## The charts

Each chart is `U_σ = Spec k[S_σ]` with `S_σ = σ^∨ ∩ M`. By Gordan's lemma (`Singularity.Toric.fg_monoid`) the algebra `k[S_σ]` is a finitely generated `k`-algebra (`Singularity.Toric.finiteType_toricRing`). It is a domain, a subring of `k[M]` (`Singularity.Toric.isDomain_toricRing`), and integrally closed since `S_σ` is saturated (`Singularity.Toric.isIntegrallyClosed_toricRing`, Proposition 6.4.4(3)). Its localizations are then integrally closed, so the local rings of `U_σ` are integrally closed (`Singularity.Toric.isIntegrallyClosed_stalk_toricScheme`).

## The glued scheme

* The structure morphism `X_Σ ⟶ Spec k` (`Singularity.Fan.toSpec`) is glued from the maps `U_σ ⟶ Spec k` given by `k ⊆ k[S_σ]`. Being locally of finite type is local on the source, so it holds since it holds on every chart.
* So `X_Σ` is locally Noetherian, and it is quasi-compact since `Σ` is finite and the finitely many charts are affine. So `X_Σ` is Noetherian.
* The local ring of `X_Σ` at a point of a chart `U_σ` is the local ring of `U_σ` there, since the chart is an open immersion. So the local rings of `X_Σ` are integrally closed domains, and `X_Σ` is reduced.
* For a nonempty fan, the zero cone `0` lies in `Σ` (`Singularity.Fan.bot_mem`), and the torus `T = U_0` lies in every chart `U_σ`. Each chart is irreducible, so the nonempty open subset `T` is dense in it. Hence the closure of the irreducible set `T` is all of `X_Σ`, and `X_Σ` is irreducible. With reducedness, `X_Σ` is integral.

## Main results

* `Singularity.Fan.toSpec`: the structure morphism `X_Σ ⟶ Spec k`, locally of finite type.
* `Singularity.Fan.isNoetherian_toricVariety`: `X_Σ` is Noetherian.
* `Singularity.Fan.isIntegrallyClosed_stalk`: the local rings of `X_Σ` are integrally closed.
* `Singularity.Fan.isIntegral_toricVariety`: for a nonempty fan, `X_Σ` is integral.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

namespace Toric

section Ring

variable (k : Type u) [CommRing k] {r : ℕ}

/-- For a rational polyhedral cone `σ`, `k[S_σ]` is a finitely generated `k`-algebra, by Gordan's lemma. -/
theorem finiteType_toricRing {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ) :
    Algebra.FiniteType k (toricRing k σ) := by
  obtain ⟨s, rfl⟩ := hσ
  have : AddMonoid.FG (monoid (cone s)) := fg_monoid s
  infer_instance

end Ring

variable (k : Type u) [Field k] {r : ℕ}

/-- The local rings of `U_σ = Spec k[S_σ]` are integrally closed: they are localizations of the integrally closed domain `k[S_σ]` (Proposition 6.4.4(3)). -/
theorem isIntegrallyClosed_stalk_toricScheme {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ)
    (x : toricScheme k σ) : IsIntegrallyClosed ((toricScheme k σ).presheaf.stalk x) := by
  have := isIntegrallyClosed_toricRing k hσ
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization (R := toricRing k σ) (Localization.AtPrime x.asIdeal) _
      x.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso _ x).commRingCatIsoToRingEquiv.symm

end Toric

open Toric

variable {r : ℕ}

namespace Fan

variable (F : Fan r)

section Ring

variable (k : Type u) [CommRing k]

/-- Every point of `X_Σ` lies in a chart. -/
theorem exists_ι_eq (x : F.toricVariety k) :
    ∃ (σ : F.cones) (y : toricScheme k (σ : PointedCone ℝ (Fin r → ℝ))), F.ι k σ y = x :=
  Scheme.IsLocallyDirected.ι_jointly_surjective (F.diagram k) x

/-- The local ring of `X_Σ` at the image of a point `y` of the chart `U_σ` is the local ring of `U_σ` at `y`, since the chart is an open immersion. -/
noncomputable def stalkEquiv (σ : F.cones) (y : toricScheme k (σ : PointedCone ℝ (Fin r → ℝ))) :
    (F.toricVariety k).presheaf.stalk (F.ι k σ y) ≃+*
      (toricScheme k (σ : PointedCone ℝ (Fin r → ℝ))).presheaf.stalk y :=
  (asIso ((F.ι k σ).stalkMap y)).commRingCatIsoToRingEquiv

/-- The structure morphism `X_Σ ⟶ Spec k`, glued from the maps `U_σ ⟶ Spec k` given by `k ⊆ k[S_σ]`. -/
noncomputable def toSpec : F.toricVariety k ⟶ Spec (.of k) :=
  colimit.desc (F.diagram k)
    { pt := Spec (.of k)
      ι :=
        { app := fun σ => Spec.map (CommRingCat.ofHom
            (algebraMap k (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))))
          naturality := fun τ σ h => by
            change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ 𝟙 _
            rw [Category.comp_id, ← Spec.map_comp]
            congr 1
            exact CommRingCat.hom_ext (RingHom.ext fun c =>
              (faceHom k (σ := (σ : PointedCone ℝ (Fin r → ℝ))) (τ := τ) h.le).commutes c) } }

/-- On the chart `U_σ`, the structure morphism of `X_Σ` is `U_σ ⟶ Spec k`. -/
@[reassoc]
theorem ι_toSpec (σ : F.cones) :
    F.ι k σ ≫ F.toSpec k =
      Spec.map (CommRingCat.ofHom (algebraMap k (toricRing k (σ : PointedCone ℝ (Fin r → ℝ))))) :=
  colimit.ι_desc _ _

/-- `X_Σ` is locally of finite type over `k`: on each chart `U_σ` the structure morphism is given by the finitely generated `k`-algebra `k[S_σ]`. -/
instance locallyOfFiniteType_toSpec : LocallyOfFiniteType (F.toSpec k) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  have H : ∀ σ : F.cones, LocallyOfFiniteType (F.ι k σ ≫ F.toSpec k) := fun σ => by
    rw [ι_toSpec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 (finiteType_toricRing k (F.isRationalPolyhedral σ))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun σ : F.cones => (F.ι k σ).opensRange)
    (F.iSup_opensRange_ι k) fun σ => ?_
  rw [← IsOpenImmersion.isoOfRangeEq_inv_fac (F.ι k σ) (Scheme.Opens.ι _)
    congr($((F.ι k σ).opensRange.opensRange_ι.symm).carrier), Category.assoc]
  have := H σ
  infer_instance

/-- `X_Σ` is quasi-compact: it is covered by the finitely many charts `U_σ`, `σ ∈ Σ`, which are affine. -/
instance compactSpace_toricVariety : CompactSpace (F.toricVariety k) := by
  have : Finite F.cones := F.isFan.1.to_subtype
  refine ⟨?_⟩
  have e : (Set.univ : Set (F.toricVariety k)) = ⋃ σ : F.cones, Set.range (F.ι k σ) :=
    (Set.eq_univ_of_forall (s := ⋃ σ : F.cones, Set.range (F.ι k σ)) fun x => by
      obtain ⟨σ, y, hy⟩ := F.exists_ι_eq k x
      exact Set.mem_iUnion.2 ⟨σ, y, hy⟩).symm
  rw [e]
  exact isCompact_iUnion fun σ => isCompact_range (F.ι k σ).continuous

/-- `X_Σ` is locally Noetherian for a Noetherian ring `k`, since it is locally of finite type over `k`. -/
instance isLocallyNoetherian_toricVariety [IsNoetherianRing k] :
    IsLocallyNoetherian (F.toricVariety k) :=
  LocallyOfFiniteType.isLocallyNoetherian (F.toSpec k)

/-- `X_Σ` is Noetherian for a Noetherian ring `k`: it is locally Noetherian and quasi-compact. -/
instance isNoetherian_toricVariety [IsNoetherianRing k] : IsNoetherian (F.toricVariety k) where

end Ring

variable (k : Type u) [Field k]

/-- The local rings of `X_Σ` are integrally closed: they are local rings of the normal affine toric varieties `U_σ`. -/
theorem isIntegrallyClosed_stalk (x : F.toricVariety k) :
    IsIntegrallyClosed ((F.toricVariety k).presheaf.stalk x) := by
  obtain ⟨σ, y, rfl⟩ := F.exists_ι_eq k x
  have := isIntegrallyClosed_stalk_toricScheme k (F.isFan.2.1 σ σ.2) y
  exact IsIntegrallyClosed.of_equiv (F.stalkEquiv k σ y).symm

/-- `X_Σ` is reduced: its local rings are local rings of the integral schemes `U_σ`. -/
instance isReduced_toricVariety : IsReduced (F.toricVariety k) := by
  have : ∀ x : F.toricVariety k, _root_.IsReduced ((F.toricVariety k).presheaf.stalk x) :=
    fun x => by
      obtain ⟨σ, y, rfl⟩ := F.exists_ι_eq k x
      exact isReduced_of_injective (F.stalkEquiv k σ y).toRingHom (F.stalkEquiv k σ y).injective
  exact isReduced_of_isReduced_stalk _

/-- The chart `U_σ` is an irreducible subset of `X_Σ`, the image of the spectrum of a domain. -/
theorem isIrreducible_range_ι (σ : F.cones) : IsIrreducible (Set.range (F.ι k σ)) := by
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (F.ι k σ).continuous.continuousOn

/-- For a nonempty fan, `X_Σ` is irreducible: the torus `U_0` is a nonempty open subset of each irreducible chart `U_σ`, so its closure contains every chart. -/
instance irreducibleSpace_toricVariety [Nonempty F.cones] : IrreducibleSpace (F.toricVariety k) := by
  obtain ⟨τ⟩ : Nonempty F.cones := inferInstance
  let o : F.cones := ⟨⊥, F.bot_mem τ.2⟩
  have hT : IsIrreducible (Set.range (F.ι k o)) := F.isIrreducible_range_ι k o
  have hTo : IsOpen (Set.range (F.ι k o)) := (F.ι k o).isOpenEmbedding.isOpen_range
  have hcl : closure (Set.range (F.ι k o)) = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨σ, y, rfl⟩ := F.exists_ι_eq k x
    have hle : Set.range (F.ι k o) ⊆ Set.range (F.ι k σ) := fun z hz =>
      F.opensRange_ι_mono k (τ := o) (σ := σ)
        (show (⊥ : PointedCone ℝ (Fin r → ℝ)) ≤ σ from bot_le) hz
    refine mem_closure_iff.2 fun W hW hyW => ?_
    obtain ⟨z, -, hzW, hzT⟩ := (F.isIrreducible_range_ι k σ).2 W _ hW hTo ⟨_, ⟨y, rfl⟩, hyW⟩
      (hT.nonempty.mono fun z hz => ⟨hle hz, hz⟩)
    exact ⟨z, hzW, hzT⟩
  rw [irreducibleSpace_def, Set.top_eq_univ, ← hcl]
  exact hT.closure

/-- **Toric varieties are integral**: for a nonempty fan `Σ`, `X_Σ` is an integral scheme. -/
instance isIntegral_toricVariety [Nonempty F.cones] : IsIntegral (F.toricVariety k) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

end Fan

end Singularity
