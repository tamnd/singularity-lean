/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Blowup

/-!
# The blowup of a variety

Step 1 of the proof of Corollary 8.1.7 of Volume 10 blows up a variety `X` over `k` along an ideal sheaf `I`. This file proves the two facts it uses: the blowup `ρ : X₁ ⟶ X` is again a variety over `k`, and `dim X₁ ≤ dim X`. The blowup is proper, and it is an isomorphism over the complement `U` of the support of `I`, whose preimage is dense in `X₁`. A reduced Noetherian scheme of finite type over `k` has the dimension of each dense open subset, so `dim X₁` is at most the dimension of the preimage of `U`, which is that of `U`.

## Main results

* `Singularity.topologicalKrullDim_le_of_dense`: a reduced Noetherian scheme locally of finite type over a field has dimension at most that of each dense open subset.
* `Singularity.IsBlowup.isVariety`: the blowup of a variety over `k` is a variety over `k`.
* `Singularity.IsBlowup.topologicalKrullDim_le`: the blowup of a variety has dimension at most that of the variety.
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace Singularity

/-- Let `e` be an inducing map and `S` an irreducible set in the range of `e`. Then the preimage of `S` is irreducible. -/
theorem isIrreducible_preimage_of_subset_range {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {e : α → β} (he : Topology.IsInducing e) {S : Set β} (hS : IsIrreducible S)
    (hSe : S ⊆ Set.range e) : IsIrreducible (e ⁻¹' S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, hx⟩ := hS.nonempty
    obtain ⟨a, rfl⟩ := hSe hx
    exact ⟨a, hx⟩
  · rintro u v hu hv ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
    obtain ⟨u', hu', rfl⟩ := he.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := he.isOpen_iff.1 hv
    obtain ⟨_, hzS, hzu, hzv⟩ := hS.2 u' v' hu' hv' ⟨_, haS, hau⟩ ⟨_, hbS, hbv⟩
    obtain ⟨c, rfl⟩ := hSe hzS
    exact ⟨c, hzS, hzu, hzv⟩

/-- Let `Z` be a reduced Noetherian scheme locally of finite type over a field `k`, and let `O` be a dense open subset of `Z`. Then `dim Z ≤ dim O`. A chain of irreducible closed subsets of `Z` lies in an irreducible component `C`. With its reduced structure `C` is integral, so it has the dimension of its nonempty open subset `C ∩ O`, which is at most the dimension of `O`. -/
theorem topologicalKrullDim_le_of_dense {k : Type u} [Field k] {Z : Scheme.{u}} [IsNoetherian Z]
    [IsReduced Z] (h : Z ⟶ Spec (.of k)) [LocallyOfFiniteType h] {O : Set Z} (hO : IsOpen O)
    (hd : Dense O) : topologicalKrullDim Z ≤ topologicalKrullDim O := by
  show krullDim (IrreducibleCloseds Z) ≤ _
  refine iSup_le fun s => ?_
  obtain ⟨C, hC, hsC⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ s.last.isIrreducible
  let ι := Z.irreducibleComponentι C hC
  have hι : Set.range ι = C := Components.range_irreducibleComponentι Z C hC
  have hsub (i : Fin (s.length + 1)) : (s i : Set Z) ⊆ Set.range ι := by
    rw [hι]
    exact (SetLike.coe_subset_coe.2 (s.monotone (Fin.le_last i))).trans hsC
  let T (i : Fin (s.length + 1)) : IrreducibleCloseds (Z.irreducibleComponent C hC) :=
    ⟨ι ⁻¹' s i,
      isIrreducible_preimage_of_subset_range ι.isEmbedding.isInducing (s i).isIrreducible (hsub i),
      (s i).isClosed.preimage ι.continuous⟩
  have hT (i : Fin s.length) : T (Fin.castSucc i) < T i.succ := by
    have hlt : s (Fin.castSucc i) < s i.succ := s.step i
    have hle : ι ⁻¹' s (Fin.castSucc i) ⊆ ι ⁻¹' s i.succ :=
      Set.preimage_mono (SetLike.coe_subset_coe.2 hlt.le)
    refine lt_of_le_of_ne (show T (Fin.castSucc i) ≤ T i.succ from hle) fun heq => hlt.ne ?_
    refine SetLike.coe_injective ?_
    have := congrArg (fun T : IrreducibleCloseds _ => ι '' (T : Set _)) heq
    change ι '' (ι ⁻¹' s _) = ι '' (ι ⁻¹' s _) at this
    rwa [Set.image_preimage_eq_of_subset (hsub _), Set.image_preimage_eq_of_subset (hsub _)] at this
  let t : LTSeries (IrreducibleCloseds (Z.irreducibleComponent C hC)) := ⟨s.length, T, hT⟩
  have hne : (ι ⁻¹' O).Nonempty := by
    obtain ⟨o, ho, hon, hoC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
    obtain ⟨x, hxo, hxO⟩ := hd.inter_open_nonempty o ho hon
    obtain ⟨y, rfl⟩ := hι.symm ▸ hoC hxo
    exact ⟨y, hxO⟩
  calc (s.length : WithBot ℕ∞) = t.length := rfl
    _ ≤ topologicalKrullDim (Z.irreducibleComponent C hC) := t.length_le_krullDim
    _ = topologicalKrullDim (ι ⁻¹' O) :=
      (topologicalKrullDim_isOpen_eq (ι ≫ h) (hO.preimage ι.continuous) hne).symm
    _ ≤ topologicalKrullDim O :=
      (Set.restrictPreimage_isInducing O ι.isEmbedding.isInducing).topologicalKrullDim_le

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {ρ : Y ⟶ X} {I : X.IdealSheafData}

/-- The blowup `ρ : Y ⟶ X` of a variety `X` over `k` is a variety over `k`: `Y` is reduced because `X` is, and `ρ` is proper, so `Y` is separated and of finite type over `k`. -/
theorem IsBlowup.isVariety (f : X ⟶ Spec (.of k)) [IsVariety X f] (hρ : IsBlowup ρ I) :
    IsVariety Y (ρ ≫ f) := by
  have := Reduction.isNoetherian_of_isVariety f
  have := IsVariety.reduced (f := f)
  have := IsVariety.finiteType (f := f)
  have := IsVariety.quasiCompact (f := f)
  have := IsVariety.separated (f := f)
  have := hρ.isProper
  exact ⟨hρ.isReduced, inferInstance, inferInstance, inferInstance⟩

/-- Step 1 of the proof of Corollary 8.1.7 of Volume 10: the blowup `ρ : Y ⟶ X` of a variety `X` over `k` has dimension at most that of `X`. The preimage of the complement `U` of the support of `I` is dense in `Y`, and `ρ` maps it isomorphically onto the open set `U` of `X`. -/
theorem IsBlowup.topologicalKrullDim_le (f : X ⟶ Spec (.of k)) [IsVariety X f]
    (hρ : IsBlowup ρ I) : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  have := Reduction.isNoetherian_of_isVariety f
  have := hρ.isVariety f
  have := Reduction.isNoetherian_of_isVariety (ρ ≫ f)
  have := IsVariety.reduced (f := ρ ≫ f)
  have := IsVariety.finiteType (f := ρ ≫ f)
  have := hρ.isIso_restrict_supportCompl
  exact (topologicalKrullDim_le_of_dense (ρ ≫ f) (ρ ⁻¹ᵁ supportCompl I).isOpen
    hρ.dense_preimage).trans
      ((ρ ∣_ supportCompl I).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
        (supportCompl I).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le)

end Singularity
