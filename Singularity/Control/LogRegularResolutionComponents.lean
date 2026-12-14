/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRegularLocusOpen
import Singularity.Control.LogRegularResolutionCharP
import Singularity.Frames.ComponentGlue
import Singularity.Scheme.Components
import Singularity.Scheme.NormalizedBlowupLocal
import Singularity.Scheme.NormalizedBlowupProduct

/-!
# Theorems 12.1.3 and 6.5.6 without integrality

Nodes: SG0V101203, SG0V100615

The log fan arguments for Theorems 12.1.3 and 6.5.6 run on an integral scheme. A scheme of finite
type over a field whose local rings are domains is the disjoint union of its irreducible
components, and each of them is an integral open and closed subscheme
(`exists_isIntegral_opens`). Normalized blowups of the pieces, with regular sources and snc
divisors over the boundary, glue to one of the whole scheme
(`exists_isNormalizedBlowup_of_opens`). So both theorems hold for every scheme of finite type over
a field once they hold for the integral ones (`toricResolution_of_isIntegral`,
`logRegularResolution_of_isIntegral`). The local rings of a log regular scheme are domains, so no
hypothesis is added. In characteristic `p` this gives `toricResolution_of_charP` and
`logRegularResolution_of_charP`, with no integrality hypothesis.

## Main results

* `Singularity.exists_isIntegral_opens`: the components of a Noetherian scheme with domain local
  rings are integral, open and closed.
* `Singularity.exists_isNormalizedBlowup_of_opens`: normalized blowups of disjoint open and closed
  pieces glue.
* `Singularity.toricResolution_of_isIntegral`, `Singularity.logRegularResolution_of_isIntegral`:
  Theorems 12.1.3 and 6.5.6 follow from their integral cases.
* `Singularity.toricResolution_of_charP`, `Singularity.logRegularResolution_of_charP`: Theorems
  12.1.3 and 6.5.6 over an F-finite field of characteristic `p`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open Scheme.IdealSheafData
open Singularity.Reduction

namespace Singularity

variable {W : Scheme.{u}}

/-- Along an open immersion `φ`, the local ring of the source at `z` is the local ring of the
target at `φ z`, and the stalks of an ideal sheaf `K` and of its inverse image correspond. -/
theorem exists_ringEquiv_stalkIdeal {U : Scheme.{u}} (φ : U ⟶ W) [IsOpenImmersion φ] (z : U) :
    ∃ ψ : U.presheaf.stalk z ≃+* W.presheaf.stalk (φ z), ∀ K : W.IdealSheafData,
      stalkIdeal K (φ z) = (stalkIdeal (K.comap φ) z).map ψ ∧
        stalkIdeal (K.comap φ) z = (stalkIdeal K (φ z)).map ψ.symm := by
  let e := (asIso (φ.stalkMap z)).commRingCatIsoToRingEquiv
  refine ⟨e.symm, fun K => ?_⟩
  have h : stalkIdeal (K.comap φ) z = (stalkIdeal K (φ z)).map e := by
    rw [stalkIdeal_comap]
    rfl
  refine ⟨?_, by rw [RingEquiv.symm_symm]; exact h⟩
  rw [h]
  exact (Ideal.map_of_equiv e).symm

section Components

variable [IsNoetherian W]

/-- On a Noetherian scheme whose local rings are domains, an irreducible component `Z` is open: it
is the complement of the union of the other components, since a point lies on one component only.
-/
theorem coe_irreducibleComponentOpen_of_isDomain (hd : ∀ w : W, IsDomain (W.presheaf.stalk w))
    {Z : Set W} (hZ : Z ∈ irreducibleComponents W) :
    (W.irreducibleComponentOpen Z : Set W) = Z := by
  refine (Components.irreducibleComponentOpen_subset W Z).antisymm fun x hx => ?_
  have := hd x
  exact Components.mem_irreducibleComponentOpen W Z fun Z' hZ' hxZ' =>
    Components.eq_of_mem_of_isDomain hZ' hZ hxZ' hx

/-- On a Noetherian scheme whose local rings are domains, the open subscheme on an irreducible
component is integral: it is irreducible, and reduced since its local rings are domains. -/
theorem isIntegral_irreducibleComponentOpen (hd : ∀ w : W, IsDomain (W.presheaf.stalk w))
    {Z : Set W} (hZ : Z ∈ irreducibleComponents W) :
    IsIntegral (W.irreducibleComponentOpen Z).toScheme := by
  have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := fun w => by
    have := hd w
    infer_instance
  have : IsReduced W := isReduced_of_isReduced_stalk (X := W)
  have : IrreducibleSpace (W.irreducibleComponentOpen Z).toScheme := by
    have h : IsIrreducible (W.irreducibleComponentOpen Z : Set W) := by
      rw [coe_irreducibleComponentOpen_of_isDomain hd hZ]
      exact hZ.1
    exact Subtype.irreducibleSpace h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- **The components of a scheme with domain local rings.** A Noetherian scheme whose local rings
are domains is covered by finitely many pairwise disjoint open and closed subschemes, each of them
integral: its irreducible components. -/
theorem exists_isIntegral_opens (hd : ∀ w : W, IsDomain (W.presheaf.stalk w)) :
    ∃ (σ : Type u) (_ : Finite σ) (V : σ → W.Opens), (∀ i, IsClosed (V i : Set W)) ∧
      (∀ i j, ∀ x ∈ V i, x ∈ V j → i = j) ∧ (∀ x : W, ∃ i, x ∈ V i) ∧
        ∀ i, IsIntegral (V i).toScheme := by
  have := (finite_irreducibleComponents_of_isNoetherian (X := W)).to_subtype
  refine ⟨irreducibleComponents W, inferInstance, fun Z => W.irreducibleComponentOpen Z.1,
    fun Z => ?_, fun Z Z' x hx hx' => ?_, fun x => ?_,
    fun Z => isIntegral_irreducibleComponentOpen hd Z.2⟩
  · rw [coe_irreducibleComponentOpen_of_isDomain hd Z.2]
    exact isClosed_of_mem_irreducibleComponents _ Z.2
  · rw [← SetLike.mem_coe, coe_irreducibleComponentOpen_of_isDomain hd Z.2] at hx
    rw [← SetLike.mem_coe, coe_irreducibleComponentOpen_of_isDomain hd Z'.2] at hx'
    have := hd x
    exact Subtype.ext (Components.eq_of_mem_of_isDomain Z.2 Z'.2 hx hx')
  · obtain ⟨Z, hZ, hx⟩ := Components.exists_mem_irreducibleComponents x
    refine ⟨⟨Z, hZ⟩, ?_⟩
    rw [← SetLike.mem_coe, coe_irreducibleComponentOpen_of_isDomain hd hZ]
    exact hx

end Components

/-- **Normalized blowups of disjoint pieces glue.** Let `W` be locally Noetherian, covered by
finitely many pairwise disjoint open and closed subschemes `V i`, and `π` an ideal sheaf on `W`.
For every `i`, let `L i` be an ideal sheaf on `V i` whose normalized blowup has a regular source,
on which the preimage of the support of the inverse image of `π` is the support of an snc divisor.
Then the `L i` glue to an ideal sheaf `J` on `W` whose normalized blowup has a regular source, on
which the preimage of the support of `π` is the support of an snc divisor.

The ideal sheaf `J` comes from `exists_comap_eq_of_isOpenImmersion`. The normalized blowup is the
disjoint union `∐ W'ᵢ` of the given ones, mapping to `W` through the `V i`: over `V i` it is the
given normalized blowup of `V i`, so it is a normalized blowup of `W`
(`isNormalizedBlowup_of_iSup_eq_top`). Regularity and the snc divisors glue over the pieces as in
`exists_isBlowup_sigma`. -/
theorem exists_isNormalizedBlowup_of_opens [IsLocallyNoetherian W] {σ : Type u} [Finite σ]
    (V : σ → W.Opens) (hc : ∀ i, IsClosed (V i : Set W))
    (hd : ∀ i j, ∀ x ∈ V i, x ∈ V j → i = j) (hcov : ∀ x : W, ∃ i, x ∈ V i)
    {π : W.IdealSheafData} (L : ∀ i, (V i).toScheme.IdealSheafData)
    (h : ∀ i, ∃ (W' : Scheme.{u}) (f : W' ⟶ V i), IsNormalizedBlowup f (L i) ∧
      IsRegularScheme W' ∧ ∃ E : W'.IdealSheafData,
        (E.support : Set W') = f.base ⁻¹' ((π.comap (V i).ι).support : Set (V i).toScheme) ∧
          IsSncDivisor E) :
    ∃ J : W.IdealSheafData, (∀ i, J.comap (V i).ι = L i) ∧
      ∃ (W' : Scheme.{u}) (f : W' ⟶ W), IsNormalizedBlowup f J ∧ IsRegularScheme W' ∧
        ∃ E : W'.IdealSheafData, (E.support : Set W') = f.base ⁻¹' (π.support : Set W) ∧
          IsSncDivisor E := by
  have hι : ∀ i (x : (V i).toScheme), (V i).ι x ∈ V i := fun i x => by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self x
  obtain ⟨J, hJ⟩ := exists_comap_eq_of_isOpenImmersion (fun i => (V i).ι)
    (fun i => by rw [Scheme.Opens.range_ι]; exact hc i)
    (fun i j x y hxy => hd i j _ (hι i x) (by rw [hxy]; exact hι j y)) L
  choose W' f hf hreg E hE hsnc using h
  let g : ∐ W' ⟶ W := Sigma.desc fun i => f i ≫ (V i).ι
  have hg : ∀ i, Sigma.ι W' i ≫ g = f i ≫ (V i).ι := fun i => Sigma.ι_comp_desc _ _
  have hgpt : ∀ i v, g (Sigma.ι W' i v) = (V i).ι (f i v) := fun i v => by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  have hrange : ∀ i, Set.range (Sigma.ι W' i) = Set.range (g ⁻¹ᵁ V i).ι := fun i => by
    rw [Scheme.Opens.range_ι]
    ext y
    obtain ⟨j, v, rfl⟩ := exists_sigmaι_eq y
    constructor
    · rintro ⟨v', hv'⟩
      obtain rfl := eq_of_sigmaι_eq v' v hv'
      show g _ ∈ V i
      rw [hgpt]
      exact hι i _
    · intro hy
      have hy' : g (Sigma.ι W' j v) ∈ V i := hy
      rw [hgpt] at hy'
      obtain rfl := hd i j _ hy' (hι j _)
      exact ⟨v, rfl⟩
  have hres : ∀ i, IsNormalizedBlowup (g ∣_ V i) (J.comap (V i).ι) := fun i => by
    let e := IsOpenImmersion.isoOfRangeEq (Sigma.ι W' i) (g ⁻¹ᵁ V i).ι (hrange i)
    have he : e.hom ≫ g ∣_ V i = f i := by
      rw [← cancel_mono (V i).ι, Category.assoc, morphismRestrict_ι,
        IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, hg]
    have he' : g ∣_ V i = e.inv ≫ f i := by
      rw [← he, Iso.inv_hom_id_assoc]
    rw [he', hJ i]
    exact (hf i).iso_hom_comp e.symm
  have hU : iSup V = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨i, hi⟩ := hcov x
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  obtain ⟨E', hE'⟩ := exists_comap_eq_of_isOpenImmersion (Sigma.ι W') isClosed_range_sigmaι
    (fun _ _ x y hxy => eq_of_sigmaι_eq x y hxy) E
  refine ⟨J, hJ, ∐ W', g, isNormalizedBlowup_of_iSup_eq_top V hU hres, fun w => ?_, E', ?_,
    fun w => ?_⟩
  · obtain ⟨i, v, rfl⟩ := exists_sigmaι_eq w
    exact mem_regularLocus_of_isIso_stalkMap' (Sigma.ι W' i) v (hreg i v)
  · ext w
    obtain ⟨i, v, rfl⟩ := exists_sigmaι_eq w
    rw [SetLike.mem_coe, Set.mem_preimage, SetLike.mem_coe,
      ← mem_support_comap (Sigma.ι W' i) E' v, hE' i, ← SetLike.mem_coe, hE i, Set.mem_preimage,
      SetLike.mem_coe, mem_support_comap, hgpt]
  · obtain ⟨i, v, rfl⟩ := exists_sigmaι_eq w
    have hv := hsnc i v
    rw [← hE' i, stalkIdeal_comap, pullbackIdealAt] at hv
    let e := (asIso ((Sigma.ι W' i).stalkMap v)).commRingCatIsoToRingEquiv
    have hv' : IsSncAt ((stalkIdeal E' (Sigma.ι W' i v)).map e) := hv
    have he : ((stalkIdeal E' (Sigma.ι W' i v)).map e).map e.symm =
        stalkIdeal E' (Sigma.ι W' i v) :=
      Ideal.map_of_equiv e
    rw [← he]
    exact hv'.map_ringEquiv e.symm

/-- An open subscheme with closed image is quasi-compact over the scheme. -/
theorem quasiCompact_ι_of_isClosed {U : W.Opens} (hU : IsClosed (U : Set W)) :
    QuasiCompact U.ι :=
  ⟨fun _ _ hK => U.ι.isOpenEmbedding.isInducing.isCompact_preimage
    (by rw [Scheme.Opens.range_ι]; exact hU) hK⟩

/-- **Theorem 12.1.3 from its integral case.** Let `k` be a field that is an algebra over a base
field `𝕜` with at most one ring map to any ring (for example `𝔽_p` or `ℚ`), and `W` a scheme locally
of finite type and quasi-compact over `k`, with `π` as in Theorem 12.1.3. If the conclusion of
Theorem 12.1.3 holds for every integral scheme of finite type over `k` (`hint`), then it holds for
`W` and `π`.

The local rings of `W` are domains, since they have log charts or are regular. So `W` is the
disjoint union of its irreducible components, which are integral (`exists_isIntegral_opens`) and
satisfy the hypotheses of Theorem 12.1.3. The ideal sheaves given by `hint` on them glue, together
with their normalized blowups (`exists_isNormalizedBlowup_of_opens`), and the local conditions
pass along the isomorphisms of local rings. -/
theorem toricResolution_of_isIntegral (𝕜 : Type*) [Field 𝕜]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] (k : Type u) [Field k] [Algebra 𝕜 k]
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] {π : W.IdealSheafData}
    (hπ : ∀ y : W, ∃ a ∈ nonZeroDivisors (W.presheaf.stalk y), stalkIdeal π y = Ideal.span {a})
    (hlog : ∀ y ∈ (π.support : Set W), IsLogRegular (W.presheaf.stalk y) (stalkIdeal π y))
    (hreg : ∀ y ∉ (π.support : Set W), IsRegularLocalRing (W.presheaf.stalk y))
    (hint : ∀ (Y : Scheme.{u}) [IsIntegral Y] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
      [QuasiCompact g] (ρ : Y.IdealSheafData),
      (∀ y : Y, ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y), stalkIdeal ρ y = Ideal.span {a}) →
      (∀ y ∈ (ρ.support : Set Y), IsLogRegular (Y.presheaf.stalk y) (stalkIdeal ρ y)) →
      (∀ y ∉ (ρ.support : Set Y), IsRegularLocalRing (Y.presheaf.stalk y)) →
      ∃ I' : Y.IdealSheafData,
        (∀ y : Y, ∃ S : Set (Y.presheaf.stalk y),
          (∀ g ∈ S, stalkIdeal ρ y ≤ (Ideal.span {g}).radical) ∧ stalkIdeal I' y = Ideal.span S) ∧
        (I'.support : Set Y) ⊆ ρ.support ∧
        ∃ (Y' : Scheme.{u}) (f : Y' ⟶ Y), IsNormalizedBlowup f I' ∧ IsRegularScheme Y' ∧
          ∃ E : Y'.IdealSheafData, (E.support : Set Y') = f.base ⁻¹' (ρ.support : Set Y) ∧
            IsSncDivisor E) :
    ∃ I' : W.IdealSheafData,
      (∀ y : W, ∃ S : Set (W.presheaf.stalk y),
          (∀ g ∈ S, stalkIdeal π y ≤ (Ideal.span {g}).radical) ∧ stalkIdeal I' y = Ideal.span S) ∧
        (I'.support : Set W) ⊆ π.support ∧
        ∃ (W' : Scheme.{u}) (f : W' ⟶ W), IsNormalizedBlowup f I' ∧ IsRegularScheme W' ∧
          ∃ E : W'.IdealSheafData, (E.support : Set W') = f.base ⁻¹' (π.support : Set W) ∧
            IsSncDivisor E := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian W := {}
  let _ : ∀ y : W, Algebra 𝕜 (W.presheaf.stalk y) := fun y =>
    ((W.presheaf.germ ⊤ y trivial).hom.comp (f.appTop.hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (algebraMap 𝕜 k)))).toAlgebra
  have hlog' : ∀ y : W, IsLogRegularAt π y := fun y => by
    by_cases hy : y ∈ (π.support : Set W)
    · exact hlog y hy
    · exact isLogRegularAt_of_notMem_support hy (hreg y hy)
  obtain ⟨σ, _, V, hc, hd, hcov, hV⟩ :=
    exists_isIntegral_opens fun y => (hlog' y).some.isDomain 𝕜
  have hpt : ∀ w : W, ∃ i, ∃ z : (V i).toScheme, (V i).ι z = w := fun w => by
    obtain ⟨i, hi⟩ := hcov w
    obtain ⟨z, hz⟩ : w ∈ Set.range (V i).ι := by rw [Scheme.Opens.range_ι]; exact hi
    exact ⟨i, z, hz⟩
  have hres := fun i : σ =>
    have := hV i
    have := quasiCompact_ι_of_isClosed (hc i)
    hint (V i) ((V i).ι ≫ f) (π.comap (V i).ι) (fun z => by
      obtain ⟨ψ, hψ⟩ := exists_ringEquiv_stalkIdeal (V i).ι z
      obtain ⟨a, ha, h⟩ := hπ ((V i).ι z)
      refine ⟨ψ.symm a, ?_, by rw [(hψ π).2, h, Ideal.map_span, Set.image_singleton]⟩
      rw [← MulEquivClass.map_nonZeroDivisors ψ.symm]
      exact Submonoid.mem_map_of_mem _ ha)
      (fun z hz => (isLogRegularAt_comap_ι_iff π (V i) z).2
        (hlog _ ((mem_support_comap _ _ z).1 hz)))
      (fun z hz => mem_regularLocus_of_isIso_stalkMap (V i).ι z
        (hreg _ fun h => hz ((mem_support_comap _ _ z).2 h)))
  choose L hLS hLπ hL using hres
  obtain ⟨J, hJ, hbl⟩ := exists_isNormalizedBlowup_of_opens V hc hd hcov L hL
  refine ⟨J, fun w => ?_, fun w hw => ?_, hbl⟩
  · obtain ⟨i, z, rfl⟩ := hpt w
    obtain ⟨ψ, hψ⟩ := exists_ringEquiv_stalkIdeal (V i).ι z
    obtain ⟨S, hS, hJS⟩ := hLS i z
    refine ⟨ψ '' S, ?_, by rw [(hψ J).1, hJ i, hJS, Ideal.map_span]⟩
    rintro _ ⟨s, hs, rfl⟩ x hx
    rw [(hψ π).1, Ideal.mem_map_of_equiv] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨n, hn⟩ := hS s hs hy
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.mem_span_singleton.2 (map_dvd ψ (Ideal.mem_span_singleton.1 hn))
  · obtain ⟨i, z, rfl⟩ := hpt w
    have hz : z ∈ (L i).support := by
      rw [← hJ i]
      exact (mem_support_comap _ _ z).2 hw
    exact (mem_support_comap _ _ z).1 (hLπ i hz)

/-- **Theorem 6.5.6 from its integral case.** Let `k` be a field that is an algebra over a base
field `𝕜` with at most one ring map to any ring (for example `𝔽_p` or `ℚ`), and `W` a scheme locally
of finite type and quasi-compact over `k` that is log regular for `π` at every point. If the
conclusion of Theorem 6.5.6 holds for every integral scheme of finite type over `k` (`hint`), then
it holds for `W` and `π`. As in `toricResolution_of_isIntegral`, `W` is the disjoint union of its
irreducible components, which are integral, and the ideal sheaves and normalized blowups that
`hint` gives on them glue. -/
theorem logRegularResolution_of_isIntegral (𝕜 : Type*) [Field 𝕜]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] (k : Type u) [Field k] [Algebra 𝕜 k]
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] {π : W.IdealSheafData}
    (hlog : ∀ w : W, IsLogRegular (W.presheaf.stalk w) (stalkIdeal π w))
    (hint : ∀ (Y : Scheme.{u}) [IsIntegral Y] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
      [QuasiCompact g] (ρ : Y.IdealSheafData),
      (∀ y : Y, IsLogRegular (Y.presheaf.stalk y) (stalkIdeal ρ y)) →
      ∃ J : Y.IdealSheafData,
        (∀ y : Y, ∃ (C : LogChart (Y.presheaf.stalk y) (stalkIdeal ρ y))
            (S : Set (Y.presheaf.stalk y)),
          (∀ g ∈ S, ∃ (v : (Y.presheaf.stalk y)ˣ) (a : C.monoid), g = v * C.mono a) ∧
            stalkIdeal J y = Ideal.span S) ∧
        ∃ (Y' : Scheme.{u}) (f : Y' ⟶ Y), IsNormalizedBlowup f J ∧ IsRegularScheme Y' ∧
          ∃ E : Y'.IdealSheafData, (E.support : Set Y') = f.base ⁻¹' (ρ.support : Set Y) ∧
            IsSncDivisor E) :
    ∃ J : W.IdealSheafData,
      (∀ w : W, ∃ (C : LogChart (W.presheaf.stalk w) (stalkIdeal π w))
          (S : Set (W.presheaf.stalk w)),
        (∀ g ∈ S, ∃ (v : (W.presheaf.stalk w)ˣ) (a : C.monoid), g = v * C.mono a) ∧
          stalkIdeal J w = Ideal.span S) ∧
      ∃ (W' : Scheme.{u}) (f : W' ⟶ W), IsNormalizedBlowup f J ∧ IsRegularScheme W' ∧
        ∃ E : W'.IdealSheafData, (E.support : Set W') = f.base ⁻¹' (π.support : Set W) ∧
          IsSncDivisor E := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian W := {}
  let _ : ∀ w : W, Algebra 𝕜 (W.presheaf.stalk w) := fun w =>
    ((W.presheaf.germ ⊤ w trivial).hom.comp (f.appTop.hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (algebraMap 𝕜 k)))).toAlgebra
  obtain ⟨σ, _, V, hc, hd, hcov, hV⟩ :=
    exists_isIntegral_opens fun w => (hlog w).some.isDomain 𝕜
  have hres := fun i : σ =>
    have := hV i
    have := quasiCompact_ι_of_isClosed (hc i)
    hint (V i) ((V i).ι ≫ f) (π.comap (V i).ι) fun z =>
      (isLogRegularAt_comap_ι_iff π (V i) z).2 (hlog _)
  choose L hLS hL using hres
  obtain ⟨J, hJ, hbl⟩ := exists_isNormalizedBlowup_of_opens V hc hd hcov L hL
  refine ⟨J, fun w => ?_, hbl⟩
  obtain ⟨i, hi⟩ := hcov w
  obtain ⟨z, rfl⟩ : w ∈ Set.range (V i).ι := by rw [Scheme.Opens.range_ι]; exact hi
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_stalkIdeal (V i).ι z
  obtain ⟨C, S, hS, hJS⟩ := hLS i z
  refine ⟨C.mapEquiv ψ (hψ π).1.symm, ψ '' S, ?_, by rw [(hψ J).1, hJ i, hJS, Ideal.map_span]⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨v, a, rfl⟩ := hS s hs
  exact ⟨Units.map ψ.toMonoidHom v, a, map_mul ψ _ _⟩

/-- **Theorem 12.1.3 over an F-finite field of characteristic `p`, without integrality.** A scheme
`Y` locally of finite type and quasi-compact over an F-finite field of characteristic `p`, with an
ideal sheaf `π` whose stalks are generated by a nonzerodivisor, that is log regular for `π` on its
support and regular off it, has an ideal sheaf `I'` generated by boundary sections and supported in
the support of `π` whose normalized blowup is regular with simple normal crossings preimage of the
support of `π`. This is `toricResolution_of_isIntegral` with the integral case
`toricResolutionOfLogRegularCharP`. -/
theorem toricResolution_of_charP {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] {π : Y.IdealSheafData}
    (hπ : ∀ y : Y, ∃ a ∈ nonZeroDivisors (Y.presheaf.stalk y), stalkIdeal π y = Ideal.span {a})
    (hlog : ∀ y ∈ (π.support : Set Y), IsLogRegular (Y.presheaf.stalk y) (stalkIdeal π y))
    (hreg : ∀ y ∉ (π.support : Set Y), IsRegularLocalRing (Y.presheaf.stalk y)) :
    ∃ I' : Y.IdealSheafData,
      (∀ y : Y, ∃ S : Set (Y.presheaf.stalk y),
          (∀ g ∈ S, stalkIdeal π y ≤ (Ideal.span {g}).radical) ∧ stalkIdeal I' y = Ideal.span S) ∧
        (I'.support : Set Y) ⊆ π.support ∧
        ∃ (Y' : Scheme.{u}) (f : Y' ⟶ Y), IsNormalizedBlowup f I' ∧ IsRegularScheme Y' ∧
          ∃ E : Y'.IdealSheafData, (E.support : Set Y') = f.base ⁻¹' (π.support : Set Y) ∧
            IsSncDivisor E :=
  let _ := ZMod.algebra k p
  toricResolution_of_isIntegral (ZMod p) k f hπ hlog hreg (toricResolutionOfLogRegularCharP p k hk)

/-- **Theorem 6.5.6 over an F-finite field of characteristic `p`, without integrality.** A scheme
of finite type over an F-finite field of characteristic `p` that is log regular for `π` at every
point has an ideal sheaf generated by boundary sections whose normalized blowup is regular, with
the preimage of the support of `π` the support of an snc divisor. This is
`logRegularResolution_of_isIntegral` with the integral case `logRegularResolutionCharP`. -/
theorem logRegularResolution_of_charP {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    {π : W.IdealSheafData} (hlog : ∀ w : W, IsLogRegular (W.presheaf.stalk w) (stalkIdeal π w)) :
    ∃ J : W.IdealSheafData,
      (∀ w : W, ∃ (C : LogChart (W.presheaf.stalk w) (stalkIdeal π w))
          (S : Set (W.presheaf.stalk w)),
        (∀ g ∈ S, ∃ (v : (W.presheaf.stalk w)ˣ) (a : C.monoid), g = v * C.mono a) ∧
          stalkIdeal J w = Ideal.span S) ∧
      ∃ (W' : Scheme.{u}) (f : W' ⟶ W), IsNormalizedBlowup f J ∧ IsRegularScheme W' ∧
        ∃ E : W'.IdealSheafData, (E.support : Set W') = f.base ⁻¹' (π.support : Set W) ∧
          IsSncDivisor E :=
  let _ := ZMod.algebra k p
  logRegularResolution_of_isIntegral (ZMod p) k f hlog (logRegularResolutionCharP p k hk)

end Singularity
