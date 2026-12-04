/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.OpenCasePatchFund4
import Singularity.Scheme.Reduction

/-!
# The kernel K6 of box E4 of Target T8

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It states the kernel K6, the core of box E4, and proves that box E4 is equivalent to K6. The source is Section 12.7 of Volume 9 of the handbook, Proposition 12.7.4 and Remark 12.7.5, item 5, and Section 5.1 of the research note on K6.

Box E4 is `Singularity.StrongResolutionOfRegularModificationFour`. At a prime `p` it says: if local uniformization holds in each transcendence degree at most 4 over all fields of characteristic `p`, and each integral variety of dimension 4 over each algebraically closed field of characteristic `p` has a regular modification (`Res_4^pr`), then each variety of dimension at most 4 over each algebraically closed field of characteristic `p` has a resolution.

The kernel K6 at `p` (`KernelSix p`) has the same hypotheses. Its conclusion is `Res_4^iso`: each integral variety of dimension 4 over each algebraically closed field of characteristic `p` has a resolution. A variety need not be integral, and it can have components of dimension at most 3. Proposition 12.7.4 shows that these two cases add nothing. The reduction to integral varieties (Proposition 1.3.3 of Volume 9) treats the first case, and the theorem of Cossart and Piltant in dimension at most 3 [CP19, Theorem 1.1] treats the second case. In Lean the second case is the hypothesis `h3 : ∀ p, p.Prime → ResolutionInDimAlgClosed p 3`. The library does not prove `h3`.

K6 does not ask that the variety is quasi-projective. So it contains the problem of how to glue local resolutions on a variety that is not quasi-projective. This is the statement C2 below.

## Main definitions

* `KernelSix p`: the kernel K6 at `p` (Remark 12.7.5, item 5).
* `KernelSixAllFields p`: K6 over each field of characteristic `p`, with the hypothesis `Res_4^pr` over that field. The relations after Conjecture 12.1.11 of the handbook use this form.
* `KernelSixRegularBase p`: K6 for the integral varieties of dimension 4 that have a proper birational morphism to a regular variety (`K6^reg`, Section 1.3 of the research note).
* `LocalStrongResolutionFour p`: the local core C1, K6 for the local ring of a normal variety of dimension 4 at a closed point.
* `StrongResolutionGlueFour p`: the gluing core C2, resolutions on the members of a finite open cover of an integral variety of dimension 4 give a resolution of the variety.

## Main results

* `exists_resolution_of_integral`: the reduction to integral varieties over one field.
* `reductionToIntegralAlgClosed`: the reduction to integral varieties over the algebraically closed fields of characteristic `p`.
* `kernelSix_of_strongResolutionOfRegularModificationFour`: box E4 gives K6 at each prime.
* `strongResolutionOfRegularModificationFour_of_kernelSix`: K6 at each prime and `h3` give box E4.
* `strongResolutionOfRegularModificationFour_iff_kernelSix`: with `h3`, box E4 holds if and only if K6 holds at each prime.
* `kernelSix_of_kernelSixAllFields`, `kernelSixRegularBase_of_kernelSix` and `strongResolutionGlueFour_of_kernelSix`: the direct relations between the named statements.

## What is not proved

* K6, `KernelSixAllFields`, `KernelSixRegularBase`, C1 and C2 are open for each prime `p`.
* Proposition 1.3 of the research note says that `KernelSixRegularBase p` and the theorem of Cossart and Piltant give the kernel K1, `WeakPrincipalizationFour k`, over each algebraically closed field `k` of characteristic `p`. The proof blows up an ideal sheaf on a regular scheme. Mathlib has no blowup of a scheme along an ideal sheaf, so this file does not state or prove Proposition 1.3.
* Theorem 4.1 of the research note says that, with the hypotheses of K6, K6 holds if and only if C1 and C2 hold. The direction from K6 to C1 uses flat base change to a local ring, and the direction from C1 and C2 to K6 uses the spreading out of EGA IV, Section 8, and the theorem of Cossart and Piltant for local schemes. Mathlib has none of these, so this file proves only the direction from K6 to C2, which is direct.

## References

* The handbook, Volume 9, Section 12.7: Definition 12.7.1, Proposition 12.7.4 and Remark 12.7.5.
* [CP19] V. Cossart, O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019), Theorem 1.1.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Singularity.T8KernelSix

open Singularity.Reduction Singularity.Components

/-! ### The statements -/

section Statements

/-- **The kernel K6 at `p`** (Volume 9, Remark 12.7.5, item 5). If local uniformization holds in each transcendence degree at most 4 over all fields of characteristic `p`, and each integral variety of dimension 4 over each algebraically closed field of characteristic `p` has a regular modification (`Res_4^pr`), then each integral variety of dimension 4 over each algebraically closed field of characteristic `p` has a resolution (`Res_4^iso`).

The hypotheses are the hypotheses of box E4, `StrongResolutionOfRegularModificationFour`. The conclusion asks only for integral varieties of dimension 4. This statement is open. -/
def KernelSix (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X], topologicalKrullDim X = 4 →
        ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- **K6 over each field of characteristic `p`.** If local uniformization holds in each transcendence degree at most 4 over all fields of characteristic `p`, then for each field `k` of characteristic `p` the following holds. If each integral variety of dimension 4 over `k` has a regular modification, then each integral variety of dimension 4 over `k` has a resolution.

The hypothesis `Res_4^pr` is over the field `k` only. The relations after Conjecture 12.1.11 of Volume 9 use this statement. It is open. -/
def KernelSixAllFields (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → ∀ (k : Type u) [Field k] [CharP k p],
    (∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X],
      topologicalKrullDim X = 4 → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsRegularModification π) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X],
      topologicalKrullDim X = 4 → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- **K6 on a regular base** (`K6^reg`, Section 1.3 of the research note on K6). This is K6 for the integral varieties `X` of dimension 4 that have a proper birational morphism `g : X ⟶ U` over `k` to a regular variety `U`. Here birational means that `g` is an isomorphism over a nonempty open set of `U` whose preimage is dense in `X`. The blowup of an ideal sheaf on a regular variety of dimension 4 is such an `X`.

Proposition 1.3 of the research note says that this statement, with the theorem of Cossart and Piltant, gives the kernel K1. This statement is open. -/
def KernelSixRegularBase (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X], topologicalKrullDim X = 4 →
      ∀ (U : Scheme.{u}) (fU : U ⟶ Spec (.of k)) [IsVariety U fU], IsRegularScheme U →
      ∀ g : X ⟶ U, g ≫ fU = f → IsProper g →
        (∃ O : U.Opens, (O : Set U).Nonempty ∧ IsIso (g ∣_ O) ∧ Dense (g.base ⁻¹' (O : Set U))) →
          ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- **The local core C1** (Section 4 of the research note on K6). With the hypotheses of K6, let `X` be a normal integral variety of dimension 4 over an algebraically closed field of characteristic `p`, and let `x` be a closed point of `X`. Then the spectrum of the local ring of `X` at `x` has a resolution: a proper morphism `π : Y ⟶ Spec 𝒪_{X,x}` with `Y` regular, an isomorphism over the regular locus, such that the preimage of the regular locus is dense.

Here normal means that each local ring of `X` is integrally closed. This statement is open. -/
def LocalStrongResolutionFour (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X], topologicalKrullDim X = 4 →
      (∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y)) → ∀ x : X, IsClosed ({x} : Set X) →
        ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (X.presheaf.stalk x)), IsResolution π

/-- **The gluing core C2** (`Glue_4`, Section 4 of the research note on K6). With the hypotheses of K6, let `X` be an integral variety of dimension 4 over an algebraically closed field of characteristic `p`, and let `W` be a finite open cover of `X` such that each `W i` has a resolution. Then `X` has a resolution.

The variety `X` need not be quasi-projective. This statement is open. -/
def StrongResolutionGlueFour (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X], topologicalKrullDim X = 4 →
      ∀ (ι : Type u) [Finite ι] (W : ι → X.Opens), ⨆ i, W i = ⊤ →
        (∀ i, ∃ (Y : Scheme.{u}) (π : Y ⟶ (W i).toScheme), IsResolution π) →
          ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

end Statements

/-! ### The reduction to integral varieties over one field -/

section Reduction

set_option backward.isDefEq.respectTransparency false in
/-- **The reduction to integral varieties over one field.** Let `k` be a field. If each integral variety of dimension at most `n` over `k` has a resolution, then each variety of dimension at most `n` over `k` has a resolution.

The proof is the proof of `Singularity.Reduction.reductionToIntegral` (Proposition 1.3.3 of Volume 9), which uses one field at a time. Resolve each irreducible component of `X`, and let `Y` be the disjoint union of the resolutions. Then the map `Y ⟶ X` is a resolution of `X`. -/
theorem exists_resolution_of_integral {k : Type u} [Field k] {n : ℕ}
    (hint : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X],
      topologicalKrullDim X ≤ n → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π := by
  have := IsVariety.reduced (f := f)
  have := IsVariety.finiteType (f := f)
  have := IsVariety.quasiCompact (f := f)
  have := IsVariety.separated (f := f)
  have : IsNoetherian X := isNoetherian_of_isVariety f
  let σ := (irreducibleComponents X : Set (Set X))
  have : Finite σ := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  let Xc : σ → Scheme.{u} := fun Z => X.irreducibleComponent Z.1 Z.2
  let j : ∀ Z : σ, Xc Z ⟶ X := fun Z => X.irreducibleComponentι Z.1 Z.2
  have hvar : ∀ Z : σ, IsVariety (Xc Z) (j Z ≫ f) := fun Z =>
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hdim : ∀ Z : σ, topologicalKrullDim (Xc Z) ≤ n := fun Z =>
    ((j Z).isClosedEmbedding.isInducing.topologicalKrullDim_le).trans hX
  have hres : ∀ Z : σ, ∃ (Y : Scheme.{u}) (π : Y ⟶ Xc Z), IsResolution π := fun Z =>
    @hint (Xc Z) (j Z ≫ f) (hvar Z) inferInstance (hdim Z)
  choose Yc πc hπ using hres
  have : ∀ Z, IsProper (πc Z) := fun Z => (hπ Z).proper
  let π : (∐ Yc : Scheme.{u}) ⟶ X := Sigma.desc fun Z => πc Z ≫ j Z
  have hπapp : ∀ Z (y : Yc Z), π (Sigma.ι Yc Z y) = j Z (πc Z y) := fun Z y => by
    rw [sigmaDesc_apply]; rfl
  -- The open sets over which the components are isomorphic to `X`.
  let W : σ → X.Opens := fun Z => X.irreducibleComponentOpen Z.1
  have hjW : ∀ Z, IsIso (j Z ∣_ W Z) := fun Z =>
    isIso_irreducibleComponentι_restrict X Z.1 Z.2 (W Z) le_rfl
  have hWrange : ∀ Z x, x ∈ W Z → ∃ x', j Z x' = x := fun Z x hx => by
    have : x ∈ Set.range (j Z) := by
      rw [range_irreducibleComponentι]; exact irreducibleComponentOpen_subset X Z.1 hx
    exact this
  have hstalk : ∀ Z (x' : Xc Z), j Z x' ∈ W Z →
      (IsRegularLocalRing (X.presheaf.stalk (j Z x')) ↔
        IsRegularLocalRing ((Xc Z).presheaf.stalk x')) := fun Z x' hx => by
    have := hjW Z
    have := isIso_stalkMap_of_isIso_restrict (j Z) (W Z) x' hx
    let e := (asIso ((j Z).stalkMap x')).commRingCatIsoToRingEquiv
    exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e,
      fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩
  have hother : ∀ Z Z' (x' : Xc Z'), j Z' x' ∈ W Z → Z' = Z := fun Z Z' x' hx => by
    by_contra hne
    refine hx ⟨Z'.1, ⟨Z'.2, fun h => hne (Subtype.ext h)⟩, ?_⟩
    have : j Z' x' ∈ Set.range (j Z') := ⟨x', rfl⟩
    rwa [range_irreducibleComponentι] at this
  -- The regular loci of the components and their resolutions.
  choose UZ hUZ hisoZ using fun Z => (hπ Z).isIso_over
  have hO : ∀ Z, ∃ t : Set X, IsOpen t ∧ j Z ⁻¹' t = UZ Z := fun Z =>
    (j Z).isClosedEmbedding.isInducing.isOpen_iff.mp (UZ Z).isOpen
  choose O hOo hjO using hO
  let V : σ → X.Opens := fun Z => ⟨O Z, hOo Z⟩ ⊓ W Z
  have hmemU : ∀ Z (x' : Xc Z), x' ∈ UZ Z ↔ j Z x' ∈ O Z := fun Z x' => by
    rw [← SetLike.mem_coe, ← hjO Z]; rfl
  have hR : ∀ x : X, x ∈ regularLocus X ↔ ∃ Z, x ∈ V Z := by
    intro x
    constructor
    · intro hx
      have : IsRegularLocalRing (X.presheaf.stalk x) := hx
      have := Singularity.Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
      obtain ⟨Z0, hZ0, hxZ0⟩ := exists_mem_irreducibleComponents x
      let Z : σ := ⟨Z0, hZ0⟩
      have hxW : x ∈ W Z := mem_irreducibleComponentOpen X Z0 fun Z' hZ' hx' =>
        eq_of_mem_of_isDomain hZ' hZ0 hx' hxZ0
      obtain ⟨x', rfl⟩ := hWrange Z x hxW
      have hreg : x' ∈ UZ Z := by
        rw [← SetLike.mem_coe, hUZ Z]
        exact (hstalk Z x' hxW).mp hx
      exact ⟨Z, (hmemU Z x').mp hreg, hxW⟩
    · rintro ⟨Z, hxO, hxW⟩
      obtain ⟨x', rfl⟩ := hWrange Z x hxW
      have hreg : x' ∈ UZ Z := (hmemU Z x').mpr hxO
      rw [← SetLike.mem_coe, hUZ Z] at hreg
      exact (hstalk Z x' hxW).mpr hreg
  refine ⟨∐ Yc, π, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- `Y` is regular.
    intro y
    obtain ⟨Z, y', rfl⟩ := exists_sigmaι_eq y
    have := (hπ Z).regular y'
    let e := (asIso ((Sigma.ι Yc Z).stalkMap y')).commRingCatIsoToRingEquiv
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · -- `π` is proper.
    have : LocallyOfFiniteType (Sigma.desc fun Z => πc Z ≫ j Z ≫ f) :=
      IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFiniteType) fun Z => inferInstance
    have : IsLocallyNoetherian (∐ Yc : Scheme.{u}) :=
      LocallyOfFiniteType.isLocallyNoetherian (Sigma.desc fun Z => πc Z ≫ j Z ≫ f)
    exact isProper_sigmaDesc _
  · -- `π` is an isomorphism over the regular locus.
    refine ⟨⨆ Z, V Z, ?_, isIso_restrict_iSup π V fun Z => ?_⟩
    · ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe]
      exact (hR x).symm
    have := hisoZ Z
    have : IsIso (j Z ∣_ V Z) :=
      isIso_irreducibleComponentι_restrict X Z.1 Z.2 (V Z) inf_le_right
    have hA : j Z ⁻¹ᵁ V Z ≤ UZ Z := fun x' hx' => (hmemU Z x').mpr hx'.1
    have : IsIso (πc Z ∣_ j Z ⁻¹ᵁ V Z) := isIso_restrict_of_le (πc Z) hA
    have hg : IsIso ((πc Z ≫ j Z) ∣_ V Z) := by
      rw [morphismRestrict_comp]; infer_instance
    have hsurj : Surjective (Sigma.ι Yc Z ∣_ π ⁻¹ᵁ V Z) := by
      refine ⟨fun v => ?_⟩
      obtain ⟨Z', y', hy'⟩ := exists_sigmaι_eq v.1
      have hv : π (Sigma.ι Yc Z' y') ∈ V Z := by rw [hy']; exact v.2
      rw [hπapp] at hv
      have hZ := (hother Z Z' (πc Z' y') hv.2).symm
      subst hZ
      refine ⟨⟨y', show _ ∈ V Z by rw [hy']; exact v.2⟩, ?_⟩
      apply Subtype.ext
      exact (morphismRestrict_base_coe _ _ _).trans hy'
    have : IsIso (Sigma.ι Yc Z ∣_ π ⁻¹ᵁ V Z) :=
      (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
    have hg' : IsIso ((Sigma.ι Yc Z ≫ π) ∣_ V Z) := by
      rw [show Sigma.ι Yc Z ≫ π = πc Z ≫ j Z from Sigma.ι_comp_desc _ _]
      exact hg
    rw [morphismRestrict_comp] at hg'
    exact IsIso.of_isIso_comp_left (Sigma.ι Yc Z ∣_ π ⁻¹ᵁ V Z) (π ∣_ V Z)
  · -- The preimage of the regular locus is dense.
    refine dense_iff_inter_open.mpr fun G hG ⟨y, hy⟩ => ?_
    obtain ⟨Z, y₀, rfl⟩ := exists_sigmaι_eq y
    let G' : Set (Yc Z) := Sigma.ι Yc Z ⁻¹' G
    have hG' : IsOpen G' := hG.preimage (Sigma.ι Yc Z).continuous
    obtain ⟨y₁, hy₁G, hy₁R⟩ := dense_iff_inter_open.mp (hπ Z).dense G' hG' ⟨y₀, hy⟩
    have hy₁U : πc Z y₁ ∈ UZ Z := by rw [← SetLike.mem_coe, hUZ Z]; exact hy₁R
    have := hisoZ Z
    let T : Set (πc Z ⁻¹ᵁ UZ Z) := (πc Z ⁻¹ᵁ UZ Z).ι ⁻¹' G'
    let S : Set (Xc Z) := (UZ Z).ι '' ((πc Z ∣_ UZ Z) '' T)
    have hS : IsOpen S := (UZ Z).ι.isOpenEmbedding.isOpenMap _
      ((πc Z ∣_ UZ Z).isOpenEmbedding.isOpenMap _
        (hG'.preimage (πc Z ⁻¹ᵁ UZ Z).ι.continuous))
    have hSne : S.Nonempty := ⟨_, ⟨_, ⟨⟨y₁, hy₁U⟩, hy₁G, rfl⟩, rfl⟩⟩
    obtain ⟨x₀, hx₀, hx₀W⟩ := nonempty_irreducibleComponentOpen Z.2
    obtain ⟨x₀', rfl⟩ := hWrange Z x₀ hx₀W
    have hWne : ((j Z) ⁻¹' (W Z : Set X)).Nonempty := ⟨x₀', hx₀W⟩
    obtain ⟨x, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hxW⟩ := nonempty_preirreducible_inter hS
      ((W Z).isOpen.preimage (j Z).continuous) hSne hWne
    have hux : (UZ Z).ι ((πc Z ∣_ UZ Z) u) = πc Z u.1 := morphismRestrict_base_coe _ _ _
    rw [hux] at hxW
    have hU' : πc Z u.1 ∈ UZ Z := by rw [← hux]; exact ((πc Z ∣_ UZ Z) u).2
    refine ⟨Sigma.ι Yc Z u.1, hu, ?_⟩
    show π (Sigma.ι Yc Z u.1) ∈ regularLocus X
    rw [hπapp, hR]
    exact ⟨Z, (hmemU Z _).mp hU', hxW⟩

/-- **The reduction to integral varieties over algebraically closed fields.** If each integral variety of dimension at most `n` over each algebraically closed field of characteristic `p` has a resolution, then `ResolutionInDimAlgClosed p n` holds. This is `Singularity.Reduction.reductionToIntegral` for the algebraically closed fields only. -/
theorem reductionToIntegralAlgClosed (p n : ℕ)
    (hint : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X], topologicalKrullDim X ≤ n →
        ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π) :
    ResolutionInDimAlgClosed.{u} p n :=
  fun k _ _ _ X f _ hX => exists_resolution_of_integral (hint k) X f hX

end Reduction

/-! ### Box E4 is K6 -/

section Equivalence

/-- A dimension at most 4 that is not 4 is at most 3. -/
lemma le_three_of_le_four_of_ne {d : WithBot ℕ∞} (h4 : d ≤ 4) (hne : d ≠ 4) : d ≤ 3 := by
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h4 (by decide)
    | coe m =>
      have hm4 : m ≤ 4 := by simpa using h4
      have hm : m ≠ 4 := by rintro rfl; exact hne rfl
      have hm3 : m ≤ 3 := by omega
      simpa using hm3

/-- **Box E4 gives K6.** The conclusion of box E4 is a resolution of each variety of dimension at most 4. An integral variety of dimension 4 is such a variety. -/
theorem kernelSix_of_strongResolutionOfRegularModificationFour
    (h : StrongResolutionOfRegularModificationFour.{u}) {p : ℕ} (hp : p.Prime) :
    KernelSix.{u} p :=
  fun hLU hreg k _ _ _ X f _ _ hX => h p hp hLU hreg k X f hX.le

/-- **K6 gives box E4** (Volume 9, Proposition 12.7.4 and Remark 12.7.5, item 5). Let `X` be a variety of dimension at most 4 over an algebraically closed field of characteristic `p`. By the reduction to integral varieties, it is enough to resolve each irreducible component of `X`. A component of dimension 4 has a resolution by K6, and a component of dimension at most 3 has a resolution by `h3`, the theorem of Cossart and Piltant [CP19, Theorem 1.1]. -/
theorem strongResolutionOfRegularModificationFour_of_kernelSix
    (h3 : ∀ p : ℕ, p.Prime → ResolutionInDimAlgClosed.{u} p 3)
    (h : ∀ p : ℕ, p.Prime → KernelSix.{u} p) :
    StrongResolutionOfRegularModificationFour.{u} := by
  intro p hp hLU hreg
  refine reductionToIntegralAlgClosed p 4 fun k _ _ _ X f _ _ hX => ?_
  by_cases h4 : topologicalKrullDim X = 4
  · exact h p hp hLU hreg k X f h4
  · exact h3 p hp k X f (le_three_of_le_four_of_ne hX h4)

/-- **Box E4 is K6** (Volume 9, Proposition 12.7.4 and Remark 12.7.5, item 5). With the theorem of Cossart and Piltant in dimension at most 3 as the hypothesis `h3`, box E4 holds if and only if K6 holds at each prime. -/
theorem strongResolutionOfRegularModificationFour_iff_kernelSix
    (h3 : ∀ p : ℕ, p.Prime → ResolutionInDimAlgClosed.{u} p 3) :
    StrongResolutionOfRegularModificationFour.{u} ↔ ∀ p : ℕ, p.Prime → KernelSix.{u} p :=
  ⟨fun h _ hp => kernelSix_of_strongResolutionOfRegularModificationFour h hp,
    strongResolutionOfRegularModificationFour_of_kernelSix h3⟩

end Equivalence

/-! ### Relations between the named statements -/

section Relations

/-- **K6 over each field gives K6.** Over an algebraically closed field `k`, the hypothesis `Res_4^pr` over `k` is a part of `RegularModificationInDim p 4`. -/
theorem kernelSix_of_kernelSixAllFields {p : ℕ} (h : KernelSixAllFields.{u} p) :
    KernelSix.{u} p :=
  fun hLU hreg k _ _ _ X f _ _ hX =>
    h hLU k (fun X' f' _ _ hX' => hreg k X' f' hX') X f hX

/-- **K6 gives K6 on a regular base.** K6 resolves each integral variety of dimension 4, so it resolves those that have a proper birational morphism to a regular variety. -/
theorem kernelSixRegularBase_of_kernelSix {p : ℕ} (h : KernelSix.{u} p) :
    KernelSixRegularBase.{u} p :=
  fun hLU hreg k _ _ _ X f _ _ hX _ _ _ _ _ _ _ _ => h hLU hreg k X f hX

/-- **K6 gives the gluing core C2.** K6 resolves each integral variety of dimension 4, so it does not need the resolutions on the open cover. -/
theorem strongResolutionGlueFour_of_kernelSix {p : ℕ} (h : KernelSix.{u} p) :
    StrongResolutionGlueFour.{u} p :=
  fun hLU hreg k _ _ _ X f _ _ hX _ _ _ _ _ => h hLU hreg k X f hX

end Relations

end Singularity.T8KernelSix
