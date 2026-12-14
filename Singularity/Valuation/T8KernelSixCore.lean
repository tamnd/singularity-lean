/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelSix
import Singularity.Alteration.Basic

/-!
# The cores of the kernel K6 of Target T8

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It states the cores of the kernel K6 of the research note on the open cores C1 and C2 of K6 (Definition 3.0 and Theorems 3.1 and 3.4 of the note), with the fixes of the referee report on that note, and proves the direct reductions between them.

The kernel K6 at `p` (`KernelSix p`, in `Singularity.Valuation.T8KernelSix`) says that, with the hypotheses of box E4, each integral variety of dimension 4 over an algebraically closed field of characteristic `p` has a resolution (`Res_4^iso`). Theorem 3.1 of the note shows that `Res_4^iso` over a field `k` is equivalent to each of three other statements, and Theorem 3.4 splits it into two statements:

* C1^+: a modification `Z` of the spectrum of the local ring of a normal variety of dimension 4 at a closed point, which is an isomorphism over the regular locus and regular off the closed fibre, has a resolution;
* C1^cpt: each integral variety of dimension 4 whose singular locus is proper over `k` has a resolution;
* C1^iso and Q: each integral variety of dimension 4 with finitely many singular points has a resolution, and each integral variety of dimension 4 has a modification with finitely many singular points that is an isomorphism over the regular locus.

The note also has a third form, Ext, on the extension of resolutions of the punctured spectrum. This file does not state it.

The proof that C1^cpt gives K6 uses Theorem 12.10.11 of Volume 9 of the handbook: each integral variety `X` of dimension 4 has a modification `π : Z ⟶ X`, an isomorphism over the regular locus of `X`, whose singular locus lies in a closed subscheme that is proper over `k`. This theorem rests on the theorem of Cossart and Piltant in dimension at most 3 [CP19, Theorem 1.1], so it enters here as the hypothesis `ResolutionAwayFromProperSetFour k`. A resolution `ρ : Y ⟶ Z` of `Z` then gives the resolution `ρ ≫ π` of `X` (`isResolution_comp_of_isIso_restrict`).

The referee report asks that the conclusions of `ResolutionAwayFromProperSetFour` and `FiniteSingularModificationFour` include `topologicalKrullDim Z = 4`. Mathlib does not prove that a proper birational morphism keeps the dimension, and the proof of the converse needs to apply C1^cpt to `Z`. Both definitions here include it.

## Main definitions

* `LocalStrongResolutionOverModificationFour p`: C1^+ at `p` (Definition 3.0, part 1).
* `StrongResolutionProperSingularFour p`: C1^cpt at `p` (Definition 3.0, part 3).
* `StrongResolutionIsolatedFour p`: C1^iso at `p` (Theorem 3.4).
* `ResolutionAwayFromProperSetFour k`: Theorem 12.10.11 of Volume 9 in the form that Theorem 3.1 uses, over one field.
* `FiniteSingularModificationFour k`: the statement Q over one field (Theorem 3.4).
* `KernelSixIffLocalStrongResolutionOverModificationFour p` and `KernelSixIffIsolatedAndFiniteFour p`: Theorems 3.1 and 3.4 of the note, as statements.

## Main results

* `isResolution_comp_of_isIso_restrict`: a resolution of `Z`, composed with a proper morphism `π : Z ⟶ X` of integral schemes that is an isomorphism over the regular locus of `X`, is a resolution of `X`.
* `strongResolutionProperSingularFour_of_kernelSix`: K6 gives C1^cpt.
* `kernelSix_of_strongResolutionProperSingularFour`: C1^cpt and Theorem 12.10.11 give K6.
* `kernelSix_iff_strongResolutionProperSingularFour`: with Theorem 12.10.11 as a hypothesis, K6 holds if and only if C1^cpt holds.
* `strongResolutionIsolatedFour_of_kernelSix` and `kernelSix_of_strongResolutionIsolatedFour`: K6 gives C1^iso, and C1^iso and Q give K6.

## What is not proved

* K6, C1^+, C1^cpt, C1^iso and Q are open for each prime `p`.
* Theorem 12.10.11 is not in the library. It is the hypothesis of `kernelSix_of_strongResolutionProperSingularFour`.
* Theorems 3.1 and 3.4 of the note are stated, not proved. The equivalence of K6 with C1^+ needs the spreading out of EGA IV, Section 8, flat base change to a local ring and the compactification of Nagata. The direction from K6 to Q needs that a resolution of a variety of dimension 4 has dimension 4. Mathlib has none of these.

## References

* The handbook, Volume 9, Theorem 12.10.11 and Section 12.17.
* The research note on the open cores C1 and C2 of K6, Definition 3.0 and Theorems 3.1 and 3.4, and its referee report, Section 7.
* [CP19] V. Cossart, O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019), Theorem 1.1.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity.T8KernelSix

open Singularity.Reduction

/-! ### The statements -/

section Statements

/-- **C1^+ at `p`** (Definition 3.0, part 1, of the research note on the cores of K6). With the hypotheses of K6, let `X` be a normal integral variety of dimension 4 over an algebraically closed field of characteristic `p`, let `x` be a closed point of `X`, and let `B` be the local ring of `X` at `x`. Let `π : Z ⟶ Spec B` be a proper morphism from an integral scheme, an isomorphism over the regular locus of `Spec B`, such that `Z` is regular at each point that does not lie over the closed point. Then `Z` has a resolution.

The morphism `π` is birational, because `Z` is integral and `π` is an isomorphism over a nonempty open set. Here normal means that each local ring of `X` is integrally closed. This statement is open. -/
def LocalStrongResolutionOverModificationFour (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X], topologicalKrullDim X = 4 →
      (∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y)) → ∀ x : X, IsClosed ({x} : Set X) →
      ∀ (Z : Scheme.{u}) [IsIntegral Z] (π : Z ⟶ Spec (X.presheaf.stalk x)), IsProper π →
        (∃ U : (Spec (X.presheaf.stalk x)).Opens,
            (U : Set _) = regularLocus (Spec (X.presheaf.stalk x)) ∧ IsIso (π ∣_ U)) →
        (∀ z : Z, π z ≠ IsLocalRing.closedPoint (X.presheaf.stalk x) →
            IsRegularLocalRing (Z.presheaf.stalk z)) →
        ∃ (Y : Scheme.{u}) (ρ : Y ⟶ Z), IsResolution ρ

/-- **C1^cpt at `p`** (Definition 3.0, part 3, of the research note on the cores of K6). With the hypotheses of K6, let `Z` be an integral variety of dimension 4 over an algebraically closed field `k` of characteristic `p` whose singular locus is proper over `k`. Then `Z` has a resolution.

The singular locus is proper over `k` in this sense: it lies in the image of a closed immersion `i : T ⟶ Z` such that `T` is proper over `k`. When `Z` is regular, the empty scheme is such a `T`. This statement is open. -/
def StrongResolutionProperSingularFour (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (Z : Scheme.{u})
      (g : Z ⟶ Spec (.of k)) [IsVariety Z g] [IsIntegral Z], topologicalKrullDim Z = 4 →
      (∃ (T : Scheme.{u}) (i : T ⟶ Z), IsClosedImmersion i ∧ IsProper (i ≫ g) ∧
          (regularLocus Z)ᶜ ⊆ Set.range i.base) →
        ∃ (Y : Scheme.{u}) (π : Y ⟶ Z), IsResolution π

/-- **C1^iso at `p`** (Theorem 3.4 of the research note on the cores of K6). With the hypotheses of K6, each integral variety of dimension 4 over an algebraically closed field of characteristic `p` with finitely many singular points has a resolution.

This is the strong form of Exercise 10 of Section 12.10 of Volume 9: the resolution is an isomorphism over the regular locus. This statement is open. -/
def StrongResolutionIsolatedFour (p : ℕ) : Prop :=
  (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (Z : Scheme.{u})
      (g : Z ⟶ Spec (.of k)) [IsVariety Z g] [IsIntegral Z], topologicalKrullDim Z = 4 →
      (regularLocus Z)ᶜ.Finite → ∃ (Y : Scheme.{u}) (π : Y ⟶ Z), IsResolution π

/-- **Resolution away from a proper set** (Theorem 12.10.11 of Volume 9, in the form that Theorem 3.1 of the research note on the cores of K6 uses). Let `X` be an integral variety of dimension 4 over `k`. Then there is an integral variety `Z` of dimension 4 over `k` and a proper morphism `π : Z ⟶ X` over `k`, an isomorphism over the regular locus of `X`, such that the singular locus of `Z` lies in a closed subscheme of `Z` that is proper over `k`.

Theorem 12.10.11 gives a modification of `X` that is regular away from the fibres over finitely many closed points. These fibres form a closed subscheme that is proper over `k`, so this statement is weaker than Theorem 12.10.11. If Theorem 12.10.11 is stated for normal varieties only, this form for integral varieties follows by normalizing first. The conclusion `topologicalKrullDim Z = 4` is the fix of the referee report: the proof of `kernelSix_of_strongResolutionProperSingularFour` applies C1^cpt to `Z`, and Mathlib does not prove that a proper birational morphism keeps the dimension.

Theorem 12.10.11 rests on the theorem of Cossart and Piltant [CP19, Theorem 1.1]. It is not in the library. -/
def ResolutionAwayFromProperSetFour (k : Type u) [Field k] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X],
    topologicalKrullDim X = 4 →
    ∃ (Z : Scheme.{u}) (g : Z ⟶ Spec (.of k)) (π : Z ⟶ X),
      IsVariety Z g ∧ IsIntegral Z ∧ topologicalKrullDim Z = 4 ∧ π ≫ f = g ∧ IsProper π ∧
      (∃ U : X.Opens, (U : Set X) = regularLocus X ∧ IsIso (π ∣_ U)) ∧
      (∃ (T : Scheme.{u}) (i : T ⟶ Z), IsClosedImmersion i ∧ IsProper (i ≫ g) ∧
          (regularLocus Z)ᶜ ⊆ Set.range i.base)

/-- **The statement Q over `k`** (Theorem 3.4 of the research note on the cores of K6). Each integral variety `X` of dimension 4 over `k` has a proper morphism `π : Z ⟶ X` over `k` from an integral variety `Z` of dimension 4, an isomorphism over the regular locus of `X`, such that `Z` has finitely many singular points.

The conclusion `topologicalKrullDim Z = 4` is the fix of the referee report, as in `ResolutionAwayFromProperSetFour`. The statement `Res_4^iso` over `k` gives Q, and Q is weaker than K6. This statement is open. -/
def FiniteSingularModificationFour (k : Type u) [Field k] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X],
    topologicalKrullDim X = 4 →
    ∃ (Z : Scheme.{u}) (g : Z ⟶ Spec (.of k)) (π : Z ⟶ X),
      IsVariety Z g ∧ IsIntegral Z ∧ topologicalKrullDim Z = 4 ∧ π ≫ f = g ∧ IsProper π ∧
      (∃ U : X.Opens, (U : Set X) = regularLocus X ∧ IsIso (π ∣_ U)) ∧
      (regularLocus Z)ᶜ.Finite

/-- **Theorem 3.1 of the research note on the cores of K6, as a statement.** K6 at `p` holds if and only if C1^+ at `p` holds.

Both statements have the hypotheses of K6, so this follows from Theorem 3.1 of the note, which proves that `Res_4^iso` over `k` is equivalent to C1^+ over `k`, given Theorem 12.10.11. The proof uses the spreading out of EGA IV, Section 8, and the compactification of Nagata, which are not in Mathlib. The referee report finds the proof correct. It is open in the library. -/
def KernelSixIffLocalStrongResolutionOverModificationFour (p : ℕ) : Prop :=
  KernelSix.{u} p ↔ LocalStrongResolutionOverModificationFour.{u} p

/-- **Theorem 3.4 of the research note on the cores of K6, as a statement.** K6 at `p` holds if and only if C1^iso at `p` holds and, with the hypotheses of K6, Q holds over each algebraically closed field of characteristic `p`.

The note proves that `Res_4^iso` over `k` is equivalent to C1^iso and Q over `k`. The direction from C1^iso and Q to K6 is `kernelSix_of_strongResolutionIsolatedFour`. The direction from K6 to Q needs that a resolution of an integral variety of dimension 4 is an integral variety of dimension 4, which is not in Mathlib. It is open in the library. -/
def KernelSixIffIsolatedAndFiniteFour (p : ℕ) : Prop :=
  KernelSix.{u} p ↔ (StrongResolutionIsolatedFour.{u} p ∧
    ((∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], FiniteSingularModificationFour.{u} k))

end Statements

/-! ### A resolution of a modification -/

section Composite

variable {X Y Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- If `π : Z ⟶ X` is an isomorphism over an open set `U` of regular points, then each point of `Z` over `U` is regular: the stalk map of `π` there is an isomorphism. -/
lemma preimage_subset_regularLocus (π : Z ⟶ X) (U : X.Opens) [IsIso (π ∣_ U)]
    (hU : (U : Set X) ⊆ regularLocus X) : π.base ⁻¹' (U : Set X) ⊆ regularLocus Z := by
  intro z hz
  have : IsRegularLocalRing (X.presheaf.stalk (π z)) := hU hz
  have := isIso_stalkMap_of_isIso_restrict π U z hz
  exact IsRegularLocalRing.of_ringEquiv (asIso (π.stalkMap z)).commRingCatIsoToRingEquiv

set_option backward.isDefEq.respectTransparency false in
/-- **A resolution of a modification.** Let `π : Z ⟶ X` be a proper morphism of integral schemes that is an isomorphism over the regular locus `U` of `X`, and let `ρ : Y ⟶ Z` be a resolution of `Z`. Then `ρ ≫ π` is a resolution of `X`.

1. `Y` is regular, and `ρ ≫ π` is proper.
2. The points of `Z` over `U` are regular, because the stalk maps of `π` there are isomorphisms. So `ρ` is an isomorphism over the preimage of `U`, and `ρ ≫ π` is an isomorphism over `U`.
3. Let `G` be a nonempty open set of `Y`. It meets the preimage of the regular locus `V` of `Z`, and `ρ` maps the open set `G ∩ ρ⁻¹(V)` onto an open set of `Z`, since `ρ` is an isomorphism over `V`. The generic point of `X` is regular, so the preimage of `U` in `Z` is a nonempty open set. The scheme `Z` is irreducible, so the two open sets meet, and `G` meets the preimage of `U` in `Y`. -/
theorem isResolution_comp_of_isIso_restrict [IsIntegral X] [IsIntegral Z] (π : Z ⟶ X)
    [IsProper π] (U : X.Opens) (hU : (U : Set X) = regularLocus X) [IsIso (π ∣_ U)]
    {ρ : Y ⟶ Z} (hρ : IsResolution ρ) : IsResolution (ρ ≫ π) := by
  obtain ⟨V, hV, hisoV⟩ := hρ.isIso_over
  have hsub : π ⁻¹ᵁ U ≤ V := fun z hz => by
    rw [← SetLike.mem_coe, hV]
    exact preimage_subset_regularLocus π U hU.le hz
  have := hρ.proper
  refine ⟨hρ.regular, inferInstance, ⟨U, hU, ?_⟩, ?_⟩
  · have : IsIso (ρ ∣_ π ⁻¹ᵁ U) := isIso_restrict_of_le ρ hsub
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' this inferInstance
  · rw [← hU]
    refine dense_iff_inter_open.mpr fun G hG hGne => ?_
    obtain ⟨y₁, hy₁G, hy₁V⟩ := dense_iff_inter_open.mp hρ.dense G hG hGne
    -- The map `ρ` on the preimage of `V` is an open immersion.
    let e : (ρ ⁻¹ᵁ V : Scheme.{u}) ⟶ Z := (ρ ⁻¹ᵁ V).ι ≫ ρ
    have : IsOpenImmersion e := by
      rw [show e = (ρ ∣_ V) ≫ V.ι from (morphismRestrict_ι ρ V).symm]
      infer_instance
    let S : Set Z := e.base '' ((ρ ⁻¹ᵁ V).ι.base ⁻¹' G)
    have hS : IsOpen S := e.isOpenEmbedding.isOpenMap _ (hG.preimage (ρ ⁻¹ᵁ V).ι.continuous)
    have hy₁V' : ρ y₁ ∈ V := by rw [← SetLike.mem_coe, hV]; exact hy₁V
    have hSne : S.Nonempty := ⟨e ⟨y₁, hy₁V'⟩, ⟨y₁, hy₁V'⟩, hy₁G, rfl⟩
    -- The preimage of `U` in `Z` is not empty.
    have hgen : genericPoint X ∈ U := by
      rw [← SetLike.mem_coe, hU]; exact IsResolution.genericPoint_mem_regularLocus
    obtain ⟨w, hw⟩ := (π ∣_ U).surjective ⟨genericPoint X, hgen⟩
    have hUne : (π.base ⁻¹' (U : Set X)).Nonempty := by
      refine ⟨w.1, ?_⟩
      show π w.1 ∈ U
      rw [← morphismRestrict_base_coe, hw]
      exact hgen
    obtain ⟨_, ⟨v, hvG, rfl⟩, hvU⟩ :=
      nonempty_preirreducible_inter hS (U.isOpen.preimage π.continuous) hSne hUne
    exact ⟨v.1, hvG, hvU⟩

end Composite

/-! ### The reductions -/

section Reductions

/-- **K6 gives C1^cpt.** K6 resolves each integral variety of dimension 4, so it resolves those whose singular locus is proper over the field. -/
theorem strongResolutionProperSingularFour_of_kernelSix {p : ℕ} (h : KernelSix.{u} p) :
    StrongResolutionProperSingularFour.{u} p :=
  fun hLU hreg k _ _ _ Z g _ _ hZ _ => h hLU hreg k Z g hZ

/-- **C1^cpt gives K6** (the direction from C1^cpt to `Res_4^iso` of Theorem 3.1 of the research note on the cores of K6). Let `X` be an integral variety of dimension 4. Theorem 12.10.11, the hypothesis `h`, gives a modification `π : Z ⟶ X`, an isomorphism over the regular locus of `X`, such that `Z` is an integral variety of dimension 4 whose singular locus is proper over the field. C1^cpt gives a resolution `ρ` of `Z`, and `ρ ≫ π` is a resolution of `X`. -/
theorem kernelSix_of_strongResolutionProperSingularFour {p : ℕ}
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
      ResolutionAwayFromProperSetFour.{u} k)
    (hS : StrongResolutionProperSingularFour.{u} p) : KernelSix.{u} p := by
  intro hLU hreg k _ _ _ X f _ _ hX
  obtain ⟨Z, g, π, hZv, hZi, hZ4, -, hπ, ⟨U, hU, hiso⟩, hT⟩ := h k X f hX
  obtain ⟨Y, ρ, hρ⟩ := @hS hLU hreg k _ _ _ Z g hZv hZi hZ4 hT
  exact ⟨Y, ρ ≫ π, isResolution_comp_of_isIso_restrict π U hU hρ⟩

/-- **K6 is C1^cpt** (Theorem 3.1 of the research note on the cores of K6, the equivalence of `Res_4^iso` and C1^cpt). With Theorem 12.10.11 as the hypothesis `h`, K6 at `p` holds if and only if C1^cpt at `p` holds. -/
theorem kernelSix_iff_strongResolutionProperSingularFour {p : ℕ}
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
      ResolutionAwayFromProperSetFour.{u} k) :
    KernelSix.{u} p ↔ StrongResolutionProperSingularFour.{u} p :=
  ⟨strongResolutionProperSingularFour_of_kernelSix, kernelSix_of_strongResolutionProperSingularFour h⟩

/-- **K6 gives C1^iso.** K6 resolves each integral variety of dimension 4, so it resolves those with finitely many singular points. -/
theorem strongResolutionIsolatedFour_of_kernelSix {p : ℕ} (h : KernelSix.{u} p) :
    StrongResolutionIsolatedFour.{u} p :=
  fun hLU hreg k _ _ _ Z g _ _ hZ _ => h hLU hreg k Z g hZ

/-- **C1^iso and Q give K6** (the direction from C1^iso and Q to `Res_4^iso` of Theorem 3.4 of the research note on the cores of K6). Let `X` be an integral variety of dimension 4. Q gives a modification `π : Z ⟶ X`, an isomorphism over the regular locus of `X`, such that `Z` is an integral variety of dimension 4 with finitely many singular points. C1^iso gives a resolution `ρ` of `Z`, and `ρ ≫ π` is a resolution of `X`. -/
theorem kernelSix_of_strongResolutionIsolatedFour {p : ℕ}
    (hQ : (∀ n ≤ 4, LocalUniformizationInDim.{u} p n) → RegularModificationInDim.{u} p 4 →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], FiniteSingularModificationFour.{u} k)
    (hI : StrongResolutionIsolatedFour.{u} p) : KernelSix.{u} p := by
  intro hLU hreg k _ _ _ X f _ _ hX
  obtain ⟨Z, g, π, hZv, hZi, hZ4, -, hπ, ⟨U, hU, hiso⟩, hfin⟩ := hQ hLU hreg k X f hX
  obtain ⟨Y, ρ, hρ⟩ := @hI hLU hreg k _ _ _ Z g hZv hZi hZ4 hfin
  exact ⟨Y, ρ ≫ π, isResolution_comp_of_isIso_restrict π U hU hρ⟩

end Reductions

end Singularity.T8KernelSix
