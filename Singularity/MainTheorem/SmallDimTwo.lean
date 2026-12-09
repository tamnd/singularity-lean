/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.LocalUniformization
import Singularity.MainTheorem.SmallDim
import Singularity.Scheme.BlowupSequence

/-!
# Statement M in dimension two

This file proves Steps 1 to 3 of the proof of Proposition 22.3.2 of Volume 10: the weak form of Statement `M_2(k)` of Section 8.3, with monomials in a whole regular system of parameters, from the resolution of excellent surfaces [Lip78] and embedded resolution of curves on regular surfaces [CJS20, Theorem 0.3]. These two theorems are inputs from Appendix A.7.1 and A.7.2(a) of the book. The first is cited. The second is proved in `Singularity.Surface.Embedded.Resolution` (`embeddedResolutionOfCurves`), which imports this file, so the theorems here take it as the hypothesis `hC`, and the files that build on them use the proof.

Let `A ⊆ V` be an affine model of `K/k` with `trdeg_k K = 2`, and let `h ∈ A` be a common multiple of the numerators and denominators of `Ψ`. Lipman's theorem gives a resolution `X₁ ⟶ Spec A`, and embedded resolution gives `X₂ ⟶ X₁` with `X₂` regular on which the preimage of `V(h)` is an snc divisor. At each point of `X₂` the image of `h` then divides a power of the product of a regular system of parameters, and `exists_monomial_of_isIso_over` (Step 3, shared with Corollary 22.2.5) finishes the proof.

## Main definitions

* `LipmanSurfaceResolution`: [Lip78], Appendix A.7.1, for varieties over a field.
* `EmbeddedResolutionOfCurves`: [CJS20, Theorem 0.3 and Corollary 0.4], Appendix A.7.2(a), for integral varieties over a field.

## Main results

* `exists_isIso_comp_restrict`: a composite of two morphisms that are isomorphisms over open sets, the second universally closed, is an isomorphism over an open set.
* `stalkIdeal_radical_le`: the stalk of the radical of an ideal sheaf lies in the radical of the stalk.
* `rankOneMonomializationOver_two`: Proposition 22.3.2 in the weak form, Statement `M_2(k)` for every field `k`.

## Related files

Steps 4 to 6 of the proof of Proposition 22.3.2, the Euclidean algorithm by monomial blowups that brings the monomials down to `rr(V)` members of the regular system of parameters, are in `Singularity.MainTheorem.SmallDimTwoRatRank`, which proves the book's form `rankOneMonomializationRatRankOver_two`.

## References

* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. 107 (1978) 151-207.
* [CJS20] V. Cossart, U. Jannsen and S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, 2020, Theorem 0.3 and Corollary 0.4. arXiv:0905.2191.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- **Resolution of excellent surfaces** [Lip78], Appendix A.7.1 of Volume 10: every reduced excellent Noetherian scheme of dimension at most two has a resolution, a proper birational morphism from a regular scheme that is an isomorphism over the regular locus.

The statement here is the case of varieties over a field (`IsVariety`), which are excellent: Mathlib has no excellent schemes. A resolution is `IsResolution`, whose last condition, that the preimage of the regular locus is dense, is part of birationality. -/
def LipmanSurfaceResolution : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
    topologicalKrullDim X ≤ 2 → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- **Embedded resolution of curves on regular surfaces** [CJS20, Theorem 0.3 and Corollary 0.4], Appendix A.7.2(a) of Volume 10: let `X` be a regular excellent scheme of dimension two and `D ⊆ X` a closed subset of dimension at most one. There is a proper birational morphism `X' → X`, a composite of blowups of closed points, with `X'` regular and the preimage of `D`, with its reduced structure, an snc divisor.

The statement here differs from the book as follows. The scheme `X` is an integral variety over a field (`IsVariety`, `IsIntegral`), which is excellent: Mathlib has no excellent schemes. For such `X` of dimension two, a closed subset has dimension at most one exactly when it is not all of `X`, and this is the hypothesis here. A composite of blowups of closed points is `IsBlowupSequence` whose centers are the reduced closed points: each center is the ideal sheaf of the functions that vanish at a closed point. The sequence starts from the reduced structure on `D`, whose strict transforms the statement does not use. Birational means an isomorphism over a nonempty open set whose preimage is dense. The preimage of `D` with its reduced structure is the ideal sheaf of the functions that vanish on it (`Scheme.IdealSheafData.vanishingIdeal`), and an snc divisor is `IsSncDivisor`. Proposition 22.3.2 uses neither the blowups nor their centers; Proposition 22.3.4 follows the center of a valuation through the blowups. The statement is proved as `embeddedResolutionOfCurves` in `Singularity.Surface.Embedded.Resolution`. -/
def EmbeddedResolutionOfCurves : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [IsIntegral X], IsRegularScheme X → topologicalKrullDim X = 2 →
    ∀ D : TopologicalSpace.Closeds X, (D : Set X) ≠ Set.univ →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ X) (D' B' : X'.IdealSheafData),
        IsBlowupSequence (Scheme.IdealSheafData.vanishingIdeal D)
          (fun W _ E => ∃ (Q : W) (hQ : IsClosed {Q}),
            E = Scheme.IdealSheafData.vanishingIdeal ⟨{Q}, hQ⟩) π D' B' ∧
        IsRegularScheme X' ∧ IsProper π ∧
        (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ Dense (π.base ⁻¹' U)) ∧
        IsSncDivisor (Scheme.IdealSheafData.vanishingIdeal (D.preimage π.continuous))

/-- Let `f : X ⟶ Y` be an isomorphism over an open set `U`, and let `g : Y ⟶ Z` be universally closed and an isomorphism over an open set `V`. If a point `y ∈ U` has `g y ∈ V`, then `f ≫ g` is an isomorphism over an open neighbourhood of `g y`, namely `V` minus the closed set `g(Y \ U)`. -/
theorem exists_isIso_comp_restrict {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [UniversallyClosed g] {U : Y.Opens} [IsIso (f ∣_ U)] {V : Z.Opens} [IsIso (g ∣_ V)] {y : Y}
    (hyU : y ∈ U) (hyV : g y ∈ V) : ∃ W : Z.Opens, g y ∈ W ∧ IsIso ((f ≫ g) ∣_ W) := by
  have hC := g.isClosedMap _ U.isOpen.isClosed_compl
  let W : Z.Opens := V ⊓ ⟨_, hC.isOpen_compl⟩
  have hg : IsIso (g ∣_ W) := Reduction.isIso_restrict_of_le g inf_le_left
  have hf : IsIso (f ∣_ g ⁻¹ᵁ W) :=
    Reduction.isIso_restrict_of_le f fun y' hy' => by_contra fun h => hy'.2 ⟨y', h, rfl⟩
  refine ⟨W, ⟨hyV, ?_⟩, ?_⟩
  · rintro ⟨y', hy', h⟩
    have hy'V : y' ∈ g ⁻¹ᵁ V := show g y' ∈ V from h ▸ hyV
    have := (g ∣_ V).homeomorph.injective (a₁ := ⟨y', hy'V⟩) (a₂ := ⟨y, hyV⟩)
      (Subtype.ext ((morphismRestrict_base_coe g V ⟨y', hy'V⟩).trans
        (h.trans (morphismRestrict_base_coe g V ⟨y, hyV⟩).symm)))
    have hyy : y' = y := Subtype.ext_iff.1 this
    exact hy' (hyy ▸ hyU)
  · rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hf hg

/-- The stalk of the radical of an ideal sheaf lies in the radical of the stalk. -/
theorem stalkIdeal_radical_le {Z : Scheme.{u}} (J : Z.IdealSheafData) (z : Z) :
    stalkIdeal J.radical z ≤ (stalkIdeal J z).radical := by
  obtain ⟨U, hU⟩ := exists_affineOpens_mem z
  rw [stalkIdeal_eq_map_germ _ U hU, stalkIdeal_eq_map_germ _ U hU,
    Scheme.IdealSheafData.radical_ideal]
  exact Ideal.map_radical_le _

/-- **Proposition 22.3.2 of Volume 10, weak form.** Statement `M_2(k)`, from the resolution of excellent surfaces [Lip78] (`LipmanSurfaceResolution`) and embedded resolution of curves on regular surfaces [CJS20, Theorem 0.3] (`EmbeddedResolutionOfCurves`).

The book states Proposition 22.3.2 for an F-finite field `k` of characteristic `p > 0`, in the form of Section 8.3: the elements of `Ψ` become units times Laurent monomials in `rr(V)` members of a regular system of parameters. This theorem is the weak form, with Laurent monomials in a whole regular system of parameters (`RankOneMonomializationOver`), which Steps 1 to 3 of the book's proof give; Steps 4 to 6, which reduce the number of parameters to `rr(V)`, are `RankOneMonomializationOver.ratRank`, and the book's form is `rankOneMonomializationRatRankOver_two`. The proof uses no assumption on `k`, so `k` is any field.

Step 1: in transcendence degree at most one this is Proposition 22.3.1 (`rankOneMonomializationOver_one`). Step 2: Lipman's theorem resolves `X₀ = Spec A` by an integral regular `X₁`, and embedded resolution makes the preimage of `V(h)` on a regular `X₂ ⟶ X₁` an snc divisor, where `h` is a common multiple of the numerators and denominators of `Ψ`. Step 3: at each point of `X₂` the image of `h` lies in the radical of the ideal of the snc divisor, so it divides a power of the product of a regular system of parameters, and `exists_monomial_of_isIso_over` gives the conclusion. -/
theorem rankOneMonomializationOver_two (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (k : Type u) [Field k] :
    RankOneMonomializationOver k 2 := by
  intro K _ _ hKf hK V hV hkV A hA hAV Ψ hΨ
  -- Step 1: transcendence degree at most one is Proposition 22.3.1.
  by_cases h1 : Algebra.trdeg k K ≤ (1 : ℕ)
  · exact rankOneMonomializationOver_one k K hKf h1 V hV hkV A hA hAV Ψ hΨ
  have := hA.2
  have hft : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA.1
  obtain ⟨g, hg0, hΨg⟩ := exists_forall_eq_div_of_dvd (A := A) Ψ hΨ
  -- Step 2: the variety `X₀ = Spec A` of dimension two.
  let f : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : IsVariety (Spec (.of A)) f :=
    ⟨inferInstance, HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hft),
      inferInstance, inferInstance⟩
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have hX : topologicalKrullDim (Spec (.of A)) = 2 := by
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hK.trans_lt Cardinal.natCast_lt_aleph0)
    rw [hm] at hK h1
    norm_cast at hK h1
    rw [show topologicalKrullDim (Spec (.of A)) = ringKrullDim A from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A, ringKrullDim_eq_toENat_trdeg k A,
      ← trdeg_eq_of_isFractionRing k A K, hm, show m = 2 by omega, Cardinal.toENat_nat]
    rfl
  -- Lipman's theorem: a resolution `π₁ : X₁ ⟶ X₀`, with `X₁` integral of dimension two.
  obtain ⟨X₁, π₁, h₁⟩ := hL k _ f hX.le
  obtain ⟨U₁, hU₁, _⟩ := h₁.isIso_over
  have := h₁.proper
  have hd₁ : Dense (π₁.base ⁻¹' U₁) := hU₁ ▸ h₁.dense
  have hU₁ne : (U₁ : Set (Spec (.of A))).Nonempty := by
    have h := interior_compl_regularLocus_of_isReduced (Spec (.of A))
    rw [interior_eq_empty_iff_dense_compl, compl_compl] at h
    exact hU₁ ▸ h.nonempty
  have : IsIntegral X₁ := isIntegral_of_isIso_over π₁ U₁ hU₁ne hd₁ h₁.regular
  have : IsVariety X₁ (π₁ ≫ f) :=
    ⟨isReduced_of_isRegularScheme h₁.regular, inferInstance, inferInstance, inferInstance⟩
  have : LocallyOfFiniteType (π₁ ≫ f) := IsVariety.finiteType
  have : Nonempty (π₁ ⁻¹ᵁ U₁) := hd₁.nonempty.to_subtype
  have : Nonempty U₁ := hU₁ne.to_subtype
  have hX₁ : topologicalKrullDim X₁ = 2 := by
    rw [← topologicalKrullDim_opens_eq (π₁ ≫ f) (π₁ ⁻¹ᵁ U₁),
      IsHomeomorph.topologicalKrullDim_eq _ (π₁ ∣_ U₁).homeomorph.isHomeomorph,
      topologicalKrullDim_opens_eq f U₁, hX]
  -- The ideal sheaf `I` of `h` on `X₀`; its preimage on `X₁` is not all of `X₁`.
  let g' : Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv g
  have hg' : g' ≠ 0 := fun h0 => hg0 (by
    rw [← Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of A)) g]
    exact (congrArg _ h0).trans (map_zero _))
  let I : (Spec (.of A)).IdealSheafData := .ofIdealTop (Ideal.span {g'})
  have hD : ((I.comap π₁).support : Set X₁) ≠ Set.univ := by
    obtain ⟨x, hxU, hxg⟩ := nonempty_preirreducible_inter U₁.isOpen
      ((Spec (.of A)).basicOpen g').isOpen hU₁ne
      ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 ((basicOpen_eq_bot_iff g').not.2 hg'))
    obtain ⟨y, hy⟩ := (π₁ ∣_ U₁).homeomorph.surjective ⟨x, hxU⟩
    intro h
    have hyD : y.1 ∈ ((I.comap π₁).support : Set X₁) := h ▸ Set.mem_univ _
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton, ← morphismRestrict_base_coe] at hyD
    exact hyD (congrArg Subtype.val hy ▸ hxg)
  -- Embedded resolution: `π₂ : X₂ ⟶ X₁` with `X₂` regular and the preimage of `V(h)` snc.
  obtain ⟨X₂, π₂, -, -, -, hreg₂, _, ⟨U₂, hU₂, _, hd₂⟩, hsnc⟩ :=
    hC k X₁ (π₁ ≫ f) h₁.regular hX₁ _ hD
  have : IsIntegral X₂ := isIntegral_of_isIso_over π₂ U₂ hU₂ hd₂ hreg₂
  obtain ⟨y, hy₂, hy₁⟩ := hd₁.inter_open_nonempty U₂ U₂.isOpen hU₂
  obtain ⟨W, hW, _⟩ := exists_isIso_comp_restrict π₂ π₁ hy₂ hy₁
  -- Step 3: the image of `h` divides a monomial at each point of `X₂`.
  refine exists_monomial_of_isIso_over V hA hAV hg0 hΨg (π₂ ≫ π₁) ⟨_, hW⟩ hreg₂ fun w => ?_
  obtain ⟨s, hs, t, hts, ht⟩ := hsnc w
  rw [← Scheme.IdealSheafData.support_comap, ← Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.vanishingIdeal_support] at ht
  obtain ⟨N, hN⟩ := stalkIdeal_radical_le _ w (ht ▸ Ideal.mem_span_singleton_self (∏ x ∈ t, x))
  rw [stalkIdeal_comap, pullbackIdealAt_ofIdealTop_span] at hN
  exact ⟨s, N, hs, (Ideal.mem_span_singleton.1 hN).trans
    (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ hts) N)⟩

end Singularity
