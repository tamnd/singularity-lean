/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# A smooth affine model of a separable function field of one variable

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves the fact (A1) of Section 7.4 of Volume 9 of the handbook, the first of the six standard facts on curves that the proof of Proposition 7.4.15 (Proposition 6.9.5) uses.

## Main results

* `Singularity.T3CurveFacts.exists_smooth_model`: the fact (A1). Let `F` be a finitely generated field extension of `K`, and let `t ∈ F` be transcendental over `K` with `F` separable over `K(t)`. Then `F` is the fraction field of a smooth `K`-algebra `A` of finite type, and `trdeg_K F = 1`. So `Spec A` is a smooth curve over `K`.
* `Singularity.T3CurveFacts.formallySmooth_of_isSeparable`: such a field `F` is formally smooth over `K`.
* `Singularity.T3CurveFacts.isFractionRing_adjoin_of_eq_top`: if the set `s` generates `F` as a field, then `F` is the fraction field of the algebra `K[s]`.
* `Singularity.T3CurveFacts.trdeg_eq_one`: `trdeg_K F = 1`.

## The proof

Let `s` be a finite set that generates `F` over `K`, and let `A₀ = K[s] ⊆ F`. Then `A₀` is of finite presentation over `K`, and `F` is its fraction field, which is the localization of `A₀` at the prime `0`. The field `F` is separable over the purely transcendental field `K(t)`, so it is formally smooth over `K`. Thus `A₀` is smooth over `K` at the generic point. The smooth locus of an algebra of finite presentation is open, so there is `f ≠ 0` in `A₀` such that `A = A₀[1/f]` is smooth over `K`. The ring `A` lies between `A₀` and `F`, so `F` is also its fraction field.

## The scope

* The handbook asks that `Spec A` is a smooth curve. Here the smoothness is `Algebra.Smooth K A`, and the dimension is given as `trdeg_K F = 1`, where `F` is the fraction field of `A`. The library does not prove that the Krull dimension of a domain of finite type over a field is the transcendence degree of its fraction field, so the file does not state `dim A = 1`.
* The separability of `F` over `K` is given by an element `t` that is transcendental over `K` such that `F` is separable over `K(t)`. This is the form of the hypothesis in `Singularity.T3QuotedInputs.TemkinSplitDisc`.
* The facts (A2) to (A6) are not proved. They are statements on analytic spaces over the complete field `\hat K`: the analytic space of `A ⊗_K \hat K` as a rig-smooth curve (A2), its point `x_ν` and the completed residue field `H(x_ν)` (A3), affinoid domains and their base change to `\hat K_n` (A4), split discs and their base change (A5), and the completed residue field of a point of a split disc (A6). The library has no Berkovich or rigid analytic spaces, no affinoid domains, no completed residue fields of points and no split discs. So the statements of (A2) to (A6) cannot be written in Lean at present. They are part of the named statement `Singularity.T3QuotedInputs.TemkinSplitDisc`, which gives their consequences in the fields.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: the fact (A1) before Proposition 7.4.15.
* The handbook, Volume 9, Section 6.9: Proposition 6.9.5.
* [Stacks, Tag 00TB] for the smooth locus.
-/

open IntermediateField

namespace Singularity

namespace T3CurveFacts

universe u v

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]

/-- **A separable function field of one variable is formally smooth.** Let `t ∈ F` be transcendental over `K`, and let `F` be separable over `K(t)`. Then `F` is formally smooth over `K`. -/
theorem formallySmooth_of_isSeparable {t : F} (ht : Transcendental K t)
    (hsep : ∀ a : F, IsSeparable K⟮t⟯ a) : Algebra.FormallySmooth K F := by
  have hb : AlgebraicIndependent K (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hr : Set.range (fun _ : Unit => t) = {t} := Set.range_const
  have : Algebra.IsSeparable (adjoin K (Set.range fun _ : Unit => t)) F := by
    rw [hr]
    exact ⟨hsep⟩
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hb

/-- **The fraction field of a generating algebra.** If the set `s` generates `F` as a field over `K`, then `F` is the fraction field of the algebra `K[s]`. -/
theorem isFractionRing_adjoin_of_eq_top {s : Set F} (hs : adjoin K s = ⊤) :
    IsFractionRing (Algebra.adjoin K s) F :=
  .of_field _ _ fun z => by
    have hz : z ∈ adjoin K s := hs ▸ IntermediateField.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_adjoin_iff_div.mp hz
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩

/-- **The transcendence degree is one.** Let `t ∈ F` be transcendental over `K`, and let `F` be separable over `K(t)`. Then `trdeg_K F = 1`. -/
theorem trdeg_eq_one {t : F} (ht : Transcendental K t) (hsep : ∀ a : F, IsSeparable K⟮t⟯ a) :
    Algebra.trdeg K F = 1 := by
  have hb : AlgebraicIndependent K (fun _ : PUnit.{v + 1} => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hr : Set.range (fun _ : PUnit.{v + 1} => t) = {t} := Set.range_const
  have halg : Algebra.IsAlgebraic (adjoin K (Set.range fun _ : PUnit.{v + 1} => t)) F := by
    rw [hr]
    exact ⟨fun a => (hsep a).isIntegral.isAlgebraic⟩
  have hB := hb.isTranscendenceBasis_iff_isAlgebraic.mpr (isAlgebraic_adjoin_iff_top.mp halg)
  rw [← hB.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one]

/-- **The fact (A1).** Volume 9, Section 7.4, the fact (A1) before Proposition 7.4.15 (Proposition 6.9.5), of the handbook. Let `F` be a finitely generated field extension of `K`, and let `t ∈ F` be transcendental over `K` with `F` separable over `K(t)`. Then `F` is the fraction field of a smooth `K`-algebra `A` of finite type, and `trdeg_K F = 1`. So `Spec A` is a smooth curve over `K`. -/
theorem exists_smooth_model (hfg : (⊤ : IntermediateField K F).FG) {t : F}
    (ht : Transcendental K t) (hsep : ∀ a : F, IsSeparable K⟮t⟯ a) :
    ∃ (A : Type v) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra A F)
      (_ : IsScalarTower K A F),
      Algebra.FiniteType K A ∧ Algebra.Smooth K A ∧ IsFractionRing A F ∧
        Algebra.trdeg K F = 1 := by
  obtain ⟨s, hs⟩ := hfg
  have hfr : IsFractionRing (Algebra.adjoin K (s : Set F)) F := isFractionRing_adjoin_of_eq_top hs
  have : Algebra.FormallySmooth K F := formallySmooth_of_isSeparable ht hsep
  have : Algebra.FinitePresentation K (Algebra.adjoin K (s : Set F)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsLocalization (⊥ : Ideal (Algebra.adjoin K (s : Set F))).primeCompl F := by
    rw [Ideal.primeCompl_bot]
    exact hfr
  let e : Localization.AtPrime (⊥ : Ideal (Algebra.adjoin K (s : Set F))) ≃ₐ[K] F :=
    (IsLocalization.algEquiv (⊥ : Ideal (Algebra.adjoin K (s : Set F))).primeCompl _
      F).restrictScalars K
  have : Algebra.IsSmoothAt K (⊥ : Ideal (Algebra.adjoin K (s : Set F))) :=
    Algebra.FormallySmooth.of_equiv e.symm
  obtain ⟨f, hf, hsm⟩ :=
    Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal (Algebra.adjoin K (s : Set F)))
  have hf0 : (f : F) ≠ 0 := fun h => hf (by simpa using Subtype.ext h)
  have hu : IsUnit (algebraMap (Algebra.adjoin K (s : Set F)) F f) := isUnit_iff_ne_zero.mpr hf0
  let _ : Algebra (Localization.Away f) F := (IsLocalization.Away.lift f hu).toAlgebra
  have hlift : ∀ a, algebraMap (Localization.Away f) F
      (algebraMap (Algebra.adjoin K (s : Set F)) (Localization.Away f) a) =
        algebraMap (Algebra.adjoin K (s : Set F)) F a :=
    IsLocalization.Away.lift_eq f hu
  have : IsScalarTower (Algebra.adjoin K (s : Set F)) (Localization.Away f) F :=
    IsScalarTower.of_algebraMap_eq fun a => (hlift a).symm
  have hKt :
      @IsScalarTower K (Localization.Away f) F Algebra.toSMul Algebra.toSMul Algebra.toSMul := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (s : Set F)) (Localization.Away f) c,
      hlift, ← IsScalarTower.algebraMap_apply]
  have : IsFractionRing (Localization.Away f) F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f)
      (Localization.Away f) F
  exact ⟨Localization.Away f, inferInstance, inferInstance, inferInstance, hKt, inferInstance,
    hsm, this, trdeg_eq_one ht hsep⟩

end T3CurveFacts

end Singularity
