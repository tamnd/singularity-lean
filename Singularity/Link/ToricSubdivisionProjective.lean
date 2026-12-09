/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.StarSubdivision
import Singularity.Link.ToricResolutionProjective

/-!
# Toric morphisms of sequences of star subdivisions are projective

Let `Σ = Σ_0, Σ_1, …, Σ_n` be fans with `Σ_{i+1} = Σ_i^*(v_i)` the star subdivision of `Σ_i` at a
primitive vector `v_i` of its support, and let `π_n : X_{Σ_n} → X_Σ` be the toric morphism over a
field `k`. The fan `Σ_n` is projective over `Σ` (Theorem 6.5.3(1) and (2)), and this is how the
book builds its projective subdivisions. This file proves that `π_n` is the blowup of `X_Σ` along
one ideal sheaf, hence projective in the form `Singularity.IsLocallyProjective`
(Proposition 6.1.4(1)). This is the claim of Section 6.5 of Volume 10 of the handbook that toric
morphisms of projective subdivisions are projective, for the subdivisions that the book builds.

Theorem 24.3.1 (`Singularity.toric_resolution_isLocallyProjective`) is the case of a star sequence
that resolves `X_Σ`. There the centre `K` misses the regular locus, which needs the regularity
hypotheses of Theorem 6.5.3(3). Here the sequence is arbitrary and nothing is claimed about the
centre.

## The proof

* By Corollary 6.5.4(2) for one star subdivision, each `f_{i+1} : X_{Σ_{i+1}} → X_{Σ_i}` is the
  normalized blowup along an ideal sheaf `I'_i` that is the unit ideal on the chart of each cone
  not containing `v_i`. This is the named hypothesis
  `Singularity.Fan.StarSubdivisionIsNormalizedBlowup` of
  `Singularity.Link.ToricResolutionProjective`, and it is the only input not proved in Lean.
* The cone `{0}` does not contain `v_i ≠ 0`, so `I'_i` is the unit ideal on the torus `U_{0}`, a
  nonempty open subset of the irreducible space `X_{Σ_i}`. So the support of `I'_i` is nowhere
  dense (`Singularity.Fan.isNowhereDense_support_of_disjoint_bot`).
* Each `X_{Σ_i}` is an integral Noetherian scheme, locally of finite type over `k`, with integrally
  closed local rings (`Singularity.Link.ToricVarietyNormal`). By Proposition 6.2.9(3), `f_{i+1}` is
  a blowup (`Singularity.IsBlowupSequenceIn.comp_isNormalizedBlowup`), and Corollary 6.1.8 makes
  the composite `π_n` one blowup (`Singularity.IsBlowupSequenceIn.exists_isBlowup`).
* A blowup of a locally Noetherian scheme is projective
  (`Singularity.IsBlowup.isLocallyProjective`).

## Main results

* `Singularity.Fan.isNowhereDense_support_of_disjoint_bot`: an ideal sheaf on `X_Σ` that is the
  unit ideal on the torus has nowhere dense support.
* `Singularity.Fan.exists_isBlowup_of_starSubdivisions`: the toric morphism of a sequence of star
  subdivisions is a blowup.
* `Singularity.Fan.isLocallyProjective_of_starSubdivisions`: it is projective.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

open Toric

namespace Fan

variable {r : ℕ} (k : Type u) [Field k]

/-- An ideal sheaf on `X_Σ` whose support misses the torus `U_{0}` has nowhere dense support: the
torus is a nonempty open subset of the irreducible space `X_Σ`. -/
theorem isNowhereDense_support_of_disjoint_bot (F : Fan r) [Nonempty F.cones]
    {J : (F.toricVariety k).IdealSheafData}
    (hJ : ∀ σ : F.cones, σ.1 = ⊥ →
      Disjoint (J.support : Set (F.toricVariety k)) (Set.range (F.ι k σ))) :
    IsNowhereDense (J.support : Set (F.toricVariety k)) := by
  obtain ⟨τ⟩ : Nonempty F.cones := inferInstance
  have hbot := F.bot_mem τ.2
  rw [J.support.isClosed.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  intro hne
  have hU : (Set.range (F.ι k ⟨⊥, hbot⟩)).Nonempty := Set.range_nonempty _
  obtain ⟨y, hy₁, hy₂⟩ := nonempty_preirreducible_inter isOpen_interior
    (F.ι k ⟨⊥, hbot⟩).opensRange.isOpen hne hU
  exact Set.disjoint_left.1 (hJ ⟨⊥, hbot⟩ rfl) (interior_subset hy₁) hy₂

/-- **The toric morphism of a sequence of star subdivisions is a blowup**, assuming Corollary
6.5.4(2) for one star subdivision (`Singularity.Fan.StarSubdivisionIsNormalizedBlowup`). Let
`Σ_0, …, Σ_n` be fans, each cone of `Σ_{i+1}` lying in a cone of `Σ_i`, with
`Σ_{i+1} = Σ_i^*(v_i)` for a primitive `v_i` in the support of `Σ_i`, and assume that `Σ_n` has a
cone. Then the toric morphism `π_n : X_{Σ_n} → X_{Σ_0}` is the blowup of `X_{Σ_0}` along an ideal
sheaf `K`. -/
theorem exists_isBlowup_of_starSubdivisions (H : StarSubdivisionIsNormalizedBlowup k)
    (Fs : ℕ → Fan r) (hsub : ∀ i, ∀ τ ∈ (Fs (i + 1)).cones, ∃ σ ∈ (Fs i).cones, τ ≤ σ)
    (v : ℕ → Fin r → ℤ) (n : ℕ)
    (hstep : ∀ i < n, IsPrimitive (v i) ∧ toReal (v i) ∈ support (Fs i).cones ∧
      (Fs (i + 1)).cones = starSubdivision (Fs i).cones (v i))
    (hne : (Fs n).cones.Nonempty) :
    ∃ K : ((Fs 0).toricVariety k).IdealSheafData,
      IsBlowup (subdivisionMorphism k (subdivision_zero Fs hsub n)) K := by
  have hne' : ∀ j i, i + j = n → (Fs i).cones.Nonempty := by
    intro j
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i = n := by omega
      exact hne
    | succ j ihj =>
      intro i hi
      obtain ⟨τ, hτ⟩ := ihj (i + 1) (by omega)
      obtain ⟨σ, hσ, -⟩ := hsub i τ hτ
      exact ⟨σ, hσ⟩
  have key : ∀ i ≤ n, IsBlowupSequenceIn (Set.univ : Set ((Fs 0).toricVariety k))
      (subdivisionMorphism k (subdivision_zero Fs hsub i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : subdivisionMorphism k (subdivision_zero Fs hsub 0) = 𝟙 _ :=
        subdivisionMorphism_refl k (Fs 0)
      rw [this]
      exact IsBlowupSequenceIn.refl
    | succ i ih =>
      intro hi
      have hin : i < n := hi
      have : Nonempty (Fs i).cones :=
        (hne' (n - i) i (Nat.add_sub_cancel' hin.le)).to_subtype
      have hcomp : subdivisionMorphism k (subdivision_zero Fs hsub (i + 1)) =
          subdivisionMorphism k (hsub i) ≫ subdivisionMorphism k (subdivision_zero Fs hsub i) :=
        (subdivisionMorphism_comp k _ _).symm
      obtain ⟨hvi, hvF, hnext⟩ := hstep i hin
      obtain ⟨I, hI, hIσ⟩ := H r (Fs i) (Fs (i + 1)) (v i) (hsub i) hvi hvF hnext
      -- The support of `I'_i` misses the torus, since `v_i ≠ 0` is not in the cone `{0}`.
      have hJ : IsNowhereDense (I.support : Set ((Fs i).toricVariety k)) :=
        isNowhereDense_support_of_disjoint_bot k (Fs i) fun σ hσ => hIσ σ fun h => by
          rw [hσ] at h
          exact toReal_ne_zero hvi ((Submodule.mem_bot _).1 h)
      rw [hcomp]
      exact (ih hin.le).comp_isNormalizedBlowup (.of_field ((Fs i).toSpec k))
        ((Fs i).isIntegrallyClosed_stalk k) hJ (Set.subset_univ _) hI
  obtain ⟨K, -, hK⟩ := (key n le_rfl).exists_isBlowup
  exact ⟨K, hK⟩

/-- **The toric morphism of a sequence of star subdivisions is projective**, assuming Corollary
6.5.4(2) for one star subdivision (`Singularity.Fan.StarSubdivisionIsNormalizedBlowup`). With the
hypotheses of `Singularity.Fan.exists_isBlowup_of_starSubdivisions`, the toric morphism
`π_n : X_{Σ_n} → X_{Σ_0}` is projective: it is a blowup, and a blowup of a locally Noetherian scheme
is projective (Proposition 6.1.4(1)). -/
theorem isLocallyProjective_of_starSubdivisions (H : StarSubdivisionIsNormalizedBlowup k)
    (Fs : ℕ → Fan r) (hsub : ∀ i, ∀ τ ∈ (Fs (i + 1)).cones, ∃ σ ∈ (Fs i).cones, τ ≤ σ)
    (v : ℕ → Fin r → ℤ) (n : ℕ)
    (hstep : ∀ i < n, IsPrimitive (v i) ∧ toReal (v i) ∈ support (Fs i).cones ∧
      (Fs (i + 1)).cones = starSubdivision (Fs i).cones (v i))
    (hne : (Fs n).cones.Nonempty) :
    IsLocallyProjective (subdivisionMorphism k (subdivision_zero Fs hsub n)) := by
  obtain ⟨K, hK⟩ := exists_isBlowup_of_starSubdivisions k H Fs hsub v n hstep hne
  exact hK.isLocallyProjective

end Fan

end Singularity
