/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedPair
import Singularity.Frames.RestrictOpen
import Singularity.Frames.TorusLift

/-!
# Invariant ideals are graded on every graded affine open set

This file is item PC.10d of Statement P on issue #1432 (P6, Question 11.4.9). An ideal sheaf `J` of a link frame `A` is invariant when the image in `K` of its sections on each chart `U_x` of `A` is graded. Here the same holds on every affine open set `V` whose ring of sections is graded, not only on the charts of `A`.

Let `τ` be a torus expansion of `A` and `θ_i` its axes. The image `S` of `J(V)` in `K` lies in the image of `Γ(V)`, which is graded, so by the coefficient criterion (`isGradedBy_of_forall_coeff`) it suffices that the coefficients of `θ_i(f)` lie in `S` for `f ∈ S`. Such a coefficient is the image of a section `t` on `V`, since `Γ(V)` is graded. At each point `z ∈ V` the germ of `t` is a coefficient of `θ_i` applied to a germ of `J`, so it lies in the stalk of `J` at `z` (`IsTorusExpansion.coeffsIn_stalkIdeal`, which uses the charts of `A` at `z`). A section on an affine open set whose germs lie in the stalks of `J` is a section of `J`.

## Main results

* `Singularity.sectionsToFunctionField_eq_of_mem`: the map from sections to `K` does not depend on the point.
* `Singularity.isGradedBy_ideal_of_coeffsIn`: an ideal sheaf whose stalks are preserved by the axes is graded on every graded affine open set.
* `Singularity.LinkFrame.IsInvariant.isGradedBy_of_isAffineOpen`: invariant ideals are graded on every graded affine open set.
* `Singularity.LinkFrame.StableOpen.ofGraded`: a torus stable open set from graded affine charts alone.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- The map from the sections on `U` to the function field through the stalk at a point of `U` does not depend on the point. -/
theorem sectionsToFunctionField_eq_of_mem {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) :
    sectionsToFunctionField U x hx = sectionsToFunctionField U z hz := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  ext r
  rw [sectionsToFunctionField_apply, sectionsToFunctionField_apply]

/-- **Ideals preserved by the axes are graded on graded affine open sets** (item PC.10d). Let `X` be an integral scheme with additive subgroups `W_ℓ` of its function field `K`, and let `θ_i : K → K⟦T⟧` satisfy `θ_i(f) (1 + T)^((-ℓ_i)⁺) = f (1 + T)^((ℓ_i)⁺)` for `f ∈ W_ℓ`. Let `D` be an ideal sheaf such that `θ_i(F)` has coefficients in the stalk of `D` at `z` for every `F` in that stalk. Then on every affine open set `V` whose ring of sections has graded image in `K`, the image of the sections of `D` is graded. -/
theorem isGradedBy_ideal_of_coeffsIn {X : Scheme.{u}} [IsIntegral X] {r : ℕ}
    {W : (Fin r → ℤ) → AddSubgroup X.functionField}
    (θ : Fin r → X.functionField →+* PowerSeries X.functionField)
    (hθ : ∀ i ℓ f, f ∈ W ℓ → θ i f * (1 + PowerSeries.X) ^ (-ℓ i).toNat =
      C f * (1 + PowerSeries.X) ^ (ℓ i).toNat)
    {D : X.IdealSheafData} (hD : ∀ i z, ∀ F ∈ stalkIdeal D z,
      CoeffsIn (stalkIdeal D z) (θ i (algebraMap _ X.functionField F)))
    (V : X.affineOpens) {x : X} (hx : x ∈ (V : X.Opens))
    (hV : IsGradedBy W (sectionsToFunctionField (V : X.Opens) x hx).range.toAddSubgroup) :
    IsGradedBy W ((D.ideal V).toAddSubgroup.map
      (sectionsToFunctionField (V : X.Opens) x hx).toAddMonoidHom) := by
  refine isGradedBy_of_forall_coeff θ hθ ?_ ?_
  · rintro _ ⟨a, -, rfl⟩
    have ha : sectionsToFunctionField (V : X.Opens) x hx a ∈
        (sectionsToFunctionField (V : X.Opens) x hx).range.toAddSubgroup := ⟨a, rfl⟩
    rw [hV] at ha
    exact (iSup_mono fun _ => inf_le_right : (⨆ ℓ, _ ⊓ W ℓ) ≤ ⨆ ℓ, W ℓ) ha
  · rintro i _ ⟨a, ha, rfl⟩ n
    obtain ⟨t, ht⟩ := coeff_mem_of_isGradedBy (θ i) i (hθ i) hV ⟨a, rfl⟩ n
    refine ⟨t, ?_, ht⟩
    have hle : Ideal.span {t} ≤ D.ideal V := ideal_le_of_map_germ_le V.2 fun z hz => by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
        ← stalkIdeal_eq_map_germ D V hz]
      have hF : (X.presheaf.germ V z hz).hom a ∈ stalkIdeal D z := by
        rw [stalkIdeal_eq_map_germ D V hz]
        exact Ideal.mem_map_of_mem _ ha
      obtain ⟨y, hy, e⟩ := hD i z _ hF n
      convert hy using 1
      refine IsFractionRing.injective (X.presheaf.stalk z) X.functionField ?_
      rw [e]
      change sectionsToFunctionField (V : X.Opens) z hz t =
        coeff n (θ i (sectionsToFunctionField (V : X.Opens) z hz a))
      rw [← sectionsToFunctionField_eq_of_mem (V : X.Opens) hx hz]
      exact ht
    exact hle (Ideal.subset_span rfl)

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **Invariant ideals are graded on every graded affine open set** (item PC.10d). Let `J` be an invariant ideal sheaf of `A` and `V` an affine open set containing `x` whose ring of sections has graded image in `K`. Then the image in `K` of the sections of `J` on `V` is graded: the axes of a torus expansion preserve the stalks of `J` (`IsTorusExpansion.coeffsIn_stalkIdeal`). -/
theorem IsInvariant.isGradedBy_of_isAffineOpen {J : A.X.IdealSheafData} (hJ : A.IsInvariant J)
    (V : A.X.affineOpens) {x : A.X} (hx : x ∈ (V : A.X.Opens))
    (hV : IsGradedBy A.weight
      (sectionsToFunctionField (V : A.X.Opens) x hx).range.toAddSubgroup) :
    IsGradedBy A.weight ((J.ideal V).toAddSubgroup.map
      (sectionsToFunctionField (V : A.X.Opens) x hx).toAddMonoidHom) := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  exact isGradedBy_ideal_of_coeffsIn (fun i => (torusAxis i).comp τ) (fun i => hτ.axis i)
    (fun i z _ hF => hτ.coeffsIn_stalkIdeal hJ i z hF) V hx hV

/-- **A torus stable open set from graded charts** (item PC.10d). A nonempty open set `U` with, around each of its points, an affine open set inside `U` whose ring of sections is graded, is a torus stable open set: invariant ideals are graded on these charts by `IsInvariant.isGradedBy_of_isAffineOpen`. -/
def StableOpen.ofGraded (U : A.X.Opens) (hne : (U : Set A.X).Nonempty)
    (chart : ∀ x ∈ U, A.X.affineOpens) (chart_le : ∀ x hx, (chart x hx : A.X.Opens) ≤ U)
    (mem_chart : ∀ x hx, x ∈ (chart x hx : A.X.Opens))
    (graded : ∀ x hx, IsGradedBy A.weight
      (sectionsToFunctionField (chart x hx : A.X.Opens) x (mem_chart x hx)).range.toAddSubgroup) :
    A.StableOpen where
  U := U
  nonempty := hne
  chart := chart
  chart_le := chart_le
  mem_chart := mem_chart
  graded := graded
  graded_of_isInvariant _ hJ x hx := hJ.isGradedBy_of_isAffineOpen _ _ (graded x hx)

end LinkFrame

end Singularity
