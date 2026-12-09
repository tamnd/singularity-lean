/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricBlowupGlue
import Singularity.Scheme.ToricMonomialIdealPow

/-!
# Proposition 6.4.6(3): the blowup of the plane along an integrally closed monomial ideal

Proposition 6.4.6(3) of Volume 10 of the handbook, second claim. Let `k` be a field, `σ = ℝ²_{≥0}` (the cone of `Singularity.Toric.planeBasis`), so that `k[S_σ] = k[x, y]`, and let `I = (χ^{a_1}, ..., χ^{a_q})` be an integrally closed monomial ideal (`Singularity.Toric.monomialIdeal`). Then `Bl_I A² = X_{Σ_I}` (`Singularity.Toric.planeBlowupIso`), over `A²` (`Singularity.Toric.planeBlowupIso_hom_toricMorphism`).

## The proof

Every power of `I` is integrally closed, by the first claim (`Singularity.Toric.integralClosurePow_monomialIdeal_eq_pow`). So part 2 applies, and the blowup is the toric variety `X_{Σ_I}` (`Singularity.Toric.blowupMonomialIdealIso`). The cone `ℝ²_{≥0}` is strongly convex (`Singularity.Toric.isToricCone_cone_planeBasis`).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace Toric

open _root_.Singularity.Algebra

variable {q : ℕ}

/-- The cone `ℝ²_{≥0}` is a toric cone. -/
theorem isToricCone_cone_planeBasis : IsToricCone (cone planeBasis) := by
  refine ⟨⟨_, rfl⟩, fun u hu hnu => ?_⟩
  have h1 := nonneg_of_mem_cone_planeBasis hu
  have h2 := nonneg_of_mem_cone_planeBasis hnu
  simp only [Pi.neg_apply, Left.nonneg_neg_iff] at h2
  funext i
  fin_cases i
  · exact le_antisymm h2.1 h1.1
  · exact le_antisymm h2.2 h1.2

variable (k : Type u) [Field k] (a : Fin q → monoid (cone planeBasis))
  (hI : Algebra.integralClosurePow (monomialIdeal k a) 1 = monomialIdeal k a)

/-- **Proposition 6.4.6(3)**, second claim: the blowup of `A² = Spec k[x, y]` along an integrally closed monomial ideal `I` is the toric variety `X_{Σ_I}`. -/
noncomputable def planeBlowupIso :
    blowupScheme (monomialIdeal k a) ≅
      (monomialIdealFan isToricCone_cone_planeBasis a).toricVariety k :=
  blowupMonomialIdealIso k isToricCone_cone_planeBasis a
    (integralClosurePow_monomialIdeal_eq_pow a hI)

/-- **Proposition 6.4.6(3)**, second claim, over `A²`: under `Singularity.Toric.planeBlowupIso`, the structure map of the blowup is the toric morphism `X_{Σ_I} → A²`. -/
theorem planeBlowupIso_hom_toricMorphism :
    (planeBlowupIso k a hI).hom ≫
        (monomialIdealFan isToricCone_cone_planeBasis a).toricMorphism k (cone planeBasis)
          (monomialIdealFan_le isToricCone_cone_planeBasis a) =
      blowupSchemeToSpec (monomialIdeal k a) :=
  blowupMonomialIdealIso_hom_toricMorphism k isToricCone_cone_planeBasis a
    (integralClosurePow_monomialIdeal_eq_pow a hI)

end Toric

end Singularity
