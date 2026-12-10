/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.WeierstrassCoordinateRingIso
import Singularity.AllFields.WeierstrassPlaceTranslation

/-!
# Isomorphisms of function fields of elliptic curves

For Proposition 23.3.5 of Volume 10 of the handbook (map node SG0V10230H). Over an algebraically
closed field `F`, an isomorphism `F(E) ≃ F(E')` over `F` of the function fields of two elliptic
curves comes from a change of coordinates `C • E = E'`. Step 4 of the proof uses it to compare
`j`-invariants, in place of Appendix A.6.9(e) and (f).

The isomorphism pulls the place at infinity of `E'` back to a place of `F(E)` over `F`, which is
the place at infinity of `E` or the place of an affine point `P`
(`eq_placeAtInfinity_or_eq_placeAt`). In the second case the translation by `P` moves the place of `P` to the place at infinity
(`exists_algEquiv_placeAt`). An isomorphism of function fields that matches the places at infinity
is a change of coordinates (`exists_variableChange_of_algEquiv`).

## Main results

* `exists_variableChange_of_functionField_algEquiv`: an isomorphism of the function fields of two
  elliptic curves over an algebraically closed field comes from a change of coordinates.
-/

universe u

namespace Singularity

/-- **An isomorphism of function fields is a change of coordinates.** For elliptic curves `E`,
`E'` over an algebraically closed field `F`, an isomorphism `F(E) ≃ F(E')` over `F` gives a change
of coordinates `C` with `C • E = E'`. -/
theorem exists_variableChange_of_functionField_algEquiv {F : Type u} [Field F] [IsAlgClosed F]
    {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
    (ψ : E.toAffine.FunctionField ≃ₐ[F] E'.toAffine.FunctionField) :
    ∃ C : WeierstrassCurve.VariableChange F, C • E = E' := by
  let V := (placeAtInfinity E').comap (ψ : E.toAffine.FunctionField →+* E'.toAffine.FunctionField)
  have hF (c : F) : algebraMap F E.toAffine.FunctionField c ∈ V := by
    rw [ValuationSubring.mem_comap]
    simpa using algebraMap_mem_placeAtInfinity (E := E') c
  have hV : V ≠ ⊤ := by
    intro h
    apply algebraMap_mk_X_notMem_placeAtInfinity E'
    have hmem : ψ.symm (algebraMap _ _ (WeierstrassCurve.Affine.CoordinateRing.mk E'.toAffine
        (Polynomial.C Polynomial.X))) ∈ V := h ▸ ValuationSubring.mem_top _
    simpa [V] using hmem
  rcases eq_placeAtInfinity_or_eq_placeAt V hF hV with h | ⟨x₀, y₀, h, hP⟩
  · exact exists_variableChange_of_algEquiv ψ fun f ↦ by
      rw [← ValuationSubring.mem_comap, ← h]
      rfl
  · obtain ⟨τ, hτ⟩ := exists_algEquiv_placeAt h
    refine exists_variableChange_of_algEquiv (τ.symm.trans ψ) fun f ↦ ?_
    rw [AlgEquiv.trans_apply, ← hτ, AlgEquiv.apply_symm_apply, ← hP]
    rfl

end Singularity
