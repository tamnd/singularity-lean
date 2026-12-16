/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Singularity.Flows.Proof.Wound.SpanEquations

/-!
# The transition between two embeddings of a frame

This file is part of step L5 of track T-B of item F33 of the plan for the proof of Statement F
(issue #1434), the descent of a triangular frame from an immediate extension. Let `M` be an
invertible matrix and `I` a set of polynomials over a field `E`, and let `W` be the subspace of the
polynomials `G` with `linearSubst M G` in the `E`-span of `I`. For a ring map `φ : E → R`, the span
of the image of `W` is cut out the same way by the matrix `M` mapped by `φ`
(`Singularity.Wound.mem_spanMap_comap_linearSubst_iff`).

Let `T₁, T₂ : E → R` be two ring maps that agree on the coefficients of `I`. The transition
`τ = T₁(M) T₂(M)⁻¹` carries the image of `W` under `T₁` into its image under `T₂`
(`Singularity.Wound.linearSubst_transition_mem`): substitution by `T₁(M)` sends `T₁(G)` to
`T₁(linearSubst M G)`, which lies in the span of `T₁(I) = T₂(I)`, and substitution by `T₂(M)⁻¹`
brings the span of `T₂(I)` back to the image of `W` under `T₂`. With a normal basis of `W`, the
image of a member is the combination of the images of the members with its pivot coefficients
(`Singularity.Wound.linearSubst_transition_eq_sum`).

## Main results

* `Singularity.Wound.comap_linearSubst_span_eq`: for `M M' = 1`, the polynomials carried into the
  span of `I` by `linearSubst M` are the image of the span under `linearSubst M'`.
* `Singularity.Wound.mem_spanMap_comap_linearSubst_iff`: the span of the image of `W` under `φ` is
  cut out by `φ(M)`.
* `Singularity.Wound.NormalBasis.eq_sum_of_mem_spanMap`: a member of the span of the image of `W`
  is the combination of the images of a normal basis with its pivot coefficients.
* `Singularity.Wound.linearSubst_transition_mem`, `Singularity.Wound.linearSubst_transition_eq_sum`:
  the transition carries the image of `W` under `T₁` into its image under `T₂`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

variable {E R : Type*} [Field E] [CommRing R] {m : ℕ}

/-- A ring map sends a pair of inverse matrices to a pair of inverse matrices. -/
theorem map_mul_map_eq_one {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1) (φ : E →+* R) :
    M.map φ * M'.map φ = 1 := by
  rw [← Matrix.map_mul, hM, Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- For `M M' = 1`, the polynomials carried into the span of `I` by `linearSubst M` are the image
of the span of `I` under `linearSubst M'`. -/
theorem comap_linearSubst_span_eq {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1)
    (I : Set (MvPolynomial (Fin m) E)) :
    (Submodule.span E I).comap (linearSubst M).toLinearMap =
      (Submodule.span E I).map (linearSubst M').toLinearMap := by
  have hM' : M' * M = 1 := mul_eq_one_comm.1 hM
  ext G
  rw [Submodule.mem_comap, Submodule.mem_map, AlgHom.toLinearMap_apply]
  constructor
  · intro hG
    refine ⟨linearSubst M G, hG, ?_⟩
    rw [AlgHom.toLinearMap_apply, ← linearSubst_mul_apply, hM, linearSubst_one, AlgHom.id_apply]
  · rintro ⟨P, hP, hPG⟩
    rw [AlgHom.toLinearMap_apply] at hPG
    rw [← hPG, ← linearSubst_mul_apply, hM', linearSubst_one, AlgHom.id_apply]
    exact hP

/-- The span of the image under `φ` of the polynomials carried into the span of `I` by
`linearSubst M` is the image of the span of the image of `I` under `linearSubst φ(M')`. -/
theorem spanMap_comap_linearSubst {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1)
    (I : Set (MvPolynomial (Fin m) E)) (φ : E →+* R) :
    spanMap φ ((Submodule.span E I).comap (linearSubst M).toLinearMap : Set _) =
      (spanMap φ I).map (linearSubst (M'.map φ)).toLinearMap := by
  rw [comap_linearSubst_span_eq hM, Submodule.map_span, AlgHom.coe_toLinearMap, spanMap_span,
    spanMap_image_linearSubst]

/-- **Base change of the substitution condition.** A polynomial over `R` lies in the span of the
image under `φ` of the polynomials carried into the span of `I` by `linearSubst M` exactly when
`linearSubst φ(M)` carries it into the span of the image of `I`. -/
theorem mem_spanMap_comap_linearSubst_iff {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1)
    (I : Set (MvPolynomial (Fin m) E)) (φ : E →+* R) {Q : MvPolynomial (Fin m) R} :
    Q ∈ spanMap φ ((Submodule.span E I).comap (linearSubst M).toLinearMap : Set _) ↔
      linearSubst (M.map φ) Q ∈ spanMap φ I := by
  rw [spanMap_comap_linearSubst hM I φ, Submodule.mem_map]
  constructor
  · rintro ⟨P, hP, hPQ⟩
    rw [AlgHom.toLinearMap_apply] at hPQ
    rw [← hPQ, ← linearSubst_mul_apply, map_mul_map_eq_one (mul_eq_one_comm.1 hM) φ,
      linearSubst_one, AlgHom.id_apply]
    exact hP
  · intro hQ
    refine ⟨linearSubst (M.map φ) Q, hQ, ?_⟩
    rw [AlgHom.toLinearMap_apply, ← linearSubst_mul_apply, map_mul_map_eq_one hM φ,
      linearSubst_one, AlgHom.id_apply]

namespace NormalBasis

/-- A member of the span of the image of `W` under `φ` is the combination of the images of the
members of a normal basis of `W` with its pivot coefficients. -/
theorem eq_sum_of_mem_spanMap {W : Submodule E (MvPolynomial (Fin m) E)} (B : NormalBasis W)
    (φ : E →+* R) {P : MvPolynomial (Fin m) R} (hP : P ∈ spanMap φ (W : Set _)) :
    P = ∑ a, P.coeff (B.μ a) • MvPolynomial.map φ (B.G a) := by
  let : Algebra E R := φ.toAlgebra
  exact B.eq_sum_of_eqn ((B.mem_span_iff P).1 hP)

end NormalBasis

/-- **The transition carries the images of `W`.** Let `T₁, T₂ : E → R` agree on the coefficients
of `I`. For `M M' = 1` and `G` with `linearSubst M G` in the span of `I`, the substitution of
`T₁(M) T₂(M')` sends `T₁(G)` into the span of the image under `T₂` of the polynomials carried into
the span of `I` by `linearSubst M`. -/
theorem linearSubst_transition_mem {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1)
    {I : Set (MvPolynomial (Fin m) E)} (T₁ T₂ : E →+* R)
    (hI : ∀ P ∈ I, ∀ α, T₁ (P.coeff α) = T₂ (P.coeff α)) {G : MvPolynomial (Fin m) E}
    (hG : linearSubst M G ∈ Submodule.span E I) :
    linearSubst (M.map T₁ * M'.map T₂) (MvPolynomial.map T₁ G) ∈
      spanMap T₂ ((Submodule.span E I).comap (linearSubst M).toLinearMap : Set _) := by
  have himg : MvPolynomial.map T₁ '' I = MvPolynomial.map T₂ '' I :=
    Set.image_congr fun P hP => MvPolynomial.ext _ _ fun α => by
      rw [coeff_map, coeff_map, hI P hP α]
  have hI' : spanMap T₁ I = spanMap T₂ I := by
    unfold spanMap
    rw [himg]
  have h1 : MvPolynomial.map T₁ (linearSubst M G) ∈ spanMap T₂ I := by
    rw [← hI']
    exact map_mem_span_image T₁ hG
  rw [spanMap_comap_linearSubst hM I T₂, linearSubst_mul_apply, ← map_linearSubst,
    Submodule.mem_map]
  exact ⟨_, h1, AlgHom.toLinearMap_apply _ _⟩

/-- **The transition in a normal basis.** In the setting of
`Singularity.Wound.linearSubst_transition_mem`, the image of `T₁(G)` is the combination of the
images under `T₂` of the members of a normal basis with its pivot coefficients. -/
theorem linearSubst_transition_eq_sum {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1)
    {I : Set (MvPolynomial (Fin m) E)}
    (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap)) (T₁ T₂ : E →+* R)
    (hI : ∀ P ∈ I, ∀ α, T₁ (P.coeff α) = T₂ (P.coeff α)) {G : MvPolynomial (Fin m) E}
    (hG : linearSubst M G ∈ Submodule.span E I) :
    linearSubst (M.map T₁ * M'.map T₂) (MvPolynomial.map T₁ G) =
      ∑ a, (linearSubst (M.map T₁ * M'.map T₂) (MvPolynomial.map T₁ G)).coeff (B.μ a) •
        MvPolynomial.map T₂ (B.G a) :=
  B.eq_sum_of_mem_spanMap T₂ (linearSubst_transition_mem hM T₁ T₂ hI hG)

end Wound

end Singularity
