/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.MonomialPoint
import Singularity.Link.SncLocalEquations

/-!
# The points `Φ_S(α)` at the strata of an snc pair

This file proves the existence part of Theorem 7.5.3(1) of Volume 10. Let `(X, π)` be an snc pair, `η` the generic point of a stratum `S`, and `z_i`, `i ∈ T(S)`, local equations at `η` of the components through `η`. If `𝒪_{X,η}` contains a field, then for every `α ∈ Δ_S` there is a point of the link that is the monomial point `Φ_S(α)`.

The proof combines three results.
* The `z_i` are a regular system of parameters of `𝒪_{X,η}` (`IsLocalEquations.isRegularSystemOfParameters_of_isStratumPoint`).
* `π_η = (∏ z_i^{m_i})` (`IsLocalEquations.stalkIdeal_eq_span_prod_pow`).
* For such parameters, the monomial seminorm gives a point of the link (`LinkPoint.exists_isMonomialAt`).

## Main results

* `Singularity.LinkPoint.exists_isMonomialAt_of_isStratumPoint`: the existence of `Φ_S(α)` for every `α ∈ Δ_S` when `𝒪_{X,η}` contains a field.
* `Singularity.LinkPoint.exists_isMonomialAt_of_isStratumPoint_of_hom`: the same statement for `X` over a field `k`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

namespace LinkPoint

/-- Theorem 7.5.3(1), existence of `Φ_S(α)`: let `(X, π)` be an snc pair, `η` the generic point of a stratum `S` and `z_i`, `i ∈ T(S)`, local equations at `η` of the components through `η`. If the local ring at `η` contains a field, then for every `α ∈ Δ_S` some point of the link is the monomial point with weights `α` in the `z_i`. -/
theorem exists_isMonomialAt_of_isStratumPoint [IsLocallyNoetherian X] (hπ : IsSncPair π) {x : X}
    (hη : IsStratumPoint π x) {T : Finset (Set X)} {z : T → X.presheaf.stalk x}
    (hz : IsLocalEquations π x T z) {k : Type*} [Field k] [Algebra k (X.presheaf.stalk x)]
    {α : T → ℝ} (hα : α ∈ stratumSimplex π x T) : ∃ u : LinkPoint X π, u.IsMonomialAt x z α := by
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme x
  exact exists_isMonomialAt (k := k) x hzm hd (fun i => hα.1 i)
    (hz.stalkIdeal_eq_span_prod_pow hπ) hα.2

/-- Theorem 7.5.3(1), existence of `Φ_S(α)`, for `X` over a field `k`: the local rings of `X` are `k`-algebras. -/
theorem exists_isMonomialAt_of_isStratumPoint_of_hom [IsLocallyNoetherian X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {x : X} (hη : IsStratumPoint π x)
    {T : Finset (Set X)} {z : T → X.presheaf.stalk x} (hz : IsLocalEquations π x T z)
    {α : T → ℝ} (hα : α ∈ stratumSimplex π x T) : ∃ u : LinkPoint X π, u.IsMonomialAt x z α := by
  let : Algebra k (X.presheaf.stalk x) := RingHom.toAlgebra ((X.presheaf.germ ⊤ x trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  exact exists_isMonomialAt_of_isStratumPoint (k := k) hπ hη hz hα

end LinkPoint

end Singularity
