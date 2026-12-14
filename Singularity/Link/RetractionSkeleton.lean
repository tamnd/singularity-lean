/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.SkeletonClosed
import Singularity.Link.SkeletonRetraction

/-!
# The retraction is the identity on the skeleton

This file proves the claim `r(u) = u` for `u` in the skeleton of Theorem 7.5.3(2) of Volume 10, for an snc pair over a field. A point `u` of the skeleton is the monomial point `Φ_S(α)` with positive weights at the generic point `c` of a stratum `S`, the centre of `u` (`Singularity.LinkPoint.exists_isMonomialAt_centre`). Its coordinates along the components through `c` are the weights `α_i`. The image `r(u)` is the monomial point with the weights `α_i(u) = α_i` at the generic point `η` of the stratum through `c`, and `η = c`. So `r(u) = u`.

## Main results

* `Singularity.IsStratumPoint.eq_of_specializes_of_specializes`: two generic points of strata with the same components that are generizations of the same point are equal.
* `Singularity.LinkPoint.IsRetraction.unique`: the retraction is a function, `r(w)` is unique.
* `Singularity.LinkPoint.componentWeight_eq_of_isMonomialAt`: the coordinates of the monomial point `Φ_S(α)` along the components through `S` are the weights `α_i`.
* `Singularity.LinkPoint.IsRetraction.eq_of_mem_skeleton`: Theorem 7.5.3(2), `r(u) = u` on the skeleton.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- Two generic points of strata with the same components that are both generizations of a point `x` are equal: the closure of each is the connected component through `x` of the same set `D_T`, so the two points have the same closure, and the scheme is `T_0`. -/
theorem IsStratumPoint.eq_of_specializes_of_specializes {η η' x : X} (hη : IsStratumPoint π η)
    (hη' : IsStratumPoint π η') (h : η ⤳ x) (h' : η' ⤳ x)
    (hc : componentsThrough π η = componentsThrough π η') : η = η' := by
  have key : ∀ {ζ : X}, IsStratumPoint π ζ → ζ ⤳ x →
      closure {ζ} = connectedComponentIn (⋂₀ componentsThrough π ζ) x := fun {ζ} hζ hx => by
    have hmem : x ∈ connectedComponentIn (⋂₀ componentsThrough π ζ) ζ := by
      rw [← hζ.2]
      exact specializes_iff_mem_closure.mp hx
    rw [hζ.2, connectedComponentIn_eq hmem]
  have hcl : closure {η} = closure {η'} := by
    rw [key hη h, key hη' h', hc]
  exact (inseparable_iff_closure_eq.mpr hcl).eq

/-- Two generic points of strata with the same components, one a generization of the other, are equal. -/
theorem IsStratumPoint.eq_of_specializes {η η' : X} (hη : IsStratumPoint π η)
    (hη' : IsStratumPoint π η') (h : η ⤳ η')
    (hc : componentsThrough π η = componentsThrough π η') : η = η' :=
  hη.eq_of_specializes_of_specializes hη' h (specializes_refl η') hc

namespace LinkPoint

variable [IsLocallyNoetherian X]

/-- The coordinate along a component `D_i` through a stratum `S` of the monomial point `Φ_S(α)` is the weight `α_i`: the norm of the ideal of `D_i` is the value `e^{-α_i}` of the monomial seminorm on a local equation of `D_i`. -/
theorem componentWeight_eq_of_isMonomialAt (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    {T : Finset (Set X)} {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z)
    {k : Type*} [Field k] [Algebra k (X.presheaf.stalk η)] {α : T → ℝ} (hα : 0 ≤ α)
    {u : LinkPoint X π} (hu : u.IsMonomialAt η z α) (i : T) : u.componentWeight i.1 = α i := by
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme η
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  have hn : u.idealNorm (componentIdeal i.1) = Real.exp (-α i) := by
    rw [hu.idealNorm_eq, hz.2 i]
    exact (seminormIdeal_span_singleton (v := monomialRingSeminorm z α hα hexp)
      (monomialNorm_le_one _ _) _).trans (monomialNorm_apply_self hα hexp i)
  rw [componentWeight, hn, Real.log_exp, neg_neg]

/-- The retraction is a function: for an snc pair over a field `k`, a point `w` of the link has at most one image `r(w)`. The generic point of the stratum through the centre of `w` is unique, and so is the monomial point with given weights at it. -/
theorem IsRetraction.unique {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π)
    {w u u' : LinkPoint X π} (hu : w.IsRetraction u) (hu' : w.IsRetraction u') : u = u' := by
  obtain ⟨η, hη, hηx, hcomp, T, z, hz, hmon⟩ := hu
  obtain ⟨η', hη', hηx', hcomp', T', z', hz', hmon'⟩ := hu'
  obtain rfl : η = η' := hη.eq_of_specializes_of_specializes hη' hηx hηx' (hcomp.trans hcomp'.symm)
  obtain rfl : T = T' := Finset.coe_injective (hz.1.trans hz'.1.symm)
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ η trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  exact eq_of_isMonomialAt hmon (isMonomialAt_of_isLocalEquations hπ hη hz' hz (k := k)
    (fun i => w.componentWeight_nonneg i.1) hmon')

/-- Theorem 7.5.3(2), the retraction is the identity on the skeleton: for an snc pair over a field `k`, with `X` a Noetherian space, if `u` is in the skeleton and `v = r(u)`, then `v = u`. -/
theorem IsRetraction.eq_of_mem_skeleton [NoetherianSpace X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {u v : LinkPoint X π} (hu : u ∈ skeleton π)
    (huv : u.IsRetraction v) : v = u := by
  obtain ⟨η, hη, T, z, hz, α, hα, hmon⟩ := hu
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ η trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  let : Algebra k (X.presheaf.stalk u.centre) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ u.centre trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  obtain ⟨hc, T', z', hz', α', hα', -, hu'⟩ := exists_isMonomialAt_centre (k := k) hπ hη hz hα hmon
  obtain ⟨η', hη', hηc, hcomp, T'', z'', hz'', hv⟩ := huv
  obtain rfl := hη'.eq_of_specializes hc hηc hcomp
  obtain rfl : T'' = T' := Finset.coe_injective (hz''.1.trans hz'.1.symm)
  have hα0 : 0 ≤ α' := fun i => hα'.1 i
  have hw : (fun i : T'' => u.componentWeight i.1) = α' :=
    funext fun i => componentWeight_eq_of_isMonomialAt (k := k) hπ hc hz' hα0 hu' i
  rw [hw] at hv
  exact eq_of_isMonomialAt (isMonomialAt_of_isLocalEquations hπ hc hz'' hz' (k := k) hα0 hv) hu'

end LinkPoint

end Singularity
