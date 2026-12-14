/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.MonomialUnique
import Singularity.Link.RetractionSkeleton

/-!
# One point fibres of the retraction

This file proves Theorem 7.5.3(4) of Volume 10 for an snc pair over a field: let `x` be a closed point that is a stratum, `z_i` local equations at `x`, and `α ∈ Δ_x` with coordinates linearly independent over `ℚ`. If `u = Φ_x(α)` and `r(w) = u`, then `w = u`.

The centre of `u` is `x`, since `𝔭_α` is the maximal ideal (Proposition 7.2.6). The centre of `u` is a generization of the generic point `η` of the stratum through the centre of `w`, and `η` is a generization of the centre of `w`. The point `x` is closed, so the centre of `w` is `x`. The retraction keeps the coordinates along the components, so `|z_i|_w = |z_i|_u = e^{-α_i}`, and then `|·|_w = |·|_α` on `𝒪_{X,x}` by Proposition 7.2.6.

## Main results

* `Singularity.LinkPoint.IsRetraction.eq_of_linearIndependent`: Theorem 7.5.3(4), the fibre of `r` over `Φ_x(α)` is a point.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

namespace LinkPoint

variable [IsLocallyNoetherian X]

/-- Theorem 7.5.3(4), one point fibres: let `(X, π)` be an snc pair over a field `k`, `x` a closed point that is a stratum, `z_i` local equations at `x`, and `α ∈ Δ_x` with coordinates linearly independent over `ℚ`. If `u = Φ_x(α)` and `u = r(w)`, then `w = u`. -/
theorem IsRetraction.eq_of_linearIndependent {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) {x : X} (hx : IsStratumPoint π x) (hxc : IsClosed {x})
    {T : Finset (Set X)} {z : T → X.presheaf.stalk x} (hz : IsLocalEquations π x T z)
    {α : T → ℝ} (hα : α ∈ stratumSimplex π x T) (hlin : LinearIndependent ℚ α)
    {u w : LinkPoint X π} (hu : u.IsMonomialAt x z α) (hwu : w.IsRetraction u) : w = u := by
  have hα0 : 0 ≤ α := fun i => hα.1 i
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hx
  have := hπ.isRegularScheme x
  have := hπ.isRegularScheme u.centre
  let : Algebra k (X.presheaf.stalk x) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ x trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  let : Algebra k (X.presheaf.stalk u.centre) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ u.centre trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  -- the centre of `u` is `x`
  obtain ⟨h, hc, -⟩ := hu.isMonomialAt_centre (k := k) (j := id) hα0 hzm hd hexp
    (fun i => iff_of_true (pos_of_linearIndependent hα0 hlin i) (Set.mem_range_self i))
    Function.injective_id
  have hux : u.centre = x := eq_of_comap_maximalIdeal_eq h (specializes_refl x) (by
    rw [hc, weightPrime_eq_maximalIdeal_of_linearIndependent hα0 hlin hzm,
      TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id])
  -- the centre of `w` is `x`
  have hcl : ∀ {y : X}, x ⤳ y → y = x := fun hy => by
    have hy := specializes_iff_mem_closure.mp hy
    rwa [hxc.closure_eq, Set.mem_singleton_iff] at hy
  have hcw : ∀ i : T, u.componentWeight i.1 = w.componentWeight i.1 := fun i => by
    have hi : i.1 ∈ componentsThrough π x := by
      rw [← hz.1]
      exact i.2
    exact hwu.componentWeight_eq f hπ hi.1
  obtain ⟨η, -, hηw, -, T', z', -, hv⟩ := hwu
  have hηx : η = x := hcl (by rw [← hux]; exact hv.1)
  have hwx : w.centre = x := hcl (by rw [← hηx]; exact hηw)
  have h' : w.centre ⤳ x := specializes_of_eq hwx
  -- `|z_i|_w = e^{-α_i}`, and so `|·|_w = |·|_α` on `𝒪_{X,x}` by Proposition 7.2.6
  let v := comapSeminorm w.seminorm (X.presheaf.stalkSpecializes h').hom
  have hvb : ∀ a, v a ≤ 1 := fun a => w.le_one _
  have hvz : ∀ i, v (z i) = Real.exp (-α i) := fun i => by
    have hn : w.idealNorm (componentIdeal i.1) = v (z i) := by
      rw [BethPoint.idealNorm_eq_seminormIdeal_comapSeminorm w.toBethPoint h', hz.2 i]
      exact seminormIdeal_span_singleton hvb (z i)
    have hαi : w.componentWeight i.1 = α i :=
      (hcw i).symm.trans (componentWeight_eq_of_isMonomialAt (k := k) hπ hx hz hα0 hu i)
    have hpos : 0 < v (z i) := by
      refine (apply_nonneg v (z i)).lt_of_ne fun h0 => ?_
      rw [componentWeight, hn, ← h0, Real.log_zero, neg_zero] at hαi
      exact (pos_of_linearIndependent hα0 hlin i).ne hαi
    rw [← hαi, componentWeight, hn, neg_neg, Real.exp_log hpos]
  have hw : w.IsMonomialAt x z α := ⟨h', fun a =>
    apply_eq_monomialNorm_of_linearIndependent hα0 hlin hexp v
      (fun a b => seminorm_add_le_max _ hvb a b) hvb hvz a⟩
  exact eq_of_isMonomialAt hw hu

end LinkPoint

end Singularity
