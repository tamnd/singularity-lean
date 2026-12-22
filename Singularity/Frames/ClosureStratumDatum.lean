/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer
import Singularity.Frames.NonValuativePatching
import Singularity.Frames.NormalizationRegular
import Singularity.Frames.StratumDatum

/-!
# The stratum datum at a point over the kernel point

For Statement P (node SG0V10110G), item L11' of clause (d), step b1, on issue #1432. Let `A_V` be the frame on the open set `V` of a stable log resolution `g : Y ⟶ X` of `J (b + π^M)`, with `b` the bad ideal of the closure of the kernel point `ξ` of a point `m` of the link of `A`. Let `y` be a point of `V` over `ξ`. The closure of `y` in `V` is recorded as a stratum datum of `A_V` with no boundary components (`r = 0`), the cut ideal `φ = π_V` and the snc ideal `σ = 𝒪`, and with `c x` the height of the ideal of the closure at `x`.

It is a stratum of `A_V` when `m` is maximal in its fibre and not valuative:
* the ideal of the closure is invariant (`isInvariant_componentIdeal_localFrame`) and nonzero, as `y` is not the generic point of `V`: otherwise `ξ` is the generic point of `X` and `m` is valuative;
* `y` is off the boundary of `A_V`, since `ξ` is off the boundary of `A`;
* off the boundary of `A_V` the closure of `y` is regular (`isRegularLocalRing_closure_localFrame`), so the ideal of the closure is cut by `c x` members of a regular system of parameters (`IsTransverseCut.of_isRegularLocalRing_quotient`);
* the conditions on `σ` hold since its support is empty.

## Main definitions

* `Singularity.LinkFrame.IsStableLogResolution.stratumDatum_localFrame`: the stratum datum of the closure of `y` in `A_V`.

## Main results

* `Singularity.LinkFrame.IsStableLogResolution.notMem_boundary_localFrame`: a point of `V` over a point off the boundary of `A` is off the boundary of `A_V`.
* `Singularity.LinkFrame.IsStableLogResolution.isTransverseCut_localFrame`: the closure of `y` is a transverse cut off the boundary of `A_V`.
* `Singularity.LinkFrame.IsStableLogResolution.isStratum_stratumDatum_localFrame`: the datum is a stratum of `A_V`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace LinkFrame

section Boundary
variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J I b : A.X.IdealSheafData} {M : ℕ}
  {Y : Scheme.{u}} {g : Y ⟶ A.X}

/-- **A point of `V` over a point off the boundary of `A` is off the boundary of `A_V`**: the boundary of `A_V` is pulled back from the boundary of `A`. -/
theorem IsStableLogResolution.notMem_boundary_localFrame
    (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support)
    {y : (hLR.localFrame hint hbinv hb0).X}
    (hy : hLR.localMap hint hbinv hb0 y ∉ A.boundary.support) :
    y ∉ (hLR.localFrame hint hbinv hb0).boundary.support :=
  fun h => hy ((mem_support_comap g A.boundary _).1 ((mem_support_comap _ _ _).1 h))

end Boundary

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J I : A.X.IdealSheafData} {M : ℕ}
  {Y : Scheme.{u}} {g : Y ⟶ A.X} {m : A.Link}
  (hLR : A.IsStableLogResolution (J * (A.closureBadIdeal m.kernelPoint ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant (A.closureBadIdeal m.kernelPoint))
  (hb0 : ∃ x, x ∉ (A.closureBadIdeal m.kernelPoint).support)

/-- **The stratum datum of the closure of `y`** in `A_V`: no boundary components, the cut ideal `π_V`, the snc ideal `𝒪`, and `c x` the height of the ideal of the closure of `y` at `x`. -/
noncomputable def IsStableLogResolution.stratumDatum_localFrame
    (y : (hLR.localFrame hint hbinv hb0).X) : (hLR.localFrame hint hbinv hb0).StratumDatum where
  ξ := y
  r := 0
  c x := (stalkIdeal (componentIdeal {y}) x).height.toNat
  E := Fin.elim0
  φ := (hLR.localFrame hint hbinv hb0).boundary
  σ := ⊤

variable (hJ : A.IsStable J) (hbM : A.IsStable (A.closureBadIdeal m.kernelPoint ⊔ A.boundary ^ M))
  {y : (hLR.localFrame hint hbinv hb0).X} (hy : hLR.localMap hint hbinv hb0 y = m.kernelPoint)
include hJ hbM hy

/-- **The closure of `y` is a transverse cut off the boundary of `A_V`**, with no boundary parameters and `c x` further parameters. At a point `x` of the closure off the boundary, `𝒪_x` is regular, and so is `𝒪_x / I_x` for the ideal `I` of the closure (`isRegularLocalRing_closure_localFrame`). -/
theorem IsStableLogResolution.isTransverseCut_localFrame {x : (hLR.localFrame hint hbinv hb0).X}
    (hx : x ∈ closure {y}) (hxπ : x ∉ (hLR.localFrame hint hbinv hb0).boundary.support) :
    IsTransverseCut (hLR.localFrame hint hbinv hb0).boundary
      (Fin.elim0 : Fin 0 → (hLR.localFrame hint hbinv hb0).X.IdealSheafData)
      (stalkIdeal (componentIdeal {y}) x).height.toNat (componentIdeal {y}) x := by
  have : IsRegularLocalRing ((hLR.localFrame hint hbinv hb0).X.presheaf.stalk x) :=
    (hLR.localFrame hint hbinv hb0).regular_off_boundary hxπ
  have hxs : x ∈ (componentIdeal {y}).support := by
    rw [← SetLike.mem_coe, coe_support_componentIdeal_singleton]
    exact hx
  refine IsTransverseCut.of_isRegularLocalRing_quotient hxπ hxs ?_
  obtain ⟨z, rfl⟩ : x ∈ Set.range (componentIdeal {y}).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hxs
  exact (isRegularLocalRing_stalk_subscheme_iff y z).1
    (hLR.isRegularLocalRing_closure_localFrame hint hbinv hb0 hJ hbM hy z hxπ)

/-- **The closure of `y` is a stratum of `A_V`** when `m` is maximal in its fibre and not valuative. The ideal of the closure is nonzero: if it were zero, `y` would be the generic point of `V`, so `ξ = g y` would be the generic point of `X`, and `m` would be valuative. -/
theorem IsStableLogResolution.isStratum_stratumDatum_localFrame (hm : IsMaximalInFibre m)
    (hval : ¬ m.IsValuative) : (hLR.stratumDatum_localFrame hint hbinv hb0 y).IsStratum where
  isInvariant := hLR.isInvariant_componentIdeal_localFrame hint hbinv hb0 hJ hbM hy hm
  ne_bot h := by
    change componentIdeal {y} = ⊥ at h
    have hs := coe_support_componentIdeal_singleton y
    rw [h, Scheme.IdealSheafData.support_bot, TopologicalSpace.Closeds.coe_top] at hs
    refine hval (m.isValuative_of_kernelPoint_eq_genericPoint ?_)
    have := hLR.isIntegral
    have hk : y = genericPoint (hLR.localFrame hint hbinv hb0).X :=
      (show IsGenericPoint y ⊤ from hs.symm).eq (genericPoint_spec _)
    rw [← hy, hk]
    exact (congrArg g (hLR.localOpen hint hbinv hb0).ι_genericPoint).trans
      (apply_genericPoint_of_preservesGenericPoints hLR.isNormalizedBlowup.preservesGenericPoints)
  isStable_φ := (hLR.localFrame hint hbinv hb0).isStable_boundary
  invertible_φ := (hLR.localFrame hint hbinv hb0).boundary_invertible
  notMem_φ := hLR.notMem_boundary_localFrame hint hbinv hb0 (by
    change hLR.localMap hint hbinv hb0 y ∉ A.boundary.support
    rw [hy]
    exact kernelPoint_notMem_boundary m)
  isStable_σ := (hLR.localFrame hint hbinv hb0).isStable_top
  invertible_σ x := ⟨1, one_mem _, by
    change stalkIdeal ⊤ x = _
    rw [stalkIdeal_top, Ideal.span_singleton_one]⟩
  le := le_top
  isStable_E i := i.elim0
  invertible_E i := i.elim0
  cut _ hx hxπ := hLR.isTransverseCut_localFrame hint hbinv hb0 hJ hbM hy hx hxπ
  rc _ := Or.inr rfl
  snc x hx := by
    change x ∈ (⊤ : (hLR.localFrame hint hbinv hb0).X.IdealSheafData).support at hx
    rw [Scheme.IdealSheafData.support_top, ← SetLike.mem_coe,
      TopologicalSpace.Closeds.coe_bot] at hx
    exact hx.elim

end LinkFrame

end Singularity
