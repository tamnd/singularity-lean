/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.AwayOfFieldTorus
import Singularity.Frames.ClosureFrameConstraints
import Singularity.Frames.ClosureFrameTorusMap
import Singularity.Frames.CodimWitnessSubPER
import Singularity.Link.BoundaryCentres
import Singularity.Link.Separation

/-!
# The codimension of a closure frame

This file is part of item PC.9 of the route for Statement P (node SG0V10110G) on issue #1432, step L7. Let `Z` be a
closure frame of `A` with the constraints C1-C5 of step L6 (`Singularity.LinkFrame.ClosureFrame.L6Constraints`), let
`z` be a point of `Z` over `y` in `X`, and let `a` generate the boundary of `X` at `y`. The map of local rings
`𝒪_{X,y} → 𝒪_{Z,z}` and its extension `ρ` to `S = 𝒪_{X,y}[1/a]` form a witness map on the subring `S`
(`Singularity.LinkFrame.SubWitnessMap`):

* `S` is closed under the flows of `A` (the flow clause of a closure frame) and under the torus expansion
  (`Singularity.LinkFrame.IsTorusExpansion.coeff_mem_awayOfField`);
* `ρ` carries the flow `i` of `A` to the flow `i` of `Z` (the flow clause, with C2 to match the indices) and the torus
  expansion of `A` to that of `Z` (`Singularity.LinkFrame.ClosureFrame.torus_map_liftAwayOfField`);
* the domains (C1), the radii (C3) and the boundaries (C4) of the flows agree.

The inverse of a boundary monomial at `y` lies in `S` (`Singularity.LinkFrame.IsBoundaryMonomialAt.inv_mem_awayOfField`),
and `trdeg_k K(Z) = n(Z) + j(Z) < n(A) + j(A) = trdeg_k K(X)` (`Singularity.LinkFrame.ClosureFrame.n_add_j_lt`). So
a codimension bound `m` for `A` at `y` gives the bound `m` for `Z` at `z` (`SubWitnessMap.codimLEAtPoint` with no
loss). The centre `z` of a point of the link of `Z` is on the boundary of `Z`, so by C4 its image `y` is on the
boundary of `X`, and `y` is the centre of a point of the link of `A`. Hence `A.CodimLE m` gives `Z.CodimLE m`.

## Main definitions

* `Singularity.LinkFrame.ClosureFrame.subWitnessMap`: the witness map on `𝒪_{X,y}[1/a]` of a closure frame with the
  constraints of step L6.

## Main results

* `Singularity.LinkFrame.ClosureFrame.map_mem_boundary_support`: the image in `X` of a point of the boundary of `Z`
  is on the boundary of `X`.
* `Singularity.LinkFrame.ClosureFrame.codimLE`: if the codimension of `A` is at most `m` on its link, so is the
  codimension of `Z`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace LinkFrame

namespace ClosureFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} (C : A.ClosureFrame)

/-- Under C2, the flow of `A` that induces the flow `i` of `Z` is the flow `i` of `A`. -/
private theorem flowIndex_castOrderIso (hL : C.L6Constraints) (i : Fin A.chainLength) :
    C.flowIndex (Fin.castOrderIso hL.hlen.symm i) = i := by
  rw [hL.flowIndex_eq]
  exact Fin.ext rfl

/-- Under C1 and C2, the flow `i` of `Z` is read at `z` exactly when the flow `i` of `A` is read at the image of
`z`. -/
private theorem inDom_castOrderIso_iff (hL : C.L6Constraints) (z : C.frame.X) (i : Fin A.chainLength) :
    InDom C.frame.flowDomain (Fin.castOrderIso hL.hlen.symm i) z ↔
      InDom A.flowDomain i ((C.ν ≫ C.ideal.subschemeι) z) := by
  rw [inDom_preimage (hL.flowDomain_eq _), C.flowIndex_castOrderIso hL]

/-- `trdeg_k K(Z) ≤ trdeg_k K(X)`: both are `n + j` (`LinkFrame.trdeg_eq`), and `n(Z) + j(Z) < n(A) + j(A)`. -/
private theorem trdeg_toNat_le :
    (@Algebra.trdeg k C.frame.X.functionField _ _ C.frame.algebraFunctionField).toNat ≤
      (@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toNat := by
  rw [C.frame.trdeg_eq, A.trdeg_eq, ← Nat.cast_add, ← Nat.cast_add, Cardinal.toNat_natCast,
    Cardinal.toNat_natCast]
  exact C.n_add_j_lt.le

/-- **The witness map of a closure frame on `𝒪_{X,y}[1/a]`.** Let `Z` satisfy the constraints of step L6, let `z` be
a point of `Z` over `y` in `X`, and let `a` generate the boundary of `X` at `y`. The map of local rings at `z`, its
extension `ρ` to `S = 𝒪_{X,y}[1/a]` (which exists since `ρ(a) ≠ 0`, by C4), the equality of ranks and the order
isomorphism of the chains of C2 form a witness map from `A` at `y` to `Z` at `z` on `S`. -/
noncomputable def subWitnessMap (hL : C.L6Constraints) (z : C.frame.X)
    {a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)}
    (ha : stalkIdeal A.boundary ((C.ν ≫ C.ideal.subschemeι) z) = Ideal.span {a}) (ha0 : a ≠ 0) :
    A.SubWitnessMap C.frame ((C.ν ≫ C.ideal.subschemeι) z) z where
  φ := ((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom
  isLocalHom := inferInstance
  S := (awayOfField A.X.functionField a ha0).toSubring
  germ_mem g := Subalgebra.algebraMap_mem _ g
  ι := C.liftAwayOfFieldS z ha0 (C.germMap_ne_zero z (hL.boundary_eq z).le ha)
  ι_algebraMap g := C.liftAwayOfFieldS_algebraMap z ha0 _ g
  eT := (finCongr C.rank_eq.symm).toEmbedding
  eC := (Fin.castOrderIso hL.hlen.symm).toOrderEmbedding
  flow_mem i hi g m := by
    have h := C.flow_mem _ z ((C.inDom_castOrderIso_iff hL z i).2 hi) a ha0 ha g g.2 m
    rw [C.flowIndex_castOrderIso hL] at h
    exact h
  flow_map i hi g m := by
    refine (C.coeff_flow_liftAwayOfField (Fin.castOrderIso hL.hlen.symm i) z
      ((C.inDom_castOrderIso_iff hL z i).2 hi) ha0 ha
      (C.germMap_ne_zero z (hL.boundary_eq z).le ha) g m).trans ?_
    exact congrArg (liftAwayOfField A.X.functionField a ha0 (C.germMap z)
      (C.germMap_ne_zero z (hL.boundary_eq z).le ha))
      (Subtype.ext (congrArg (fun j => PowerSeries.coeff m (A.flow j (g : A.X.functionField)))
        (C.flowIndex_castOrderIso hL i)))
  flow_fix j hj _ _ := (hj ⟨_, (Fin.castOrderIso hL.hlen.symm).apply_symm_apply j⟩).elim
  dom_map i := (C.inDom_castOrderIso_iff hL z i).symm
  torus_mem _ hτ g β := hτ.coeff_mem_awayOfField ha ha0 g.2 β
  torus_map _ _ hτ hτ' g := C.torus_map_liftAwayOfField z ha ha0 _ hτ hτ' g
  radius_eq i := (hL.radius_eq _).trans (congrArg A.radius (C.flowIndex_castOrderIso hL i))
  boundary_map := hL.boundary_eq z

/-- The image in `X` of a point `z` of the boundary of `Z` is on the boundary of `X`: by C4, the boundary of `Z` at
`z` is generated by that of `X` at the image of `z`, which is the unit ideal off the boundary. -/
theorem map_mem_boundary_support (hL : C.L6Constraints) {z : C.frame.X} (hz : z ∈ C.frame.boundary.support) :
    (C.ν ≫ C.ideal.subschemeι) z ∈ A.boundary.support := by
  by_contra hy
  have h := hL.boundary_eq z
  rw [stalkIdeal_eq_top_of_notMem hy, Ideal.map_top] at h
  have hle := stalkIdeal_le_maximalIdeal hz
  rw [h, top_le_iff] at hle
  exact (maximalIdeal.isMaximal _).ne_top hle

/-- **The codimension of a closure frame.** If `Z` satisfies the constraints of step L6 and the codimension of `A` is
at most `m` on its link, then so is the codimension of `Z`. The centre `z` of a point of the link of `Z` is on the
boundary of `Z`, so its image `y` is on the boundary of `X` and is the centre of a point of the link of `A`, where
the codimension is at most `m`. Take a generator `a` of the boundary of `X` at `y`: the witness map on
`𝒪_{X,y}[1/a]` carries the bound to `z`, since the inverses of boundary monomials lie in `𝒪_{X,y}[1/a]` and
`trdeg_k K(Z) ≤ trdeg_k K(X)`. -/
theorem codimLE (hL : C.L6Constraints) {m : ℕ} (hcod : A.CodimLE m) : C.frame.CodimLE m := by
  intro w
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have hz : w.centre ∈ C.frame.boundary.support :=
    (BethPoint.idealNorm_lt_one_iff w.toBethPoint).1 w.idealNorm_boundary_lt_one
  obtain ⟨a, ha, hspan⟩ := A.boundary_invertible ((C.ν ≫ C.ideal.subschemeι) w.centre)
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have h0 : stalkIdeal A.boundary ((C.ν ≫ C.ideal.subschemeι) w.centre) ≠ ⊥ := by
    rw [hspan, ne_eq, Ideal.span_singleton_eq_bot]
    exact ha0
  obtain ⟨w', hw'⟩ :=
    BethPoint.exists_linkPoint_centre_of_isReduced (C.map_mem_boundary_support hL hz) h0
  have hcod' : A.CodimLEAtPoint ((C.ν ≫ C.ideal.subschemeι) w.centre) m := hw' ▸ hcod w'
  exact (C.subWitnessMap hL w.centre hspan ha0).codimLEAtPoint (c := 0) hcod'
    (fun _ hn => hn.inv_mem_awayOfField hspan ha0) ((C.trdeg_toNat_le).trans (Nat.le_add_right _ 0))

end ClosureFrame

end LinkFrame

end Singularity
