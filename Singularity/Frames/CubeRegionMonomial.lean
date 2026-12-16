/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeRegionFrame

/-!
# Boundary monomials on the cube region frame

This file is part of item PC.9 of Statement P on issue #1432. On the cube region frame every coordinate `t_v` is a boundary monomial: it is a unit off the boundary near every point.

## The proof

A nonzero germ whose ideal contains a power of the boundary lies outside every prime off the boundary, so it is a unit at such a prime. At a point of the cube region, the germ of `t_v` generates the stalk of `(t_v) + π^(N_v)`, which contains `π^(N_v)`, and it is nonzero. Restricting to the open set keeps both facts.

## Main results

* `LinkFrame.isBoundaryMonomialAt_of_pow_le`, `LinkFrame.isBoundaryMonomialAt_restrictOpen`: boundary monomials from the boundary.
* `LinkFrame.CubeFrame.isBoundaryMonomialAt_coord_regionFrame`: the coordinates are boundary monomials on the cube region frame.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **Boundary monomials from the boundary.** A nonzero germ `a` at `z` whose ideal contains a power of the boundary is a boundary monomial: at a prime off the boundary, `a` lies outside the prime, so it is a unit there. -/
theorem isBoundaryMonomialAt_of_pow_le {z : A.X} {a : A.X.presheaf.stalk z} (ha : a ≠ 0) {N : ℕ}
    (h : stalkIdeal A.boundary z ^ N ≤ Ideal.span {a}) : A.IsBoundaryMonomialAt z a := by
  have hK : algebraMap (A.X.presheaf.stalk z) A.X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha
  refine ⟨Units.mk0 _ hK, Subgroup.mem_iInf.2 fun p => Subgroup.mem_iInf.2 fun hp => ?_, rfl⟩
  have hap : a ∈ p.asIdeal.primeCompl := fun hap =>
    hp (Ideal.IsPrime.le_of_pow_le (h.trans ((Ideal.span_singleton_le_iff_mem _).2 hap)))
  have h2 : ((Units.mk0 _ hK)⁻¹ : A.X.functionFieldˣ).val ∈ Localization.subalgebra
      A.X.functionField p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors :=
    ⟨1, a, hap, by rw [IsFractionRing.mk'_eq_div, map_one, one_div]; rfl⟩
  exact ⟨⟨⟨_, Subalgebra.algebraMap_mem _ a⟩, ⟨_, h2⟩, Subtype.ext (Units.mk0 _ hK).mul_inv,
    Subtype.ext (Units.mk0 _ hK).inv_mul⟩, Units.ext rfl⟩

/-- **Boundary monomials on a torus stable open set.** If the germ at `z ∈ W` of a global section `s` is nonzero and its ideal contains a power of the boundary, then its germ on `A|W` is a boundary monomial. -/
theorem isBoundaryMonomialAt_restrictOpen (W : A.StableOpen) (z : W.U.toScheme) (s : Γ(A.X, ⊤))
    (hs : A.X.presheaf.germ ⊤ (W.U.ι z) trivial s ≠ 0) {N : ℕ}
    (h : stalkIdeal A.boundary (W.U.ι z) ^ N ≤
      Ideal.span {A.X.presheaf.germ ⊤ (W.U.ι z) trivial s}) :
    (A.restrictOpen W).IsBoundaryMonomialAt z
      ((A.restrictOpen W).X.presheaf.germ ⊤ z trivial (W.U.ι.appTop s)) := by
  have heq : W.U.toScheme.presheaf.germ ⊤ z trivial (W.U.ι.appTop s) =
      (W.U.ι.stalkMap z).hom (A.X.presheaf.germ ⊤ (W.U.ι z) trivial s) :=
    (Scheme.Hom.germ_stalkMap_apply _ ⊤ z trivial s).symm
  have hφ : Function.Injective (W.U.ι.stalkMap z).hom :=
    (asIso (W.U.ι.stalkMap z)).commRingCatIsoToRingEquiv.injective
  have hspan : (Ideal.span {A.X.presheaf.germ ⊤ (W.U.ι z) trivial s}).map (W.U.ι.stalkMap z).hom =
      Ideal.span {(W.U.ι.stalkMap z).hom (A.X.presheaf.germ ⊤ (W.U.ι z) trivial s)} := by
    rw [Ideal.map_span, Set.image_singleton]
  refine isBoundaryMonomialAt_of_pow_le (N := N) ?_ ?_
  · show W.U.toScheme.presheaf.germ ⊤ z trivial (W.U.ι.appTop s) ≠ 0
    rw [heq]
    exact fun h0 => hs (hφ (h0.trans (map_zero _).symm))
  · show stalkIdeal (A.boundary.comap W.U.ι) z ^ N ≤
      Ideal.span {W.U.toScheme.presheaf.germ ⊤ z trivial (W.U.ι.appTop s)}
    rw [stalkIdeal_comap, pullbackIdealAt, ← Ideal.map_pow, heq, ← hspan]
    exact Ideal.map_mono h

namespace CubeFrame

variable {S : Finset Patching.Var} (C : A.CubeFrame S) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X}
  [IsIntegral Y] (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N)
  (hf : IsNormalizedBlowup f C.regionIdeal)

/-- At a point of the open set of the cube region, the germ of `t_v` generates an ideal that contains `π^(N_v)`. -/
theorem pow_boundary_le_span_coord {y : Y} (hy : y ∈ C.regionOpenSet hint hf) (v : S) :
    stalkIdeal (C.frame.blowupFrame hint C.isStable_regionIdeal hf).boundary y ^
      ⌈(v : Patching.Var).bound⌉₊ ≤
        Ideal.span {Y.presheaf.germ ⊤ y trivial (f.appTop (C.coord v))} := by
  rw [← (C.mem_regionOpenSet_iff hint hf y).1 hy v]
  change stalkIdeal (C.frame.boundary.comap f) y ^ ⌈(v : Patching.Var).bound⌉₊ ≤
    stalkIdeal ((C.coordIdeal v).comap f) y
  rw [stalkIdeal_comap _ f, stalkIdeal_comap _ f, pullbackIdealAt, pullbackIdealAt, ← Ideal.map_pow]
  refine Ideal.map_mono ?_
  rw [coordIdeal, stalkIdeal_sup, stalkIdeal_pow]
  exact le_sup_right

/-- **On the region frame every coordinate `t_v` is a boundary monomial.** At `z` over `y ∈ Y`, the germ of `t_v` generates the stalk of `(t_v) + π^(N_v)`, which contains `π^(N_v)`. -/
theorem isBoundaryMonomialAt_coord_regionFrame (z : (C.regionFrame hint hf).X) (v : S) :
    (C.regionFrame hint hf).IsBoundaryMonomialAt z ((C.regionFrame hint hf).X.presheaf.germ ⊤ z
      trivial ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) :=
  isBoundaryMonomialAt_restrictOpen (C.regionOpen hint hf) z _ (C.germ_appTop_coord_ne_zero hf _ v)
    (C.pow_boundary_le_span_coord hint hf z.2 v)

end CubeFrame

end LinkFrame

end Singularity
