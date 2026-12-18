/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.AwayOfField
import Singularity.Frames.BoundaryMonomialIntegral

/-!
# Boundary monomials in the subring `𝒪_{X,y}[1/a]`

This file is part of item PC.9 of the route for Statement P (node SG0V10110G) on issue #1432, step L7: the subring
`S = 𝒪_{X,y}[1/a]` of `K(X)` (`Singularity.awayOfField`), for a generator `a` of the boundary `π` at a point `y`,
is the ring that the witness maps of a closure frame read the flows on. A boundary monomial `n` at `y` becomes a
unit of `S`: its inverse lies in `S` (`Singularity.LinkFrame.IsBoundaryMonomialAt.inv_mem_awayOfField`). This is the
hypothesis on `n` of the normalized expansion of a witness map on a subring.

## The proof

The generator `a` lies in the radical of `n 𝒪_{X,y}` (`Singularity.LinkFrame.IsBoundaryMonomialAt.mem_radical`), so
`c n = a ^ m` for a germ `c` and some `m`. Then `c ≠ 0`, since `a ≠ 0` in the domain `𝒪_{X,y}`, and
`n⁻¹ = c / a ^ m` lies in `S`.

## Main results

* `Singularity.LinkFrame.IsBoundaryMonomialAt.inv_mem_awayOfField`: the inverse of a boundary monomial at `y`
  lies in `𝒪_{X,y}[1/a]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **The inverse of a boundary monomial lies in `𝒪_{X,y}[1/a]`.** If `a` generates the boundary at `y` and `n` is
a boundary monomial at `y`, then `n⁻¹ ∈ 𝒪_{X,y}[1/a]`: since `a ∈ √(n)`, `c n = a ^ m` for a germ `c`, and
`n⁻¹ = c / a ^ m`. -/
theorem IsBoundaryMonomialAt.inv_mem_awayOfField {y : A.X} {a n : A.X.presheaf.stalk y}
    (ha : stalkIdeal A.boundary y = Ideal.span {a}) (ha0 : a ≠ 0) (hn : A.IsBoundaryMonomialAt y n) :
    (algebraMap _ A.X.functionField n)⁻¹ ∈ awayOfField A.X.functionField a ha0 := by
  obtain ⟨m, hm⟩ := hn.mem_radical ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
  have hc' : algebraMap _ A.X.functionField c * algebraMap _ A.X.functionField n =
      algebraMap _ A.X.functionField a ^ m := by
    rw [← map_mul, hc, map_pow]
  refine mem_awayOfField.2 ⟨c, m, ?_⟩
  rw [← hc', mul_inv, mul_inv_cancel_left₀]
  intro h0
  rw [h0, zero_mul, eq_comm] at hc'
  exact pow_ne_zero m ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0) hc'

end LinkFrame

end Singularity
