/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Singularity.Link.SncLocalEquations
import Singularity.Scheme.WeilDivisorMonomial

/-!
# The boundary of an snc pair as a divisor, and its dual graph

Handbook: Volume 10, Proposition 2.5.2(c)(d), Definition 7.5.1.

Proposition 2.5.2 of Volume 10 says that `ρ⁻¹(0)` is a simple normal crossings divisor whose dual
graph is a central vertex joined to three others, and that `𝔪 𝒪_W` is the invertible ideal of
`2 Ẽ + F_0 + F_1 + F_2`. For an snc pair `(X, π)` (`Singularity.IsSncPair`, Section 7.5), this
file links the components of the boundary and their multiplicities in
`Singularity/Link/Skeleton.lean` to the orders along prime divisors of
`Singularity/Scheme/WeilDivisor.lean`, and defines the dual graph of the boundary.

The multiplicity `m_Z` of `π` along a component `Z` is read at a point `x` of `Z` as the largest
`n` with `π_x ⊆ (I_{Z,x})^n` (`Singularity.boundaryMultiplicity`). At the generic point `η` of a
prime divisor on `Z`, this is `ord_η(π)` (`Singularity.ordAt_eq_boundaryMultiplicity`): the local
ring at `η` is a regular local ring of dimension one, so the local equations at `η` are a single
uniformizer `z` of `Z`, and `π_η = (z^{m_Z})`. At a prime divisor off the boundary the order is
zero (`Singularity.ordAt_eq_zero_of_notMem_support`). So `π` is the invertible ideal of
`∑ m_Z Z`.

The dual graph has the components of the boundary as vertices, with an edge between two
different components when they meet (`Singularity.boundaryDualGraph`).

## Main definitions

* `Singularity.boundaryDualGraph`: the dual graph of the boundary of `π`.

## Main results

* `Singularity.ordAt_eq_zero_of_notMem_support`: the order of an ideal sheaf at a point outside
  its support is zero.
* `Singularity.ordAt_eq_boundaryMultiplicity`: for an snc pair, the order of `π` at the generic
  point of a prime divisor on a component `Z` of the boundary is the multiplicity `m_Z`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing IsDiscreteValuationRing

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The order of an ideal sheaf at a point outside its support is zero: the stalk is the unit
ideal. -/
theorem ordAt_eq_zero_of_notMem_support {I : X.IdealSheafData} {η : X}
    (hη : η ∉ I.support) : ordAt I η = 0 := by
  rw [ordAt, stalkIdeal_eq_top_of_notMem hη, ordIdeal_top]

variable (π : X.IdealSheafData)

/-- The dual graph of the boundary `D = V(π)`: its vertices are the components `D_i` of `D`
(`boundaryComponents`), and two different components are joined by an edge when they meet. In
Proposition 2.5.2 of Volume 10 the boundary is `Ẽ ∪ F_0 ∪ F_1 ∪ F_2` and the dual graph joins `Ẽ`
to each `F_j`, with no other edges. -/
def boundaryDualGraph : SimpleGraph (boundaryComponents π) :=
  SimpleGraph.fromRel fun Z Z' => ((Z : Set X) ∩ Z').Nonempty

variable {π}

/-- Two components of the boundary are adjacent in the dual graph when they are different and
meet. -/
@[simp]
theorem boundaryDualGraph_adj {Z Z' : boundaryComponents π} :
    (boundaryDualGraph π).Adj Z Z' ↔ Z ≠ Z' ∧ ((Z : Set X) ∩ Z').Nonempty := by
  rw [boundaryDualGraph, SimpleGraph.fromRel_adj, Set.inter_comm (Z' : Set X), or_self]

/-- Let `(X, π)` be an snc pair with `X` locally Noetherian, `η` the generic point of a prime
divisor, `z` local equations at `η` of the components of the boundary through `η`, and `Z` a
component through `η`. Then `ord_η(π)` is the multiplicity `m_Z` of `π` along `Z`. The local ring at
`η` is a regular local ring of dimension one, hence a discrete valuation ring, its regular system of
parameters is a single uniformizer, and the local equations are distinct members of it up to units.
So `Z` is the only component through `η`, its local equation `z_Z` is a uniformizer, and
`π_η = (z_Z^{m_Z})` (`IsLocalEquations.stalkIdeal_eq_span_prod_pow`). -/
theorem ordAt_eq_boundaryMultiplicity [IsLocallyNoetherian X] (hπ : IsSncPair π) {η : X}
    (hη : IsPrimeDivisorPoint η)
    {T : Finset (Set X)} {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z)
    {Z : Set X} (hZ : Z ∈ componentsThrough π η) :
    ordAt π η = boundaryMultiplicity π η Z := by
  classical
  obtain ⟨s, hs, σ, hinj, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have := hπ.isRegularScheme η
  obtain ⟨_, _⟩ := isDomain_isIntegrallyClosed_of_isRegularScheme hπ.isRegularScheme η
  have := isDiscreteValuationRing_of_ringKrullDim_eq_one hη
  have hcard : s.card = 1 := by
    have h2 := hs.2
    rw [hη] at h2
    exact_mod_cast h2
  obtain ⟨σ₀, rfl⟩ := Finset.card_eq_one.mp hcard
  have hσ₀ : σ₀ ≠ 0 := (hs.prime (Finset.mem_singleton_self σ₀)).ne_zero
  have hmax : maximalIdeal (X.presheaf.stalk η) = Ideal.span {σ₀} := by
    rw [← hs.1, Finset.coe_singleton]
  have hZT : Z ∈ T := by
    rw [← Finset.mem_coe, hz.1]
    exact hZ
  let i : T := ⟨Z, hZT⟩
  have hTi : ∀ j : T, j = i := fun j => hinj (by
    rw [Finset.mem_singleton.mp (hσs j), Finset.mem_singleton.mp (hσs i)])
  have hirr : Irreducible (z i) := by
    have hzi := hassoc i
    rw [Finset.mem_singleton.mp (hσs i)] at hzi
    exact hzi.symm.irreducible (irreducible_of_span_eq_maximalIdeal σ₀ hσ₀ hmax)
  rw [ordAt, hz.stalkIdeal_eq_span_prod_pow hπ,
    Fintype.prod_eq_single i fun j hj => absurd (hTi j) hj, ordIdeal_span_singleton,
    hirr.addVal_pow]

end Singularity
