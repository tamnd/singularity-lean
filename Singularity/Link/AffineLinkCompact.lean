/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Order.Lattice
import Singularity.Link.Seminorms

/-!
# The normalized link of an affine scheme is compact and Hausdorff

This file proves Proposition 2.2.5 of Volume 10 of the handbook with the proof of the book. Let `A`
be a `k`-algebra and `π = (π_1, ..., π_r)` an ideal of `A`, given by a finite nonempty set `s` of
generators. The normalized link `L(Spec A, π)` of Definition 2.2.4 is the set of bounded
multiplicative seminorms `w` on `A` with `|c|_w = 1` for `c ∈ k^×` and `max_i |π_i|_w = e⁻¹`, with
the topology of pointwise convergence. Here a point is the function `f ↦ |f|_w`, so the link is a
subset of `A → ℝ` with the product topology (`Singularity.affineNormalizedLink`), and this is the
topology of pointwise convergence.

The proof is the one of the book. The set lies in the cube `[0, 1]^A`, which is compact by
Tychonoff's theorem. Each defining condition involves finitely many coordinates and is an equality or
a non-strict inequality between continuous functions, so the set is closed in the cube
(`Singularity.isClosed_range_coe_boundedSeminorm` for the conditions of a bounded seminorm). A closed
subset of a compact set is compact, and a subspace of the Hausdorff space `A → ℝ` is Hausdorff.

The book assumes that `A` is of finite type over `k`. The proof does not use it.

Theorem 7.4.1 proves the same for every quasi-compact locally Noetherian scheme
(`Singularity.LinkPoint.compactSpace` and `Singularity.LinkPoint.t2Space`), and
`Singularity.LinkPoint.range_sectionValue_top` identifies the points of `L(X, π)` for an affine
scheme `X` with the functions of this file. The condition on `k^×` holds for every bounded
seminorm (`Singularity.affineNormalizedLink_eq`).

## Main results

* `Singularity.affineNormalizedLink`: Definition 2.2.4, the normalized link of `(Spec A, π)` as a
  set of functions `A → ℝ`.
* `Singularity.affineNormalizedLink_eq`: the condition on `k^×` is automatic.
* `Singularity.isClosed_affineNormalizedLink`: it is closed for the topology of pointwise
  convergence.
* `Singularity.isCompact_affineNormalizedLink`: Proposition 2.2.5, it is compact.
* `Singularity.compactSpace_affineNormalizedLink` and `Singularity.t2Space_affineNormalizedLink`:
  Proposition 2.2.5, as a space it is compact and Hausdorff.
-/

namespace Singularity

variable (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- **The normalized link, affine case** (Definition 2.2.4 of Volume 10). For a `k`-algebra `A`
and a finite nonempty set `s` of generators of an ideal `π` of `A`, the functions `t : A → ℝ` that
are multiplicative seminorms bounded by `1` with `t c = 1` for every nonzero `c ∈ k` and
`max_{f ∈ s} t f = e⁻¹`. -/
def affineNormalizedLink {s : Finset A} (hs : s.Nonempty) : Set (A → ℝ) :=
  {t | t ∈ Set.range (boundedSeminormCoe A) ∧ (∀ c : k, c ≠ 0 → t (algebraMap k A c) = 1) ∧
    s.sup' hs t = Real.exp (-1)}

variable {k}

/-- A multiplicative seminorm bounded by `1` takes the value `1` at every nonzero `c ∈ k`, since
`|c| |c⁻¹| = 1` and both factors are at most `1`. -/
theorem map_algebraMap_eq_one_of_le_one {v : MulRingSeminorm A} (hv : ∀ x, v x ≤ 1) {c : k}
    (hc : c ≠ 0) : v (algebraMap k A c) = 1 := by
  have h := congrArg v (show algebraMap k A c * algebraMap k A c⁻¹ = 1 by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one])
  rw [map_mul, map_one] at h
  nlinarith [hv (algebraMap k A c), hv (algebraMap k A c⁻¹), apply_nonneg v (algebraMap k A c),
    apply_nonneg v (algebraMap k A c⁻¹)]

variable {s : Finset A} (hs : s.Nonempty)

/-- The condition on `k^×` in Definition 2.2.4 is automatic: the normalized link of `(Spec A, π)`
is the set of multiplicative seminorms bounded by `1` with `max_{f ∈ s} t f = e⁻¹`, the set of
`Singularity.LinkPoint.range_sectionValue_top`. -/
theorem affineNormalizedLink_eq : affineNormalizedLink k hs =
    {t | t ∈ Set.range (boundedSeminormCoe A) ∧ s.sup' hs t = Real.exp (-1)} := by
  ext t
  constructor
  · rintro ⟨ht, -, hπ⟩
    exact ⟨ht, hπ⟩
  · rintro ⟨⟨⟨v, hv⟩, rfl⟩, hπ⟩
    exact ⟨⟨⟨v, hv⟩, rfl⟩, fun c hc => map_algebraMap_eq_one_of_le_one hv hc, hπ⟩

/-- The normalized link of `(Spec A, π)` is closed in `A → ℝ` for the topology of pointwise
convergence. -/
theorem isClosed_affineNormalizedLink : IsClosed (affineNormalizedLink k hs) := by
  have hk : IsClosed {t : A → ℝ | ∀ c : k, c ≠ 0 → t (algebraMap k A c) = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  have hπ : IsClosed {t : A → ℝ | s.sup' hs t = Real.exp (-1)} :=
    isClosed_eq (Continuous.finset_sup'_apply (f := fun f (t : A → ℝ) => t f) hs
      fun f _ => continuous_apply f) continuous_const
  exact isClosed_range_coe_boundedSeminorm.inter (hk.inter hπ)

/-- **The normalized link is compact** (Proposition 2.2.5 of Volume 10). The normalized link of
`(Spec A, π)` is a compact subset of `A → ℝ`: it is a closed subset of the cube `[0, 1]^A`. -/
theorem isCompact_affineNormalizedLink : IsCompact (affineNormalizedLink k hs) :=
  isCompact_range_coe_boundedSeminorm.of_isClosed_subset (isClosed_affineNormalizedLink hs)
    fun _ ht => ht.1

/-- **The normalized link is compact** (Proposition 2.2.5 of Volume 10), as a space with the
topology of pointwise convergence. -/
theorem compactSpace_affineNormalizedLink : CompactSpace (affineNormalizedLink k hs) :=
  isCompact_iff_compactSpace.1 (isCompact_affineNormalizedLink hs)

/-- **The normalized link is Hausdorff** (Proposition 2.2.5 of Volume 10), as a space with the
topology of pointwise convergence. -/
theorem t2Space_affineNormalizedLink : T2Space (affineNormalizedLink k hs) :=
  inferInstance

end Singularity
