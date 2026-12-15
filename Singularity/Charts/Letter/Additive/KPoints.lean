/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Points with coordinates in an infinite field

Block B3.3 of round R1 of Statement C (issue #1435), step (8) of the proof of the existence of
additive covers. Let `k` be an infinite field and `R` a domain over `k`. Finitely many nonzero
polynomials over `R` are all nonzero at some point whose coordinates lie in the image of `k`.

The product of the polynomials is nonzero, and a polynomial over a domain that vanishes on a box
with infinite sides is zero. The image of `k` in `R` is infinite, since `algebraMap k R` is
injective, so some point of that box keeps the product nonzero.

## Main results

* `Letter.exists_eval_algebraMap_ne_zero`: a point with coordinates in `k` at which finitely many
  nonzero polynomials over `R` are nonzero.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open MvPolynomial

/-- **Points over an infinite field.** For `k` an infinite field and `R` a domain over `k`, finitely
many nonzero polynomials over `R` are all nonzero at some point with coordinates in `k`. -/
theorem exists_eval_algebraMap_ne_zero {k R σ ι : Type*} [Field k] [Infinite k] [CommRing R]
    [IsDomain R] [Algebra k R] (s : Finset ι) (F : ι → MvPolynomial σ R)
    (hF : ∀ i ∈ s, F i ≠ 0) :
    ∃ x : σ → k, ∀ i ∈ s, eval (fun j => algebraMap k R (x j)) (F i) ≠ 0 := by
  classical
  have hP : ∏ i ∈ s, F i ≠ 0 := Finset.prod_ne_zero_iff.2 hF
  have hinf : (Set.range (algebraMap k R)).Infinite :=
    Set.infinite_range_of_injective (algebraMap k R).injective
  by_contra hall
  refine hP (funext_set (fun _ : σ => Set.range (algebraMap k R)) (fun _ => hinf) ?_)
  intro z hz
  choose x hx using fun j => hz j (Set.mem_univ j)
  have hzx : z = fun j => algebraMap k R (x j) := funext fun j => (hx j).symm
  subst hzx
  rw [map_zero]
  push Not at hall
  obtain ⟨i, hi, h0⟩ := hall x
  rw [map_prod]
  exact Finset.prod_eq_zero hi h0

end Singularity.Charts.Letter
