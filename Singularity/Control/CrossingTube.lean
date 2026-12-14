/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingSegment

/-!
# E6: the tube of the origin is open and not closed

This file proves the rest of Example 7.5.6(4) of Volume 10. In the link `L(𝔸², (xy))` of the coordinate cross, a point `w` is centred at the origin exactly when `|x|_w < 1` and `|y|_w < 1` (`Singularity.centre_eq_originPoint_iff`), that is when `0 < a(w) < 1` (`Singularity.centre_eq_originPoint_iff_segmentParam`). So the tube of the origin is `r⁻¹({w_a : 0 < a < 1})`, and it is open, since the values `|x|_w` and `|y|_w` are continuous in `w` (`Singularity.continuous_planeValue`). It is not closed: `w_a` lies in it for `0 < a < 1`, `w_a → w_1` as `a → 1` (`Singularity.continuous_segmentPoint`), and `w_1` is centred at the generic point of `D_1`, not at the origin.

## Main results

* `Singularity.setOf_centre_eq_originPoint_eq`: the tube of the origin is `{w : 0 < a(w) < 1}`.
* `Singularity.isOpen_setOf_centre_eq_originPoint`: the tube of the origin is open.
* `Singularity.not_isClosed_setOf_centre_eq_originPoint`: the tube of the origin is not closed.
-/

open AlgebraicGeometry MvPolynomial

universe u

namespace Singularity

variable (k : Type u) [Field k]

/-- **Example 7.5.6(4)** of Volume 10: the tube of the origin is `r⁻¹({w_a : 0 < a < 1})`, the set
of points `w` with `0 < a(w) < 1`, where `a(w) = -log |x|_w` and `r(w) = w_{a(w)}`. -/
theorem setOf_centre_eq_originPoint_eq :
    {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) |
      w.centre = originPoint k} = segmentParam ⁻¹' Set.Ioo 0 1 :=
  Set.ext fun w => centre_eq_originPoint_iff_segmentParam w

/-- **Example 7.5.6(4)** of Volume 10: the tube of the origin in the link of `(𝔸², (xy))` is open,
being cut out by `|x| < 1` and `|y| < 1`. -/
theorem isOpen_setOf_centre_eq_originPoint :
    IsOpen {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) |
      w.centre = originPoint k} := by
  have e : {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) |
      w.centre = originPoint k} =
      {w | planeValue w (X 0) < 1} ∩ {w | planeValue w (X 1) < 1} :=
    Set.ext fun w => centre_eq_originPoint_iff w
  rw [e]
  exact (isOpen_lt (continuous_planeValue _) continuous_const).inter
    (isOpen_lt (continuous_planeValue _) continuous_const)

/-- **Example 7.5.6(4)** of Volume 10: the tube of the origin in the link of `(𝔸², (xy))` is not
closed. It contains `w_a` for `0 < a < 1`, and `w_a → w_1` as `a → 1`, while `w_1` is centred at
the generic point of `D_1`. -/
theorem not_isClosed_setOf_centre_eq_originPoint :
    ¬ IsClosed {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) |
      w.centre = originPoint k} := fun h => by
  have hc := h.preimage (continuous_segmentPoint k)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ segmentPoint k ⁻¹' {w | w.centre = originPoint k} :=
    fun a ha => (segmentPoint_centre_eq_originPoint_iff ha.1.le ha.2.le).2 ha
  have h1 : (1 : ℝ) ∈ segmentPoint k ⁻¹' {w | w.centre = originPoint k} :=
    hc.closure_subset_iff.2 hsub (by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩)
  exact lt_irrefl _ ((segmentPoint_centre_eq_originPoint_iff zero_le_one le_rfl).1 h1).2

end Singularity
