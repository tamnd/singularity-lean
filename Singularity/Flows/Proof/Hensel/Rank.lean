/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.Closure
import Singularity.Charts.ValuedField
import Mathlib.RingTheory.EssentialFiniteness

/-!
# Subfields with the restricted absolute value, and terminal presentations

Let `Ω` be a field over `k` with a valuation `w` with values in `ℝ≥0`. For an intermediate field `F` of `Ω / k`, the restriction `Singularity.Hensel.restrictTo w F` of `w` to `F` is a valuation of `F`. If `w` is trivial on `k`, it is a rank one absolute value of `F` trivial on `k` in the sense of Section 8.3, `Singularity.Hensel.toAbsValue h F : Singularity.Charts.ValuedField.AbsValue k F`. So the rational rank `AbsValue.ratRank` and the residue transcendence degree `AbsValue.residueTrdeg` of Section 8.3 apply to each such `F`, and this file defines no new rank.

With them it states the setting of the later files.

* `Singularity.Hensel.IsRankOneFunctionField k v`: `K` is essentially of finite type over `k`, the valuation `v` is trivial on `k`, and `v` is not trivial.
* `Singularity.Hensel.IsTerminalPresentation h L l T`: inside `Ω`, `L` has the same separable limits as `l(T)` for a subfield `l` of transcendence degree one less, and `l` and `L` have the same rational rank and residue transcendence degree.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField Singularity.Charts.ValuedField
open scoped NNReal

namespace Singularity.Hensel

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

/-- The restriction of `w` to the intermediate field `F`. -/
noncomputable def restrictTo (F : IntermediateField k Ω) : Valuation F ℝ≥0 :=
  w.comap (algebraMap F Ω)

/-- The restriction of `w` to `F` takes the value `w x` at `x ∈ F`. -/
@[simp]
theorem restrictTo_apply (F : IntermediateField k Ω) (x : F) : restrictTo w F x = w x :=
  rfl

variable {w}

/-- For `w` trivial on `k`, the restriction of `w` to `F` as a rank one absolute value of `F` trivial on `k`, in the sense of Section 8.3. -/
noncomputable def toAbsValue (h : IsTrivialOn k w) (F : IntermediateField k Ω) : AbsValue k F where
  val := restrictTo w F
  map_algebraMap c hc := h c hc

/-- The absolute value `Singularity.Hensel.toAbsValue h F` is the restriction of `w` to `F`. -/
@[simp]
theorem toAbsValue_val (h : IsTrivialOn k w) (F : IntermediateField k Ω) :
    (toAbsValue h F).val = restrictTo w F :=
  rfl

/-- The valuation ring of `Singularity.Hensel.toAbsValue h F` is the set of `x ∈ F` with `w x ≤ 1`. -/
theorem mem_ring_toAbsValue (h : IsTrivialOn k w) {F : IntermediateField k Ω} {x : F} :
    x ∈ (toAbsValue h F).ring ↔ w x ≤ 1 :=
  AbsValue.mem_ring _

/-- A terminal presentation of `L` inside `Ω`: a subfield `l`, essentially of finite type over `k` and of transcendence degree one less than `L`, and an element `T`, such that `l(T)` and `L` have the same separable limits (the same henselization when `Ω` is algebraically closed), and `l` and `L` have the same rational rank and residue transcendence degree for the restrictions of `w`. -/
def IsTerminalPresentation (h : IsTrivialOn k w) (L l : IntermediateField k Ω) (T : Ω) : Prop :=
  Algebra.EssFiniteType k l ∧ Algebra.trdeg k l + 1 = Algebra.trdeg k L ∧
    sepLimits w (l ⊔ k⟮T⟯) = sepLimits w L ∧
    (toAbsValue h l).ratRank = (toAbsValue h L).ratRank ∧
    (toAbsValue h l).residueTrdeg = (toAbsValue h L).residueTrdeg

section FunctionField

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

/-- The valuation `v` of the field `K` over `k` is of the kind the later files study: `K` is essentially of finite type over `k`, `v` is trivial on `k`, and some element has a value other than `0` and `1`. -/
def IsRankOneFunctionField : Prop :=
  Algebra.EssFiniteType k K ∧ IsTrivialOn k v ∧ ∃ x : K, v x ≠ 0 ∧ v x ≠ 1

end FunctionField

end Singularity.Hensel
