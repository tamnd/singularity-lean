/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Adding one transcendental element to an independent tuple

Let `L ≤ E` be intermediate fields of `Ω / k` and let `T` be a tuple of elements of `E` that is
algebraically independent over `L`. If `u` is transcendental over `E`, then the tuple `(T, u)`,
with `u` added as the last entry, is still algebraically independent over `L`. The ring
`L[T]` lies in `E`, so `u` is transcendental over `L[T]`, and the statement follows from the
criterion for a tuple indexed by `Option`.

The corank step adds one variable at a time in this way: the later datum of a push has the tuple
`(Q(T), u)`, with `u` a Gauss element over a field that contains `Q(K₀)` and `Q(T)`.

## Main results

* `Charts.algebraicIndependent_snoc_of_transcendental`: `(T, u)` is algebraically independent
  over `L` when `T` is and `u` is transcendental over a field `E` containing `L` and `T`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **Adding a transcendental element.** If `T` is algebraically independent over `L`, its
entries lie in a field `E ≥ L`, and `u` is transcendental over `E`, then `T` with `u` added at the
end is algebraically independent over `L`. -/
theorem algebraicIndependent_snoc_of_transcendental {L E : IntermediateField k Ω} {m : ℕ}
    {T : Fin m → Ω} (hT : AlgebraicIndependent L T) (hLE : L ≤ E) (hTE : ∀ i, T i ∈ E)
    {u : Ω} (hu : Transcendental E u) :
    AlgebraicIndependent L (Fin.snoc (α := fun _ => Ω) T u) := by
  have hmem : ∀ x ∈ Algebra.adjoin L (Set.range T), x ∈ E := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hTE i
    | algebraMap c => exact hLE c.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let f : Algebra.adjoin L (Set.range T) →+* E :=
    { toFun := fun x => ⟨x, hmem x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hS : Transcendental (Algebra.adjoin L (Set.range T)) u :=
    Transcendental.of_ringHom_of_comp_eq f (RingHom.id Ω) hu
      (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)) (RingHom.ext fun _ => rfl)
  refine (algebraicIndependent_equiv' (finSuccEquivLast (n := m)) ?_).2
    (AlgebraicIndependent.option_iff.2 ⟨hT, hS⟩)
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [finSuccEquivLast_last]
  · simp [finSuccEquivLast_castSucc]

end Singularity.Charts
