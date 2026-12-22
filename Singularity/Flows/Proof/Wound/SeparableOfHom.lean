/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.TranscendentalSeparable
import Singularity.Flows.Proof.Wound.SeparableHom

/-!
# Separable maps of finite field extensions

This file is part of the residue step of the separable subextension statement in the plan for the
proof of Statement F (issue #1434). The residue step shows that a finite extension of residue
fields is separable from the fact that a `p`-basis of the smaller field stays `p`-independent in
the larger one. This file supplies the last link: for a finite extension `E / F` of fields of
characteristic exponent `p`, the algebra map is separable in the sense of
`Singularity.Wound.IsSeparableHom` exactly when `E / F` is separable.

The forward direction is `Singularity.Wound.isSeparableHom_algebraMap`. For the converse, Mathlib's
theorem `exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType` gives a
transcendence basis over which `E` is separable, and an algebraic extension that is separably
generated is separable (`Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic`).

## Main results

* `Singularity.Wound.isSeparable_of_isSeparableHom`: a finite extension whose algebra map is
  separable is a separable extension.
* `Singularity.Wound.isSeparableHom_algebraMap_iff_isSeparable`: for a finite extension the two
  notions agree.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

namespace Wound

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A finite extension of fields of characteristic exponent `p` whose algebra map is separable, in
the sense that `F`-linearly independent finite sets stay independent under `x ↦ x ^ p`, is a
separable extension. -/
theorem isSeparable_of_isSeparableHom [FiniteDimensional F E] {p : ℕ} (hp : p.Prime)
    [ExpChar F p] (h : IsSeparableHom p (algebraMap F E)) : Algebra.IsSeparable F E := by
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp
      (isSeparableHom_algebraMap_iff.1 h)
  exact (Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic F E).2
    ⟨⟨⟨(s : Set E), hs, hsep⟩⟩, inferInstance⟩

/-- For a finite extension of fields of prime characteristic exponent `p`, the algebra map is
separable exactly when the extension is separable. -/
theorem isSeparableHom_algebraMap_iff_isSeparable [FiniteDimensional F E] {p : ℕ}
    (hp : p.Prime) [ExpChar F p] :
    IsSeparableHom p (algebraMap F E) ↔ Algebra.IsSeparable F E :=
  ⟨isSeparable_of_isSeparableHom hp, fun _ => isSeparableHom_algebraMap p⟩

end Wound

end Singularity
