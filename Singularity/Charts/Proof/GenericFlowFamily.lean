/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs

/-!
# A generic flow as an isometric family

A generic flow of the perfect form over `(L, a)` is an isometric automorphism `g` of `Ω` that fixes
`k` and each `a_i` and maps the henselization of `L(a)` onto itself. These are exactly the fields of
an isometric family over `(L, a)`, so every such flow is an isometric family, with the same
automorphism; a group law of the flow is a group law of the family.

## Main results

* `Charts.Bridge.IsometricFamily.ofGenericFlow`: the isometric family of a generic flow.
* `Charts.Bridge.IsometricFamily.isGroupLaw_ofGenericFlow`: its group law.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Bridge.IsometricFamily

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- A generic flow of the perfect form over `(L, a)`, as an isometric family over `(L, a)`. -/
def ofGenericFlow (hg : IsGenericFlow (groundFixingFlows k κ) L a g) : IsometricFamily L a where
  g := g
  isIsometric := hg.1.1
  fixesGround := hg.1.2
  map_param := hg.2.1
  image_henselization := hg.2.2

/-- The automorphism of the family of a generic flow is the flow. -/
@[simp]
theorem ofGenericFlow_g (hg : IsGenericFlow (groundFixingFlows k κ) L a g) :
    (ofGenericFlow hg).g = g :=
  rfl

/-- A group law of a generic flow is a group law of its family. -/
theorem isGroupLaw_ofGenericFlow (hg : IsGenericFlow (groundFixingFlows k κ) L a g)
    (hl : HasGroupLaw L a g) : (ofGenericFlow hg).IsGroupLaw :=
  hl

end Singularity.Charts.Bridge.IsometricFamily
