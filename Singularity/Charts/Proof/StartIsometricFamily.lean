/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Proof.ThetaStart

/-!
# The start family as an isometric family

A start family `φ` of a formal flow `F` of `L` (`Charts.IsStartFamily`) gives, at its letter `s₀`, an isometric family over `(L(u), a)` in the shared vocabulary of the proof (`Bridge.IsometricFamily`), as soon as every `φ s` fixes the ground field `k`. Its automorphism is `φ s₀`: it is isometric, it fixes each `a_i`, and as a generic flow it maps the henselization of `L(u)(a)` onto itself. The group law of the start family at `s₀` is the group law of this isometric family.

## Main definitions

* `Charts.IsStartFamily.toIsometricFamily`: the isometric family over `(L(u), a)` with automorphism `φ s₀`.

## Main statements

* `Charts.IsStartFamily.toIsometricFamily_g`: its automorphism is `φ s₀`.
* `Charts.IsStartFamily.isGroupLaw_toIsometricFamily`: it has a group law.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {d : ℕ} {u : Fin d → HahnSeries ℝ κ} {j : ℕ} {T : Fin j → HahnSeries ℝ κ}
  {C : Chart k κ} {F : FormalFlow L} {φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)}
  {s₀ : HahnSeries ℝ κ}

namespace IsStartFamily

/-- The start family at its letter `s₀`, as an isometric family over `(L(u), a)`: its automorphism is `φ s₀`, which is isometric, fixes `k` when every `φ s` does, fixes each `a_i`, and maps the henselization of `L(u)(a)` onto itself because it is a generic flow. -/
def toIsometricFamily (h : IsStartFamily G L a u T C F φ s₀) (hfix : ∀ s, FixesGround k (φ s)) :
    Bridge.IsometricFamily (adjoinTuple L u) a where
  g := φ s₀
  isIsometric := h.isometric s₀
  fixesGround := hfix s₀
  map_param := h.fix_a s₀
  image_henselization := h.flow.2.2

/-- The automorphism of the isometric family of a start family is `φ s₀`. -/
@[simp]
theorem toIsometricFamily_g (h : IsStartFamily G L a u T C F φ s₀) (hfix : ∀ s, FixesGround k (φ s)) :
    (h.toIsometricFamily hfix).g = φ s₀ :=
  rfl

/-- The isometric family of a start family has a group law: the group law of `φ s₀` over `(L(u), a)`. -/
theorem isGroupLaw_toIsometricFamily (h : IsStartFamily G L a u T C F φ s₀)
    (hfix : ∀ s, FixesGround k (φ s)) : (h.toIsometricFamily hfix).IsGroupLaw :=
  h.groupLaw

end IsStartFamily

end Charts

end Singularity
