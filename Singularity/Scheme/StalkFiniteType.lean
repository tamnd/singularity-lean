/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The local rings of a scheme of finite type over a field

Let `W` be a scheme locally of finite type over a field `k`. The local ring of `W` at a point `x` is essentially of finite type over `k`: it is the local ring of an affine open `Spec A` with `A` of finite type over `k`, a localization of `A`.

## Main results

* `Singularity.essFiniteType_stalk`: the map `k → O_{W,x}` is essentially of finite type.
-/

open AlgebraicGeometry CategoryTheory

namespace Singularity

universe u

/-- **The local ring of a scheme of finite type over a field is essentially of finite type.** Let `f : W → Spec k` be locally of finite type and `x ∈ W`. The map `k → Γ(W) → O_{W,x}` is essentially of finite type: it is `k → O_{Spec k, f x} → O_{W,x}`, the first map a localization of `k` and the second the map of local rings of `f`. -/
theorem essFiniteType_stalk (k : Type u) [Field k] {W : Scheme.{u}} (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : W) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ W.presheaf.germ ⊤ x trivial).hom.EssFiniteType := by
  have hΓ : (Scheme.ΓSpecIso (.of k)).inv.hom.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _ fun y =>
      ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩).essFiniteType
  have hgerm : ((Spec (.of k)).presheaf.germ ⊤ (f x) trivial).hom.EssFiniteType := by
    let := (Spec (.of k)).presheaf.algebra_section_stalk
      (⟨f x, trivial⟩ : (⊤ : (Spec (.of k)).Opens))
    have := (isAffineOpen_top (Spec (.of k))).isLocalization_stalk ⟨f x, trivial⟩
    exact RingHom.EssFiniteType.holdsForLocalization _
      ((isAffineOpen_top (Spec (.of k))).primeIdealOf ⟨f x, trivial⟩).asIdeal.primeCompl
  have e : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ W.presheaf.germ ⊤ x trivial =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (f x) trivial ≫
        f.stalkMap x :=
    (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) (f.germ_stalkMap ⊤ x trivial)).symm
  rw [e, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact (hΓ.comp hgerm).comp (LocallyOfFiniteType.stalkMap f x)

end Singularity
