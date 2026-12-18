/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationAlong
import Singularity.Algebra.SeparableOfDerivation
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Separability and transcendence bases through derivations along a subfield

This file is part of item R-W of the plan for Statement F (issue #1434). It gives two criteria
used with the derivations along a ring map of `Singularity.Algebra.DerivationAlong`.

The first is about transcendence bases. If a finite algebraically independent family `y` over `F`
has `E` algebraic over `F(y)`, then `y` is a transcendence basis, so every algebraically
independent family `x` with as many members is one too, and `E` is algebraic over `F(x)`. The
typical use replaces one member of `y` by another element.

The second is a converse of the vanishing of derivations on separable elements. Let `x` be
algebraic over `F`, and assume that every derivation along the identity of `E` that is defined on
a subfield containing `F` and `x`, and kills `F`, also kills `x`. Then `x` is separable over `F`.
A derivation `D` of `F⟮x⟯` over `F` extended by zero outside `F⟮x⟯` is such a derivation on
`F⟮x⟯`, so it kills `x`, hence all of `F⟮x⟯`. All derivations of the finite extension `F⟮x⟯` of
`F` are then zero, so `F⟮x⟯` is separable over `F` by
`Singularity.isSeparable_of_forall_derivation_eq_zero`.

## Main results

* `Singularity.isAlgebraic_adjoin_of_algebraicIndependent`: algebraicity over `F(x)` for an
  algebraically independent family `x` of the size of a transcendence basis.
* `Singularity.isSeparable_of_derivationAlong_eq_zero`: the separability criterion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Singularity

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Let `y` be a finite algebraically independent family over `F` with `E` algebraic over `F(y)`.
Then `E` is algebraic over `F(x)` for every algebraically independent family `x` of the same
size. -/
theorem isAlgebraic_adjoin_of_algebraicIndependent {m : ℕ} {y x : Fin m → E}
    (hy : AlgebraicIndependent F y)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range y)) E)
    (hx : AlgebraicIndependent F x) :
    Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range x)) E := by
  have hb : IsTranscendenceBasis F y :=
    hy.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 halg)
  exact (hx.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    hb.lift_cardinalMk_eq_trdeg.ge).isAlgebraic_field

/-- Let `x` be algebraic over `F`. If every derivation along the identity of `E` on a subfield
containing `F` and `x` that kills `F` also kills `x`, then `x` is separable over `F`. -/
theorem isSeparable_of_derivationAlong_eq_zero {x : E} (hx : IsAlgebraic F x)
    (h : ∀ N : Subfield E, (∀ c : F, algebraMap F E c ∈ N) → x ∈ N → ∀ D : E → E,
      IsDerivationAlong (RingHom.id E) N D → (∀ c : F, D (algebraMap F E c) = 0) → D x = 0) :
    IsSeparable F x := by
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  refine (isSeparable_adjoin_simple_iff_isSeparable F E).1
    (isSeparable_of_forall_derivation_eq_zero fun D => ?_)
  classical
  let d : E → E := fun z => if hz : z ∈ F⟮x⟯ then (D ⟨z, hz⟩ : E) else 0
  have hd : ∀ z (hz : z ∈ F⟮x⟯), d z = D ⟨z, hz⟩ := fun z hz => by simp [d, hz]
  have hdd : IsDerivationAlong (RingHom.id E) F⟮x⟯.toSubfield d := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · rw [hd _ (add_mem ha hb), hd a ha, hd b hb]
      exact congrArg Subtype.val (D.map_add ⟨a, ha⟩ ⟨b, hb⟩)
    · rw [hd _ (mul_mem ha hb), hd a ha, hd b hb]
      exact congrArg Subtype.val (D.leibniz ⟨a, ha⟩ ⟨b, hb⟩)
  have hS : Set.range (algebraMap F E) ∪ {x} ⊆ F⟮x⟯.toSubfield := by
    rintro _ (⟨c, rfl⟩ | rfl)
    · exact F⟮x⟯.algebraMap_mem c
    · exact mem_adjoin_simple_self F _
  have hF : ∀ c : F, d (algebraMap F E c) = 0 := fun c => by
    rw [hd _ (F⟮x⟯.algebraMap_mem c)]
    exact congrArg Subtype.val (D.map_algebraMap c)
  have hdx : d x = 0 :=
    h _ (fun c => hS (Or.inl ⟨c, rfl⟩)) (hS (Or.inr (Set.mem_singleton x))) d hdd hF
  ext ⟨z, hz⟩
  have h0 := hdd.eq_zero_of_mem_closure hS
    (by rintro _ (⟨c, rfl⟩ | rfl); exacts [hF c, hdx]) hz
  rw [hd z hz] at h0
  rw [Derivation.zero_apply]
  exact_mod_cast h0

end Singularity
