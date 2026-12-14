/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.Statement

/-!
# The degree of an alteration and the theorems of Gabber and Temkin

Definition 24.5.1 of Volume 10 of the handbook defines the degree of an alteration `φ : X' ⟶ X` as the degree `[K(X') : K(X)]` of the extension of function fields. It calls `φ` a `p`-alteration if its degree is a power of `p`, and, for a prime `ℓ`, an `ℓ'`-alteration if its degree is prime to `ℓ`. This file defines the degree and states the theorems of Gabber [ILO14] and Temkin [Tem17], Theorems 24.5.3 and 24.5.4 of Volume 10 (Theorems 1.5.6 and 1.5.7), as propositions. It does not prove them.

An alteration is dominant, so it maps the generic point of `X'` to the generic point of `X`. The map `K(X) → K(X')` is the map of stalks at the generic point of `X'`. The degree is the `Module.finrank` of `K(X')` over `K(X)` along this map. The `finrank` of an infinite extension is `0`, but the extension of an alteration is finite, since an alteration is finite over a nonempty open set. This file does not prove that.

## Main definitions

* `Singularity.IsAlteration.functionFieldMap`: the map `K(X) → K(X')` of an alteration.
* `Singularity.IsAlteration.degree`: the degree `[K(X') : K(X)]` of an alteration.
* `Singularity.exists_regular_alteration_coprime`: the theorem of Gabber, Theorem 24.5.3, as a proposition.
* `Singularity.exists_regular_p_alteration`: the theorem of Temkin, Theorem 24.5.4, as a proposition.

## Main results

* `Singularity.IsAlteration.apply_genericPoint`: an alteration maps the generic point to the generic point.
* `Singularity.regularAlterationInDim_of_exists_regular_alteration_coprime`: the theorem of Gabber implies regular alterations in each dimension and each characteristic, `RegularAlterationInDim p n`. Take `ℓ = 2` if `p ≠ 2` and `ℓ = 3` if `p = 2`, and forget the degree.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace IsAlteration

variable {X X' : Scheme.{u}} {f : X' ⟶ X}

/-- An alteration of integral schemes maps the generic point of the source to the generic point of
the target, since it is dominant. -/
theorem apply_genericPoint [IsIntegral X] [IsIntegral X'] (hf : IsAlteration f) :
    f (genericPoint X') = genericPoint X := by
  have := hf.dominant
  exact apply_genericPoint_of_isDominant f

/-- The map `K(X) → K(X')` of an alteration `f : X' ⟶ X`: the map of stalks at the generic point
of `X'`, which lies over the generic point of `X`. -/
noncomputable def functionFieldMap [IsIntegral X] [IsIntegral X'] (hf : IsAlteration f) :
    X.functionField ⟶ X'.functionField :=
  X.presheaf.stalkSpecializes (specializes_of_eq hf.apply_genericPoint) ≫
    f.stalkMap (genericPoint X')

/-- **The degree of an alteration** (Definition 24.5.1 of Volume 10): the degree `[K(X') : K(X)]`
of the extension of function fields of an alteration `f : X' ⟶ X`, along
`IsAlteration.functionFieldMap`. -/
noncomputable def degree (hf : IsAlteration f) : ℕ :=
  haveI := hf.integral_source
  haveI := hf.integral_target
  letI := hf.functionFieldMap.hom.toAlgebra
  Module.finrank X.functionField X'.functionField

end IsAlteration

/-- **The theorem of Gabber** [ILO14], Theorem 24.5.3 of Volume 10 (Theorem 1.5.6), as a
proposition. Let `X` be an integral separated scheme of finite type over a field `k` of
characteristic `p`, and let `ℓ ≠ p` be a prime. Then `X` has an `ℓ'`-alteration `φ : Y ⟶ X` with
`Y` regular: an alteration whose degree is prime to `ℓ`.

The scheme `X` is a variety over `k` in the sense of `Singularity.IsVariety`, which also asks
that `X` is reduced and quasi-compact; both hold for an integral scheme of finite type. This file
does not prove the statement. -/
def exists_regular_alteration_coprime : Prop :=
  ∀ (p : ℕ) (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsVariety X f] [IsIntegral X] (ℓ : ℕ), ℓ.Prime → ℓ ≠ p →
      ∃ (Y : Scheme.{u}) (φ : Y ⟶ X) (hφ : IsAlteration φ), IsRegularScheme Y ∧ ¬ℓ ∣ hφ.degree

/-- **The theorem of Temkin** [Tem17], Theorem 24.5.4 of Volume 10 (Theorem 1.5.7), as a
proposition. Let `X` be an integral separated scheme of finite type over a perfect field `k` of
characteristic `p > 0`. Then `X` has a `p`-alteration `φ : Y ⟶ X` with `Y` regular: an alteration
whose degree is a power of `p`. This file does not prove the statement. -/
def exists_regular_p_alteration : Prop :=
  ∀ (p : ℕ) (k : Type u) [Field k] [CharP k p] [PerfectField k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X], p.Prime →
      ∃ (Y : Scheme.{u}) (φ : Y ⟶ X) (hφ : IsAlteration φ), IsRegularScheme Y ∧
        ∃ m : ℕ, hφ.degree = p ^ m

/-- The theorem of Gabber implies regular alterations in each dimension and each characteristic:
there is a prime `ℓ ≠ p`, and an `ℓ'`-alteration with regular source is a regular alteration. -/
theorem regularAlterationInDim_of_exists_regular_alteration_coprime
    (h : exists_regular_alteration_coprime.{u}) (p n : ℕ) : RegularAlterationInDim.{u} p n := by
  intro k _ _ X f _ _ _
  obtain ⟨ℓ, hℓ, hℓp⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p := by
    by_cases hp : p = 2
    · exact ⟨3, Nat.prime_three, by omega⟩
    · exact ⟨2, Nat.prime_two, Ne.symm hp⟩
  obtain ⟨Y, φ, hφ, hY, -⟩ := h p k X f ℓ hℓ hℓp
  exact ⟨Y, φ, hφ, hY⟩

end Singularity
