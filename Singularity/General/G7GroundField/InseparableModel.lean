/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0GroundRoutes
import Singularity.Algebra.FlatDescent

/-!
# The inseparable step at one model: Kimura-Niitsuma and the free basis

This file gives parts of note 32, Theorem 4.3. In the situation of note 32, Section 4.1, `R'` is the local ring of a uniformizing model over `k' = k(a^{1/p})` at the centre, and `R₀ = R' ∩ F` is the local ring of the ring of constants. Theorem 4.3 says that the following are equivalent: (1) `R₀` is regular; (2) `R'` is a free `R₀`-module with a basis `1, x, ..., x^(p-1)`; (3) the saturated derivation does not vanish at the centre; (4) there is a derivation `δ = g D'` that maps `R'` into `R'` and has `δ(y)` a unit for some `y ∈ R'`.

* `KimuraNiitsuma`: the theorem of Kimura and Niitsuma [KN82] as a named hypothesis. It is a `Prop`, not an axiom.
* `exists_basis_pow_of_kimuraNiitsuma`: the direction (1 ⇒ 2), from `KimuraNiitsuma`. A `p`-basis with `s` elements gives a basis with `p^s` elements, and the rank is `p`, so `s = 1`.
* `isRegularLocalRing_of_basis_pow`: the direction (2 ⇒ 1), with no hypothesis. A free module is faithfully flat, and regularity descends ([Mat, Theorem 23.7 (i)], `Singularity.Algebra.isRegularLocalRing_of_flat`).
* `isRegularLocalRing_constants`: the direction (4 ⇒ 1), with no hypothesis. If `E` is a derivation of the regular local ring `R'` with `p = 0`, `E^p = 0` and `E(y) = 1`, then the ring of constants `R₀ = ker E` is local, `R'` is free over it with the basis `1, y, ..., y^(p-1)` (handbook Lemma 14.10.6, `Singularity.T0GroundRoutes.sliceBasis`), and `R₀` is regular if it is Noetherian.
* `iterate_eq_zero_of_span`: in note 32, `E^p = 0` holds because `F'` is spanned over `F = ker δ` by `1, y, ..., y^(p-1)`.
* `isRegularLocalRing_constants_iff_of_kimuraNiitsuma`: (1 ⇔ 2) at the level of the ring of constants.

The directions through (3), with the saturated derivation, need that `R'` is factorial and that the module of stable derivations is reflexive of rank one. They are not in this file. In `isRegularLocalRing_constants` the Noetherian property of `R₀` is a hypothesis; in note 32 it comes from Lemma 4.1(a).

* Target: G7, sub-target G7.2.2 (the inseparable half).
* Handbook: Volume 9, Proposition 14.12.5 and Lemma 14.10.6.
* Status: (4 ⇒ 1) and (2 ⇒ 1) proved; (1 ⇒ 2) proved from the named hypothesis `KimuraNiitsuma`.
* Source: note 32 (the ground field step), Theorem 4.3, item SL5 of Section 7 and item 1 of the Lean list in Section 8; issue #1289; tracking issue #1238.

## References

* [KN82] T. Kimura, H. Niitsuma, On Kunz's conjecture, J. Math. Soc. Japan 34 (1982) 371-378.
* [Mat] H. Matsumura, Commutative Ring Theory, Theorem 23.7.
-/

universe u

namespace Singularity.General.G7GroundField

open IsLocalRing Singularity.T0GroundRoutes

/-- A `p`-basis of `R` over `R₁`: elements `x₁, ..., x_s` of `R` such that the monomials `x₁^e₁ ⋯ x_s^e_s` with `0 ≤ eᵢ < p` are a basis of the `R₁`-module `R`. -/
def HasPBasis (p : ℕ) (R₁ R : Type*) [CommRing R₁] [CommRing R] [Algebra R₁ R] : Prop :=
  ∃ (s : ℕ) (x : Fin s → R),
    LinearIndependent R₁ (fun e : Fin s → Fin p => ∏ i, x i ^ (e i : ℕ)) ∧
      ⊤ ≤ Submodule.span R₁ (Set.range fun e : Fin s → Fin p => ∏ i, x i ^ (e i : ℕ))

/-- **The theorem of Kimura and Niitsuma** ([KN82, Theorem]; note 32, item SL5 of Section 7). Let `R` be a regular local ring of characteristic `p` and `R₁ ⊆ R` a regular local subring with `R^p ⊆ R₁` and `R` finite over `R₁`. Then `R` has a `p`-basis over `R₁`. Mathlib does not have it. It is a named hypothesis here, not an axiom. -/
def KimuraNiitsuma (p : ℕ) : Prop :=
  ∀ (R₁ R : Type u) [CommRing R₁] [CommRing R] [Algebra R₁ R], IsRegularLocalRing R₁ →
    IsRegularLocalRing R → CharP R p → Function.Injective (algebraMap R₁ R) →
      (∀ x : R, x ^ p ∈ (algebraMap R₁ R).range) → Module.Finite R₁ R → HasPBasis p R₁ R

section Basis

variable {p : ℕ} {R₁ R : Type u} [CommRing R₁] [CommRing R] [Algebra R₁ R]

/-- **Theorem 4.3, (1 ⇒ 2)** (note 32), from `KimuraNiitsuma`. Under the hypotheses of `KimuraNiitsuma`, if the rank of `R` over `R₁` is `p`, then `R` is free over `R₁` with a basis `1, x, ..., x^(p-1)`. -/
theorem exists_basis_pow_of_kimuraNiitsuma (hKN : KimuraNiitsuma.{u} p) (hp : p.Prime)
    (h₁ : IsRegularLocalRing R₁) (h : IsRegularLocalRing R) [CharP R p]
    (hinj : Function.Injective (algebraMap R₁ R)) (hpow : ∀ x : R, x ^ p ∈ (algebraMap R₁ R).range)
    [Module.Finite R₁ R] (hrank : Module.finrank R₁ R = p) :
    ∃ x : R, LinearIndependent R₁ (fun j : Fin p => x ^ (j : ℕ)) ∧
      ⊤ ≤ Submodule.span R₁ (Set.range fun j : Fin p => x ^ (j : ℕ)) := by
  obtain ⟨s, x, hli, hsp⟩ := hKN R₁ R h₁ h inferInstance hinj hpow inferInstance
  let b := Module.Basis.mk hli hsp
  have hcard : p ^ s = p ^ 1 := by
    have h1 : Module.finrank R₁ R = p ^ s := by
      rw [Module.finrank_eq_card_basis b]
      simp only [Fintype.card_fun, Fintype.card_fin]
    rw [pow_one, ← h1, hrank]
  have hs : s = 1 := Nat.pow_right_injective hp.two_le hcard
  subst hs
  let e : Fin p ≃ (Fin 1 → Fin p) := (Equiv.funUnique (Fin 1) (Fin p)).symm
  have hcomp : (fun e : Fin 1 → Fin p => ∏ i, x i ^ (e i : ℕ)) ∘ e =
      fun j : Fin p => x 0 ^ (j : ℕ) := by
    funext j
    simp [e]
  refine ⟨x 0, ?_, ?_⟩
  · rw [← hcomp]
    exact (linearIndependent_equiv e).2 hli
  · rw [← hcomp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hsp

/-- **Theorem 4.3, (2 ⇒ 1)** (note 32), with no hypothesis. If `R₁ → R` is a local homomorphism of Noetherian local rings, `R` is regular, and `R` is free over `R₁` with a basis `1, x, ..., x^(p-1)`, then `R₁` is regular. The free module is flat, and regularity descends ([Mat, Theorem 23.7 (i)]). -/
theorem isRegularLocalRing_of_basis_pow [IsLocalRing R₁] [IsNoetherianRing R₁]
    [IsLocalHom (algebraMap R₁ R)] (h : IsRegularLocalRing R) {x : R}
    (hli : LinearIndependent R₁ (fun j : Fin p => x ^ (j : ℕ)))
    (hsp : ⊤ ≤ Submodule.span R₁ (Set.range fun j : Fin p => x ^ (j : ℕ))) :
    IsRegularLocalRing R₁ := by
  have : Module.Free R₁ R := Module.Free.of_basis (Module.Basis.mk hli hsp)
  exact Singularity.Algebra.isRegularLocalRing_of_flat (A := R₁) (B := R)

end Basis

section Constants

variable {p : ℕ} {R : Type*} {B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- An element of the ring of constants `ker E` is a unit there if it is a unit of `B`: the inverse is again a constant. -/
theorem isUnit_constants_iff {E : Derivation R B B} (a : constants E) :
    IsUnit a ↔ IsUnit (a : B) := by
  refine ⟨fun h => h.map (constants E).subtype, fun h => ?_⟩
  have hinv : Ring.inverse (a : B) ∈ constants E := derivation_inverse E a.2
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (Ring.mul_inverse_cancel _ h)⟩

/-- The ring of constants of a derivation of a local ring is local. -/
theorem isLocalRing_constants [IsLocalRing B] (E : Derivation R B B) :
    IsLocalRing (constants E) := by
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
  have hab' : IsUnit ((a : B) + b) := hab.map (constants E).subtype
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab' with h | h
  · exact Or.inl ((isUnit_constants_iff a).2 h)
  · exact Or.inr ((isUnit_constants_iff b).2 h)

/-- The inclusion of the ring of constants is a local homomorphism. -/
theorem isLocalHom_constants (E : Derivation R B B) :
    IsLocalHom (algebraMap (constants E) B) :=
  ⟨fun a ha => (isUnit_constants_iff a).2 ha⟩

/-- In note 32, `E^p = 0`: if `B` is spanned over `ker E` by `1, y, ..., y^(p-1)` and `E(y) = 1`, then `E^p = 0`. In note 32, `B = F'`, `ker δ = F` and `F' = F(y)` has degree `p` over `F`. -/
theorem iterate_eq_zero_of_span (E : Derivation R B B) {y : B} (hy : E y = 1)
    (hspan : ∀ b : B, ∃ c : Fin p → B, (∀ j, E (c j) = 0) ∧ b = ∑ j : Fin p, y ^ (j : ℕ) * c j)
    (b : B) : (⇑E)^[p] b = 0 := by
  obtain ⟨c, hc, rfl⟩ := hspan b
  change (⇑(derivationHom E))^[p] _ = 0
  rw [iterate_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 := iterate_smul_flat (V := B) (derivationHom_leibniz E) (hc j) (y ^ (j : ℕ)) p
  rw [smul_eq_mul] at h1
  rw [h1, iterate_pow E hy, (Nat.descFactorial_eq_zero_iff_lt).2 j.2, Nat.cast_zero, zero_mul,
    smul_eq_mul, zero_mul]

/-- **Theorem 4.3, (4 ⇒ 1)** (note 32), with no hypothesis beyond the Noetherian property of `R₀`. Let `R'` be a regular local ring with `p = 0`, let `E` be a derivation of `R'` with `E^p = 0`, and let `y ∈ R'` with `E(y) = 1`. Then the ring of constants `R₀ = ker E` is regular if it is Noetherian. The ring `R'` is free over `R₀` with the basis `1, y, ..., y^(p-1)` (handbook Lemma 14.10.6), so faithfully flat, and regularity descends. In note 32, `E = u⁻¹ g D'` restricted to `R'`, and `R₀ = R' ∩ F`. -/
theorem isRegularLocalRing_constants (hp : p.Prime) (hpB : (p : B) = 0) (hB : IsRegularLocalRing B)
    (E : Derivation R B B) (hEp : ∀ b, (⇑E)^[p] b = 0) {y : B} (hy : E y = 1)
    [IsNoetherianRing (constants E)] : IsRegularLocalRing (constants E) := by
  have := isLocalRing_constants E
  have := isLocalHom_constants E
  have : Module.Free (constants E) B := free_of_slice hp hpB hEp hy
  exact Singularity.Algebra.isRegularLocalRing_of_flat (A := constants E) (B := B)

end Constants

section Equivalence

variable {p : ℕ} {B : Type u} [CommRing B]

/-- **Theorem 4.3, (1 ⇔ 2)** (note 32), at the level of the ring of constants, from `KimuraNiitsuma`. Let `R'` be a regular local ring of characteristic `p`, `E` a derivation of `R'` with `R'` finite of rank `p` over `R₀ = ker E` and `R'^p ⊆ R₀`. If `R₀` is Noetherian, then `R₀` is regular if and only if `R'` is free over `R₀` with a basis `1, x, ..., x^(p-1)`. -/
theorem isRegularLocalRing_constants_iff_of_kimuraNiitsuma (hKN : KimuraNiitsuma.{u} p)
    (hp : p.Prime) [CharP B p] (hB : IsRegularLocalRing B) (E : Derivation ℤ B B)
    [IsNoetherianRing (constants E)] [Module.Finite (constants E) B]
    (hrank : Module.finrank (constants E) B = p) :
    IsRegularLocalRing (constants E) ↔ ∃ x : B,
      LinearIndependent (constants E) (fun j : Fin p => x ^ (j : ℕ)) ∧
        ⊤ ≤ Submodule.span (constants E) (Set.range fun j : Fin p => x ^ (j : ℕ)) := by
  have := isLocalRing_constants E
  have := isLocalHom_constants E
  constructor
  · intro h₁
    refine exists_basis_pow_of_kimuraNiitsuma hKN hp h₁ hB Subtype.val_injective ?_ hrank
    intro x
    refine ⟨⟨x ^ p, ?_⟩, rfl⟩
    show E (x ^ p) = 0
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · rintro ⟨x, hli, hsp⟩
    exact isRegularLocalRing_of_basis_pow hB hli hsp

end Equivalence

end Singularity.General.G7GroundField
