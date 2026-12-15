/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GaussFamily

/-!
# Folds of letters along an equivariant extension

Let the shape `sh` extend equivariantly through `(u, h)` (`Letter.ExtendsEquivariantly`). This
file computes folds of one-step actions whose classes move by the permutations `h`.

First, two base classes `y₀`, `y₁` with the same graded data give the same value at a common point
of their fibres. The graded-trivial group carries `y₀` to `y₁` and fixes all parameters, `h` is
equivariant under it where `u` does not vanish, and every permutation in the image of `h`
commutes with it.

So the class of a fold of such actions along a list of indices is the ordered product of the
permutations `h`, read in the fibre of any base class with the same graded data. Along
`List.finRange e` with exponents `1` this product is the value word, so a flow given by value
words is the fold.

## Main results

* `Letter.ExtendsEquivariantly.apply_eq_of_grade_eq`: base classes of the same grade give the
  same value.
* `Letter.map_foldr_eq_prod_apply`: the class of a fold is the ordered product applied.
* `Letter.foldr_finRange_eq_flow`: the fold along all indices is the flow of value words.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {𝒜 Y Ξ I : Type*} [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ}
  {S : Words.MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (Words.ShapeLetter I (Fin M))}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

/-- **Same grade, same value.** If `y₀` and `y₁` have the same graded data and `u y₀` does not
vanish at `α`, then `h y₁ α s` and `h y₀ α s` agree at every point of the common fibre. -/
theorem ExtendsEquivariantly.apply_eq_of_grade_eq (hE : ExtendsEquivariantly S R sh u h)
    {y₀ y₁ : Y} (hy : S.grade y₀ = S.grade y₁) {α : Fin (M * N) → κ}
    (hα : aeval α (u y₀) ≠ 0) (s : κ) (z : Y) (hz₀ : S.grade z = S.grade y₀)
    (hz₁ : S.grade z = S.grade y₁) :
    ((h y₁ α s : Equiv.Perm (S.Fiber y₁)) ⟨z, hz₁⟩).1 =
      ((h y₀ α s : Equiv.Perm (S.Fiber y₀)) ⟨z, hz₀⟩).1 := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y₀ y₁ hy
  have hres : ∀ c, S.res g c = c := fun c => by rw [S.Gp_res g hg]; rfl
  have hα' : (fun i => S.res g (α i)) = α := funext fun i => hres (α i)
  let w : S.Fiber y₀ := ⟨g⁻¹ • z, (S.grade_smul_of_mem_Gp (inv_mem hg) z).trans hz₀⟩
  have hw : z = g • w.1 := (smul_inv_smul g z).symm
  have hsmul := hE.smul g y₀ α s w ⟨z, hz₁⟩ hα hw
  rw [hα', hres s] at hsmul
  obtain ⟨hGp, -⟩ := (h y₀ α s).2
  rw [hsmul]
  exact (hGp g hg w ⟨z, hz₀⟩ hw).symm

/-- **A fold is a product.** Let `φ j` be one-step actions on `X` whose classes under `π` move
by `h` at the parameters `β _ j` and `t j`. Then for a list `l` of indices and a base class `y₀`
with the graded data of `π x`, the class of `l.foldr φ x` is the product of the
`h y₀ (β _ j) (t j)` along `l`, applied to `π x` in the fibre of `y₀`. -/
theorem map_foldr_eq_prod_apply {X : Type*} {e : ℕ} (hE : ExtendsEquivariantly S R sh u h)
    (π : X → Y) (φ : Fin e → X → X) (β : Ξ → Fin e → Fin (M * N) → κ) (t : Fin e → κ)
    (hβ : ∀ y j, aeval (β (S.grade y) j) (u y) ≠ 0)
    (hφ : ∀ j x, π (φ j x) =
      ((h (π x) (β (S.grade (π x)) j) (t j) : Equiv.Perm (S.Fiber (π x))) ⟨π x, rfl⟩).1)
    (l : List (Fin e)) (y₀ : Y) (x : X) (hx : S.grade (π x) = S.grade y₀) :
    π (l.foldr φ x) = ((((l.map fun j => h y₀ (β (S.grade y₀) j) (t j)).prod :
      S.finiteRankSupportSubgroup y₀) : Equiv.Perm (S.Fiber y₀)) ⟨π x, hx⟩).1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    set P : S.Fiber y₀ := (((l.map fun j => h y₀ (β (S.grade y₀) j) (t j)).prod :
      S.finiteRankSupportSubgroup y₀) : Equiv.Perm (S.Fiber y₀)) ⟨π x, hx⟩
    have hz : S.grade (π (l.foldr φ x)) = S.grade y₀ := by rw [ih]; exact P.2
    have hPz : (⟨π (l.foldr φ x), hz⟩ : S.Fiber y₀) = P := Subtype.ext ih
    have hβz : β (S.grade (π (l.foldr φ x))) j = β (S.grade y₀) j := by rw [hz]
    calc π ((j :: l).foldr φ x)
        = ((h (π (l.foldr φ x)) (β (S.grade y₀) j) (t j) :
            Equiv.Perm (S.Fiber (π (l.foldr φ x)))) ⟨π (l.foldr φ x), rfl⟩).1 := by
          rw [List.foldr_cons, hφ, hβz]
      _ = ((h y₀ (β (S.grade y₀) j) (t j) : Equiv.Perm (S.Fiber y₀)) P).1 := by
          rw [← hPz]; exact hE.apply_eq_of_grade_eq hz.symm (hβ y₀ j) (t j) _ hz rfl
      _ = _ := rfl

/-- **The fold along all indices is the flow.** If `Θ t` acts on every fibre as the value word of
`h` with exponents `1`, parameters `β _` and `t`, then folding the one-step actions along
`List.finRange e` moves the class of `x` by `Θ t`. -/
theorem foldr_finRange_eq_flow {X : Type*} {e : ℕ} (hE : ExtendsEquivariantly S R sh u h)
    (π : X → Y) (φ : Fin e → X → X) (β : Ξ → Fin e → Fin (M * N) → κ) (t : Fin e → κ)
    (hβ : ∀ y j, aeval (β (S.grade y) j) (u y) ≠ 0)
    (hφ : ∀ j x, π (φ j x) =
      ((h (π x) (β (S.grade (π x)) j) (t j) : Equiv.Perm (S.Fiber (π x))) ⟨π x, rfl⟩).1)
    (Θ : (Fin e → κ) → Y → Y)
    (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θ s y.1 = (((valueWord (h y₀) (fun _ => 1) (β (S.grade y₀)) s :
      S.finiteRankSupportSubgroup y₀) : Equiv.Perm (S.Fiber y₀)) y).1) (x : X) :
    π ((List.finRange e).foldr φ x) = Θ t (π x) := by
  have hw : ∀ y₀ : Y, valueWord (h y₀) (fun _ => 1) (β (S.grade y₀)) t =
      ((List.finRange e).map fun j => h y₀ (β (S.grade y₀) j) (t j)).prod := fun y₀ => by
    simp [valueWord, List.ofFn_eq_map]
  rw [hΘ (π x) t ⟨π x, rfl⟩, hw, map_foldr_eq_prod_apply hE π φ β t hβ hφ _ (π x) x rfl]

end Singularity.Charts.Letter
