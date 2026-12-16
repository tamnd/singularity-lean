/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeAuxFunctionField

/-!
# The skeleton chart on the base change to the auxiliary cube

On `Y₀ ×_{X_S} X_T`, a chart built from a chart `Ch` at the image in `Y₀` and the coordinates
`t_u`, `u ∈ T \ S`, inherits the monomial form `ι(g) t^n` of `Ch`, with `n` on `S` and extra
powers of the `t_u` (item 7d.3).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace Singularity.LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}

/-- **The skeleton chart on the base change is monomial (item 7d.3).** If the monomials of `Ch`
and the `b_m` are `e(ι(g) t^n)`, then the monomials of `Ch'` and the `g^#(b_m)` are
`e'(ι(g) t^n ∏_u t_u^(c_u))`, given `e^x = g^#(e^(ψ(x)_2)) ∏_u t_u^(ψ(x)_1(u))` on `Ch'`. -/
theorem Restricts.exists_monomial_of_mem_originChart (hq : C.Restricts C₀ q) (hS : S ⊆ T)
    {Ξ₀ : C₀.frame.X.IdealSheafData} (hΞ₀ : C₀.frame.IsStable Ξ₀) {Y₀ : Scheme.{u}}
    [IsIntegral Y₀] {f₀ : Y₀ ⟶ C₀.frame.X} (hf₀ : IsNormalizedBlowup f₀ Ξ₀)
    [IsIntegral (pullback f₀ q)] {y : ↥(pullback f₀ q)}
    (Ch : LogChart (Y₀.presheaf.stalk (pullback.fst f₀ q y))
      (pullbackIdealAt f₀ C₀.cubeBoundary (pullback.fst f₀ q y)))
    {s : ℕ} (b : Fin s → Y₀.presheaf.stalk (pullback.fst f₀ q y))
    (hCh : ∀ x ∈ Set.range Ch.mono ∪ Set.range b, ∃ (g : A.X.functionField) (n : S → ℤ),
      algebraMap _ Y₀.functionField x =
        blowupFieldEquiv hΞ₀ hf₀ (C₀.ι g * ∏ v, C₀.coordFn v ^ n v))
    (Ch' : LogChart ((pullback f₀ q).presheaf.stalk y)
      (pullbackIdealAt (pullback.snd f₀ q) C.cubeBoundary y))
    (ψ : Ch'.monoid ≃+ (ULift.{u} ↥(T \ S) →₀ ℕ) × Ch.monoid)
    (hψ : ∀ x, Ch'.mono x = ((pullback.fst f₀ q).stalkMap y).hom (Ch.mono (ψ x).2) *
      ∏ u : ULift.{u} ↥(T \ S), (pullback f₀ q).presheaf.germ ⊤ y trivial
        ((pullback.snd f₀ q).appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩)) ^
          (ψ x).1 u) :
    ∀ x ∈ Set.range Ch'.mono ∪ Set.range (((pullback.fst f₀ q).stalkMap y).hom ∘ b),
      ∃ (g : A.X.functionField) (n : S → ℤ) (c : ULift.{u} ↥(T \ S) → ℕ),
        algebraMap _ (pullback f₀ q).functionField x =
          blowupFieldEquiv (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
            (isNormalizedBlowup_pullback_snd hq hf₀)
            (C.ι g * (∏ v : S, C.coordFn ⟨v, hS v.2⟩ ^ n v) *
              ∏ u, C.coordFn ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩ ^ c u) := by
  have hval := (hq.functionField_pullback_fst hS hΞ₀ hf₀ y).1
  have hvalu := (hq.functionField_pullback_fst hS hΞ₀ hf₀ y).2
  rintro x (⟨a, rfl⟩ | ⟨m, rfl⟩)
  · obtain ⟨g, n, h⟩ := hCh _ (Or.inl ⟨(ψ a).2, rfl⟩)
    refine ⟨g, n, fun u => (ψ a).1 u, ?_⟩
    rw [hψ, map_mul (algebraMap _ _), map_prod, hval _ g n h]
    simp only [map_mul, map_prod, map_pow, hvalu]
  · obtain ⟨g, n, h⟩ := hCh _ (Or.inr ⟨m, rfl⟩)
    exact ⟨g, n, 0, by simpa using hval _ g n h⟩

end Singularity.LinkFrame.CubeFrame
