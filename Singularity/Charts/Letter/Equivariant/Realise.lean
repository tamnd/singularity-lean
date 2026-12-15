/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Letter.Equivariant.Family
import Singularity.Charts.Letter.Spec.Defs

/-!
# Semi-invariants and realised moves of the Gauss families of isometric families

Let `K` be a subfield of `Ω = κ((t^ℝ))` and `a` a Gauss tuple of radius `1` over `K`. Each isometric
family `Φ` over `(K, a)` has a Gauss family in the henselization `E` of `K(a)`. If every family
multiplies `ω ∈ K` by an element `χ₀` of `k[a]`, then `ω` is semi-invariant: a transformed embedding
`j` of `E` sends `a` to `a'`, so a forward move multiplies the value of `ω` by `χ₀` read at `a'`.
This needs neither the largeness of `Ω` nor the finite generation of `K`. If `Ω` is large over `k`
and `K` is finitely generated over `k`, the transformed embeddings are the moves of `Φ`, so the
letters of additive action data realise the moves of the Gauss family.

## Main results

* `Singularity.Charts.Letter.isSemiInvariant_of_mulByParameterField`: an element multiplied by a
  parameter by every family is semi-invariant for their Gauss families.
* `Singularity.Charts.Letter.AdditiveActionData.realisedBy`: the letters of additive action data
  of `Φ` realise the moves of the Gauss family of `Φ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- **Semi-invariance from multiplication by a parameter.** If each isometric family `FF t`
multiplies `ω ∈ K` by an element of `k[a]`, then `ω` is semi-invariant for the Gauss families of
the `FF t`. The factor of `FF t` is `χ₀ = P(a)` for a polynomial `P` over `k`, and a forward move
by `a'` multiplies the value of `ω` by `P(a')`. -/
theorem isSemiInvariant_of_mulByParameterField {I : Type*} (ha : IsGaussTuple K a 1)
    (FF : I → Bridge.IsometricFamily K a) {ω : K}
    (hω : ∀ t, (FF t).MulByParameterField (ω : HahnSeries ℝ κ)) :
    IsSemiInvariant (fun t => (FF t).toGaussFamily ha) ω := by
  intro t
  obtain ⟨χ₀, hχ₀, hg⟩ := hω t
  rw [Algebra.adjoin_range_eq_range_aeval] at hχ₀
  obtain ⟨P, rfl⟩ := hχ₀
  have key : ((FF t).toGaussFamily ha).Φ (((FF t).toGaussFamily ha).ι ω) =
      ((FF t).toGaussFamily ha).ι ω * aeval ((FF t).toGaussFamily ha).a P :=
    Subtype.ext (hg.trans (congrArg ((ω : HahnSeries ℝ κ) * ·)
      (comp_aeval_apply (f := ((FF t).toGaussFamily ha).a)
        (henselizationField (adjoinTuple K a)).val P).symm))
  refine ⟨fun a' => aeval a' P, fun Q _ a' Q' ⟨j, _, hjι, hja, hQ'⟩ => ?_⟩
  have h1 : Q' ω = j (((FF t).toGaussFamily ha).Φ (((FF t).toGaussFamily ha).ι ω)) := hQ' ω
  have h2 : j (((FF t).toGaussFamily ha).ι ω) = Q ω := hjι ω
  rw [h1, key, map_mul, h2, comp_aeval_apply]
  exact congrArg (Q ω * aeval · P) (funext hja)

/-- **Additive action data realise the moves.** If `Ω` is large over `k` and `K` is finitely
generated over `k`, the letters `ℓ` and `ℓi` of additive action data of `Φ` at `j₀` realise the
moves of the Gauss family of `Φ` at the coordinate `j₀`. -/
theorem AdditiveActionData.realisedBy (hL : IsLarge k κ) (hK : K.FG) (ha : IsGaussTuple K a 1)
    {Φ : Bridge.IsometricFamily K a} {j₀ : Fin N} (D : AdditiveActionData Φ j₀) :
    (Φ.toGaussFamily ha).RealisedBy j₀ D.ℓ D.ℓi :=
  fun b a' Q Q' hQ h =>
    D.act_eq b a' Q Q' hQ ((Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff
      Φ ha hL hK).1 h)

end Singularity.Charts.Letter
