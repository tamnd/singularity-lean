/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GaussFiber
import Singularity.Charts.Letter.Lipschitz.Action
import Singularity.Charts.Tower.PushAxioms

/-!
# Moves of the pushed points

The clauses of `Tower.PushAxioms` speak about the moves of points by the isometric families
`FF t`. This file shows that these moves are unique, and that they exist at the points the tower
reads, in a large model with `trdeg_k K ≤ ℵ₀` and a Gauss tuple `a` of radius `1` over `K`.

## Main results

* `Charts.Bridge.IsometricFamily.isLetter_flow`: the automorphism of an isometric family, in
  either direction, is a letter over `(K, a)`.
* `Charts.Bridge.IsometricFamily.Moves.unique`: a family moves a point to at most one point.
* `Charts.Bridge.IsometricFamily.exists_moves`: a family moves every point over which `a` is a
  Gauss tuple of radius `1`.
* `Charts.Tower.PushAxioms.exists_moves`: it moves the action of the pushed action at such a
  point.
* `Charts.Tower.PushAxioms.exists_moves_of_fiber`: at a zero `(s₀, s')` of the twist system with
  `|s₀| ≤ 1`, the moves of the inclusion, of its action by `s'`, and back from the action by `s₀`
  on the first move all exist.

## Proof outline

A move by `a` is `Charts.LetterMovesBy` for the automorphism `Φ.flow b`, so uniqueness is
`Charts.LetterMovesBy.unique`: `K` lies in the henselization of `K(a)`, which the automorphism
maps onto itself. Existence is `Charts.exists_letterMovesBy`; the moved point is a `k`-embedding
because the extension `j` agrees with a `k`-embedding on `K` and `Φ.flow b` fixes `k`. The
pushed action keeps the leading terms, so `a` stays a Gauss tuple over the acted point, and a
move target is a point over which `a` is a Gauss tuple. At a twist zero `|s'| ≤ 1`, so the
action by `s'` is defined at the inclusion.

This is part of the R1 route for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

namespace Bridge.IsometricFamily

variable (Φ : IsometricFamily K a)

/-- The automorphism of an isometric family, in either direction, is a letter over `(K, a)`. -/
theorem isLetter_flow (b : Bool) : IsLetter K a (Φ.flow b) := by
  refine ⟨Φ.isIsometric_flow b, fun f => ?_⟩
  have hf : (f : HahnSeries ℝ κ) ∈ henselization (adjoinTuple K a) := by
    rw [← coe_henselizationField]
    exact le_henselizationField _ (IntermediateField.subset_adjoin k _ (Or.inl f.2))
  cases b
  · rw [← Φ.image_henselization] at hf
    obtain ⟨x, hx, hxf⟩ := hf
    show Φ.g.symm f ∈ _
    rwa [← hxf, RingEquiv.symm_apply_apply]
  · rw [← Φ.image_henselization]
    exact ⟨f, hf, rfl⟩

/-- A move target is a point. -/
theorem Moves.isPt {Φ : IsometricFamily K a} {b : Bool} {a' : Fin N → HahnSeries ℝ κ}
    {P Q : K →ₐ[k] HahnSeries ℝ κ} (h : Φ.Moves b a' P Q) : Letter.IsPt Q :=
  LetterMovesBy.isIsometricEmbedding (P := (P : K →+* HahnSeries ℝ κ)) (Φ.isIsometric_flow b) h

/-- **Uniqueness.** An isometric family moves a point by a tuple to at most one point. -/
theorem Moves.unique {Φ : IsometricFamily K a} {b : Bool} {a' : Fin N → HahnSeries ℝ κ}
    {P Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ} (h₁ : Φ.Moves b a' P Q₁) (h₂ : Φ.Moves b a' P Q₂) :
    Q₁ = Q₂ :=
  AlgHom.coe_ringHom_injective
    (LetterMovesBy.unique (P := (P : K →+* HahnSeries ℝ κ)) (Φ.isLetter_flow b) h₁ h₂)

/-- **Existence.** In a large model, with `trdeg_k K ≤ ℵ₀` and a Gauss tuple `a` of radius `1`
over `K`, an isometric family moves by `a` every point over which `a` is a Gauss tuple of radius
`1`. -/
theorem exists_moves (hκ : IsLarge k κ) (hK : Algebra.trdeg k K ≤ Cardinal.aleph0)
    (ha : IsGaussTuple K a 1) (b : Bool) {P : K →ₐ[k] HahnSeries ℝ κ} (hP : Letter.IsPt P)
    (hPa : ∀ R : MvPolynomial (Fin N) K,
      absVal (eval₂ (P : K →+* HahnSeries ℝ κ) a R) = gaussNorm R 1) :
    ∃ Q, Φ.Moves b a P Q := by
  obtain ⟨Q, j, hj, hjP, hja, hQ⟩ :=
    exists_letterMovesBy hκ hK (Φ.isIsometric_flow b) ha ⟨(P : K →+* HahnSeries ℝ κ), hP⟩ hPa
  have hfix : ∀ r : k, Φ.flow b (algebraMap k (HahnSeries ℝ κ) r) =
      algebraMap k (HahnSeries ℝ κ) r := by
    intro r
    cases b
    · exact Φ.g.symm_apply_eq.2 (Φ.fixesGround r).symm
    · exact Φ.fixesGround r
  refine ⟨{ (Q.1 : K →+* HahnSeries ℝ κ) with commutes' := fun r => ?_ }, j, hj, hjP, hja, hQ⟩
  have hm := K.algebraMap_mem r
  calc Q.1 (algebraMap k K r) = pointFun K Q.1 (algebraMap k (HahnSeries ℝ κ) r) :=
        (congrArg Q.1 (Subtype.ext rfl)).trans (pointFun_of_mem Q.1 hm).symm
    _ = j (algebraMap k (HahnSeries ℝ κ) r) := by rw [hQ _ hm, hfix]
    _ = algebraMap k (HahnSeries ℝ κ) r := by
        rw [hjP _ hm, pointFun_of_mem _ hm]
        exact (congrArg P (Subtype.ext rfl)).trans (P.commutes r)

end Bridge.IsometricFamily

namespace Tower

open Letter

variable {p n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a}

namespace PushAxioms

/-- In a large model, the family `FF t` moves by `a` the action of the pushed action at a point
over which `a` is a Gauss tuple of radius `1`, for every tuple of the closed unit polydisc. -/
theorem exists_moves (hκ : IsLarge k κ) (hK : Algebra.trdeg k K ≤ Cardinal.aleph0)
    (ha : IsGaussTuple K a 1) (P : PushAxioms p K a FF) (t : Fin n) (b : Bool)
    {Q : K →ₐ[k] HahnSeries ℝ κ} (hQ : IsPt Q)
    (hQa : ∀ R : MvPolynomial (Fin N) K,
      absVal (eval₂ (Q : K →+* HahnSeries ℝ κ) a R) = gaussNorm R 1)
    {s : Fin P.e → HahnSeries ℝ κ} (hs : ∀ i, absVal (s i) ≤ 1) :
    ∃ Q', (FF t).Moves b a (P.Θ.act Q s) Q' :=
  (FF t).exists_moves hκ hK ha b (P.Θ.isPt_act hQ hs)
    (absVal_eval₂_eq_gaussNorm_of_hasSameLeadingTerms (P := Q) (P' := P.Θ.act Q s) hQ
      (P.gr.1 Q s hQ hs) hQa)

/-- **The moves at a twist zero.** In a large model, let `(s₀, s')` be a zero of the twist system
of `FF t` with `|s₀| ≤ 1`, for `1 < p`. Then `FF t` moves the inclusion of `K` to some `Q₁`, moves
the action of the inclusion by `s'` to some `Q₂`, and moves the action of `Q₁` by `s₀` back to some
`Q₃`. -/
theorem exists_moves_of_fiber (hκ : IsLarge k κ) (hK : Algebra.trdeg k K ≤ Cardinal.aleph0)
    (ha : IsGaussTuple K a 1) (P : PushAxioms p K a FF) (hp : 1 < p) (t : Fin n)
    {s₀ s' : Fin P.e → HahnSeries ℝ κ} (hs₀ : ∀ i, absVal (s₀ i) ≤ 1)
    (hfib : ∀ i, eval (Sum.elim s₀ s') (twistPoly p (P.c t) i) = 0) :
    ∃ Q₁ Q₂ Q₃ : K →ₐ[k] HahnSeries ℝ κ, (FF t).Moves true a K.val Q₁ ∧
      (FF t).Moves true a (P.Θ.act K.val s') Q₂ ∧ (FF t).Moves false a (P.Θ.act Q₁ s₀) Q₃ := by
  have hpt : IsPt (IntermediateField.val K) := fun _ => rfl
  have hKa : ∀ R : MvPolynomial (Fin N) K,
      absVal (eval₂ ((IntermediateField.val K : K →ₐ[k] HahnSeries ℝ κ) :
        K →+* HahnSeries ℝ κ) a R) = gaussNorm R 1 := fun R => ha R
  obtain ⟨Q₁, h₁⟩ := (FF t).exists_moves hκ hK ha true hpt hKa
  obtain ⟨Q₂, h₂⟩ := P.exists_moves hκ hK ha t true hpt hKa
    ((P.ψ_bound t).absVal_le_one_of_twist_eq_zero hp hs₀ hfib)
  obtain ⟨Q₃, h₃⟩ := P.exists_moves hκ hK ha t false h₁.isPt
    ((FF t).absVal_eval₂_eq_gaussNorm_of_moves ha h₁) hs₀
  exact ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃⟩

end PushAxioms

end Tower

end Singularity.Charts
