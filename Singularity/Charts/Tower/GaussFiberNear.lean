/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.CommMoves
import Singularity.Charts.Letter.TwistFiber
import Singularity.Charts.Proof.MovePoint
import Singularity.Charts.Tower.PushMoves

/-!
# The Gauss-fiber bounds

The closeness clauses of the tower compare the pushed action with the moves of the isometric
families at one Gauss point `s₀`, chosen before any chart. This file shows that the clauses of
`Tower.PushAxioms` give one constant below `1` for all these comparisons.

## Main definitions

* `Tower.GaussFiberNear`: one constant `ϑ_W < 1` for the moves at every zero `(s₀, s')` of the
  twist systems of the families.
* `Tower.GaussFiberNearA`: one constant `ϑ_A < 1` for the moves by the tuples that put a Gauss
  element `c₀` in one place of `a`.

## Main results

* `Charts.PointNear.mono`: nearness weakens with the constant.
* `Charts.exists_pointNear_of_unique`: near pairs that a relation determines uniquely are near
  with one constant.
* `Charts.exists_lt_one_forall_of_finite`: finitely many constants below `1` have a common bound
  below `1`.
* `Tower.gaussFiberNear` and `Tower.gaussFiberNearA`: both bounds hold.

## Proof outline

At a zero `(s₀, s')` of the twist system of the family `t`, every entry of `s'` has absolute value
at most `1`, so the conjugation clause applies and gives a near pair. The moves are unique, so the
pair and its constant depend only on `(t, s')`, and the zeros over `s₀` are finitely many. The
largest of these finitely many constants is the bound. For the moves by `a` with `c₀` in place
`j`, the commutation clause holds for the moves by every tuple, and the pairs `(t, j)` are finitely
many.

This is part of the R1 route for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- Nearness weakens with the constant. -/
theorem PointNear.mono {ϑ ϑ' : ℝ≥0} (hϑ : ϑ ≤ ϑ') {P Q : L →+* HahnSeries ℝ κ}
    (h : PointNear L ϑ P Q) : PointNear L ϑ' P Q :=
  fun f => (h f).trans (by gcongr)

/-- If a relation `R` holds for at most one element, and every element where it holds gives a near
pair `(F x, G x)`, then one constant `ϑ < 1` serves all of them. -/
theorem exists_pointNear_of_unique {α : Type*} (R : α → Prop)
    (F G : α → L →+* HahnSeries ℝ κ) (huniq : ∀ x y, R x → R y → x = y)
    (hnear : ∀ x, R x → IsNear L (F x) (G x)) :
    ∃ ϑ : ℝ≥0, ϑ < 1 ∧ ∀ x, R x → PointNear L ϑ (F x) (G x) := by
  by_cases h : ∃ x, R x
  · obtain ⟨x, hx⟩ := h
    obtain ⟨ϑ, hϑ, hN⟩ := hnear x hx
    refine ⟨ϑ, hϑ, fun y hy => ?_⟩
    obtain rfl := huniq x y hx hy
    exact hN
  · exact ⟨0, zero_lt_one, fun x hx => (h ⟨x, hx⟩).elim⟩

/-- Finitely many constants below `1`, each for a property that weakens with the constant, have
one common constant below `1`. -/
theorem exists_lt_one_forall_of_finite {ι : Type*} [Finite ι] (S : ι → ℝ≥0 → Prop)
    (hS : ∀ i ϑ ϑ', ϑ ≤ ϑ' → S i ϑ → S i ϑ') (h : ∀ i, ∃ ϑ : ℝ≥0, ϑ < 1 ∧ S i ϑ) :
    ∃ ϑ : ℝ≥0, ϑ < 1 ∧ ∀ i, S i ϑ := by
  classical
  cases nonempty_fintype ι
  choose ϑ hϑ hS' using h
  refine ⟨Finset.univ.sup ϑ, ?_, fun i => hS i _ _ (Finset.le_sup (Finset.mem_univ i)) (hS' i)⟩
  exact (Finset.sup_lt_iff (by simp)).2 fun i _ => hϑ i

namespace Tower

open Bridge Letter

/-- **The Gauss-fiber bound.** For a Gauss tuple `a` of radius `1` over `K`, isometric families
`FF` over `(K, a)` with a pushed-action record `P`, and a Gauss tuple `s₀` of radius `1` over
`K(a)`, there is one constant `ϑ_W < 1` such that, for every family `t` and every zero `(s₀, s')`
of its twist system, acting by `s₀` on the move of the inclusion of `K` is `ϑ_W`-near the move of
the inclusion acted on by `s'`. -/
def GaussFiberNear : Prop := StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a) (P : PushAxioms p K a FF),
  ∀ s₀ : Fin P.e → HahnSeries ℝ κ, IsGaussTuple (adjoinTuple K a) s₀ 1 →
  ∃ ϑW : ℝ≥0, ϑW < 1 ∧ ∀ t (s' : Fin P.e → HahnSeries ℝ κ),
    (∀ i, MvPolynomial.eval (Sum.elim s₀ s') (twistPoly p (P.c t) i) = 0) →
    ∀ Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ, (FF t).Moves true a (IntermediateField.val K) Q₁ →
      (FF t).Moves true a (P.Θ.act (IntermediateField.val K) s') Q₂ →
        PointNear K ϑW (P.Θ.act Q₁ s₀) Q₂

/-- **The Gauss-fiber bound along an axis.** For the data of `GaussFiberNear` and an element `c₀`
that is a Gauss tuple of radius `1` over `K(a)(s₀)`, there is one constant `ϑ_A < 1` such that,
for every graded trivial family `t` and every place `j`, acting by `s₀` on the move of the
inclusion of `K` by the tuple `a` with `c₀` in place `j` is `ϑ_A`-near the move by that tuple of
the inclusion acted on by `s₀`. -/
def GaussFiberNearA : Prop := StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a) (P : PushAxioms p K a FF),
  ∀ s₀ : Fin P.e → HahnSeries ℝ κ, IsGaussTuple (adjoinTuple K a) s₀ 1 →
  ∀ c₀ : HahnSeries ℝ κ, IsGaussTuple (adjoinTuple (adjoinTuple K a) s₀) ![c₀] 1 →
  ∃ ϑA : ℝ≥0, ϑA < 1 ∧ ∀ (t : Fin n) (j : Fin N), (FF t).IsGradedTrivial →
    ∀ Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ, (FF t).Moves true (Function.update a j c₀) (IntermediateField.val K) Q₁ →
      (FF t).Moves true (Function.update a j c₀) (P.Θ.act (IntermediateField.val K) s₀) Q₂ →
        PointNear K ϑA (P.Θ.act Q₁ s₀ : K →+* _) Q₂

/-- The twist zeros over `s₀` are finitely many, each gives one near pair through the
conjugation clause, and the largest constant is the bound. -/
theorem gaussFiberNear : GaussFiberNear.{u} := by
  intro k κ p _ _ _ _ _ _ _ _ _ K N a ha n FF P s₀ hs₀
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hs₀' : ∀ i, absVal (s₀ i) ≤ 1 := fun i =>
    (IsGaussTuple.absVal_eq (F := adjoinTuple K a) (a := s₀) (c := 1) hs₀ i).le
  have : ∀ t, Finite {s' : Fin P.e → HahnSeries ℝ κ |
      ∀ i, eval (Sum.elim s₀ s') (twistPoly p (P.c t) i) = 0} := fun t =>
    (finite_twistFiber hp (P.ψ_bound t).2.1 s₀).to_subtype
  refine (exists_lt_one_forall_of_finite
    (ι := Σ t, {s' : Fin P.e → HahnSeries ℝ κ |
      ∀ i, eval (Sum.elim s₀ s') (twistPoly p (P.c t) i) = 0})
    (fun x ϑ => ∀ Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ, (FF x.1).Moves true a K.val Q₁ →
      (FF x.1).Moves true a (P.Θ.act K.val x.2.1) Q₂ →
        PointNear K ϑ (P.Θ.act Q₁ s₀ : K →+* HahnSeries ℝ κ) Q₂)
    (fun _ _ _ hle h Q₁ Q₂ h₁ h₂ => (h Q₁ Q₂ h₁ h₂).mono hle) ?_).imp fun ϑ hϑ =>
    ⟨hϑ.1, fun t s' hfib Q₁ Q₂ h₁ h₂ => hϑ.2 ⟨t, s', hfib⟩ Q₁ Q₂ h₁ h₂⟩
  rintro ⟨t, s', hfib⟩
  have hfib' : ∀ i, eval (Sum.elim s₀ s') (twistPoly p (P.c t) i) = 0 := hfib
  have hz : ∀ i, absVal (Sum.elim s₀ s' i) ≤ 1 := by
    rintro (i | i)
    · exact hs₀' i
    · exact (P.ψ_bound t).absVal_le_one_of_twist_eq_zero hp hs₀' hfib' i
  obtain ⟨ϑ, hϑ, h⟩ := exists_pointNear_of_unique (L := K)
    (fun x : (K →ₐ[k] HahnSeries ℝ κ) × (K →ₐ[k] HahnSeries ℝ κ) =>
      (FF t).Moves true a K.val x.1 ∧ (FF t).Moves true a (P.Θ.act K.val s') x.2)
    (fun x => (P.Θ.act x.1 s₀ : K →+* HahnSeries ℝ κ)) (fun x => (x.2 : K →+* HahnSeries ℝ κ))
    (fun x y hx hy => Prod.ext (hx.1.unique hy.1) (hx.2.unique hy.2))
    (fun x hx => P.ψ_conj t (Sum.elim s₀ s') hz
      (fun i => by rw [hfib' i, map_zero]; exact zero_lt_one) x.1 x.2 hx.1 hx.2)
  exact ⟨ϑ, hϑ, fun Q₁ Q₂ h₁ h₂ => h (Q₁, Q₂) ⟨h₁, h₂⟩⟩

/-- The commutation clause holds for the moves by every tuple, the moves are unique, and the
pairs `(t, j)` are finitely many. -/
theorem gaussFiberNearA : GaussFiberNearA.{u} := by
  intro k κ p _ _ _ _ _ _ _ _ _ K N a ha n FF P s₀ hs₀ c₀ _
  have hs₀' : ∀ i, absVal (s₀ i) ≤ 1 := fun i =>
    (IsGaussTuple.absVal_eq (F := adjoinTuple K a) (a := s₀) (c := 1) hs₀ i).le
  refine (exists_lt_one_forall_of_finite (ι := Fin n × Fin N)
    (fun x ϑ => (FF x.1).IsGradedTrivial → ∀ Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ,
      (FF x.1).Moves true (Function.update a x.2 c₀) K.val Q₁ →
      (FF x.1).Moves true (Function.update a x.2 c₀) (P.Θ.act K.val s₀) Q₂ →
        PointNear K ϑ (P.Θ.act Q₁ s₀ : K →+* HahnSeries ℝ κ) Q₂)
    (fun _ _ _ hle h hgr Q₁ Q₂ h₁ h₂ => (h hgr Q₁ Q₂ h₁ h₂).mono hle) ?_).imp fun ϑ hϑ =>
    ⟨hϑ.1, fun t j hgr Q₁ Q₂ h₁ h₂ => hϑ.2 (t, j) hgr Q₁ Q₂ h₁ h₂⟩
  rintro ⟨t, j⟩
  by_cases hgr : (FF t).IsGradedTrivial
  · obtain ⟨ϑ, hϑ, h⟩ := exists_pointNear_of_unique (L := K)
      (fun x : (K →ₐ[k] HahnSeries ℝ κ) × (K →ₐ[k] HahnSeries ℝ κ) =>
        (FF t).Moves true (Function.update a j c₀) K.val x.1 ∧
          (FF t).Moves true (Function.update a j c₀) (P.Θ.act K.val s₀) x.2)
      (fun x => (P.Θ.act x.1 s₀ : K →+* HahnSeries ℝ κ)) (fun x => (x.2 : K →+* HahnSeries ℝ κ))
      (fun x y hx hy => Prod.ext (hx.1.unique hy.1) (hx.2.unique hy.2))
      (fun x hx => (P.comm t hgr).all K.val s₀ (fun _ => rfl) hs₀' true _ x.1 x.2 hx.1 hx.2)
    exact ⟨ϑ, hϑ, fun _ Q₁ Q₂ h₁ h₂ => h (Q₁, Q₂) ⟨h₁, h₂⟩⟩
  · exact ⟨0, zero_lt_one, fun h => (hgr h).elim⟩

end Tower

end Singularity.Charts
