/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeUnit
import Singularity.Frames.BallTubeVisible

/-!
# Fresh variables in turn, and the visible witness of a ball tube

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432 (PR 10a of the step 3 core). The core puts new witnesses in front of old ones: each new witness has a unit coefficient at a monomial in its own variables, where the old witnesses and the later new ones have coefficients in the maximal ideal. On a ball tube with a visible ball, one of the new witnesses comes from the ball.

## Main results

* `Singularity.MvPowerSeries.HomResidueIndep.append`: the fresh variable lemma `HomResidueIndep.cons`, applied to several series in turn. It extends `homResidueIndep_of_triangular` (a single variable per series and no old family).
* `Singularity.LinkFrame.BallTube.visible_witness`: a visible ball at `z` gives a germ `r` whose normalized expansion `Θ♮(r)` has coefficients in `𝒪_{C,z}` and a unit coefficient at a monomial in the ball variables alone.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] [IsLocalRing R]

omit [IsLocalRing R] in
/-- Residue independence does not see a cast of the index. -/
private theorem HomResidueIndep.comp_cast {n n' : ℕ} (h : n' = n)
    {F G : Fin n → _root_.MvPowerSeries σ R} (hind : HomResidueIndep F G) :
    HomResidueIndep (F ∘ Fin.cast h) (G ∘ Fin.cast h) := by
  subst h
  exact hind

/-- **Fresh variables, in turn.** Let the quotients `F_i / G_i` be residue independent, and let `H_l` have a unit coefficient at a monomial that involves a variable of `V_l`, while the coefficients of every `F_i`, `G_i` and of every later `H_l'` at the monomials that involve `V_l` lie in the maximal ideal. Then the quotients `H_l / 1` and `F_i / G_i` are residue independent. -/
theorem HomResidueIndep.append {ρ : ℕ} {F G : Fin ρ → _root_.MvPowerSeries σ R}
    (hind : HomResidueIndep F G) : ∀ {s : ℕ} (H : Fin s → _root_.MvPowerSeries σ R)
    (V : Fin s → σ → Prop),
    (∀ l, ∃ d : σ →₀ ℕ, (∃ x, V l x ∧ d x ≠ 0) ∧ IsUnit (_root_.MvPowerSeries.coeff d (H l))) →
    (∀ l l', l < l' → ∀ d : σ →₀ ℕ, (∃ x, V l x ∧ d x ≠ 0) →
      _root_.MvPowerSeries.coeff d (H l') ∈ maximalIdeal R) →
    (∀ l i d, (∃ x, V l x ∧ d x ≠ 0) → _root_.MvPowerSeries.coeff d (F i) ∈ maximalIdeal R ∧
      _root_.MvPowerSeries.coeff d (G i) ∈ maximalIdeal R) →
    HomResidueIndep (Fin.append H F) (Fin.append (fun _ => 1) G)
  | 0, H, _, _, _, _ => by
    rw [show H = Fin.elim0 from funext fun i => i.elim0,
      show (fun _ => 1 : Fin 0 → _root_.MvPowerSeries σ R) = Fin.elim0 from funext fun i => i.elim0,
      Fin.elim0_append, Fin.elim0_append]
    exact hind.comp_cast _
  | s + 1, H, V, hu, ht, hFV => by
    classical
    have hFV' : ∀ (i : Fin (s + ρ)) (d : σ →₀ ℕ), (∃ x, V 0 x ∧ d x ≠ 0) →
        _root_.MvPowerSeries.coeff d (Fin.append (Fin.tail H) F i) ∈ maximalIdeal R ∧
          _root_.MvPowerSeries.coeff d
            (Fin.append (fun _ => 1 : Fin s → _root_.MvPowerSeries σ R) G i) ∈ maximalIdeal R := by
      intro i d hd
      induction i using Fin.addCases with
      | left l =>
        have hd0 : d ≠ 0 := fun h0 => by
          obtain ⟨x, -, hx⟩ := hd
          exact hx (by rw [h0, Finsupp.coe_zero, Pi.zero_apply])
        rw [Fin.append_left, Fin.append_left, _root_.MvPowerSeries.coeff_one, ite_eq_right hd0]
        exact ⟨ht 0 l.succ (Fin.succ_pos l) d hd, zero_mem _⟩
      | right i =>
        rw [Fin.append_right, Fin.append_right]
        exact hFV 0 i d hd
    have h := (HomResidueIndep.append hind (Fin.tail H) (Fin.tail V) (fun l => hu l.succ)
      (fun l l' hl => ht l.succ l'.succ (Fin.succ_lt_succ_iff.2 hl))
      fun l => hFV l.succ).cons hFV' (hu 0)
    have h1 : (fun _ => 1 : Fin (s + 1) → _root_.MvPowerSeries σ R) = Fin.cons 1 fun _ => 1 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [← Fin.cons_self_tail H, h1, Fin.append_cons, Fin.append_cons]
    exact h.comp_cast _

end MvPowerSeries

namespace LinkFrame

variable {k : Type u} [Field k]

attribute [local instance] LinkFrame.algebraFunctionField

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- **The visible witness.** If the ball is visible at `z`, some germ `r` at `z` gives a normalized expansion `Θ♮(r)` with coefficients in `𝒪_{C,z}` and a unit coefficient at a monomial in the ball variables alone. The ball flows have level `0`, and the other flows do not move at that monomial. -/
theorem visible_witness (hC : C.ChainConditions)
    {τ : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτ : C.IsTorusExpansion τ) {z : C.X} {a : C.X.presheaf.stalk z}
    (ha : stalkIdeal C.boundary z = Ideal.span {a}) (hvis : Tb.BallVisible z) :
    ∃ r : C.X.presheaf.stalk z, C.IsUnitSeriesAt z (C.normalizedExpansion τ a 1 r) ∧
      ∃ d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ, (∃ j, d (Sum.inr (ballIdx Tb.hlen j)) ≠ 0) ∧
        ∃ g : C.X.presheaf.stalk z, IsUnit g ∧
          algebraMap _ _ g = MvPowerSeries.coeff d (C.normalizedExpansion τ a 1 r) := by
  classical
  obtain ⟨r, e, he, g, hg, hge⟩ := hvis
  obtain ⟨j, hj⟩ := Function.ne_iff.1 he
  have hval : ∀ j, (ballIdx Tb.hlen j : ℕ) = A.chainLength + (Tb.q + 1) + j := fun _ => rfl
  have hinj : Function.Injective (ballIdx Tb.hlen) := fun j j' h => by
    have := congrArg Fin.val h
    rw [hval, hval] at this
    exact Fin.ext (by omega)
  set c : Fin C.chainLength → ℕ := Function.extend (ballIdx Tb.hlen) e 0 with hc
  have hcb : ∀ j, c (ballIdx Tb.hlen j) = e j := fun j => hinj.extend_apply e 0 j
  have hc0 : ∀ i : Fin C.chainLength, (i : ℕ) < A.chainLength + (Tb.q + 1) → c i = 0 := by
    intro i hi
    rw [hc, Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => by
      have := congrArg Fin.val hj
      rw [hval] at this
      omega]
    rfl
  let d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim 0 c)
  have hd : Finsupp.sumFinsuppEquivProdFinsupp d = (0, Finsupp.equivFunOnFinite.symm c) := by
    ext i <;> simp [d]
  have key : MvPowerSeries.coeff d (C.normalizedExpansion τ a 1 r) =
      iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ r) := by
    have hsum : ∑ i, C.level i * c i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : (i : ℕ) < A.chainLength + (Tb.q + 1)
      · rw [hc0 i hi, mul_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, ballIdx Tb.hlen j = i :=
          ⟨⟨i - (A.chainLength + (Tb.q + 1)), by have := i.isLt; have := Tb.hlen; omega⟩,
            Fin.ext (by rw [hval]; dsimp only; omega)⟩
        rw [Tb.level_ballIdx, zero_mul]
    have hit : iterCoeff (C.chainAt z) c (algebraMap _ _ r) =
        iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ r) := by
      rw [iterCoeff_append (A.chainLength + (Tb.q + 1)) Tb.hlen]
      have h0 : (fun i => c (Fin.cast Tb.hlen.symm (Fin.castAdd Tb.r i))) = 0 :=
        funext fun i => hc0 _ i.isLt
      have hb : (fun j => C.chainAt z (ballIdx Tb.hlen j)) = fun j => C.flow (ballIdx Tb.hlen j) :=
        funext fun j => chainAt_apply_of_inDom (Tb.ball_dom j z)
      rw [h0, iterCoeff_eq_self _ fun i f => C.constantCoeff_chainAt z _ f]
      show iterCoeff (fun j => C.chainAt z (ballIdx Tb.hlen j))
        (fun j => c (ballIdx Tb.hlen j)) _ = _
      simp only [hb, hcb]
    rw [coeff_normalizedExpansion, hd]
    simp only [Finsupp.coe_equivFunOnFinite_symm, hsum, one_mul, hit, pow_zero, map_one, inv_one,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hτ.constantCoeff_eq]
  refine ⟨r, ⟨fun d => hC.coeffsIn_normalizedExpansion hτ ha (isBoundaryMonomialAt_one z) r d,
    d, g, hg, by rw [key, hge]⟩, d, ⟨j, by simpa [d, hcb] using hj⟩, g, hg, by rw [key, hge]⟩

end BallTube

end LinkFrame

end Singularity
