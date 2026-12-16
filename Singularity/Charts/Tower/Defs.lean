/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Bridges

/-!
# Vocabulary for the tower over monomial charts

This file holds the first definitions of the tower part of the proof of Statement C (route R1, block B4). They are stated in the vocabulary of `Singularity/Statements/StableChart.lean`: charts, their rings and monomials, domination, and the Hahn field `HahnSeries ℝ κ` with its absolute value.

## Main definitions

* `Charts.Chart.Dominates.trans`: domination of charts (Definition 20.1.6) is transitive, when the monomial coordinates of the top chart are non-zero.
* `Tower.EventuallyDom L C P`: the property `P` holds for every monomial chart of `L` that dominates some fixed monomial chart above `C`. This is how the tower says "on all charts far enough up", with no index set of charts.
* `Tower.chartSub K C`: the elements of `K` that lie in the ring of the chart `C`, as a subring of `K`.
* `Tower.IsCentredPt x π`: the point `π` of a subalgebra `B` of `Ω` keeps the closed and the open unit balls of `B` and the absolute values of the tuple `x`.
* `Tower.extendPt π s`: the point of a polynomial ring over `R` that is `π` on `R` and sends the variables to `s`.
* `Tower.addSysEval ψ x y`: the value at `(x, y)` of a square system of one-variable polynomials in two blocks of variables.

## The choices

There is no index set of charts with an order. Statements over "all charts far enough up" quantify over monomial charts ordered by domination, through `EventuallyDom`. Two such statements can be combined (`EventuallyDom.and`) when any two monomial charts have a common dominating one; that is a hypothesis here, and under local monomialization it holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Domination of charts is transitive (Definition 20.1.6), when the monomial coordinates of `C''` are non-zero. A monomial of `C'` is a monomial of `C''`, since the units of the ring of `C'` are units of the ring of `C''` and each `z'_i` is a monomial of `C''`. For `f` in the ring of `C''`, a denominator `b''` from `C'` and denominators `b` of `b''` and `b'` of `f b''` from `C` give the denominator `b'' b b'`. -/
theorem Chart.Dominates.trans {C C' C'' : Chart k κ} (h₂ : C''.Dominates C') (h₁ : C'.Dominates C)
    (hz : ∀ i, C''.z i ≠ 0) : C''.Dominates C := by
  have hmono : ∀ f, IsMonomial C' f → IsMonomial C'' f := by
    rintro _ ⟨e, he, m, rfl⟩
    refine Monomialization.isMonomial_mul hz (Monomialization.isMonomial_of_isUnitIn
      ⟨h₂.1.1 he.1, he.2.1, h₂.1.1 he.2.2⟩) ?_
    exact Monomialization.isMonomial_prod hz Finset.univ (f := fun i => C'.z i ^ m i)
      fun i _ => Monomialization.isMonomial_zpow hz (h₂.2 i) (m i)
  refine ⟨⟨fun f hf => h₂.1.1 (h₁.1.1 hf), fun f hf => ?_⟩, fun i => hmono _ (h₁.2 i)⟩
  obtain ⟨b'', hb'', hm'', hfb''⟩ := h₂.1.2 f hf
  obtain ⟨b, hb, hm, hbb⟩ := h₁.1.2 b'' hb''
  obtain ⟨b', hb', hm', hfb'⟩ := h₁.1.2 (f * b'') hfb''
  refine ⟨b'' * b * b', C.ring.mul_mem hbb hb',
    Monomialization.isMonomial_mul hz (Monomialization.isMonomial_mul hz hm'' (hmono _ hm))
      (hmono _ hm'), ?_⟩
  have h : f * (b'' * b * b') = f * b'' * b' * b := by ring
  rw [h]
  exact C.ring.mul_mem hfb' hb

/-- Domination between monomial charts is transitive. -/
theorem Chart.Dominates.trans_of_isMonomialChart {L : IntermediateField k (HahnSeries ℝ κ)}
    {C C' C'' : Chart k κ} (hC'' : IsMonomialChart L C'') (h₂ : C''.Dominates C')
    (h₁ : C'.Dominates C) : C''.Dominates C :=
  h₂.trans h₁ hC''.z_ne_zero

namespace Tower

/-- The property `P` of charts holds far enough up over the chart `C`, among the monomial charts of `L`: there is a monomial chart `C₀` of `L` that dominates `C` such that `P` holds for every monomial chart of `L` that dominates `C₀`. -/
def EventuallyDom (L : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ)
    (P : Chart k κ → Prop) : Prop :=
  ∃ C₀ : Chart k κ, IsMonomialChart L C₀ ∧ C₀.Dominates C ∧
    ∀ C' : Chart k κ, IsMonomialChart L C' → C'.Dominates C₀ → P C'

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {P Q : Chart k κ → Prop}

/-- A property far enough up implies every property it implies on monomial charts. -/
theorem EventuallyDom.mono (h : EventuallyDom L C P)
    (hPQ : ∀ C', IsMonomialChart L C' → P C' → Q C') : EventuallyDom L C Q := by
  obtain ⟨C₀, h₀, hd, hP⟩ := h
  exact ⟨C₀, h₀, hd, fun C' hC' hd' => hPQ C' hC' (hP C' hC' hd')⟩

/-- Two properties that hold far enough up hold together far enough up, when any two monomial charts of `L` have a common dominating monomial chart. -/
theorem EventuallyDom.and
    (hdir : ∀ C₁ C₂ : Chart k κ, IsMonomialChart L C₁ → IsMonomialChart L C₂ →
      ∃ C', IsMonomialChart L C' ∧ C'.Dominates C₁ ∧ C'.Dominates C₂)
    (hP : EventuallyDom L C P) (hQ : EventuallyDom L C Q) :
    EventuallyDom L C fun C' => P C' ∧ Q C' := by
  obtain ⟨C₁, h₁, hd₁, hP⟩ := hP
  obtain ⟨C₂, h₂, hd₂, hQ⟩ := hQ
  obtain ⟨C₀, h₀, hd₀₁, hd₀₂⟩ := hdir C₁ C₂ h₁ h₂
  exact ⟨C₀, h₀, hd₀₁.trans_of_isMonomialChart h₀ hd₁, fun C' hC' hd' =>
    ⟨hP C' hC' (hd'.trans_of_isMonomialChart hC' hd₀₁),
      hQ C' hC' (hd'.trans_of_isMonomialChart hC' hd₀₂)⟩⟩

/-- A property of every monomial chart of `L` holds far enough up over a monomial chart `C`. -/
theorem EventuallyDom.of_forall (hC : IsMonomialChart L C)
    (h : ∀ C', IsMonomialChart L C' → P C') : EventuallyDom L C P :=
  ⟨C, hC, C.dominates_self, fun C' hC' _ => h C' hC'⟩

/-- The elements of `K` that lie in the ring of the chart `C`, as a subring of `K`. -/
noncomputable def chartSub (K : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) : Subring K :=
  C.ring.toSubring.comap (K.val : K →+* HahnSeries ℝ κ)

theorem mem_chartSub {K : IntermediateField k (HahnSeries ℝ κ)} {f : K} :
    f ∈ chartSub K C ↔ (f : HahnSeries ℝ κ) ∈ C.ring :=
  Iff.rfl

/-- The tuple `x` of the subalgebra `B` of `Ω` is centred for the point `π`: `π` maps elements of `B` of absolute value at most `1` to elements of absolute value at most `1`, and elements of absolute value less than `1` to elements of absolute value less than `1`, and it keeps the absolute value of each `x i`. -/
def IsCentredPt {B : Subalgebra k (HahnSeries ℝ κ)} {ι : Type*} (x : ι → B)
    (π : B →ₐ[k] HahnSeries ℝ κ) : Prop :=
  (∀ f : B, absVal (f : HahnSeries ℝ κ) ≤ 1 → absVal (π f) ≤ 1) ∧
    (∀ f : B, absVal (f : HahnSeries ℝ κ) < 1 → absVal (π f) < 1) ∧
      ∀ i, absVal (π (x i)) = absVal (x i : HahnSeries ℝ κ)

/-- The inclusion of a subalgebra is centred for every tuple. -/
theorem isCentredPt_val (B : Subalgebra k (HahnSeries ℝ κ)) {ι : Type*} (x : ι → B) :
    IsCentredPt x B.val :=
  ⟨fun _ h => h, fun _ h => h, fun _ => rfl⟩

/-- The point of the polynomial ring in `e` variables over `R` that is `π` on `R` and sends the variable `X i` to `s i`. -/
noncomputable def extendPt {R : Type*} [CommRing R] (π : R →+* HahnSeries ℝ κ) {e : ℕ}
    (s : Fin e → HahnSeries ℝ κ) : MvPolynomial (Fin e) R →+* HahnSeries ℝ κ :=
  MvPolynomial.eval₂Hom π s

example {R : Type*} [CommRing R] (π : R →+* HahnSeries ℝ κ) {e : ℕ}
    (s : Fin e → HahnSeries ℝ κ) (i : Fin e) : extendPt π s (MvPolynomial.X i) = s i := by
  simp [extendPt]

/-- The value at `(x, y)` of a square system `ψ` of one-variable polynomials in two blocks of `e` variables: the `i`-th entry is `∑_j ψ_{i, (X, j)}(x_j) + ψ_{i, (Y, j)}(y_j)`, with the `X`-block indexed by `Sum.inr` and the `Y`-block by `Sum.inl`. -/
noncomputable def addSysEval {e : ℕ} (ψ : Fin e → Fin e ⊕ Fin e → Polynomial (HahnSeries ℝ κ))
    (x y : Fin e → HahnSeries ℝ κ) : Fin e → HahnSeries ℝ κ :=
  fun i => ∑ j, ((ψ i (Sum.inr j)).eval (x j) + (ψ i (Sum.inl j)).eval (y j))

example {e : ℕ} (x y : Fin e → HahnSeries ℝ κ) :
    addSysEval (fun _ _ => (0 : Polynomial (HahnSeries ℝ κ))) x y = 0 := by
  funext i
  simp [addSysEval]

end Tower

end Singularity.Charts
