/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Minpoly.Basic
import Singularity.Statements.StableChart

/-!
# Shared vocabulary for the stable chart proof

This file collects the definitions that several parts of the proof of Statement C use, so that each is defined once. All of them are stated in the vocabulary of `Singularity/Statements/StableChart.lean`: the Hahn field `HahnSeries ℝ κ`, its absolute value `Charts.absVal`, charts `Charts.Chart`, Gauss tuples, henselizations and the moves of Definition 20.2.7.

## Main definitions

* `Bridge.StandingHypotheses`: the standing assumptions of the proof. The ground field `k` is perfect of characteristic `p`, the residue field `κ` is algebraically closed, and `trdeg_k κ` is uncountable.
* `Bridge.StandingHypotheses₁`: the standing assumptions with the cardinality bound `#k < trdeg_k κ`, the hypotheses on `κ` of Statement `C♭`.
* `Bridge.IsometricFamily`: an isometric ring automorphism `g` of `Ω` that fixes `k` and each `a_i` and maps the henselization of `K(a)` onto itself, with its moves, group laws, graded triviality, torus condition and parameter multipliers.
* `Bridge.IsTransformedEmbedding`: the embedding `Q' = j ∘ g` on `K` for an isometric `k`-embedding `j` of `Ω` that extends `Q` and sends `a` to `a'`.
* `Bridge.logJacInf`: the infimum of `|det M|` over the logarithmic Jacobian matrices of `C` with respect to the monomial charts that dominate `C`.
* `Bridge.InSpanIn`, `Bridge.IsFullMultiple`, `Bridge.IsConjugateIsometric`, `Bridge.IsResidueMinpolyLift`, `Bridge.IsHenselRoot`, `Bridge.IsMonicPresentation`: membership in a span over a ring, multiples of `z_1 ⋯ z_r`, conjugates of equal size, lifts of residue minimal polynomials, Hensel roots, and monic presentations of the ring of a chart.

## The choices

The largeness of the model is not defined again: it is `Charts.IsLarge k κ`. The completeness of `Ω` is not an assumption: `Ω` is spherically complete by `Charts.isSphericallyComplete_absVal`. The group law of an isometric family is our `Charts.HasGroupLaw` applied to `g`, and its torus condition is our `Charts.IsTorusFlow`. The automorphism of an isometric family is a ring automorphism with a field saying that it fixes `k`, so that `Φ.g f` is the plain application to `f ∈ Ω`; `IsometricFamily.toAlgEquiv` gives the `k`-algebra automorphism.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity

namespace Charts

namespace Bridge

/-- The standing hypotheses of the proof, as a wrapper around a statement `P k κ p`: the statement holds for every ground field `k` that is perfect of characteristic `p` and every algebraically closed field `κ` over `k` of transcendence degree larger than `ℵ₀`. The instances come after `k`, `κ` and `p`, so that a statement can be written `StandingHypotheses fun k κ p => ...` and use them. -/
def StandingHypotheses
    (P : ∀ (k κ : Type u) (_p : ℕ) [Field k] [Field κ] [Algebra k κ] [Fact _p.Prime] [CharP k _p]
      [PerfectRing k _p] [IsAlgClosed κ], Prop) : Prop :=
  ∀ (k κ : Type u) (p : ℕ) [Field k] [Field κ] [Algebra k κ] [Fact p.Prime] [CharP k p]
    [PerfectRing k p] [IsAlgClosed κ], Cardinal.aleph0 < Algebra.trdeg k κ → P k κ p

example : StandingHypotheses.{u} fun k _ p => CharP k p :=
  fun _ _ _ _ _ _ _ h _ _ _ => h

/-- The standing hypotheses with the cardinality bound: `StandingHypotheses` with the extra assumption that `trdeg_k κ` is also larger than the cardinality of `k`. These are the hypotheses on `κ` of Statement `C♭` (`StableChartFlatWith`), so a statement under this wrapper can be used in its proof. -/
def StandingHypotheses₁
    (P : ∀ (k κ : Type u) (_p : ℕ) [Field k] [Field κ] [Algebra k κ] [Fact _p.Prime] [CharP k _p]
      [PerfectRing k _p] [IsAlgClosed κ], Prop) : Prop :=
  ∀ (k κ : Type u) (p : ℕ) [Field k] [Field κ] [Algebra k κ] [Fact p.Prime] [CharP k p]
    [PerfectRing k p] [IsAlgClosed κ], Cardinal.aleph0 < Algebra.trdeg k κ →
      Cardinal.mk k < Algebra.trdeg k κ → P k κ p

/-- A statement under the standing hypotheses also holds under the standing hypotheses with the cardinality bound. -/
theorem StandingHypotheses.toStandingHypotheses₁
    {P : ∀ (k κ : Type u) (_p : ℕ) [Field k] [Field κ] [Algebra k κ] [Fact _p.Prime] [CharP k _p]
      [PerfectRing k _p] [IsAlgClosed κ], Prop}
    (h : StandingHypotheses P) : StandingHypotheses₁ P :=
  fun k κ p _ _ _ _ _ _ _ h₀ _ => h k κ p h₀

example : StandingHypotheses₁.{u} fun k κ _ => Cardinal.mk k < Algebra.trdeg k κ :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => h

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- An isometric family over the subfield `K` and the tuple `a`: a ring automorphism `g` of `Ω` that keeps the absolute value, fixes `k` and each `a_i`, and maps the henselization of `K(a)` onto itself. -/
structure IsometricFamily (K : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) where
  /-- The automorphism of `Ω`. -/
  g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ
  /-- `|g f| = |f|` for all `f ∈ Ω`. -/
  isIsometric : IsIsometric g
  /-- `g` fixes the ground field `k`. -/
  fixesGround : FixesGround k g
  /-- `g` fixes each `a_i`. -/
  map_param : ∀ i, g (a i) = a i
  /-- `g` maps the henselization of `K(a)` onto itself. -/
  image_henselization : g '' henselization (adjoinTuple K a) = henselization (adjoinTuple K a)

namespace IsometricFamily

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

example (Φ : IsometricFamily K a) (f : HahnSeries ℝ κ) : absVal (Φ.g f) = absVal f :=
  Φ.isIsometric f

/-- The automorphism of an isometric family, as a `k`-algebra automorphism of `Ω`. -/
noncomputable def toAlgEquiv (Φ : IsometricFamily K a) :
    HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ :=
  AlgEquiv.ofRingEquiv Φ.fixesGround

example (Φ : IsometricFamily K a) (i : Fin N) : Φ.toAlgEquiv (a i) = a i :=
  Φ.map_param i

/-- `g` or its inverse: `g` for the direction `true` and `g⁻¹` for `false`. -/
noncomputable def flow (Φ : IsometricFamily K a) (b : Bool) : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ :=
  if b then Φ.g else Φ.g.symm

example (Φ : IsometricFamily K a) : Φ.flow false = Φ.g.symm :=
  rfl

/-- The family `Φ`, in the direction `b`, moves the embedding `Q` of `K` by `a'` to `Q'`: `Charts.Moves` for `g` (or `g⁻¹`), with `Q` and `Q'` read on `K`. -/
def Moves (Φ : IsometricFamily K a) (b : Bool) (a' : Fin N → HahnSeries ℝ κ)
    (Q Q' : K →ₐ[k] HahnSeries ℝ κ) : Prop :=
  Charts.Moves K a (Φ.flow b) (fun x => Q (ofAmbient K x)) a' (fun x => Q' (ofAmbient K x))

example (Φ : IsometricFamily K a) (a' : Fin N → HahnSeries ℝ κ) (Q Q' : K →ₐ[k] HahnSeries ℝ κ) :
    Φ.Moves true a' Q Q' ↔
      Charts.Moves K a Φ.g (fun x => Q (ofAmbient K x)) a' (fun x => Q' (ofAmbient K x)) :=
  Iff.rfl

/-- The family has a group law: `Charts.HasGroupLaw` for its automorphism. -/
abbrev IsGroupLaw (Φ : IsometricFamily K a) : Prop :=
  HasGroupLaw K a Φ.g

example (Φ : IsometricFamily K a) : Φ.IsGroupLaw ↔ HasGroupLaw K a Φ.g :=
  Iff.rfl

/-- The family has an exact additive group law: for every Gauss tuple `(a', a'')` of radius `1` over `K`, moving the inclusion of `K` by `a'` and then by `a''` agrees on `K` with moving it by `a' + a''`. -/
def HasExactGroupLaw (Φ : IsometricFamily K a) : Prop :=
  ∀ a' a'' : Fin N → HahnSeries ℝ κ, IsGaussTuple K (Sum.elim a' a'') (fun _ => 1) →
    ∀ Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ, Charts.Moves K a Φ.g id a' Q₁ →
      Charts.Moves K a Φ.g Q₁ a'' Q₂ → Charts.Moves K a Φ.g id (a' + a'') Q₃ →
        ∀ f ∈ K, Q₃ f = Q₂ f

example (Φ : IsometricFamily K a) (h : Φ.HasExactGroupLaw) (a' a'' : Fin N → HahnSeries ℝ κ)
    (hG : IsGaussTuple K (Sum.elim a' a'') fun _ => 1) (Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ)
    (h₁ : Charts.Moves K a Φ.g id a' Q₁) (h₂ : Charts.Moves K a Φ.g Q₁ a'' Q₂)
    (h₃ : Charts.Moves K a Φ.g id (a' + a'') Q₃) : ∀ f ∈ K, Q₃ f = Q₂ f :=
  h a' a'' hG Q₁ Q₂ Q₃ h₁ h₂ h₃

/-- The family is graded trivial on `K`: `|g f - f| < |f|` for every non-zero `f ∈ K`. -/
def IsGradedTrivial (Φ : IsometricFamily K a) : Prop :=
  ∀ f ∈ K, f ≠ 0 → absVal (Φ.g f - f) < absVal f

example (Φ : IsometricFamily K a) (h : Φ.IsGradedTrivial) {f : HahnSeries ℝ κ} (hf : f ∈ K)
    (h0 : f ≠ 0) : absVal (Φ.g f - f) < absVal f :=
  h f hf h0

/-- The family is a torus flow for `T_i` over `K₀`: `Charts.IsTorusFlow` for its automorphism. -/
abbrev IsTorus (Φ : IsometricFamily K a) (K₀ : IntermediateField k (HahnSeries ℝ κ)) {j : ℕ}
    (T : Fin j → HahnSeries ℝ κ) (i : Fin j) : Prop :=
  IsTorusFlow K₀ T i a Φ.g

example (Φ : IsometricFamily K a) (K₀ : IntermediateField k (HahnSeries ℝ κ)) {j : ℕ}
    (T : Fin j → HahnSeries ℝ κ) (i : Fin j) : Φ.IsTorus K₀ T i ↔ IsTorusFlow K₀ T i a Φ.g :=
  Iff.rfl

/-- The family multiplies `z` by a parameter: `g z = z χ` for some `χ` in the `k`-algebra `k[a]`. -/
def MulByParameterField (Φ : IsometricFamily K a) (z : HahnSeries ℝ κ) : Prop :=
  ∃ χ ∈ Algebra.adjoin k (Set.range a), Φ.g z = z * χ

example (Φ : IsometricFamily K a) : Φ.MulByParameterField 0 :=
  ⟨1, Subalgebra.one_mem _, by simp⟩

end IsometricFamily

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- `Q'` is a transformed embedding of `Q` by `a'` under the family `Φ`: there is a `k`-embedding `j` of `Ω` that keeps the absolute value, agrees with `Q` on `K`, sends `a` to `a'`, and has `Q' = j ∘ g` on `K`. Unlike `Charts.Moves`, `j` need not be onto. -/
def IsTransformedEmbedding (Φ : IsometricFamily K a) (a' : Fin N → HahnSeries ℝ κ)
    (Q Q' : K →ₐ[k] HahnSeries ℝ κ) : Prop :=
  ∃ j : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ, (∀ f, absVal (j f) = absVal f) ∧
    (∀ f : K, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧ ∀ f : K, Q' f = j (Φ.g f)

example (Φ : IsometricFamily K a) (Q : K →ₐ[k] HahnSeries ℝ κ)
    (j : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ) (hj : ∀ f, absVal (j f) = absVal f)
    (hQ : ∀ f : K, j f = Q f) : IsTransformedEmbedding Φ (fun i => j (a i)) Q
      ((j : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp
        ((Φ.toAlgEquiv : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp K.val)) :=
  ⟨j, hj, hQ, fun _ => rfl, fun _ => rfl⟩

/-- The chart constant of `C` in `L`: the infimum of `|det M|` over the logarithmic Jacobian matrices `M` of `C` with respect to the monomial charts `C'` of `L` that dominate `C`, after any bijection of the coordinates. -/
noncomputable def logJacInf (L : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) : ℝ≥0 :=
  sInf {x | ∃ (C' : Chart k κ) (e : C.Idx ≃ C'.Idx) (M : Matrix C.Idx C.Idx L),
    IsMonomialChart L C' ∧ C'.Dominates C ∧ IsLogJacobianMatrix L C C' e M ∧
      x = absVal ((M.det : L) : HahnSeries ℝ κ)}

example (L : IntermediateField k (HahnSeries ℝ κ)) (C C' : Chart k κ) (e : C.Idx ≃ C'.Idx)
    (M : Matrix C.Idx C.Idx L) (hC' : IsMonomialChart L C') (hD : C'.Dominates C)
    (hM : IsLogJacobianMatrix L C C' e M) :
    logJacInf L C ≤ absVal ((M.det : L) : HahnSeries ℝ κ) :=
  csInf_le (OrderBot.bddBelow _) ⟨C', e, M, hC', hD, hM, rfl⟩

/-- `f` lies in the span of the tuple `v` over the ring `R`: `f = ∑ g_j v_j` with each `g_j ∈ R`. -/
def InSpanIn (R : Subalgebra k (HahnSeries ℝ κ)) {ι : Type*} [Fintype ι]
    (v : ι → HahnSeries ℝ κ) (f : HahnSeries ℝ κ) : Prop :=
  ∃ g : ι → HahnSeries ℝ κ, (∀ j, g j ∈ R) ∧ f = ∑ j, g j * v j

example (R : Subalgebra k (HahnSeries ℝ κ)) {f : HahnSeries ℝ κ} (hf : f ∈ R) :
    InSpanIn R (fun _ : Fin 1 => (1 : HahnSeries ℝ κ)) f :=
  ⟨fun _ => f, fun _ => hf, by simp⟩

/-- `f` is a full multiple in the chart `C`: `f = e (z_1 ⋯ z_r) z^n` with `e` a unit of the ring of `C` and `n ∈ ℕ^r`. -/
def IsFullMultiple (C : Chart k κ) (f : HahnSeries ℝ κ) : Prop :=
  ∃ e, IsUnitIn C.ring e ∧ ∃ n : Fin C.r → ℕ, f = e * (∏ i, C.z i) * ∏ i, C.z i ^ n i

example (C : Chart k κ) {e : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) :
    IsFullMultiple C (e * ∏ i, C.z i) :=
  ⟨e, he, 0, by simp⟩

/-- The subfield `F` is conjugate isometric: every conjugate over `F` of an element `x` integral over `F`, that is every root in `Ω` of the minimal polynomial of `x` over `F`, has the absolute value of `x`. -/
def IsConjugateIsometric (F : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  ∀ x y : HahnSeries ℝ κ, IsIntegral F x → aeval y (minpoly F x) = 0 → absVal y = absVal x

example (F : IntermediateField k (HahnSeries ℝ κ)) (hF : IsConjugateIsometric F)
    {x y : HahnSeries ℝ κ} (hx : IsIntegral F x) (hy : aeval y (minpoly F x) = 0) :
    absVal y = absVal x :=
  hF x y hx hy

/-- The polynomial `h` lifts the minimal polynomial of the residue of `x` over the ring `R`: `h` is monic with coefficients in `R` and `|h(x)| < 1`, and every polynomial `H` with coefficients in `R`, of smaller degree and with `|H(x)| < 1`, has all its coefficients of absolute value `< 1`. -/
structure IsResidueMinpolyLift (R : Subalgebra k (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ)
    (h : (HahnSeries ℝ κ)[X]) : Prop where
  monic : h.Monic
  coeff_mem : ∀ i, h.coeff i ∈ R
  absVal_eval_lt : absVal (h.eval x) < 1
  minimal : ∀ H : (HahnSeries ℝ κ)[X], (∀ i, H.coeff i ∈ R) → H.natDegree < h.natDegree →
    absVal (H.eval x) < 1 → ∀ i, absVal (H.coeff i) < 1

example {R : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ} {h : (HahnSeries ℝ κ)[X]}
    (hh : IsResidueMinpolyLift R x h) : absVal (h.eval x) < 1 :=
  hh.absVal_eval_lt

/-- `θ` is a Hensel root of `G` near `θ₀` over the ring `A`: `G` is monic with coefficients in `A`, `θ₀ ∈ A`, `|G(θ₀)| < |G'(θ₀)|²`, `G(θ) = 0` and `|θ - θ₀| < |G'(θ₀)|`. -/
structure IsHenselRoot (A : Subalgebra k (HahnSeries ℝ κ)) (G : (HahnSeries ℝ κ)[X])
    (θ₀ θ : HahnSeries ℝ κ) : Prop where
  monic : G.Monic
  coeff_mem : ∀ i, G.coeff i ∈ A
  start_mem : θ₀ ∈ A
  absVal_eval_start : absVal (G.eval θ₀) < absVal (G.derivative.eval θ₀) ^ 2
  eval_eq_zero : G.eval θ = 0
  absVal_sub_lt : absVal (θ - θ₀) < absVal (G.derivative.eval θ₀)

example {A : Subalgebra k (HahnSeries ℝ κ)} {G : (HahnSeries ℝ κ)[X]} {θ₀ θ : HahnSeries ℝ κ}
    (h : IsHenselRoot A G θ₀ θ) : G.eval θ = 0 :=
  h.eval_eq_zero

/-- A polynomial over `k[ξ]` with its coefficients evaluated at the coordinates `ξ` of the chart `C`. -/
noncomputable def coordEval (C : Chart k κ) (G : (MvPolynomial C.Idx k)[X]) :
    (HahnSeries ℝ κ)[X] :=
  G.map (MvPolynomial.eval₂Hom (algebraMap k (HahnSeries ℝ κ)) C.coord)

example (C : Chart k κ) : coordEval C 1 = 1 :=
  Polynomial.map_one _

/-- A monic presentation of the ring of the chart `C` by `θ` and `G`: `G` is monic over `k[ξ]`, `G(θ) = 0` and `|G'(θ)| = 1` with the coefficients evaluated at the coordinates `ξ` of `C`, and the ring of `C` is the local ring of `k[θ, ξ]`. -/
structure IsMonicPresentation (C : Chart k κ) (θ : HahnSeries ℝ κ)
    (G : (MvPolynomial C.Idx k)[X]) : Prop where
  monic : G.Monic
  eval_eq_zero : (coordEval C G).eval θ = 0
  absVal_derivative : absVal ((coordEval C G).derivative.eval θ) = 1
  ring_eq : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))

example {C : Chart k κ} {θ : HahnSeries ℝ κ} {G : (MvPolynomial C.Idx k)[X]}
    (h : IsMonicPresentation C θ G) :
    C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) :=
  h.ring_eq

end Bridge

end Charts

end Singularity
