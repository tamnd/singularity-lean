/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Henselization
import Singularity.Charts.Proof.ThetaInterface

/-!
# The Jacobian bound for a pushed embedding: the statement

Row 4 of route R1 for Statement C pushes a field `K ⊆ Ω = HahnSeries ℝ κ` along a new parameter
`u`: it builds a `k`-embedding `Q : K(u) → Ω` with `Q u = u` that lowers the corank. Two
consumers read the logarithmic Jacobian of the pushed chart: the fullness of the image `Q(K(u))`
and the uniform nearness step. Both need the same lower bound, stated here as a named
proposition, `Charts.PushedJacobianBound`.

The push is not an isometry, so the bound cannot hold for every `Q`. The hypotheses record what
the proof of the bound reads about `Q`, and nothing more:

* `Q u = u`;
* `|Q n| = |n|` for each monomial `n` of the third chart `C₃` (applied to the normalizers of
  the coordinates of the first chart `C₁`);
* on the ring of `C₃`, `Q` is a convergent power series in a tuple `σ`, with coefficients in
  the closure of a field `F ⊇ K` over which `(u, σ)` is a Gauss tuple, with coefficients of
  absolute value at most `1` that tend to `0`, and with constant term
  `P₀ f` for a `k`-algebra map `P₀ : K → Ω` that is `θ`-near the inclusion for some `θ < 1`
  (`Charts.IsPushSeries`).

The series hypothesis implies that `Q` does not decrease absolute values on the ring of `C₃`,
since a value at a Gauss point is at least its constant term. That weaker property is not
enough for the bound and is not a hypothesis.

## Main definitions

* `Charts.IsPushSeries`: the series shape of `Q` on the ring of a chart.
* `Charts.PushedJacobianBound`: for every monomial chart `R₁` of `Q(K(u))` above `C₃`, the
  logarithmic Jacobian of the pushed chart of `C₁` (the images under `Q` of the coordinates of
  `C₁`, together with `u`) with respect to `R₁` has absolute value at least the chart constant
  `logJacInf K C₁`, lies in the ring of `R₁` and is a monomial of `R₁`.

This file only states the proposition. It is part of the row 4 port of route R1 for
Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The parameter `u` as an element of `K(u)`. -/
def adjoinParam (K : IntermediateField k (HahnSeries ℝ κ)) (u : HahnSeries ℝ κ) :
    adjoinTuple K ![u] :=
  ⟨u, IntermediateField.subset_adjoin k _ (Or.inr ⟨0, rfl⟩)⟩

/-- An element of `K` as an element of `K(u)`. -/
def toAdjoinParam (K : IntermediateField k (HahnSeries ℝ κ)) (u : HahnSeries ℝ κ) (f : K) :
    adjoinTuple K ![u] :=
  ⟨f, IntermediateField.subset_adjoin k _ (Or.inl f.2)⟩

/-- **The series shape of a pushed embedding.** On the elements of `K` in the ring of the chart
`C`, the embedding `Q : K(u) → Ω` is the sum of a power series `∑_n c_n σ^n`, `n ∈ ℕ^e`. Its
coefficients lie in the limit closure of a field `F ⊇ K`, have absolute value at most `1` and tend
to `0` (only finitely many have absolute value at least a given `ε > 0`). Its constant term is
`P₀ f`, and `(u, σ)` is a Gauss tuple over `F` with radius `r` for `u` and the common radius `t`
for `σ`. The `k`-algebra map `P₀ : K → Ω` is `θ`-near the inclusion of `K`, with `θ < 1`.
Convergence is in the absolute value of `Ω`, along the finite sets of exponents. -/
structure IsPushSeries (K F : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ)
    (u : HahnSeries ℝ κ) (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) {e : ℕ}
    (σ : Fin e → HahnSeries ℝ κ) (r t θ : ℝ≥0) (P₀ : K →ₐ[k] HahnSeries ℝ κ) : Prop where
  le : K ≤ F
  gauss : IsGaussTuple F (Fin.cons u σ) (Fin.cons r fun _ => t)
  r_pos : 0 < r
  t_pos : 0 < t
  θ_lt : θ < 1
  near : PointNear K θ K.val.toRingHom P₀.toRingHom
  series : ∀ f : K, (f : HahnSeries ℝ κ) ∈ C.ring → ∃ c : (Fin e → ℕ) → HahnSeries ℝ κ,
    (∀ n, c n ∈ limitClosure F) ∧ (∀ n, absVal (c n) ≤ 1) ∧
    (∀ ε : ℝ≥0, 0 < ε → {n | ε ≤ absVal (c n)}.Finite) ∧ c 0 = P₀ f ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
      absVal (Q (toAdjoinParam K u f) - ∑ n ∈ M', c n * ∏ i, σ i ^ n i) < ε

/-- **The Jacobian bound for a pushed embedding.** Let `K` have local monomialization, let `C₁` be a
monomial chart of `K` whose ring lies in that of `C₃`, with every monomial of `C₁` a monomial of
`C₃`, and let `Q : K(u) → Ω` fix `u`, keep the absolute values of the monomials of `C₃` and have the
series shape of `Charts.IsPushSeries` on the ring of `C₃`. Let `R₁` be a monomial chart of `Q(K(u))`
whose ring contains the image of the ring of `C₃`, with the images of the monomials of `C₃` and `u`
monomials of `R₁`, and with monomial denominators over the image of `A₁[u]`, where `A₁` is the
affine model of `C₁`. Let `Cu` be the pushed chart of `C₁`: its coordinates and normalizers are the
images under `Q` of those of `C₁`, together with `u`, indexed by `Option C₁.Idx` through `eP`. Then
the logarithmic Jacobian of `Cu` with respect to `R₁` has absolute value at least `logJacInf K C₁`,
lies in the ring of `R₁` and is a monomial of `R₁`. -/
def PushedJacobianBound (K F : IntermediateField k (HahnSeries ℝ κ)) (C₁ C₃ : Chart k κ)
    (u : HahnSeries ℝ κ) (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) : Prop :=
  HasLM K → IsMonomialChart K C₁ → (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring →
  (∀ f, IsMonomial C₁ f → IsMonomial C₃ f) →
  Q (adjoinParam K u) = u →
  (∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
    absVal (Q f) = absVal (f : HahnSeries ℝ κ)) →
  (∃ (e : ℕ) (σ : Fin e → HahnSeries ℝ κ) (r t θ : ℝ≥0) (P₀ : K →ₐ[k] HahnSeries ℝ κ),
    IsPushSeries K F C₃ u Q σ r t θ P₀) →
  ∀ R₁ : Chart k κ, IsMonomialChart Q.fieldRange R₁ →
  (∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
    Q f ∈ R₁.ring ∧ (IsMonomial C₃ f → IsMonomial R₁ (Q f))) →
  IsMonomial R₁ u →
  HasMonomialDenominators R₁
    (Q '' {f | (f : HahnSeries ℝ κ) ∈ C₁.model ⊔ Algebra.adjoin k {u}}) →
  ∀ (Cu : Chart k κ) (eP : Option C₁.Idx ≃ Cu.Idx),
  (∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.coord l →
    Cu.coord (eP (some l)) = Q f) →
  (∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.normalizer l →
    Cu.normalizer (eP (some l)) = Q f) →
  Cu.coord (eP none) = u → Cu.normalizer (eP none) = u →
  ∃ (e : Cu.Idx ≃ R₁.Idx) (M : Matrix Cu.Idx Cu.Idx Q.fieldRange),
    IsLogJacobianMatrix Q.fieldRange Cu R₁ e M ∧
    Bridge.logJacInf K C₁ ≤ absVal ((M.det : Q.fieldRange) : HahnSeries ℝ κ) ∧
    ((M.det : Q.fieldRange) : HahnSeries ℝ κ) ∈ R₁.ring ∧
    IsMonomial R₁ ((M.det : Q.fieldRange) : HahnSeries ℝ κ)

end Singularity.Charts
