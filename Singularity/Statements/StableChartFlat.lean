/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# Statement C♭: stable charts for flows with an integral model

This file states a weaker form `C♭` of Statement C (Volume 10, Section 21.1), next to `StableChartOver`, which is unchanged. The change is in one hypothesis and two conclusions.

* **Hypothesis (H5♭), in place of (H5).** A translation `α_l` need not be a coordinate translation of a regular local chart. It is any `k`-algebra map `K → K⟦X⟧` with constant coefficient the identity that has an *integral model* over the affine model `A` (`Charts.HasIntegralModel`): there is `d ≠ 0` in the local ring `R_A` of `A` such that `d^e coeff_e α(f) ∈ R_A` for every `f ∈ R_A` and every `e`. A flow of the chain of a link frame with the chain conditions is integral of some level `N` (`LinkFrame.IsScaledIntegral`), and this is (H5♭) with `d = a^N` for a generator `a` of the boundary.
* **Clause (3a)** keeps only `c_b ≤ cap(α_l)`, and drops `c_b < γ s` at the radii `s` where `α_l` is not norm-nonincreasing.
* **Clause (3c)** (visibility, the field `visible` of `Charts.Datum.Solution.IsSolution`) is dropped.

Clause (3b) is kept word for word, in both parts: `v^e coeff_e α'_l(f) ∈ R` for `f ∈ R`, and `v^e coeff_e α'_l(z_i)/z_i ∈ R` for the monomial coordinates `z_i`, with `v = u_{ℓ(l)}`. Clauses (1) and (2) are those of Statement C.

## Why the weaker form

Statement C in configuration form is false for general formal flows (#1435, comment 7602671171). On `K = k(x, y)` the flow `f ↦ f(x, y + Σ_i x^(-⌊p^i/(p+1)⌋) X^(p^i))` has no conclusion, and the clause that fails is (3c). That flow satisfies (H5♭) with `d = x`, and it is a flow of the chain of the frame `(𝔸², (x))` with the chain conditions, of level `1`. So Statement C cannot be applied to the flows of a link frame in general. `C♭` holds at this example: take a Gauss element `u` of radius `e^(-1)` over `K(a)` and the chart `k[x, y, u/x]` localized at `(x)`, with `c = e^(-1)`, which is below the cap. The flows of the chain that the book constructs (translations of cube coordinates, ball flows along a local `p`-basis, flows induced on closure frames) satisfy (H5♭) with `d = 1`.

## Main definitions

* `Charts.HasIntegralModel`: hypothesis (H5♭).
* `Charts.Datum.IsFlatDatum`: the hypotheses of `C♭` on a datum, which are (H1) to (H4), (H5♭) and (H6).
* `Charts.Datum.Solution.IsFlatSolution`: the conclusions of `C♭`, which are Statement C without (3c) and without the strict bound of (3a).
* `Charts.StableChartFlatWith`, `StableChartFlatOver`, `StableChartFlatPerfectInDim`: Statement `C♭`.

The main theorem still uses `StableChartOver`. The switch to `C♭` waits for the bridge from `C♭` to the consumers of `LinkInputsOver.charts`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

noncomputable section Flat

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Hypothesis (H5♭): the map `α : L → L⟦X⟧` has constant coefficient the identity and an integral model over the subalgebra `A`. There is a non-zero `d` in the local ring `R_A` of `A` such that `d^e coeff_e α(f) ∈ R_A` for every `f ∈ R_A` and every `e`. Equivalently, the rescaled map `f ↦ α(f)(dX)` sends `R_A` into `R_A⟦X⟧`. -/
def HasIntegralModel (L : IntermediateField k (HahnSeries ℝ κ)) (A : Subalgebra k (HahnSeries ℝ κ))
    (α : L →ₐ[k] PowerSeries L) : Prop :=
  (∀ f : L, PowerSeries.constantCoeff (α f) = f) ∧
    ∃ d ∈ localRing A, d ≠ 0 ∧ ∀ f ∈ localRing A, ∀ e : ℕ,
      d ^ e * seriesCoeff L α e f ∈ localRing A

namespace Datum

/-- The hypotheses of Statement `C♭` on a datum, in transcendence degree `n` and for the class `G` of allowed automorphisms of `Ω`. These are (H1) to (H4) and (H6) of Statement C (`Charts.Datum.IsDatum`), with (H5) replaced by (H5♭). Each `α_l` has an integral model over the affine model `A` (`Charts.HasIntegralModel`), and its cap lies in `(0, 1)`. The charts `σ_l` and the directions `dir l` of the datum are not used. -/
structure IsFlatDatum (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) (n : ℕ) (D : Datum k κ) :
    Prop where
  fg : D.K₀.FG
  trdeg_le : Algebra.trdeg k D.K₀ ≤ n
  lm : HasLMAtAllEmbeddings D.K₀
  algebraicIndependent : AlgebraicIndependent D.K₀ D.T
  full : IsFull D.field
  N_pos : 0 < D.N
  gauss : IsGaussTuple D.field D.a fun _ => 1
  flow : ∀ t, IsGenericFlow G D.field D.a (D.g t)
  groupLaw : ∀ t, HasGroupLaw D.field D.a (D.g t)
  torus : ∀ i, ∃ t, IsTorusFlow D.K₀ D.T i D.a (D.g t)
  integralModel : ∀ l, HasIntegralModel D.field D.A (D.α l)
  cap_pos : ∀ l, 0 < D.cap l
  cap_lt_one : ∀ l, D.cap l < 1
  one_lt_γ : 1 < D.γ
  model : IsAffineModelIn D.field D.A
  Ψ_mem : ∀ ψ ∈ D.Ψ, ψ ∈ D.field ∧ ψ ≠ 0

/-- The conclusions of Statement `C♭` for a candidate solution, for the class `G` of allowed automorphisms of `Ω`. These are the conclusions of Statement C (`Charts.Datum.Solution.IsSolution`) with two fields removed: `radius`, the bound `c_b < γ s` of (3a), and `visible`, clause (3c). Clause (3b), the fields `integral` and `integral_z`, is unchanged.

* `u` is a Gauss tuple over `K(a)` with radii `c ∈ (0, 1)^d`, and `C` is a monomial chart of `K(u)`.
* (1) `C` has monomial denominators over `A[u]`, and every `ψ ∈ Ψ` and every `u_b` is an adapted monomial of `C`.
* (2) `g'_t` is a generic flow over `(K(u), a)` that agrees with `g_t` on `K`, fixes every `u_b` and is stable at `C`. `θ_b` is a generic flow over `(K(u), a)`, a torus flow for `u_b` over `K`, and stable at `C`.
* (3) `α'_l` agrees with `α_l` on `K` and fixes `u`. With `b = ℓ(l)` and `v = u_b`: (a) `c_b ≤ cap(α_l)`; (b) `v^e coeff_e α'_l(f) ∈ R` for `f ∈ R`, and `v^e coeff_e α'_l(z_i) / z_i ∈ R`. -/
structure Solution.IsFlatSolution (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    {D : Datum k κ} (S : D.Solution) : Prop where
  radius_pos : ∀ b, 0 < S.c b
  radius_lt_one : ∀ b, S.c b < 1
  gauss : IsGaussTuple (adjoinTuple D.field D.a) S.u S.c
  chart : IsMonomialChart S.field S.C
  denominators : HasMonomialDenominators S.C
    (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u))
  adapted_Ψ : ∀ ψ ∈ D.Ψ, IsAdapted S.C ψ
  adapted_u : ∀ b, IsAdapted S.C (S.u b)
  flow : ∀ t, IsGenericFlow G S.field D.a (S.g' t)
  flow_eq : ∀ t, ∀ f ∈ D.field, S.g' t f = D.g t f
  flow_fix : ∀ t b, S.g' t (S.u b) = S.u b
  flow_stable : ∀ t, IsStableAt S.C D.a (S.g' t)
  torus : ∀ b, IsGenericFlow G S.field D.a (S.θ b)
  torus_isTorusFlow : ∀ b, IsTorusFlow D.field S.u b D.a (S.θ b)
  torus_stable : ∀ b, IsStableAt S.C D.a (S.θ b)
  extension : ∀ l, ∀ f ∈ D.field, ∀ e,
    seriesCoeff S.field (S.α' l) e f = seriesCoeff D.field (D.α l) e f
  extension_fix : ∀ l b,
    S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b))
  cap : ∀ l, S.c (S.ℓ l) ≤ D.cap l
  integral : ∀ l, ∀ f ∈ S.C.ring, ∀ e,
    S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f ∈ S.C.ring
  integral_z : ∀ l i e,
    S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i ∈ S.C.ring

/-- A solution of Statement C is a solution of Statement `C♭`: forget `radius` and `visible`. -/
theorem Solution.IsSolution.isFlatSolution {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {D : Datum k κ} {S : D.Solution} (h : S.IsSolution G) : S.IsFlatSolution G where
  radius_pos := h.radius_pos
  radius_lt_one := h.radius_lt_one
  gauss := h.gauss
  chart := h.chart
  denominators := h.denominators
  adapted_Ψ := h.adapted_Ψ
  adapted_u := h.adapted_u
  flow := h.flow
  flow_eq := h.flow_eq
  flow_fix := h.flow_fix
  flow_stable := h.flow_stable
  torus := h.torus
  torus_isTorusFlow := h.torus_isTorusFlow
  torus_stable := h.torus_stable
  extension := h.extension
  extension_fix := h.extension_fix
  cap := h.cap
  integral := h.integral
  integral_z := h.integral_z

end Datum

end Flat

variable (k : Type u) [Field k]

/-- Statement `C♭` over `k` in transcendence degree `n`, for the class `G` of generic flows. Let `κ ⊇ k` be algebraically closed, of transcendence degree over `k` larger than `ℵ₀` and than the cardinality of `k`. Then every datum in `HahnSeries ℝ κ` with the hypotheses of `C♭` (`Charts.Datum.IsFlatDatum`) has a solution of `C♭` (`Charts.Datum.Solution.IsFlatSolution`). -/
def StableChartFlatWith (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ D : Datum k κ, D.IsFlatDatum (G κ) n → ∃ S : D.Solution, S.IsFlatSolution (G κ)

end Charts

open Charts

/-- Statement `C♭` over the field `k`, for subfields `K₀` of transcendence degree at most `n`, with generic flows near the identity on `k`. It is Statement C (`StableChartOver`) with (H5♭) in place of (H5), with (3a) reduced to `c_b ≤ cap`, and without (3c). -/
def StableChartFlatOver (k : Type u) [Field k] (n : ℕ) : Prop :=
  StableChartFlatWith k n (nearIdentityFlows k)

/-- Statement `C♭` over every perfect field of characteristic `p`, in transcendence degree at most `n`, with generic flows that fix `k`. -/
def StableChartFlatPerfectInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], StableChartFlatWith k n (groundFixingFlows k)

end Singularity
