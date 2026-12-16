/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Flows.Proof.Model.Defs

/-!
# The steps of the initial model

Item F19 of the plan for Statement F (issue #1434) proves `Singularity.Model.InitialModel k p` of
`Proof/Descent.lean` over a perfect field `k`. This file states the steps of the proof as
propositions, so that they can be proved separately.

The level `n` model expands the whole field `K` (`M = K`, `a = 0`), so it amounts to virtual
coordinates `Φ : K → P[[X_0, ..., X_{n-1}]]` over an isometric embedding `η : K → P` into a large
valued field. They are built from Taylor charts. For `c > 1` a `c`-chart is the rescaled Taylor
map `Θ` of a `p`-basis `τ` of `K` that is orthogonal up to `c`: `Θ(τ_i) = η(τ_i) (1 + X_i)`, and
the coefficient of `X^u` in `Θ(h)` has absolute value at most `c^|u| |h|`. Two charts differ by
a substitution, and the substitutions between `c`-charts are `c`-automorphisms: tuples of series
without constant terms, with the coefficient of `X^u` bounded by `c^|u|`, and with an inverse of
the same kind. The virtual coordinates are `Φ = Θ₀(G)` for one chart `Θ₀` and a substitution `G`
that differs from the transition to a `c`-chart by a `c`-automorphism for every `c > 1`. The
existence of `G` is a statement about series over a spherically complete field.

1. `Singularity.Model.ExistsInitialStateFrame k p`. A state frame `t`, `s` with
   `s ≤ rr(v) + trdeg(κ_v)`.
2. `Singularity.Model.ExistsTaylorCharts k p`. For every state frame, every isometric embedding
   into a valued field and every `c > 1` there is a `c`-chart (`Singularity.Model.IsTaylorChart`).
3. `Singularity.Model.VirtualCoordinatesOfCharts k p`. A `k`-algebra map `Φ` that is `Θ(U)` for a
   `c`-chart `Θ` and a `c`-automorphism `U`, for every `c > 1`, is a system of virtual
   coordinates.
4. `Singularity.Model.ExistsLimitLinearPart`. Over a spherically complete field onto all values,
   a family of invertible matrices `A_c`, `1 < c ≤ c₀`, with `A_{c'} = A_c M` for a matrix `M`
   that is unitary up to `c` whenever `c' ≤ c`, has a limit `B = A_c M_c` with `M_c` unitary up
   to `c` for every `c`.
5. `Singularity.Model.ExistsLimitSubstitution`. The same for substitutions, with a loss: a family
   `D_c` with `D_{c'} = D_c(T)` for a `c`-automorphism `T` has a limit `G` such that for every `c`
   there are `1 < c' ≤ c` and a `c`-automorphism `U` with `G = D_{c'}(U)`. The bound is lossy since
   `c`-automorphisms are not closed under composition, so `G` is compared with some `D_{c'}`
   instead of with `D_c` itself.

The assembly takes a large field from item F12, the transitions `D_c` from a `c₀`-chart to the
`c`-charts, the limit `G` of step 5 and `Φ = Θ₀(G)`, and checks step 3.

## Main definitions

* `Singularity.Model.IsWeightBounded w c G`: a tuple of series without constant terms whose
  coefficient of `X^u` is bounded by `c^|u|`.
* `Singularity.Model.IsAlmostAutomorphism w c U`: a `c`-automorphism.
* `Singularity.Model.IsAlmostUnitary w c M`: a matrix unitary up to `c`.
* `Singularity.Model.IsTaylorChart w η c τ Θ`: a `c`-chart.
* `Singularity.Model.ExistsInitialStateFrame k p`, `Singularity.Model.ExistsTaylorCharts k p`,
  `Singularity.Model.VirtualCoordinatesOfCharts k p`, `Singularity.Model.ExistsLimitLinearPart`
  and `Singularity.Model.ExistsLimitSubstitution`: the steps.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal TensorProduct

universe u

noncomputable section

namespace Singularity

namespace Model

section Defs

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P]
  (w : Valuation P ℝ≥0) {n : ℕ}

/-- The tuple `G` of series in `n` variables is bounded with weight `c`: each `G_i` has constant
term `0`, and its coefficient of `X^u` has absolute value at most `c^|u|`. -/
def IsWeightBounded (c : ℝ≥0) (G : Fin n → MvPowerSeries (Fin n) P) : Prop :=
  (∀ i, constantCoeff (G i) = 0) ∧ ∀ i u, w (coeff u (G i)) ≤ c ^ u.degree

/-- The substitution `U` is a `c`-automorphism: `U` and an inverse substitution `V` are bounded
with weight `c`. -/
def IsAlmostAutomorphism (c : ℝ≥0) (U : Fin n → MvPowerSeries (Fin n) P) : Prop :=
  IsWeightBounded w c U ∧ ∃ V : Fin n → MvPowerSeries (Fin n) P, IsWeightBounded w c V ∧
    (∀ i, subst U (V i) = X i) ∧ ∀ i, subst V (U i) = X i

/-- The matrix `M` is unitary up to `c`: `M` and an inverse have entries of absolute value at
most `c`. -/
def IsAlmostUnitary (c : ℝ≥0) (M : Matrix (Fin n) (Fin n) P) : Prop :=
  (∀ i j, w (M i j) ≤ c) ∧ ∃ N : Matrix (Fin n) (Fin n) P, M * N = 1 ∧ N * M = 1 ∧
    ∀ i j, w (N i j) ≤ c

/-- The `k`-algebra map `Θ : F → P[[X_0, ..., X_{n-1}]]` is a `c`-chart over `η : F → P` at the
family `τ`.

* The `τ_i` are nonzero and `Θ(τ_i) = η(τ_i) (1 + X_i)`.
* The constant term of `Θ(h)` is `η(h)`, and its coefficient of `X^u` has absolute value at most
  `c^|u| |η(h)|`.
* Every `k`-algebra map `Ψ` with constant terms `η` is `Θ` followed by the substitution
  `X_i ↦ Ψ(τ_i) / η(τ_i) - 1`. -/
structure IsTaylorChart (η : F →ₐ[k] P) (c : ℝ≥0) (τ : Fin n → F)
    (Θ : F →ₐ[k] MvPowerSeries (Fin n) P) : Prop where
  ne_zero : ∀ i, τ i ≠ 0
  constantCoeff_eq : ∀ h, constantCoeff (Θ h) = η h
  valuation_coeff_le : ∀ h u, w (coeff u (Θ h)) ≤ c ^ u.degree * w (η h)
  apply_eq : ∀ i, Θ (τ i) = C (η (τ i)) * (1 + X i)
  eq_subst : ∀ Ψ : F →ₐ[k] MvPowerSeries (Fin n) P, (∀ h, constantCoeff (Ψ h) = η h) →
    ∀ h, Ψ h = subst (fun i => C (η (τ i))⁻¹ * Ψ (τ i) - 1) (Θ h)

end Defs

section Props

variable (k : Type u) [Field k] (p : ℕ)

/-- **Step 1: the state frame.** Under the hypotheses of `Singularity.Model.InitialModel`, `p`
prime and `k` perfect among them, there is a state frame `t`, `s` with
`s ≤ rr(v) + trdeg_k(κ_v)`. -/
def ExistsInitialStateFrame : Prop :=
  ∀ [Fact p.Prime] [CharP k p] [PerfectRing k p] (K : Type u) [Field K] [CharP K p] [Algebra k K]
    (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K],
    IsFunctionField k K → v.IsNontrivial → (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) →
    IsThick k v →
    ∃ (n : ℕ) (t : Fin n → K) (s : ℕ), StateFrame k p v t s ∧
      (s : Cardinal) ≤ Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
        Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring)

/-- **Step 2: Taylor charts.** Let `p` be a prime and `k` a perfect field of characteristic `p`.
For a state frame `t : Fin n → K`, an isometric embedding `η : K → P` into a valued field and
`c > 1`, there is a `c`-chart `Θ : K → P[[X_0, ..., X_{n-1}]]` over `η`. -/
def ExistsTaylorCharts : Prop :=
  ∀ [Fact p.Prime] [CharP k p] [PerfectRing k p] (K : Type u) [Field K] [CharP K p] [Algebra k K]
    (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K) (s : ℕ), StateFrame k p v t s →
    ∀ (P : Type u) [Field P] [Algebra k P] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ c : ℝ≥0, 1 < c →
        ∃ (τ : Fin n → K) (Θ : K →ₐ[k] MvPowerSeries (Fin n) P), IsTaylorChart w η c τ Θ

/-- **Step 3: virtual coordinates from charts.** A `k`-algebra map `Φ : F → P[[X_0, ..., X_{n-1}]]`
such that for every `c > 1` there are a `c`-chart `Θ` and a `c`-automorphism `U` with
`Φ(h) = Θ(h)(U)` for every `h` is a system of virtual coordinates over `η`. -/
def VirtualCoordinatesOfCharts : Prop :=
  ∀ (F P : Type u) [Field F] [Field P] [Algebra k F] [Algebra k P] (w : Valuation P ℝ≥0)
    (η : F →ₐ[k] P) {n : ℕ} (Φ : F →ₐ[k] MvPowerSeries (Fin n) P),
    (∀ c : ℝ≥0, 1 < c → ∃ (τ : Fin n → F) (Θ : F →ₐ[k] MvPowerSeries (Fin n) P)
      (U : Fin n → MvPowerSeries (Fin n) P), IsTaylorChart w η c τ Θ ∧
        IsAlmostAutomorphism w c U ∧ ∀ h, Φ h = subst U (Θ h)) →
    IsVirtualCoordinates p w η Φ

/-- **Step 4: the limit of the linear parts.** Let `(P, w)` be spherically complete with `w` onto
`ℝ≥0`, `c₀ > 1`, and `A_c` matrices with `A_{c₀} = 1` and `A_{c'} = A_c M` for a matrix `M` unitary
up to `c` whenever `1 < c' ≤ c ≤ c₀`. Then there is a matrix `B` with `B = A_c M_c` for a matrix
`M_c` unitary up to `c`, for every `1 < c ≤ c₀`. -/
def ExistsLimitLinearPart : Prop :=
  ∀ (P : Type u) [Field P] (w : Valuation P ℝ≥0), IsSphericallyComplete w →
    Function.Surjective w → ∀ (n : ℕ) (c₀ : ℝ≥0), 1 < c₀ →
    ∀ A : ℝ≥0 → Matrix (Fin n) (Fin n) P, A c₀ = 1 →
      (∀ c c' : ℝ≥0, 1 < c' → c' ≤ c → c ≤ c₀ →
        ∃ M, IsAlmostUnitary w c M ∧ A c' = A c * M) →
      ∃ B : Matrix (Fin n) (Fin n) P, ∀ c : ℝ≥0, 1 < c → c ≤ c₀ →
        ∃ M, IsAlmostUnitary w c M ∧ B = A c * M

/-- **Step 5: the limit substitution.** Let `(P, w)` be spherically complete with `w` onto `ℝ≥0`,
`c₀ > 1`, and `D_c` tuples of series in `n` variables with `D_{c₀} = X` and `D_{c'} = D_c(T)` for a
`c`-automorphism `T` whenever `1 < c' ≤ c ≤ c₀`. Then there is a tuple `G` such that for every
`1 < c ≤ c₀` there are `1 < c' ≤ c` and a `c`-automorphism `U` with `G = D_{c'}(U)`. The bound is
lossy: the composite of two `c`-automorphisms is only a `c²`-automorphism, so `G` need not be
`D_c(U)` for a `c`-automorphism `U`, and the statement allows a smaller `c'`. -/
def ExistsLimitSubstitution : Prop :=
  ∀ (P : Type u) [Field P] (w : Valuation P ℝ≥0), IsSphericallyComplete w →
    Function.Surjective w → ∀ (n : ℕ) (c₀ : ℝ≥0), 1 < c₀ →
    ∀ D : ℝ≥0 → Fin n → MvPowerSeries (Fin n) P, D c₀ = X →
      (∀ c c' : ℝ≥0, 1 < c' → c' ≤ c → c ≤ c₀ →
        ∃ T, IsAlmostAutomorphism w c T ∧ ∀ i, D c' i = subst T (D c i)) →
      ∃ G : Fin n → MvPowerSeries (Fin n) P, ∀ c : ℝ≥0, 1 < c → c ≤ c₀ →
        ∃ c' : ℝ≥0, 1 < c' ∧ c' ≤ c ∧
          ∃ U, IsAlmostAutomorphism w c U ∧ ∀ i, G i = subst U (D c' i)

end Props

end Model

end Singularity
