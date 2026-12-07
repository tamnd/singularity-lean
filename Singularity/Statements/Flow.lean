/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Singularity.Statements.FFinite
import Singularity.Statements.FunctionField

/-!
# Approximate additive flows

This file states Statement F of the proof: a valued function field whose derivations are all bounded, and which is not of Abhyankar type, carries an approximate additive flow. A flow is a ring map `θ : K → K⟦T⟧` with constant term the identity. Its coefficients `θ_m` behave like the divided powers `D^m / m!` of a derivation `D`, up to a contraction at a radius `Λ`.

## Main definitions

* `IsAbsolutePBasis p τ`: the finite family `τ` is a `p`-basis of `K`.
* `IsAbsolutelyThick v`: every additive derivation of `K` is bounded for `v`.
* `IsApproximateFlow v θ Λ`: `θ` is an approximate flow of radius `Λ`.
* `IsApproximateAdditiveFlow p v θ Λ`: in addition, the terms `|θ_m g| Λ^m` tend to `0`, and `θ` is polynomial on a `p`-basis of `K`.
* `ApproximateAdditiveFlowOver k n`, `ApproximateAdditiveFlowFFiniteInDim p n` and `ApproximateAdditiveFlowPerfectInDim p n`: Statement F.

## The choices

A rank one valuation is a valuation `v : K → ℝ≥0`, written multiplicatively, so `v g` is the absolute value `|g|`. The valuation ring `V` of `v` contains `k` exactly when there is a structure `Algebra k V` with `k → V → K` the map `k → K`. Then `v` is trivial on `k`, because `k` is a field.

The ground field `k` need not be perfect. So a flow is a ring map, not a `k`-algebra map: over an imperfect field a coefficient field of a completion need not contain `k`, and a flow must be able to move it. The derivations are the additive derivations of `K` (`Derivation ℤ K K`), and the flow is polynomial on a `p`-basis of `K`, not on a transcendence basis of `K` over `k`. Over a perfect field these are the derivations of `K` over `k` and the separating transcendence bases.

A `p`-basis of `K` is a finite family `τ` such that the monomials `τ^α` with exponents `0 ≤ α_i < p` form a basis of `K` over the subfield `K^p` of `p`-th powers. A finitely generated field over an F-finite field has a finite `p`-basis.

The rational rank of `v` is the dimension over `ℚ` of `ℚ ⊗ Γ` for the value group `Γ`, and `s(v)` is the transcendence degree of the residue field over `k`, as in `Singularity.IsAbhyankarValuation`. The hypothesis `rr(v) + s(v) < trdeg_k K` says that `v` is not an Abhyankar valuation.
-/

open PowerSeries NNReal TensorProduct Filter Topology

universe u

namespace Singularity

section Flow

variable {K : Type*} [Field K]

/-- The finite family `τ` is a `p`-basis of `K`: the monomials `∏ τ_i ^ α_i` with `0 ≤ α_i < p` form a basis of `K` over its subfield of `p`-th powers. -/
def IsAbsolutePBasis (p : ℕ) [ExpChar K p] {ι : Type*} [Fintype ι] (τ : ι → K) : Prop :=
  LinearIndependent (frobenius K p).fieldRange (fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ)) ∧
    Submodule.span (frobenius K p).fieldRange
      (Set.range fun α : ι → Fin p => ∏ i, τ i ^ (α i : ℕ)) = ⊤

/-- The rank one valuation `v` of `K` is absolutely thick: every additive derivation `D` of `K` is bounded, `|D g| ≤ C |g|` for some constant `C` and all `g`. -/
def IsAbsolutelyThick (v : Valuation K ℝ≥0) : Prop :=
  ∀ D : Derivation ℤ K K, ∃ C : ℝ≥0, ∀ g : K, v (D g) ≤ C * v g

/-- The ring map `θ : K → K⟦T⟧`, `θ g = ∑ θ_m(g) T^m`, is an approximate flow of radius `Λ` for the valuation `v`.

* `θ_0` is the identity.
* `|θ_m g| Λ^m < |g|` for `g ≠ 0` and `m > 0`.
* There is `c₀ < 1` with `|θ_m θ_l g - binom(m + l, l) θ_{m+l} g| Λ^{m+l} ≤ c₀ |g|` for all `g`, `l` and `m`.
* `Λ` is the largest radius with the first property: for each `Λ₁ > Λ` there are `g ≠ 0` and `m > 0` with `|g| ≤ |θ_m g| Λ₁^m`. -/
structure IsApproximateFlow (v : Valuation K ℝ≥0) (θ : K →+* K⟦X⟧) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  constantCoeff_eq : ∀ g : K, constantCoeff (θ g) = g
  lt : ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g
  almostAdditive : ∃ c₀ : ℝ≥0, c₀ < 1 ∧ ∀ (g : K) (l m : ℕ),
    v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) *
      Λ ^ (m + l) ≤ c₀ * v g
  sharp : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g : K, g ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ v g ≤ v (coeff m (θ g)) * Λ₁ ^ m

/-- The approximate flow `θ` of radius `Λ` is additive: for each `g` the terms `|θ_m g| Λ^m` tend to `0`, and `θ` sends each member of some `p`-basis of `K` to a polynomial. -/
structure IsApproximateAdditiveFlow (p : ℕ) [ExpChar K p] (v : Valuation K ℝ≥0)
    (θ : K →+* K⟦X⟧) (Λ : ℝ≥0) : Prop extends IsApproximateFlow v θ Λ where
  tendsto : ∀ g : K, Tendsto (fun m : ℕ => v (coeff m (θ g)) * Λ ^ m) atTop (𝓝 0)
  polynomial : ∃ (d : ℕ) (τ : Fin d → K), IsAbsolutePBasis p τ ∧
    ∀ i, ∃ P : Polynomial K, θ (τ i) = (P : K⟦X⟧)

end Flow

/-- Statement F over the field `k` of characteristic `p`, for function fields of transcendence degree at most `n`.

Let `K` be a function field over `k` with `trdeg_k K ≤ n`, and `v` a non-trivial rank one valuation of `K` whose valuation ring contains `k`. Assume that `v` is absolutely thick, and that `rr(v) + s(v) < trdeg_k K`. Then `K` carries an approximate additive flow for `v`. -/
def ApproximateAdditiveFlowOver (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K ≤ n →
    ∀ (v : Valuation K ℝ≥0), v.IsNontrivial →
      ∀ [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K],
        IsAbsolutelyThick v →
        Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
            Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring) < Algebra.trdeg k K →
          ∃ (θ : K →+* K⟦X⟧) (Λ : ℝ≥0), IsApproximateAdditiveFlow p v θ Λ

/-- Statement F over every F-finite field of characteristic `p`, for function fields of transcendence degree at most `n`. -/
def ApproximateAdditiveFlowFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → ApproximateAdditiveFlowOver p k n

/-- Statement F over every perfect field of characteristic `p`, for function fields of transcendence degree at most `n`. -/
def ApproximateAdditiveFlowPerfectInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], ApproximateAdditiveFlowOver p k n

/-- Statement F over F-finite fields gives Statement F over perfect fields. -/
theorem ApproximateAdditiveFlowFFiniteInDim.perfect {p n : ℕ} [Fact p.Prime]
    (h : ApproximateAdditiveFlowFFiniteInDim.{u} p n) :
    ApproximateAdditiveFlowPerfectInDim.{u} p n :=
  fun k _ _ _ => h k (isFFiniteField_of_perfectRing k p)

end Singularity
