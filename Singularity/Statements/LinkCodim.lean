/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Singularity.Statements.Codim

/-!
# The codimension of a link frame at a point of its link

This file states the codimension of a link frame at a point `w` of its link, measured at the Gauss point over `w` of the expansion along the torus and the chain. It is the induction invariant of the restated Statement P (`FramePatchingCodimOver` in `Singularity/Statements/FramePatchingCodim.lean`).

## Main definitions

* `LinkFrame.iterCoeff θ α f`: the coefficient of index `α` of the expansion of `f` along the flows `θ_0, ..., θ_{r-1}`.
* `LinkFrame.IsTorusExpansion A τ`: `τ` is the expansion along the torus, `τ(f) = f ∏ (1 + X_i)^(ℓ_i)` for `f ∈ K_ℓ`.
* `LinkFrame.expansion A τ f`: the expansion of `f` along the torus and the chain, a power series in `rank + chainLength` variables.
* `LinkFrame.GaussLE A w F c`: the Gauss norm of the expansion `F` at `w`, with the radii of the chain as weights, is at most `c`.
* `LinkFrame.IsGaussOne A w F`: that Gauss norm is `1`.
* `LinkFrame.LeadingCoeffsIndep A w F G`: the leading coefficients of the quotients `F_i / G_i` at the Gauss point over `w` are algebraically independent.
* `LinkFrame.CodimLEAt A w m`: the codimension of `A` at the point `w` of the link is at most `m`.
* `LinkFrame.CodimLE A m`: the codimension of `A` at every point of the link is at most `m`.

## The choices

The codimension `m(A)` of Definition 11.1.10 is one number for the whole frame, a supremum over the scheme points of the boundary. The induction of Theorem 11.2.4 needs a codimension that drops where control fails, on a region of the link (see the route change on issue #1432). So the codimension is measured at points of the link.

Let `w` be a point of the link and `Θ(f)` the expansion of `f ∈ K` along the torus and the chain: the torus expansion `τ`, applied last, after the flows `θ_0, ..., θ_{r-1}` of the chain, `θ_0` outermost. The Gauss point over `w` is the seminorm `f ↦ sup_α |Θ_α(f)|_w Λ^α`, where `Λ^α = ∏ Λ_i^(α_i)` weights the chain variables by the radii and the torus variables by `1`. The codimension of `A` at `w` is at most `m` when there are `ρ` pairs `(n_i, d_i)` of boundary monomials at the centre of `w`, with `trdeg_k K ≤ ρ + m`, such that after scaling `Θ(n_i)` and `Θ(d_i)` to Gauss norm `1` the leading coefficients of the quotients `Θ(n_i) / Θ(d_i)` are algebraically independent over the residue field of `w`. The last condition is stated without residue fields: every homogeneous form `∑ q_α ∏ F_i^(α_i) G_i^(D - α_i)` with coefficients of norm at most `1`, one of them of norm `1`, has Gauss norm `1`.

A boundary monomial at a point `z` is an element of the local ring at `z` that is a unit off the boundary, an element of `LinkFrame.boundaryUnits A z`. Norms of rational functions at `w` are compared through `BethPoint.NormLE`, as in the stability condition of `LinkFrame`.

The torus expansion is not part of the data of a link frame, whose torus is given by the weight decomposition of `K`. It is unique when it exists, since `K` is the field of fractions of the graded ring of a torus stable affine open set. `CodimLEAt` asks for one. With `ρ = 0` the condition says `trdeg_k K ≤ m`, so a frame with a torus expansion has codimension at most `trdeg_k K = n(A) + j(A)` at every point; for a trivial frame the torus expansion is the constant map.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

/-- The coefficient of index `α` of the expansion of `f` along the flows `θ_0, ..., θ_{r-1}`, with `θ_0` applied last: `θ_{0, α_0}(θ_{1, α_1}(⋯ θ_{r-1, α_{r-1}}(f)))`. -/
noncomputable def iterCoeff {K : Type*} [CommRing K] :
    {r : ℕ} → (Fin r → (K →+* PowerSeries K)) → (Fin r → ℕ) → K → K
  | 0, _, _, f => f
  | _ + 1, θ, α, f => PowerSeries.coeff (α 0) (θ 0 (iterCoeff (Fin.tail θ) (Fin.tail α) f))

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The ring map `τ` is the expansion along the torus: `τ(f) = f ∏ (1 + X_i)^(ℓ_i)` for every `f ∈ K_ℓ`, stated without negative powers as `τ(f) ∏ (1 + X_i)^(ℓ_i⁻) = f ∏ (1 + X_i)^(ℓ_i⁺)`. -/
def IsTorusExpansion (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField) :
    Prop :=
  ∀ ℓ f, f ∈ A.weight ℓ →
    τ f * ∏ i, (1 + MvPowerSeries.X i) ^ (-ℓ i).toNat =
      MvPowerSeries.C f * ∏ i, (1 + MvPowerSeries.X i) ^ (ℓ i).toNat

/-- The expansion `Θ(f)` of `f` along the torus and the chain, for the torus expansion `τ`: the coefficient at `(β, α)` is the coefficient `β` of `τ` applied to the coefficient `α` of the expansion along the chain (`iterCoeff`). -/
noncomputable def expansion
    (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField)
    (f : A.X.functionField) :
    MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField :=
  fun d => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ (iterCoeff A.flow (Finsupp.sumFinsuppEquivProdFinsupp d).2 f))

/-- The Gauss norm of `F` at `w`, with weight `Λ_i` on the chain variable `i` and weight `1` on the torus variables, is at most `c`: `|F_d|_w Λ^(d) ≤ c` for every index `d`. -/
def GaussLE (w : A.Link) (F : MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField)
    (c : ℝ) : Prop :=
  ∀ d, w.NormLE (MvPowerSeries.coeff d F)
    (c / ∏ i, A.radius i ^ (Finsupp.sumFinsuppEquivProdFinsupp d).2 i)

/-- The Gauss norm of `F` at `w` (`GaussLE`) is `1`: it is at most `1` and not at most any `c < 1`. -/
def IsGaussOne (w : A.Link)
    (F : MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField) : Prop :=
  A.GaussLE w F 1 ∧ ∀ c < 1, ¬ A.GaussLE w F c

/-- The leading coefficients of the quotients `F_i / G_i` at the Gauss point over `w` are algebraically independent: for every `D` and every polynomial `q` over the local ring at the centre of `w` with a coefficient of norm `1` and degree at most `D` in each variable, the form `∑_α q_α ∏_i F_i^(α_i) G_i^(D - α_i)` has Gauss norm `1`. -/
def LeadingCoeffsIndep (w : A.Link) {ρ : ℕ}
    (F G : Fin ρ → MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField) : Prop :=
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) (A.X.presheaf.stalk w.centre)),
    (∃ α, w.seminorm (q.coeff α) = 1) → (∀ i, q.degreeOf i ≤ D) →
    A.IsGaussOne w (∑ α ∈ q.support,
      MvPowerSeries.C (algebraMap _ A.X.functionField (q.coeff α)) *
        ∏ i, F i ^ α i * G i ^ (D - α i))

/-- The germ `a` at `z` is a boundary monomial: it is a unit off the boundary near `z`, an element of `boundaryUnits A z`. -/
def IsBoundaryMonomialAt (z : A.X) (a : A.X.presheaf.stalk z) : Prop :=
  ∃ u : A.X.functionFieldˣ, u ∈ A.boundaryUnits z ∧ (u : A.X.functionField) = algebraMap _ _ a

/-- The codimension of the frame `A` at the point `w` of its link is at most `m`. There are a torus expansion `τ`, boundary monomials `n_i` and `d_i` at the centre of `w` for `i < ρ` with `trdeg_k K ≤ ρ + m`, and scalars `a_i` and `b_i` such that `a_i⁻¹ Θ(n_i)` and `b_i⁻¹ Θ(d_i)` have Gauss norm `1` and the leading coefficients of their quotients are algebraically independent (`LeadingCoeffsIndep`). -/
def CodimLEAt (w : A.Link) (m : ℕ) : Prop :=
  ∃ τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField, A.IsTorusExpansion τ ∧
    ∃ (ρ : ℕ) (num den : Fin ρ → A.X.presheaf.stalk w.centre) (a b : Fin ρ → A.X.functionField),
      (letI := A.algebraFunctionField; (Algebra.trdeg k A.X.functionField).toNat) ≤ ρ + m ∧
      (∀ i, A.IsBoundaryMonomialAt w.centre (num i) ∧ A.IsBoundaryMonomialAt w.centre (den i)) ∧
      (∀ i, A.IsGaussOne w (MvPowerSeries.C (a i)⁻¹ * A.expansion τ (algebraMap _ _ (num i))) ∧
        A.IsGaussOne w (MvPowerSeries.C (b i)⁻¹ * A.expansion τ (algebraMap _ _ (den i)))) ∧
      A.LeadingCoeffsIndep w
        (fun i => MvPowerSeries.C (a i)⁻¹ * A.expansion τ (algebraMap _ _ (num i)))
        (fun i => MvPowerSeries.C (b i)⁻¹ * A.expansion τ (algebraMap _ _ (den i)))

/-- The codimension of the frame `A` is at most `m` at every point of its link (`CodimLEAt`). -/
def CodimLE (m : ℕ) : Prop :=
  ∀ w : A.Link, A.CodimLEAt w m

end LinkFrame

end Singularity
