/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Singularity.Statements.Codim

/-!
# The codimension of a link frame at a point of its link

This file states the codimension of a link frame at a point `w` of its link, measured by witnesses at the centre of `w`: boundary monomials times germs whose scaled expansions along the torus and the chain have residually independent quotients. It is the induction invariant of the restated Statement P (`FramePatchingCodimOver` in `Singularity/Statements/FramePatchingCodim.lean`). The file also defines the expansion of a germ along the torus and the chain and its Gauss norm at a point of the link, the tools with which the proofs compare norms along the chain.

## Main definitions

* `LinkFrame.iterCoeff θ α f`: the coefficient of index `α` of the expansion of `f` along the flows `θ_0, ..., θ_{r-1}`.
* `LinkFrame.IsTorusExpansion A τ`: `τ` is the expansion along the torus, `τ(f) = f ∏ (1 + X_i)^(ℓ_i)` for `f ∈ K_ℓ`.
* `LinkFrame.expansion A τ f`: the expansion of `f` along the torus and the chain, a power series in `rank + chainLength` variables.
* `LinkFrame.GaussLE A w F c`: the Gauss norm of the expansion `F` at `w`, with the radii of the chain as weights, is at most `c`.
* `LinkFrame.IsGaussOne A w F`: that Gauss norm is `1`.
* `LinkFrame.LeadingCoeffsIndep A w F G`: the leading coefficients of the quotients `F_i / G_i` at the Gauss point over `w` are algebraically independent.
* `LinkFrame.IsLocalInvariantIdeal A θ z I`: the ideal `I` of `𝒪_{X,z}` is a local invariant ideal for the flows `θ`.
* `LinkFrame.localHullIdeal A θ z`: the local hull ideal `P_z`, the largest local invariant ideal at `z`.
* `LinkFrame.orbitDimLoc A θ z`: the local orbit dimension `dim 𝒪_{X,z} / P_z`.
* `LinkFrame.orbitRankLoc A θ z`: the local orbit rank `dim {z}‾ + dim 𝒪_{X,z} / P_z + b(z)`.
* `LinkFrame.codimLoc A z`: the local codimension `max(0, trdeg_k K - ω_loc(z))` for the chain of `A`.
* `LinkFrame.level A i`: the level `N_i = ⌈-log Λ_i⌉` of the flow `θ_i` of the chain.
* `LinkFrame.scaledExpansion A τ a f`: the expansion of `f` with the chain variable `i` weighted by `a^(N_i)`.
* `LinkFrame.normalizedExpansion A τ a n u`: the scaled expansion of `n u`, divided by `n`.
* `LinkFrame.IsUnitSeriesAt A z F`: every coefficient of `F` lies in `𝒪_{X,z}` and some coefficient is a unit of `𝒪_{X,z}`.
* `LinkFrame.ResidueIndep A z F G`: the reductions modulo the maximal ideal of `𝒪_{X,z}` of the quotients `F_i / G_i` are algebraically independent over the residue field.
* `LinkFrame.CodimLEAt A w m`: the codimension of `A` at the centre of the point `w` of the link is at most `m`.
* `LinkFrame.CodimLE A m`: the codimension of `A` at every point of the link is at most `m`.

## The choices

The codimension `m(A)` of Definition 11.1.10 is one number for the whole frame, a supremum over the scheme points of the boundary. The induction of Theorem 11.2.4 needs a codimension that drops where control fails, on a region of the link (see the route change on issue #1432), and that does not grow on a blowup frame. So the codimension is measured at points of the link by witnesses at the centre `z` of `w`. `CodimLEAt A w m` says that there are `ρ` with `trdeg_k K ≤ ρ + m` and pairs `n_i u_i`, `n'_i u'_i`, with `n_i`, `n'_i` boundary monomials at `z` and `u_i`, `u'_i` germs at `z`, such that the normalized scaled expansions `n_i⁻¹ Θ♮(n_i u_i)` and `n'_i⁻¹ Θ♮(n'_i u'_i)` have all coefficients in `𝒪_{X,z}`, one of them a unit, and the reductions of their quotients are algebraically independent over the residue field of `z`. With `ρ = 0`, every frame has codimension at most `trdeg_k K = n(A) + j(A)` at every point of its link.

The expansion is scaled: the chain variable `i` is weighted by `a^(N_i)`, where `a` generates `π` at `z` and `Λ_i = e^(-N_i)` (`LinkFrame.level`), and the torus variables are not weighted. Since `|π|_w = e^(-1)` on the link, this is the expansion whose Gauss weight is `1`. Without the scaling, a flow of positive level gives series that are not integral at `z`, and the codimension would not drop along a fast flow of the chain. Two generators of `π` at `z` differ by a unit, so the conditions do not depend on `a`. Algebraic independence is stated without residue fields: every form `∑ q_α ∏ F_i^(α_i) G_i^(D - α_i)` with coefficients in `𝒪_{X,z}`, one of them a unit, has a coefficient that is a unit.

The codimension `cod_c(z)` of Definition 11.1.10 (`LinkFrame.codim`) and the local codimension `codLoc(z)` (`LinkFrame.codimLoc`) are at most this one. Neither of them can serve as the invariant, because both can grow on a blowup frame: on the cone over a smooth cubic, times a line, with the boundary cut by the lines through three collinear flexes, `cod_c = codLoc = 0` at a point of the vertex line, and both are `2` at a point of the exceptional divisor of the blowup of the vertex line away from the strict transforms of the three lines.

The local codimension `codLoc(z) = max(0, trdeg_k K - ω_loc(z))` (`LinkFrame.codimLoc`) replaces the hull `Y_z` of Definition 11.1.10, a closed subset of all of `X`, by the hull of the germ of `X` at `z`: the largest ideal `P_z` of `𝒪_{X,z}` that lies in the maximal ideal, is generated by elements whose images in `K` are homogeneous, and is stable under the coefficients `θ_{i,m}` of the flows for `m ≥ 1` (`LinkFrame.localHullIdeal`). It depends only on the germ of the frame at `z`. The orbit dimension, orbit rank and codimension of Definition 11.1.10 (`LinkFrame.orbitDim`, `LinkFrame.orbitRank`, `LinkFrame.codim`) and the invariant `m(A)` keep their meaning.

Gradedness of a local invariant ideal is "generated by elements with homogeneous images", not the additive condition of `LinkFrame.IsInvariant`: a germ `a / s` of a graded ideal with `s` not homogeneous need not be a sum of homogeneous elements of the ideal, but it lies in the ideal they generate. The coefficient maps `θ_{i,m}` are additive, so a sum of local invariant ideals is one, and the supremum `P_z` of all of them is one too.

Let `w` be a point of the link and `Θ(f)` the expansion of `f ∈ K` along the torus and the chain: the torus expansion `τ`, applied last, after the flows `θ_0, ..., θ_{r-1}` of the chain, `θ_0` outermost. The Gauss point over `w` is the seminorm `f ↦ sup_α |Θ_α(f)|_w Λ^α`, where `Λ^α = ∏ Λ_i^(α_i)` weights the chain variables by the radii and the torus variables by `1`. Algebraic independence of leading coefficients at the Gauss point is stated without residue fields: every homogeneous form `∑ q_α ∏ F_i^(α_i) G_i^(D - α_i)` with coefficients of norm at most `1`, one of them of norm `1`, has Gauss norm `1`. Norms of rational functions at `w` are compared through `BethPoint.NormLE`, as in the stability condition of `LinkFrame`.

A boundary monomial at a point `z` is an element of the local ring at `z` that is a unit off the boundary, an element of `LinkFrame.boundaryUnits A z`.

The torus expansion is not part of the data of a link frame, whose torus is given by the weight decomposition of `K`. It is unique when it exists, since `K` is the field of fractions of the graded ring of a torus stable affine open set.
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

variable {k : Type u} [Field k] {md : DomMode} (A : LinkFrame.{u} k md)

/-- The ring map `τ` is the expansion along the torus: `τ(f) = f ∏ (1 + X_i)^(ℓ_i)` for every `f ∈ K_ℓ`, stated without negative powers as `τ(f) ∏ (1 + X_i)^(ℓ_i⁻) = f ∏ (1 + X_i)^(ℓ_i⁺)`. -/
def IsTorusExpansion (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField) :
    Prop :=
  ∀ ℓ f, f ∈ A.weight ℓ →
    τ f * ∏ i, (1 + MvPowerSeries.X i) ^ (-ℓ i).toNat =
      MvPowerSeries.C f * ∏ i, (1 + MvPowerSeries.X i) ^ (ℓ i).toNat

/-- The expansion `Θ(f)` of `f` along the torus and the flows `θ`, by default the chain, for the torus expansion `τ`: the coefficient at `(β, α)` is the coefficient `β` of `τ` applied to the coefficient `α` of the expansion along the flows (`iterCoeff`). -/
noncomputable def expansion
    (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField)
    (f : A.X.functionField)
    (θ : Fin A.chainLength → (A.X.functionField →+* PowerSeries A.X.functionField) := A.flow) :
    MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField :=
  fun d => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ (iterCoeff θ (Finsupp.sumFinsuppEquivProdFinsupp d).2 f))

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

/-- The ideal `I` of `𝒪_{X,z}` is a local invariant ideal for the flows `θ`: it lies in the maximal ideal, it is generated by elements whose images in `K` are homogeneous, and `θ_{i,m}(f) ∈ I` for every `f ∈ I`, every flow `θ_i` and every `m ≥ 1`. -/
def IsLocalInvariantIdeal {q : ℕ} (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField))
    (z : A.X) (I : Ideal (A.X.presheaf.stalk z)) : Prop :=
  I ≤ IsLocalRing.maximalIdeal _ ∧
    I = Ideal.span {f | f ∈ I ∧ ∃ ℓ, algebraMap _ A.X.functionField f ∈ A.weight ℓ} ∧
    ∀ f ∈ I, ∀ (i : Fin q) (m : ℕ), 0 < m →
      PowerSeries.coeff m (θ i (algebraMap _ A.X.functionField f)) ∈
        algebraMap _ A.X.functionField '' (I : Set (A.X.presheaf.stalk z))

/-- The local hull ideal `P_z` for the flows `θ`: the largest local invariant ideal at `z`. Sums of local invariant ideals are local invariant ideals, so this supremum is one too. It is the ideal at `z` of the hull of Definition 11.1.10 computed on the germ of `X` at `z`. -/
noncomputable def localHullIdeal {q : ℕ}
    (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)) (z : A.X) :
    Ideal (A.X.presheaf.stalk z) :=
  sSup {I | A.IsLocalInvariantIdeal θ z I}

/-- The local orbit dimension `dim 𝒪_{X,z} / P_z` for the flows `θ`. -/
noncomputable def orbitDimLoc {q : ℕ}
    (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)) (z : A.X) : ℕ :=
  ((ringKrullDim (A.X.presheaf.stalk z ⧸ A.localHullIdeal θ z)).unbotD 0).toNat

/-- The local orbit rank `ω_loc(z) = dim {z}‾ + dim 𝒪_{X,z} / P_z + b(z)` for the flows `θ`. -/
noncomputable def orbitRankLoc {q : ℕ}
    (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)) (z : A.X) : ℕ :=
  ((topologicalKrullDim (closure {z} : Set A.X)).unbotD 0).toNat + A.orbitDimLoc θ z +
    A.boundaryRank z

/-- The local codimension `codLoc(z) = max(0, trdeg_k K - ω_loc(z))` of the frame at the point `z`, where `ω_loc` is the local orbit rank for the chain of `A`. -/
noncomputable def codimLoc (z : A.X) : ℕ :=
  letI := A.algebraFunctionField
  (Algebra.trdeg k A.X.functionField).toNat - A.orbitRankLoc A.flow z

/-- The level `N_i = ⌈-log Λ_i⌉` of the flow `θ_i` of the chain. For a chain of radius `Λ_i = e^(-N_i)` it is `N_i`. -/
noncomputable def level (i : Fin A.chainLength) : ℕ :=
  ⌈-Real.log (A.radius i)⌉₊

/-- The scaled expansion `Θ♮(f)` of `f` along the torus and the flows `θ`, by default the chain, for the torus expansion `τ` and the element `a`: the coefficient at `(β, α)` is `a^(∑ N_i α_i)` times the coefficient of the expansion `Θ(f)` (`LinkFrame.expansion`), where `N_i` is the level of the `i`-th flow of the chain. -/
noncomputable def scaledExpansion
    (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField)
    (a f : A.X.functionField)
    (θ : Fin A.chainLength → (A.X.functionField →+* PowerSeries A.X.functionField) := A.flow) :
    MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField :=
  fun d => a ^ (∑ i, A.level i * (Finsupp.sumFinsuppEquivProdFinsupp d).2 i) *
    MvPowerSeries.coeff d (A.expansion τ f θ)

/-- The normalized scaled expansion `n⁻¹ Θ♮(n u)` of the germs `n` and `u` at `z`, for the torus expansion `τ` and the germ `a`, along the chain as the frame reads it at `z` (`LinkFrame.chainAt`). -/
noncomputable def normalizedExpansion
    (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField) {z : A.X}
    (a n u : A.X.presheaf.stalk z) :
    MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField :=
  MvPowerSeries.C (algebraMap _ A.X.functionField n)⁻¹ *
    A.scaledExpansion τ (algebraMap _ A.X.functionField a) (algebraMap _ A.X.functionField (n * u))
      (A.chainAt z)

/-- Every coefficient of `F` is the image of a germ at `z`, and some coefficient is the image of a unit of `𝒪_{X,z}`. -/
def IsUnitSeriesAt (z : A.X)
    (F : MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField) : Prop :=
  (∀ d, ∃ g : A.X.presheaf.stalk z, algebraMap _ A.X.functionField g = MvPowerSeries.coeff d F) ∧
    ∃ d, ∃ g : A.X.presheaf.stalk z, IsUnit g ∧
      algebraMap _ A.X.functionField g = MvPowerSeries.coeff d F

/-- The reductions modulo the maximal ideal of `𝒪_{X,z}` of the quotients `F_i / G_i` are algebraically independent over the residue field: for every `D` and every polynomial `q` over `𝒪_{X,z}` with a unit coefficient and degree at most `D` in each variable, the form `∑_α q_α ∏_i F_i^(α_i) G_i^(D - α_i)` has a coefficient that is the image of a unit of `𝒪_{X,z}`. -/
def ResidueIndep (z : A.X) {ρ : ℕ}
    (F G : Fin ρ → MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField) : Prop :=
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) (A.X.presheaf.stalk z)),
    (∃ α, IsUnit (q.coeff α)) → (∀ i, q.degreeOf i ≤ D) →
    ∃ d, ∃ g : A.X.presheaf.stalk z, IsUnit g ∧
      algebraMap _ A.X.functionField g = MvPowerSeries.coeff d (∑ α ∈ q.support,
        MvPowerSeries.C (algebraMap _ A.X.functionField (q.coeff α)) *
          ∏ i, F i ^ α i * G i ^ (D - α i))

/-- The codimension of the frame `A` at the point `w` of its link is at most `m`: at the centre `z` of `w` there are a torus expansion `τ`, a generator `a` of `π`, `ρ` with `trdeg_k K ≤ ρ + m`, boundary monomials `n_i`, `n'_i` and germs `u_i`, `u'_i` at `z`, for `i < ρ`, such that the normalized scaled expansions `n_i⁻¹ Θ♮(n_i u_i)` and `n'_i⁻¹ Θ♮(n'_i u'_i)` have all coefficients in `𝒪_{X,z}`, one of them a unit, and the reductions of their quotients are algebraically independent over the residue field of `z`. -/
def CodimLEAt (w : A.Link) (m : ℕ) : Prop :=
  letI := A.algebraFunctionField
  ∃ (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField)
    (a : A.X.presheaf.stalk w.centre) (ρ : ℕ) (n n' u u' : Fin ρ → A.X.presheaf.stalk w.centre),
    A.IsTorusExpansion τ ∧ stalkIdeal A.boundary w.centre = Ideal.span {a} ∧
    (Algebra.trdeg k A.X.functionField).toNat ≤ ρ + m ∧
    (∀ i, A.IsBoundaryMonomialAt w.centre (n i) ∧ A.IsBoundaryMonomialAt w.centre (n' i)) ∧
    (∀ i, A.IsUnitSeriesAt w.centre (A.normalizedExpansion τ a (n i) (u i)) ∧
      A.IsUnitSeriesAt w.centre (A.normalizedExpansion τ a (n' i) (u' i))) ∧
    A.ResidueIndep w.centre (fun i => A.normalizedExpansion τ a (n i) (u i))
      (fun i => A.normalizedExpansion τ a (n' i) (u' i))

/-- The codimension of the frame `A` is at most `m` at every point of its link (`CodimLEAt`). -/
def CodimLE (m : ℕ) : Prop :=
  ∀ w : A.Link, A.CodimLEAt w m

end LinkFrame

end Singularity
