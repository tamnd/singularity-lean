/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Defs
import Singularity.Charts.Letter.Defs
import Singularity.Charts.Proof.Words.EvalShape

/-!
# Gauss families and attached move systems

A Gauss family describes an isometric automorphism through a subfield `E` of `Ω = κ((t^ℝ))`
that contains a copy of `K` and a Gauss point `a` over it: a `k`-automorphism `Φ` of `E` that
keeps the absolute value and fixes each `a_j`. In the proof, `E` is the henselization of
`K(a)`. A transformed embedding moves a point `Q` of `K` by a tuple `a'`: it extends `Q` and
`a ↦ a'` to an isometric `k`-embedding `j` of `E` and reads `j ∘ Φ` (or `j ∘ Φ⁻¹`) on `K`.

A move system on the classes of points over `k` is attached to a collection of Gauss families
when its graded data, defining fields, graded-trivial subgroup and residue map are the ones of
the Hahn field, and its moves are realized by transformed embeddings. An equivariant extension
of a shape is a polynomial `u` and a family of permutations `h` of the fibres that agree with
the shape at generic tuples and are equivariant away from the zero set of `u`.

## Main definitions

* `Letter.GaussFamily`, `Letter.GaussFamily.baseField`.
* `Letter.GaussFamily.IsTransformedEmbedding`, `Letter.GaussFamily.IsHenselianGenerated`.
* `Letter.IsAttachedSystem`, `Letter.ExtendsEquivariantly`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Set MvPolynomial

universe u

noncomputable section

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A Gauss family over `K` inside `E`: a copy `ι` of `K` in `E` that keeps the absolute value,
a Gauss point `a` over it, of absolute value at most `1`, such that `ι(K)` and `a` generate a
subfield dense in `E`, and an isometric `k`-automorphism `Φ` of `E` that fixes each `a_j`. -/
structure GaussFamily (E K : IntermediateField k (HahnSeries ℝ κ)) (N : ℕ) where
  /-- The copy of `K` in `E`. -/
  ι : K →ₐ[k] E
  /-- The Gauss point. -/
  a : Fin N → E
  /-- The automorphism of `E`. -/
  Φ : E ≃ₐ[k] E
  norm_ι : ∀ f : K, absVal (ι f : Ω) = absVal (f : Ω)
  /-- Each `a_j` has absolute value at most `1`, and no coefficient of a polynomial over `K`,
  read through `ι`, is larger than the value of the polynomial at `a`. -/
  gauss : (∀ j, absVal (a j : Ω) ≤ 1) ∧ ∀ (f : MvPolynomial (Fin N) K) (m : Fin N →₀ ℕ),
    absVal (ι (f.coeff m) : Ω) ≤ absVal ((eval₂ (ι : K →+* E) a f : E) : Ω)
  /-- Every element of `E` is a limit of elements of `k(ι(K), a)`. -/
  dense : ∀ (x : E) (ε : ℝ≥0), 0 < ε → ∃ y ∈ IntermediateField.adjoin k (range ι ∪ range a),
    absVal ((x - y : E) : Ω) < ε
  norm_Φ : ∀ x : E, absVal (Φ x : Ω) = absVal (x : Ω)
  Φ_a : ∀ j, Φ (a j) = a j

namespace GaussFamily

variable {E K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} (T : GaussFamily E K N)

/-- The subfield `k(ι(K), a)` of `E`. -/
def baseField : IntermediateField k E :=
  IntermediateField.adjoin k (range T.ι ∪ range T.a)

/-- `Q'` is the transformed embedding of the point `Q` by `a'` in the direction `b`: an
isometric `k`-embedding `j : E → Ω` agrees with `Q` on `ι(K)`, sends `a` to `a'`, and
`Q' = j ∘ Φ ∘ ι` for `b = true`, `Q' = j ∘ Φ⁻¹ ∘ ι` for `b = false`. -/
def IsTransformedEmbedding (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω) : Prop :=
  ∃ j : E →ₐ[k] Ω, (∀ x : E, absVal (j x) = absVal (x : Ω)) ∧ (∀ f, j (T.ι f) = Q f) ∧
    (∀ i, j (T.a i) = a' i) ∧ ∀ f, Q' f = j ((if b then T.Φ else T.Φ.symm) (T.ι f))

/-- Every element `x` of `E` of absolute value at most `1` is a quotient `P₁(θ) / P₂(θ)` with
`|P₂(θ)| = 1`, where `θ` is a simple root of `G`, `|G'(θ)| = 1`, near an element `θ₀` of the
base field, and `G`, `P₁`, `P₂` have coefficients in the base field of absolute value at most
`1`. -/
def IsHenselianGenerated : Prop :=
  ∀ x : E, absVal (x : Ω) ≤ 1 → ∃ (θ θ₀ : E) (G P₁ P₂ : Polynomial E),
    (∀ i, G.coeff i ∈ T.baseField ∧ absVal (G.coeff i : Ω) ≤ 1) ∧
    (∀ i, P₁.coeff i ∈ T.baseField ∧ absVal (P₁.coeff i : Ω) ≤ 1) ∧
    (∀ i, P₂.coeff i ∈ T.baseField ∧ absVal (P₂.coeff i : Ω) ≤ 1) ∧
    θ₀ ∈ T.baseField ∧ absVal (θ₀ : Ω) ≤ 1 ∧ absVal ((θ - θ₀ : E) : Ω) < 1 ∧
    G.eval θ = 0 ∧ absVal ((G.derivative.eval θ : E) : Ω) = 1 ∧
    absVal ((P₂.eval θ : E) : Ω) = 1 ∧
    x = P₁.eval θ / P₂.eval θ

end GaussFamily

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-- The move system `S` on the classes of points of `K` over `k` is attached to the Gauss
families `T`:
* (A1) the graded data of the class of a point is its graded class;
* (A2) the defining field there is the set of residues of the point;
* (A3) the graded-trivial subgroup of `S` is `grTrivialAut k κ`;
* (A4) the residue map of `S` is the action on residues;
* (A5) each legal move of the class of a point by the residues of a tuple `a'` in the unit ball
  is the class of a transformed embedding by `a'`. -/
def IsAttachedSystem {I : Type*} {N n : ℕ} {E : I → IntermediateField k (HahnSeries ℝ κ)}
    (T : ∀ i, GaussFamily (E i) K N)
    (S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n) :
    Prop :=
  (∀ P : pointsOver K, S.grade (mkPointClassOver P) = mkGradedEmbedding P) ∧
  (∀ P : pointsOver K, (S.defField (S.grade (mkPointClassOver P)) : Set κ) =
    residueFieldImage P.1) ∧
  (∀ g, g ∈ S.Gp ↔ (g : Ω ≃ₐ[k] Ω) ∈ grTrivialAut k κ) ∧
  (∀ (g : isometricAut k κ) (z : Ω), absVal z ≤ 1 →
    S.res g (residue z) = residue ((g : Ω ≃ₐ[k] Ω) z)) ∧
  ∀ i b (P : pointsOver K) (a' : Fin N → Ω), (∀ j, absVal (a' j) ≤ 1) →
    S.IsLegal (mkPointClassOver P) (fun j => residue (a' j)) →
    ∃ Q' : pointsOver K, (T i).IsTransformedEmbedding b a' P Q' ∧
      S.mv (i, b) (fun j => residue (a' j)) (mkPointClassOver P) = mkPointClassOver Q'

/-- The shape `sh` extends equivariantly through `(u, h)`: for every class `y₀`, `u y₀` is a
nonzero polynomial over the defining field at `y₀`, and `h y₀ α s` is a permutation of the
fibre of `y₀` such that
* (`u_smul`, `u_xi`) the non-vanishing of `u` moves with the group and depends only on the
  graded data;
* (`gen`) at a tuple `α` generic over the defining field, `h y₀ α s` runs the shape `sh`;
* (`smul`) `h` is equivariant where `u` does not vanish;
* (`spec`) a relation between value words of `h` that holds at one point where `u` does not
  vanish holds at every such point that satisfies all polynomial relations of the first. -/
structure ExtendsEquivariantly {𝒜 Y Ξ I : Type*} [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ]
    {N n : ℕ} (S : Words.MoveSystem k κ 𝒜 Y Ξ I N n) {i₀ : I} {j₀ : Fin N}
    (R : S.AdditiveFamily i₀ j₀) {M : ℕ} (sh : List (Words.ShapeLetter I (Fin M)))
    (u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y₀)))
    (h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) : Prop where
  ne : ∀ y₀, u y₀ ≠ 0
  u_smul : ∀ (g : 𝒜) y₀ α, aeval α (u y₀) ≠ 0 → aeval (fun i => S.res g (α i)) (u (g • y₀)) ≠ 0
  u_xi : ∀ y₀ y₁ (α : Fin (M * N) → κ), S.grade y₀ = S.grade y₁ → aeval α (u y₀) ≠ 0 →
    aeval α (u y₁) ≠ 0
  gen : ∀ y₀ (α : Fin (M * N) → κ) s (y : S.Fiber y₀),
    AlgebraicIndependent (S.defField (S.grade y₀)) α →
    ((h y₀ α s : Equiv.Perm (S.Fiber y₀)) y).1 =
      Words.MoveSystem.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s y.1
  smul : ∀ (g : 𝒜) y₀ α s (y : S.Fiber y₀) (y' : S.Fiber (g • y₀)), aeval α (u y₀) ≠ 0 →
    y'.1 = g • y.1 →
    ((h (g • y₀) (fun i => S.res g (α i)) (S.res g s) : Equiv.Perm (S.Fiber (g • y₀))) y').1 =
      g • ((h y₀ α s : Equiv.Perm (S.Fiber y₀)) y).1
  spec : ∀ y₀ (m : ℕ) (ε : Fin m → ℤ) (α α' : Fin m → Fin (M * N) → κ) (s s' : Fin m → κ),
    (∀ j, aeval (α j) (u y₀) ≠ 0) → (∀ j, aeval (α' j) (u y₀) ≠ 0) →
    (∀ f : MvPolynomial _ (S.defField (S.grade y₀)),
      aeval (affinePoint α s) f = 0 → aeval (affinePoint α' s') f = 0) →
    valueWord (h y₀) ε α s = 1 → valueWord (h y₀) ε α' s' = 1

end Singularity.Charts.Letter

end
