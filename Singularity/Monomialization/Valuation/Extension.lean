/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Valuation.RamificationGroup
import Singularity.Monomialization.Valuation.Basic

/-!
# Extensions, henselization, defect and immediate extensions

Sections 4.4 to 4.6 of Volume 10 of the handbook, as definitions. A valuation is given by its valuation ring, as in `Singularity/Monomialization/Valuation/Basic.lean`. For a field extension `L / K`, a valuation ring `W` of `L` extends the valuation ring `V` of `K` if `O_w ∩ K = O_v`, that is, `W.comap (algebraMap K L) = V`.

## Main definitions

* `IsExtension V W` and `HasUniqueExtension V L`: `W` extends `V`, and `V` has exactly one extension to `L`.
* `ramificationIndex K W` and `inertiaDegree K W`: Definition 4.4.1, `e = (Γ_w : Γ_v)` and `f = [κ_w : κ_v]` for the restriction `v` of `w` to `K`.
* `defect K W`, `IsDefectlessExtension K W`, `IsImmediate K W` and `IsDefectless V`: Definition 4.4.2, the defect `d(L / K) = [L : K] / (e f)`, defectless and immediate extensions, and defectless henselian fields.
* `IsHenselian V`: Definition 4.5.1, `v` has exactly one extension to every algebraic extension of `K`.
* `henselization K W`: Definition 4.5.1, the henselization of `K` inside a fixed big field `Ω`, the fixed field of the decomposition group of `W` in the separable closure of `K` in `Ω`.
* `IsPseudoCauchy v a`, `IsPseudoLimit w a x`: Definition 4.6.1, pseudo-Cauchy sequences and their limits.
* `IsAlgebraicType v a` and `IsTranscendentalType v a`: Definition 4.6.2.
* `IsMaximallyComplete V` and `IsAlgebraicallyMaximal V`: Definition 4.6.3.

## Choices

The value group `Γ_v = K^× / O_v^×` embeds in `Γ_w = L^× / O_w^×` when `W` extends `V`, with image `K^× O_w^× / O_w^×`. So `(Γ_w : Γ_v)` is the index of the subgroup `K^× O_w^×` of `L^×`, and `ramificationIndex K W` is defined this way. The residue field `κ_v` maps onto the subfield of `κ_w` of the residues of the elements of `O_w ∩ K`, and `inertiaDegree K W` is the degree of `κ_w` over this subfield. Both numbers depend only on `W` and `K`. Mathlib's `Subgroup.index` and `Module.finrank` are `0` for an infinite index or degree, so `e = 1` and `f = 1` keep their meaning for infinite extensions, and `IsImmediate K W` is the book's notion for every extension.

The defect is a rational number. That it is a natural number, a power of the residue characteristic exponent over a henselian field, is Theorem 4.4.4, not proved here.

Definition 4.5.1 defines a henselian field by the uniqueness of extensions to algebraic extensions, and `IsHenselian` uses this form. The equivalent form by Hensel's lemma is Mathlib's `HenselianLocalRing V`; the equivalence [EP, Theorem 4.1.3] is not proved here. The algebraic extensions are taken in the universe of `K`, which loses nothing since each of them embeds in an algebraic closure of `K`.

The henselization is defined inside a fixed field `Ω`, as Chapter 14 does with its big field `Ω = κ((t^ℝ))`. For `K` with a map to `Ω` and a valuation ring `W` of `Ω`, the separable closure `K^s` is the separable closure of `K` in `Ω` (Mathlib's `separableClosure K Ω`), a separable closure of `K` when `Ω` is separably closed. The valuation `v^s` is the restriction of `W` to `K^s`, and its decomposition group is Mathlib's `ValuationSubring.decompositionSubgroup`. The henselization is its fixed field, mapped to `Ω`.

A pseudo-Cauchy sequence of Definition 4.6.1 is indexed by the ordinals `ρ < λ` of a limit ordinal `λ`. Here it is indexed by a nonempty well ordered type `ι` without a largest element, the order type of such a `λ`, with its successor function `ρ ↦ ρ + 1`. Valuations are multiplicative: the additive inequality `v(a_σ - a_ρ) < v(a_τ - a_σ)` is `v(a_τ - a_σ) < v(a_σ - a_ρ)` here, and an increasing additive value is a decreasing multiplicative value.

The distance and the Artin-Schreier defect extensions of Section 4.7 use cuts in the divisible hull of the value group. Chapter 16 uses them for valuations of rank one in the multiplicative form `dist(a, K) = inf_c |a - c|` (Definition 16.1.1), and they are stated in that form with Chapter 16.

## What is not proved

This file makes definitions only. The fundamental inequality, Theorem 4.4.4, the properties of the henselization of Definition 4.5.1 and Kaplansky's theorems of Section 4.6 are not proved here.
-/

open IsLocalRing

universe u v w

namespace Singularity.Monomialization

section Extension

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The valuation ring `W` of `L` extends the valuation ring `V` of `K`: `O_w ∩ K = O_v`. -/
def IsExtension (V : ValuationSubring K) (W : ValuationSubring L) : Prop :=
  W.comap (algebraMap K L) = V

variable (K) in
/-- The valuation ring `V` of `K` has exactly one extension to `L`. -/
def HasUniqueExtension (V : ValuationSubring K) (L : Type v) [Field L] [Algebra K L] : Prop :=
  ∃! W : ValuationSubring L, IsExtension V W

variable (K)

/-- Definition 4.4.1, the ramification index `e(w / v) = (Γ_w : Γ_v)` of the valuation ring `W` of `L` over its restriction `v` to `K`. The image of `Γ_v` in `Γ_w = L^× / O_w^×` is `K^× O_w^× / O_w^×`, so `e` is the index of `K^× O_w^×` in `L^×`. It is `0` if the index is infinite. -/
noncomputable def ramificationIndex (W : ValuationSubring L) : ℕ :=
  (W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range).index

/-- The image of the residue field `κ_v` of the restriction `v` of `W` to `K` in the residue field `κ_w`: the subfield generated by the residues of the elements of `O_w ∩ K`. -/
noncomputable def residueImage (W : ValuationSubring L) : Subfield (ResidueField W) :=
  Subfield.closure (residue W '' {x : W | (x : L) ∈ Set.range (algebraMap K L)})

/-- Definition 4.4.1, the inertia degree `f(w / v) = [κ_w : κ_v]` of the valuation ring `W` of `L` over its restriction `v` to `K`. It is `0` if the degree is infinite. -/
noncomputable def inertiaDegree (W : ValuationSubring L) : ℕ :=
  Module.finrank (residueImage K W) (ResidueField W)

/-- Definition 4.4.2, the defect `d(L / K) = [L : K] / (e(w / v) f(w / v))`. The book uses it for `L / K` finite and `W` the only extension of its restriction to `K`. -/
noncomputable def defect (W : ValuationSubring L) : ℚ :=
  (Module.finrank K L : ℚ) / (ramificationIndex K W * inertiaDegree K W)

/-- Definition 4.4.2, the finite extension `L / K` is defectless for `W`: `d(L / K) = 1`. -/
def IsDefectlessExtension (W : ValuationSubring L) : Prop :=
  defect K W = 1

/-- Definition 4.4.2, the extension `(L, w) / (K, v)` is immediate: `e = f = 1`, the value groups and the residue fields are the same. -/
def IsImmediate (W : ValuationSubring L) : Prop :=
  ramificationIndex K W = 1 ∧ inertiaDegree K W = 1

end Extension

section Field

variable {K : Type u} [Field K]

/-- Definition 4.5.1, the valued field `(K, v)` is henselian: `v` has exactly one extension to every algebraic extension of `K`. -/
def IsHenselian (V : ValuationSubring K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L], Algebra.IsAlgebraic K L → HasUniqueExtension K V L

/-- Definition 4.4.2, a defectless henselian field: every finite extension of `K` is defectless. The book applies this to a henselian `V`, and calls an arbitrary valued field defectless if its henselization is. -/
def IsDefectless (V : ValuationSubring K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L], FiniteDimensional K L →
    ∀ W : ValuationSubring L, IsExtension V W → IsDefectlessExtension K W

/-- Definition 4.6.3, the valued field `(K, v)` is maximal, or maximally complete: every immediate extension `(L, w) / (K, v)` has `L = K`. -/
def IsMaximallyComplete (V : ValuationSubring K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] (W : ValuationSubring L), IsExtension V W →
    IsImmediate K W → Function.Surjective (algebraMap K L)

/-- Definition 4.6.3, the valued field `(K, v)` is algebraically maximal: every immediate algebraic extension `(L, w) / (K, v)` has `L = K`. -/
def IsAlgebraicallyMaximal (V : ValuationSubring K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L], Algebra.IsAlgebraic K L → ∀ W : ValuationSubring L,
    IsExtension V W → IsImmediate K W → Function.Surjective (algebraMap K L)

end Field

section Henselization

variable {Ω : Type v} [Field Ω] (K : Type u) [Field K] [Algebra K Ω]

/-- Definition 4.5.1, the henselization `K^h` of `K` inside the field `Ω`, for the valuation ring `W` of `Ω`. Let `K^s` be the separable closure of `K` in `Ω` and `v^s` the restriction of `W` to `K^s`. The henselization is the fixed field of the decomposition group `G^Z = {σ ∈ Gal(K^s / K) : v^s ∘ σ = v^s}`, as a subfield of `Ω`. Its valuation `v^h` is the restriction of `W`. -/
noncomputable def henselization (W : ValuationSubring Ω) : IntermediateField K Ω :=
  (IntermediateField.fixedField
    ((W.comap (algebraMap (separableClosure K Ω) Ω)).decompositionSubgroup K)).map
    (separableClosure K Ω).val

end Henselization

section PseudoCauchy

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
  {ι : Type*} [LinearOrder ι] [SuccOrder ι] [WellFoundedLT ι] [NoMaxOrder ι] [Nonempty ι]

/-- Definition 4.6.1, a pseudo-Cauchy sequence `(a_ρ)_{ρ < λ}` in `(K, v)`: `v(a_σ - a_ρ) < v(a_τ - a_σ)` for all `ρ < σ < τ < λ`, in additive notation. The index type `ι` is the set of ordinals below the limit ordinal `λ`. -/
def IsPseudoCauchy (v : Valuation K Γ₀) (a : ι → K) : Prop :=
  ∀ ⦃ρ σ τ : ι⦄, ρ < σ → σ < τ → v (a τ - a σ) < v (a σ - a ρ)

/-- Definition 4.6.1, the element `x` of an extension `(L, w)` of `(K, v)` is a limit of the sequence `(a_ρ)`: `w(x - a_ρ) = γ_ρ = v(a_{ρ + 1} - a_ρ)` for all `ρ ≥ ρ_0`, for some `ρ_0 < λ`. -/
def IsPseudoLimit (w : Valuation L Γ₀) (a : ι → K) (x : L) : Prop :=
  ∃ ρ₀ : ι, ∀ ρ, ρ₀ ≤ ρ →
    w (x - algebraMap K L (a ρ)) = w (algebraMap K L (a (Order.succ ρ)) - algebraMap K L (a ρ))

/-- Definition 4.6.2, the pseudo-Cauchy sequence `(a_ρ)` is of algebraic type: there is `q ∈ K[T]` such that `v(q(a_ρ))` is eventually strictly increasing, in additive notation. -/
def IsAlgebraicType (v : Valuation K Γ₀) (a : ι → K) : Prop :=
  ∃ q : Polynomial K, ∃ ρ₀ : ι, StrictAntiOn (fun ρ => v (q.eval (a ρ))) (Set.Ici ρ₀)

/-- Definition 4.6.2, the pseudo-Cauchy sequence `(a_ρ)` is of transcendental type: for every nonzero `q ∈ K[T]` the value `v(q(a_ρ))` is eventually constant. -/
def IsTranscendentalType (v : Valuation K Γ₀) (a : ι → K) : Prop :=
  ∀ q : Polynomial K, q ≠ 0 → ∃ ρ₀ : ι, ∀ ρ, ρ₀ ≤ ρ → v (q.eval (a ρ)) = v (q.eval (a ρ₀))

end PseudoCauchy

end Singularity.Monomialization
