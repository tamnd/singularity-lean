/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5HenselDescent
import Singularity.Valuation.T5ExchangeBase

/-!
# The first level of G-TERM, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes results of Section 9.59 of the handbook (Volume 9): the first level `N' = E_{s₁} = h(k(x, s₁))` of a pair of generators, its algebraic maximality, and the criterion for condition (ii) under the two hypotheses (AM-tame) and (DEG-p).

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be data of Target T5 for a valuation `V` of `F` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, `X = ι(x)`, `K₀ = k(X)` and `N₂ = h(F)`. For `s ∈ Ω` the first level is `E_s = h(k(X, s))` (`firstLevel`). Condition (i) for `s₁ ∈ N₂` is that `E_{s₁}` is separable-algebraically maximal. Condition (ii) is that `N₂ = h(k(X, s₁, s))` for some `s ∈ N₂` (`HasSecondGenerator`, the form (ii-a) of Proposition 9.59.6). The condition (FD) is that the distance of `s₁` from `K₀` is finite.

A field `N` is separable-algebraically maximal (`IsSepAlgMaximal`) if each element `a` that is separable over `N`, with `N(a)/N` immediate, lies in `N`. It is algebraically maximal (`IsAlgMaximal`) if the same holds for each algebraic `a`. By the primitive element theorem these are the usual notions.

## Main definitions

* `firstLevel`: the first level `E_s = h(k(X, s))`. With a family `y` in place of `X` it is also the base `B = h(k(y, s₁))` of the tame reduction.
* `IsSepAlgMaximal`, `IsAlgMaximal`, `HasNoImmediatePRoot`: maximality of a field, and the absence of an immediate purely inseparable extension of degree `p`.
* `IsDefectStep`: a defect step `℘(θ) = g` over a field `L`.
* `IsTElement`, `IsFrameIn`, `HasDegPPoint`: t-elements, frames `(B, L, W)` (Definition 9.32.1) and representatives of degree `p` form with a `B`-point (Lemma 9.45.2).
* `HasSecondGenerator`, `IsSeparableOverFirstLevel`, `IsTameRoots`: condition (ii), the separability of `N₂/E_{s₁}` in the form `s₁ ∉ N₂^p(X)` of Proposition 9.59.13, and the roots `y` of the tame reduction.
* `AMTame` and `DegP`: the hypotheses (AM-tame) and (DEG-p∀) of Questions 9.59.25 and 9.59.26. These are named statements, not axioms. They are open.
* `DenseImmediateRoot`, `CompletionRootClosed`, `TamePRoot`, `TameTower`, `FrameStep`, `TameDescent`, `FiniteFirstDistance`, `GoodPairOfSecondGenerator`, `FirstCoordinateTauTwo`: the other inputs of the proofs. These are named statements, not axioms. See "What is not proved".

## Main results

* `exists_pow_mem_of_isSepAlgMaximal`: Lemma 9.59.2, part 1. Over a separable-algebraically maximal field, an immediate algebraic element is purely inseparable.
* `isAlgMaximal_of_isSepAlgMaximal`: a separable-algebraically maximal field with no immediate purely inseparable extension of degree `p` is algebraically maximal. This is the step "the base" of the proof of Theorem 9.59.22, part 2.
* `IsAlgMaximal.mem_of_isImmediateOver`: an algebraically maximal field is relatively algebraically closed in each immediate extension.
* `not_mem_class_of_isSepAlgMaximal`: Proposition 9.59.17. A class of a defect step over an immediate extension does not meet a separable-algebraically maximal field.
* `isAlgMaximal_firstLevel_iff` and `mem_firstLevel_of_isImmediateOver`: Corollary 9.59.5, parts 2 and 3.
* `not_exists_henselianGoodPair_of_isClassO`: Proposition 9.59.9. On (O), no henselian good pair has its first coordinate in `F`.
* `hasSecondGenerator_of_amTame_of_degP`: Theorem 9.59.22, part 2. Under (AM-tame) and (DEG-p), condition (ii) holds.
* `not_hasSecondGenerator_of_isClassOTwo`, `not_amTame_and_degP_of_isClassOTwo`, `algebraicTypeTerminationTauTwo_of_amTame_of_degP` and `classOTwoEmpty_of_amTame_of_degP`: Corollary 9.59.23, parts 1, 2 and 4.

## What is not proved

* (AM-tame) and (DEG-p∀) (`AMTame`, `DegP`) are open questions of the handbook.
* Lemma 9.59.2, part 2, for `e = 1` (`DenseImmediateRoot`) is not in Lean. It needs the Artin-Schreier defect of Theorem 9.44.2 and Lemma 9.44.1.
* Corollary 9.59.5, part 1, with Lemma 9.59.1 (`CompletionRootClosed`) is not in Lean. It needs the `p`-degree of the completion (Corollary 9.24.8).
* Lemma 9.59.19 (`TamePRoot`), Theorem 9.59.22, part 1 (`TameTower`, with Proposition 9.6.7 and Lemma 4.5.4), Proposition 9.59.20, parts 2 and 3 (`FrameStep`, relative to Proposition 9.45.5), and the descent of the proof of Theorem 9.59.22, part 2 (`TameDescent`, with Proposition 9.59.14 and Theorem 2.6.8 of [ER2]) are not in Lean.
* Theorem 9.59.4, part 2 (`FiniteFirstDistance`, relative to Lemma 9.24.16), Proposition 9.59.6, part 3 (`GoodPairOfSecondGenerator`, with Proposition 9.48.8 and Kaplansky's theorem) and the hypothesis of Corollary 9.59.23, part 4, on the existence of a first coordinate (`FirstCoordinateTauTwo`, Question 9.59.28 for `τ = 2`) are not in Lean.
* Lemma 9.59.1, Lemma 9.59.3, Theorem 9.59.4, part 1, Propositions 9.59.6, parts 1, 2 and 4, 9.59.8, 9.59.10, 9.59.13 and 9.59.14 are not in this file.

## References

* The handbook, Volume 9, Section 9.59 (Lemma 9.59.2, Corollary 9.59.5, Propositions 9.59.9, 9.59.17 and 9.59.20, Theorem 9.59.22, Corollary 9.59.23, Questions 9.59.25 and 9.59.26), Definition 9.32.1, Lemma 9.45.2 and Corollary 9.60.7.
* [ER2] F.-V. Kuhlmann, Elimination of ramification II: henselian rationality, Theorem 2.6.8 of the handbook.
* [Kap42] I. Kaplansky, Maximal fields with valuations, Theorem 3.
-/

universe u

open IntermediateField Polynomial

namespace Singularity

namespace T5FirstLevel

open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO T5HenselDescent
  T5ExchangeBase

/-! ### Maximal fields -/

section Maximal

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)

/-- **A separable-algebraically maximal field.** Each element `a` that is separable over `N`, with `N(a)/N` immediate, lies in `N`. So `N` has no proper immediate separable algebraic extension. -/
def IsSepAlgMaximal (N : IntermediateField k Ω) : Prop :=
  ∀ a : Ω, IsSeparable N a → IsImmediateOver W N (N ⊔ adjoin k {a}) → a ∈ N

/-- **An algebraically maximal field.** Each element `a` that is algebraic over `N`, with `N(a)/N` immediate, lies in `N`. So `N` has no proper immediate algebraic extension. -/
def IsAlgMaximal (N : IntermediateField k Ω) : Prop :=
  ∀ a : Ω, IsAlgebraic N a → IsImmediateOver W N (N ⊔ adjoin k {a}) → a ∈ N

/-- **No immediate purely inseparable extension of degree `p`.** Each `b` with `b ^ p ∈ N` and `N(b)/N` immediate lies in `N`. -/
def HasNoImmediatePRoot (p : ℕ) (N : IntermediateField k Ω) : Prop :=
  ∀ b : Ω, b ^ p ∈ N → IsImmediateOver W N (N ⊔ adjoin k {b}) → b ∈ N

/-- **A defect step** `℘(θ) = g` over `L`. The element `g` lies in `L`, `θ ^ p - θ = g`, `θ ∉ L`, and `L(θ)/L` is immediate. -/
def IsDefectStep (p : ℕ) (L : IntermediateField k Ω) (θ g : Ω) : Prop :=
  g ∈ L ∧ θ ^ p - θ = g ∧ θ ∉ L ∧ IsImmediateOver W L (L ⊔ adjoin k {θ})

variable {W}

/-- A subextension of an immediate extension is immediate. -/
theorem isImmediateOver_of_le {N L L' : IntermediateField k Ω} (h : IsImmediateOver W N L)
    (hle : L' ≤ L) : IsImmediateOver W N L' :=
  ⟨fun z hz => h.1 z (hle hz), fun z hz hz1 => h.2 z (hle hz) hz1⟩

/-- The element `a` lies in `N(a)`. -/
theorem mem_sup_adjoin_self (N : IntermediateField k Ω) (a : Ω) : a ∈ N ⊔ adjoin k {a} :=
  (le_sup_right : adjoin k {a} ≤ N ⊔ adjoin k {a}) (mem_adjoin_simple_self k a)

/-- If `c ∈ N(a)`, then `N(c) ⊆ N(a)`. -/
theorem sup_adjoin_le {N : IntermediateField k Ω} {a c : Ω} (hc : c ∈ N ⊔ adjoin k {a}) :
    N ⊔ adjoin k {c} ≤ N ⊔ adjoin k {a} :=
  sup_le le_sup_left (adjoin_simple_le_iff.2 hc)

/-- An algebraically maximal field is separable-algebraically maximal. -/
theorem IsAlgMaximal.isSepAlgMaximal {N : IntermediateField k Ω} (h : IsAlgMaximal W N) :
    IsSepAlgMaximal W N :=
  fun a ha hI => h a ha.isIntegral.isAlgebraic hI

/-- An algebraically maximal field has no immediate purely inseparable extension of degree `p`. -/
theorem IsAlgMaximal.hasNoImmediatePRoot {p : ℕ} (hp : 0 < p) {N : IntermediateField k Ω}
    (h : IsAlgMaximal W N) : HasNoImmediatePRoot W p N := fun b hb hI =>
  h b ⟨X ^ p - C ⟨b ^ p, hb⟩, X_pow_sub_C_ne_zero hp _, by simp⟩ hI

/-- **A power of an algebraic element is separable.** If `a` is algebraic over `N` and `q` is the exponential characteristic, then `a ^ q ^ n` is separable over `N` for some `n`. -/
theorem exists_isSeparable_pow {N : IntermediateField k Ω} (q : ℕ) [ExpChar N q] {a : Ω}
    (ha : IsAlgebraic N a) : ∃ n : ℕ, IsSeparable N (a ^ q ^ n) := by
  obtain ⟨g, hg, n, hgn⟩ := (minpoly.irreducible ha.isIntegral).hasSeparableContraction q
  refine ⟨n, hg.of_dvd (minpoly.dvd N _ ?_)⟩
  simpa only [expand_aeval, minpoly.aeval] using congr(aeval a $hgn)

/-- **Lemma 9.59.2, part 1** (Volume 9 of the handbook). Let `N` be separable-algebraically maximal, and let `a` be algebraic over `N` with `N(a)/N` immediate. Then `a` is purely inseparable over `N`: `a ^ q ^ n ∈ N` for some `n`. The element `a ^ q ^ n` is separable over `N` for some `n`, and `N(a ^ q ^ n)/N` is immediate, as a subextension of `N(a)/N`. -/
theorem exists_pow_mem_of_isSepAlgMaximal {N : IntermediateField k Ω} (q : ℕ) [ExpChar N q]
    (hN : IsSepAlgMaximal W N) {a : Ω} (ha : IsAlgebraic N a)
    (hI : IsImmediateOver W N (N ⊔ adjoin k {a})) : ∃ n : ℕ, a ^ q ^ n ∈ N := by
  obtain ⟨n, hn⟩ := exists_isSeparable_pow q ha
  exact ⟨n, hN _ hn
    (isImmediateOver_of_le hI (sup_adjoin_le (pow_mem (mem_sup_adjoin_self N a) _)))⟩

/-- **Separable-algebraic maximality and no immediate `p`-th root give algebraic maximality** (Volume 9, the step "the base" of the proof of Theorem 9.59.22, part 2, of the handbook). Let `a` be algebraic over `N` with `N(a)/N` immediate. By Lemma 9.59.2, part 1, `a ^ p ^ n ∈ N` for some `n`. Each `c = a ^ p ^ j` with `c ^ p ∈ N` lies in `N`, because `N(c)/N` is immediate. By induction on `n`, `a ∈ N`. -/
theorem isAlgMaximal_of_isSepAlgMaximal {p : ℕ} {N : IntermediateField k Ω} [ExpChar N p]
    (hN : IsSepAlgMaximal W N) (hR : HasNoImmediatePRoot W p N) : IsAlgMaximal W N := by
  intro a ha hI
  obtain ⟨n, hn⟩ := exists_pow_mem_of_isSepAlgMaximal p hN ha hI
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    refine ih (hR _ ?_ (isImmediateOver_of_le hI
      (sup_adjoin_le (pow_mem (mem_sup_adjoin_self N a) _))))
    rwa [← pow_mul, ← pow_succ]

/-- **Relative algebraic closedness** (Volume 9, Corollary 9.59.5, part 3, of the handbook, the step from part 2). An algebraically maximal field `N` is relatively algebraically closed in each immediate extension `M` of `N`. -/
theorem IsAlgMaximal.mem_of_isImmediateOver {N M : IntermediateField k Ω} (hN : IsAlgMaximal W N)
    (hNM : N ≤ M) (hI : IsImmediateOver W N M) {a : Ω} (haM : a ∈ M) (ha : IsAlgebraic N a) :
    a ∈ N :=
  hN a ha (isImmediateOver_of_le hI (sup_le hNM (adjoin_simple_le_iff.2 haM)))

/-- **Proposition 9.59.17** (a class never meets a maximal first level, Volume 9 of the handbook). Let `N` be separable-algebraically maximal, let `M ⊇ N` be immediate over `N`, and let `℘(θ) = g` be a defect step over `M`. Then `g ∉ N + ℘(M)`. If `g - ℘(c) ∈ N` with `c ∈ M`, then `θ - c` is a root of the separable polynomial `X ^ p - X - (g - ℘(c))` over `N`, and `N(θ - c)/N` is immediate, as a subextension of `M(θ)/N`. So `θ - c ∈ N ⊆ M`, and `θ ∈ M`. -/
theorem not_mem_class_of_isSepAlgMaximal {p : ℕ} [CharP k p] (hp : p.Prime)
    {N M : IntermediateField k Ω} (hN : IsSepAlgMaximal W N) (hNM : N ≤ M)
    (hI : IsImmediateOver W N M) {θ g : Ω} (hθ : IsDefectStep W p M θ g) :
    ¬ ∃ c ∈ M, g - (c ^ p - c) ∈ N := by
  rintro ⟨c, hc, hb⟩
  obtain ⟨-, hθg, hθM, hIθ⟩ := hθ
  have := Fact.mk hp
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP N p := charP_of_injective_algebraMap (algebraMap k N).injective p
  have hθ' : (θ - c) ^ p - (θ - c) = g - (c ^ p - c) := by
    rw [sub_pow_char, ← hθg]
    ring
  have hf : (X ^ p - X - C (⟨g - (c ^ p - c), hb⟩ : N) : N[X]).Separable := by
    refine ⟨1, X ^ p - X - C (⟨g - (c ^ p - c), hb⟩ : N) - 1, ?_⟩
    have h0 : ((p : ℕ) : N[X]) = 0 := CharP.cast_eq_zero N[X] p
    rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C, C_eq_natCast,
      h0]
    ring
  have heval : aeval (θ - c) (X ^ p - X - C (⟨g - (c ^ p - c), hb⟩ : N)) = 0 := by
    rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C, hθ']
    exact sub_self _
  have hsep : IsSeparable N (θ - c) := hf.of_dvd (minpoly.dvd N _ heval)
  have hle : N ⊔ adjoin k {θ - c} ≤ M ⊔ adjoin k {θ} :=
    sup_le (hNM.trans le_sup_left)
      (adjoin_simple_le_iff.2 (sub_mem (mem_sup_adjoin_self M θ) (le_sup_left (a := M) hc)))
  have hmem : θ - c ∈ N := hN _ hsep (isImmediateOver_of_le (isImmediateOver_trans hI hIθ) hle)
  exact hθM (by simpa using add_mem (hNM hmem) hc)

end Maximal

/-! ### Frames -/

section Frames

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)

variable (k) in
/-- **The first level** `E_s = h(k(X, s))` (Volume 9, Section 9.48 of the handbook). With a family `y` in place of `X`, it is the base `h(k(y, s))` of the tame reduction. -/
noncomputable def firstLevel {m : ℕ} (X : Fin m → Ω) (s : Ω) : IntermediateField k Ω :=
  henselization W.valuation (adjoin k (insert s (Set.range X)))

/-- **A t-element** over `B` (Volume 9, Definition 9.26.2 of the handbook). The distance of `w` from `B` is finite, and the approximation type of `w` over `B` is transcendental. -/
def IsTElement (B : IntermediateField k Ω) (w : Ω) : Prop :=
  HasFiniteDistance W B w ∧ HasTranscendentalApproximationType W B w

/-- **A frame** `(B, L, w)` (Volume 9, Definition 9.32.1 of the handbook). The field `L` contains `B` and is immediate over `B`, the element `w` is a t-element over `B`, and `L` is a henselization of `B(w)`. In the uses of this file `B` is a henselization, so it is henselian. -/
def IsFrameIn (B L : IntermediateField k Ω) (w : Ω) : Prop :=
  B ≤ L ∧ IsImmediateOver W B L ∧ IsTElement W B w ∧
    IsHenselizationIn W.valuation (B ⊔ adjoin k {w}) L

/-- **A representative of degree `p` form with a `B`-point** (Volume 9, Lemma 9.45.2 of the handbook). The class `[g]_L = g + ℘(L)` contains `a₀ + a₁ w + u w ^ p` with `a₀, a₁, u ∈ B`, and this representative has a `B`-point: `b, c ∈ B` with `℘(c) = a₀ + a₁ b + u b ^ p`. -/
def HasDegPPoint (p : ℕ) (B L : IntermediateField k Ω) (w g : Ω) : Prop :=
  ∃ a₀ ∈ B, ∃ a₁ ∈ B, ∃ u ∈ B,
    (∃ c ∈ L, g + (c ^ p - c) = a₀ + a₁ * w + u * w ^ p) ∧
      ∃ b ∈ B, ∃ c ∈ B, c ^ p - c = a₀ + a₁ * b + u * b ^ p

variable (k) in
/-- **Condition (ii)** in the form (ii-a) of Proposition 9.59.6, part 1 (Volume 9 of the handbook). There is `s ∈ N` with `N = h(k(X, s₁, s))`. -/
def HasSecondGenerator {m : ℕ} (X : Fin m → Ω) (s₁ : Ω) (N : IntermediateField k Ω) : Prop :=
  ∃ s ∈ N, IsHenselizationIn W.valuation (adjoin k (insert s (insert s₁ (Set.range X)))) N

variable (k) in
/-- **The separability of `N/E_{s₁}`** in the form `s₁ ∉ N^p(X)` (Volume 9, Proposition 9.59.13, part 1, of the handbook). By Mac Lane's criterion this is the separability of `N₂/E_{s₁}` when `(X, s₁)` is a `p`-basis of `E_{s₁}`. -/
def IsSeparableOverFirstLevel (p : ℕ) {m : ℕ} (X : Fin m → Ω) (s₁ : Ω)
    (N : IntermediateField k Ω) : Prop :=
  s₁ ∉ adjoin k ({z | ∃ w ∈ N, w ^ p = z} ∪ Set.range X)

/-- **The roots of the tame reduction** (Volume 9, Lemma 4.5.4 and Section 9.6 of the handbook). The number `n₀ ≥ 1` is prime to `p`, and `y i ^ n₀ = X i` for each `i`. -/
def IsTameRoots (p n₀ : ℕ) {m : ℕ} (X y : Fin m → Ω) : Prop :=
  0 < n₀ ∧ n₀.Coprime p ∧ ∀ i, y i ^ n₀ = X i

end Frames

/-! ### Named statements -/

section Statements

/-- **Lemma 9.59.2, part 2, for `e = 1`, at a first level** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀`, and let `E_{s₁}` be separable-algebraically maximal. If `b ^ p ∈ E_{s₁}` and `E_{s₁}(b)/E_{s₁}` is immediate, then `b` is dense over `E_{s₁}`. This is a definition of a proposition, not an axiom. It is not proved in Lean: it needs the Artin-Schreier defect of Theorem 9.44.2. -/
def DenseImmediateRoot (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          ∀ b : Ω, b ^ p ∈ firstLevel k W (algebraMap F Ω ∘ x) s₁ →
            IsImmediateOver W (firstLevel k W (algebraMap F Ω ∘ x) s₁)
              (firstLevel k W (algebraMap F Ω ∘ x) s₁ ⊔ adjoin k {b}) →
            ¬ HasFiniteDistance W (firstLevel k W (algebraMap F Ω ∘ x) s₁) b

/-- **Corollary 9.59.5, part 1, with Lemma 9.59.1** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀` with a finite distance from `K₀`. Then `(X, s₁)` is a `p`-basis of the completion of `E_{s₁}`, and so each `b` with `b ^ p ∈ E_{s₁}` that is dense over `E_{s₁}` lies in `E_{s₁}`. This is a definition of a proposition, not an axiom. It is not proved in Lean: it needs the `p`-degree of the completion (Corollary 9.24.8). -/
def CompletionRootClosed (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          ∀ b : Ω, b ^ p ∈ firstLevel k W (algebraMap F Ω ∘ x) s₁ →
            ¬ HasFiniteDistance W (firstLevel k W (algebraMap F Ω ∘ x) s₁) b →
            b ∈ firstLevel k W (algebraMap F Ω ∘ x) s₁

/-- **(AM-tame)** (Volume 9, Question 9.59.25 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀` with a finite distance from `K₀`, and let `E_{s₁}` be algebraically maximal. Let `n₀ ≥ 1` be prime to `p`, and let `y i ^ n₀ = X i`. Then `B = E_{s₁}(y) = h(k(y, s₁))` is separable-algebraically maximal. This is a definition of a proposition, not an axiom. It is open. -/
def AMTame (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          ∀ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y →
            IsSepAlgMaximal W (firstLevel k W y s₁)

/-- **(DEG-p∀)** (Volume 9, Question 9.59.26 of the handbook). Let `n₀ ≥ 1` be prime to `p`, let `y i ^ n₀ = X i`, and let `B = h(k(y, z))` be algebraically maximal. Let `(B, L, w)` be a frame, and let `℘(θ) = g` be a defect step over `L`. Then some frame `(B, L, w')` has a representative of `[g]_L` of degree `p` form with a `B`-point. This is a definition of a proposition, not an axiom. It is open. -/
def DegP (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y → ∀ z : Ω,
          IsAlgMaximal W (firstLevel k W y z) →
          ∀ (L : IntermediateField k Ω) (w : Ω), IsFrameIn W (firstLevel k W y z) L w →
            ∀ θ g : Ω, IsDefectStep W p L θ g →
              ∃ w' : Ω, IsFrameIn W (firstLevel k W y z) L w' ∧
                HasDegPPoint p (firstLevel k W y z) L w' g

/-- **Lemma 9.59.19, at a first level** (the purely inseparable half survives the tame base change, Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀`, and let `E_{s₁}` have no immediate purely inseparable extension of degree `p`. Let `n₀ ≥ 1` be prime to `p`, and let `y i ^ n₀ = X i`. Then `h(k(y, s₁))` has no immediate purely inseparable extension of degree `p`. This is a definition of a proposition, not an axiom. It is not proved in Lean: it needs the basis of Lemma 4.5.4. -/
def TamePRoot (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          HasNoImmediatePRoot W p (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          ∀ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y →
            HasNoImmediatePRoot W p (firstLevel k W y s₁)

/-- **Theorem 9.59.22, part 1** (the tame reduction, Volume 9 of the handbook). Let `s₁ ∈ N₂` satisfy (FD) and (i), and let `N₂/E_{s₁}` be separable. Then there are `n₀ ≥ 1` prime to `p`, roots `y i ^ n₀ = X i`, an element `t ∈ N₂` and a tower `L₀ ⊆ L₁ ⊆ ⋯ ⊆ Lₙ = N₂(y)` of defect steps `L_{i+1} = L_i(θ_i)`, `℘(θ_i) = g_i`. Each `L_i` is henselian and immediate over `k(y)`, and `(B, L₀, t)` is a frame with `B = h(k(y, s₁))`. This is a definition of a proposition, not an axiom. It is not proved in Lean: it needs Proposition 9.6.7 and Proposition 9.59.14. -/
def TameTower (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
            (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
          ∃ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y ∧
            ∃ t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
              ∃ (n : ℕ) (L : ℕ → IntermediateField k Ω) (θ g : ℕ → Ω),
                IsFrameIn W (firstLevel k W y s₁) (L 0) t ∧
                (∀ i < n, IsDefectStep W p (L i) (θ i) (g i) ∧
                  L (i + 1) = L i ⊔ adjoin k {θ i}) ∧
                (∀ i ≤ n, IsHenselianIn W.valuation (L i) ∧
                  IsImmediateOver W (adjoin k (Set.range y)) (L i)) ∧
                L n = henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔
                  adjoin k (Set.range y)

/-- **Proposition 9.59.20, parts 2 and 3** (steps of degree `p` form keep the first level, Volume 9 of the handbook). Let `n₀ ≥ 1` be prime to `p`, let `y i ^ n₀ = X i`, and let `L` be henselian and immediate over `k(y)`, with `z ∈ L`. Let `B = h(k(y, z))` be algebraically maximal, let `(B, L, w)` be a frame, and let `℘(θ) = g` be a defect step over `L` whose class has a representative of degree `p` form with a `B`-point. Then there is `θ'` with `θ' - θ ∈ L` such that `(B, L(θ), θ')` is a frame. This is a definition of a proposition, not an axiom. It is not proved in Lean: it is relative to Proposition 9.45.5. -/
def FrameStep (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y →
          ∀ (z : Ω) (L : IntermediateField k Ω) (w θ g : Ω), z ∈ L →
            IsHenselianIn W.valuation L → IsImmediateOver W (adjoin k (Set.range y)) L →
            IsAlgMaximal W (firstLevel k W y z) → IsFrameIn W (firstLevel k W y z) L w →
            IsDefectStep W p L θ g → HasDegPPoint p (firstLevel k W y z) L w g →
              ∃ θ' : Ω, θ' - θ ∈ L ∧ IsFrameIn W (firstLevel k W y z) (L ⊔ adjoin k {θ}) θ'

/-- **The descent to the first level** (Volume 9, the last step of the proof of Theorem 9.59.22, part 2, of the handbook). Let `s₁ ∈ N₂` satisfy (FD) and (i), and let `N₂/E_{s₁}` be separable. Let `n₀ ≥ 1` be prime to `p`, let `y i ^ n₀ = X i`, and let `N₂(y) = h(B(w))` for a t-element `w` over `B = h(k(y, s₁))`. Then (ii) holds for `s₁`. The proof in the handbook uses Lemma 4.5.4, Proposition 9.59.14 and Kuhlmann's descent along tame extensions (Theorem 2.6.8, [ER2]). This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def TameDescent (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
            (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
          ∀ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y → ∀ w : Ω,
            IsTElement W (firstLevel k W y s₁) w →
            IsHenselizationIn W.valuation (firstLevel k W y s₁ ⊔ adjoin k {w})
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔
                adjoin k (Set.range y)) →
            HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

/-- **Theorem 9.59.4, part 2** (Volume 9 of the handbook). Let `τ(F) = 2`, and let `s₁ ∈ N₂` be transcendental over `K₀`. Then the distance of `s₁` from `K₀` is finite. This is a definition of a proposition, not an axiom. It is not proved in Lean: it is relative to Lemma 9.24.16. -/
def FiniteFirstDistance (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁

/-- **Proposition 9.59.6, part 3** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀`, and let `E_{s₁}` be algebraically maximal. If `N₂ = h(k(X, s₁, s))` with `s ∈ N₂`, then `s` is good over `E_{s₁}`, so `(s₁, s)` is a henselian good pair. The proof in the handbook uses Proposition 9.48.8, part (a), which is Kaplansky's argument [Kap42, Theorem 3]. This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def GoodPairOfSecondGenerator (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          ∀ s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            IsHenselizationIn W.valuation
              (adjoin k (insert s (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
            IsGoodOver W (firstLevel k W (algebraMap F Ω ∘ x) s₁) s

/-- **A first coordinate with (i) when `τ = 2`** (Volume 9, the hypothesis of Corollary 9.59.23, part 4, and Question 9.59.28 of the handbook). Each field of cell 4 with `τ(F) = 2` has `s₁ ∈ N₂`, transcendental over `K₀`, such that `E_{s₁}` is separable-algebraically maximal and `N₂/E_{s₁}` is separable. This is a definition of a proposition, not an axiom. It is open. -/
def FirstCoordinateTauTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
        (∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) → ¬ HasTauOne k W x t₁ t₂ →
          ∃ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
            IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ∧
            IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

end Statements

/-! ### Corollary 9.59.5 and Proposition 9.59.9 -/

section FirstLevel

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Corollary 9.59.5, part 2** (condition (i) is algebraic maximality when the distance is finite, Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀` with a finite distance from `K₀`. Then `E_{s₁}` is separable-algebraically maximal if and only if it is algebraically maximal. Let `b ^ p ∈ E_{s₁}` with `E_{s₁}(b)/E_{s₁}` immediate. Lemma 9.59.2, part 2, makes `b` dense over `E_{s₁}`, and Corollary 9.59.5, part 1, with Lemma 9.59.1, gives `b ∈ E_{s₁}`. Then `isAlgMaximal_of_isSepAlgMaximal` applies. -/
theorem isAlgMaximal_firstLevel_iff (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ↔
      IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) := by
  refine ⟨fun hi => ?_, IsAlgMaximal.isSepAlgMaximal⟩
  have : CharP (firstLevel k W (algebraMap F Ω ∘ x) s₁) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have : ExpChar (firstLevel k W (algebraMap F Ω ∘ x) s₁) p := ExpChar.prime hp
  exact isAlgMaximal_of_isSepAlgMaximal hi fun b hb hI =>
    hC hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd b hb
      (hD hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hi b hb hI)

/-- **Corollary 9.59.5, part 3** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀` with a finite distance from `K₀`, and let `E_{s₁}` be separable-algebraically maximal. Then `E_{s₁}` is relatively algebraically closed in each immediate extension `M` of `E_{s₁}`, for example in `N₂`. -/
theorem mem_firstLevel_of_isImmediateOver (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    {M : IntermediateField k Ω} (hle : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤ M)
    (hI : IsImmediateOver W (firstLevel k W (algebraMap F Ω ∘ x) s₁) M) {a : Ω} (haM : a ∈ M)
    (ha : IsAlgebraic (firstLevel k W (algebraMap F Ω ∘ x) s₁) a) :
    a ∈ firstLevel k W (algebraMap F Ω ∘ x) s₁ :=
  ((isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs htr hfd).1 hi).mem_of_isImmediateOver
    hle hI haM ha

/-- **Proposition 9.59.9** (on (O), no henselian good pair has its first coordinate in `F`, Volume 9 of the handbook). Let `F` lie in (O), let `w ∈ F` and `y ∈ N₂` with `N₂ = h(K₀(ι w, y))`, and let `y` be good over `h(K₀(ι w))`. Then `F ⊆ h(B(y))` for `B = k(X, ι w)`, and `y` is good over `B`. Step A of Proposition 9.46.1, part 1, applies. If `y` is dense over `B`, then (C) holds at `ι w`. If not, `y` is a t-element over `B`, so it is transcendental, and `(w, y)` is an exchange pair, which gives (C) or a datum of Theorem 9.4.6. Both outcomes contradict Definition 9.10.15. -/
theorem not_exists_henselianGoodPair_of_isClassO (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) :
    ¬ ∃ w : F, ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      IsHenselizationIn W.valuation
        (adjoin k (insert t₂' (insert (algebraMap F Ω w) (Set.range (algebraMap F Ω ∘ x)))))
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
      IsGoodOver W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω w)) t₂' := by
  rintro ⟨w, y, hyN, hH, hg⟩
  have harch : ∀ e z : Ω, W.valuation e < 1 → z ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation z :=
    fun _ _ he hz => exists_valuation_pow_lt_of_comap_eq hW hV he hz
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  have hFN : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert y (insert (algebraMap F Ω w) (Set.range (algebraMap F Ω ∘ x))))) :=
    (T5SettingS.le_henselization W _).trans
      (hH.unique (isHenselizationIn_henselization W.valuation _)).le
  have hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (baseIn k Ω x w ⊔ adjoin k {y}) := by
    rw [T5SettingS.baseIn_eq, ← adjoin_insert_eq_sup]
    exact hFN
  have hgB : IsGoodOver W (baseIn k Ω x w) y := by
    rw [T5SettingS.baseIn_eq]
    exact (isGoodOver_henselization_iff hdim _ _).2 hg
  have hC : (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨
      IsDescentDatum k F W := by
    by_cases hfd : HasFiniteDistance W (baseIn k Ω x w) y
    · obtain ⟨hy, hdist⟩ := T5SettingS.transcendental_and_hasFiniteAlgebraicDistance harch hfd
        (hgB.resolve_left (not_not.2 hfd))
      exact closure_or_isDescentDatum_of_isExchangePair hp hW hk hV hO.1 hO.2.1
        ⟨hyN, hy, hle, Or.inl hgB, fun _ => hdist⟩
    · exact Or.inl ⟨_, isCompleteOverFirstLevelIn_of_dense hW hV hO.1 hle hfd⟩
  exact hC.elim hO.2.2.2.2.1 hO.2.2.2.2.2

end FirstLevel

/-! ### Theorem 9.59.22 and Corollary 9.59.23 -/

section Criterion

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Theorem 9.59.22, part 2** (a criterion for (ii), Volume 9 of the handbook). Let `s₁ ∈ N₂` satisfy (FD) and (i), and let `N₂/E_{s₁}` be separable. Assume (AM-tame) and (DEG-p∀). Then (ii) holds for `s₁`: `N₂ = h(k(X, s₁, s))` for some `s ∈ N₂`.

The proof follows the handbook. By Corollary 9.59.5, `E_{s₁}` is algebraically maximal. The tame reduction (part 1) gives `y`, `t` and the tower `L₀ ⊆ ⋯ ⊆ Lₙ = N₂(y)`. The base `B = h(k(y, s₁))` is separable-algebraically maximal by (AM-tame), and it has no immediate purely inseparable extension of degree `p` by Lemma 9.59.19. So `B` is algebraically maximal (`isAlgMaximal_of_isSepAlgMaximal`). By induction on `i`, each `L_i` has a frame over `B`: (DEG-p∀) gives a representative of degree `p` form with a `B`-point, and Proposition 9.59.20 carries the frame to `L_{i+1}`. At the end `N₂(y) = h(B(w))`, and the descent gives (ii). -/
theorem hasSecondGenerator_of_amTame_of_degP (hAM : AMTame.{u} p) (hDP : DegP.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p)
    (hT : TameTower.{u} p) (hS : FrameStep.{u} p) (hDe : TameDescent.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (hsep : IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)) :
    HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  have hE : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) :=
    (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs htr hfd).1 hi
  obtain ⟨n₀, y, hy, t, -, n, L, θ, g, h0, hstep, hL, hLn⟩ :=
    hT hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd hi hsep
  -- the base `B = h(k(y, s₁))` is algebraically maximal
  have hBs : IsSepAlgMaximal W (firstLevel k W y s₁) :=
    hAM hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd hE n₀ y hy
  have hBr : HasNoImmediatePRoot W p (firstLevel k W y s₁) :=
    hR hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr (hE.hasNoImmediatePRoot hp.pos) n₀ y hy
  have : CharP (firstLevel k W y s₁) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have : ExpChar (firstLevel k W y s₁) p := ExpChar.prime hp
  have hB : IsAlgMaximal W (firstLevel k W y s₁) := isAlgMaximal_of_isSepAlgMaximal hBs hBr
  have hsB : s₁ ∈ firstLevel k W y s₁ :=
    T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert _ _))
  -- the induction along the tower
  have hframe : ∀ i ≤ n, ∃ w : Ω, IsFrameIn W (firstLevel k W y s₁) (L i) w := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨t, h0⟩
    | succ i ih =>
      intro hi
      obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨hst, hLs⟩ := hstep i (Nat.lt_of_succ_le hi)
      obtain ⟨w', hw', hpt⟩ :=
        hDP hp k F Ω V W hW hk hV m x t₁ t₂ hd n₀ y hy s₁ hB (L i) w hw (θ i) (g i) hst
      obtain ⟨θ', -, hθ'⟩ := hS hp k F Ω V W hW hk hV m x t₁ t₂ hd n₀ y hy s₁ (L i) w' (θ i)
        (g i) (hw'.1 hsB) (hL i (Nat.le_of_succ_le hi)).1 (hL i (Nat.le_of_succ_le hi)).2 hB hw'
        hst hpt
      refine ⟨θ', ?_⟩
      rw [hLs]
      exact hθ'
  -- the descent to `E_{s₁}`
  obtain ⟨w, hw⟩ := hframe n le_rfl
  rw [hLn] at hw
  exact hDe hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd hi hsep n₀ y hy w hw.2.2.1 hw.2.2.2

/-- **Corollary 9.59.23, part 1** (Volume 9 of the handbook). Let `F` lie in (O2), and let `s₁ ∈ N₂` be transcendental over `K₀` with (i). Then (ii) fails for `s₁`. By Theorem 9.59.4, part 2, `s₁` satisfies (FD), so `E_{s₁}` is algebraically maximal (Corollary 9.59.5). If (ii) held, Proposition 9.59.6, part 3, would give a henselian good pair, against Corollary 9.60.7, part 2. -/
theorem not_hasSecondGenerator_of_isClassOTwo (hTA : TwoAgainstOne.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p)
    (hFD : FiniteFirstDistance.{u} p) (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ¬ HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  rintro ⟨s, hsN, hH⟩
  have hfd := hFD hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.2 s₁ hs htr
  have hE := (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hO.1.1 hs htr hfd).1 hi
  exact not_exists_termination_of_isClassOTwo hTA hp hW hk hV hO
    ⟨s₁, hs, s, hsN, hH, hG hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 s₁ hs htr hE s hsN hH⟩

/-- **Corollary 9.59.23, part 2** (Volume 9 of the handbook). Let `F` lie in (O2), and let `s₁ ∈ N₂` be transcendental over `K₀` with (i) and `N₂/E_{s₁}` separable. Then (AM-tame) or (DEG-p∀) fails. This is part 1 with Theorem 9.59.22. -/
theorem not_amTame_and_degP_of_isClassOTwo (hTA : TwoAgainstOne.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p)
    (hT : TameTower.{u} p) (hS : FrameStep.{u} p) (hDe : TameDescent.{u} p)
    (hFD : FiniteFirstDistance.{u} p) (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (hsep : IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)) :
    ¬ (AMTame.{u} p ∧ DegP.{u} p) := fun ⟨hAM, hDP⟩ =>
  not_hasSecondGenerator_of_isClassOTwo hTA hD hC hFD hG hp hW hk hV hO hs htr hi
    (hasSecondGenerator_of_amTame_of_degP hAM hDP hD hC hR hT hS hDe hp hW hk hV hO.1.1 hs htr
      (hFD hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.2 s₁ hs htr) hi hsep)

/-- **Corollary 9.59.23, part 4, the first half** (Volume 9 of the handbook). Assume that each field of cell 4 with `τ(F) = 2` has a first coordinate `s₁` with (i) and `N₂/E_{s₁}` separable, and assume (AM-tame) and (DEG-p∀). Then (TERM) holds on cell 4 for the data with `τ = 2`. Theorem 9.59.4, part 2, gives (FD), Theorem 9.59.22 gives (ii), and Proposition 9.59.6, part 3, gives a henselian good pair `(s₁, s)`. -/
theorem algebraicTypeTerminationTauTwo_of_amTame_of_degP (hQ : FirstCoordinateTauTwo.{u} p)
    (hAM : AMTame.{u} p) (hDP : DegP.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p) (hT : TameTower.{u} p)
    (hS : FrameStep.{u} p) (hDe : TameDescent.{u} p) (hFD : FiniteFirstDistance.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) : AlgebraicTypeTerminationTauTwo.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha hno hτ
  obtain ⟨s₁, hs, htr, hi, hsep⟩ := hQ hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam ha hno hτ
  have hfd := hFD hp k F Ω V W hW hk hV m x t₁ t₂ hd hτ s₁ hs htr
  obtain ⟨s, hsN, hH⟩ := hasSecondGenerator_of_amTame_of_degP hAM hDP hD hC hR hT hS hDe hp hW
    hk hV hd hs htr hfd hi hsep
  have hE := (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs htr hfd).1 hi
  exact ⟨s₁, hs, s, hsN, hH, hG hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hE s hsN hH⟩

/-- **Corollary 9.59.23, part 4** (Volume 9 of the handbook). Under the hypotheses of `algebraicTypeTerminationTauTwo_of_amTame_of_degP`, (O2) is empty (Corollary 9.60.7, part 3). -/
theorem classOTwoEmpty_of_amTame_of_degP (hTA : TwoAgainstOne.{u} p)
    (hQ : FirstCoordinateTauTwo.{u} p) (hAM : AMTame.{u} p) (hDP : DegP.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p)
    (hT : TameTower.{u} p) (hS : FrameStep.{u} p) (hDe : TameDescent.{u} p)
    (hFD : FiniteFirstDistance.{u} p) (hG : GoodPairOfSecondGenerator.{u} p) :
    ClassOTwoEmpty.{u} p :=
  classOTwoEmpty_of_algebraicTypeTerminationTauTwo hTA
    (algebraicTypeTerminationTauTwo_of_amTame_of_degP hQ hAM hDP hD hC hR hT hS hDe hFD hG)

end Criterion

end T5FirstLevel

end Singularity
