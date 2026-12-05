/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FirstLevel
import Singularity.Valuation.T5TermSepHR
import Singularity.Valuation.T5FarFirstCoordinate
import Singularity.Valuation.T5StepCriterion

/-!
# (SEP) on cell 2: separable towers over a maximal first level, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Section 9.76 of the handbook (Volume 9), "(SEP) on cell 2: separable towers over a maximal first level".

We use the setting of `Singularity.T5FirstLevel`: `X = ι(x)`, `N₂ = h(F)`, the first level `E_s = h(k(X, s))` (`firstLevel`), the conditions (FD), (i) and the separability of `N₂/E_{s₁}` (`IsSeparableOverFirstLevel`), tame roots `y i ^ n₀ = X i` (`IsTameRoots`) and frames `(B, L, w)` (`IsFrameIn`).

## Main definitions

* `IsDefectTower`: a tower `L₀ ⊆ ⋯ ⊆ Lₙ = top` of defect steps `L_{i+1} = L_i(θ_i)`, `℘(θ_i) = g_i`, over the base `B`, with a frame `(B, L₀, t)`, as in Theorem 9.59.22, part 1, and Theorem 9.76.3, part 2.
* `DegPTower`: the condition (DEG-p) for one tower, in the form of Theorem 9.59.22, part 2, and Theorem 9.76.3, part 4.

## Main results

* `isAlgMaximal_tameBase`: Theorem 9.76.3, part 3. The base `B = h(k(y, s₁))` is algebraically maximal.
* `exists_tElement_top`: the induction of the proof of Theorem 9.76.3, part 4. (DEG-p) for a tower gives `top = h(B(w))` for a t-element `w` over `B`.
* `hasSecondGenerator_of_degPTower`: Theorem 9.76.3, part 4. (DEG-p) for one tower of `L` gives `L = h(k(X, s₁, s))` with `s ∈ L`.
* `hasSecondGenerator_of_degP`: Theorem 9.76.3, part 4, with a positive answer to Question 9.59.26 (`DegP`).
* `isAlgMaximal_firstLevel_one`, `firstCoordinate_one` and `hasSecondGenerator_one_of_degP`: Corollary 9.76.4, parts 1 to 4. If `N₁ = h(k(X, ι t₁))` is separable-algebraically maximal and `λ₁ < ∞`, then `s₁ = ι t₁` works for every `L`.
* `separableCellTwo_of_firstCoordinateCellTwo`: Corollary 9.76.6, part 1. (S1) on cell 2 and Question 9.59.26 give `SeparableCellTwo`. The (SEP) half of Corollary 9.76.6, part 2, is a special case of it. The (TERM) half is `algebraicTypeTerminationTauTwo_of_amTame_of_degP` of `Singularity.T5FirstLevel`.
* `algebraicTypeTerminationClassOTauOne_of_degP`: Corollary 9.76.6, part 4. (S1) on the fields of (O) with `τ = 1` and Question 9.59.26 give `AlgebraicTypeTerminationClassOTauOne`.
* `goodPair_of_degPTower`: Theorem 9.75.18, in the form with (DEG-p) for one tower. (FIRST) and (DEG-p) for a tower of Theorem 9.59.22, part 1, give a henselian good pair, which is the conclusion of (TERM) at the field. Theorem 9.75.2 with Proposition 9.70.9 turns (TOWER) into (DEG-p) for the tower. That link is not formalized, because the frames of `Singularity.T5StepCriterion` are abstract.
* `le_of_forall_ne`, `mem_values_of_not_attained` and `eq_one_or_eq_of_dvd_pow`: the arithmetic of the proof of Lemma 9.76.7, part 3.

## The named statements

Each is a definition of a proposition, not an axiom, and each is a hypothesis of the results that use it.

* `SeparableTameTower`: Theorem 9.76.3, parts 1 and 2 (the tame reduction for a finite, separable, immediate `L ⊇ N₂`).
* `SeparableDescent`: Proposition 9.50.13, the descent of the proof of Theorem 9.76.3, part 4.
* `FirstLevelOneSeparable`: Corollary 9.76.4, part 2, the separability of `N₂/N₁`.
* `FirstCoordinateCellTwo`: (S1) on cell 2 with `λ₁ < ∞`, a positive answer to Question 9.76.10. It is open.
* `FirstCoordinateClassOTauOne`: (S1) on the fields of (O) with `τ = 1`, the hypothesis of Corollary 9.76.6, part 4. It is open.

The results also use the named statements `AMTame` (Question 9.59.25, which the handbook answers in Corollary 9.70.4), `DegP` (Question 9.59.26, open), `DenseImmediateRoot`, `CompletionRootClosed`, `TamePRoot`, `TameTower`, `FrameStep`, `TameDescent` and `GoodPairOfSecondGenerator` of `Singularity.T5FirstLevel`.

## What is not proved

* Target T5 is not proved. (SEP), (TERM)`_{τ=2}` and (TERM)`_{(O),τ=1}` are not proved: they are reduced to the named statements above.
* Remark 9.76.1, Proposition 9.76.2, Example 9.76.5, Remarks 9.76.8 and 9.76.9 and the claim of Corollary 9.76.4, part 1, that the data lie in cell 2 are not formalized.
* Lemma 9.76.7, parts 1 and 2 (Proposition 9.25.6), and the basis argument of part 3 are not formalized. Only its arithmetic is.

## References

* The handbook, Volume 9, Section 9.76 (Theorem 9.76.3, Corollaries 9.76.4 and 9.76.6, Lemma 9.76.7 and Question 9.76.10), and Section 9.75, Theorem 9.75.18.
* The sep research notes and the referee report on them.
* The plan of Target T5 (issue #678).
-/

universe u

open IntermediateField Polynomial

namespace Singularity

namespace T5SeparableCellTwo

open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO T5HenselDescent
  T5TermSepHR T5FirstLevel

/-! ### Towers of defect steps -/

section Towers

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)

/-- **A tower of defect steps over `B`** (Theorem 9.59.22, part 1, and Theorem 9.76.3, part 2, of the handbook). `(B, L₀, t)` is a frame, `L_{i+1} = L_i(θ_i)` with `℘(θ_i) = g_i` a defect step for `i < n`, each `L_i` is henselian and immediate over `k(Y)`, and `Lₙ = top`. -/
def IsDefectTower (p : ℕ) (B : IntermediateField k Ω) {m : ℕ} (Y : Fin m → Ω) (t : Ω) (n : ℕ)
    (L : ℕ → IntermediateField k Ω) (θ g : ℕ → Ω) (top : IntermediateField k Ω) : Prop :=
  IsFrameIn W B (L 0) t ∧
    (∀ i < n, IsDefectStep W p (L i) (θ i) (g i) ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) ∧
    (∀ i ≤ n, IsHenselianIn W.valuation (L i) ∧ IsImmediateOver W (adjoin k (Set.range Y)) (L i)) ∧
    L n = top

/-- **(DEG-p) for one tower** (Theorem 9.59.22, part 2, and Theorem 9.76.3, part 4, of the handbook). At each step `i < n`, if `(B, L_i, w)` is a frame, then some frame `(B, L_i, w')` has a representative of `[g_i]_{L_i}` of degree `p` form with a `B`-point. -/
def DegPTower (p : ℕ) (B : IntermediateField k Ω) (n : ℕ) (L : ℕ → IntermediateField k Ω)
    (g : ℕ → Ω) : Prop :=
  ∀ i < n, ∀ w : Ω, IsFrameIn W B (L i) w →
    ∃ w' : Ω, IsFrameIn W B (L i) w' ∧ HasDegPPoint p B (L i) w' (g i)

end Towers

/-! ### The named statements -/

section Statements

/-- **Theorem 9.76.3, parts 1 and 2** (the tame reduction for a separable extension, Volume 9 of the handbook). Let `s₁ ∈ N₂` satisfy (FD) and (i), and let `N₂/E_{s₁}` be separable. Let `L ⊇ N₂` be finite, separable and immediate. Then there are `n₀ ≥ 1` prime to `p`, roots `y i ^ n₀ = X i`, an element `t ∈ N₂` and a tower of defect steps over `B = h(k(y, s₁))` with the top `L(y)`. The proof in the handbook is the proof of Theorem 9.59.22, part 1, with `N₂` replaced by `L`: Propositions 9.6.7 and 9.59.14 and Lemmas 4.5.4 and 9.6.1. This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def SeparableTameTower (p : ℕ) : Prop :=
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
          ∀ (L : IntermediateField k Ω)
            (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
            FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
              ↥(extendScalars hle) →
            Algebra.IsSeparable
              ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
              ↥(extendScalars hle) →
            IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
              L →
            ∃ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y ∧
              ∃ t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
                ∃ (n : ℕ) (L' : ℕ → IntermediateField k Ω) (θ g : ℕ → Ω),
                  IsDefectTower W p (firstLevel k W y s₁) y t n L' θ g (L ⊔ adjoin k (Set.range y))

/-- **Proposition 9.50.13, the descent of Theorem 9.76.3, part 4** (Volume 9 of the handbook). Let `s₁ ∈ N₂` satisfy (FD) and (i), let `N₂/E_{s₁}` be separable, and let `L ⊇ N₂` be finite, separable and immediate. Let `y i ^ n₀ = X i` with `n₀` prime to `p`, and let `L(y) = h(B(w))` for a t-element `w` over `B = h(k(y, s₁))`. Then `L = h(k(X, s₁, s))` for some `s ∈ L`. The proof in the handbook uses Kuhlmann's Theorem 2.6.8 [ER2]. This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def SeparableDescent (p : ℕ) : Prop :=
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
          ∀ (L : IntermediateField k Ω)
            (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
            FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
              ↥(extendScalars hle) →
            Algebra.IsSeparable
              ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
              ↥(extendScalars hle) →
            IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
              L →
            ∀ (n₀ : ℕ) (y : Fin m → Ω), IsTameRoots p n₀ (algebraMap F Ω ∘ x) y → ∀ w : Ω,
              IsTElement W (firstLevel k W y s₁) w →
              IsHenselizationIn W.valuation (firstLevel k W y s₁ ⊔ adjoin k {w})
                (L ⊔ adjoin k (Set.range y)) →
              HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁ L

/-- **Corollary 9.76.4, part 2, the separability** (Volume 9 of the handbook). Let `λ₁ < ∞`, and let `N₁ = h(k(X, ι t₁))` be separable-algebraically maximal. Then `N₂/N₁` is separable, because `N₂` is the henselization of `N₁(ι t₂)`. This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def FirstLevelOneSeparable (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) →
        IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)
          (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

/-- **(S1) on cell 2** (Volume 9, Question 9.76.10 of the handbook). Let the data be data of T5-R in cell 2 with `λ₁ < ∞`. Then some `s₁ ∈ N₂`, transcendental over `K₀`, satisfies (FD) and (i), and `N₂/E_{s₁}` is separable. This is a definition of a proposition, not an axiom. It is open. -/
def FirstCoordinateCellTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        HasTranscendentalApproximationType W (henselization W.valuation (baseIn k Ω x t₁))
          (algebraMap F Ω t₂) →
        ∃ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
          IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ∧
          IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
            (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

/-- **(S1) on the fields of (O) with `τ = 1`** (Volume 9, the hypothesis of Corollary 9.76.6, part 4, of the handbook). Each field of (O) with `τ(F) = 1` has `s₁ ∈ N₂`, transcendental over `K₀`, with (FD) and (i), such that `N₂/E_{s₁}` is separable. This is a definition of a proposition, not an axiom. It is open. The same statement for all data of T5-R in cell 4 with `τ = 1` together with Question 9.59.26 is refuted by the field `F_ex` (Corollary 9.76.6, the paragraph after the proof). -/
def FirstCoordinateClassOTauOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ → HasTauOne k W x t₁ t₂ →
        ∃ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
          IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ∧
          IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
            (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

end Statements

/-! ### Theorem 9.76.3 -/

section Tower

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Theorem 9.76.3, part 3** (Volume 9 of the handbook). Let `s₁ ∈ N₂` satisfy (FD) and (i), and let `y i ^ n₀ = X i` with `n₀` prime to `p`. Then `B = h(k(y, s₁))` is algebraically maximal. By Corollary 9.59.5, `E_{s₁}` is algebraically maximal. (AM-tame) makes `B` separable-algebraically maximal, Lemma 9.59.19 gives no immediate purely inseparable extension of degree `p`, and `isAlgMaximal_of_isSepAlgMaximal` applies. -/
theorem isAlgMaximal_tameBase (hAM : AMTame.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) {n₀ : ℕ} {y : Fin m → Ω}
    (hy : IsTameRoots p n₀ (algebraMap F Ω ∘ x) y) : IsAlgMaximal W (firstLevel k W y s₁) := by
  have hE := (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs htr hfd).1 hi
  have hBs : IsSepAlgMaximal W (firstLevel k W y s₁) :=
    hAM hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd hE n₀ y hy
  have hBr : HasNoImmediatePRoot W p (firstLevel k W y s₁) :=
    hR hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr (hE.hasNoImmediatePRoot hp.pos) n₀ y hy
  have : CharP (firstLevel k W y s₁) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have : ExpChar (firstLevel k W y s₁) p := ExpChar.prime hp
  exact isAlgMaximal_of_isSepAlgMaximal hBs hBr

/-- **The induction of the proof of Theorem 9.76.3, part 4** (Volume 9 of the handbook). Let `B = h(k(y, z))` be algebraically maximal, and let a tower of defect steps over `B` satisfy (DEG-p). Then each `L_i` has a frame over `B`: the base is `(B, L₀, t)`, and Proposition 9.59.20 (`FrameStep`) carries a frame with a representative of degree `p` form to `L_{i+1}`. At the top, `top = h(B(w))` for a t-element `w` over `B`. -/
theorem exists_tElement_top (hS : FrameStep.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {n₀ : ℕ}
    {y : Fin m → Ω} (hy : IsTameRoots p n₀ (algebraMap F Ω ∘ x) y) {z : Ω}
    (hB : IsAlgMaximal W (firstLevel k W y z)) {t : Ω} {n : ℕ} {L : ℕ → IntermediateField k Ω}
    {θ g : ℕ → Ω} {top : IntermediateField k Ω}
    (htow : IsDefectTower W p (firstLevel k W y z) y t n L θ g top)
    (hDP : DegPTower W p (firstLevel k W y z) n L g) :
    ∃ w : Ω, IsTElement W (firstLevel k W y z) w ∧
      IsHenselizationIn W.valuation (firstLevel k W y z ⊔ adjoin k {w}) top := by
  obtain ⟨h0, hstep, hL, hLn⟩ := htow
  have hzB : z ∈ firstLevel k W y z :=
    T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert _ _))
  have hframe : ∀ i ≤ n, ∃ w : Ω, IsFrameIn W (firstLevel k W y z) (L i) w := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨t, h0⟩
    | succ i ih =>
      intro hi
      obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨hst, hLs⟩ := hstep i (Nat.lt_of_succ_le hi)
      obtain ⟨w', hw', hpt⟩ := hDP i (Nat.lt_of_succ_le hi) w hw
      obtain ⟨θ', -, hθ'⟩ := hS hp k F Ω V W hW hk hV m x t₁ t₂ hd n₀ y hy z (L i) w' (θ i)
        (g i) (hw'.1 hzB) (hL i (Nat.le_of_succ_le hi)).1 (hL i (Nat.le_of_succ_le hi)).2 hB hw'
        hst hpt
      refine ⟨θ', ?_⟩
      rw [hLs]
      exact hθ'
  obtain ⟨w, hw⟩ := hframe n le_rfl
  rw [hLn] at hw
  exact ⟨w, hw.2.2.1, hw.2.2.2⟩

/-- A positive answer to Question 9.59.26 (`DegP`) gives (DEG-p) for each tower over an algebraically maximal base `h(k(y, z))`. -/
theorem degPTower_of_degP (hDP : DegP.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {n₀ : ℕ} {y : Fin m → Ω}
    (hy : IsTameRoots p n₀ (algebraMap F Ω ∘ x) y) {z : Ω}
    (hB : IsAlgMaximal W (firstLevel k W y z)) {t : Ω} {n : ℕ} {L : ℕ → IntermediateField k Ω}
    {θ g : ℕ → Ω} {top : IntermediateField k Ω}
    (htow : IsDefectTower W p (firstLevel k W y z) y t n L θ g top) :
    DegPTower W p (firstLevel k W y z) n L g :=
  fun i hi w hw =>
    hDP hp k F Ω V W hW hk hV m x t₁ t₂ hd n₀ y hy z hB (L i) w hw (θ i) (g i) (htow.2.1 i hi).1

/-- **Theorem 9.76.3, part 4** (separable towers over a maximal first level, Volume 9 of the handbook). Let `s₁ ∈ N₂` satisfy (FD) and (i), let `N₂/E_{s₁}` be separable, and let `L ⊇ N₂` be finite, separable and immediate. If a tower of Theorem 9.76.3, part 2, for `L` satisfies (DEG-p), then `L = h(k(X, s₁, s))` for some `s ∈ L`. -/
theorem hasSecondGenerator_of_degPTower (hAM : AMTame.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p) (hS : FrameStep.{u} p)
    (hDe : SeparableDescent.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (hsep : IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
    {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (hsepL : Algebra.IsSeparable
      ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ↥(extendScalars hle))
    (himm : IsImmediateOver W
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) L)
    {n₀ : ℕ} {y : Fin m → Ω} (hy : IsTameRoots p n₀ (algebraMap F Ω ∘ x) y) {t : Ω} {n : ℕ}
    {L' : ℕ → IntermediateField k Ω} {θ g : ℕ → Ω}
    (htow : IsDefectTower W p (firstLevel k W y s₁) y t n L' θ g (L ⊔ adjoin k (Set.range y)))
    (hDP : DegPTower W p (firstLevel k W y s₁) n L' g) :
    HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁ L := by
  obtain ⟨w, hw, hH⟩ := exists_tElement_top hS hp hW hk hV hd hy
    (isAlgMaximal_tameBase hAM hD hC hR hp hW hk hV hd hs htr hfd hi hy) htow hDP
  exact hDe hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd hi hsep L hle hfin hsepL himm n₀ y
    hy w hw hH

/-- **Theorem 9.76.3, part 4, with Question 9.59.26** (Volume 9 of the handbook). Under the hypotheses of `hasSecondGenerator_of_degPTower`, a positive answer to Question 9.59.26 gives (DEG-p) for the tower of part 2, so `L = h(k(X, s₁, s))` for some `s ∈ L`. -/
theorem hasSecondGenerator_of_degP (hAM : AMTame.{u} p) (hDP : DegP.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p)
    (hT : SeparableTameTower.{u} p) (hS : FrameStep.{u} p) (hDe : SeparableDescent.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (hsep : IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
    {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (hsepL : Algebra.IsSeparable
      ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ↥(extendScalars hle))
    (himm : IsImmediateOver W
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) L) :
    HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁ L := by
  obtain ⟨n₀, y, hy, t, -, n, L', θ, g, htow⟩ :=
    hT hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd hi hsep L hle hfin hsepL himm
  exact hasSecondGenerator_of_degPTower hAM hD hC hR hS hDe hp hW hk hV hd hs htr hfd hi hsep hle
    hfin hsepL himm hy htow (degPTower_of_degP hDP hp hW hk hV hd hy
      (isAlgMaximal_tameBase hAM hD hC hR hp hW hk hV hd hs htr hfd hi hy) htow)

/-- **Theorem 9.75.18, with (DEG-p) for one tower** (the route, Volume 9 of the handbook). Let `s₁ ∈ N₂` satisfy (FIRST): (FD), (i) and `N₂/E_{s₁}` separable. Let a tower of Theorem 9.59.22, part 1, satisfy (DEG-p). Then `N₂ = h(k(X, s₁, s))` for some `s ∈ N₂` that is good over `E_{s₁}`: a henselian good pair, which is the conclusion of (TERM) at the field. In the handbook, (TOWER) gives (DEG-p) for the tower by Theorem 9.75.2 and Proposition 9.70.9; that link is not formalized here. -/
theorem goodPair_of_degPTower (hAM : AMTame.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p) (hS : FrameStep.{u} p)
    (hDe : TameDescent.{u} p) (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (hsep : IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
    {n₀ : ℕ} {y : Fin m → Ω} (hy : IsTameRoots p n₀ (algebraMap F Ω ∘ x) y) {t : Ω} {n : ℕ}
    {L : ℕ → IntermediateField k Ω} {θ g : ℕ → Ω}
    (htow : IsDefectTower W p (firstLevel k W y s₁) y t n L θ g
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ⊔
        adjoin k (Set.range y)))
    (hDP : DegPTower W p (firstLevel k W y s₁) n L g) :
    ∃ s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      IsHenselizationIn W.valuation
        (adjoin k (insert s (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
      IsGoodOver W (firstLevel k W (algebraMap F Ω ∘ x) s₁) s := by
  obtain ⟨w, hw, hH⟩ := exists_tElement_top hS hp hW hk hV hd hy
    (isAlgMaximal_tameBase hAM hD hC hR hp hW hk hV hd hs htr hfd hi hy) htow hDP
  obtain ⟨s, hsN, hH'⟩ :=
    hDe hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hfd hi hsep n₀ y hy w hw hH
  have hE := (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs htr hfd).1 hi
  exact ⟨s, hsN, hH', hG hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hE s hsN hH'⟩

end Tower

/-! ### Corollary 9.76.4: a maximal first level -/

section FirstLevelOne

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- The element `ι t₁` lies in `N₂`. -/
theorem one_mem_henselization (W : ValuationSubring Ω) (t₁ : F) :
    algebraMap F Ω t₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
  T5SettingS.le_henselization W _ (AlgHom.mem_fieldRange.2 ⟨t₁, rfl⟩)

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **Corollary 9.76.4, part 2, without the separability** (Volume 9 of the handbook). If `λ₁ < ∞`, then `s₁ = ι t₁` lies in `N₂`, it is transcendental over `K₀`, and it satisfies (FD). -/
theorem firstCoordinate_one_aux (hW : W.comap (algebraMap F Ω) = V)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) :
    algebraMap F Ω t₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₁) ∧
      HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₁) := by
  refine ⟨one_mem_henselization W t₁, T5FarFirstCoordinate.transcendental_one hd, ?_⟩
  have h := T5Exchange.hasFiniteDistance_map (k := k) (Ω := Ω) hW hlam
  rwa [T5Exchange.map_adjoin_range] at h

/-- **Corollary 9.76.4, part 1, the maximality** (Volume 9 of the handbook). Let `λ₁ < ∞`, and let `N₁ = h(k(X, ι t₁))` be separable-algebraically maximal. Then `N₁` is algebraically maximal (Corollary 9.59.5, part 2, with `s₁ = ι t₁`). -/
theorem isAlgMaximal_firstLevel_one (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁))) :
    IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) := by
  obtain ⟨hs, htr, hfd⟩ := firstCoordinate_one_aux hW hd hlam
  exact (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs htr hfd).1 hi

/-- **Corollary 9.76.4, part 2** (Volume 9 of the handbook). Let `λ₁ < ∞`, and let `N₁` be separable-algebraically maximal. Then `s₁ = ι t₁` lies in `N₂`, it is transcendental over `K₀`, it satisfies (FD) and (i), and `N₂/N₁` is separable. -/
theorem firstCoordinate_one (hP : FirstLevelOneSeparable.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁))) :
    algebraMap F Ω t₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₁) ∧
      HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₁) ∧
      IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) ∧
      IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  obtain ⟨hs, htr, hfd⟩ := firstCoordinate_one_aux hW hd hlam
  exact ⟨hs, htr, hfd, hi, hP hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam hi⟩

/-- **Corollary 9.76.4, parts 3 and 4** (Volume 9 of the handbook). Let `λ₁ < ∞`, and let `N₁` be separable-algebraically maximal. If Question 9.59.26 has a positive answer, then each finite, separable, immediate `L ⊇ N₂` is `h(k(X, ι t₁, s))` for some `s ∈ L`. So (SEP) holds for `F` with `t₁' = ι t₁` for every `L`. -/
theorem hasSecondGenerator_one_of_degP (hP : FirstLevelOneSeparable.{u} p) (hAM : AMTame.{u} p)
    (hDP : DegP.{u} p) (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p)
    (hR : TamePRoot.{u} p) (hT : SeparableTameTower.{u} p) (hS : FrameStep.{u} p)
    (hDe : SeparableDescent.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)))
    {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (hsepL : Algebra.IsSeparable
      ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ↥(extendScalars hle))
    (himm : IsImmediateOver W
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) L) :
    HasSecondGenerator k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) L := by
  obtain ⟨hs, htr, hfd, -, hsep⟩ := firstCoordinate_one hP hp hW hk hV hd hlam hi
  exact hasSecondGenerator_of_degP hAM hDP hD hC hR hT hS hDe hp hW hk hV hd hs htr hfd hi hsep
    hle hfin hsepL himm

end FirstLevelOne

/-! ### Corollary 9.76.6: the reduction of (SEP) -/

/-- **Corollary 9.76.6, part 1** (the reduction of (SEP), Volume 9 of the handbook). Assume (S1) on cell 2 (Question 9.76.10) and a positive answer to Question 9.59.26. Then (SEP) holds on cell 2. For each `L`, Theorem 9.76.3, part 4, gives `L = h(k(X, s₁, s))`, so `t₁' = s₁` and `t₂' = s`. -/
theorem separableCellTwo_of_firstCoordinateCellTwo {p : ℕ} (hQ : FirstCoordinateCellTwo.{u} p)
    (hAM : AMTame.{u} p) (hDP : DegP.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p) (hT : SeparableTameTower.{u} p)
    (hS : FrameStep.{u} p) (hDe : SeparableDescent.{u} p) : SeparableCellTwo.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam htt L hle hfin hsepL himm
  obtain ⟨s₁, hs, htr, hfd, hi, hsep⟩ := hQ hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam htt
  obtain ⟨s, hsL, hH⟩ := hasSecondGenerator_of_degP hAM hDP hD hC hR hT hS hDe hp hW hk hV hd hs
    htr hfd hi hsep hle hfin hsepL himm
  exact ⟨s₁, hle hs, s, hsL, hH⟩

/-- **Corollary 9.76.6, part 4** (`τ = 1`, on (O), Volume 9 of the handbook). Assume (S1) on the fields of (O) with `τ = 1` and a positive answer to Question 9.59.26. Then (TERM)`_{(O),τ=1}` holds. Theorem 9.59.22 gives `N₂ = h(k(X, s₁, s))`, and Proposition 9.59.6, part 3, makes `s` good over `E_{s₁}`. -/
theorem algebraicTypeTerminationClassOTauOne_of_degP {p : ℕ}
    (hQ : FirstCoordinateClassOTauOne.{u} p) (hAM : AMTame.{u} p) (hDP : DegP.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p)
    (hT : TameTower.{u} p) (hS : FrameStep.{u} p) (hDe : TameDescent.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
  obtain ⟨s₁, hs, htr, hfd, hi, hsep⟩ := hQ hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ
  obtain ⟨s, hsN, hH⟩ := hasSecondGenerator_of_amTame_of_degP hAM hDP hD hC hR hT hS hDe hp hW
    hk hV hO.1 hs htr hfd hi hsep
  have hE := (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hO.1 hs htr hfd).1 hi
  exact ⟨s₁, hs, s, hsN, hH, hG hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 s₁ hs htr hE s hsN hH⟩

/-! ### Lemma 9.76.7: the arithmetic of part 3 -/

section Dependent

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {L : Subfield Ω}

/-- **The step of the proof of Lemma 9.76.7, part 3** (Volume 9 of the handbook). Let `b₀ ∈ L`, and let `ν(η - b₀)` be no value `ν(y)` with `y ∈ L`. Then `ν(η - c) ≤ ν(η - b₀)` for each `c ∈ L`: the distance of `η` from `L` is attained at `b₀`. The reason is that `ν(b₀ - c)` and `ν(η - b₀)` differ, so `ν(η - c)` is their minimum. -/
theorem le_of_forall_ne {η b₀ : Ω} (hb : b₀ ∈ L) (hμ : ∀ y ∈ L, ν y ≠ ν (η - b₀)) {c : Ω}
    (hc : c ∈ L) : ν (η - c) ≤ ν (η - b₀) := by
  have h : η - c = (η - b₀) + (b₀ - c) := by ring
  rw [h, AddValuation.map_add_of_distinct_val ν (hμ _ (sub_mem hb hc)).symm]
  exact min_le_left _ _

/-- **Lemma 9.76.7, part 3, the contrapositive** (Volume 9 of the handbook). If the distance of `η` from `L` is not attained, then for each `b₀ ∈ L` the value `ν(η - b₀)` is a value `ν(y)` with `y ∈ L`. In the proof of the handbook this excludes the ramification index `e = p`, where `ν(η - b₀)` would lie outside `ν(L^×)`. -/
theorem mem_values_of_not_attained {η : Ω}
    (hna : ∀ b ∈ L, ∃ c ∈ L, ν (η - b) < ν (η - c)) {b₀ : Ω} (hb : b₀ ∈ L) :
    ∃ y ∈ L, ν y = ν (η - b₀) := by
  by_contra h
  push Not at h
  obtain ⟨c, hc, hlt⟩ := hna b₀ hb
  exact (le_of_forall_ne hb h hc).not_gt hlt

/-- **Lemma 9.76.7, part 3, the ramification index** (Volume 9 of the handbook). A power `e` of the prime `p` with `e ≤ p` is `1` or `p`. -/
theorem eq_one_or_eq_of_dvd_pow {p e k : ℕ} (hp : p.Prime) (he : e ∣ p ^ k) (hle : e ≤ p) :
    e = 1 ∨ e = p := by
  obtain ⟨r, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 he
  rcases r with _ | _ | r
  · exact Or.inl (pow_zero p)
  · exact Or.inr (pow_one p)
  · exfalso
    have h2 : p ^ 2 ≤ p ^ (r + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have hsq : p ^ 2 = p * p := sq p
    have := hp.two_le
    nlinarith

end Dependent

end T5SeparableCellTwo

end Singularity
