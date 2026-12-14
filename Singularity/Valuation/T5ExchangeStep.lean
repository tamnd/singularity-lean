/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExactDistance
import Singularity.Valuation.T5SettingSRoot

/-!
# The steps of the exchange of Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It formalizes Definition 9.5.51 (the exchange) of Volume 9 of the handbook, it proves Theorem 9.5.52, parts 1 to 3, in the form that the existing Lean Setting S allows, and it proves Corollary 9.5.53 for a step of an exchange with only the algebraic point condition `hT` (Proposition 9.5.43, part 1) as a hypothesis on the created generator.

All fields are intermediate fields of an algebraically closed field `Ω` with a valuation subring `W`. The values are in multiplicative notation. So the additive statement `ν(η - c) = ν(t - c) < ν(t - η)` is `W.valuation (η - c) = W.valuation (t - c)` and `W.valuation (t - η) < W.valuation (t - c)`. The field `K₀ = k(x)` is an arbitrary intermediate field `K₀`, and the field `F^h` is an intermediate field `Fh`. For an element `b` the field `K₀(b)` is `genField K₀ b`. The henselization `N(U)` of a field `U` inside `F^h` is `Singularity.henselization W.valuation U`, the henselization of `U` in `Ω`.

1. **The exchange** (Definition 9.5.51). A pointed state `(u, v)` has `u` and `v` transcendental over `K₀`, and `Fh` is a henselization of `K₀(u) K₀(v)` (`IsPointedState`). A start is a pointed state `(t₁ - d₁, t₂ - d₂)` with `d₁, d₂ ∈ K₀` (`IsStart`). The conditions (i) to (iii) of a step with the base generator `y`, the element `t`, the pseudo Cauchy sequence `c`, the polynomials `g` and `P` and the created generator `η` are `IsExchangeStep`: Setting S (`Singularity.T5SettingS.SettingS`) holds for `K₀(y)`, `t`, `c` and `g`, the polynomial `P` over `K₀` is monic with `g = P(X) - y`, and `η ∈ Fh` is a root of `g`. A step on side 1 from `(u, v)` has `y = u` and `t = v`, and it goes to `(η, v)`. A step on side 2 has `y = v` and `t = u`, and it goes to `(u, η)` (`IsStep`). An exchange is a finite or infinite sequence of steps from a start (`IsExchange`). It can be alternating (`IsAlternating`), and a finite alternating exchange can stop (`Stops`).
2. **The step is a move** (Theorem 9.5.52, part 1). The created generator `η` has `P(η) = y`, so `y ∈ K₀(η)` (`IsExchangeStep.mem_genField_root`) and `K₀(η) = K₀(y)(η)` (`IsExchangeStep.genField_root_eq`). If `y` is transcendental over `K₀`, then so is `η` (`IsExchangeStep.transcendental_root`). By Proposition 3.59.4, part 3, `g` is irreducible over `N(K₀(y))` of degree at least `2`, so `g` is the minimal polynomial of `η` over `N(K₀(y))` (`IsExchangeStep.minpoly_eq`) and `η ∉ N(K₀(y))` (`IsExchangeStep.not_mem_henselization`). The end of a step from a pointed state is a pointed state (`IsStep.isPointedState_end`).
3. **The step keeps the distances** (Theorem 9.5.52, part 2). For each `d ∈ N(K₀(y))` we have `W.valuation (η - d) = W.valuation (t - d)` and `W.valuation (t - η) < W.valuation (t - d)` (`IsExchangeStep.valuation_sub_eq`, `IsExchangeStep.valuation_sub_root_lt`). This is Proposition 3.59.4, part 4, in Lean (`Singularity.T5SettingS.SettingS.valuation_sub_eq_of_mem_henselization`). In particular `η` and `t` have the same distances to `K₀` (`IsExchangeStep.valuation_sub_eq_of_mem`). So `η` has no best approximation in `N(K₀(y))` (`IsExchangeStep.hasNoBestApprox`).
4. **The exchange keeps the distances** (Theorem 9.5.52, part 3). After each step the two generators of the pointed state have the distances of the element `e₁` of the first step to `K₀` (`IsExchange.valuation_sub_eq_firstElement`), and the same value as `e₁` (`IsExchange.valuation_eq_firstElement`).
5. **Affine isoclinic steps** (Corollary 9.5.53). Let a step have `A(η) = y - c₀` for an isoclinic additive polynomial `A` with its coefficients in `K₀` and `c₀ ∈ K₀`. Then the step is an isoclinic move over `N(K₀(y))` (`IsExchangeStep.isIsoclinicMove`). If `y` and `t` have the same distances to `K₀`, then part 2 gives the hypothesis `hsame` of `Singularity.T5Isoclinic.IsIsoclinicMove.isGLB_one`, and the distance of `y` to `K₀` is `0` (`IsExchangeStep.isGLB_one`, `IsExchangeStep.isGLB_one_of_map_eq`). For a step of an exchange other than the first, part 3 gives this condition, so `dist(e₁, K₀) = 0` (`IsExchange.isGLB_one`, `IsExchange.isGLB_one_firstElement`).

## Main results

* `IsPointedState`, `IsStart`, `IsExchangeStep`, `IsStep`, `IsExchange`, `IsAlternating` and `Stops`: Definition 9.5.51, parts 1 to 4.
* `IsExchangeStep.genField_root_eq`, `IsExchangeStep.transcendental_root`, `IsExchangeStep.irreducible`, `IsExchangeStep.two_le_natDegree`, `IsExchangeStep.minpoly_eq`, `IsExchangeStep.not_mem_henselization` and `IsStep.isPointedState_end`: Theorem 9.5.52, part 1.
* `IsExchangeStep.valuation_sub_eq`, `IsExchangeStep.valuation_sub_root_lt` and `IsExchangeStep.valuation_sub_eq_of_mem`: Theorem 9.5.52, part 2.
* `IsStep.valuation_sub_eq_element`, `IsExchange.valuation_sub_eq_firstElement` and `IsExchange.valuation_eq_firstElement`: Theorem 9.5.52, part 3.
* `IsExchangeStep.isIsoclinicMove`, `IsExchangeStep.isGLB_one`, `IsExchangeStep.isGLB_one_of_map_eq`, `IsExchangeStep.eval_ne_of_not_isGLB`, `IsExchange.isGLB_one` and `IsExchange.isGLB_one_firstElement`: Corollary 9.5.53.

## The choices

* Condition (i) asks Setting S in the Lean form `Singularity.T5SettingS.SettingS`. This form has parts 2 to 4 of Definition 3.59.1 and an archimedean value group. Part 1 of Definition 3.59.1 (the residue field, the function fields and the property M of the base) is in `Singularity.T5SettingS.FullSettingS`, and the results of this file do not use it. So `IsExchangeStep` asks only `SettingS`. A step with `FullSettingS` gives a step by `FullSettingS.toSettingS`.
* The handbook writes `g = P(X) - u` as an equality of polynomials over `U`. The file states it as `g(z) = P(z) - y` for each `z ∈ Ω`, as `Singularity.T5SettingSMain` does.
* Part 5 of Setting S uses the henselization `N(U)` of the base inside `F^h`. The file uses the henselization of the base inside `Ω`. It lies in `Fh`, because `Fh` is henselian and contains the base, and it is the same field.
* The handbook has a step on side 1 and a step on side 2. The file states the conditions (i) to (iii) once, with the base generator `y` and the element `t` (`IsExchangeStep`). The type `Side` with `Side.base`, `Side.element` and `Side.created` gives the two sides.
* An exchange is a sequence of pointed states `(u n, v n)` with the sides `side n` and the length `r : ℕ∞`. The step `n` goes from `(u n, v n)` to `(u (n + 1), v (n + 1))`. So `r = ⊤` is an infinite exchange.
* The file states distances as cuts, not as real numbers, as `Singularity/Valuation/T5ExactDistance.lean` does. The claim `dist(y, K₀) = 0` is `IsGLB _ 1`.

## What is not proved

* Theorem 9.5.52, part 1, the claim that `v` is transcendental over `U` and that condition (i) holds for some pCs and some `g` if and only if `v` is of algebraic type over `U`, is not proved. It uses the transcendence degree of `F` (Lemma 9.1.2, part 3) and the Setting of Section 9.4. The claim that `U → U(η)` is a move in the sense of Section 9.7 is not stated.
* Theorem 9.5.52, part 3, the claim that `D = dist(e₁, K₀)` is a real number, is not stated, because the file does not define the distance as a real number. Theorem 9.5.52, parts 4 and 5 (the pCs of the generators), are not proved.
* Corollary 9.5.53 takes the algebraic point condition `hT` (Proposition 9.5.43, part 1) for the created generator over `K₀` as a hypothesis. The formulas `D = dist(t₂, K₀)` and `D = λ₁` for the first step are not stated.
* Definition 9.5.51, part 5 (TERM), is not stated. It needs cell 4, which is not in Lean, and it is a statement that the handbook does not prove. Proposition 9.5.54, Corollary 9.5.55, box G8, Target T5 and `Res(p, 4)` stay open.

## References

* The handbook, Volume 9, Definition 9.5.51, Theorem 9.5.52 and Corollary 9.5.53.
* The handbook, Volume 9, Definition 3.59.1, Lemma 3.59.2 and Proposition 3.59.4, parts 3 and 4.
* The handbook, Volume 9, Definition 9.5.30 and Proposition 9.5.43.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5ExchangeStep

open T5SettingS T5Isoclinic

/-! ### The field `K₀(b)` -/

section GenField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- **The field `K₀(b)`.** The field generated by `b` over `K₀`, as an intermediate field of `Ω/K`. -/
abbrev genField (K₀ : IntermediateField K Ω) (b : Ω) : IntermediateField K Ω :=
  (adjoin K₀ {b}).restrictScalars K

/-- The field `K₀(b)` is `K₀ ⊔ K(b)`. -/
theorem genField_eq_sup (K₀ : IntermediateField K Ω) (b : Ω) :
    genField K₀ b = K₀ ⊔ adjoin K {b} :=
  restrictScalars_adjoin_eq_sup (K := K₀) (S := {b})

/-- `K₀ ≤ K₀(b)`. -/
theorem le_genField (K₀ : IntermediateField K Ω) (b : Ω) : K₀ ≤ genField K₀ b := by
  rw [genField_eq_sup]
  exact le_sup_left

/-- `b ∈ K₀(b)`. -/
theorem mem_genField_self (K₀ : IntermediateField K Ω) (b : Ω) : b ∈ genField K₀ b := by
  rw [genField_eq_sup]
  exact (le_sup_right : adjoin K {b} ≤ K₀ ⊔ adjoin K {b}) (subset_adjoin K {b} rfl)

/-- If `K₀ ≤ M` and `b ∈ M`, then `K₀(b) ≤ M`. -/
theorem genField_le {K₀ M : IntermediateField K Ω} (h : K₀ ≤ M) {b : Ω} (hb : b ∈ M) :
    genField K₀ b ≤ M := by
  rw [genField_eq_sup]
  exact sup_le h (adjoin_simple_le_iff.2 hb)

end GenField

/-! ### The exchange (Definition 9.5.51) -/

section Defs

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (W : ValuationSubring Ω)
  (K₀ Fh : IntermediateField K Ω)

/-- **A pointed state** (Volume 9, Definition 9.5.51, part 1). The elements `u` and `v` are transcendental over `K₀`, and `Fh` is a henselization of the compositum of `U = K₀(u)` and `V = K₀(v)`. So `u, v ∈ Fh` (`IsPointedState.mem_left`, `IsPointedState.mem_right`). -/
structure IsPointedState (u v : Ω) : Prop where
  /-- The element `u` is transcendental over `K₀`. -/
  transcendental_left : Transcendental K₀ u
  /-- The element `v` is transcendental over `K₀`. -/
  transcendental_right : Transcendental K₀ v
  /-- The field `Fh` is a henselization of `K₀(u) K₀(v)`. -/
  isHenselizationIn : IsHenselizationIn W.valuation (genField K₀ u ⊔ genField K₀ v) Fh

/-- **A start** (Volume 9, Definition 9.5.51, part 1). A pointed state `(t₁ - d₁, t₂ - d₂)` with `d₁, d₂ ∈ K₀`. -/
def IsStart (t₁ t₂ u v : Ω) : Prop :=
  IsPointedState W K₀ Fh u v ∧ ∃ d₁ ∈ K₀, ∃ d₂ ∈ K₀, u = t₁ - d₁ ∧ v = t₂ - d₂

/-- **The conditions of an exchange step** (Volume 9, Definition 9.5.51, part 2). The step has the base `K₀(y)`, the element `t`, the pseudo Cauchy sequence `c`, the polynomials `g` over `K₀(y)` and `P` over `K₀`, and the created generator `η`.

* (i) Setting S holds for the base `K₀(y)`, the element `t`, the sequence `c` and the polynomial `g`.
* (ii) The polynomial `P` is monic, and `g = P(X) - y`, in the form `g(z) = P(z) - y` for each `z ∈ Ω`.
* (iii) The created generator `η` lies in `Fh`, and `g(η) = 0`.

A step on side 1 from `(u, v)` has `y = u` and `t = v`. A step on side 2 has `y = v` and `t = u` (`IsStep`). -/
structure IsExchangeStep (y t : Ω) (c : ℕ → Ω) (g : (genField K₀ y)[X]) (P : K₀[X]) (η : Ω) :
    Prop where
  /-- Condition (i): Setting S. -/
  settingS : SettingS W (genField K₀ y) t c g
  /-- Condition (ii): the polynomial `P` is monic. -/
  monic : P.Monic
  /-- Condition (ii): `g = P(X) - y`. -/
  aeval_eq : ∀ z : Ω, aeval z g = aeval z P - y
  /-- Condition (iii): the created generator lies in `Fh`. -/
  mem : η ∈ Fh
  /-- Condition (iii): the created generator is a root of `g`. -/
  aeval_root : aeval η g = 0

/-- **The two sides** of an exchange step (Volume 9, Definition 9.5.51, parts 2 and 3). -/
inductive Side
  /-- Side 1: the base is `K₀(u)` and the element is `v`. -/
  | one
  /-- Side 2: the base is `K₀(v)` and the element is `u`. -/
  | two
  deriving DecidableEq

namespace Side

/-- The other side. -/
def other : Side → Side
  | one => two
  | two => one

/-- The generator of the base of a step on the side `s` from the pointed state `(u, v)`. -/
def base : Side → Ω → Ω → Ω
  | one, u, _ => u
  | two, _, v => v

/-- The element of a step on the side `s` from the pointed state `(u, v)`. -/
def element : Side → Ω → Ω → Ω
  | one, _, v => v
  | two, u, _ => u

/-- The created generator of a step on the side `s` that ends at the pointed state `(u', v')`. -/
def created : Side → Ω → Ω → Ω
  | one, u', _ => u'
  | two, _, v' => v'

omit [Field Ω] in
/-- The base and the element of a step are the two generators of its pointed state. -/
theorem base_element (s : Side) (u v : Ω) :
    (s.base u v = u ∧ s.element u v = v) ∨ (s.base u v = v ∧ s.element u v = u) := by
  cases s
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end Side

/-- **An exchange step** (Volume 9, Definition 9.5.51, parts 2 and 3). A step on the side `s` from the pointed state `(u, v)` to `(u', v')`. On side 1 the base is `K₀(u)`, the element is `v`, `v' = v`, and `u'` is the created generator. On side 2 the base is `K₀(v)`, the element is `u`, `u' = u`, and `v'` is the created generator. -/
def IsStep : Side → Ω → Ω → Ω → Ω → Prop
  | .one, u, v, u', v' => IsPointedState W K₀ Fh u v ∧ v' = v ∧
      ∃ (c : ℕ → Ω) (g : (genField K₀ u)[X]) (P : K₀[X]), IsExchangeStep W K₀ Fh u v c g P u'
  | .two, u, v, u', v' => IsPointedState W K₀ Fh u v ∧ u' = u ∧
      ∃ (c : ℕ → Ω) (g : (genField K₀ v)[X]) (P : K₀[X]), IsExchangeStep W K₀ Fh v u c g P v'

/-- **An exchange** (Volume 9, Definition 9.5.51, part 4). A finite or infinite sequence of `r` exchange steps. The pointed state `(u 0, v 0)` is a start, and the step `n` on the side `side n` goes from `(u n, v n)` to `(u (n + 1), v (n + 1))`. -/
structure IsExchange (t₁ t₂ : Ω) (r : ℕ∞) (side : ℕ → Side) (u v : ℕ → Ω) : Prop where
  /-- The exchange begins at a start. -/
  start : IsStart W K₀ Fh t₁ t₂ (u 0) (v 0)
  /-- Each step goes from the pointed state where the step before it ends. -/
  step : ∀ n : ℕ, (n : ℕ∞) < r → IsStep W K₀ Fh (side n) (u n) (v n) (u (n + 1)) (v (n + 1))

/-- **An alternating exchange** (Volume 9, Definition 9.5.51, part 4). Two consecutive steps are on different sides. -/
def IsAlternating (r : ℕ∞) (side : ℕ → Side) : Prop :=
  ∀ n : ℕ, ((n + 1 : ℕ) : ℕ∞) < r → side (n + 1) ≠ side n

/-- **A finite alternating exchange stops** (Volume 9, Definition 9.5.51, part 4). The exchange has `N + 1` steps, and no exchange step on the side other than the side of its last step starts at its last pointed state. -/
def Stops (r : ℕ∞) (side : ℕ → Side) (u v : ℕ → Ω) : Prop :=
  ∃ N : ℕ, r = ((N + 1 : ℕ) : ℕ∞) ∧
    ∀ u' v' : Ω, ¬ IsStep W K₀ Fh (side N).other (u (N + 1)) (v (N + 1)) u' v'

/-- **The element of the first step** `e₁` of an exchange. -/
def firstElement (side : ℕ → Side) (u v : ℕ → Ω) : Ω :=
  (side 0).element (u 0) (v 0)

end Defs

/-! ### Pointed states -/

namespace IsPointedState

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω}
  {K₀ Fh : IntermediateField K Ω} {u v : Ω}

/-- The two generators can be exchanged. -/
theorem symm (h : IsPointedState W K₀ Fh u v) : IsPointedState W K₀ Fh v u where
  transcendental_left := h.transcendental_right
  transcendental_right := h.transcendental_left
  isHenselizationIn := by
    rw [sup_comm]
    exact h.isHenselizationIn

/-- `K₀ ≤ Fh`. -/
theorem le (h : IsPointedState W K₀ Fh u v) : K₀ ≤ Fh :=
  (le_genField K₀ u).trans (le_sup_left.trans h.isHenselizationIn.le)

/-- `u ∈ Fh`. -/
theorem mem_left (h : IsPointedState W K₀ Fh u v) : u ∈ Fh :=
  (le_sup_left.trans h.isHenselizationIn.le) (mem_genField_self K₀ u)

/-- `v ∈ Fh`. -/
theorem mem_right (h : IsPointedState W K₀ Fh u v) : v ∈ Fh :=
  (le_sup_right.trans h.isHenselizationIn.le) (mem_genField_self K₀ v)

/-- **A new left generator.** Let `(u, v)` be a pointed state, let `η ∈ Fh` be transcendental over `K₀`, and let `u ∈ K₀(η)`. Then `(η, v)` is a pointed state. The field `K₀(η) K₀(v)` contains `K₀(u) K₀(v)` and lies in `Fh`. -/
theorem of_mem_genField (h : IsPointedState W K₀ Fh u v) {η : Ω} (hη : Transcendental K₀ η)
    (hηF : η ∈ Fh) (hu : u ∈ genField K₀ η) : IsPointedState W K₀ Fh η v where
  transcendental_left := hη
  transcendental_right := h.transcendental_right
  isHenselizationIn :=
    { le := sup_le (genField_le h.le hηF) (genField_le h.le h.mem_right)
      isHenselianIn := h.isHenselizationIn.isHenselianIn
      le_of_isHenselianIn := fun E hE hle =>
        h.isHenselizationIn.le_of_isHenselianIn E hE
          (sup_le (genField_le ((le_genField K₀ η).trans (le_sup_left.trans hle))
            ((le_sup_left.trans hle) hu)) (le_sup_right.trans hle)) }

end IsPointedState

/-! ### Theorem 9.5.52, parts 1 and 2, for one step -/

namespace IsExchangeStep

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω}
  {K₀ Fh : IntermediateField K Ω} {y t : Ω} {c : ℕ → Ω} {g : (genField K₀ y)[X]} {P : K₀[X]}
  {η : Ω}

/-- **The created generator gives the base generator** (Volume 9, Theorem 9.5.52, part 1). `P(η) = y`. -/
theorem aeval_P_root (h : IsExchangeStep W K₀ Fh y t c g P η) : aeval η P = y := by
  have h1 := h.aeval_root
  rw [h.aeval_eq] at h1
  exact sub_eq_zero.1 h1

/-- **The base generator lies in `K₀(η)`** (Volume 9, Theorem 9.5.52, part 1). -/
theorem mem_genField_root (h : IsExchangeStep W K₀ Fh y t c g P η) : y ∈ genField K₀ η := by
  have h1 : aeval η P ∈ adjoin K₀ {η} :=
    algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ η)
  rw [h.aeval_P_root] at h1
  exact h1

/-- **The new base** (Volume 9, Theorem 9.5.52, part 1). `K₀(η) = U(η)` for the base `U = K₀(y)`. -/
theorem genField_root_eq (h : IsExchangeStep W K₀ Fh y t c g P η) :
    genField K₀ η = (adjoin (genField K₀ y) {η}).restrictScalars K := by
  rw [restrictScalars_adjoin_eq_sup, genField_eq_sup, genField_eq_sup]
  apply le_antisymm
  · exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
  · refine sup_le (sup_le le_sup_left ?_) le_sup_right
    rw [adjoin_simple_le_iff, ← genField_eq_sup]
    exact h.mem_genField_root

/-- **The created generator is transcendental** (Volume 9, Theorem 9.5.52, part 1). If `y` is transcendental over `K₀`, then `η` is transcendental over `K₀`, because `y = P(η)`. -/
theorem transcendental_root (h : IsExchangeStep W K₀ Fh y t c g P η)
    (hy : Transcendental K₀ y) : Transcendental K₀ η := by
  rw [← h.aeval_P_root] at hy
  exact (transcendental_aeval_iff.1 hy).1

variable [IsAlgClosed Ω]

/-- **The polynomial is irreducible over the henselization** (Volume 9, Theorem 9.5.52, part 1, from Proposition 3.59.4, part 3). The image of `g` in `N(U)[X]` is irreducible. -/
theorem irreducible (h : IsExchangeStep W K₀ Fh y t c g P η) :
    Irreducible (mapHenselization W g) :=
  h.settingS.irreducible_mapHenselization

/-- **The degree is at least two** (Volume 9, Theorem 9.5.52, part 1, from Proposition 3.59.4, part 3). -/
theorem two_le_natDegree (h : IsExchangeStep W K₀ Fh y t c g P η) : 2 ≤ g.natDegree :=
  h.settingS.two_le_natDegree

/-- **The minimal polynomial** (Volume 9, Theorem 9.5.52, part 1). The polynomial `g` of a step is the minimal polynomial of the created generator `η` over the henselization `N(U)` of the base `U = K₀(y)`. -/
theorem minpoly_eq (h : IsExchangeStep W K₀ Fh y t c g P η) :
    minpoly (henselization W.valuation (genField K₀ y)) η = mapHenselization W g :=
  h.settingS.minpoly_eq h.aeval_root

/-- **The created generator is not in the henselization** (Volume 9, Theorem 9.5.52, part 1). `η ∉ N(U)`, because its minimal polynomial over `N(U)` has degree at least `2`. -/
theorem not_mem_henselization (h : IsExchangeStep W K₀ Fh y t c g P η) :
    η ∉ henselization W.valuation (genField K₀ y) := by
  intro hη
  have h2 : minpoly (henselization W.valuation (genField K₀ y)) η = X - C ⟨η, hη⟩ :=
    minpoly.eq_X_sub_C (B := Ω) (⟨η, hη⟩ : henselization W.valuation (genField K₀ y))
  have h3 := congrArg natDegree (h.minpoly_eq.symm.trans h2)
  rw [natDegree_mapHenselization, natDegree_X_sub_C] at h3
  have := h.two_le_natDegree
  omega

/-- **The step keeps the distances** (Volume 9, Theorem 9.5.52, part 2). For each `d` in the henselization `N(U)` of the base, `ν(η - d) = ν(t - d)`. This is Proposition 3.59.4, part 4 (`Singularity.T5SettingS.SettingS.valuation_sub_eq_of_mem_henselization`). -/
theorem valuation_sub_eq (h : IsExchangeStep W K₀ Fh y t c g P η) {d : Ω}
    (hd : d ∈ henselization W.valuation (genField K₀ y)) :
    W.valuation (η - d) = W.valuation (t - d) := by
  rw [Valuation.map_sub_swap]
  exact h.settingS.valuation_sub_eq_of_mem_henselization hd h.aeval_root

/-- **The created generator is nearer to the element** (Volume 9, Theorem 9.5.52, part 2). For each `d` in the henselization `N(U)` of the base, `ν(t - d) < ν(t - η)`. -/
theorem valuation_sub_root_lt (h : IsExchangeStep W K₀ Fh y t c g P η) {d : Ω}
    (hd : d ∈ henselization W.valuation (genField K₀ y)) :
    W.valuation (t - η) < W.valuation (t - d) := by
  obtain ⟨n, hn⟩ := exists_lt_of_not_isPseudoLimit W h.settingS.isPseudoCauchy
    h.settingS.isPseudoLimit (h.settingS.not_isPseudoLimit_of_mem_henselization hd)
  exact (h.settingS.valuation_sub_lt_of_aeval_eq_zero h.aeval_root n).trans hn

/-- `K₀ ≤ N(U)`. -/
theorem le_henselization (_h : IsExchangeStep W K₀ Fh y t c g P η) :
    K₀ ≤ henselization W.valuation (genField K₀ y) :=
  (le_genField K₀ y).trans (T5SettingS.le_henselization W _)

/-- **The same distances to `K₀`** (Volume 9, Theorem 9.5.52, part 2). For each `d ∈ K₀`, `ν(η - d) = ν(t - d)`. -/
theorem valuation_sub_eq_of_mem (h : IsExchangeStep W K₀ Fh y t c g P η) {d : Ω} (hd : d ∈ K₀) :
    W.valuation (η - d) = W.valuation (t - d) :=
  h.valuation_sub_eq (h.le_henselization hd)

/-- **No best approximation** (Volume 9, Theorem 9.5.52, part 2). The created generator has no best approximation in `N(U)`. For `d ∈ N(U)` some term `c n` of the pCs is nearer to `t` than `d`, and `η` has the distances of `t` to `N(U)`. -/
theorem hasNoBestApprox (h : IsExchangeStep W K₀ Fh y t c g P η) :
    HasNoBestApprox W.valuation (henselization W.valuation (genField K₀ y)) η := by
  intro d hd
  obtain ⟨n, hn⟩ := exists_lt_of_not_isPseudoLimit W h.settingS.isPseudoCauchy
    h.settingS.isPseudoLimit (h.settingS.not_isPseudoLimit_of_mem_henselization hd)
  refine ⟨c n, h.settingS.mem_henselization n, ?_⟩
  rw [h.valuation_sub_eq (h.settingS.mem_henselization n), h.valuation_sub_eq hd]
  exact hn

end IsExchangeStep

/-! ### Theorem 9.5.52, parts 1 and 3, along an exchange -/

section Exchange

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω}
  {K₀ Fh : IntermediateField K Ω}

/-- **The data of a step** (Volume 9, Definition 9.5.51, parts 2 and 3). A step on the side `s` from `(u, v)` to `(u', v')` satisfies the conditions (i) to (iii) for its base generator, its element and its created generator. -/
theorem IsStep.exists_isExchangeStep {s : Side} {u v u' v' : Ω}
    (hs : IsStep W K₀ Fh s u v u' v') :
    ∃ (c : ℕ → Ω) (g : (genField K₀ (s.base u v))[X]) (P : K₀[X]),
      IsExchangeStep W K₀ Fh (s.base u v) (s.element u v) c g P (s.created u' v') := by
  cases s
  · exact hs.2.2
  · exact hs.2.2

/-- **The end of a step is a pointed state** (Volume 9, Theorem 9.5.52, part 1). -/
theorem IsStep.isPointedState_end {s : Side} {u v u' v' : Ω}
    (hs : IsStep W K₀ Fh s u v u' v') : IsPointedState W K₀ Fh u' v' := by
  cases s
  · obtain ⟨hp, hv, c, g, P, h⟩ := hs
    rw [hv]
    exact hp.of_mem_genField (h.transcendental_root hp.transcendental_left) h.mem
      h.mem_genField_root
  · obtain ⟨hp, hu, c, g, P, h⟩ := hs
    rw [hu]
    exact (hp.symm.of_mem_genField (h.transcendental_root hp.transcendental_right) h.mem
      h.mem_genField_root).symm

variable [IsAlgClosed Ω]

/-- **A step keeps the distances to `K₀`** (Volume 9, Theorem 9.5.52, parts 2 and 3). After a step, both generators of the pointed state have the distances of the element of the step to `K₀`. -/
theorem IsStep.valuation_sub_eq_element {s : Side} {u v u' v' : Ω}
    (hs : IsStep W K₀ Fh s u v u' v') {d : Ω} (hd : d ∈ K₀) :
    W.valuation (u' - d) = W.valuation (s.element u v - d) ∧
      W.valuation (v' - d) = W.valuation (s.element u v - d) := by
  cases s
  · obtain ⟨_, hv, c, g, P, h⟩ := hs
    rw [hv]
    exact ⟨h.valuation_sub_eq_of_mem hd, rfl⟩
  · obtain ⟨_, hu, c, g, P, h⟩ := hs
    rw [hu]
    exact ⟨rfl, h.valuation_sub_eq_of_mem hd⟩

namespace IsExchange

variable {t₁ t₂ : Ω} {r : ℕ∞} {side : ℕ → Side} {u v : ℕ → Ω}

/-- **The exchange keeps the distances to `K₀`** (Volume 9, Theorem 9.5.52, part 3). Let `e₁` be the element of the first step. After each step `n ≥ 1` of the exchange, both generators `u n` and `v n` of the pointed state have the distances of `e₁` to `K₀`. Each created generator is one of them. -/
theorem valuation_sub_eq_firstElement (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : (n : ℕ∞) ≤ r) {d : Ω} (hd : d ∈ K₀) :
    W.valuation (u n - d) = W.valuation (firstElement side u v - d) ∧
      W.valuation (v n - d) = W.valuation (firstElement side u v - d) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt : (n : ℕ∞) < r := lt_of_lt_of_le (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self n)) hn
    obtain ⟨h1, h2⟩ := (hx.step n hlt).valuation_sub_eq_element hd
    have he : W.valuation ((side n).element (u n) (v n) - d) =
        W.valuation (firstElement side u v - d) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rfl
      · obtain ⟨i1, i2⟩ := ih hpos hlt.le
        rcases Side.base_element (side n) (u n) (v n) with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he]
        · exact i2
        · exact i1
    exact ⟨h1.trans he, h2.trans he⟩

/-- **The value of the generators** (Volume 9, Theorem 9.5.52, part 3). After each step `n ≥ 1`, `ν(u n) = ν(v n) = ν(e₁)`. -/
theorem valuation_eq_firstElement (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : (n : ℕ∞) ≤ r) :
    W.valuation (u n) = W.valuation (firstElement side u v) ∧
      W.valuation (v n) = W.valuation (firstElement side u v) := by
  simpa using hx.valuation_sub_eq_firstElement hn1 hn K₀.zero_mem

/-- **The base and the element of a later step** (Volume 9, Theorem 9.5.52, part 3). For a step `n ≥ 1` of an exchange, the base generator and the element of the step have the same distances to `K₀`. -/
theorem valuation_sub_base_eq_element (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : (n : ℕ∞) ≤ r) {d : Ω} (hd : d ∈ K₀) :
    W.valuation ((side n).base (u n) (v n) - d) =
      W.valuation ((side n).element (u n) (v n) - d) := by
  obtain ⟨h1, h2⟩ := hx.valuation_sub_eq_firstElement hn1 hn hd
  rcases Side.base_element (side n) (u n) (v n) with ⟨hb, he⟩ | ⟨hb, he⟩ <;> rw [hb, he]
  · rw [h1, h2]
  · rw [h1, h2]

end IsExchange

end Exchange

/-! ### Corollary 9.5.53 -/

section Corollary

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]
  [CharP Ω p] {W : ValuationSubring Ω} {K₀ Fh : IntermediateField K Ω} {e : ℕ} {a : ℕ → Ω}
  {κ : W.ValueGroup} {c₀ : Ω}

namespace IsExchangeStep

variable {y t : Ω} {c : ℕ → Ω} {g : (genField K₀ y)[X]} {P : K₀[X]} {η : Ω}

omit [Fact p.Prime] [CharP Ω p] in
/-- **An affine isoclinic step is a move** (Volume 9, Corollary 9.5.53). Let `A` be an isoclinic additive polynomial with its coefficients in `K₀`, let `c₀ ∈ K₀`, and let `A(η) = y - c₀`. Then the step from `y - c₀` to `η` is an isoclinic move over the henselization `N(U)` of the base `U = K₀(y)`. The conditions `η ∉ N(U)` and no best approximation come from Theorem 9.5.52, parts 1 and 2. -/
theorem isIsoclinicMove (h : IsExchangeStep W K₀ Fh y t c g P η)
    (hA : IsIsoclinicAdditive W.valuation K₀ p e a κ) (hc₀ : c₀ ∈ K₀)
    (heval : (additivePoly p e a).eval η = y - c₀) :
    IsIsoclinicMove W.valuation p (henselization W.valuation (genField K₀ y)) e a κ (y - c₀) η where
  isHenselianIn := (isHenselizationIn_henselization W.valuation _).isHenselianIn
  isIsoclinicAdditive :=
    ⟨hA.one_le, fun i hi => h.le_henselization (hA.mem i hi), hA.ne_zero, hA.valuation_eq⟩
  mem := sub_mem (T5SettingS.le_henselization W _ (mem_genField_self K₀ y))
    (h.le_henselization hc₀)
  eval_eq := heval
  not_mem := h.not_mem_henselization
  hasNoBestApprox := h.hasNoBestApprox

/-- **Affine isoclinic steps** (Volume 9, Corollary 9.5.53, for one step). Let the values be real. Let the base generator `y` and the element `t` of the step have the same distances to `K₀` (the hypothesis `hprev`; it holds for each step other than the first, by Theorem 9.5.52, part 3). Let `A(η) = y - c₀` for an isoclinic additive polynomial `A` with its coefficients in `K₀` and `c₀ ∈ K₀`, and let `η` satisfy the algebraic point condition `hT` over `K₀` (Proposition 9.5.43, part 1). Then `dist(y, K₀) = 0`. Theorem 9.5.52, part 2, gives the hypothesis `hsame` of `Singularity.T5Isoclinic.IsIsoclinicMove.isGLB_one`. -/
theorem isGLB_one (hW : T5Data.IsRealValued W) (h : IsExchangeStep W K₀ Fh y t c g P η)
    (hprev : ∀ d ∈ K₀, W.valuation (y - d) = W.valuation (t - d))
    (hA : IsIsoclinicAdditive W.valuation K₀ p e a κ) (hc₀ : c₀ ∈ K₀)
    (heval : (additivePoly p e a).eval η = y - c₀)
    (hT : ∀ β : Ω, IsAlgebraic K₀ β → ∃ d ∈ K₀, W.valuation (η - d) < W.valuation (η - β)) :
    IsGLB ((fun d => W.valuation (y - d)) '' (K₀ : Set Ω)) 1 :=
  (h.isIsoclinicMove hA hc₀ heval).isGLB_one hW h.le_henselization hA.mem hc₀ hT
    fun d hd => (h.valuation_sub_eq_of_mem hd).trans (hprev d hd).symm

/-- **Affine isoclinic polynomials of a step** (Volume 9, Corollary 9.5.53, for one step). Under the hypotheses of `isGLB_one`, let the polynomial of the step be `P = A + c₀` with `A` isoclinic additive with its coefficients in `K₀` and `c₀ ∈ K₀`. Then `dist(y, K₀) = 0`. By condition (ii), `A(η) = P(η) - c₀ = y - c₀`. -/
theorem isGLB_one_of_map_eq (hW : T5Data.IsRealValued W) (h : IsExchangeStep W K₀ Fh y t c g P η)
    (hprev : ∀ d ∈ K₀, W.valuation (y - d) = W.valuation (t - d))
    (hA : IsIsoclinicAdditive W.valuation K₀ p e a κ) (hc₀ : c₀ ∈ K₀)
    (hP : P.map (algebraMap K₀ Ω) = additivePoly p e a + C c₀)
    (hT : ∀ β : Ω, IsAlgebraic K₀ β → ∃ d ∈ K₀, W.valuation (η - d) < W.valuation (η - β)) :
    IsGLB ((fun d => W.valuation (y - d)) '' (K₀ : Set Ω)) 1 := by
  refine h.isGLB_one hW hprev hA hc₀ ?_ hT
  have h1 : (P.map (algebraMap K₀ Ω)).eval η = y := by
    rw [eval_map_algebraMap, h.aeval_P_root]
  rw [hP, eval_add, eval_C] at h1
  rw [← h1, add_sub_cancel_right]

/-- **No affine isoclinic step if the distance is not `0`** (Volume 9, Corollary 9.5.53, for one step). Let the values be real, and let `dist(y, K₀) ≠ 0`. Under the other hypotheses of `isGLB_one`, there is no isoclinic additive polynomial `A` with its coefficients in `K₀` and no `c₀ ∈ K₀` with `A(η) = y - c₀`. -/
theorem eval_ne_of_not_isGLB (hW : T5Data.IsRealValued W) (h : IsExchangeStep W K₀ Fh y t c g P η)
    (hD : ¬ IsGLB ((fun d => W.valuation (y - d)) '' (K₀ : Set Ω)) 1)
    (hprev : ∀ d ∈ K₀, W.valuation (y - d) = W.valuation (t - d))
    (hA : IsIsoclinicAdditive W.valuation K₀ p e a κ) (hc₀ : c₀ ∈ K₀)
    (hT : ∀ β : Ω, IsAlgebraic K₀ β → ∃ d ∈ K₀, W.valuation (η - d) < W.valuation (η - β)) :
    (additivePoly p e a).eval η ≠ y - c₀ := fun heval =>
  hD (h.isGLB_one hW hprev hA hc₀ heval hT)

end IsExchangeStep

namespace IsExchange

variable {t₁ t₂ : Ω} {r : ℕ∞} {side : ℕ → Side} {u v : ℕ → Ω}

/-- **Affine isoclinic steps of an exchange** (Volume 9, Corollary 9.5.53). Let the values be real, and let the step `n ≥ 1` of an exchange have the base generator `y`, the element `t` and the created generator `η`. Let `A(η) = y - c₀` for an isoclinic additive polynomial `A` with its coefficients in `K₀` and `c₀ ∈ K₀`, and let `η` satisfy the algebraic point condition `hT` over `K₀` (Proposition 9.5.43, part 1). Then `dist(y, K₀) = 0`. The hypothesis on the distances of `y` and `t` comes from Theorem 9.5.52, part 3. -/
theorem isGLB_one (hW : T5Data.IsRealValued W) (hx : IsExchange W K₀ Fh t₁ t₂ r side u v)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℕ∞) < r) (hA : IsIsoclinicAdditive W.valuation K₀ p e a κ)
    (hc₀ : c₀ ∈ K₀)
    (heval : (additivePoly p e a).eval ((side n).created (u (n + 1)) (v (n + 1))) =
      (side n).base (u n) (v n) - c₀)
    (hT : ∀ β : Ω, IsAlgebraic K₀ β → ∃ d ∈ K₀,
      W.valuation ((side n).created (u (n + 1)) (v (n + 1)) - d) <
        W.valuation ((side n).created (u (n + 1)) (v (n + 1)) - β)) :
    IsGLB ((fun d => W.valuation ((side n).base (u n) (v n) - d)) '' (K₀ : Set Ω)) 1 := by
  obtain ⟨c, g, P, h⟩ := (hx.step n hn).exists_isExchangeStep
  exact h.isGLB_one hW (fun d hd => hx.valuation_sub_base_eq_element hn1 hn.le hd) hA hc₀ heval hT

/-- **The common distance is `0`** (Volume 9, Corollary 9.5.53). Under the hypotheses of `isGLB_one`, `D = dist(e₁, K₀) = 0` for the element `e₁` of the first step. -/
theorem isGLB_one_firstElement (hW : T5Data.IsRealValued W)
    (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℕ∞) < r)
    (hA : IsIsoclinicAdditive W.valuation K₀ p e a κ) (hc₀ : c₀ ∈ K₀)
    (heval : (additivePoly p e a).eval ((side n).created (u (n + 1)) (v (n + 1))) =
      (side n).base (u n) (v n) - c₀)
    (hT : ∀ β : Ω, IsAlgebraic K₀ β → ∃ d ∈ K₀,
      W.valuation ((side n).created (u (n + 1)) (v (n + 1)) - d) <
        W.valuation ((side n).created (u (n + 1)) (v (n + 1)) - β)) :
    IsGLB ((fun d => W.valuation (firstElement side u v - d)) '' (K₀ : Set Ω)) 1 := by
  have himg : (fun d => W.valuation ((side n).base (u n) (v n) - d)) '' (K₀ : Set Ω) =
      (fun d => W.valuation (firstElement side u v - d)) '' (K₀ : Set Ω) := by
    refine Set.image_congr fun d hd => ?_
    obtain ⟨h1, h2⟩ := hx.valuation_sub_eq_firstElement hn1 hn.le hd
    rcases Side.base_element (side n) (u n) (v n) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb]
    · exact h1
    · exact h2
  rw [← himg]
  exact hx.isGLB_one hW hn1 hn hA hc₀ heval hT

end IsExchange

end Corollary

end T5ExchangeStep

end Singularity
