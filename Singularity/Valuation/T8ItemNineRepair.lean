/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The repair of the item 9 germs: the identities of handbook Section 12.39

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the exact algebraic identities behind the repair of the germs of item 9 of handbook Problem 12.26.52 at the points `q` and `q'` of the test triple (handbook Section 12.39; the research note on RelPrinc for the item 9 germs, Lemmas 1.3, 1.4, 3.1 to 3.3, Propositions 3.5, 3.6, 4.3 and Section 9, with its referee report).

At `q` the coordinates are `(x, y, c, e)`, `g = x y + c^2` (`gq`), and the ideals are
`I = (e^3, g^2)`, `K₁ = (e^2, g)`, `K₃ = (e^4, e^2 g x, e^2 g y, e^2 g c, e^3 g, g^3)`,
`M = (e^7, e^5 g, e^3 g^2 x, e^3 g^2 y, e^3 g^2 c, e^2 g^3, e g^4, g^5)` and `J = K₁ I K₃`
(`idealI`, `idealK1`, `idealK3`, `idealM`, `idealJ`). Every ring statement holds in an arbitrary commutative ring, so in every characteristic: the identities are identities over `ℤ`.

**The two charts of `NBl_I` (Lemma 1.4).** On the chart `σ₁`, with `A e = B^2`, `A g = B e`, `B g = e^2`, the ideal `I` is `(g^2)` and `(g^4) I_Σ = M` for `I_Σ = (B, e, g, A x, A y, A c)` (`sigma1_idealI`, `sigma1_span_mul_idealSigma1`). On the chart `σ₂`, with `e Z = Y^2` and `g = e Y`, the ideal `I` is `(e^3)` and `(e^6) I_Σ = M` for `I_Σ = (e, Y, Z x, Z y, Z c)` (`sigma2_idealI`, `sigma2_span_mul_idealSigma2`). Together: `I_Σ · I^2 = M` on both charts (`sigma1_idealSigma1_mul_idealI_sq`, `sigma2_idealSigma2_mul_idealI_sq`). This is the identity behind Corollary 1.5, `V_2 = NBl_{I M} X_s` near `q`. The chart rings are the toric rings of `u^3/v^2, u^2/v` and `v/u, v^2/u^3` (`sigma1_relations_of_field`, `sigma2_relations_of_field`), and the points of the exceptional curve are hypersurface points `A^2 g = B^3`, `Z g = Y^3` (`sigma1_sq_mul_g`, `sigma2_mul_g`).

**The charts of `W_1` (Lemmas 3.1 to 3.3).** The chart `D(e)` of `Bl_S` is the quadric `x y + c^2 = e T` (`quadQf`). The five charts of its blowup at the vertex are strict transforms (`quadQf_Rx`, ..., `quadQf_RT`), and the four charts of the blowup of `v` are `f = X^2 W`, `f = C^2 w`, `f = μ^2 f'` for `f = X Y + C^2` (`gq_VX`, `gq_VC`, `gq_Vmu`, and the composites `compose_VX`, `compose_VC`, `compose_Vmu`).

**The toroidal forms (Proposition 3.5).** After the chart substitution each of the five ideals is a factor times a monomial ideal in the chart coordinates. The pieces of type `{S, G, z}` (`R_x`, `R_y`, `R_c`) have the forms `formSGz` (`ideals_SGz`, `ideals_Rx`, `ideals_Ry`, `ideals_Rc`), the pieces of type `{S, z, v}` (`V_X`, `V_Y`, `V_C`) have the forms `formSzv` (`ideals_Szv`, `ideals_VX`, `ideals_VY`, `ideals_VC`), and on the pieces where a coordinate is a unit the forms become `formSzvUnit` (`ideals_VC_of_isUnit`) or principal (`ideals_Rc_of_isUnit`, `ideals_Re`, `ideals_Vmu`, `ideals_G`). Also `e^3 g` is redundant in `K₃` wherever `g = e T` or `e = g τ` (`idealK3_eq_of_g_eq`, `idealK3_eq_of_e_eq`).

**The local fans (Proposition 4.3).** The seven cones on the triple strata have determinant `±1` (`det_coneC1`, ..., `det_coneC7`), and on each cone the listed generators of `J`, `M`, `I` are minimal on all rays (`minimal_coneC1`, ..., `minimal_coneC7`).

**The quadric cone in every characteristic (Lemma 3.1, Proposition 3.6, Section 9).** Over any field, including characteristic 2, the quadric `x y + c^2 - e T` in `A^5` and the cone `X Y + C^2` in `A^3` are singular only at the origin (`quadQ_singular_iff`, `quadCone_singular_iff`), and the chart `X Y + 1 = E T₁` of `R_c` is smooth (`quadRc_not_singular`). The fibres `x y + c^2 = λ` of `φ = (e, g)` are singular at `(0, 0, √λ)` in characteristic 2 (`fibre_singular_iff_charTwo`), and only at the origin of the fibre `λ = 0` otherwise (`fibre_singular_iff_of_two_ne_zero`).

## Main definitions and results

* `gq`, `idealI`, `idealK1`, `idealK3`, `idealM`, `idealJ`, `ideals`: the function `g` and the five ideals.
* `idealSigma1`, `idealSigma2`: the ideal `I_Σ` of the singular locus on the two charts of `NBl_I X_s` (Lemma 1.3).
* `sigma1_e_cube`, `sigma1_idealI`, `sigma1_span_mul_idealSigma1`, `sigma1_idealSigma1_mul_idealI_sq`: Lemma 1.4 on `σ₁`.
* `sigma2_idealI`, `sigma2_span_mul_idealSigma2`, `sigma2_idealSigma2_mul_idealI_sq`: Lemma 1.4 on `σ₂`.
* `idealI_Q`, `idealI_RT`: `I O_Q = e^2 (e, T^2)` and `I O_{R_T} = μ^3 f^2 (f, μ)`.
* `formSGz`, `formSzv`, `formSzvUnit`, `formPrincipal`, `formVmu`, `formG`: the right-hand sides of the table of Proposition 3.5.
* `ideals_Rx`, `ideals_Ry`, `ideals_Rc`, `ideals_Rc_of_isUnit`, `ideals_Re`, `ideals_VX`, `ideals_VY`, `ideals_VC`, `ideals_VC_of_isUnit`, `ideals_Vmu`, `ideals_G`: Proposition 3.5 on the 13 pieces.
* `quadQ_singular_iff`, `quadCone_singular_iff`, `quadRc_not_singular`, `fibre_singular_iff_charTwo`, `fibre_singular_iff_of_two_ne_zero`: the Jacobian statements.

## What is not here

The geometric statements are not formalized: normality of `NBl_I X_s` (Lemma 1.2), the identification of `Σ` and the equality `I_Σ = P_1 ∩ P_2` (Lemma 1.3), the universal property of normalized blowups (Lemma 1.1, Corollary 1.5), the toroidal lemma 4.1, the fact that the cones of Proposition 4.3 cover the orthant, and Theorems A, A', B.

## References

* The handbook, Section 12.26 (Lemma 12.26.31, Proposition 12.26.34, Example 12.26.48, Remark 12.26.50, Problem 12.26.52) and Section 12.39 (the repair of the item 9 germs).
* The research note on RelPrinc_{4,closed} for the item 9 germs at `q` and `q'` and its referee report, and the check scripts `w0_sigma.py`, `charts_blowups.py`, `toroidal.py` and `fan_certificates.py`.
-/

namespace Singularity.T8ItemNineRepair

section Helpers

open scoped Pointwise

variable {R : Type*} [CommRing R]

/-- If `b ∈ s` and `a = r b`, then `a` lies in the ideal spanned by `s`. -/
theorem mem_span_of_mem_of_eq_mul {s : Set R} {a b : R} (hb : b ∈ s) (r : R) (h : a = r * b) :
    a ∈ Ideal.span s := by
  rw [h]
  exact Ideal.mul_mem_left _ r (Ideal.subset_span hb)

/-- If `a = r b`, then `a` lies in the ideal spanned by `insert b s`. -/
theorem mem_span_insert_of_eq_mul {s : Set R} {a b : R} (r : R) (h : a = r * b) :
    a ∈ Ideal.span (insert b s) :=
  mem_span_of_mem_of_eq_mul (Set.mem_insert b s) r h

/-- A product `a b d` of elements of `s`, `t`, `u` lies in the span of `s t u`. -/
theorem mem_span_mul3 {s t u : Set R} {w : R} (a b d : R) (ha : a ∈ s) (hb : b ∈ t)
    (hd : d ∈ u) (h : w = a * b * d) : w ∈ Ideal.span (s * t * u) := by
  rw [h]
  exact Ideal.subset_span (Set.mul_mem_mul (Set.mul_mem_mul ha hb) hd)

/-- If `u u' = 1`, then `z^n = u'^n (z u)^n`. -/
theorem pow_eq_inv_pow_mul {z u u' : R} (h : u * u' = 1) (n : ℕ) :
    z ^ n = u' ^ n * (z * u) ^ n := by
  calc z ^ n = z ^ n * (u * u') ^ n := by rw [h, one_pow, mul_one]
    _ = u' ^ n * (z * u) ^ n := by ring

end Helpers

section Tactics

open Lean Meta Elab Tactic

/-- The elements `[b₁, …, bₙ]` of a set literal `{b₁, …, bₙ}`. -/
partial def setLiteralElems (s : Expr) : MetaM (List Expr) := do
  let s := s.consumeMData
  if s.isAppOfArity ``Insert.insert 5 then
    return s.getArg! 3 :: (← setLiteralElems (s.getArg! 4))
  else if s.isAppOfArity ``Singleton.singleton 4 then
    return [s.getArg! 3]
  else
    throwError "not a set literal: {s}"

/-- A proof that the `k`-th element of a set literal lies in it. -/
partial def setLiteralMemProof (s : Expr) (k : Nat) : MetaM Expr := do
  let s := s.consumeMData
  if s.isAppOfArity ``Insert.insert 5 then
    if k = 0 then
      mkAppM ``Set.mem_insert #[s.getArg! 3, s.getArg! 4]
    else
      mkAppM ``Set.mem_insert_of_mem #[s.getArg! 3, ← setLiteralMemProof (s.getArg! 4) (k - 1)]
  else if s.isAppOfArity ``Singleton.singleton 4 then
    mkAppM ``Set.mem_singleton #[s.getArg! 3]
  else
    throwError "not a set literal: {s}"

/-- Split a goal that is a conjunction into its conjuncts, matching `And` syntactically. -/
partial def splitAndGoals (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let p := t.getArg! 0
    let q := t.getArg! 1
    let a ← mkFreshExprSyntheticOpaqueMVar p
    let b ← mkFreshExprSyntheticOpaqueMVar q
    g.assign (mkApp4 (mkConst ``And.intro) p q a b)
    return (← splitAndGoals a.mvarId!) ++ (← splitAndGoals b.mvarId!)
  else
    return [g]

/-- Close a goal `a ∈ Ideal.span {b₁, …, bₙ}` by trying, for each generator `bᵢ` in turn, to prove `a = r bᵢ` with the tactic `eqTac`. -/
def memCore (r : Term) (eqTac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit := withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Membership.mem 5 do
    throwError "mem_tac: the goal is not a membership"
  let coll := (tgt.getArg! 3).consumeMData
  unless coll.isAppOfArity ``Ideal.span 3 do
    throwError "mem_tac: the goal is not a membership in `Ideal.span`"
  let S := coll.getArg! 2
  let elems ← setLiteralElems S
  for k in List.range elems.length do
    let saved ← saveState
    try
      let hb ← setLiteralMemProof S k
      let hbStx ← Term.exprToSyntax hb
      Term.withoutErrToSorry <| withoutRecover <| evalTactic
        (← `(tactic| exact mem_span_of_mem_of_eq_mul $hbStx $r (by $eqTac)))
      return
    catch _ =>
      saved.restore
  throwError "mem_tac: no generator works with this multiplier"

/-- `mem_tac r` proves `a ∈ Ideal.span {b₁, …, bₙ}` by finding a generator `bᵢ` with `a = r bᵢ`, checked by `ring1`. -/
syntax "mem_tac " term : tactic

elab_rules : tactic
  | `(tactic| mem_tac $r) => do memCore r (← `(tacticSeq| ring1))

/-- `mem_lc r, e` proves `a ∈ Ideal.span {b₁, …, bₙ}` by finding a generator `bᵢ` with `a = r bᵢ`, checked by `linear_combination e`. -/
syntax "mem_lc " term ", " term : tactic

elab_rules : tactic
  | `(tactic| mem_lc $r, $e) => do memCore r (← `(tacticSeq| linear_combination ($e)))

/-- `set_mem` proves `b ∈ {b₁, …, bₙ}` when `b` is one of the `bᵢ` up to reducible unfolding. -/
elab "set_mem" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Membership.mem 5 do
    throwError "set_mem: the goal is not a membership"
  let S := tgt.getArg! 3
  let b := tgt.getArg! 4
  let elems ← setLiteralElems S
  for k in List.range elems.length do
    if ← withReducible (isDefEq b elems[k]!) then
      let pf ← setLiteralMemProof S k
      let g ← getMainGoal
      g.assign pf
      replaceMainGoal []
      return
  throwError "set_mem: the element is not in the list"

/-- `span_le_tac` reduces `Ideal.span {a₁, …, aₙ} ≤ J` to the goals `aᵢ ∈ J`. -/
elab "span_le_tac" : tactic => do
  evalTactic (← `(tactic| rw [Ideal.span_le]))
  evalTactic (← `(tactic|
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]))
  let g ← getMainGoal
  replaceMainGoal (← splitAndGoals g)

end Tactics

section Ideals

variable {R : Type*} [CommRing R]

/-- The function `g = x y + c^2` of the test triple in the coordinates `(x, y, c, e)` at `q`. The same expression is the function `f = X Y + C^2` of the chart `R_T`. -/
def gq (x y c : R) : R :=
  x * y + c ^ 2

/-- The ideal `I = (e^3, g^2)` of Example 12.26.48. -/
def idealI (e g : R) : Ideal R :=
  Ideal.span {e ^ 3, g ^ 2}

/-- The ideal `K₁ = (e^2, g)`. -/
def idealK1 (e g : R) : Ideal R :=
  Ideal.span {e ^ 2, g}

/-- The ideal `K₃ = (e^4, e^2 g m_q, g^3) = (e^4, e^2 g x, e^2 g y, e^2 g c, e^3 g, g^3)`. -/
def idealK3 (x y c e g : R) : Ideal R :=
  Ideal.span {e ^ 4, e ^ 2 * g * x, e ^ 2 * g * y, e ^ 2 * g * c, e ^ 3 * g, g ^ 3}

/-- The comparison ideal `M = (e^7, e^5 g, e^3 g^2 x, e^3 g^2 y, e^3 g^2 c, e^2 g^3, e g^4, g^5)` of Section 1.5 of the note. -/
def idealM (x y c e g : R) : Ideal R :=
  Ideal.span {e ^ 7, e ^ 5 * g, e ^ 3 * g ^ 2 * x, e ^ 3 * g ^ 2 * y, e ^ 3 * g ^ 2 * c,
    e ^ 2 * g ^ 3, e * g ^ 4, g ^ 5}

/-- The ideal `J = K₁ I K₃` whose normalized blowup is the last step of the repair. -/
def idealJ (x y c e g : R) : Ideal R :=
  idealK1 e g * idealI e g * idealK3 x y c e g

/-- The five ideals `(I, K₁, K₃, M, J)` at the point with coordinates `(x, y, c, e)`, where `g = x y + c^2`. -/
def ideals (x y c e : R) : Ideal R × Ideal R × Ideal R × Ideal R × Ideal R :=
  (idealI e (gq x y c), idealK1 e (gq x y c), idealK3 x y c e (gq x y c),
    idealM x y c e (gq x y c), idealJ x y c e (gq x y c))

/-- The ideal `I_Σ = (B, e, g, A x, A y, A c)` on the chart `σ₁` of `NBl_I X_s` (Lemma 1.3). -/
def idealSigma1 (A B x y c e g : R) : Ideal R :=
  Ideal.span {B, e, g, A * x, A * y, A * c}

/-- The ideal `I_Σ = (e, Y, Z x, Z y, Z c)` on the chart `σ₂` of `NBl_I X_s` (Lemma 1.3). -/
def idealSigma2 (Y Z x y c e : R) : Ideal R :=
  Ideal.span {e, Y, Z * x, Z * y, Z * c}

end Ideals

/-! ### Lemma 1.4: the two charts of `NBl_I X_s` -/

section SigmaOne

variable {R : Type*} [CommRing R] {A B x y c e g : R}

/-- On `σ₁`, `A g^2 = e^3`. -/
theorem sigma1_e_cube (hAg : A * g = B * e) (hBg : B * g = e ^ 2) : e ^ 3 = A * g ^ 2 := by
  linear_combination (-g) * hAg - e * hBg

/-- On `σ₁`, `A^2 g = B^3`: at a point of the exceptional curve with `A ≠ 0` the germ is the hypersurface `x y + c^2 = B^3 A^(-2)` (proof of Lemma 1.3). -/
theorem sigma1_sq_mul_g (hAe : A * e = B ^ 2) (hAg : A * g = B * e) : A ^ 2 * g = B ^ 3 := by
  linear_combination A * hAg + B * hAe

/-- Lemma 1.4: on `σ₁`, `I O = (g^2)`. -/
theorem sigma1_idealI (hAg : A * g = B * e) (hBg : B * g = e ^ 2) :
    idealI e g = Ideal.span {g ^ 2} := by
  have h1 := sigma1_e_cube hAg hBg
  unfold idealI
  apply le_antisymm
  · span_le_tac
    · mem_lc A, h1
    · mem_tac 1
  · span_le_tac
    mem_tac 1

/-- Lemma 1.4: on `σ₁`, `(g^4) I_Σ = M`. -/
theorem sigma1_span_mul_idealSigma1 (hAg : A * g = B * e) (hBg : B * g = e ^ 2) :
    Ideal.span {g ^ 4} * idealSigma1 A B x y c e g = idealM x y c e g := by
  have h1 := sigma1_e_cube hAg hBg
  have hA : g ^ 4 * A = e ^ 3 * g ^ 2 := by linear_combination (-g ^ 2) * h1
  have hB : g ^ 4 * B = e ^ 2 * g ^ 3 := by linear_combination g ^ 3 * hBg
  have hAB : g ^ 4 * (A * B) = e ^ 5 * g := by linear_combination A * hB - e ^ 2 * g * h1
  have hAAe : g ^ 4 * (A ^ 2 * e) = e ^ 7 := by linear_combination A * e * hA - e ^ 4 * h1
  rw [idealSigma1, Ideal.span_mul_span, Set.singleton_mul]
  simp only [Set.image_insert_eq, Set.image_singleton]
  unfold idealM
  apply le_antisymm
  · span_le_tac
    · mem_lc 1, hB
    · mem_tac 1
    · mem_tac 1
    · mem_lc 1, x * hA
    · mem_lc 1, y * hA
    · mem_lc 1, c * hA
  · span_le_tac
    · mem_lc A ^ 2, -hAAe
    · mem_lc A, -hAB
    · mem_lc 1, (-x) * hA
    · mem_lc 1, (-y) * hA
    · mem_lc 1, (-c) * hA
    · mem_lc 1, -hB
    · mem_tac 1
    · mem_tac 1

/-- Lemma 1.4 on `σ₁`: `I_Σ · I^2 = M`. -/
theorem sigma1_idealSigma1_mul_idealI_sq (hAg : A * g = B * e) (hBg : B * g = e ^ 2) :
    idealSigma1 A B x y c e g * idealI e g ^ 2 = idealM x y c e g := by
  rw [sigma1_idealI hAg hBg, Ideal.span_singleton_pow, show (g ^ 2) ^ 2 = g ^ 4 by ring, mul_comm]
  exact sigma1_span_mul_idealSigma1 hAg hBg

/-- The chart `σ₁` is the toric chart `A = u^3/v^2`, `B = u^2/v`, `e = u`, `g = v`: these satisfy the three relations. -/
theorem sigma1_relations_of_field {K : Type*} [Field K] (u v : K) (hv : v ≠ 0) :
    u ^ 3 / v ^ 2 * u = (u ^ 2 / v) ^ 2 ∧ u ^ 3 / v ^ 2 * v = u ^ 2 / v * u ∧
      u ^ 2 / v * v = u ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

end SigmaOne

section SigmaTwo

variable {R : Type*} [CommRing R] {Y Z x y c e g : R}

/-- On `σ₂`, `Z g = Y^3`: the points of the exceptional curve are hypersurface points (proof of Lemma 1.3). -/
theorem sigma2_mul_g (hZ : e * Z = Y ^ 2) (hg : g = e * Y) : Z * g = Y ^ 3 := by
  subst hg
  linear_combination Y * hZ

/-- Lemma 1.4: on `σ₂`, `I O = (e^3)`. -/
theorem sigma2_idealI (hZ : e * Z = Y ^ 2) (hg : g = e * Y) :
    idealI e g = Ideal.span {e ^ 3} := by
  subst hg
  unfold idealI
  apply le_antisymm
  · span_le_tac
    · mem_tac 1
    · mem_lc Z, (-e ^ 2) * hZ
  · span_le_tac
    mem_tac 1

/-- Lemma 1.4: on `σ₂`, `(e^6) I_Σ = M`. -/
theorem sigma2_span_mul_idealSigma2 (hZ : e * Z = Y ^ 2) (hg : g = e * Y) :
    Ideal.span {e ^ 6} * idealSigma2 Y Z x y c e = idealM x y c e g := by
  subst hg
  rw [idealSigma2, Ideal.span_mul_span, Set.singleton_mul]
  simp only [Set.image_insert_eq, Set.image_singleton]
  unfold idealM
  apply le_antisymm
  · span_le_tac
    · mem_tac 1
    · mem_tac 1
    · mem_lc 1, (e ^ 5 * x) * hZ
    · mem_lc 1, (e ^ 5 * y) * hZ
    · mem_lc 1, (e ^ 5 * c) * hZ
  · span_le_tac
    · mem_tac 1
    · mem_tac 1
    · mem_lc 1, (-e ^ 5 * x) * hZ
    · mem_lc 1, (-e ^ 5 * y) * hZ
    · mem_lc 1, (-e ^ 5 * c) * hZ
    · mem_lc Z, (-e ^ 5 * Y) * hZ
    · mem_lc Z ^ 2, (-e ^ 5 * (e * Z + Y ^ 2)) * hZ
    · mem_lc Y * Z ^ 2, (-e ^ 5 * Y * (e * Z + Y ^ 2)) * hZ

/-- Lemma 1.4 on `σ₂`: `I_Σ · I^2 = M`. -/
theorem sigma2_idealSigma2_mul_idealI_sq (hZ : e * Z = Y ^ 2) (hg : g = e * Y) :
    idealSigma2 Y Z x y c e * idealI e g ^ 2 = idealM x y c e g := by
  rw [sigma2_idealI hZ hg, Ideal.span_singleton_pow, show (e ^ 3) ^ 2 = e ^ 6 by ring, mul_comm]
  exact sigma2_span_mul_idealSigma2 hZ hg

/-- The chart `σ₂` is the toric chart `Y = v/u`, `Z = v^2/u^3`, `e = u`, `g = v`: these satisfy the two relations. -/
theorem sigma2_relations_of_field {K : Type*} [Field K] (u v : K) (hu : u ≠ 0) :
    u * (v ^ 2 / u ^ 3) = (v / u) ^ 2 ∧ v = u * (v / u) := by
  refine ⟨?_, ?_⟩ <;> field_simp

end SigmaTwo

/-! ### Lemmas 3.1 to 3.3: the charts of `W_1` -/

section Charts

variable {R : Type*} [CommRing R]

/-- The quadric `x y + c^2 - e T` of the chart `Q = D(e)` of `Bl_S` (Section 3.1). -/
def quadQf (x y c e T : R) : R :=
  x * y + c ^ 2 - e * T

/-- On `Q`, `g = e T` (Section 3.1). -/
theorem gq_eq_of_quadQf (x y c e T : R) (h : quadQf x y c e T = 0) : gq x y c = e * T := by
  unfold quadQf at h
  unfold gq
  linear_combination h

/-- Lemma 3.2, chart `R_x`: the strict transform is `Y + C^2 - E T₁`. -/
theorem quadQf_Rx (ξ Y C E T₁ : R) :
    quadQf ξ (ξ * Y) (ξ * C) (ξ * E) (ξ * T₁) = ξ ^ 2 * (Y + C ^ 2 - E * T₁) := by
  unfold quadQf; ring

/-- Lemma 3.2, chart `R_y`: the strict transform is `X + C^2 - E T₁`. -/
theorem quadQf_Ry (η X C E T₁ : R) :
    quadQf (η * X) η (η * C) (η * E) (η * T₁) = η ^ 2 * (X + C ^ 2 - E * T₁) := by
  unfold quadQf; ring

/-- Lemma 3.2, chart `R_c`: the strict transform is `X Y + 1 - E T₁`. -/
theorem quadQf_Rc (γ X Y E T₁ : R) :
    quadQf (γ * X) (γ * Y) γ (γ * E) (γ * T₁) = γ ^ 2 * (X * Y + 1 - E * T₁) := by
  unfold quadQf; ring

/-- Lemma 3.2, chart `R_e`: the strict transform is `X Y + C^2 - T₁`. -/
theorem quadQf_Re (ε X Y C T₁ : R) :
    quadQf (ε * X) (ε * Y) (ε * C) ε (ε * T₁) = ε ^ 2 * (X * Y + C ^ 2 - T₁) := by
  unfold quadQf; ring

/-- Lemma 3.2, chart `R_T`: with `e = μ f` and `f = X Y + C^2` the quadric vanishes, and `g = μ^2 f`. -/
theorem quadQf_RT (μ X Y C : R) :
    quadQf (μ * X) (μ * Y) (μ * C) (μ * gq X Y C) μ = 0 ∧
      gq (μ * X) (μ * Y) (μ * C) = μ ^ 2 * gq X Y C := by
  unfold quadQf gq; constructor <;> ring

/-- Lemma 3.3, chart `V_X`: `f = X^2 W` with `W = Y' + C'^2`. -/
theorem gq_VX (X Y' C' : R) : gq X (X * Y') (X * C') = X ^ 2 * (Y' + C' ^ 2) := by
  unfold gq; ring

/-- Lemma 3.3, chart `V_C`: `f = C^2 w` with `w = X' Y' + 1`. -/
theorem gq_VC (C X' Y' : R) : gq (C * X') (C * Y') C = C ^ 2 * (X' * Y' + 1) := by
  unfold gq; ring

/-- Lemma 3.3, chart `V_μ`: `f = μ^2 f'` with `f' = X' Y' + C'^2`. -/
theorem gq_Vmu (μ X' Y' C' : R) : gq (μ * X') (μ * Y') (μ * C') = μ ^ 2 * gq X' Y' C' := by
  unfold gq; ring

/-- The composite of `R_T` and `V_X`: `(X, Y, C, μ) = (X, X (W - C'^2), X C', X μ')` gives `(x, y, c, e) = (X^2 μ', X^2 μ' (W - C'^2), X^2 μ' C', X^3 μ' W)`. -/
theorem compose_VX (X W C' μ' : R) :
    X * μ' * X = X ^ 2 * μ' ∧ X * μ' * (X * (W - C' ^ 2)) = X ^ 2 * μ' * (W - C' ^ 2) ∧
      X * μ' * (X * C') = X ^ 2 * μ' * C' ∧
        X * μ' * gq X (X * (W - C' ^ 2)) (X * C') = X ^ 3 * μ' * W := by
  unfold gq; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The composite of `R_T` and `V_C`: `(X, Y, C, μ) = (C X', C Y', C, C μ')` gives `(x, y, c, e) = (C^2 μ' X', C^2 μ' Y', C^2 μ', C^3 μ' (X' Y' + 1))`. -/
theorem compose_VC (C X' Y' μ' : R) :
    C * μ' * (C * X') = C ^ 2 * μ' * X' ∧ C * μ' * (C * Y') = C ^ 2 * μ' * Y' ∧
      C * μ' * C = C ^ 2 * μ' ∧
        C * μ' * gq (C * X') (C * Y') C = C ^ 3 * μ' * (X' * Y' + 1) := by
  unfold gq; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The composite of `R_T` and `V_μ`: `(X, Y, C, μ) = (μ X', μ Y', μ C', μ)` gives `(x, y, c, e) = (μ^2 X', μ^2 Y', μ^2 C', μ^3 f')`. -/
theorem compose_Vmu (μ X' Y' C' : R) :
    μ * (μ * X') = μ ^ 2 * X' ∧ μ * (μ * Y') = μ ^ 2 * Y' ∧ μ * (μ * C') = μ ^ 2 * C' ∧
      μ * gq (μ * X') (μ * Y') (μ * C') = μ ^ 3 * gq X' Y' C' := by
  unfold gq; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Section 3.2: on `Q`, where `g = e T`, `I O_Q = e^2 (e, T^2)`. -/
theorem idealI_Q (e T : R) : idealI e (e * T) = Ideal.span {e ^ 2 * e, e ^ 2 * T ^ 2} := by
  unfold idealI
  apply le_antisymm <;> span_le_tac <;> mem_tac 1

/-- Section 3.2: on `R_T`, where `e = μ f` and `g = μ^2 f`, `I O = μ^3 f^2 (f, μ)`. -/
theorem idealI_RT (μ f : R) :
    idealI (μ * f) (μ ^ 2 * f) = Ideal.span {μ ^ 3 * f ^ 2 * f, μ ^ 3 * f ^ 2 * μ} := by
  unfold idealI
  apply le_antisymm <;> span_le_tac <;> mem_tac 1

/-- Proposition 3.5: the generator `e^3 g` of `K₃` is redundant where `g = e T` (the charts over `Q`). -/
theorem idealK3_eq_of_g_eq (x y c e T : R) :
    idealK3 x y c e (e * T) =
      Ideal.span {e ^ 4, e ^ 2 * (e * T) * x, e ^ 2 * (e * T) * y, e ^ 2 * (e * T) * c,
        (e * T) ^ 3} := by
  unfold idealK3
  apply le_antisymm <;> span_le_tac <;> first | mem_tac 1 | mem_tac T

/-- Proposition 3.5: the generator `e^3 g` of `K₃` is redundant where `e = g τ` (the chart `G`). -/
theorem idealK3_eq_of_e_eq (x y c g τ : R) :
    idealK3 x y c (g * τ) g =
      Ideal.span {(g * τ) ^ 4, (g * τ) ^ 2 * g * x, (g * τ) ^ 2 * g * y,
        (g * τ) ^ 2 * g * c, g ^ 3} := by
  unfold idealK3
  apply le_antisymm <;> span_le_tac <;> first | mem_tac 1 | mem_tac (g * τ ^ 3)

end Charts

/-! ### Proposition 3.5: the toroidal forms -/

section TypeSGz

variable {R : Type*} [CommRing R]

/-- The forms of `(I, K₁, K₃, M, J)` on the pieces of type `{S, G, z}` (Proposition 3.5, first row): `z^3 S^2 (S, G^2 z)`, `z^2 S (S, G)`, `z^4 S^3 (S, G z)`, `z^7 S^5 (S^2, S G, G^2 z)` and `z^9 S^6 (S^3, S^2 G, S G^2 z, G^4 z^2)`. -/
def formSGz (z S G : R) : Ideal R × Ideal R × Ideal R × Ideal R × Ideal R :=
  (Ideal.span {z ^ 3 * S ^ 2 * S, z ^ 3 * S ^ 2 * (G ^ 2 * z)},
    Ideal.span {z ^ 2 * S * S, z ^ 2 * S * G},
    Ideal.span {z ^ 4 * S ^ 3 * S, z ^ 4 * S ^ 3 * (G * z)},
    Ideal.span {z ^ 7 * S ^ 5 * S ^ 2, z ^ 7 * S ^ 5 * (S * G), z ^ 7 * S ^ 5 * (G ^ 2 * z)},
    Ideal.span {z ^ 9 * S ^ 6 * S ^ 3, z ^ 9 * S ^ 6 * (S ^ 2 * G),
      z ^ 9 * S ^ 6 * (S * G ^ 2 * z), z ^ 9 * S ^ 6 * (G ^ 4 * z ^ 2)})

/-- Type `{S, G, z}`: with `e = z S` and `g = z^2 S G`, `I = z^3 S^2 (S, G^2 z)`. -/
theorem idealI_SGz (z S G : R) :
    idealI (z * S) (z ^ 2 * S * G) = Ideal.span {z ^ 3 * S ^ 2 * S, z ^ 3 * S ^ 2 * (G ^ 2 * z)} := by
  unfold idealI
  apply le_antisymm <;> span_le_tac <;> mem_tac 1

/-- Type `{S, G, z}`: `K₁ = z^2 S (S, G)`. -/
theorem idealK1_SGz (z S G : R) :
    idealK1 (z * S) (z ^ 2 * S * G) = Ideal.span {z ^ 2 * S * S, z ^ 2 * S * G} := by
  unfold idealK1
  apply le_antisymm <;> span_le_tac <;> mem_tac 1

/-- Type `{S, G, z}`: `K₃ = z^4 S^3 (S, G z)`, when `x, y, c` are multiples of `z` and `z ∈ (x, y, c)`. -/
theorem idealK3_SGz (z S G x y c : R) (hx : z ∣ x) (hy : z ∣ y) (hc : z ∣ c)
    (hz : ∃ a b d : R, z = a * x + b * y + d * c) :
    idealK3 x y c (z * S) (z ^ 2 * S * G) =
      Ideal.span {z ^ 4 * S ^ 3 * S, z ^ 4 * S ^ 3 * (G * z)} := by
  obtain ⟨a, b, d, hz⟩ := hz
  obtain ⟨x₁, rfl⟩ := hx
  obtain ⟨y₁, rfl⟩ := hy
  obtain ⟨c₁, rfl⟩ := hc
  unfold idealK3
  apply le_antisymm
  · span_le_tac
    · mem_tac 1
    · mem_tac x₁
    · mem_tac y₁
    · mem_tac c₁
    · mem_tac S
    · mem_tac (z * G ^ 2)
  · span_le_tac
    · mem_tac 1
    · have h : z ^ 4 * S ^ 3 * (G * z) =
          a * ((z * S) ^ 2 * (z ^ 2 * S * G) * (z * x₁)) +
            b * ((z * S) ^ 2 * (z ^ 2 * S * G) * (z * y₁)) +
              d * ((z * S) ^ 2 * (z ^ 2 * S * G) * (z * c₁)) := by
        linear_combination (z ^ 4 * S ^ 3 * G) * hz
      rw [h]
      exact add_mem (add_mem (Ideal.mul_mem_left _ _ (by mem_tac 1))
        (Ideal.mul_mem_left _ _ (by mem_tac 1))) (Ideal.mul_mem_left _ _ (by mem_tac 1))

/-- Type `{S, G, z}`: `M = z^7 S^5 (S^2, S G, G^2 z)`. -/
theorem idealM_SGz (z S G x y c : R) (hx : z ∣ x) (hy : z ∣ y) (hc : z ∣ c)
    (hz : ∃ a b d : R, z = a * x + b * y + d * c) :
    idealM x y c (z * S) (z ^ 2 * S * G) =
      Ideal.span {z ^ 7 * S ^ 5 * S ^ 2, z ^ 7 * S ^ 5 * (S * G), z ^ 7 * S ^ 5 * (G ^ 2 * z)} := by
  obtain ⟨a, b, d, hz⟩ := hz
  obtain ⟨x₁, rfl⟩ := hx
  obtain ⟨y₁, rfl⟩ := hy
  obtain ⟨c₁, rfl⟩ := hc
  unfold idealM
  apply le_antisymm
  · span_le_tac
    · mem_tac 1
    · mem_tac 1
    · mem_tac x₁
    · mem_tac y₁
    · mem_tac c₁
    · mem_tac G
    · mem_tac (z * G ^ 2)
    · mem_tac (z ^ 2 * G ^ 3)
  · span_le_tac
    · mem_tac 1
    · mem_tac 1
    · have h : z ^ 7 * S ^ 5 * (G ^ 2 * z) =
          a * ((z * S) ^ 3 * (z ^ 2 * S * G) ^ 2 * (z * x₁)) +
            b * ((z * S) ^ 3 * (z ^ 2 * S * G) ^ 2 * (z * y₁)) +
              d * ((z * S) ^ 3 * (z ^ 2 * S * G) ^ 2 * (z * c₁)) := by
        linear_combination (z ^ 7 * S ^ 5 * G ^ 2) * hz
      rw [h]
      exact add_mem (add_mem (Ideal.mul_mem_left _ _ (by mem_tac 1))
        (Ideal.mul_mem_left _ _ (by mem_tac 1))) (Ideal.mul_mem_left _ _ (by mem_tac 1))

/-- Type `{S, G, z}`: `J = K₁ I K₃ = z^9 S^6 (S^3, S^2 G, S G^2 z, G^4 z^2)`. -/
theorem idealJ_SGz (z S G x y c : R) (hx : z ∣ x) (hy : z ∣ y) (hc : z ∣ c)
    (hz : ∃ a b d : R, z = a * x + b * y + d * c) :
    idealJ x y c (z * S) (z ^ 2 * S * G) =
      Ideal.span {z ^ 9 * S ^ 6 * S ^ 3, z ^ 9 * S ^ 6 * (S ^ 2 * G),
        z ^ 9 * S ^ 6 * (S * G ^ 2 * z), z ^ 9 * S ^ 6 * (G ^ 4 * z ^ 2)} := by
  rw [idealJ, idealK1_SGz, idealI_SGz, idealK3_SGz z S G x y c hx hy hc hz, Ideal.span_mul_span,
    Ideal.span_mul_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro w hw
    rw [SetLike.mem_coe]
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, d, hd, rfl⟩ := hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first | mem_tac 1 | mem_tac z | mem_tac (z * G) | mem_tac G
  · span_le_tac
    · exact mem_span_mul3 (z ^ 2 * S * S) (z ^ 3 * S ^ 2 * S) (z ^ 4 * S ^ 3 * S)
        (by set_mem) (by set_mem) (by set_mem) (by ring1)
    · exact mem_span_mul3 (z ^ 2 * S * G) (z ^ 3 * S ^ 2 * S) (z ^ 4 * S ^ 3 * S)
        (by set_mem) (by set_mem) (by set_mem) (by ring1)
    · exact mem_span_mul3 (z ^ 2 * S * G) (z ^ 3 * S ^ 2 * S) (z ^ 4 * S ^ 3 * (G * z))
        (by set_mem) (by set_mem) (by set_mem) (by ring1)
    · exact mem_span_mul3 (z ^ 2 * S * G) (z ^ 3 * S ^ 2 * (G ^ 2 * z)) (z ^ 4 * S ^ 3 * (G * z))
        (by set_mem) (by set_mem) (by set_mem) (by ring1)

/-- Proposition 3.5 on the pieces of type `{S, G, z}`: if `e = z S`, `g = z^2 S G`, the coordinates `x, y, c` are multiples of `z` and `z ∈ (x, y, c)`, then the five ideals have the forms `formSGz z S G`. -/
theorem ideals_SGz (z S G x y c : R) (hx : z ∣ x) (hy : z ∣ y) (hc : z ∣ c)
    (hz : ∃ a b d : R, z = a * x + b * y + d * c) (hg : gq x y c = z ^ 2 * S * G) :
    ideals x y c (z * S) = formSGz z S G := by
  rw [ideals, formSGz, hg, idealI_SGz, idealK1_SGz, idealK3_SGz z S G x y c hx hy hc hz,
    idealM_SGz z S G x y c hx hy hc hz, idealJ_SGz z S G x y c hx hy hc hz]

/-- Proposition 3.5 on `R_x`: `x = ξ`, `y = ξ (E T₁ - C^2)`, `c = ξ C`, `e = ξ E`, with `S = E`, `G = T₁`, `z = ξ`. -/
theorem ideals_Rx (ξ C E T₁ : R) :
    ideals ξ (ξ * (E * T₁ - C ^ 2)) (ξ * C) (ξ * E) = formSGz ξ E T₁ :=
  ideals_SGz ξ E T₁ _ _ _ (dvd_refl _) (dvd_mul_right _ _) (dvd_mul_right _ _)
    ⟨1, 0, 0, by ring⟩ (by unfold gq; ring)

/-- Proposition 3.5 on `R_y`: `x = η (E T₁ - C^2)`, `y = η`, `c = η C`, `e = η E`. -/
theorem ideals_Ry (η C E T₁ : R) :
    ideals (η * (E * T₁ - C ^ 2)) η (η * C) (η * E) = formSGz η E T₁ :=
  ideals_SGz η E T₁ _ _ _ (dvd_mul_right _ _) (dvd_refl _) (dvd_mul_right _ _)
    ⟨0, 1, 0, by ring⟩ (by unfold gq; ring)

/-- Proposition 3.5 on `R_c` (so on `R_c ∩ D(X)` and `R_c ∩ D(Y)`): `x = γ X`, `y = γ Y`, `c = γ`, `e = γ E`, with `X Y + 1 = E T₁`. -/
theorem ideals_Rc (γ X Y E T₁ : R) (hR : X * Y + 1 = E * T₁) :
    ideals (γ * X) (γ * Y) γ (γ * E) = formSGz γ E T₁ :=
  ideals_SGz γ E T₁ _ _ _ (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_refl _)
    ⟨0, 0, 1, by ring⟩ (by unfold gq; linear_combination γ ^ 2 * hR)

end TypeSGz

section TypeSzv

variable {R : Type*} [CommRing R]

/-- The forms of `(I, K₁, K₃, M, J)` on the pieces of type `{S, z, v}` (Proposition 3.5, second row): `v^8 z^3 S^2 (z, S v)`, `v^4 z^2 S`, `v^12 z^4 S^3 (S, z)`, `v^18 z^7 S^5 (z, S v)` and `v^24 z^9 S^6 (z^2, S z, S^2 v)`. -/
def formSzv (v z S : R) : Ideal R × Ideal R × Ideal R × Ideal R × Ideal R :=
  (Ideal.span {v ^ 8 * z ^ 3 * S ^ 2 * z, v ^ 8 * z ^ 3 * S ^ 2 * (S * v)},
    Ideal.span {v ^ 4 * z ^ 2 * S},
    Ideal.span {v ^ 12 * z ^ 4 * S ^ 3 * S, v ^ 12 * z ^ 4 * S ^ 3 * z},
    Ideal.span {v ^ 18 * z ^ 7 * S ^ 5 * z, v ^ 18 * z ^ 7 * S ^ 5 * (S * v)},
    Ideal.span {v ^ 24 * z ^ 9 * S ^ 6 * z ^ 2, v ^ 24 * z ^ 9 * S ^ 6 * (S * z),
      v ^ 24 * z ^ 9 * S ^ 6 * (S ^ 2 * v)})

/-- Type `{S, z, v}`: with `e = v^3 z S` and `g = v^4 z^2 S`, `I = v^8 z^3 S^2 (z, S v)`. -/
theorem idealI_Szv (v z S : R) :
    idealI (v ^ 3 * z * S) (v ^ 4 * z ^ 2 * S) =
      Ideal.span {v ^ 8 * z ^ 3 * S ^ 2 * z, v ^ 8 * z ^ 3 * S ^ 2 * (S * v)} := by
  unfold idealI
  apply le_antisymm <;> span_le_tac <;> mem_tac 1

/-- Type `{S, z, v}`: `K₁ = (v^4 z^2 S)`. -/
theorem idealK1_Szv (v z S : R) :
    idealK1 (v ^ 3 * z * S) (v ^ 4 * z ^ 2 * S) = Ideal.span {v ^ 4 * z ^ 2 * S} := by
  unfold idealK1
  apply le_antisymm
  · span_le_tac
    · mem_tac (v ^ 2 * S)
    · mem_tac 1
  · span_le_tac
    mem_tac 1

/-- Type `{S, z, v}`: `K₃ = v^12 z^4 S^3 (S, z)`, when `x, y, c` are multiples of `v^2 z` and `v^2 z ∈ (x, y, c)`. -/
theorem idealK3_Szv (v z S x y c : R) (hx : v ^ 2 * z ∣ x) (hy : v ^ 2 * z ∣ y)
    (hc : v ^ 2 * z ∣ c) (hz : ∃ a b d : R, v ^ 2 * z = a * x + b * y + d * c) :
    idealK3 x y c (v ^ 3 * z * S) (v ^ 4 * z ^ 2 * S) =
      Ideal.span {v ^ 12 * z ^ 4 * S ^ 3 * S, v ^ 12 * z ^ 4 * S ^ 3 * z} := by
  obtain ⟨a, b, d, hz⟩ := hz
  obtain ⟨x₁, rfl⟩ := hx
  obtain ⟨y₁, rfl⟩ := hy
  obtain ⟨c₁, rfl⟩ := hc
  unfold idealK3
  apply le_antisymm
  · span_le_tac
    · mem_tac 1
    · mem_tac x₁
    · mem_tac y₁
    · mem_tac c₁
    · mem_tac (v * S)
    · mem_tac z
  · span_le_tac
    · mem_tac 1
    · have h : v ^ 12 * z ^ 4 * S ^ 3 * z =
          a * ((v ^ 3 * z * S) ^ 2 * (v ^ 4 * z ^ 2 * S) * (v ^ 2 * z * x₁)) +
            b * ((v ^ 3 * z * S) ^ 2 * (v ^ 4 * z ^ 2 * S) * (v ^ 2 * z * y₁)) +
              d * ((v ^ 3 * z * S) ^ 2 * (v ^ 4 * z ^ 2 * S) * (v ^ 2 * z * c₁)) := by
        linear_combination (v ^ 10 * z ^ 4 * S ^ 3) * hz
      rw [h]
      exact add_mem (add_mem (Ideal.mul_mem_left _ _ (by mem_tac 1))
        (Ideal.mul_mem_left _ _ (by mem_tac 1))) (Ideal.mul_mem_left _ _ (by mem_tac 1))

/-- Type `{S, z, v}`: `M = v^18 z^7 S^5 (z, S v)`. -/
theorem idealM_Szv (v z S x y c : R) (hx : v ^ 2 * z ∣ x) (hy : v ^ 2 * z ∣ y)
    (hc : v ^ 2 * z ∣ c) :
    idealM x y c (v ^ 3 * z * S) (v ^ 4 * z ^ 2 * S) =
      Ideal.span {v ^ 18 * z ^ 7 * S ^ 5 * z, v ^ 18 * z ^ 7 * S ^ 5 * (S * v)} := by
  obtain ⟨x₁, rfl⟩ := hx
  obtain ⟨y₁, rfl⟩ := hy
  obtain ⟨c₁, rfl⟩ := hc
  unfold idealM
  apply le_antisymm
  · span_le_tac
    · mem_tac (v ^ 2 * S)
    · mem_tac 1
    · mem_tac (v * x₁)
    · mem_tac (v * y₁)
    · mem_tac (v * c₁)
    · mem_tac 1
    · mem_tac (v * z)
    · mem_tac (v ^ 2 * z ^ 2)
  · span_le_tac <;> mem_tac 1

/-- Type `{S, z, v}`: `J = K₁ I K₃ = v^24 z^9 S^6 (z^2, S z, S^2 v)`. -/
theorem idealJ_Szv (v z S x y c : R) (hx : v ^ 2 * z ∣ x) (hy : v ^ 2 * z ∣ y)
    (hc : v ^ 2 * z ∣ c) (hz : ∃ a b d : R, v ^ 2 * z = a * x + b * y + d * c) :
    idealJ x y c (v ^ 3 * z * S) (v ^ 4 * z ^ 2 * S) =
      Ideal.span {v ^ 24 * z ^ 9 * S ^ 6 * z ^ 2, v ^ 24 * z ^ 9 * S ^ 6 * (S * z),
        v ^ 24 * z ^ 9 * S ^ 6 * (S ^ 2 * v)} := by
  rw [idealJ, idealK1_Szv, idealI_Szv, idealK3_Szv v z S x y c hx hy hc hz, Ideal.span_mul_span,
    Ideal.span_mul_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro w hw
    rw [SetLike.mem_coe]
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, d, hd, rfl⟩ := hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hd
    subst ha
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> first | mem_tac 1 | mem_tac v
  · span_le_tac
    · exact mem_span_mul3 (v ^ 4 * z ^ 2 * S) (v ^ 8 * z ^ 3 * S ^ 2 * z)
        (v ^ 12 * z ^ 4 * S ^ 3 * z) (by set_mem) (by set_mem) (by set_mem) (by ring1)
    · exact mem_span_mul3 (v ^ 4 * z ^ 2 * S) (v ^ 8 * z ^ 3 * S ^ 2 * z)
        (v ^ 12 * z ^ 4 * S ^ 3 * S) (by set_mem) (by set_mem) (by set_mem) (by ring1)
    · exact mem_span_mul3 (v ^ 4 * z ^ 2 * S) (v ^ 8 * z ^ 3 * S ^ 2 * (S * v))
        (v ^ 12 * z ^ 4 * S ^ 3 * S) (by set_mem) (by set_mem) (by set_mem) (by ring1)

/-- Proposition 3.5 on the pieces of type `{S, z, v}`: if `e = v^3 z S`, `g = v^4 z^2 S`, the coordinates `x, y, c` are multiples of `v^2 z` and `v^2 z ∈ (x, y, c)`, then the five ideals have the forms `formSzv v z S`. -/
theorem ideals_Szv (v z S x y c : R) (hx : v ^ 2 * z ∣ x) (hy : v ^ 2 * z ∣ y)
    (hc : v ^ 2 * z ∣ c) (hz : ∃ a b d : R, v ^ 2 * z = a * x + b * y + d * c)
    (hg : gq x y c = v ^ 4 * z ^ 2 * S) :
    ideals x y c (v ^ 3 * z * S) = formSzv v z S := by
  rw [ideals, formSzv, hg, idealI_Szv, idealK1_Szv, idealK3_Szv v z S x y c hx hy hc hz,
    idealM_Szv v z S x y c hx hy hc, idealJ_Szv v z S x y c hx hy hc hz]

/-- Proposition 3.5 on `V_X`: `(x, y, c, e) = (X^2 μ', X^2 μ' (W - C'^2), X^2 μ' C', X^3 μ' W)`, with `S = W`, `z = μ'`, `v = X`. -/
theorem ideals_VX (X W C' μ' : R) :
    ideals (X ^ 2 * μ') (X ^ 2 * μ' * (W - C' ^ 2)) (X ^ 2 * μ' * C') (X ^ 3 * μ' * W) =
      formSzv X μ' W :=
  ideals_Szv X μ' W _ _ _ (dvd_refl _) (dvd_mul_right _ _) (dvd_mul_right _ _)
    ⟨1, 0, 0, by ring⟩ (by unfold gq; ring)

/-- Proposition 3.5 on `V_Y`: the same with `x` and `y` exchanged. -/
theorem ideals_VY (Y W C' μ' : R) :
    ideals (Y ^ 2 * μ' * (W - C' ^ 2)) (Y ^ 2 * μ') (Y ^ 2 * μ' * C') (Y ^ 3 * μ' * W) =
      formSzv Y μ' W :=
  ideals_Szv Y μ' W _ _ _ (dvd_mul_right _ _) (dvd_refl _) (dvd_mul_right _ _)
    ⟨0, 1, 0, by ring⟩ (by unfold gq; ring)

/-- Proposition 3.5 on `V_C` (so on `V_C ∩ D(X')` and `V_C ∩ D(Y')`): `(x, y, c, e) = (C^2 μ' X', C^2 μ' Y', C^2 μ', C^3 μ' w)` with `w = X' Y' + 1`. -/
theorem ideals_VC (C X' Y' μ' : R) :
    ideals (C ^ 2 * μ' * X') (C ^ 2 * μ' * Y') (C ^ 2 * μ') (C ^ 3 * μ' * (X' * Y' + 1)) =
      formSzv C μ' (X' * Y' + 1) :=
  ideals_Szv C μ' (X' * Y' + 1) _ _ _ (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_refl _)
    ⟨0, 0, 1, by ring⟩ (by unfold gq; ring)

/-- The forms of Proposition 3.5 on `V_C ∩ D(w)`, up to the unit `w`: `v^8 z^3 (z, v)`, `v^4 z^2`, `v^12 z^4`, `v^18 z^7 (z, v)`, `v^24 z^9 (z, v)`. -/
def formSzvUnit (v z : R) : Ideal R × Ideal R × Ideal R × Ideal R × Ideal R :=
  (Ideal.span {v ^ 8 * z ^ 3 * z, v ^ 8 * z ^ 3 * v}, Ideal.span {v ^ 4 * z ^ 2},
    Ideal.span {v ^ 12 * z ^ 4}, Ideal.span {v ^ 18 * z ^ 7 * z, v ^ 18 * z ^ 7 * v},
    Ideal.span {v ^ 24 * z ^ 9 * z, v ^ 24 * z ^ 9 * v})

/-- If `S` is a unit, the forms of type `{S, z, v}` become `formSzvUnit v z`. -/
theorem formSzv_of_isUnit (v z S : R) (hS : IsUnit S) : formSzv v z S = formSzvUnit v z := by
  obtain ⟨S', hS'⟩ := hS.exists_right_inv
  have hp : ∀ n : ℕ, (S * S') ^ n = 1 := fun n => by rw [hS', one_pow]
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  have h7 := hp 7
  have h8 := hp 8
  have hI : Ideal.span {v ^ 8 * z ^ 3 * S ^ 2 * z, v ^ 8 * z ^ 3 * S ^ 2 * (S * v)} =
      Ideal.span {v ^ 8 * z ^ 3 * z, v ^ 8 * z ^ 3 * v} := by
    apply le_antisymm
    · span_le_tac
      · mem_tac (S ^ 2)
      · mem_tac (S ^ 3)
    · span_le_tac
      · mem_lc S' ^ 2, (-(v ^ 8 * z ^ 3 * z)) * h2
      · mem_lc S' ^ 3, (-(v ^ 8 * z ^ 3 * v)) * h3
  have hK1 : Ideal.span {v ^ 4 * z ^ 2 * S} = Ideal.span {v ^ 4 * z ^ 2} := by
    rw [show v ^ 4 * z ^ 2 * S = S * (v ^ 4 * z ^ 2) by ring]
    exact Ideal.span_singleton_mul_left_unit hS _
  have hK3 : Ideal.span {v ^ 12 * z ^ 4 * S ^ 3 * S, v ^ 12 * z ^ 4 * S ^ 3 * z} =
      Ideal.span {v ^ 12 * z ^ 4} := by
    apply le_antisymm
    · span_le_tac
      · mem_tac (S ^ 4)
      · mem_tac (S ^ 3 * z)
    · span_le_tac
      mem_lc S' ^ 4, (-(v ^ 12 * z ^ 4)) * h4
  have hM : Ideal.span {v ^ 18 * z ^ 7 * S ^ 5 * z, v ^ 18 * z ^ 7 * S ^ 5 * (S * v)} =
      Ideal.span {v ^ 18 * z ^ 7 * z, v ^ 18 * z ^ 7 * v} := by
    apply le_antisymm
    · span_le_tac
      · mem_tac (S ^ 5)
      · mem_tac (S ^ 6)
    · span_le_tac
      · mem_lc S' ^ 5, (-(v ^ 18 * z ^ 7 * z)) * h5
      · mem_lc S' ^ 6, (-(v ^ 18 * z ^ 7 * v)) * h6
  have hJ : Ideal.span {v ^ 24 * z ^ 9 * S ^ 6 * z ^ 2, v ^ 24 * z ^ 9 * S ^ 6 * (S * z),
      v ^ 24 * z ^ 9 * S ^ 6 * (S ^ 2 * v)} =
      Ideal.span {v ^ 24 * z ^ 9 * z, v ^ 24 * z ^ 9 * v} := by
    apply le_antisymm
    · span_le_tac
      · mem_tac (S ^ 6 * z)
      · mem_tac (S ^ 7)
      · mem_tac (S ^ 8)
    · span_le_tac
      · mem_lc S' ^ 7, (-(v ^ 24 * z ^ 9 * z)) * h7
      · mem_lc S' ^ 8, (-(v ^ 24 * z ^ 9 * v)) * h8
  rw [formSzv, formSzvUnit, hI, hK1, hK3, hM, hJ]

/-- Proposition 3.5 on `V_C ∩ D(w)`: where `w = X' Y' + 1` is a unit, the ideals are `(unit) v^8 z^3 (z, v)`, `(unit) v^4 z^2`, `(unit) v^12 z^4`, `(unit) v^18 z^7 (z, v)`, `(unit) v^24 z^9 (z, v)` with `v = C`, `z = μ'`. -/
theorem ideals_VC_of_isUnit (C X' Y' μ' : R) (hw : IsUnit (X' * Y' + 1)) :
    ideals (C ^ 2 * μ' * X') (C ^ 2 * μ' * Y') (C ^ 2 * μ') (C ^ 3 * μ' * (X' * Y' + 1)) =
      formSzvUnit C μ' := by
  rw [ideals_VC, formSzv_of_isUnit _ _ _ hw]

end TypeSzv

section Principal

variable {R : Type*} [CommRing R]

/-- The principal forms `(z^3), (z^2), (z^4), (z^7), (z^9)` of `I, K₁, K₃, M, J` on `R_c ∩ D(E)` and `R_e` (Proposition 3.5). -/
def formPrincipal (z : R) : Ideal R × Ideal R × Ideal R × Ideal R × Ideal R :=
  (Ideal.span {z ^ 3}, Ideal.span {z ^ 2}, Ideal.span {z ^ 4}, Ideal.span {z ^ 7},
    Ideal.span {z ^ 9})

/-- If `e = z u` with `u` a unit, `g = z^2 G` and `x, y, c` are multiples of `z`, then the five ideals are `(z^3), (z^2), (z^4), (z^7), (z^9)`. -/
theorem ideals_principal (z u G x y c : R) (hu : IsUnit u) (hx : z ∣ x) (hy : z ∣ y)
    (hc : z ∣ c) (hg : gq x y c = z ^ 2 * G) :
    ideals x y c (z * u) = formPrincipal z := by
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  obtain ⟨x₁, rfl⟩ := hx
  obtain ⟨y₁, rfl⟩ := hy
  obtain ⟨c₁, rfl⟩ := hc
  have hI : idealI (z * u) (z ^ 2 * G) = Ideal.span {z ^ 3} := by
    unfold idealI
    apply le_antisymm
    · span_le_tac
      · mem_tac (u ^ 3)
      · mem_tac (z * G ^ 2)
    · span_le_tac
      exact mem_span_insert_of_eq_mul _ (pow_eq_inv_pow_mul hu' 3)
  have hK1 : idealK1 (z * u) (z ^ 2 * G) = Ideal.span {z ^ 2} := by
    unfold idealK1
    apply le_antisymm
    · span_le_tac
      · mem_tac (u ^ 2)
      · mem_tac G
    · span_le_tac
      exact mem_span_insert_of_eq_mul _ (pow_eq_inv_pow_mul hu' 2)
  have hK3 : idealK3 (z * x₁) (z * y₁) (z * c₁) (z * u) (z ^ 2 * G) = Ideal.span {z ^ 4} := by
    unfold idealK3
    apply le_antisymm
    · span_le_tac
      · mem_tac (u ^ 4)
      · mem_tac (z * u ^ 2 * G * x₁)
      · mem_tac (z * u ^ 2 * G * y₁)
      · mem_tac (z * u ^ 2 * G * c₁)
      · mem_tac (z * u ^ 3 * G)
      · mem_tac (z ^ 2 * G ^ 3)
    · span_le_tac
      exact mem_span_insert_of_eq_mul _ (pow_eq_inv_pow_mul hu' 4)
  have hM : idealM (z * x₁) (z * y₁) (z * c₁) (z * u) (z ^ 2 * G) = Ideal.span {z ^ 7} := by
    unfold idealM
    apply le_antisymm
    · span_le_tac
      · mem_tac (u ^ 7)
      · mem_tac (u ^ 5 * G)
      · mem_tac (z * u ^ 3 * G ^ 2 * x₁)
      · mem_tac (z * u ^ 3 * G ^ 2 * y₁)
      · mem_tac (z * u ^ 3 * G ^ 2 * c₁)
      · mem_tac (z * u ^ 2 * G ^ 3)
      · mem_tac (z ^ 2 * u * G ^ 4)
      · mem_tac (z ^ 3 * G ^ 5)
    · span_le_tac
      exact mem_span_insert_of_eq_mul _ (pow_eq_inv_pow_mul hu' 7)
  rw [ideals, formPrincipal, hg, hI, hK1, hK3, hM, idealJ, hI, hK1, hK3,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    show z ^ 2 * z ^ 3 * z ^ 4 = z ^ 9 by ring]

/-- Proposition 3.5 on `R_c ∩ D(E)`: where `E` is a unit, the ideals are `γ^3, γ^2, γ^4, γ^7, γ^9`. -/
theorem ideals_Rc_of_isUnit (γ X Y E T₁ : R) (hR : X * Y + 1 = E * T₁) (hE : IsUnit E) :
    ideals (γ * X) (γ * Y) γ (γ * E) = formPrincipal γ :=
  ideals_principal γ E (E * T₁) _ _ _ hE (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_refl _)
    (by unfold gq; linear_combination γ ^ 2 * hR)

/-- Proposition 3.5 on `R_e`: `(x, y, c, e) = (ε X, ε Y, ε C, ε)`, and the ideals are `ε^3, ε^2, ε^4, ε^7, ε^9`. -/
theorem ideals_Re (ε X Y C : R) : ideals (ε * X) (ε * Y) (ε * C) ε = formPrincipal ε := by
  have h := ideals_principal ε 1 (X * Y + C ^ 2) (ε * X) (ε * Y) (ε * C) isUnit_one
    (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_right _ _) (by unfold gq; ring)
  rwa [mul_one] at h

/-- The principal forms `μ^8 f'^2, μ^4 f', μ^12 f'^3, μ^18 f'^5, μ^24 f'^6` on `V_μ` (Proposition 3.5). -/
def formVmu (v S : R) : Ideal R × Ideal R × Ideal R × Ideal R × Ideal R :=
  (Ideal.span {v ^ 8 * S ^ 2}, Ideal.span {v ^ 4 * S}, Ideal.span {v ^ 12 * S ^ 3},
    Ideal.span {v ^ 18 * S ^ 5}, Ideal.span {v ^ 24 * S ^ 6})

/-- Proposition 3.5 on `V_μ`: `(x, y, c, e) = (μ^2 X', μ^2 Y', μ^2 C', μ^3 f')` with `f' = X' Y' + C'^2` and `g = μ^4 f'`. -/
theorem ideals_Vmu (μ X' Y' C' : R) :
    ideals (μ ^ 2 * X') (μ ^ 2 * Y') (μ ^ 2 * C') (μ ^ 3 * gq X' Y' C') =
      formVmu μ (gq X' Y' C') := by
  have hg : gq (μ ^ 2 * X') (μ ^ 2 * Y') (μ ^ 2 * C') = μ ^ 4 * gq X' Y' C' := by
    unfold gq; ring
  generalize gq X' Y' C' = S at hg ⊢
  have hI : idealI (μ ^ 3 * S) (μ ^ 4 * S) = Ideal.span {μ ^ 8 * S ^ 2} := by
    unfold idealI
    apply le_antisymm
    · span_le_tac
      · mem_tac (μ * S)
      · mem_tac 1
    · span_le_tac
      mem_tac 1
  have hK1 : idealK1 (μ ^ 3 * S) (μ ^ 4 * S) = Ideal.span {μ ^ 4 * S} := by
    unfold idealK1
    apply le_antisymm
    · span_le_tac
      · mem_tac (μ ^ 2 * S)
      · mem_tac 1
    · span_le_tac
      mem_tac 1
  have hK3 : idealK3 (μ ^ 2 * X') (μ ^ 2 * Y') (μ ^ 2 * C') (μ ^ 3 * S) (μ ^ 4 * S) =
      Ideal.span {μ ^ 12 * S ^ 3} := by
    unfold idealK3
    apply le_antisymm
    · span_le_tac
      · mem_tac S
      · mem_tac X'
      · mem_tac Y'
      · mem_tac C'
      · mem_tac (μ * S)
      · mem_tac 1
    · span_le_tac
      mem_tac 1
  have hM : idealM (μ ^ 2 * X') (μ ^ 2 * Y') (μ ^ 2 * C') (μ ^ 3 * S) (μ ^ 4 * S) =
      Ideal.span {μ ^ 18 * S ^ 5} := by
    unfold idealM
    apply le_antisymm
    · span_le_tac
      · mem_tac (μ ^ 3 * S ^ 2)
      · mem_tac (μ * S)
      · mem_tac (μ * X')
      · mem_tac (μ * Y')
      · mem_tac (μ * C')
      · mem_tac 1
      · mem_tac μ
      · mem_tac (μ ^ 2)
    · span_le_tac
      mem_tac 1
  rw [ideals, formVmu, hg, hI, hK1, hK3, hM, idealJ, hI, hK1, hK3,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    show μ ^ 4 * S * (μ ^ 8 * S ^ 2) * (μ ^ 12 * S ^ 3) = μ ^ 24 * S ^ 6 by ring]

/-- The principal forms `(g^2), (g), (g^3), (g^5), (g^6)` on the chart `G` of `Bl_S` (Lemma 3.1). -/
def formG (g : R) : Ideal R × Ideal R × Ideal R × Ideal R × Ideal R :=
  (Ideal.span {g ^ 2}, Ideal.span {g}, Ideal.span {g ^ 3}, Ideal.span {g ^ 5}, Ideal.span {g ^ 6})

/-- Lemma 3.1 on the chart `G`: where `e = g τ`, the ideals are `(g^2), (g), (g^3), (g^5), (g^6)`, so all are invertible. -/
theorem ideals_G (x y c τ : R) : ideals x y c (gq x y c * τ) = formG (gq x y c) := by
  rw [ideals, formG]
  generalize gq x y c = g
  have hI : idealI (g * τ) g = Ideal.span {g ^ 2} := by
    unfold idealI
    apply le_antisymm
    · span_le_tac
      · mem_tac (g * τ ^ 3)
      · mem_tac 1
    · span_le_tac
      mem_tac 1
  have hK1 : idealK1 (g * τ) g = Ideal.span {g} := by
    unfold idealK1
    apply le_antisymm
    · span_le_tac
      · mem_tac (g * τ ^ 2)
      · mem_tac 1
    · span_le_tac
      mem_tac 1
  have hK3 : idealK3 x y c (g * τ) g = Ideal.span {g ^ 3} := by
    unfold idealK3
    apply le_antisymm
    · span_le_tac
      · mem_tac (g * τ ^ 4)
      · mem_tac (τ ^ 2 * x)
      · mem_tac (τ ^ 2 * y)
      · mem_tac (τ ^ 2 * c)
      · mem_tac (g * τ ^ 3)
      · mem_tac 1
    · span_le_tac
      mem_tac 1
  have hM : idealM x y c (g * τ) g = Ideal.span {g ^ 5} := by
    unfold idealM
    apply le_antisymm
    · span_le_tac
      · mem_tac (g ^ 2 * τ ^ 7)
      · mem_tac (g * τ ^ 5)
      · mem_tac (τ ^ 3 * x)
      · mem_tac (τ ^ 3 * y)
      · mem_tac (τ ^ 3 * c)
      · mem_tac (τ ^ 2)
      · mem_tac τ
      · mem_tac 1
    · span_le_tac
      mem_tac 1
  rw [hI, hK1, hK3, hM, idealJ, hI, hK1, hK3, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, show g * g ^ 2 * g ^ 3 = g ^ 6 by ring]

end Principal

/-! ### Proposition 4.3: the local fans on the triple strata -/

section Fans

/-- The pairing `⟨m, w⟩` of an exponent vector with a weight vector in `ℕ^3`. -/
def pair (m w : ℕ × ℕ × ℕ) : ℕ :=
  m.1 * w.1 + m.2.1 * w.2.1 + m.2.2 * w.2.2

/-- `m` is a generator in `gens` that is minimal on every ray in `rays`, so the monomial ideal of `gens` is generated by `t^m` on the cone spanned by `rays`. -/
def IsMinOn (rays gens : List (ℕ × ℕ × ℕ)) (m : ℕ × ℕ × ℕ) : Prop :=
  m ∈ gens ∧ ∀ w ∈ rays, ∀ n ∈ gens, pair m w ≤ pair n w

instance (rays gens : List (ℕ × ℕ × ℕ)) (m : ℕ × ℕ × ℕ) : Decidable (IsMinOn rays gens m) := by
  unfold IsMinOn; infer_instance

/-- The exponents of `J ~ (S^3, S^2 G, S G^2 z, G^4 z^2)` on `{S, G, z}`, coordinates `(S, G, z)`. -/
def gensJ_SGz : List (ℕ × ℕ × ℕ) := [(3, 0, 0), (2, 1, 0), (1, 2, 1), (0, 4, 2)]

/-- The exponents of `M ~ (S^2, S G, G^2 z)` on `{S, G, z}`. -/
def gensM_SGz : List (ℕ × ℕ × ℕ) := [(2, 0, 0), (1, 1, 0), (0, 2, 1)]

/-- The exponents of `I ~ (S, G^2 z)` on `{S, G, z}`. -/
def gensI_SGz : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (0, 2, 1)]

/-- The exponents of `J ~ (z^2, S z, S^2 v)` on `{S, z, v}`, coordinates `(S, z, v)`. -/
def gensJ_Szv : List (ℕ × ℕ × ℕ) := [(0, 2, 0), (1, 1, 0), (2, 0, 1)]

/-- The exponents of `M = I ~ (z, S v)` on `{S, z, v}`. -/
def gensI_Szv : List (ℕ × ℕ × ℕ) := [(0, 1, 0), (1, 0, 1)]

/-- Cone `C1`: the minimal generators of `J, M, I` are `S^3, S^2, S`. -/
theorem minimal_coneC1 :
    IsMinOn [(0, 0, 1), (0, 1, 0), (1, 1, 0)] gensJ_SGz (3, 0, 0) ∧
      IsMinOn [(0, 0, 1), (0, 1, 0), (1, 1, 0)] gensM_SGz (2, 0, 0) ∧
        IsMinOn [(0, 0, 1), (0, 1, 0), (1, 1, 0)] gensI_SGz (1, 0, 0) := by
  decide

/-- Cone `C2`: the minimal generators are `S^2 G, S G, S`. -/
theorem minimal_coneC2 :
    IsMinOn [(0, 0, 1), (1, 0, 1), (1, 1, 0)] gensJ_SGz (2, 1, 0) ∧
      IsMinOn [(0, 0, 1), (1, 0, 1), (1, 1, 0)] gensM_SGz (1, 1, 0) ∧
        IsMinOn [(0, 0, 1), (1, 0, 1), (1, 1, 0)] gensI_SGz (1, 0, 0) := by
  decide

/-- Cone `C3`: the minimal generators are `S G^2 z, G^2 z, S`. -/
theorem minimal_coneC3 :
    IsMinOn [(1, 0, 1), (1, 1, 0), (2, 1, 0)] gensJ_SGz (1, 2, 1) ∧
      IsMinOn [(1, 0, 1), (1, 1, 0), (2, 1, 0)] gensM_SGz (0, 2, 1) ∧
        IsMinOn [(1, 0, 1), (1, 1, 0), (2, 1, 0)] gensI_SGz (1, 0, 0) := by
  decide

/-- Cone `C4`: the minimal generators are `G^4 z^2, G^2 z, G^2 z`. -/
theorem minimal_coneC4 :
    IsMinOn [(1, 0, 0), (1, 0, 1), (2, 1, 0)] gensJ_SGz (0, 4, 2) ∧
      IsMinOn [(1, 0, 0), (1, 0, 1), (2, 1, 0)] gensM_SGz (0, 2, 1) ∧
        IsMinOn [(1, 0, 0), (1, 0, 1), (2, 1, 0)] gensI_SGz (0, 2, 1) := by
  decide

/-- Cone `C5`: the minimal generators of `J, M = I` are `S^2 v, S v`. -/
theorem minimal_coneC5 :
    IsMinOn [(0, 1, 0), (1, 1, 0), (0, 1, 1)] gensJ_Szv (2, 0, 1) ∧
      IsMinOn [(0, 1, 0), (1, 1, 0), (0, 1, 1)] gensI_Szv (1, 0, 1) := by
  decide

/-- Cone `C6`: the minimal generators are `S z, z`. -/
theorem minimal_coneC6 :
    IsMinOn [(0, 0, 1), (0, 1, 1), (1, 1, 0)] gensJ_Szv (1, 1, 0) ∧
      IsMinOn [(0, 0, 1), (0, 1, 1), (1, 1, 0)] gensI_Szv (0, 1, 0) := by
  decide

/-- Cone `C7`: the minimal generators are `z^2, z`. -/
theorem minimal_coneC7 :
    IsMinOn [(1, 0, 0), (0, 0, 1), (1, 1, 0)] gensJ_Szv (0, 2, 0) ∧
      IsMinOn [(1, 0, 0), (0, 0, 1), (1, 1, 0)] gensI_Szv (0, 1, 0) := by
  decide

/-- Cone `C1` is regular. -/
theorem det_coneC1 : |(!![0, 0, 1; 0, 1, 0; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det| = 1 := by
  norm_num [Matrix.det_fin_three]

/-- Cone `C2` is regular. -/
theorem det_coneC2 : |(!![0, 0, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det| = 1 := by
  norm_num [Matrix.det_fin_three]

/-- Cone `C3` is regular. -/
theorem det_coneC3 : |(!![1, 0, 1; 1, 1, 0; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det| = 1 := by
  norm_num [Matrix.det_fin_three]

/-- Cone `C4` is regular. -/
theorem det_coneC4 : |(!![1, 0, 0; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det| = 1 := by
  norm_num [Matrix.det_fin_three]

/-- Cone `C5` is regular. -/
theorem det_coneC5 : |(!![0, 1, 0; 1, 1, 0; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det| = 1 := by
  norm_num [Matrix.det_fin_three]

/-- Cone `C6` is regular. -/
theorem det_coneC6 : |(!![0, 0, 1; 0, 1, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det| = 1 := by
  norm_num [Matrix.det_fin_three]

/-- Cone `C7` is regular. -/
theorem det_coneC7 : |(!![1, 0, 0; 0, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det| = 1 := by
  norm_num [Matrix.det_fin_three]

end Fans

/-! ### Lemma 3.1, Proposition 3.6 and Section 9: the quadric cone in every characteristic -/

section Quadric

open MvPolynomial

variable {K : Type*} [Field K]

/-- The quadric `x y + c^2 - e T` of `Q`, in the variables `(x, y, c, e, T)`. -/
noncomputable def quadQ : MvPolynomial (Fin 5) K :=
  X 0 * X 1 + X 2 ^ 2 - X 3 * X 4

/-- The cone `X Y + C^2` of Proposition 3.6, in the variables `(X, Y, C)`. -/
noncomputable def quadCone : MvPolynomial (Fin 3) K :=
  X 0 * X 1 + X 2 ^ 2

/-- The equation `X Y + 1 - E T₁` of the chart `R_c`, in the variables `(X, Y, E, T₁)`. -/
noncomputable def quadRc : MvPolynomial (Fin 4) K :=
  X 0 * X 1 + 1 - X 2 * X 3

/-- The fibre `x y + c^2 - λ` of `φ = (e, g)` over `g = λ`, in the variables `(x, y, c)`. -/
noncomputable def fibre (l : K) : MvPolynomial (Fin 3) K :=
  X 0 * X 1 + X 2 ^ 2 - C l

theorem eval_quadQ (v : Fin 5 → K) : eval v quadQ = v 0 * v 1 + v 2 ^ 2 - v 3 * v 4 := by
  simp [quadQ]

/-- The partial derivatives of `quadQ` in `x`, `y`, `e`, `T` are `y`, `x`, `-T`, `-e`. -/
theorem eval_pderiv_quadQ (v : Fin 5 → K) :
    eval v (pderiv 0 quadQ) = v 1 ∧ eval v (pderiv 1 quadQ) = v 0 ∧
      eval v (pderiv 3 quadQ) = -v 4 ∧ eval v (pderiv 4 quadQ) = -v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [quadQ, pderiv_X, Derivation.leibniz_pow]

/-- Lemma 3.1 and Section 9: over any field, in every characteristic (including 2), the quadric `x y + c^2 - e T` and its five partial derivatives vanish together only at the origin. So the only singular point of `Q` is the vertex `z`. -/
theorem quadQ_singular_iff (v : Fin 5 → K) :
    (eval v quadQ = 0 ∧ ∀ i, eval v (pderiv i quadQ) = 0) ↔ v = 0 := by
  obtain ⟨h0, h1, h3, h4⟩ := eval_pderiv_quadQ v
  constructor
  · rintro ⟨hq, hd⟩
    have e1 : v 1 = 0 := by rw [← h0]; exact hd 0
    have e0 : v 0 = 0 := by rw [← h1]; exact hd 1
    have e4 : v 4 = 0 := neg_eq_zero.1 (by rw [← h3]; exact hd 3)
    have e3 : v 3 = 0 := neg_eq_zero.1 (by rw [← h4]; exact hd 4)
    have e2 : v 2 = 0 := by
      rw [eval_quadQ, e0, e1, e3] at hq
      simpa using hq
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3, e4]
  · rintro rfl
    refine ⟨by simp [quadQ], fun i => ?_⟩
    simp [quadQ, pderiv_X, Derivation.leibniz_pow]

theorem eval_quadCone (v : Fin 3 → K) : eval v quadCone = v 0 * v 1 + v 2 ^ 2 := by
  simp [quadCone]

/-- Proposition 3.6 and Section 9: over any field, in every characteristic, the cone `X Y + C^2` in `A^3` is singular only at its vertex. -/
theorem quadCone_singular_iff (v : Fin 3 → K) :
    (eval v quadCone = 0 ∧ ∀ i, eval v (pderiv i quadCone) = 0) ↔ v = 0 := by
  have h0 : eval v (pderiv 0 quadCone) = v 1 := by
    simp [quadCone, pderiv_X, Derivation.leibniz_pow]
  have h1 : eval v (pderiv 1 quadCone) = v 0 := by
    simp [quadCone, pderiv_X, Derivation.leibniz_pow]
  constructor
  · rintro ⟨hq, hd⟩
    have e1 : v 1 = 0 := by rw [← h0]; exact hd 0
    have e0 : v 0 = 0 := by rw [← h1]; exact hd 1
    have e2 : v 2 = 0 := by
      rw [eval_quadCone, e0] at hq
      simpa using hq
    funext i
    fin_cases i <;> simp [e0, e1, e2]
  · rintro rfl
    refine ⟨by simp [quadCone], fun i => ?_⟩
    simp [quadCone, pderiv_X, Derivation.leibniz_pow]

/-- Lemma 3.2: the chart `R_c`, `X Y + 1 = E T₁`, is smooth: its equation and its gradient never vanish together. -/
theorem quadRc_not_singular (v : Fin 4 → K) :
    ¬ (eval v quadRc = 0 ∧ ∀ i, eval v (pderiv i quadRc) = 0) := by
  rintro ⟨hq, hd⟩
  have h0 : eval v (pderiv 0 quadRc) = v 1 := by simp [quadRc, pderiv_X]
  have h2 : eval v (pderiv 2 quadRc) = -v 3 := by simp [quadRc, pderiv_X]
  have e1 : v 1 = 0 := by rw [← h0]; exact hd 0
  have e3 : v 3 = 0 := neg_eq_zero.1 (by rw [← h2]; exact hd 2)
  have : eval v quadRc = 1 := by simp [quadRc, e1, e3]
  rw [this] at hq
  exact one_ne_zero hq

theorem eval_fibre (l : K) (v : Fin 3 → K) : eval v (fibre l) = v 0 * v 1 + v 2 ^ 2 - l := by
  simp [fibre]

/-- The partial derivatives of the fibre equation are `y`, `x`, `2 c`. -/
theorem eval_pderiv_fibre (l : K) (v : Fin 3 → K) :
    eval v (pderiv 0 (fibre l)) = v 1 ∧ eval v (pderiv 1 (fibre l)) = v 0 ∧
      eval v (pderiv 2 (fibre l)) = 2 * v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fibre, pderiv_X, Derivation.leibniz_pow]
  · simp [fibre, pderiv_X, Derivation.leibniz_pow]
  · simp only [fibre, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      pderiv_C, eval_X, map_mul, smul_eq_mul, Pi.single_apply]
    simp

/-- Section 9: in characteristic 2 the fibre `x y + c^2 = λ` of `φ` is singular exactly at the points `(0, 0, c)` with `c^2 = λ`, also for `λ ≠ 0`. -/
theorem fibre_singular_iff_charTwo [CharP K 2] (l : K) (v : Fin 3 → K) :
    (eval v (fibre l) = 0 ∧ ∀ i, eval v (pderiv i (fibre l)) = 0) ↔
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 ^ 2 = l := by
  obtain ⟨h0, h1, h2⟩ := eval_pderiv_fibre l v
  constructor
  · rintro ⟨hq, hd⟩
    have e1 : v 1 = 0 := by rw [← h0]; exact hd 0
    have e0 : v 0 = 0 := by rw [← h1]; exact hd 1
    refine ⟨e0, e1, ?_⟩
    rw [eval_fibre, e0] at hq
    linear_combination hq
  · rintro ⟨e0, e1, e2⟩
    refine ⟨by rw [eval_fibre, e0, e2]; ring, fun i => ?_⟩
    fin_cases i
    · rw [← e1]; exact h0
    · rw [← e0]; exact h1
    · change eval v (pderiv 2 (fibre l)) = 0
      rw [h2, CharTwo.two_eq_zero, zero_mul]

/-- Section 9: if `2 ≠ 0`, the fibre `x y + c^2 = λ` is singular only when `λ = 0`, and then only at the origin. -/
theorem fibre_singular_iff_of_two_ne_zero (h2K : (2 : K) ≠ 0) (l : K) (v : Fin 3 → K) :
    (eval v (fibre l) = 0 ∧ ∀ i, eval v (pderiv i (fibre l)) = 0) ↔ v = 0 ∧ l = 0 := by
  obtain ⟨h0, h1, h2⟩ := eval_pderiv_fibre l v
  constructor
  · rintro ⟨hq, hd⟩
    have e1 : v 1 = 0 := by rw [← h0]; exact hd 0
    have e0 : v 0 = 0 := by rw [← h1]; exact hd 1
    have e2 : v 2 = 0 := (mul_eq_zero.1 (by rw [← h2]; exact hd 2)).resolve_left h2K
    refine ⟨?_, ?_⟩
    · funext i
      fin_cases i <;> simp [e0, e1, e2]
    · rw [eval_fibre, e0, e2] at hq
      linear_combination -hq
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp [fibre], fun i => ?_⟩
    simp [fibre, pderiv_X, Derivation.leibniz_pow]

end Quadric

end Singularity.T8ItemNineRepair
