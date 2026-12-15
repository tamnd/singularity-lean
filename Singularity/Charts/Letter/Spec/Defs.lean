/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GaussFamily
import Singularity.Charts.Letter.PointAction
import Singularity.Flows.Proof.Action.OrthonormalLocalization
import Singularity.Flows.Proof.Large.GaussPoint

/-!
# Transport bases and Hensel values

Part D1a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435): the vocabulary of a transport. Fix a subfield `K` of `Ω = κ((t^ℝ))` over `k` and a
polynomial `U` over `K`. A pair `(Q, c)` of a point of `K` and parameters is admissible for `U`
when `|c| ≤ 1` and `U(Q, c)` is a unit. A transport base is an admissible Gauss point `(P₀, c₀)`
together with a same-graded point `W₀` whose values are fractions of elements of the closure of
`K[X][1/U]` evaluated at `(P₀, c₀)`. The transport of `W₀` to another admissible `(Q, c)` is the
point `Q'` that sends each such element to the value of the extension by continuity (part D2a).
The moves of a Gauss family are realised by two Henselian letters, and the semi-invariants are the
functions that each forward move multiplies by a factor of the parameters. Hensel values are the
values of Henselian functions of `(𝒪_K[Y, X], smallInvIdeal U)` at `(P₀, U(P₀, c₀)⁻¹, c₀)`.

The closure is main's `Singularity.Arc.valuedClosureSubring` for `absVal`, so `Ω` needs no
topology, and `IsTransportTo` is the bound `|Q' a - φ'(b)| ≤ |W₀ a - φ(b)|`, which characterizes
the extension by continuity. The integers of `K` are B3.0's `unitBall K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- (frozen) T realises its moves at the coordinate j₀ by the Henselian letters ρ (forward) and ρi
(backward). -/
def GaussFamily.RealisedBy {E K : IntermediateField k Ω} {N : ℕ} (T : GaussFamily E K N)
    (j₀ : Fin N) (ρ ρi : HenselianPointAction K 1) : Prop :=
  ∀ (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω), Q ∈ pointsOver K →
    T.IsTransformedEmbedding b a' Q Q' → Q' = (if b then ρ else ρi).act Q ![a' j₀]

/-- (frozen) f is semi-invariant for every family: each forward move multiplies the value of f by a
factor that depends only on the move parameters. -/
def IsSemiInvariant {I : Type*} {N : ℕ} {K : IntermediateField k Ω}
    {E : I → IntermediateField k Ω} (T : ∀ i, GaussFamily (E i) K N) (f : K) : Prop :=
  ∀ i, ∃ χ : (Fin N → Ω) → Ω, ∀ Q ∈ pointsOver K, ∀ a' Q',
    (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a'

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}

/-- The integers of `K` are B3.0's `unitBall K`, the integer ring of the restriction
`absVal.comap (algebraMap K Ω)` (which `absValIn K` abbreviates). -/
example : unitBall K = (absVal.comap (algebraMap K (HahnSeries ℝ κ))).integer := rfl

/-- Evaluation of a polynomial over `K` at the point `Q` and the parameters `c`. -/
noncomputable def evalAt (Q : K →ₐ[k] Ω) (c : Fin N → Ω) : MvPolynomial (Fin N) K →+* Ω :=
  eval₂Hom (Q : K →+* Ω) c

@[simp]
theorem evalAt_apply (Q : K →ₐ[k] Ω) (c : Fin N → Ω) (U : MvPolynomial (Fin N) K) :
    evalAt Q c U = eval₂ (Q : K →+* Ω) c U :=
  rfl

/-- `(Q, c)` is admissible for `U`: `Q` is a point, `|c| ≤ 1` and `U(Q, c)` is a unit. -/
structure IsAdmissibleAt (U : MvPolynomial (Fin N) K) (Q : K →ₐ[k] Ω) (c : Fin N → Ω) :
    Prop where
  isPt : IsPt Q
  abs_le : ∀ i, absVal (c i) ≤ 1
  abs_eval : absVal (evalAt Q c U) = 1

theorem IsAdmissibleAt.ne_zero {U : MvPolynomial (Fin N) K} {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (h : IsAdmissibleAt U Q c) : evalAt Q c U ≠ 0 := fun h0 => by
  simpa [h0] using h.abs_eval

/-- The evaluation at `(Q, c)` extended to `K[X][1/U]`. -/
noncomputable def awayEval (U : MvPolynomial (Fin N) K) (Q : K →ₐ[k] Ω) (c : Fin N → Ω)
    (h : evalAt Q c U ≠ 0) : Localization.Away U →+* Ω :=
  IsLocalization.Away.lift U (g := evalAt Q c) (isUnit_iff_ne_zero.2 h)

@[simp]
theorem awayEval_algebraMap (U : MvPolynomial (Fin N) K) (Q : K →ₐ[k] Ω) (c : Fin N → Ω)
    (h : evalAt Q c U ≠ 0) (p : MvPolynomial (Fin N) K) :
    awayEval U Q c h (algebraMap _ (Localization.Away U) p) = evalAt Q c p :=
  IsLocalization.Away.lift_eq U _ p

/-- The constant parameters `(α₀, t₀)`, as constant series. -/
noncomputable def constParams {n : ℕ} (α₀ : Fin n → κ) (t₀ : κ) : Fin (n + 1) → Ω :=
  Fin.snoc (α := fun _ => Ω) (fun i => HahnSeries.C (α₀ i)) (HahnSeries.C t₀)

@[simp]
theorem constParams_castSucc {n : ℕ} (α₀ : Fin n → κ) (t₀ : κ) (i : Fin n) :
    constParams α₀ t₀ i.castSucc = HahnSeries.C (α₀ i) := by
  simp [constParams]

@[simp]
theorem constParams_last {n : ℕ} (α₀ : Fin n → κ) (t₀ : κ) :
    constParams α₀ t₀ (Fin.last n) = HahnSeries.C t₀ := by
  simp [constParams]

variable (K) in
/-- Base data of a transport: an admissible Gauss point `(P₀, c₀)` and a same-graded point `W₀`
whose values are fractions of elements of the closure of `K[X][1/U]` at `(P₀, c₀)`. -/
structure TransportBase (U : MvPolynomial (Fin N) K) where
  /-- The base point. -/
  P₀ : K →ₐ[k] HahnSeries ℝ κ
  /-- The base parameters. -/
  c₀ : Fin N → HahnSeries ℝ κ
  adm : IsAdmissibleAt U P₀ c₀
  gauss : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀
  /-- The point to transport. -/
  W₀ : K →ₐ[k] HahnSeries ℝ κ
  sg : SameGraded P₀ W₀
  frac : ∀ z : K, ∃ a b : K, b ≠ 0 ∧ z = a / b ∧
    W₀ a ∈ Arc.valuedClosureSubring absVal (awayEval U P₀ c₀ adm.ne_zero).range ∧
    W₀ b ∈ Arc.valuedClosureSubring absVal (awayEval U P₀ c₀ adm.ne_zero).range

namespace TransportBase

variable {U : MvPolynomial (Fin N) K} (B : TransportBase K U)

/-- `Q'` is a transport of `W₀` to the admissible `(Q, c)`: for every `a` with `W₀ a` in the
closure, `|Q' a - ψ(b)| ≤ |W₀ a - φ(b)|` for every `b` of `K[X][1/U]`, where `φ` and `ψ` are the
evaluations at `(P₀, c₀)` and at `(Q, c)`. -/
def IsTransportTo {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    (Q' : K →ₐ[k] Ω) : Prop :=
  ∀ a : K, B.W₀ a ∈ Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range →
    ∀ b, absVal (Q' a - awayEval U Q c h.ne_zero b) ≤
      absVal (B.W₀ a - awayEval U B.P₀ B.c₀ B.adm.ne_zero b)

open Classical in
/-- The transport of `W₀` to `(Q, c)`, by choice; it is `Q` when there is none. -/
noncomputable def transport {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c) :
    K →ₐ[k] Ω :=
  if e : ∃ Q', B.IsTransportTo h Q' then e.choose else Q

theorem isTransportTo_transport {Q : K →ₐ[k] Ω} {c : Fin N → Ω} {h : IsAdmissibleAt U Q c}
    (e : ∃ Q', B.IsTransportTo h Q') : B.IsTransportTo h (B.transport h) := by
  rw [transport, dite_eq_left e]
  exact e.choose_spec

end TransportBase

/-- The ideal of `𝒪_K[Y, X]` spanned by the small constants and `Y U - 1`. -/
noncomputable def smallInvIdeal {n : ℕ} (U : MvPolynomial (Fin n) (unitBall K)) :
    Ideal (MvPolynomial (Option (Fin n)) (unitBall K)) :=
  Ideal.span ({p | ∃ r : unitBall K, absVal ((r : K) : Ω) < 1 ∧ p = C r} ∪
    {X none * rename some U - 1})

theorem C_mem_smallInvIdeal {n : ℕ} {U : MvPolynomial (Fin n) (unitBall K)} {r : unitBall K}
    (hr : absVal ((r : K) : Ω) < 1) : C r ∈ smallInvIdeal U :=
  Ideal.subset_span (Or.inl ⟨r, hr, rfl⟩)

theorem X_none_mul_sub_one_mem_smallInvIdeal {n : ℕ} (U : MvPolynomial (Fin n) (unitBall K)) :
    X none * rename some U - 1 ∈ smallInvIdeal U :=
  Ideal.subset_span (Or.inr rfl)

/-- The point `(Q, U(Q, c)⁻¹, c)` of `𝒪_K[Y, X]`. -/
noncomputable def evalWithInv {n : ℕ} (U : MvPolynomial (Fin n) (unitBall K)) (Q : K →ₐ[k] Ω)
    (c : Fin n → Ω) : MvPolynomial (Option (Fin n)) (unitBall K) →+* Ω :=
  eval₂Hom ((Q : K →+* Ω).comp (unitBall K).subtype) fun o =>
    o.elim (eval₂ ((Q : K →+* Ω).comp (unitBall K).subtype) c U)⁻¹ c

theorem evalWithInv_X_none_mul_sub_one {n : ℕ} (U : MvPolynomial (Fin n) (unitBall K))
    (Q : K →ₐ[k] Ω) (c : Fin n → Ω) (h : eval₂ ((Q : K →+* Ω).comp (unitBall K).subtype) c U ≠ 0) :
    evalWithInv U Q c (X none * rename some U - 1) = 0 := by
  simp only [evalWithInv, map_sub, map_mul, map_one, coe_eval₂Hom, eval₂_X, eval₂_rename,
    Function.comp_def, Option.elim_some, Option.elim_none]
  rw [inv_mul_cancel₀ h, sub_self]

/-- `x` is a Hensel value at `(P₀, c₀)`: the value at `(P₀, U(P₀, c₀)⁻¹, c₀)` of a Henselian
function of `(𝒪_K[Y, X], smallInvIdeal U)`, with some residue. -/
def IsHenselValue {n : ℕ} (U : MvPolynomial (Fin n) (unitBall K)) (P₀ : K →ₐ[k] Ω)
    (c₀ : Fin n → Ω) (x : Ω) : Prop :=
  ∃ g a, HenselFun.IsHenselFun (smallInvIdeal U) g a ∧ x = g (evalWithInv U P₀ c₀)

theorem isHenselValue_evalWithInv {n : ℕ} (U : MvPolynomial (Fin n) (unitBall K))
    (P₀ : K →ₐ[k] Ω) (c₀ : Fin n → Ω) (a : MvPolynomial (Option (Fin n)) (unitBall K)) :
    IsHenselValue U P₀ c₀ (evalWithInv U P₀ c₀ a) :=
  ⟨_, a, HenselFun.isHenselFun_apply a, rfl⟩

variable (K) in
/-- A finite set of unit-ball elements whose `k`-algebra has fraction field `K`. -/
def IsUnitBallGenerating (A : Finset K) : Prop :=
  (∀ a ∈ A, absVal (a : Ω) ≤ 1) ∧ ∀ z : K, ∃ a ∈ Algebra.adjoin k (A : Set K),
    ∃ b ∈ Algebra.adjoin k (A : Set K), b ≠ 0 ∧ z = a / b

end Singularity.Charts.Letter
