/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaInterface
import Singularity.Charts.Proof.FlowFamily
import Singularity.Statements.StableChartFlat

/-!
# Start data and the normal action of route Θ

Route Θ proves Statement C♭ with no translations by an induction on the corank of `K`. This file states the first two pieces against the shared objects of `ThetaInterface` (item Θ0-ii of Statement C, part a). For a datum `D` with no translations and positive corank:

* Θ1 gives start data: a formal flow `F` of `K`, its start family `φ`, three new variables `u` and the start datum `D₁ = D.withStart u g₁` with `corank D₁ ≤ corank D`; the Θ1 reduction brings a flat solution of `D₁` back to `D`;
* Θ2 gives a normal action `Θ` on the points of `L = D₁.field`, in the correspondence form (L1).

The pieces are proved in their own files. Only what crosses their boundaries is fixed here.

## Main definitions

* `Charts.IsStartFamily`: the start family of a formal flow.
* `Charts.Datum.withStart`: the start datum `D₁`, with the new variables `u` joining `T`.
* `Charts.IsStartData`: the output of Θ1.
* `Charts.StartFamilyStep`, `Charts.StartReductionStep`: Θ1 and the Θ1 reduction, as statements. Θ1 asks `G` to contain the isometric automorphisms of `Ω` that fix `k`.
* `Charts.IsTwistSystem`: a twist system of additive `p`-polynomials.
* `Charts.IsACompatible`: points of `L` that are restrictions of isometric automorphisms of `Ω` fixing `k` and `a`.
* `Charts.IsLogJacLowerBound`, `Charts.IsCloseScale`, `Charts.IsCloseOn`: the Close form, a bound on the ring and on the coordinates of a chart, at a scale below the fourth power of a log Jacobian bound.
* `Charts.IsNormalActionθ`: the output of Θ2, the normal action in the correspondence form.
* `Charts.NormalActionStep`: Θ2, as a statement (deprecated, superseded by `Bridge.NormalTowerStep`).

## Main statements

* `Charts.nearIdentityFlows_of_groundFixingFlows`: an isometric automorphism of `Ω` fixing `k` is near the identity on `k`.

## The choices

* The new variables `u₁` and `u₂` have the same radius `c`, so that the semi-invariant `u₁ / u₂` has absolute value `1`. The radius `c` avoids every rational power of `F.radius`, so that the monomials in `u₀` and `u₁` have values dense in `(0, ∞)`. This gives the window for the chart tower of Θ3 without a hypothesis on the value group of `K`.
* The start family is tied to the start letter, not to the action: the moves of the start family at `s` are the start letter at `s / u₀`, where `u₀` has absolute value the radius of `F`. `NormalActionStep` carries no tie between the start family and `Θ`.
* (L1) is in the correspondence form: `IsNormalActionθ.normal` relates the two halves of a zero of a twist system, not a parameter and a polynomial function of it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ## Θ1: the start family and the start datum -/

/-- The start family `φ` of the formal flow `F` of `L`: automorphisms `φ s` of `Ω`, one for each `s`, that realize `F` at `s` on the ring of the chart `C` when `|s| ≤ r(F)`, fix `u`, `a` and `T`, are isometric, and move every non-zero element of `Hens(L(u)(a))` by less than its absolute value when `|s| ≤ r(F)`. At `s₀` it is a generic flow with a group law over `(L(u), a)`. -/
structure IsStartFamily (G : (Ω ≃+* Ω) → Prop) (L : IntermediateField k Ω) {N : ℕ}
    (a : Fin N → Ω) {d : ℕ} (u : Fin d → Ω) {j : ℕ} (T : Fin j → Ω) (C : Chart k κ)
    (F : FormalFlow L) (φ : Ω → (Ω ≃+* Ω)) (s₀ : Ω) : Prop where
  /-- On the ring of `C`, `φ s` is the realization of `F` at `s`. -/
  act : ∀ s, absVal s ≤ F.radius → ∀ f ∈ C.ring, φ s f = F.realize s (ofAmbient L f)
  /-- `φ s₀` is a generic flow over `(L(u), a)`. -/
  flow : IsGenericFlow G (adjoinTuple L u) a (φ s₀)
  /-- `φ s₀` has a group law over `(L(u), a)`. -/
  groupLaw : HasGroupLaw (adjoinTuple L u) a (φ s₀)
  /-- Every `φ s` is isometric. -/
  isometric : ∀ s, IsIsometric (φ s)
  /-- Every `φ s` fixes `u`. -/
  fix_u : ∀ s i, φ s (u i) = u i
  /-- Every `φ s` fixes `a`. -/
  fix_a : ∀ s i, φ s (a i) = a i
  /-- Every `φ s` fixes `T`. -/
  fix_T : ∀ s i, φ s (T i) = T i
  /-- For `|s| ≤ r(F)`, `φ s` is graded trivial on `Hens(L(u)(a))`. -/
  gradedTrivial : ∀ s, absVal s ≤ F.radius →
    ∀ f ∈ henselization (adjoinTuple (adjoinTuple L u) a), f ≠ 0 → absVal (φ s f - f) < absVal f

/-- The start datum `D₁` of `D`: the three new variables `u` join `T`, the flows are `g₁`, the model is `A[u]`, and there are no translations. -/
noncomputable def Datum.withStart (D : Datum k κ) (u : Fin 3 → Ω) {q₁ : ℕ}
    (g₁ : Fin q₁ → Ω ≃+* Ω) : Datum k κ where
  K₀ := D.K₀
  j := D.j + 3
  T := Fin.append D.T u
  N := D.N
  a := D.a
  q := q₁
  g := g₁
  m := 0
  σ := Fin.elim0
  dir := fun l => l.elim0
  α := Fin.elim0
  cap := Fin.elim0
  γ := D.γ
  A := Algebra.adjoin k ((D.A : Set Ω) ∪ Set.range u)
  Ψ := D.Ψ

/-- The output of Θ1 for `D`. The radius of `F` is positive. The new variables `u` are Gauss over `K(a)` with radii `r(F)`, `c` and `c`, for some `c ∈ (0, 1)` with `c ^ n ≠ r(F) ^ m` whenever `n > 0`. The start family is taken at `u₀ a₀`. The start datum `D₁` is flat, with corank at most that of `D`. Its flows include `φ(u₀ a₀)` and extensions of the flows of `D` that fix `u`. Finally `κ₀` is a coefficient base of `D₁`, and `F` is the translation along a non-monomial coordinate of a regular local chart, so its law is additive. The chart `C` of the family is a regular local chart of `K`, and the radius of `F` is below its cap. -/
structure IsStartData (G : (Ω ≃+* Ω) → Prop) (n : ℕ) (D : Datum k κ) (hN : 0 < D.N)
    (u : Fin 3 → Ω) {q₁ : ℕ} (g₁ : Fin q₁ → Ω ≃+* Ω) (C : Chart k κ) (F : FormalFlow D.field)
    (φ : Ω → (Ω ≃+* Ω)) (κ₀ : IntermediateField k κ) : Prop where
  /-- The radius of `F` is positive. -/
  radius_pos : 0 < F.radius
  /-- `u` is Gauss over `K(a)` with radii `r(F)`, `c` and `c`, where no positive power of `c` is an integer power of `r(F)`. -/
  gauss : ∃ c : ℝ≥0, 0 < c ∧ c < 1 ∧ (∀ (n : ℕ) (m : ℤ), 0 < n → c ^ n ≠ F.radius ^ m) ∧
    IsGaussTuple (adjoinTuple D.field D.a) u ![F.radius, c, c]
  /-- The start family, at `u₀ a₀`. -/
  family : IsStartFamily G D.field D.a u D.T C F φ (u 0 * D.a ⟨0, hN⟩)
  /-- The start datum is flat. -/
  datum : (D.withStart u g₁).IsFlatDatum G n
  /-- The corank does not go up. -/
  corank_le : Monomialization.corank (D.withStart u g₁).field ≤ Monomialization.corank D.field
  /-- `φ(u₀ a₀)` is a flow of `D₁`. -/
  letter_φ : ∃ t, g₁ t = φ (u 0 * D.a ⟨0, hN⟩)
  /-- Every flow of `D` extends to a flow of `D₁` that fixes `u`. -/
  extend : ∀ t, ∃ t₁, (∀ f ∈ D.field, g₁ t₁ f = D.g t f) ∧ ∀ b, g₁ t₁ (u b) = u b
  /-- A coefficient base of `D₁`. -/
  coeffBase : IsCoeffBase (D.withStart u g₁).field D.a κ₀
  /-- `F` has the additive law `s + t`. -/
  additive : F.lawConst = 0
  /-- `F` is the translation along a non-monomial coordinate `y_j` of a regular local chart. -/
  translation : ∃ (C₀ : Chart k κ) (j : Fin C₀.c), IsRegularLocalChart D.field C₀ ∧
    IsCoordinateTranslation D.field C₀ (Sum.inr (Sum.inl j)) F.toAlgHom
  /-- The chart `C` of the start family is a regular local chart of `K`, so `K` is the field of fractions of `C.ring`. -/
  chart : IsRegularLocalChart D.field C
  /-- The radius of `F` is below its cap, so it is the radius of Definition 18.3.2 and `F` is not norm nonincreasing beyond it. -/
  radius_lt_cap : F.radius < F.cap

/-- An isometric automorphism of `Ω` that fixes `k` is near the identity on `k`, with `ϑ = 0`. -/
theorem nearIdentityFlows_of_groundFixingFlows {g : Ω ≃+* Ω} (hg : groundFixingFlows k κ g) :
    nearIdentityFlows k κ g := by
  obtain ⟨hgi, hgk⟩ := hg
  exact ⟨hgi, 0, zero_lt_one, fun c => by simp [hgk c]⟩

variable (k) in
/-- **Θ1.** Over a ground field `k` of characteristic `p`, if the class `G` contains every isometric automorphism of `Ω` that fixes `k`, then every flat datum with no translations and positive corank has start data. The hypothesis on `G` is needed: with `G = {id}` the conclusion fails. -/
def StartFamilyStep (p n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ [Fact p.Prime] [CharP k p],
  (∀ (κ : Type u) [Field κ] [Algebra k κ] (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
    groundFixingFlows k κ g → G κ g) →
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ D : Datum k κ, ∀ hD : D.IsFlatDatum (G κ) n, D.m = 0 →
        0 < Monomialization.corank D.field →
        ∃ (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ) (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
          (C : Chart k κ) (F : FormalFlow D.field)
          (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
          IsStartData (G κ) n D hD.N_pos u g₁ C F φ κ₀

/-- The class `groundFixingFlows` meets the hypothesis of `StartFamilyStep` on `G`. -/
example : ∀ (κ : Type u) [Field κ] [Algebra k κ] (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
    groundFixingFlows k κ g → groundFixingFlows k κ g :=
  fun _ _ _ _ h => h

/-- The class `nearIdentityFlows` meets the hypothesis of `StartFamilyStep` on `G`. -/
example : ∀ (κ : Type u) [Field κ] [Algebra k κ] (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
    groundFixingFlows k κ g → nearIdentityFlows k κ g :=
  fun _ _ _ _ h => nearIdentityFlows_of_groundFixingFlows h

variable (k) in
/-- **The Θ1 reduction.** A flat solution of the start datum `D₁` gives a flat solution of `D`: `u` becomes three new variables, the flows restrict by `IsStartData.extend`, and the torus flows of `u` come from `D₁`. -/
def StartReductionStep (n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        D.IsFlatDatum (G κ) n → IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        ∀ S₁ : (D.withStart u g₁).Solution, S₁.IsFlatSolution (G κ) →
          ∃ S : D.Solution, S.IsFlatSolution (G κ)

/-! ## Θ2: the normal action (L1), in the correspondence form

The inner pieces of Θ2 state their own lemmas over `PointNear`, `LetterMoves`, `coeffEquiv` and `IsCoeffBase`. Only what crosses the boundary of Θ2 is fixed here: the twist system and the action. -/

/-- A twist system in the `2e` variables `z = (z_inl, z_inr)`: additive `p`-polynomials of `p`-degree at most `D` with coefficients in `E`, whose linear part is the identity in `z_inr` and has a determinant of absolute value `1` in `z_inl`. -/
def IsTwistSystem (p e D : ℕ) (E : Set Ω) (ψ : Fin e → MvPolynomial (Fin e ⊕ Fin e) Ω) : Prop :=
  ∃ c : Fin e → (Fin e ⊕ Fin e) → Fin (D + 1) → Ω, (∀ i j d, c i j d ∈ E) ∧
    (∀ i, ψ i = ∑ j, ∑ d, MvPolynomial.C (c i j d) * MvPolynomial.X j ^ p ^ (d : ℕ)) ∧
    (∀ i j, c i (Sum.inr j) 0 = if i = j then 1 else 0) ∧
    absVal (Matrix.det (Matrix.of fun i j => c i (Sum.inl j) 0)) = 1

/-- The point `P` of `L` is `a`-compatible: it is the restriction of an isometric automorphism of `Ω` that fixes `k` and `a`. -/
def IsACompatible (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (P : L →+* Ω) : Prop :=
  ∃ j : Ω ≃+* Ω, IsIsometric j ∧ FixesGround k j ∧ (∀ f : L, j f = P f) ∧ ∀ i, j (a i) = a i

/-- `ε` bounds the logarithmic Jacobians of the chart `σ` of `L` from below: for every finite set `Φ` of non-zero elements of `L`, some monomial chart `C'` of `L` dominates `σ`, has every `φ ∈ Φ` as an adapted monomial, and has `ε ≤ |logJac(σ, C')|`. -/
def IsLogJacLowerBound (L : IntermediateField k Ω) (σ : Chart k κ) (ε : ℝ≥0) : Prop :=
  ∀ Φ : Finset Ω, (∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) → ∃ C' : Chart k κ,
    IsMonomialChart L C' ∧ C'.Dominates σ ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
    ∀ (e : σ.Idx ≃ C'.Idx) (M : Matrix σ.Idx σ.Idx L),
      IsLogJacobianMatrix L σ C' e M → ε ≤ absVal ((M.det : L) : Ω)

/-- The scale of the Close form: `C` is a regular local chart of `L` and `θ < ε ^ 4` for a lower bound `ε ∈ (0, 1]` of the logarithmic Jacobians of `C`. -/
def IsCloseScale (L : IntermediateField k Ω) (C : Chart k κ) (θ : ℝ≥0) : Prop :=
  IsRegularLocalChart L C ∧ ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ 1 ∧ θ < ε ^ 4 ∧ IsLogJacLowerBound L C ε

/-- **The Close form.** The maps `P` and `Q` on a ring `A` that sits in `Ω` by `ι` are `θ`-close on the chart `C`: for some `θu < 1` they differ by at most `θu` on the elements of the ring of `C`, and by at most `θ |n_l|` on each coordinate `ξ_l`. Through the bound on logarithmic Jacobians, the lifting lemma turns this into a relative bound on the whole field. -/
def IsCloseOn {A : Type*} (ι : A → Ω) (C : Chart k κ) (θ : ℝ≥0) (P Q : A → Ω) : Prop :=
  (∃ θu : ℝ≥0, θu < 1 ∧ ∀ f : A, ι f ∈ C.ring → absVal (Q f - P f) ≤ θu) ∧
    ∀ l (f : A), ι f = C.coord l → absVal (Q f - P f) ≤ θ * absVal (C.normalizer l)

/-- **(L1), the correspondence form.** `Θ` acts on the points of `L` by `e` parameters and `Θi` is its inverse. The inverse and the action law hold in the Close form at the scale `ϑ` on a chart of `L`, and `equivariant` up to `ϑ`-nearness. The action is near the identity at `0`, fixes `k`, is graded trivial on the unit polydisc, and takes values in the closure of `L(a)(s)`. The element `w` is a semi-invariant, and every letter normalizes the action on points along the zeros of a twist system. Three clauses are strict rather than `ϑ`-near: nearby parameters, near identity flows and letters move each non-zero value by less than its absolute value. A fixed `ϑ` there would bound every move of the action by `ϑ`, by the maximum principle, and contradict `nontrivial`. -/
structure IsNormalActionθ (p : ℕ) (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω)
    (e D : ℕ) (ϑ : ℝ≥0) (Θ Θi : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)) (w : L)
    (letters : Set (Ω ≃+* Ω)) : Prop where
  /-- `L` is finitely generated. -/
  fg : L.FG
  /-- The nearness constant is below `1`. -/
  ϑ_lt_one : ϑ < 1
  /-- `Θi` inverts `Θ`, in the Close form on a chart of `L` at the scale `ϑ`. -/
  inverse : ∃ C : Chart k κ, IsCloseScale L C ϑ ∧
    ∀ (P : L →+* Ω) s, IsCloseOn ((↑) : L → Ω) C ϑ P (Θi (Θ P s) s)
  /-- Exact for every isometric `g` that fixes `k` and `a`: `Θ P s` is built from formulas whose coefficients are the values of `P`, so applying `g` to `P` and to `s` applies `g` to the result. -/
  equivariant : ∀ g : Ω ≃+* Ω, IsIsometric g → FixesGround k g → (∀ i, g (a i) = a i) → ∀ P s,
    PointNear L ϑ (g.toRingHom.comp (Θ P s)) (Θ (g.toRingHom.comp P) (g ∘ s))
  /-- Nearby parameters move every value `Θ P s f ≠ 0` by less than its absolute value. -/
  near : ∀ P s s', (∀ i, absVal (s' i - s i) < 1) → ∀ f : L, Θ P s f ≠ 0 →
    absVal (Θ P s' f - Θ P s f) < absVal (Θ P s f)
  /-- The action law on the unit polydisc, in the Close form on a chart of `L` at the scale `ϑ`. -/
  law : ∃ C : Chart k κ, IsCloseScale L C ϑ ∧
    ∀ (P : L →+* Ω) s s', (∀ i, absVal (s i) ≤ 1) → (∀ i, absVal (s' i) ≤ 1) →
      IsCloseOn ((↑) : L → Ω) C ϑ (Θ P (s + s')) (Θ (Θ P s) s')
  /-- The action moves the inclusion of `L` qualitatively on the unit polydisc: at one parameter `s`, `Θ L s` is not `θ`-near the inclusion for any `θ < 1`. Only the inclusion is assumed to move, not the other points. -/
  nontrivial : ∃ s, (∀ i, absVal (s i) ≤ 1) ∧ ∀ θ : ℝ≥0, θ < 1 →
    ¬ PointNear L θ L.val.toRingHom (Θ L.val.toRingHom s)
  /-- On the unit polydisc, near identity flows that fix `a` commute strictly with the action. -/
  gradedTrivial : ∀ g, nearIdentityFlows k κ g → (∀ i, g (a i) = a i) → ∀ P s,
    (∀ i, absVal (s i) ≤ 1) → ∀ f : L, Θ (g.toRingHom.comp P) s f ≠ 0 →
      absVal (g (Θ P s f) - Θ (g.toRingHom.comp P) s f) < absVal (Θ (g.toRingHom.comp P) s f)
  /-- The action fixes `w`. -/
  fixes_w : ∀ P s, Θ P s w = P w
  /-- Every letter strictly normalizes the action along the zeros of a twist system. The strict form only says that `P'` and `Θ P₁ (z ∘ inl)` have the same leading terms, so it holds for every `ψ`. The documented upgrade, to be adopted when a consumer of the action needs the content of the twist system, is the radius form: if `|ψ_l(z)| ≤ ϑ` for every `l`, then `P'` is `ϑ`-near `Θ P₁ (z ∘ inl)`. -/
  normal : ∀ g ∈ letters, ∃ ψ, IsTwistSystem p e D (henselization (adjoinTuple L a)) ψ ∧
    ∀ z : Fin e ⊕ Fin e → Ω, (∀ i, absVal (z i) ≤ 1) →
      (∀ l, absVal (MvPolynomial.eval z (ψ l)) < 1) →
      ∀ P P₁ P' : L →+* Ω, LetterMoves L a g P P₁ → LetterMoves L a g (Θ P (z ∘ Sum.inr)) P' →
        ∀ f : L, Θ P₁ (z ∘ Sum.inl) f ≠ 0 →
          absVal (P' f - Θ P₁ (z ∘ Sum.inl) f) < absVal (Θ P₁ (z ∘ Sum.inl) f)
  /-- At `s = 0` the action is near the identity, with a constant below `1` for each point. -/
  zero : ∀ P, ∃ θ : ℝ≥0, θ < 1 ∧ PointNear L θ P (Θ P 0)
  /-- The action fixes `k`. -/
  ground : ∀ P s (c : k), Θ P s (algebraMap k L c) = P (algebraMap k L c)
  /-- On the unit polydisc the action moves every value `P f ≠ 0` by less than `|P f|`. -/
  sameGraded : ∀ P s, (∀ i, absVal (s i) ≤ 1) → ∀ f : L, P f ≠ 0 →
    absVal (Θ P s f - P f) < absVal (P f)
  /-- At the inclusion of `L`, the values of the action at `s` lie in the closure of `L(a)(s)`. -/
  closure : ∀ s f, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ adjoinTuple (adjoinTuple L a) s,
    absVal (Θ L.val.toRingHom s f - x) < ε

variable (k) in
/-- **Θ2.** Start data give a normal action on the points of `L = D₁.field`, with the flows of `D₁` as letters and the semi-invariant `u₁ / u₂`. The start tie lives at the level of the start letter: the moves of the start family equal the start letter at `s / u₀`. The tower that carries `Θ` does not carry it, so this step states no tie between `φ` and `Θ`. Superseded by `NormalTowerStep`, where Θ is the tower's action and ϑ is chosen after the tower. -/
@[deprecated "use Singularity.Charts.Bridge.NormalTowerStep" (since := "2026-12-14")]
def NormalActionStep (p n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        ∃ (e Dg : ℕ) (ϑ : ℝ≥0) (Θ Θi : ((D.withStart u g₁).field →+* HahnSeries ℝ κ) →
            (Fin e → HahnSeries ℝ κ) → ((D.withStart u g₁).field →+* HahnSeries ℝ κ)),
          1 ≤ e ∧ (e : Cardinal) ≤ Algebra.trdeg k (D.withStart u g₁).field ∧
          IsNormalActionθ p (D.withStart u g₁).field D.a e Dg ϑ Θ Θi
            (ofAmbient _ (u 1 / u 2)) (Set.range g₁)

end Singularity.Charts
