/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.IsometricEmbedding
import Singularity.Frames.FlowDomain
import Singularity.Frames.LocalMonomialCharts
import Singularity.Frames.RationalRank

/-!
# Valuative points in the Hahn field

This file continues item PC.8 of the route change for Statement P (issue #1432): P8, charts near the level fibre. It prepares the use of Statement C♭ at a valuative point `w` of the link of a frame `A`.

## Flows that fix the base field

A flow `θ_i` of a link frame is a ring map `K → K⟦T⟧` and may move the constants `k ⊆ K`. Statement C♭ only takes `k`-algebra maps. `LinkFrame.FlowsFixBase` says that every flow fixes `k`. Over a perfect field this always holds: if `c = d^(p^m)` then `θ_i(c) = θ_i(d)^(p^m) = (d + T u)^(p^m) = c + T^(p^m) u^(p^m)`, so `θ_i(c)` and `c` agree modulo `T^(p^m)` for every `m`.

## The embedding

The function field `K` has finite transcendence degree over `k`, and a valuative point `w` gives a real valuation of `K` trivial on `k`. Proposition 20.2.2(c) (`Charts.exists_algHom_absVal_eq`) gives an isometric `k`-embedding `σ : K → Ω = κ((t^ℝ))`. A flow `θ` of `K` becomes a flow of the subfield `σ(K)` of `Ω` by conjugation with `σ`, and it is a `k`-algebra map when `θ` fixes `k`.

## Main definitions

* `LinkFrame.FlowsFixBase`: every flow of the chain fixes the constants.
* `LinkFrame.transportFlow`, `LinkFrame.transportFlowAlgHom`: a flow of `K` moved to `σ(K)`, and the flow of the chain read at a point `x` moved to `σ(K)`.

## Main results

* `LinkFrame.flowsFixBase_of_perfectField`: over a perfect field every flow fixes the constants.
* `LinkFrame.FlowsFixBase.chainAt`: the flows of the chain read at a point fix the constants.
* `LinkFrame.exists_algHom_absVal_eq_functionFieldValuation`: the isometric embedding of `K` with the valuation of a valuative point.
* `LinkFrame.coeff_transportFlow`: the coefficients of a moved flow.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry Cardinal PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- Every flow `θ_i` of the chain fixes the constants: `θ_i(c) = c` for `c ∈ k`. -/
def FlowsFixBase : Prop :=
  ∀ i (c : k), A.flow i (toFunctionField A.toBase c) = C (toFunctionField A.toBase c)

/-- **Flows over a perfect field fix the constants.** For `c ∈ k` and `m`, write `c = d^(p^m)`. The flow of `d` is `d + T u`, so the flow of `c` is `c + T^(p^m) u^(p^m)` in characteristic `p`, and its coefficient of `T^n` vanishes for `0 < n < p^m`. -/
theorem flowsFixBase_of_perfectField (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] :
    A.FlowsFixBase := by
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have : CharP A.X.functionField p :=
    charP_of_injective_ringHom (toFunctionField A.toBase).injective p
  have : CharP (PowerSeries A.X.functionField) p :=
    charP_of_injective_ringHom (f := (C : A.X.functionField →+* PowerSeries A.X.functionField))
      (fun a b h => by simpa using congrArg (coeff 0) h) p
  intro i c
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_eq_constantCoeff_apply, A.constantCoeff_flow, coeff_zero_C]
  obtain ⟨d, rfl⟩ := (iterateFrobeniusEquiv k p n).surjective c
  obtain ⟨u, hu⟩ : ∃ u, A.flow i (toFunctionField A.toBase d) =
      C (toFunctionField A.toBase d) + PowerSeries.X * u := by
    refine ⟨PowerSeries.mk fun j => coeff (j + 1) (A.flow i (toFunctionField A.toBase d)), ?_⟩
    conv_lhs => rw [eq_X_mul_shift_add_const (A.flow i (toFunctionField A.toBase d))]
    rw [A.constantCoeff_flow]
    ring
  have hlt : n < p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, map_pow, map_pow, hu, add_pow_char_pow,
    mul_pow, map_add, ← map_pow C, coeff_X_pow_mul', ite_eq_right (not_le.2 hlt), add_zero]

/-- If every flow of the chain fixes the constants, so does every flow of the chain read at `x`: on the domain it is `θ_i`, and off the domain it is the constant embedding. -/
theorem FlowsFixBase.chainAt {A : LinkFrame.{u} k} (hA : A.FlowsFixBase) (x : A.X)
    (i : Fin A.chainLength) (c : k) :
    A.chainAt x i (toFunctionField A.toBase c) = C (toFunctionField A.toBase c) := by
  by_cases h : InDom A.flowDomain i x
  · rw [chainAt_apply_of_inDom h, hA i c]
  · rw [chainAt_apply_of_not_inDom h]

/-- The constants of `k` are units of the local ring at the centre of `w`, so they have valuation `1`. -/
theorem functionFieldValuation_toFunctionField (w : A.Link) (hw : w.IsValuative) {c : k}
    (hc : c ≠ 0) : w.functionFieldValuation hw (toFunctionField A.toBase c) = 1 := by
  rw [← A.algebraMap_comp_toStalk w.centre, RingHom.comp_apply]
  exact w.functionFieldValuation_eq_one hw ((IsUnit.mk0 c hc).map (A.toStalk w.centre))

/-- **The isometric embedding at a valuative point.** Let `κ ⊇ k` be algebraically closed of infinite transcendence degree. For a valuative point `w` of the link there is a `k`-embedding `σ : K → Ω = κ((t^ℝ))` with `|σ(a)| = |a|_w` (Proposition 20.2.2(c)). -/
theorem exists_algHom_absVal_eq_functionFieldValuation (p : ℕ) [Fact p.Prime] [CharP k p]
    {κ : Type u} [Field κ] [Algebra k κ] [IsAlgClosed κ] (hκ : ℵ₀ ≤ Algebra.trdeg k κ)
    (w : A.Link) (hw : w.IsValuative) :
    letI := A.algebraFunctionField
    ∃ σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ,
      ∀ a, Charts.absVal (σ a) = w.functionFieldValuation hw a := by
  let _ := A.algebraFunctionField
  exact Charts.exists_algHom_absVal_eq p hκ A.trdeg_lt_aleph0.le _
    fun c hc => A.functionFieldValuation_toFunctionField w hw hc

section Transport

attribute [local instance] LinkFrame.algebraFunctionField

variable {κ : Type u} [Field κ] [Algebra k κ] (σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ)

/-- The isomorphism of `K` with its image `σ(K)` in `Ω`. -/
noncomputable def fieldRangeEquiv : A.X.functionField ≃ₐ[k] σ.fieldRange :=
  AlgEquiv.ofInjectiveField σ

@[simp]
theorem coe_fieldRangeEquiv (a : A.X.functionField) :
    (A.fieldRangeEquiv σ a : HahnSeries ℝ κ) = σ a :=
  rfl

/-- The flow `θ` of `K` moved to the subfield `σ(K)` of `Ω`: `σ ∘ θ ∘ σ⁻¹`, applied to each coefficient. -/
noncomputable def transportFlow (θ : A.X.functionField →+* PowerSeries A.X.functionField) :
    σ.fieldRange →+* PowerSeries σ.fieldRange :=
  (map (A.fieldRangeEquiv σ : A.X.functionField →+* σ.fieldRange)).comp
    (θ.comp ((A.fieldRangeEquiv σ).symm : σ.fieldRange →+* A.X.functionField))

/-- The coefficients of the moved flow: `θ'_n(σ a) = σ(θ_n(a))`. -/
theorem coeff_transportFlow (θ : A.X.functionField →+* PowerSeries A.X.functionField)
    (a : A.X.functionField) (n : ℕ) :
    ((coeff n (A.transportFlow σ θ (A.fieldRangeEquiv σ a)) : σ.fieldRange) : HahnSeries ℝ κ) =
      σ (coeff n (θ a)) := by
  simp [transportFlow, coeff_map]

/-- The constant coefficient of a moved flow of the chain read at `x` is the identity. -/
theorem constantCoeff_transportFlow (x : A.X) (i : Fin A.chainLength) (b : σ.fieldRange) :
    constantCoeff (A.transportFlow σ (A.chainAt x i) b) = b := by
  obtain ⟨a, rfl⟩ := (A.fieldRangeEquiv σ).surjective b
  apply Subtype.ext
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_transportFlow, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_chainAt, coe_fieldRangeEquiv]

/-- If the flows fix the constants, the flow `θ_i` read at `x`, moved to `σ(K)`, is a `k`-algebra
map `σ(K) → σ(K)⟦T⟧`. -/
noncomputable def transportFlowAlgHom (hA : A.FlowsFixBase) (x : A.X) (i : Fin A.chainLength) :
    σ.fieldRange →ₐ[k] PowerSeries σ.fieldRange :=
  { A.transportFlow σ (A.chainAt x i) with
    commutes' := fun c => by
      have h : (A.fieldRangeEquiv σ).symm (algebraMap k σ.fieldRange c) =
          toFunctionField A.toBase c := (A.fieldRangeEquiv σ).symm.commutes c
      change map (A.fieldRangeEquiv σ : A.X.functionField →+* σ.fieldRange)
        (A.chainAt x i ((A.fieldRangeEquiv σ).symm (algebraMap k σ.fieldRange c))) =
          algebraMap k (PowerSeries σ.fieldRange) c
      rw [h, hA.chainAt x i c, map_C, PowerSeries.algebraMap_apply]
      exact congrArg C ((A.fieldRangeEquiv σ).commutes c) }

theorem transportFlowAlgHom_apply (hA : A.FlowsFixBase) (x : A.X) (i : Fin A.chainLength)
    (b : σ.fieldRange) : A.transportFlowAlgHom σ hA x i b = A.transportFlow σ (A.chainAt x i) b :=
  rfl

end Transport

end LinkFrame

end Singularity
