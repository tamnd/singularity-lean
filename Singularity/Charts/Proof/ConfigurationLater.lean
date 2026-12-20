/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.Proof.PushGround
import Singularity.Charts.Proof.SnocIndependent

/-!
# The later configuration of a push

On a push `P` of a configuration `X`, the later configuration `P.later q' g' A'` has
`K₀' = Q(K₀)`, `T' = (Q(T), u)` and `a' = (a, c)`. The conditions on `K₀'`, `T'`, `a'` and `Ψ'`
come from `X` and the push. The flows `g'`, the model `A'` and the formal flows `α'` are chosen
after the push, so their conditions are hypotheses.

## Main statements

* `Charts.Configuration.PushData.later_fg`, `Charts.Configuration.PushData.later_trdeg_le`,
  `Charts.Configuration.PushData.later_lm`: `Q(K₀)` is finitely generated, of transcendence degree
  at most `n` and has local monomialization at all embeddings.
* `Charts.Configuration.PushData.later_algebraicIndependent`: `(Q(T), u)` is algebraically
  independent over `Q(K₀)`.
* `Charts.Configuration.PushData.later_gauss`: `(a, c)` is Gauss of radius `1` over the later field.
* `Charts.Configuration.PushData.later_Ψ_mem`: `Q(Ψ)` lies in the later field and misses `0`.
* `Charts.Configuration.PushData.IsPush.isConfiguration_later`: the later configuration is a
  configuration, given the conditions on its flows, formal flows and model.

## The proofs

`Q` restricts to a `k`-isomorphism `K₀ ≃ Q(K₀)`, which carries finite generation, the
transcendence degree, local monomialization and the independence of `T` to `Q(K₀)` and `Q(T)`.
The new variable `u` is Gauss of positive radius over `Q(K) = Q(K₀)(Q(T))`, so it is
transcendental there and extends the independent tuple. The later field is `Q(K)(u)`, over which
`(a, c)` is Gauss of radius `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent.PushView

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : Tower.TowerData p K a FF ℓA}
  {V : PushView R}

/-- The core conditions of a push. -/
theorem IsPush.isPushCoreView (h : V.IsPush) : V.IsPushCoreView :=
  ⟨h.r_pos, h.r_lt_one, h.push, h.log_r, h.gauss, h.Q_u, h.Q_top, h.corank_lt⟩

end Descent.PushView

namespace Configuration.PushData

variable {X : Configuration k κ} (P : X.PushData) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
  {n : ℕ}

/-- On a push, the later field `Q(K₀)(Q(T), u)` is `Q(K)(u)`. -/
theorem laterField_eq (hC : P.V.IsPushCoreView) : P.laterField = adjoinTuple P.V.field ![P.V.u] :=
  (pushField_eq P.V hC).trans hC.fieldRange_Q

/-- `Q(K₀)` is finitely generated. -/
theorem later_fg (hX : X.IsConfiguration G n) : P.laterK₀.FG := by
  rw [P.laterK₀_eq_fieldRange]
  exact fg_fieldRange hX.fg _

/-- `Q(K₀)` has transcendence degree at most `n`. -/
theorem later_trdeg_le (hX : X.IsConfiguration G n) : Algebra.trdeg k P.laterK₀ ≤ n := by
  rw [P.laterK₀_eq_fieldRange, trdeg_fieldRange]
  exact hX.trdeg_le

/-- `Q(K₀)` has local monomialization at all embeddings. -/
theorem later_lm (hX : X.IsConfiguration G n) : HasLMAtAllEmbeddings P.laterK₀ := by
  rw [P.laterK₀_eq_fieldRange]
  exact hX.lm.image _

/-- **`T'` is independent over `K₀'`.** On a push, `(Q(T), u)` is algebraically independent over
`Q(K₀)`: `Q(T)` by transport along `Q`, and `u` since it is Gauss of positive radius over `Q(K)`. -/
theorem later_algebraicIndependent (hX : X.IsConfiguration G n) (hC : P.V.IsPushCoreView) :
    AlgebraicIndependent P.laterK₀ P.laterT := by
  let ι₀ : X.K₀ →+* X.field :=
    (IntermediateField.inclusion (le_adjoinTuple X.K₀ X.T : X.K₀ ≤ X.field)).toRingHom
  let φ₀ : X.K₀ →ₐ[k] Ω :=
    P.V.QK.comp (IntermediateField.inclusion (le_adjoinTuple X.K₀ X.T : X.K₀ ≤ X.field))
  let e : X.K₀ ≃ₐ[k] P.laterK₀ :=
    φ₀.equivFieldRange.trans (IntermediateField.equivOfEq P.laterK₀_eq_fieldRange.symm)
  let x' : Fin X.j → X.field := fun i => ⟨X.T i, mem_adjoinTuple X.K₀ X.T i⟩
  have h1 : AlgebraicIndependent P.laterK₀ fun i => pushFun P.V.Q (X.T i) := by
    have h := hX.algebraicIndependent
    rw [algebraicIndependent_iff] at h ⊢
    intro p hp
    obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective
      ((e : X.K₀ ≃+* P.laterK₀) : X.K₀ →+* P.laterK₀) e.surjective p
    have hc : (algebraMap P.laterK₀ Ω).comp ((e : X.K₀ ≃+* P.laterK₀) : X.K₀ →+* P.laterK₀) =
        (P.V.QK : X.field →+* Ω).comp ι₀ :=
      RingHom.ext fun c => φ₀.equivFieldRange_apply_coe c
    have hfun : (fun i => pushFun P.V.Q (X.T i)) = (P.V.QK : X.field →+* Ω) ∘ x' :=
      funext fun i => (P.QK_eq_pushFun (x' i)).symm
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, hfun,
      ← MvPolynomial.eval₂_comp_left] at hp
    have h3 : MvPolynomial.eval₂ ι₀ x' q = 0 :=
      (map_eq_zero_iff _ (P.V.QK : X.field →+* Ω).injective).1 hp
    have h4 : MvPolynomial.aeval X.T q = 0 := by
      have hv := congrArg (X.field.val : X.field →+* Ω) h3
      have hι : (X.field.val : X.field →+* Ω).comp ι₀ = algebraMap X.K₀ Ω :=
        RingHom.ext fun _ => rfl
      rw [MvPolynomial.eval₂_comp_left, map_zero, hι] at hv
      exact hv
    rw [h q h4, map_zero]
  have hu : Transcendental P.V.field P.V.u :=
    (hC.isGaussTuple_u.algebraicIndependent fun _ => hC.r_pos).transcendental 0
  exact algebraicIndependent_snoc_of_transcendental h1
    ((le_adjoinTuple P.laterK₀ _).trans_eq P.field_eq_adjoinTuple.symm)
    (fun i => by rw [P.field_eq_adjoinTuple]; exact mem_adjoinTuple _ _ i) hu

/-- **The later Gauss tuple.** On a push, `(a, c)` is Gauss of radius `1` over the later field. -/
theorem later_gauss (hX : X.IsConfiguration G n) (hC : P.V.IsPushCoreView) :
    IsGaussTuple P.laterField (Fin.append X.a P.V.c) fun _ => 1 := by
  rw [P.laterField_eq hC]
  exact hC.isGaussTuple_later_adjoin hX.gauss

open scoped Classical in
/-- On a push, the pushed finite set `Q(Ψ)` lies in the later field and misses `0`. -/
theorem later_Ψ_mem (hX : X.IsConfiguration G n) (hC : P.V.IsPushCoreView) :
    ∀ ψ ∈ X.Ψ.image (pushFun P.V.Q), ψ ∈ P.laterField ∧ ψ ≠ 0 := by
  intro ψ hψ
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
  obtain ⟨hfK, hf0⟩ := hX.Ψ_mem f hf
  have hQ : pushFun P.V.Q f = P.V.QK ⟨f, hfK⟩ := (P.QK_eq_pushFun ⟨f, hfK⟩).symm
  rw [hQ]
  refine ⟨?_, (map_ne_zero P.V.QK).2 fun h => hf0 (congrArg Subtype.val h)⟩
  show _ ∈ X.pushField P.V.Q
  rw [pushField_eq P.V hC]
  exact AlgHom.mem_fieldRange.2
    ⟨IntermediateField.inclusion (le_adjoinTuple X.field ![P.V.u]) ⟨f, hfK⟩, rfl⟩

/-- **The later configuration.** On a push of a configuration, the later configuration is a
configuration when its formal flows have positive radius and law constants in `k`, and its flows
and model satisfy their conditions. -/
theorem IsPush.isConfiguration_later (hX : X.IsConfiguration G n) (hP : P.IsPush G)
    (hrad : ∀ l, 0 < (P.α' l).radius)
    (hL0 : ∀ l, ∃ x : k, (P.α' l).lawConst = algebraMap k _ x)
    {q' : ℕ} {g' : Fin q' → Ω ≃+* Ω} {A' : Subalgebra k Ω}
    (hflow : ∀ t, IsGenericFlow G P.laterField (Fin.append X.a P.V.c) (g' t))
    (hlaw : ∀ t, HasGroupLaw P.laterField (Fin.append X.a P.V.c) (g' t))
    (htorus : ∀ i, ∃ t, IsTorusFlow P.laterK₀ P.laterT i (Fin.append X.a P.V.c) (g' t))
    (hmodel : IsAffineModelIn P.laterField A') :
    (P.later q' g' A').IsConfiguration G n where
  fg := P.later_fg hX
  trdeg_le := P.later_trdeg_le hX
  lm := P.later_lm hX
  algebraicIndependent := P.later_algebraicIndependent hX hP.view.isPushCoreView
  full := hP.full
  N_pos := by
    have h := hX.N_pos
    show 0 < X.N + P.R.e
    omega
  gauss := P.later_gauss hX hP.view.isPushCoreView
  flow := hflow
  groupLaw := hlaw
  torus := htorus
  radius_pos := hrad
  lawConst_mem := hL0
  one_lt_γ := NNReal.sqrt_one.symm.trans_lt (NNReal.sqrt_lt_sqrt.2 hX.one_lt_γ)
  model := hmodel
  Ψ_mem := P.later_Ψ_mem hX hP.view.isPushCoreView

end Configuration.PushData

end

end Singularity.Charts
