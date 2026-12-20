/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushView

/-!
# The push of a configuration: data and conditions

A push of a configuration `X` (`Charts.Configuration.PushData`) is a tower record over `(K, a)`
whose families realize the flows of `X`, a view of it (`Charts.Descent.PushView`) and formal flows
`α'` of the later field. The later configuration (`Charts.Configuration.PushData.later`) has
`K₀' = Q(K₀)`, `T' = (Q(T), u)`, `a' = (a, c)` and `γ' = √γ`; its flows and model are chosen
after the push.
The conditions (`Charts.Configuration.PushData.IsPush`) add to those of the view that `gΘ` has a
group law over the later field and fixes `(a, c)`, that the pushed families come from a push point
on `C₂` (`Charts.Configuration.HasPushPoint`), that the `α'_l` move along `Q`, and that the corank
of `K₀` drops. The conditions on `g₁` and `gΘ` alone (`Charts.Configuration.IsPushFamilies`) and
the core of the view give a push (`Charts.Configuration.isPush_of_core_families`).

## Main definitions

* `Charts.Configuration.pushK₀`, `Charts.Configuration.pushT`, `Charts.Configuration.pushField`:
  `Q(K₀)`, `(Q(T), u)` and `Q(K₀)(Q(T), u)` for an embedding `Q` of `K(u)`.
* `Charts.Configuration.HasPushPoint`: the push point on `C₂` behind the pushed families.
* `Charts.Configuration.IsPushFamilies`: the conditions on the pushed families and letter flow.
* `Charts.Configuration.PushData`, `Charts.Configuration.PushData.IsPush`,
  `Charts.Configuration.PushData.later`: a push of a configuration and the later configuration.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Configuration

open Tower Letter

section Pushed

variable (X : Configuration k κ) {u : HahnSeries ℝ κ}
  (Q : adjoinTuple X.field ![u] →ₐ[k] HahnSeries ℝ κ)

/-- The pushed ground field `Q(K₀)`. -/
def pushK₀ : IntermediateField k Ω := IntermediateField.adjoin k (pushFun Q '' X.K₀)

/-- The pushed elements `(Q(T), u)`. -/
def pushT : Fin (X.j + 1) → Ω := Fin.snoc (α := fun _ => Ω) (fun i => pushFun Q (X.T i)) u

/-- The pushed field `Q(K₀)(Q(T), u)`. -/
def pushField : IntermediateField k Ω := adjoinTuple (X.pushK₀ Q) (X.pushT Q)

end Pushed

/-- A push of the configuration `X`: a tower record over `(K, a)`, a view of it, and the formal
flows `α'` of the later field `Q(K₀)(Q(T), u)`. -/
structure PushData (X : Configuration k κ) where
  /-- The characteristic of the tower record. -/
  p : ℕ
  /-- The families of the tower record, one for each flow of `X`. -/
  FF : Fin X.q → Bridge.IsometricFamily X.field X.a
  /-- The number of extra letters. -/
  nA : ℕ
  /-- The extra letters. -/
  ℓA : Fin nA → HenselianPointAction X.field 1
  /-- The tower record. -/
  R : TowerData p X.field X.a FF ℓA
  /-- The push over `R`. -/
  V : Descent.PushView R
  /-- The later formal flows. -/
  α' : Fin X.m → FormalFlow (X.pushField V.Q)

/-- A push point on `C₂` for the pushed families `g₁` of a view: a point `Q₂` of the product chart
of `C₂` that is `QK` on the ring of `C₂` and fixes `a`, with `g₁ t ∘ QK` on the ring of `C₁` equal
to `Q₂`, extended to `H(C₂, a)`, after the family `FF t` (the clause `g₁_eq`). -/
def HasPushPoint (X : Configuration k κ) {p : ℕ}
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} {R : TowerData p X.field X.a FF ℓA}
    (V : Descent.PushView R) : Prop :=
  ∃ Q₂ : ChartPt R.C₂ X.a,
    (∀ f : chartSub X.field R.C₂, Q₂ (chartPtIncl X.field R.C₂ X.a f) = V.QK (f : X.field)) ∧
    (∀ j (x : (Monomialization.productChart R.C₂ X.a).ring), (x : Ω) = X.a j → Q₂ x = X.a j) ∧
    ∀ t (f : chartSub X.field R.C₁) (f' : chartHenselSubring R.C₂ X.a),
      (f' : Ω) = (FF t).flow true ((f : X.field) : Ω) →
        V.g₁ t (V.QK (f : X.field)) = extendToHensel Q₂ f'

/-- The conditions on the pushed families `g₁` and the pushed letter flow `gΘ` of a view of a
tower record over `(K, a)`, for the class `G`: those of `Descent.PushView.IsPush` on `g₁` and
`gΘ`, both are allowed, `gΘ` has a group law over the later field `Q(K₀)(Q(T), u)` and the tuple
`(a, c)`, `gΘ` fixes `(a, c)`, and they come from a push point on `C₂`. -/
structure IsPushFamilies (X : Configuration k κ) (G : (Ω ≃+* Ω) → Prop) {p : ℕ}
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} {R : TowerData p X.field X.a FF ℓA}
    (V : Descent.PushView R) : Prop where
  g₁_iso : ∀ t, IsIsometric (V.g₁ t) ∧ FixesGround k (V.g₁ t)
  g₁_fix : ∀ t, (∀ i, V.g₁ t (Fin.append X.a V.c i) = Fin.append X.a V.c i) ∧ V.g₁ t V.u = V.u
  /-- `g₁ t ∘ Q = Q ∘ FF t` on `K`, for every extension of `Q` to `K(u)(a)` that fixes `a`. -/
  g₁_Q : ∀ Qa : adjoinTuple (adjoinTuple X.field ![V.u]) X.a →ₐ[k] Ω,
    (∀ (f : adjoinTuple X.field ![V.u]) (g : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
      (f : Ω) = g → Qa g = V.Q f) →
    (∀ i (g : adjoinTuple (adjoinTuple X.field ![V.u]) X.a), (g : Ω) = X.a i → Qa g = X.a i) →
    ∀ t (f : X.field) (h : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
      (FF t).g (f : Ω) = (h : Ω) → V.g₁ t (V.QK f) = Qa h
  gΘ_iso : IsIsometric V.gΘ ∧ FixesGround k V.gΘ
  gΘ_u : V.gΘ V.u = V.u
  /-- On the ring of `C₁`, `gΘ ∘ Q` is the lift `T₂` at `c / u` over `Q` on `C₂`. -/
  gΘ_eq : ∀ f : chartSub X.field R.C₁, V.gΘ (V.QK (f : X.field)) =
    R.T₂ true (extendPt (restrictPt V.QK R.C₂)
      fun i => restrictPt V.QK R.C₂ R.ν₂ * (V.c i / V.u)) f
  g₁_mem : ∀ t, G (V.g₁ t)
  gΘ_mem : G V.gΘ
  /-- The pushed letter flow has a group law over `Q(K₀)(Q(T), u)` and `(a, c)`. -/
  gΘ_law : HasGroupLaw (X.pushField V.Q) (Fin.append X.a V.c) V.gΘ
  gΘ_fix : ∀ i, V.gΘ (Fin.append X.a V.c i) = Fin.append X.a V.c i
  /-- The pushed families come from a push point `Q₂` on the product chart of `C₂`. -/
  pushPoint : X.HasPushPoint V

/-- A view whose core and families satisfy their conditions is a push. -/
theorem isPush_of_core_families {X : Configuration k κ} {G : (Ω ≃+* Ω) → Prop} {p : ℕ}
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} {R : TowerData p X.field X.a FF ℓA}
    {V : Descent.PushView R} (hC : V.IsPushCoreView) (hF : X.IsPushFamilies G V) : V.IsPush :=
  ⟨hC.r_pos, hC.r_lt_one, hC.push, hC.log_r, hC.gauss, hC.Q_u, hC.Q_top, hF.g₁_iso, hF.g₁_fix,
    hF.g₁_Q, hF.gΘ_iso, hF.gΘ_u, hF.gΘ_eq, hC.corank_lt⟩

namespace PushData

variable {X : Configuration k κ} (P : X.PushData)

/-- `K₀' = Q(K₀)`. -/
def laterK₀ : IntermediateField k Ω := X.pushK₀ P.V.Q

/-- `T' = (Q(T), u)`. -/
def laterT : Fin (X.j + 1) → Ω := X.pushT P.V.Q

/-- The later field `K₀'(T')`. -/
def laterField : IntermediateField k Ω := X.pushField P.V.Q

/-- The tuple `(u, s', c)`. -/
def tuple : Fin (P.R.e + P.R.e + 1) → Ω := P.V.tuple

/-- The radii `(r, 1, …, 1)`. -/
def radii : Fin (P.R.e + P.R.e + 1) → ℝ≥0 := P.V.radii

open scoped Classical in
/-- The later configuration, for flows `g'` and a model `A'` chosen after the push. Its constant
is `√γ`. -/
def later (q' : ℕ) (g' : Fin q' → Ω ≃+* Ω) (A' : Subalgebra k Ω) : Configuration k κ where
  K₀ := P.laterK₀
  j := X.j + 1
  T := P.laterT
  N := X.N + P.R.e
  a := Fin.append X.a P.V.c
  q := q'
  g := g'
  m := X.m
  α := P.α'
  γ := NNReal.sqrt X.γ
  A := A'
  Ψ := X.Ψ.image (pushFun P.V.Q)

@[simp] theorem later_K₀ (q' g' A') : (P.later q' g' A').K₀ = P.laterK₀ := rfl

@[simp] theorem later_field (q' g' A') : (P.later q' g' A').field = P.laterField := rfl

@[simp] theorem later_a (q' g' A') : (P.later q' g' A').a = Fin.append X.a P.V.c := rfl

@[simp] theorem later_γ (q' g' A') : (P.later q' g' A').γ = NNReal.sqrt X.γ := rfl

/-- The conditions on a push of `X` for the class `G`: the view is a push, the families realize
the flows of `X`, the formal flows move along `Q`, and the corank of `K₀` drops. -/
structure IsPush (G : (Ω ≃+* Ω) → Prop) : Prop where
  view : P.V.IsPush
  FF_g : ∀ t, (P.FF t).g = X.g t
  e_pos : 1 ≤ P.R.e
  /-- The pushed families are allowed flows. -/
  g₁_mem : ∀ t, G (P.V.g₁ t)
  gΘ_mem : G P.V.gΘ
  /-- The pushed letter flow has a group law over the later field and `(a, c)`. -/
  gΘ_law : HasGroupLaw P.laterField (Fin.append X.a P.V.c) P.V.gΘ
  gΘ_fix : ∀ i, P.V.gΘ (Fin.append X.a P.V.c i) = Fin.append X.a P.V.c i
  /-- The pushed families come from a push point `Q₂` on the product chart of `C₂`. -/
  pushPoint : X.HasPushPoint P.V
  cap_eq : ∀ l, (P.α' l).cap = (X.α l).cap
  /-- `α'_l` moves `Q(f)` as `α_l` moves `f`, coefficient by coefficient. -/
  α'_coeff : ∀ l, ∀ f ∈ X.field, ∀ e,
    seriesCoeff P.laterField (P.α' l).toAlgHom e (pushFun P.V.Q f) =
      pushFun P.V.Q (seriesCoeff X.field (X.α l).toAlgHom e f)
  α'_u : ∀ l, (P.α' l).toAlgHom (ofAmbient _ P.V.u) = PowerSeries.C (ofAmbient _ P.V.u)
  gauss_later : IsGaussTuple P.V.field (Fin.append X.a P.V.c) fun _ => 1
  full : IsFull P.laterField
  corank_lt : Monomialization.corank P.laterK₀ < Monomialization.corank X.K₀

end PushData

end Configuration

end

end Singularity.Charts
