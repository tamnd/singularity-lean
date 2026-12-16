/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.TowerData
import Singularity.Charts.Tower.Maps
import Singularity.Charts.Proof.CorankZeroCase

/-!
# The view of a push over a tower record

Moves 2 and 3 of the corank step (`Charts.PolynomialPushStepK₀`) read a tower record `R` over
`(K, a)` through a view (`Charts.Descent.PushView`): a new variable `u` of radius `r`, a point
`s'`, new coordinates `c`, a `k`-embedding `Q` of `K(u)` that is the top lift of `R` on the ring
of its third chart, the pushed families `g₁` and the pushed letter flow `gΘ`. Its conditions
(`Charts.Descent.PushView.IsPush`) contain a core (`Charts.Descent.PushView.IsPushCoreView`) that
reads only `u`, `r`, `s'`, `c` and `Q`. Field names follow `Charts.ThetaPush.IsThetaPush`.

## Main definitions

* `Charts.pushFun`: a `k`-embedding of `L(u)` as a function on `Ω`, zero off `L(u)`.
* `Charts.Descent.PushView`, `Charts.Descent.PushView.IsPush`: a push over a tower record.
* `Charts.Descent.PushView.IsPushCoreView`: its core conditions.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

open scoped Classical in
/-- A `k`-embedding `Q` of `L(u)` as a function on `Ω`, zero off `L(u)`. -/
def pushFun {L : IntermediateField k Ω} {u : Ω} (Q : adjoinTuple L ![u] →ₐ[k] Ω) (x : Ω) : Ω :=
  if h : x ∈ adjoinTuple L ![u] then Q ⟨x, h⟩ else 0

theorem pushFun_of_mem {L : IntermediateField k Ω} {u : Ω} (Q : adjoinTuple L ![u] →ₐ[k] Ω)
    {x : Ω} (h : x ∈ adjoinTuple L ![u]) : pushFun Q x = Q ⟨x, h⟩ := by
  unfold pushFun
  exact dite_eq_left h

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1}

/-- A push over the tower record `R`: a new variable `u` of radius `r`, a point `s'`, new
coordinates `c`, a `k`-embedding `Q` of `K(u)`, pushed families `g₁` and a pushed letter flow. -/
structure PushView (R : TowerData p K a FF ℓA) where
  /-- The new variable. -/
  u : Ω
  /-- The radius of `u`. -/
  r : ℝ≥0
  /-- The push point. -/
  s' : Fin R.e → Ω
  /-- The new coordinates. -/
  c : Fin R.e → Ω
  /-- The push embedding. -/
  Q : adjoinTuple K ![u] →ₐ[k] Ω
  /-- The pushed families. -/
  g₁ : Fin n → Ω ≃+* Ω
  /-- The pushed flow of the letters. -/
  gΘ : Ω ≃+* Ω

namespace PushView

variable {R : TowerData p K a FF ℓA} (P : PushView R)

/-- `Q` on `K`. -/
def QK : K →ₐ[k] Ω := P.Q.comp (IntermediateField.inclusion (le_adjoinTuple K ![P.u]))

/-- The image `Q(K)`. -/
def field : IntermediateField k Ω := P.QK.fieldRange

/-- The tuple `(u, s', c)`. -/
def tuple : Fin (R.e + R.e + 1) → Ω := Fin.cons (α := fun _ => Ω) P.u (Fin.append P.s' P.c)

/-- The radii `(r, 1, …, 1)` of the tuple. -/
def radii : Fin (R.e + R.e + 1) → ℝ≥0 := Fin.cons (α := fun _ => ℝ≥0) P.r 1

/-- The conditions on a push over `R`, read on the charts of `R`. -/
structure IsPush : Prop where
  r_pos : 0 < P.r
  r_lt_one : P.r < 1
  push : 1 < R.ρ * P.r
  /-- No positive power of `r` is a value of `K`. -/
  log_r : ∀ m : ℕ, 0 < m → ∀ h ∈ K, P.r ^ m ≠ absVal h
  gauss : IsGaussTuple (adjoinTuple K a) P.tuple P.radii
  Q_u : ∀ f : adjoinTuple K ![P.u], (f : Ω) = P.u → P.Q f = P.u
  /-- On the ring of `C₃`, `Q` is the top lift at `s' / u`. -/
  Q_top : ∀ (f : chartSub K R.C₃) (g : adjoinTuple K ![P.u]), (g : Ω) = ((f : K) : Ω) →
    P.Q g = R.T₄ (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u)) f
  g₁_iso : ∀ t, IsIsometric (P.g₁ t) ∧ FixesGround k (P.g₁ t)
  g₁_fix : ∀ t, (∀ i, P.g₁ t (Fin.append a P.c i) = Fin.append a P.c i) ∧ P.g₁ t P.u = P.u
  /-- `g₁ t ∘ Q = Q ∘ FF t` on `K`, for every extension of `Q` to `K(u)(a)` that fixes `a`. -/
  g₁_Q : ∀ Qa : adjoinTuple (adjoinTuple K ![P.u]) a →ₐ[k] Ω,
    (∀ (f : adjoinTuple K ![P.u]) (g : adjoinTuple (adjoinTuple K ![P.u]) a),
      (f : Ω) = g → Qa g = P.Q f) →
    (∀ i (g : adjoinTuple (adjoinTuple K ![P.u]) a), (g : Ω) = a i → Qa g = a i) →
    ∀ t (f : K) (h : adjoinTuple (adjoinTuple K ![P.u]) a), (FF t).g (f : Ω) = (h : Ω) →
      P.g₁ t (P.QK f) = Qa h
  gΘ_iso : IsIsometric P.gΘ ∧ FixesGround k P.gΘ
  gΘ_u : P.gΘ P.u = P.u
  /-- On the ring of `C₁`, `gΘ ∘ Q` is the lift `T₂` at `c / u` over `Q` on `C₂`. -/
  gΘ_eq : ∀ f : chartSub K R.C₁, P.gΘ (P.QK (f : K)) =
    R.T₂ true (extendPt (restrictPt P.QK R.C₂)
      fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u)) f
  corank_lt : Monomialization.corank P.field < Monomialization.corank K

/-- The view with the pushed families `g₁` and the pushed letter flow `gΘ` replaced. -/
def withFlows (g₁ : Fin n → Ω ≃+* Ω) (gΘ : Ω ≃+* Ω) : PushView R :=
  { P with g₁ := g₁, gΘ := gΘ }

/-- The core conditions on a push over `R`: those of `IsPush` that read only `u`, `r`, `s'`, `c`
and `Q`. -/
structure IsPushCoreView : Prop where
  r_pos : 0 < P.r
  r_lt_one : P.r < 1
  push : 1 < R.ρ * P.r
  /-- No positive power of `r` is a value of `K`. -/
  log_r : ∀ m : ℕ, 0 < m → ∀ h ∈ K, P.r ^ m ≠ absVal h
  gauss : IsGaussTuple (adjoinTuple K a) P.tuple P.radii
  Q_u : ∀ f : adjoinTuple K ![P.u], (f : Ω) = P.u → P.Q f = P.u
  /-- On the ring of `C₃`, `Q` is the top lift at `s' / u`. -/
  Q_top : ∀ (f : chartSub K R.C₃) (g : adjoinTuple K ![P.u]), (g : Ω) = ((f : K) : Ω) →
    P.Q g = R.T₄ (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u)) f
  corank_lt : Monomialization.corank P.field < Monomialization.corank K

theorem isPushCoreView_withFlows (g₁ : Fin n → Ω ≃+* Ω) (gΘ : Ω ≃+* Ω) :
    (P.withFlows g₁ gΘ).IsPushCoreView ↔ P.IsPushCoreView :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

end PushView

end Descent

end

end Singularity.Charts
