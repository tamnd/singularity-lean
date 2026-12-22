/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FlowKernel

/-!
# One layer of the kernel coordinates of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow.
One layer passes from coordinates `c_0, ..., c_r` of the kernel `B_k` of the flow to coordinates `c_0^p, F_1, ..., F_r` of `B_(k+1)`.
This file gives the chain rule for `θ_(p^k)`, the projection to the kernel of level `k + 1` and the layer step for the flow map of a line flow.
The flow map is in the layer setting (`Singularity.Model.LineFlow.isLayerSetting`), and the statements are the generic ones of `Singularity.Flows.Proof.Wound.HasseKernel` for `θ` the flow map; the facts about series on the closed unit polydisc that the step uses are also there.

On the kernel `B_k` of level `k`, `θ_(p^k)` satisfies the chain rule `θ_(p^k)(G(c)) = Σ_l (∂_l G)(c) θ_(p^k)(c_l)` for series `c_l` in `B_k` with constant terms `0`.
For `g` and `y` in `B_k` with `g θ_(p^k)(y) = 1`, put `E = g θ_(p^k)`. The projection `Σ_(i<p) (-y)^i E^i f / i!` of a series `f` in `B_k` lies in `B_k` and is killed by `θ_(p^k)`, since `E` is a derivation with `E y = 1` and `E^p = 0`.

One layer: let `c_0, ..., c_r` be coordinates of `B_k` and `θ_(p^k)(c_0) = λ e` with `e` a unit, and take `y = c_0` and `g = (λ e)⁻¹`.
Each `E^i c_l` is `H_(l,i)(c)` for an integral `H_(l,i)`, so the projection `F_l` of `c_l` is `Φ_l(c)` for `Φ_l = Σ_(i<p) (-X_0)^i H_(l,i) / i!`.
The family `(X_0, Φ)` is an automorphism of the closed unit polydisc, so `c_0, F_1, ..., F_r` are again coordinates of `B_k`, and the chain rule reads `θ_(p^k)(G(c_0, F)) = (∂_0 G)(c_0, F) λ e`.
Hence `G(c_0, F)` lies in `B_(k+1)` exactly when `∂_0 G = 0`, that is when `G = H(X_0^p)`, and `c_0^p, F_1, ..., F_r` are coordinates of `B_(k+1)`.

## Main results

* `Singularity.Model.LineFlow.flowMap_coeff_subst`: the chain rule for `θ_(p^k)` on the kernel of level `k`.
* `Singularity.Model.LineFlow.layerProj`: the projection `Σ_(i<p) (-y)^i E^i f / i!`.
* `Singularity.Model.LineFlow.flowMap_coeff_layerProj`: `θ_(p^k)` kills the projection.
* `Singularity.Model.LineFlow.exists_layer_succ`: coordinates `c_0^p, F_1, ..., F_r` of `B_(k+1)` from coordinates `c_0, ..., c_r` of `B_k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

namespace LineFlow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y)

variable {L} in
/-- The inverse of a series in the kernel of level `k` is in the kernel of level `k`. -/
theorem IsKernel.of_mul_eq_one {k : ℕ} {e e' : MvPowerSeries (Fin (j + 1)) P}
    (he : L.IsKernel k e) (hee : e * e' = 1) : L.IsKernel k e' :=
  HasseSchmidtMap.IsKernel.of_mul_eq_one he hee

/-- The Leibniz rule for `θ_(p^k)` on the kernel of level `k`. -/
theorem flowMap_coeff_pow_mul [Fact p.Prime] {k : ℕ} {f g : MvPowerSeries (Fin (j + 1)) P}
    (hf : L.IsKernel k f) (hg : L.IsKernel k g) :
    L.flowMap.coeff (p ^ k) (f * g) =
      f * L.flowMap.coeff (p ^ k) g + g * L.flowMap.coeff (p ^ k) f :=
  L.isLayerSetting.coeff_pow_mul hf hg

/-- **The chain rule.** If the series `c_l` have constant terms `0` and lie in the kernel of level
`k`, then `θ_(p^k)(G(c)) = Σ_l (∂_l G)(c) θ_(p^k)(c_l)`. -/
theorem flowMap_coeff_subst [Fact p.Prime] {k r : ℕ}
    {c : Fin (r + 1) → MvPowerSeries (Fin (j + 1)) P} (hc0 : ∀ l, constantCoeff (c l) = 0)
    (hck : ∀ l, L.IsKernel k (c l)) (G : MvPowerSeries (Fin (r + 1)) P) :
    L.flowMap.coeff (p ^ k) (subst c G) =
      ∑ l, subst c (pderiv l G) * L.flowMap.coeff (p ^ k) (c l) :=
  L.isLayerSetting.coeff_pow_subst hc0 hck G

/-- The operator `E = g θ_(p^k)`. -/
def layerOp (k : ℕ) (g f : MvPowerSeries (Fin (j + 1)) P) : MvPowerSeries (Fin (j + 1)) P :=
  L.flowMap.layerOp p k g f

/-- The projection `Σ_(i<p) (-y)^i E^i f / i!` for `E = g θ_(p^k)`. -/
def layerProj (k : ℕ) (y g f : MvPowerSeries (Fin (j + 1)) P) : MvPowerSeries (Fin (j + 1)) P :=
  L.flowMap.layerProj p k y g f

theorem isKernel_layerOp_iterate [Fact p.Prime] {k : ℕ} {g f : MvPowerSeries (Fin (j + 1)) P}
    (hg : L.IsKernel k g) (hf : L.IsKernel k f) (i : ℕ) :
    L.IsKernel k ((L.layerOp k g)^[i] f) :=
  L.isLayerSetting.isKernel_layerOp_iterate hg hf i

theorem isKernel_layerProj [Fact p.Prime] {k : ℕ} {y g f : MvPowerSeries (Fin (j + 1)) P}
    (hy : L.IsKernel k y) (hg : L.IsKernel k g) (hf : L.IsKernel k f) :
    L.IsKernel k (L.layerProj k y g f) :=
  L.isLayerSetting.isKernel_layerProj hy hg hf

theorem constantCoeff_layerProj [Fact p.Prime] (k : ℕ) {y : MvPowerSeries (Fin (j + 1)) P}
    (hy : constantCoeff y = 0) (g f : MvPowerSeries (Fin (j + 1)) P) :
    constantCoeff (L.layerProj k y g f) = constantCoeff f :=
  L.flowMap.constantCoeff_layerProj p k hy g f

/-- If `g θ_(p^k)(y) = 1`, then `θ_(p^k)` kills the projection `Σ_(i<p) (-y)^i E^i f / i!`. -/
theorem flowMap_coeff_layerProj [Fact p.Prime] {k : ℕ} {y g f : MvPowerSeries (Fin (j + 1)) P}
    (hy : L.IsKernel k y) (hg : L.IsKernel k g) (hf : L.IsKernel k f)
    (hgy : g * L.flowMap.coeff (p ^ k) y = 1) :
    L.flowMap.coeff (p ^ k) (L.layerProj k y g f) = 0 :=
  L.isLayerSetting.coeff_layerProj hy hg hf hgy

section Layer

open Polydisc

/-- **One layer of the kernel coordinates.** Let `c_0, ..., c_r` be coordinates of the kernel of
level `k`: integral series with constant terms `0` such that `G ↦ G(c)` keeps the sup norm of
bounded series and the bounded series of the kernel are the `G(c)` with `G` bounded. Let
`θ_(p^k)(c_0) = λ e` with `λ ≠ 0` and `e e' = 1` for an integral `e'`, and let the coefficients of
every `θ_(p^k)(c_l)` have valuation at most that of `λ`. Then `c_0^p, F_1, ..., F_r` are coordinates
of the kernel of level `k + 1`, where `F_l` is the projection of `c_l` for `y = c_0` and
`E = λ⁻¹ e' θ_(p^k)`. -/
theorem exists_layer_succ [Fact p.Prime] {k r : ℕ}
    (c : Fin (r + 1) → MvPowerSeries (Fin (j + 1)) P) (hc0 : ∀ l, constantCoeff (c l) = 0)
    (hc1 : ∀ l u, w (coeff u (c l)) ≤ 1)
    (hiso : ∀ g, IsUnitBounded w g → unitNorm w (subst c g) = unitNorm w g)
    (hker : ∀ f, IsUnitBounded w f → (L.IsKernel k f ↔ ∃ g, IsUnitBounded w g ∧ f = subst c g))
    {lam : P} (hlam : lam ≠ 0) {e e' : MvPowerSeries (Fin (j + 1)) P}
    (he' : ∀ u, w (coeff u e') ≤ 1) (hee : e * e' = 1)
    (hD0 : L.flowMap.coeff (p ^ k) (c 0) = C lam * e)
    (hDl : ∀ l u, w (coeff u (L.flowMap.coeff (p ^ k) (c l))) ≤ w lam) :
    ∃ F : Fin r → MvPowerSeries (Fin (j + 1)) P,
      F = (fun l => L.layerProj k (c 0) (C lam⁻¹ * e') (c l.succ)) ∧
      (∀ l, constantCoeff (F l) = 0) ∧ (∀ l u, w (coeff u (F l)) ≤ 1) ∧
      (∀ g, IsUnitBounded w g → unitNorm w (subst (Fin.cons (c 0 ^ p) F) g) = unitNorm w g) ∧
      ∀ f, IsUnitBounded w f →
        (L.IsKernel (k + 1) f ↔ ∃ g, IsUnitBounded w g ∧ f = subst (Fin.cons (c 0 ^ p) F) g) :=
  L.isLayerSetting.exists_layer_succ c hc0 hc1 hiso hker hlam he' hee hD0 hDl

end Layer

end LineFlow

end Model

end Singularity
