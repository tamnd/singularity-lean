/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.TensorTaylor
import Singularity.Flows.Proof.Level.Isometric.TaylorVirtual
import Singularity.Flows.Proof.Model.VirtualBoxOrthogonal

/-!
# The Taylor lower bound for tensor Taylor data

This is the first step of the tensor norm condition for the record
`Singularity.Arc.TensorTaylorData` (items F31 and F41 of the plan for Statement F, issue #1434).
Let `R` be such a record over `η : F → P`, with Taylor map `tay : N → P[[X]]` in `n` variables, and
let `q = p^D`. There are elements `g_J ∈ F`, one for each exponent `J` in the box `q`, with
`η(g_J) ≠ 0`, that satisfy a lower bound against `q`-th powers from `N`: for every `c₀ > 1` the
elements can be chosen so that every family `z_J ∈ N` has
`|z_J|^q |η(g_J)| ≤ c₀ |∑_J η(g_J) z_J^q|`. In particular such a sum vanishes only if every `z_J`
does.

## The proof

Take the box orthogonal elements `g_J` of the virtual coordinates
(`Singularity.Model.IsVirtualCoordinates.exists_boxOrthogonal`) and put `S = ∑_J η(g_J) z_J^q`,
an element of `N`. The Taylor map is a ring map with `tay(η(g)) = Φ(g)`, so
`tay(S) = ∑_J Φ(g_J) tay(z_J)^q`. Below the box, a `q`-th power has no monomial other than `1`
(`Singularity.coeff_pow_pow_mul_of_lt`), and the constant term of `tay(z)` is `z`. So the
coefficient of `tay(S)` at the box exponent `I` is `∑_J z_J^q coeff_I Φ(g_J)`. Every coefficient
of `tay(S)` has absolute value at most `|S|`, and box orthogonality turns this into the bound.

## Main statements

* `Singularity.Arc.TensorTaylorData.coeff_tay_sum_mul_pow`: the coefficients of `tay(S)` below
  the box.
* `Singularity.Arc.TensorTaylorData.exists_lowerBound`: the lower bound.
* `Singularity.Arc.TensorTaylorData.eq_zero_of_sum_mul_pow_eq_zero`: under the lower bound, a
  vanishing sum has vanishing terms.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

noncomputable section

universe u

namespace Singularity

namespace Arc

open MvPowerSeries NNReal Model Singularity.Algebra

namespace TensorTaylorData

variable {k F P : Type u} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {n : ℕ} {η : F →ₐ[k] P}
  {Φ : F →ₐ[k] MvPowerSeries (Fin n) P} (R : TensorTaylorData p w η Φ)

omit [ExpChar P p] in
/-- The element `∑_J η(g_J) z_J^(p^D)` of `N`, seen in `P`. -/
theorem coe_sum_mul_pow {β : Type*} [Fintype β] (D : ℕ) (g : β → F) (z : β → R.N) :
    ((∑ J, ⟨η (g J), R.map_mem (g J)⟩ * z J ^ p ^ D : R.N) : P) =
      ∑ J, η (g J) * (z J : P) ^ p ^ D := by
  push_cast
  rfl

/-- Below the box `p^D`, the coefficients of `tay(∑_J η(g_J) z_J^(p^D))` are
`∑_J z_J^(p^D) coeff Φ(g_J)`. -/
theorem coeff_tay_sum_mul_pow {β : Type*} [Fintype β] (D : ℕ) (g : β → F) (z : β → R.N)
    {u : Fin n →₀ ℕ} (hu : ∀ i, u i < p ^ D) :
    coeff u (R.tay (∑ J, ⟨η (g J), R.map_mem (g J)⟩ * z J ^ p ^ D)) =
      ∑ J, (z J : P) ^ p ^ D * coeff u (Φ (g J)) := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, map_pow, R.tay_η, mul_comm (Φ (g J)),
    coeff_pow_pow_mul_of_lt (R.tay (z J)) (Φ (g J)) D hu, R.constantCoeff_tay]

/-- **The Taylor lower bound.** For `c₀ > 1` there are `g_J ∈ F` with `η(g_J) ≠ 0`, one for each
exponent `J` in the box `p^D`, such that every family `z_J ∈ N` has
`|z_J^(p^D)| |η(g_J)| ≤ c₀ |∑_J η(g_J) z_J^(p^D)|`. -/
theorem exists_lowerBound (D : ℕ) {c₀ : ℝ≥0} (hc₀ : 1 < c₀) :
    ∃ g : (Fin n → Fin (p ^ D)) → F, (∀ J, η (g J) ≠ 0) ∧
      ∀ (z : (Fin n → Fin (p ^ D)) → R.N) (J : Fin n → Fin (p ^ D)),
        w ((z J : P) ^ p ^ D) * w (η (g J)) ≤
          c₀ * w (∑ J', η (g J') * (z J' : P) ^ p ^ D) := by
  obtain ⟨g, hg0, hg⟩ := R.isVirtualCoordinates.exists_boxOrthogonal D hc₀
  refine ⟨g, hg0, fun z J => hg (fun J => (z J : P) ^ p ^ D) _ (fun I => ?_) J⟩
  have hI : ∀ i, boxExp I i < p ^ D := fun i => by
    rw [boxExp_apply]
    exact (I i).isLt
  rw [← R.coe_sum_mul_pow D g z, ← R.coeff_tay_sum_mul_pow D g z hI]
  exact R.valuation_coeff_tay_le _ _

/-- Under the Taylor lower bound, `∑_J η(g_J) z_J^(p^D) = 0` forces every `z_J = 0`. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {β : Type*} [Fintype β] {D : ℕ} {c₀ : ℝ≥0} {g : β → F}
    (hg0 : ∀ J, η (g J) ≠ 0)
    (hg : ∀ (z : β → R.N) (J : β),
      w ((z J : P) ^ p ^ D) * w (η (g J)) ≤ c₀ * w (∑ J', η (g J') * (z J' : P) ^ p ^ D))
    {z : β → R.N} (hz : ∑ J', η (g J') * (z J' : P) ^ p ^ D = 0) (J : β) : z J = 0 := by
  have hq : p ^ D ≠ 0 := pow_ne_zero D (expChar_ne_zero P p)
  have h := hg z J
  rw [hz, map_zero, mul_zero, le_zero_iff, mul_eq_zero, Valuation.zero_iff, Valuation.zero_iff,
    pow_eq_zero_iff hq] at h
  exact Subtype.ext (h.resolve_right (hg0 J))

end TensorTaylorData

end Arc

end Singularity
