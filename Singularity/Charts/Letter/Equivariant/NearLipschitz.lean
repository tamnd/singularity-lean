/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Lipschitz.Action
import Singularity.Charts.Letter.PushClauses

/-!
# Henselian point actions are near-Lipschitz

Let `ℓ` be a Henselian point action on `K` with `e` parameters. If `Q` is near a point `P` over
`k` and `s'` is within distance less than `1` of `s`, both in the closed unit polydisc, then
`ℓ.act Q s'` is near `ℓ.act P s`. No hypothesis on `ℓ` is needed beyond its Henselian clause.

Write `θ < 1` for the larger of the nearness constant of `Q` and the distances `|s'_i - s_i|`.
The action is `θ`-Lipschitz (`HenselianPointAction.isLipschitzWith`), so
`|(ℓ.act Q s') f - (ℓ.act P s) f| ≤ θ |P f|`, and `|P f| = |(ℓ.act P s) f|` because the action
keeps points.

## Main results

* `Singularity.Charts.Letter.HenselianPointAction.isNearLipschitz`: every Henselian point action is
  near-Lipschitz.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter.HenselianPointAction

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- **Henselian point actions are near-Lipschitz.** For every Henselian point action `ℓ`, a point
near a point `P` over `k` and a parameter within distance less than `1` of `s`, both in the closed
unit polydisc, give a value near `ℓ.act P s`. -/
theorem isNearLipschitz (ℓ : HenselianPointAction K e) : IsNearLipschitz ℓ := by
  rintro P Q s s' hP hs hs' ⟨ϑ, hϑ, hPQ⟩ hss
  obtain ⟨θ, hθ, hϑθ, hsθ⟩ : ∃ θ : ℝ≥0, θ < 1 ∧ ϑ ≤ θ ∧ ∀ i, absVal (s' i - s i) ≤ θ :=
    ⟨max ϑ (Finset.univ.sup fun i => absVal (s' i - s i)),
      max_lt hϑ ((Finset.sup_lt_iff (by simp)).2 fun i _ => hss i), le_max_left _ _,
      fun i => le_max_of_le_right (Finset.le_sup (f := fun i => absVal (s' i - s i))
        (Finset.mem_univ i))⟩
  have hQ : ∀ f : K, absVal (Q f - P f) ≤ θ * absVal (P f) := fun f =>
    (hPQ f).trans (mul_le_mul_of_nonneg_right hϑθ zero_le)
  refine ⟨θ, hθ, fun f => ?_⟩
  have h := ℓ.isLipschitzWith θ.2 (by exact_mod_cast hθ) P Q s s' hP hs hs'
    (fun f => by exact_mod_cast hQ f) (fun i => by exact_mod_cast hsθ i) f
  have h' : absVal (ℓ.act Q s' f - ℓ.act P s f) ≤ θ * absVal (P f) := by exact_mod_cast h
  have he : absVal (ℓ.act P s f) = absVal (P f) := (ℓ.isPt_act hP hs f).trans (hP f).symm
  change absVal (ℓ.act Q s' f - ℓ.act P s f) ≤ θ * absVal (ℓ.act P s f)
  rw [he]
  exact h'

end Singularity.Charts.Letter.HenselianPointAction
