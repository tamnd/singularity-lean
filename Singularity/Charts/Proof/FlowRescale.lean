/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaBallMove

/-!
# Rescaling flow translates

A flow translate `π'` of `π` along `α`, rescaled by `v`, at the parameter `c`, is a ring hom with
`π'(f) = Σ_e π(v^e coeff_e α(f)) c^e` (`Charts.IsFlowTranslate`). For `w ∈ S` the terms at the
scale `v w` and the parameter `c` are the terms at the scale `v` and the parameter `π(w) c`, since
`π((v w)^e coeff_e α(f)) c^e = π(v^e coeff_e α(f)) (π(w) c)^e`. So a translate can be moved
between the radius scale and the unit scale. This is item E1-Da (rescale and transfer) of
Statement C: a parameter `c` with `|c| < |π(w)|` becomes the unit parameter `c / π(w)` at the
scale `v w`.

For example, take `L = k(t)`, the Taylor shift `α(f) = f(t + X)`, `v = 1`, `w = t` and `π` the
inclusion. The translate at the scale `t` and the parameter `c'` sends `f` to `f(t (1 + c'))`,
which is the translate at the scale `1` and the parameter `t c'`.

## Main results

* `Charts.IsFlowTranslate.of_mul_scale`: a translate at the scale `v w` and the parameter `c` is a
  translate at the scale `v` and the parameter `π(w) c`, with no integrality hypothesis.
* `Charts.IsFlowTranslate.rescale_iff`: the converse, and so an equivalence, when the scaled
  coefficients at the scale `v` lie in `S`.
* `Charts.hint_mul_scale`, `Charts.hint_z_mul_scale`: integral scaled coefficients stay integral
  at the scale `v w`.
* `Charts.IsFlowTranslate.of_unit_scale`: for `|c| < |π(w)|`, a translate at the scale `v w` and
  the unit parameter `c / π(w)` is a translate at the scale `v` and the parameter `c`, with
  `π(w) (c / π(w)) = c` (`Charts.mul_div_of_absVal_lt`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L : IntermediateField k (HahnSeries ℝ κ)} {α : L → PowerSeries L}
  {S : Subring (HahnSeries ℝ κ)} {v w c : HahnSeries ℝ κ} {Z : Set (HahnSeries ℝ κ)}
  {π π' : S →+* HahnSeries ℝ κ}

/-! ## Integrality at the rescaled scale -/

/-- A scaled coefficient in `S` stays in `S` at the scale `v w`, for `w ∈ S`. -/
theorem scaledCoeff_mul_mem {e : ℕ} {f : Ω} (h : v ^ e * seriesCoeff L α e f ∈ S) (hw : w ∈ S) :
    (v * w) ^ e * seriesCoeff L α e f ∈ S := by
  rw [mul_pow, mul_right_comm]
  exact S.mul_mem h (S.pow_mem hw e)

/-- A scaled coefficient of a coordinate divided by the coordinate stays in `S` at the scale
`v w`, for `w ∈ S`. -/
theorem scaledCoeff_div_mul_mem {e : ℕ} {f g : Ω} (h : v ^ e * seriesCoeff L α e f / g ∈ S)
    (hw : w ∈ S) : (v * w) ^ e * seriesCoeff L α e f / g ∈ S := by
  have he : (v * w) ^ e * seriesCoeff L α e f / g = v ^ e * seriesCoeff L α e f / g * w ^ e := by
    rw [mul_pow]
    ring
  rw [he]
  exact S.mul_mem h (S.pow_mem hw e)

/-- The integrality hypothesis of `Charts.IsFlowTranslate.isBallPoint` at the scale `v w`. -/
theorem hint_mul_scale (hint : ∀ f ∈ S, ∀ e, v ^ e * seriesCoeff L α e f ∈ S) (hw : w ∈ S) :
    ∀ f ∈ S, ∀ e, (v * w) ^ e * seriesCoeff L α e f ∈ S :=
  fun f hf e => scaledCoeff_mul_mem (hint f hf e) hw

/-- The coordinate integrality hypothesis of `Charts.IsFlowTranslate.isBallPoint` at the scale
`v w`. -/
theorem hint_z_mul_scale {r : ℕ} {z : Fin r → Ω}
    (hint_z : ∀ i, z i ∈ S → ∀ e, v ^ e * seriesCoeff L α e (z i) / z i ∈ S) (hw : w ∈ S) :
    ∀ i, z i ∈ S → ∀ e, (v * w) ^ e * seriesCoeff L α e (z i) / z i ∈ S :=
  fun i hi e => scaledCoeff_div_mul_mem (hint_z i hi e) hw

/-- A parameter below `|b|` divided by `b` lies in the open unit ball. -/
theorem absVal_div_lt_one {b : Ω} (hc : absVal c < absVal b) : absVal (c / b) < 1 := by
  rw [map_div₀]
  exact (div_lt_one (zero_le.trans_lt hc)).2 hc

/-- The unit parameter `c / b` recovers `c` as `b (c / b) = c`, for `|c| < |b|`. -/
theorem mul_div_of_absVal_lt {b : Ω} (hc : absVal c < absVal b) : b * (c / b) = c := by
  have hne : b ≠ 0 := (Valuation.ne_zero_iff _).1 (zero_le.trans_lt hc).ne'
  field_simp

/-! ## Moving between scales -/

namespace IsFlowTranslate

/-- **Rescaling a translate.** A flow translate at the scale `v w` and the parameter `c` is a flow
translate at the scale `v` and the parameter `π(w) c`, for `w ∈ S`: the scaled coefficients at
the scale `v w` are those at the scale `v` times `w^e`. -/
theorem of_mul_scale (ht : IsFlowTranslate L α S (v * w) c Z π π') (hw : w ∈ S) :
    IsFlowTranslate L α S v (π ⟨w, hw⟩ * c) Z π π' := by
  refine ⟨ht.1, fun f hf co hco => ?_⟩
  obtain ⟨h, hsum⟩ := ht.2 f hf (fun e => co e * ⟨w, hw⟩ ^ e) fun e => by
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, hco]
    ring
  have hfun : (fun e => π (co e * ⟨w, hw⟩ ^ e) * c ^ e) =
      fun e => π (co e) * (π ⟨w, hw⟩ * c) ^ e := by
    funext e
    rw [map_mul, map_pow]
    ring
  have h' : IsSmall (fun e => π (co e) * (π ⟨w, hw⟩ * c) ^ e) :=
    h.mono fun e => (congrArg absVal (congrFun hfun e)).ge
  exact ⟨h', hsum.trans (h'.hsum_congr (s := h.family) fun e =>
    (IsSmall.family_apply h e).trans (congrFun hfun e))⟩

/-- **Rescaling back.** A flow translate at the scale `v` and the parameter `π(w) c` is a flow
translate at the scale `v w` and the parameter `c`, when the scaled coefficients at the scale `v`
of the elements of `S ∩ L` lie in `S`. -/
theorem mul_scale {hw : w ∈ S} (ht : IsFlowTranslate L α S v (π ⟨w, hw⟩ * c) Z π π')
    (hint : ∀ f ∈ S, f ∈ L → ∀ e, v ^ e * seriesCoeff L α e f ∈ S) :
    IsFlowTranslate L α S (v * w) c Z π π' := by
  refine ⟨ht.1, fun f hf co hco => ?_⟩
  obtain ⟨h, hsum⟩ := ht.2 f hf (fun e => ⟨_, hint f f.2 hf e⟩) fun e => rfl
  have hco' : ∀ e, co e = ⟨_, hint f f.2 hf e⟩ * ⟨w, hw⟩ ^ e := fun e => Subtype.ext (by
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, hco]
    ring)
  have hfun : (fun e => π ⟨_, hint f f.2 hf e⟩ * (π ⟨w, hw⟩ * c) ^ e) =
      fun e => π (co e) * c ^ e := by
    funext e
    rw [hco', map_mul, map_pow]
    ring
  have h' : IsSmall (fun e => π (co e) * c ^ e) :=
    h.mono fun e => (congrArg absVal (congrFun hfun e)).ge
  exact ⟨h', hsum.trans (h'.hsum_congr (s := h.family) fun e =>
    (IsSmall.family_apply h e).trans (congrFun hfun e))⟩

/-- A flow translate at the scale `v` and the parameter `π(w) c` is the same as a flow translate at
the scale `v w` and the parameter `c`, when the scaled coefficients at the scale `v` lie in `S`. -/
theorem rescale_iff (hw : w ∈ S)
    (hint : ∀ f ∈ S, f ∈ L → ∀ e, v ^ e * seriesCoeff L α e f ∈ S) :
    IsFlowTranslate L α S v (π ⟨w, hw⟩ * c) Z π π' ↔ IsFlowTranslate L α S (v * w) c Z π π' :=
  ⟨fun ht => ht.mul_scale hint, fun ht => ht.of_mul_scale hw⟩

/-- **The radius step.** For `|c| < |π(w)|`, a flow translate at the scale `v w` and the unit
parameter `c / π(w)`, which has `|c / π(w)| < 1`, is a flow translate at the scale `v` and the
parameter `c`. -/
theorem of_unit_scale (hw : w ∈ S) (hc : absVal c < absVal (π ⟨w, hw⟩))
    (ht : IsFlowTranslate L α S (v * w) (c / π ⟨w, hw⟩) Z π π') :
    IsFlowTranslate L α S v c Z π π' := by
  have h := ht.of_mul_scale hw
  rwa [mul_div_of_absVal_lt hc] at h

end IsFlowTranslate

end

end Singularity.Charts
