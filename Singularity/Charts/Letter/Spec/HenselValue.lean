/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Proof.HenselExtend
import Singularity.Charts.Proof.HenselFunRing

/-!
# The admissible subring of Hensel values

Part S1 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Fix a polynomial `U` over the integers `𝒪_K` of `K`, a point `P₀` and parameters
`c₀`. The Hensel values at `(P₀, c₀)` (`Charts.Letter.IsHenselValue`) form a subring of
`Ω = κ((t^ℝ))`, the admissible subring. It contains `P₀(𝒪_K)`, the parameters and
`U(P₀, c₀)⁻¹`, and, when `(P₀, c₀)` is admissible for `U`, it lies in the closed unit ball.

## Main results

* `Charts.Letter.admissibleSubring`: the subring of Hensel values, by the ring operations on
  Henselian functions (`Charts.HenselFun.IsHenselFun.add`, `mul`, `neg`).
* `Charts.Letter.evalWithInv_mem_admissibleSubring`, `Charts.Letter.apply_mem_admissibleSubring`,
  `Charts.Letter.param_mem_admissibleSubring`, `Charts.Letter.inv_eval_mem_admissibleSubring`.
* `Charts.Letter.isAdmissiblePoint_evalWithInv`: at an admissible `(P₀, c₀)` the point
  `(P₀, U(P₀, c₀)⁻¹, c₀)` is admissible for the small constants and `Y U - 1`.
* `Charts.Letter.absVal_le_one_of_mem_admissibleSubring`.

Polynomials over `𝒪_K` evaluated at elements of the subring stay in it by
`MvPolynomial.eval₂_mem`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}
  (U : MvPolynomial (Fin n) (unitBall K)) (P₀ : K →ₐ[k] HahnSeries ℝ κ)
  (c₀ : Fin n → HahnSeries ℝ κ)

/-- **The admissible subring**: the Hensel values at `(P₀, c₀)`. -/
def admissibleSubring : Subring Ω where
  carrier := {x | IsHenselValue U P₀ c₀ x}
  mul_mem' := by
    rintro _ _ ⟨g, a, hg, rfl⟩ ⟨h, b, hh, rfl⟩
    exact ⟨_, _, HenselFun.IsHenselFun.mul hg hh, rfl⟩
  one_mem' := by simpa using isHenselValue_evalWithInv U P₀ c₀ 1
  add_mem' := by
    rintro _ _ ⟨g, a, hg, rfl⟩ ⟨h, b, hh, rfl⟩
    exact ⟨_, _, HenselFun.IsHenselFun.add hg hh, rfl⟩
  zero_mem' := by simpa using isHenselValue_evalWithInv U P₀ c₀ 0
  neg_mem' := by
    rintro _ ⟨g, a, hg, rfl⟩
    exact ⟨_, _, HenselFun.IsHenselFun.neg hg, rfl⟩

variable {U P₀ c₀} in
@[simp]
theorem mem_admissibleSubring {x : Ω} :
    x ∈ admissibleSubring U P₀ c₀ ↔ IsHenselValue U P₀ c₀ x :=
  Iff.rfl

/-- Every value at `(P₀, U(P₀, c₀)⁻¹, c₀)` of a polynomial over `𝒪_K` is admissible. -/
theorem evalWithInv_mem_admissibleSubring (a : MvPolynomial (Option (Fin n)) (unitBall K)) :
    evalWithInv U P₀ c₀ a ∈ admissibleSubring U P₀ c₀ :=
  isHenselValue_evalWithInv U P₀ c₀ a

/-- The values of `P₀` on `𝒪_K` are admissible. -/
theorem apply_mem_admissibleSubring (r : unitBall K) :
    P₀ (r : K) ∈ admissibleSubring U P₀ c₀ := by
  simpa [evalWithInv] using evalWithInv_mem_admissibleSubring U P₀ c₀ (C r)

/-- The parameters are admissible. -/
theorem param_mem_admissibleSubring (i : Fin n) : c₀ i ∈ admissibleSubring U P₀ c₀ := by
  simpa [evalWithInv] using evalWithInv_mem_admissibleSubring U P₀ c₀ (X (some i))

/-- The inverse `U(P₀, c₀)⁻¹` is admissible. -/
theorem inv_eval_mem_admissibleSubring :
    (eval₂ ((P₀ : K →+* Ω).comp (unitBall K).subtype) c₀ U)⁻¹ ∈ admissibleSubring U P₀ c₀ := by
  simpa [evalWithInv] using evalWithInv_mem_admissibleSubring U P₀ c₀ (X none)

variable {U P₀ c₀}

/-- At an admissible `(P₀, c₀)`, the point `(P₀, U(P₀, c₀)⁻¹, c₀)` of `𝒪_K[Y, X]` is admissible
for the small constants and `Y U - 1`: it is bounded by `1`, the small constants go to small
values, and `Y U - 1` goes to `0`. -/
theorem isAdmissiblePoint_evalWithInv (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀) :
    IsAdmissiblePoint (smallInvIdeal U) (evalWithInv U P₀ c₀) := by
  have hU : eval₂ ((P₀ : K →+* Ω).comp (unitBall K).subtype) c₀ U =
      evalAt P₀ c₀ (map (unitBall K).subtype U) := by
    rw [evalAt_apply, eval₂_map]
  have hP1 : ∀ r : unitBall K, absVal (((P₀ : K →+* Ω).comp (unitBall K).subtype) r) ≤ 1 :=
    fun r => (hA.isPt r).trans_le r.2
  have hy : ∀ o : Option (Fin n),
      absVal (o.elim (eval₂ ((P₀ : K →+* Ω).comp (unitBall K).subtype) c₀ U)⁻¹ c₀) ≤ 1
    | none => le_of_eq (by rw [Option.elim_none, map_inv₀, hU, hA.abs_eval, inv_one])
    | some i => hA.abs_le i
  have h1 : ∀ a, absVal (evalWithInv U P₀ c₀ a) ≤ 1 := fun a =>
    absVal_eval₂_le_one (φ := (P₀ : K →+* Ω).comp (unitBall K).subtype) hP1 hy a
  refine ⟨h1, fun a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · simp only [evalWithInv, coe_eval₂Hom, eval₂_C, RingHom.comp_apply]
      exact (hA.isPt r).trans_lt hr
    · rw [Set.mem_singleton_iff.1 hx,
        evalWithInv_X_none_mul_sub_one U P₀ c₀ (by rw [hU]; exact hA.ne_zero), map_zero]
      exact zero_lt_one
  | zero => rw [map_zero, map_zero]; exact zero_lt_one
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (h1 a)) hx

/-- At an admissible `(P₀, c₀)`, the admissible subring lies in the closed unit ball. -/
theorem absVal_le_one_of_mem_admissibleSubring
    (hA : IsAdmissibleAt (map (unitBall K).subtype U) P₀ c₀) {x : Ω}
    (hx : x ∈ admissibleSubring U P₀ c₀) : absVal x ≤ 1 := by
  obtain ⟨g, a, hg, rfl⟩ := hx
  exact (HenselFun.IsHenselFun.absVal_sub_lt_and_le_one hg
    (isAdmissiblePoint_evalWithInv hA)).2

end Singularity.Charts.Letter
