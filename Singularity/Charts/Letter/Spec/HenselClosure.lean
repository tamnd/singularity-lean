/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.HenselValue
import Singularity.Charts.Proof.HenselFunFinite
import Singularity.Charts.Proof.HenselFunSeries

/-!
# Hensel values lie in the closure of the evaluation

Part S4 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `f` be a Henselian function of `(A, I)` and `π : A → Ω` an admissible point.
Then `f π` is a limit of values of `π`: it lies in the closure of `π(A)` for `absVal`. So do the
coordinates of every solution of a Hensel system over `π`. For the Hensel values of a transport
base, the point `π` is the evaluation `(P₀, U(P₀, c₀)⁻¹, c₀)` of `𝒪_K[Y, X]`, which factors through
the localization `K[X][1/U]`, so a Hensel value lies in the closure of `K[X][1/U]` evaluated at
`(P₀, c₀)`, the ring on which the transport is defined.

## Main results

* `Singularity.Charts.HenselFun.IsHenselFun.apply_mem_valuedClosureSubring`: the value of a
  Henselian function at an admissible point `π` lies in the closure of `π(A)`.
* `Singularity.Charts.HenselSystem.IsSolution.mem_valuedClosureSubring`: so do the coordinates of a
  solution of a Hensel system over `π`.
* `Singularity.Charts.Letter.toAway`, `Singularity.Charts.Letter.awayEval_comp_toAway`: the ring
  map `𝒪_K[Y, X] → K[X][1/U]` with `Y ↦ 1/U`, through which `evalWithInv` factors.
* `Singularity.Charts.Letter.IsHenselValue.mem_valuedClosureSubring`: a Hensel value at an
  admissible `(P₀, c₀)` lies in the closure of `K[X][1/U]` evaluated at `(P₀, c₀)`.

## The proof

A Henselian function of `(A, I)` read through `C : A → A[X₁, …, X_e]` is Henselian for `I A[X]`,
and with `e = 0` its series (`IsHenselFun.exists_isSeriesSum`) has the single coefficient `f π`,
which is a limit of values of `π`. The closure of `π(A)` is not Hensel closed in general (at a Gauss
point the inverse of a coordinate is not a limit of values of `π`), so
`IsHenselFun.apply_mem_of_isHenselClosed` does not apply.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] {I : Ideal A}

local notation "Ω" => HahnSeries ℝ κ

namespace HenselFun

/-- **Henselian values are limits.** The value of a Henselian function at an admissible point `π`
lies in the closure of `π(A)`. -/
theorem IsHenselFun.apply_mem_valuedClosureSubring {f : (A →+* Ω) → Ω} {a : A}
    (hf : IsHenselFun I f a) {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) :
    f π ∈ Arc.valuedClosureSubring absVal π.range := by
  obtain ⟨c, hc, -, -, hs⟩ :=
    (hf.comp_ringHom (C : A →+* MvPolynomial (Fin 0) A) Ideal.le_comap_map).exists_isSeriesSum hπ
  have hπC : (eval₂Hom π (0 : Fin 0 → Ω)).comp C = π := RingHom.ext fun b => eval₂_C _ _ _
  have h0 : c 0 = f π := by
    have := (hs 0 fun i => i.elim0).coeff_zero_eq
    rwa [hπC] at this
  intro ε hε
  obtain ⟨b, hb⟩ := hc 0 ε hε
  exact ⟨π b, RingHom.mem_range_self π b, h0 ▸ hb⟩

end HenselFun

/-- **Solutions are limits.** The coordinates of a solution of a Hensel system over an admissible
point `π` lie in the closure of `π(A)`. -/
theorem HenselSystem.IsSolution.mem_valuedClosureSubring {p : HenselSystem A I} {π : A →+* Ω}
    (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω} (hy : p.IsSolution π y) (i : Fin p.m) :
    y i ∈ Arc.valuedClosureSubring absVal π.range := by
  classical
  let f : (A →+* Ω) → Ω := fun π' => if h : ∃ y', p.IsSolution π' y' then h.choose i else 0
  have hf : HenselFun.IsHenselFun I f (p.y₀ i) := by
    refine ⟨p, X i, by simp, fun π' hπ' y' hy' => ?_⟩
    have e : ∃ y', p.IsSolution π' y' := ⟨y', hy'⟩
    simp only [f, dite_eq_left e, eval₂_X, IsSolution.unique hπ' e.choose_spec hy']
  have e : ∃ y', p.IsSolution π y' := ⟨y, hy⟩
  have := hf.apply_mem_valuedClosureSubring hπ
  simpa only [f, dite_eq_left e, IsSolution.unique hπ e.choose_spec hy] using this

namespace Letter

variable {k : Type u} [Field k] [Algebra k κ] {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}

/-- The ring map `𝒪_K[Y, X] → K[X][1/U]` that is the inclusion on `𝒪_K[X]` and sends `Y` to
`1/U`. -/
noncomputable def toAway (U : MvPolynomial (Fin n) K) :
    MvPolynomial (Option (Fin n)) (unitBall K) →+* Localization.Away U :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin n) K) (Localization.Away U)).comp
      ((C : K →+* MvPolynomial (Fin n) K).comp (unitBall K).subtype))
    fun o => o.elim (IsLocalization.Away.invSelf U) fun i =>
      algebraMap (MvPolynomial (Fin n) K) (Localization.Away U) (X i)

/-- `evalWithInv` factors through `K[X][1/U]`: it is `awayEval` after `toAway`. -/
theorem awayEval_comp_toAway {U : MvPolynomial (Fin n) K} {U₀ : MvPolynomial (Fin n) (unitBall K)}
    (hU : map (unitBall K).subtype U₀ = U) (Q : K →ₐ[k] Ω) (c : Fin n → Ω)
    (h : evalAt Q c U ≠ 0) : (awayEval U Q c h).comp (toAway U) = evalWithInv U₀ Q c := by
  subst hU
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [toAway, evalWithInv]
  · rintro (_ | i)
    · have h1 := congrArg (awayEval _ Q c h) (IsLocalization.Away.mul_invSelf
        (S := Localization.Away (map (unitBall K).subtype U₀)) (map (unitBall K).subtype U₀))
      rw [map_mul, map_one, awayEval_algebraMap] at h1
      simp only [toAway, evalWithInv, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom,
        eval₂_X, Option.elim_none]
      rw [eq_inv_of_mul_eq_one_right h1, evalAt_apply, eval₂_map]
    · simp [toAway, evalWithInv]

/-- **Hensel values lie in the closure.** A Hensel value at an admissible `(P₀, c₀)` lies in the
closure of `K[X][1/U]` evaluated at `(P₀, c₀)`. -/
theorem IsHenselValue.mem_valuedClosureSubring {U : MvPolynomial (Fin n) K}
    {U₀ : MvPolynomial (Fin n) (unitBall K)} (hU : map (unitBall K).subtype U₀ = U)
    {P₀ : K →ₐ[k] Ω} {c₀ : Fin n → Ω} (h : IsAdmissibleAt U P₀ c₀) {x : Ω}
    (hx : IsHenselValue U₀ P₀ c₀ x) :
    x ∈ Arc.valuedClosureSubring absVal (awayEval U P₀ c₀ h.ne_zero).range := by
  subst hU
  obtain ⟨g, a, hg, rfl⟩ := hx
  have hm : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ ((evalWithInv U₀ P₀ c₀).range : Set Ω),
      absVal (g (evalWithInv U₀ P₀ c₀) - y) < ε :=
    hg.apply_mem_valuedClosureSubring (isAdmissiblePoint_evalWithInv h)
  intro ε hε
  obtain ⟨_, ⟨b, rfl⟩, hxy⟩ := hm ε hε
  refine ⟨_, RingHom.mem_range_self _ (toAway (map (unitBall K).subtype U₀) b), ?_⟩
  rwa [← RingHom.comp_apply, awayEval_comp_toAway rfl]

/-! ### Tests -/

/-- Test: `toAway` sends `Y` to an inverse of `U`. -/
example (U : MvPolynomial (Fin n) K) :
    algebraMap _ (Localization.Away U) U * toAway U (X none) = 1 := by
  simp [toAway]

/-- Test: a point evaluation `π ↦ π a` is a Hensel value, so it lies in the closure. -/
example {U₀ : MvPolynomial (Fin n) (unitBall K)} {P₀ : K →ₐ[k] Ω} {c₀ : Fin n → Ω}
    (h : IsAdmissibleAt (map (unitBall K).subtype U₀) P₀ c₀)
    (a : MvPolynomial (Option (Fin n)) (unitBall K)) :
    evalWithInv U₀ P₀ c₀ a ∈
      Arc.valuedClosureSubring absVal
        (awayEval (map (unitBall K).subtype U₀) P₀ c₀ h.ne_zero).range :=
  IsHenselValue.mem_valuedClosureSubring (U₀ := U₀) rfl h (isHenselValue_evalWithInv U₀ P₀ c₀ a)

end Letter

end Singularity.Charts
