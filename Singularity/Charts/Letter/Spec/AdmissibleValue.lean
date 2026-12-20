/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.HenselValue
import Singularity.Charts.Proof.HenselFunFinite

/-!
# The admissible values

Fix a point `P₀` and parameters `c₀ = (c₀₀, ..., c₀ₘ)` with `|c₀| ≤ 1`. An element of `Ω` is an
**admissible value** if it is a Hensel value at `(P₀, c₀)` for some polynomial `U₀` over `𝒪_K` in
the first `m` variables at which `(P₀, c₀)` is admissible. The admissible values form a subring
of the closed unit ball: two denominators are replaced by their product. The subring contains
`P₀(𝒪_K)` and the parameters.

## Main results

* `Charts.Letter.IsHenselValue.mul_right`: a Hensel value at `U` is one at `U V` when
  `V(P₀, c₀) ≠ 0`.
* `Charts.Letter.admissibleValueSubring`: the subring of admissible values.
* `Charts.Letter.exists_common_denominator`: finitely many admissible values have a common
  denominator.
* `Charts.Letter.apply_mem_admissibleValueSubring`,
  `Charts.Letter.param_mem_admissibleValueSubring`,
  `Charts.Letter.absVal_le_one_of_mem_admissibleValueSubring`.

This is part of block B3.4b (the Henselian specialization of a letter) in the proof of
Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {m N : ℕ}

/-- A Hensel value at `U` is a Hensel value at `U V` when `V(P₀, c₀) ≠ 0`: the substitution
`Y ↦ Y V` maps `Y U - 1` to `Y (U V) - 1`, and the point `(P₀, (U V)(P₀, c₀)⁻¹, c₀)` read through
it is `(P₀, U(P₀, c₀)⁻¹, c₀)`. -/
theorem IsHenselValue.mul_right {U V : MvPolynomial (Fin N) (unitBall K)}
    {P₀ : K →ₐ[k] HahnSeries ℝ κ} {c₀ : Fin N → HahnSeries ℝ κ}
    (hV : evalAt P₀ c₀ (map (unitBall K).subtype V) ≠ 0) {x : Ω}
    (hx : IsHenselValue U P₀ c₀ x) : IsHenselValue (U * V) P₀ c₀ x := by
  obtain ⟨g, a, hg, rfl⟩ := hx
  obtain ⟨φ, hφN, hφS, hφC⟩ : ∃ φ : MvPolynomial (Option (Fin N)) (unitBall K) →+*
      MvPolynomial (Option (Fin N)) (unitBall K), φ (X none) = X none * rename some V ∧
        (∀ i, φ (X (some i)) = X (some i)) ∧ ∀ r, φ (C r) = C r :=
    ⟨(bind₁ fun o : Option (Fin N) =>
      o.elim (X none * rename some V) fun i => X (some i)).toRingHom, by simp, by simp, by simp⟩
  have hr : ∀ W : MvPolynomial (Fin N) (unitBall K), φ (rename some W) = rename some W := by
    have e : φ.comp (rename some : MvPolynomial (Fin N) (unitBall K) →ₐ[unitBall K] _).toRingHom =
        (rename some).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => by simp [hφC]) (fun i => by simp [hφS])
    exact fun W => congrArg (fun f => f W) e
  have hle : smallInvIdeal U ≤ (smallInvIdeal (U * V)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro p (⟨r, hr', rfl⟩ | hp)
    · change φ (C r) ∈ smallInvIdeal (U * V)
      rw [hφC]
      exact C_mem_smallInvIdeal hr'
    · rw [Set.mem_singleton_iff.1 hp]
      change φ (X none * rename some U - 1) ∈ smallInvIdeal (U * V)
      have e : φ (X none * rename some U - 1) = X none * rename some V * rename some U - 1 := by
        rw [map_sub, map_mul, map_one, hr U, hφN]
      rw [e, show X none * rename some V * rename some U - 1 =
        X none * rename some (U * V) - 1 by rw [map_mul]; ring]
      exact X_none_mul_sub_one_mem_smallInvIdeal _
  have hv : eval₂ ((P₀ : K →+* Ω).comp (unitBall K).subtype) c₀ V ≠ 0 := by
    rwa [evalAt_apply, eval₂_map] at hV
  have hev : (evalWithInv (U * V) P₀ c₀).comp φ = evalWithInv U P₀ c₀ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · rw [RingHom.comp_apply, hφC]
      simp only [evalWithInv, coe_eval₂Hom, eval₂_C]
    · cases o with
      | none =>
        rw [RingHom.comp_apply, hφN, map_mul]
        simp only [evalWithInv, coe_eval₂Hom, eval₂_X, eval₂_rename, eval₂_mul, Option.elim_none,
          Function.comp_def, Option.elim_some]
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hv, mul_one]
      | some i =>
        rw [RingHom.comp_apply, hφS]
        simp only [evalWithInv, coe_eval₂Hom, eval₂_X, Option.elim_some]
  refine ⟨fun π => g (π.comp φ), φ a, hg.comp_ringHom φ hle, ?_⟩
  change g (evalWithInv U P₀ c₀) = g ((evalWithInv (U * V) P₀ c₀).comp φ)
  rw [hev]

section Denominators

variable {P₀ : K →ₐ[k] HahnSeries ℝ κ} {c₀ : Fin (m + 1) → HahnSeries ℝ κ}

private theorem isAdmissibleAt_rename_one (hP : IsPt P₀) (hc : ∀ i, absVal (c₀ i) ≤ 1) :
    IsAdmissibleAt (map (unitBall K).subtype
      (rename Fin.castSucc (1 : MvPolynomial (Fin m) (unitBall K)))) P₀ c₀ :=
  ⟨hP, hc, by simp⟩

private theorem isAdmissibleAt_rename_mul {U₁ U₂ : MvPolynomial (Fin m) (unitBall K)}
    (h₁ : IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₁)) P₀ c₀)
    (h₂ : IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₂)) P₀ c₀) :
    IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc (U₁ * U₂))) P₀ c₀ :=
  ⟨h₁.isPt, h₁.abs_le, by rw [map_mul, map_mul, map_mul, map_mul, h₁.abs_eval, h₂.abs_eval,
    one_mul]⟩

private theorem isHenselValue_rename_mul_right {U₁ U₂ : MvPolynomial (Fin m) (unitBall K)}
    (h₂ : IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₂)) P₀ c₀) {x : Ω}
    (hx : IsHenselValue (rename Fin.castSucc U₁) P₀ c₀ x) :
    IsHenselValue (rename Fin.castSucc (U₁ * U₂)) P₀ c₀ x := by
  rw [map_mul]
  exact hx.mul_right h₂.ne_zero

private theorem isHenselValue_rename_mul_left {U₁ U₂ : MvPolynomial (Fin m) (unitBall K)}
    (h₁ : IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₁)) P₀ c₀) {x : Ω}
    (hx : IsHenselValue (rename Fin.castSucc U₂) P₀ c₀ x) :
    IsHenselValue (rename Fin.castSucc (U₁ * U₂)) P₀ c₀ x := by
  rw [map_mul, mul_comm]
  exact hx.mul_right h₁.ne_zero

end Denominators

variable (P₀ : K →ₐ[k] HahnSeries ℝ κ) (c₀ : Fin (m + 1) → HahnSeries ℝ κ)

/-- **The admissible values**: the Hensel values at `(P₀, c₀)` for some polynomial `U₀` over
`𝒪_K` in the first `m` variables at which `(P₀, c₀)` is admissible. -/
noncomputable def admissibleValueSubring (hP : IsPt P₀) (hc : ∀ i, absVal (c₀ i) ≤ 1) :
    Subring Ω where
  carrier := {x | ∃ U₀ : MvPolynomial (Fin m) (unitBall K),
    IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₀)) P₀ c₀ ∧
      IsHenselValue (rename Fin.castSucc U₀) P₀ c₀ x}
  mul_mem' := by
    rintro x y ⟨U₁, h₁, hx⟩ ⟨U₂, h₂, hy⟩
    exact ⟨U₁ * U₂, isAdmissibleAt_rename_mul h₁ h₂,
      (admissibleSubring (rename Fin.castSucc (U₁ * U₂)) P₀ c₀).mul_mem
      (isHenselValue_rename_mul_right h₂ hx) (isHenselValue_rename_mul_left h₁ hy)⟩
  one_mem' := ⟨1, isAdmissibleAt_rename_one hP hc,
    (admissibleSubring (rename Fin.castSucc (1 : MvPolynomial (Fin m) (unitBall K))) P₀ c₀).one_mem⟩
  add_mem' := by
    rintro x y ⟨U₁, h₁, hx⟩ ⟨U₂, h₂, hy⟩
    exact ⟨U₁ * U₂, isAdmissibleAt_rename_mul h₁ h₂,
      (admissibleSubring (rename Fin.castSucc (U₁ * U₂)) P₀ c₀).add_mem
      (isHenselValue_rename_mul_right h₂ hx) (isHenselValue_rename_mul_left h₁ hy)⟩
  zero_mem' := ⟨1, isAdmissibleAt_rename_one hP hc,
    (admissibleSubring (rename Fin.castSucc (1 : MvPolynomial (Fin m) (unitBall K))) P₀
      c₀).zero_mem⟩
  neg_mem' := by
    rintro x ⟨U₀, h, hx⟩
    exact ⟨U₀, h, (admissibleSubring (rename Fin.castSucc U₀) P₀ c₀).neg_mem hx⟩

variable {P₀ c₀}

theorem mem_admissibleValueSubring {hP : IsPt P₀} {hc : ∀ i, absVal (c₀ i) ≤ 1} {x : Ω} :
    x ∈ admissibleValueSubring P₀ c₀ hP hc ↔ ∃ U₀ : MvPolynomial (Fin m) (unitBall K),
      IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₀)) P₀ c₀ ∧
        IsHenselValue (rename Fin.castSucc U₀) P₀ c₀ x :=
  Iff.rfl

/-- The admissible subring at an admissible denominator lies in the admissible values. -/
theorem admissibleSubring_le_admissibleValueSubring (hP : IsPt P₀)
    (hc : ∀ i, absVal (c₀ i) ≤ 1) {U₀ : MvPolynomial (Fin m) (unitBall K)}
    (h : IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₀)) P₀ c₀) :
    admissibleSubring (rename Fin.castSucc U₀) P₀ c₀ ≤ admissibleValueSubring P₀ c₀ hP hc :=
  fun _ hx => ⟨U₀, h, hx⟩

/-- **A common denominator** of finitely many admissible values: the product of their
denominators. -/
theorem exists_common_denominator (hP : IsPt P₀) (hc : ∀ i, absVal (c₀ i) ≤ 1) (s : Finset Ω)
    (hs : ∀ x ∈ s, x ∈ admissibleValueSubring P₀ c₀ hP hc) :
    ∃ U₀ : MvPolynomial (Fin m) (unitBall K),
      IsAdmissibleAt (map (unitBall K).subtype (rename Fin.castSucc U₀)) P₀ c₀ ∧
        ∀ x ∈ s, IsHenselValue (rename Fin.castSucc U₀) P₀ c₀ x := by
  classical
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact ⟨1, isAdmissibleAt_rename_one hP hc, by simp⟩
  · intro a s _ ih hs
    obtain ⟨U₁, h₁, hU₁⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨U₂, h₂, ha⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨U₁ * U₂, isAdmissibleAt_rename_mul h₁ h₂, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact isHenselValue_rename_mul_left h₁ ha
    · exact isHenselValue_rename_mul_right h₂ (hU₁ x hx)

/-- The values of `P₀` on `𝒪_K` are admissible values. -/
theorem apply_mem_admissibleValueSubring (hP : IsPt P₀) (hc : ∀ i, absVal (c₀ i) ≤ 1) (f : K)
    (hf : absVal (f : Ω) ≤ 1) : P₀ f ∈ admissibleValueSubring P₀ c₀ hP hc :=
  ⟨1, isAdmissibleAt_rename_one hP hc,
    apply_mem_admissibleSubring (rename Fin.castSucc (1 : MvPolynomial (Fin m) (unitBall K))) P₀ c₀
      ⟨f, hf⟩⟩

/-- The parameters are admissible values. -/
theorem param_mem_admissibleValueSubring (hP : IsPt P₀) (hc : ∀ i, absVal (c₀ i) ≤ 1)
    (i : Fin (m + 1)) : c₀ i ∈ admissibleValueSubring P₀ c₀ hP hc :=
  ⟨1, isAdmissibleAt_rename_one hP hc,
    param_mem_admissibleSubring (rename Fin.castSucc (1 : MvPolynomial (Fin m) (unitBall K))) P₀
      c₀ i⟩

/-- The admissible values lie in the closed unit ball. -/
theorem absVal_le_one_of_mem_admissibleValueSubring {hP : IsPt P₀}
    {hc : ∀ i, absVal (c₀ i) ≤ 1} {x : Ω} (hx : x ∈ admissibleValueSubring P₀ c₀ hP hc) :
    absVal x ≤ 1 := by
  obtain ⟨_, h, hx⟩ := hx
  exact absVal_le_one_of_mem_admissibleSubring h hx

end Singularity.Charts.Letter
