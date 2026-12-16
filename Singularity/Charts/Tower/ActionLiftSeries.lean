/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ActionLift
import Singularity.Charts.Proof.HenselFunSeries
import Singularity.Charts.Proof.SeriesIdentity

/-!
# Action lifts are power series

A lift `T` of a Henselian point action `ℓ` from `C` to `C'` along `ν` is, at the inclusion of
`K`, a power series in the parameters: `σ ↦ T (K on chartSub K C', X ↦ σ) f` is `Σ_n c_n σ^n` on the
closed unit polydisc, with coefficients in the closure of `K`, of absolute value at most `1`,
tending to `0`, and with constant term `ℓ.act K.val 0 f`. Two lifts of the same action agree at
the inclusion wherever both scaled points lie in the polydisc.

## Main statements

* `Charts.HenselFun.IsHenselFun.exists_isSeriesSum_mul`: the scaled series of a Henselian function
  over the inclusion of a subring of the closed unit ball.
* `Charts.Tower.IsActionLift.exists_isSeriesSum`: the series of an action lift.
* `Charts.Tower.IsActionLift.exists_isSeriesSum_mul`: the series at `X ↦ ν s`.
* `Charts.Tower.IsActionLift.transport_eq`: two lifts of the same action agree at the inclusion.

## The proofs

The clause `hens` makes `π ↦ T π f` Henselian for the small constants, and the inclusion is
admissible for them, so `IsHenselFun.exists_isSeriesSum` applies; the clause `act` at `s = 0`
gives the constant term. For two lifts, `act` makes the scaled series agree on the polydisc, so
`coeff_mul_pow_eq_of_eqOn_polydisc` (a Gauss tuple of radius `1` over `K`) identifies their
rescaled coefficients, and the sums at `s` agree.

## The choices

The bound `|r| ≤ 1` on the chart subring is a hypothesis: `IsActionLift` has no regularity
clause for `C'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace HenselFun

/-- **The scaled series of a Henselian function.** Let `R` be a subring of `L` in the closed unit
ball and `F` Henselian for the small constants of `R[X₁, …, X_e]`. For `ν ∈ R` there are
coefficients `b_n`, limits of elements of `R`, with `F` at the inclusion and `X ↦ ν s` equal to
`Σ_n b_n s^n` wherever `|ν s_i| ≤ 1`. -/
theorem IsHenselFun.exists_isSeriesSum_mul {L : IntermediateField k (HahnSeries ℝ κ)}
    {R : Subring L} (hR : ∀ r : R, absVal ((r : L) : HahnSeries ℝ κ) ≤ 1) {e : ℕ}
    {F : (MvPolynomial (Fin e) R →+* HahnSeries ℝ κ) → HahnSeries ℝ κ}
    {b₀ : MvPolynomial (Fin e) R} (hF : IsHenselFun (ballCIdeal R e) F b₀) (ν : R) :
    ∃ b : (Fin e → ℕ) → HahnSeries ℝ κ,
      (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ r : R, absVal (b n - ((r : L) : HahnSeries ℝ κ)) < ε) ∧
      ∀ s : Fin e → HahnSeries ℝ κ, (∀ i, absVal (((ν : L) : HahnSeries ℝ κ) * s i) ≤ 1) →
        IsSeriesSum b s
          (F (evalPt ((algebraMap L (HahnSeries ℝ κ)).comp R.subtype)
            fun i => ((ν : L) : HahnSeries ℝ κ) * s i)) := by
  rw [ballCIdeal_eq_map] at hF
  obtain ⟨c, hc, -, -, hsum⟩ := hF.exists_isSeriesSum
    (IsIsometricPt.isAdmissiblePoint_smallIdeal hR (isIsometricPt_inclusion R))
  refine ⟨fun n => c n * ((ν : L) : HahnSeries ℝ κ) ^ (∑ i, n i), fun n ε hε => ?_,
    fun s hs => (isSeriesSum_mul_iff _ s _).1 (hsum _ hs)⟩
  obtain ⟨a, ha⟩ := hc n ε hε
  refine ⟨a * ν ^ (∑ i, n i), ?_⟩
  change absVal (c n * ((algebraMap L (HahnSeries ℝ κ)).comp R.subtype ν) ^ (∑ i, n i) -
    (algebraMap L (HahnSeries ℝ κ)).comp R.subtype (a * ν ^ (∑ i, n i))) < ε
  rw [map_mul, map_pow, ← sub_mul, map_mul, map_pow]
  exact (mul_le_of_le_one_right' (pow_le_one' (hR ν) _)).trans_lt ha

end HenselFun

namespace Tower.IsActionLift

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {ℓ : Letter.HenselianPointAction K e}

/-- **The series of an action lift.** At the inclusion of `K`,
`σ ↦ T (K on chartSub K C', X ↦ σ) f` is a series on the closed unit polydisc whose coefficients
are limits of elements of `chartSub K C'`, lie in the closure of `K`, have absolute value at most
`1` and tend to `0`, and whose constant term is `ℓ.act K.val 0 f`. -/
theorem exists_isSeriesSum {C C' : Chart k κ} {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h : IsActionLift K ℓ C C' ν T)
    (hR : ∀ r : chartSub K C', absVal ((r : K) : HahnSeries ℝ κ) ≤ 1) (f : chartSub K C) :
    ∃ c : (Fin e → ℕ) → HahnSeries ℝ κ,
      c 0 = ℓ.act K.val 0 (f : K) ∧
      (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ a : chartSub K C',
        absVal (c n - ((a : K) : HahnSeries ℝ κ)) < ε) ∧
      (∀ n, c n ∈ limitClosure K) ∧ (∀ n, absVal (c n) ≤ 1) ∧ IsNullFamily c ∧
      ∀ σ : Fin e → HahnSeries ℝ κ, (∀ i, absVal (σ i) ≤ 1) →
        IsSeriesSum c σ (T (extendPt (restrictPt K.val C') σ) f) := by
  have hF := h.hens f
  rw [HenselFun.ballCIdeal_eq_map] at hF
  obtain ⟨c, hc, hc1, hnull, hsum⟩ := hF.exists_isSeriesSum
    (HenselFun.IsIsometricPt.isAdmissiblePoint_smallIdeal hR (HenselFun.isIsometricPt_inclusion _))
  have hsum' : ∀ σ : Fin e → HahnSeries ℝ κ, (∀ i, absVal (σ i) ≤ 1) →
      IsSeriesSum c σ (T (extendPt (restrictPt K.val C') σ) f) := hsum
  refine ⟨c, ?_, hc, fun n => mem_limitClosure.2 fun ε hε => ?_, hc1, hnull, hsum'⟩
  · rw [(hsum' 0 fun i => by simp).coeff_zero_eq]
    have h0 := h.act K.val 0 (fun _ => rfl) (fun i => by simp) f
    simp only [Pi.zero_apply, mul_zero] at h0
    exact h0
  · obtain ⟨a, ha⟩ := hc n ε hε
    exact ⟨((a : K) : HahnSeries ℝ κ), (a : K).2, ha⟩

/-- **The scaled series of an action lift.** With `b_n = c_n ν^|n|`, `T` at the inclusion and
`X ↦ ν s` is `Σ_n b_n s^n` wherever `|ν s_i| ≤ 1`, with `b 0 = ℓ.act K.val 0 f`. -/
theorem exists_isSeriesSum_mul {C C' : Chart k κ} {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h : IsActionLift K ℓ C C' ν T)
    (hR : ∀ r : chartSub K C', absVal ((r : K) : HahnSeries ℝ κ) ≤ 1) (f : chartSub K C) :
    ∃ b : (Fin e → ℕ) → HahnSeries ℝ κ,
      b 0 = ℓ.act K.val 0 (f : K) ∧ (∀ n, b n ∈ limitClosure K) ∧
      ∀ s : Fin e → HahnSeries ℝ κ, (∀ i, absVal (((ν : K) : HahnSeries ℝ κ) * s i) ≤ 1) →
        IsSeriesSum b s
          (T (extendPt (restrictPt K.val C') fun i => ((ν : K) : HahnSeries ℝ κ) * s i) f) := by
  obtain ⟨c, h0, -, hcl, -, -, hsum⟩ := h.exists_isSeriesSum hR f
  refine ⟨fun n => c n * ((ν : K) : HahnSeries ℝ κ) ^ (∑ i, n i), ?_, fun n => ?_,
    fun s hs => (isSeriesSum_mul_iff _ s _).1 (hsum _ hs)⟩
  · simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, mul_one, h0]
  · exact mul_mem (hcl n) (pow_mem (le_limitClosure K (ν : K).2) _)

/-- **Transport at the base.** Two lifts of the same action, `T₂` from `C₁` to `C₂` along `ν₂` and
`T₄` from `C₃` to `C₄` along `ν₄`, agree at the inclusion on the same element of `K` at every `s`
where both scaled points lie in the closed unit polydisc, when `K` has a Gauss tuple of radius
`1`. -/
theorem transport_eq {C₁ C₂ C₃ C₄ : Chart k κ} {ν₂ : chartSub K C₂} {ν₄ : chartSub K C₄}
    {T₂ : (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C₁ →+* HahnSeries ℝ κ}
    {T₄ : (MvPolynomial (Fin e) (chartSub K C₄) →+* HahnSeries ℝ κ) →
      chartSub K C₃ →+* HahnSeries ℝ κ}
    (h₂ : IsActionLift K ℓ C₁ C₂ ν₂ T₂) (h₄ : IsActionLift K ℓ C₃ C₄ ν₄ T₄)
    (hR₂ : ∀ r : chartSub K C₂, absVal ((r : K) : HahnSeries ℝ κ) ≤ 1)
    (hR₄ : ∀ r : chartSub K C₄, absVal ((r : K) : HahnSeries ℝ κ) ≤ 1)
    (hK : ∃ s₀ : Fin e → HahnSeries ℝ κ, IsGaussTuple K s₀ fun _ => 1)
    (b : chartSub K C₁) (b₃ : chartSub K C₃) (hb : (b₃ : K) = b) {s : Fin e → HahnSeries ℝ κ}
    (hs₂ : ∀ i, absVal (((ν₂ : K) : HahnSeries ℝ κ) * s i) ≤ 1)
    (hs₄ : ∀ i, absVal (((ν₄ : K) : HahnSeries ℝ κ) * s i) ≤ 1) :
    T₂ (extendPt (restrictPt K.val C₂) fun i => ((ν₂ : K) : HahnSeries ℝ κ) * s i) b =
      T₄ (extendPt (restrictPt K.val C₄) fun i => ((ν₄ : K) : HahnSeries ℝ κ) * s i) b₃ := by
  obtain ⟨c₂, -, -, hc₂, -, -, hsum₂⟩ := h₂.exists_isSeriesSum hR₂ b
  obtain ⟨c₄, -, -, hc₄, -, -, hsum₄⟩ := h₄.exists_isSeriesSum hR₄ b₃
  have hpd : ∀ (x : HahnSeries ℝ κ), absVal x ≤ 1 → ∀ t : Fin e → HahnSeries ℝ κ,
      (∀ i, absVal (t i) ≤ 1) → ∀ i, absVal (x * t i) ≤ 1 := fun x hx t ht i => by
    rw [map_mul]; exact mul_le_one' hx (ht i)
  have hcoef := coeff_mul_pow_eq_of_eqOn_polydisc hK hc₂ hc₄ (ν₂ : K).2 (ν₄ : K).2
    (F₂ := fun t => T₂ (extendPt (restrictPt K.val C₂) fun i => ((ν₂ : K) : HahnSeries ℝ κ) * t i) b)
    (F₄ := fun t => T₄ (extendPt (restrictPt K.val C₄) fun i => ((ν₄ : K) : HahnSeries ℝ κ) * t i) b₃)
    (fun t ht => hsum₂ _ (hpd _ (hR₂ ν₂) t ht)) (fun t ht => hsum₄ _ (hpd _ (hR₄ ν₄) t ht))
    (fun t ht => (h₂.act K.val t (fun _ => rfl) ht b).trans (by
      rw [← hb]; exact (h₄.act K.val t (fun _ => rfl) ht b₃).symm))
  have e2 := (isSeriesSum_mul_iff _ s _).1 (hsum₂ _ hs₂)
  have e4 := (isSeriesSum_mul_iff _ s _).1 (hsum₄ _ hs₄)
  rw [show (fun n => c₂ n * ((ν₂ : K) : HahnSeries ℝ κ) ^ ∑ i, n i) =
    fun n => c₄ n * ((ν₄ : K) : HahnSeries ℝ κ) ^ ∑ i, n i from funext hcoef] at e2
  exact e2.unique e4

end Tower.IsActionLift

end Singularity.Charts
