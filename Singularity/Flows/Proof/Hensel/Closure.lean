/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.HenselizationClosure

/-!
# Limits, separable limits and the distance to a subfield

Let `Ω` be a field with a valuation `w` with values in `ℝ≥0`, and let `F` be an intermediate field of `Ω / k`. This file sets up three notions that the later files on henselizations inside `Ω` use.

* `Singularity.Hensel.IsLimit w F a`: for each `ε > 0` there is `c ∈ F` with `w (a - c) < ε`. It is the condition `Singularity.IsValuationLimit` of the closure of `F` in `Ω`, stated with real bounds (`Singularity.Hensel.isLimit_iff_isValuationLimit`).
* `Singularity.Hensel.sepLimits w F`: the intermediate field of the limits of elements of `F` that are separable over `F`. If `Ω` is algebraically closed it is the henselization `Singularity.henselization w F` of `F` in `Ω` (`Singularity.Hensel.sepLimits_eq_henselization`), by Proposition 13.3.2 (H1) of Volume 10 (`Singularity.mem_henselizationOver_iff_isValuationLimit`). The value group lies in `ℝ≥0`, so it is archimedean, which (H1) needs.
* `Singularity.Hensel.distTo w a F`: the infimum of `w (a - c)` over `c ∈ F`, the distance from `a` to `F`.

We also name the condition that `w` is trivial on `k` (`Singularity.Hensel.IsTrivialOn`).

## Main results

* `Singularity.Hensel.sepLimits_eq_henselization`: the separable limits form the henselization.
* `Singularity.Hensel.sepLimits_le_sepLimits`, `Singularity.Hensel.sepLimits_sepLimits`: the henselization is monotone in the sense that `E ≤ F^h` gives `E^h ≤ F^h`, and it is idempotent.
* `Singularity.Hensel.exists_sub_lt_of_mem_sepLimits`: the henselization is an immediate extension, each nonzero `a ∈ F^h` has `c ∈ F` with `w (a - c) < w a`.
* `Singularity.Hensel.distTo_eq_of_isLimit`, `Singularity.Hensel.distTo_sepLimits`: a field of limits of `F` has the same distances as `F`, in particular `F^h` does.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField
open scoped NNReal

namespace Singularity.Hensel

section Basic

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

/-- The valuation `w` is trivial on `k`: each nonzero element of `k` has value `1`. -/
def IsTrivialOn : Prop :=
  ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1

variable {k}

/-- The value group of `w` is archimedean, in the form that `Singularity.henselianLocalRing_valuationClosure` and the results after it ask for. -/
theorem exists_pow_lt_valuationSubring {e y : Ω} (he : w.valuationSubring.valuation e < 1)
    (hy : y ≠ 0) : ∃ n : ℕ, w.valuationSubring.valuation e ^ n < w.valuationSubring.valuation y := by
  have hW := Valuation.isEquiv_valuation_valuationSubring w
  have he' : w e < 1 := by
    have h := hW.lt_iff_lt (x := e) (y := 1)
    rw [map_one, map_one] at h
    exact h.2 he
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ((w.pos_iff).2 hy) he'
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact hW.lt_iff_lt.1 (by rwa [map_pow])

/-- The element `a` is a limit of elements of `F`: for each `ε > 0` there is `c ∈ F` with `w (a - c) < ε`. -/
def IsLimit (F : IntermediateField k Ω) (a : Ω) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, w (a - c) < ε

variable {w} {F E : IntermediateField k Ω} {a b : Ω}

/-- An element of `F` is a limit of elements of `F`. -/
theorem isLimit_of_mem (ha : a ∈ F) : IsLimit w F a :=
  fun ε hε => ⟨a, ha, by rwa [sub_self, map_zero]⟩

/-- A limit of limits of elements of `F` is a limit of elements of `F`. -/
theorem IsLimit.of_approx (h : ∀ ε : ℝ≥0, 0 < ε → ∃ b, IsLimit w F b ∧ w (a - b) < ε) :
    IsLimit w F a := by
  intro ε hε
  obtain ⟨b, hb, hab⟩ := h ε hε
  obtain ⟨c, hc, hbc⟩ := hb ε hε
  refine ⟨c, hc, ?_⟩
  rw [show a - c = (a - b) + (b - c) by ring]
  exact (w.map_add _ _).trans_lt (max_lt hab hbc)

variable (w) in
/-- **Limits with real bounds and with values.** The element `a` is a limit of elements of `F` in the sense of `Singularity.Hensel.IsLimit` if and only if it is one in the sense of `Singularity.IsValuationLimit` for the valuation subring of `w`. For the converse, a limit `a` either lies in `F`, or `a - c` has value in `(0, 1)` for some `c ∈ F`, and the powers of `a - c` give elements of arbitrarily small value. -/
theorem isLimit_iff_isValuationLimit :
    IsLimit w F a ↔ IsValuationLimit F w.valuationSubring a := by
  have hW := Valuation.isEquiv_valuation_valuationSubring w
  constructor
  · intro h y hy
    obtain ⟨c, hc, hac⟩ := h (w y) ((w.pos_iff).2 hy)
    exact ⟨⟨c, hc⟩, hW.lt_iff_lt.1 hac⟩
  · intro h
    obtain ⟨c₁, hc₁⟩ := h 1 one_ne_zero
    by_cases h0 : a - algebraMap F Ω c₁ = 0
    · rw [sub_eq_zero] at h0
      exact h0 ▸ isLimit_of_mem c₁.2
    intro ε hε
    have he : w (a - algebraMap F Ω c₁) < 1 := by
      have h1 := hW.lt_iff_lt (x := a - algebraMap F Ω c₁) (y := 1)
      rw [map_one, map_one] at h1
      exact h1.2 (by simpa using hc₁)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε he
    obtain ⟨c, hc⟩ := h ((a - algebraMap F Ω c₁) ^ n) (pow_ne_zero n h0)
    refine ⟨algebraMap F Ω c, c.2, ?_⟩
    rw [← map_pow] at hn
    exact (hW.lt_iff_lt.2 hc).trans hn

/-- The sum of two limits of elements of `F` is one. -/
theorem IsLimit.add (ha : IsLimit w F a) (hb : IsLimit w F b) : IsLimit w F (a + b) :=
  (isLimit_iff_isValuationLimit w).2
    (((isLimit_iff_isValuationLimit w).1 ha).add ((isLimit_iff_isValuationLimit w).1 hb))

/-- The product of two limits of elements of `F` is one. -/
theorem IsLimit.mul (ha : IsLimit w F a) (hb : IsLimit w F b) : IsLimit w F (a * b) :=
  (isLimit_iff_isValuationLimit w).2
    (((isLimit_iff_isValuationLimit w).1 ha).mul ((isLimit_iff_isValuationLimit w).1 hb))

/-- The inverse of a limit of elements of `F` is one. -/
theorem IsLimit.inv (ha : IsLimit w F a) : IsLimit w F a⁻¹ :=
  (isLimit_iff_isValuationLimit w).2 ((isLimit_iff_isValuationLimit w).1 ha).inv

/-- The negative of a limit of elements of `F` is one. -/
theorem IsLimit.neg (ha : IsLimit w F a) : IsLimit w F (-a) := by
  intro ε hε
  obtain ⟨c, hc, hac⟩ := ha ε hε
  refine ⟨-c, F.neg_mem hc, ?_⟩
  rwa [show -a - -c = -(a - c) by ring, Valuation.map_neg]

end Basic

section SepLimits

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

/-- The separable limits of `F`: the elements of `Ω` that are separable over `F` and are limits of elements of `F`, an intermediate field of `Ω / k`. If `Ω` is algebraically closed, this is the henselization of `F` in `Ω` (`Singularity.Hensel.sepLimits_eq_henselization`). -/
noncomputable def sepLimits (F : IntermediateField k Ω) : IntermediateField k Ω :=
  (separableClosure F Ω ⊓ valuationClosure F w.valuationSubring).restrictScalars k

variable {w} {F E : IntermediateField k Ω} {a : Ω}

/-- The separable limits of `F` are the elements separable over `F` that are limits of elements of `F`. -/
theorem mem_sepLimits : a ∈ sepLimits w F ↔ IsSeparable F a ∧ IsLimit w F a := by
  rw [sepLimits, mem_restrictScalars, isLimit_iff_isValuationLimit, ← mem_separableClosure_iff,
    ← mem_valuationClosure]
  exact Iff.rfl

variable (w F) in
/-- `F` lies in its separable limits. -/
theorem le_sepLimits : F ≤ sepLimits w F := fun a ha =>
  (mem_restrictScalars k).2
    ((separableClosure F Ω ⊓ valuationClosure F w.valuationSubring).algebraMap_mem ⟨a, ha⟩)

/-- Each element of the separable limits of `F` is separable over `F`. -/
theorem isSeparable_of_mem_sepLimits (ha : a ∈ sepLimits w F) : IsSeparable F a :=
  (mem_sepLimits.1 ha).1

/-- Each element of the separable limits of `F` is a limit of elements of `F`. -/
theorem isLimit_of_mem_sepLimits (ha : a ∈ sepLimits w F) : IsLimit w F a :=
  (mem_sepLimits.1 ha).2

/-- **The henselization is immediate.** A nonzero separable limit `a` of `F` has an element `c ∈ F` with `w (a - c) < w a`. -/
theorem exists_sub_lt_of_mem_sepLimits (ha : a ∈ sepLimits w F) (h0 : a ≠ 0) :
    ∃ c ∈ F, w (a - c) < w a :=
  isLimit_of_mem_sepLimits ha (w a) ((w.pos_iff).2 h0)

variable [IsAlgClosed Ω]

variable (w F) in
/-- **Proposition 13.3.2 (H1).** If `Ω` is algebraically closed, the separable limits of `F` are its henselization `Singularity.henselization w F` in `Ω`. -/
theorem sepLimits_eq_henselization : sepLimits w F = henselization w F := by
  ext a
  rw [mem_sepLimits, henselization, mem_restrictScalars,
    mem_henselizationOver_iff_isValuationLimit w.valuationSubring
      (fun e y he hy => exists_pow_lt_valuationSubring w he hy),
    isLimit_iff_isValuationLimit]

/-- **Monotonicity.** If `E` lies in the separable limits of `F`, so do the separable limits of `E`. The separable limits of `F` form a henselian field that contains `E`, and the henselization of `E` lies in each such field. -/
theorem sepLimits_le_sepLimits (h : E ≤ sepLimits w F) : sepLimits w E ≤ sepLimits w F := by
  rw [sepLimits_eq_henselization] at h ⊢
  rw [sepLimits_eq_henselization]
  exact (isHenselizationIn_henselization w E).le_of_isHenselianIn _
    (isHenselizationIn_henselization w F).isHenselianIn h

variable (w F) in
/-- **Idempotence.** The separable limits of the separable limits of `F` are those of `F`. -/
theorem sepLimits_sepLimits : sepLimits w (sepLimits w F) = sepLimits w F :=
  le_antisymm (sepLimits_le_sepLimits le_rfl) (le_sepLimits w _)

/-- An element of `Ω` separable over the separable limits of `F` is separable over `F` if it lies in the separable limits of the separable limits of `F`. More simply: the separable limits of a field between `F` and `F^h` are those of `F`. -/
theorem sepLimits_eq_of_le_of_le (hFE : F ≤ E) (hE : E ≤ sepLimits w F) :
    sepLimits w E = sepLimits w F :=
  le_antisymm (sepLimits_le_sepLimits hE)
    (sepLimits_le_sepLimits ((le_sepLimits w F).trans (sepLimits_le_sepLimits
      (hFE.trans (le_sepLimits w E)))))

end SepLimits

section Distance

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

/-- The distance from `a` to `F`: the infimum of `w (a - c)` over `c ∈ F`. -/
noncomputable def distTo (a : Ω) (F : IntermediateField k Ω) : ℝ≥0 :=
  ⨅ c : F, w (a - c)

variable {w} {F E : IntermediateField k Ω} {a c : Ω} {r : ℝ≥0}

/-- The distance from `a` to `F` is at most `w (a - c)` for `c ∈ F`. -/
theorem distTo_le (hc : c ∈ F) : distTo w a F ≤ w (a - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : F)

/-- A lower bound for `w (a - c)` over `c ∈ F` bounds the distance from `a` to `F`. -/
theorem le_distTo (h : ∀ c ∈ F, r ≤ w (a - c)) : r ≤ distTo w a F :=
  le_ciInf fun c => h c c.2

/-- Above the distance from `a` to `F` there is an element `c ∈ F` with `w (a - c)` below the bound. -/
theorem exists_lt_of_distTo_lt (h : distTo w a F < r) : ∃ c ∈ F, w (a - c) < r := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

/-- A larger field is closer. -/
theorem distTo_anti (h : F ≤ E) : distTo w a E ≤ distTo w a F :=
  le_distTo fun _ hc => distTo_le (h hc)

/-- **Limits do not move the distance.** If `F ≤ E` and each element of `E` is a limit of elements of `F`, then `a` has the same distance to `E` as to `F`. An element `c ∈ E` closer to `a` than `distTo w a F` would give an element `c' ∈ F` with `w (c - c') < distTo w a F`, and so `w (a - c') < distTo w a F`. -/
theorem distTo_eq_of_isLimit (hFE : F ≤ E) (h : ∀ c ∈ E, IsLimit w F c) :
    distTo w a E = distTo w a F := by
  refine le_antisymm (distTo_anti hFE) (le_distTo fun c hc => ?_)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c', hc', hcc'⟩ := h c hc (distTo w a F) (pos_of_gt hlt)
  have hlt' : w (a - c') < distTo w a F := by
    rw [show a - c' = (a - c) + (c - c') by ring]
    exact (w.map_add _ _).trans_lt (max_lt hlt hcc')
  exact (distTo_le hc').not_gt hlt'

variable (w a F) in
/-- The henselization does not move the distance. -/
theorem distTo_sepLimits : distTo w a (sepLimits w F) = distTo w a F :=
  distTo_eq_of_isLimit (le_sepLimits w F) fun _ hc => isLimit_of_mem_sepLimits hc

end Distance

end Singularity.Hensel
