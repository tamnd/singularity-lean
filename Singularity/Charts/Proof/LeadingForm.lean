/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Singularity.Monomialization.Chart.Regular

/-!
# Leading forms in the non-monomial coordinates

This file is item L5-3a-1 of the ball-map descent (Statement C, route Θ), the first step of the
ball criterion for toric refinements. Let `S` be a Noetherian local ring with maximal ideal `𝔪`,
and let `x, y` be families with `(y) ⊆ 𝔪 ⊆ (x) + (y)`. Every `h ∉ (x)` can be written
`h = a + P(y)` with `a ∈ (x)` and `P` a homogeneous polynomial over `S` with a coefficient that is
a unit. For a regular local chart `C` this applies to the ring `R`, with `x` the monomial
coordinates `z` and `y` the other coordinates. Each `h ∈ R` that is not a combination `∑ g_i z_i`
over `R` is then `∑ g_i z_i + P(y)`, with `P` homogeneous and some coefficient of `P` of absolute
value `1`.

## Main results

* `Charts.exists_eq_add_eval_isHomogeneous`: the decomposition in a Noetherian local ring.
* `Charts.IsRegularLocalChart.exists_eq_add_eval_isHomogeneous`: the decomposition in the ring of
  a regular local chart, with the coefficients in `Ω`.

## The proofs

Krull's intersection theorem for the module `S / (x)` gives some `n` with `h ∉ (x) + 𝔪^n`, hence
`h ∉ (x) + (y)^n`. Let `d + 1` be the least such `n`. Then `h = a + b` with `a ∈ (x)` and
`b ∈ (y)^d`, and `b = P(y)` for a homogeneous `P` of degree `d`
(`Ideal.mem_span_pow_iff_exists_isHomogeneous`). If every coefficient of `P` were in `𝔪`, each term
`P_β y^β` would lie in `𝔪 (y)^d ⊆ ((x) + (y)) (y)^d ⊆ (x) + (y)^(d+1)`, and so would `h`, a
contradiction.

For a chart, `R` is local and Noetherian (`IsRegularLocalChart.isLocalRing`, `isNoetherianRing`),
and its maximal ideal is the span of `z` and `y` (`IsRegularLocalChart.span_coords`). A coefficient
outside the maximal ideal has absolute value `1`, since `|R| ≤ 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization MvPolynomial IsLocalRing

/-- **Leading form.** In a Noetherian local ring `S` with `(y) ⊆ 𝔪 ⊆ (x) + (y)`, every `h ∉ (x)` is
`a + P(y)` with `a ∈ (x)` and `P` homogeneous of some degree `d`, with a coefficient outside `𝔪`. -/
theorem exists_eq_add_eval_isHomogeneous {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] {ι ι' : Type*} (x : ι → S) (y : ι' → S)
    (hy : Ideal.span (Set.range y) ≤ maximalIdeal S)
    (hm : maximalIdeal S ≤ Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y))
    {h : S} (hh : h ∉ Ideal.span (Set.range x)) :
    ∃ (d : ℕ) (a : S) (P : MvPolynomial ι' S), a ∈ Ideal.span (Set.range x) ∧
      P.IsHomogeneous d ∧ (∃ β, P.coeff β ∉ maximalIdeal S) ∧ h = a + eval y P := by
  classical
  set Ix := Ideal.span (Set.range x)
  set Iy := Ideal.span (Set.range y)
  have hK : ∃ n, h ∉ Ix ⊔ Iy ^ n := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hbot := (maximalIdeal S).iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ Ix)
      (maximalIdeal.isMaximal S).ne_top
    apply hh
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot S, ← hbot, Submodule.mem_iInf]
    intro n
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hall n)
    rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add,
      show Ideal.Quotient.mk Ix b = b • (1 : S ⧸ Ix) by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]]
    exact Submodule.smul_mem_smul (Ideal.pow_right_mono hy n hb) Submodule.mem_top
  set n₀ := Nat.find hK
  have hn₀ : h ∉ Ix ⊔ Iy ^ n₀ := Nat.find_spec hK
  have hpos : n₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top, sup_top_eq] at hn₀
    exact hn₀ Submodule.mem_top
  set d := n₀ - 1
  have hd : h ∈ Ix ⊔ Iy ^ d := not_not.mp (Nat.find_min hK (show d < n₀ by omega))
  have hd1 : h ∉ Ix ⊔ Iy ^ (d + 1) := by rwa [show d + 1 = n₀ by omega]
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hd
  obtain ⟨P, hP, hPb⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous y b).mp hb
  refine ⟨d, a, P, ha, hP, ?_, by rw [← hab, ← hPb]⟩
  by_contra hall
  simp only [not_exists, not_not] at hall
  apply hd1
  rw [← hab, ← hPb]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ha) ?_
  rw [eval_eq]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hmono : (∏ i ∈ β.support, y i ^ β i) ∈ Iy ^ d := by
    rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
    refine ⟨monomial β 1, isHomogeneous_monomial _ ?_, ?_⟩
    · rw [Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp hβ)
    · rw [eval_monomial, one_mul, Finsupp.prod]
  have hle : (Ix ⊔ Iy) * Iy ^ d ≤ Ix ⊔ Iy ^ (d + 1) := by
    rw [Ideal.sup_mul, pow_succ']
    exact sup_le_sup Ideal.mul_le_left le_rfl
  exact hle (Ideal.mul_mem_mul (hm (hall β)) hmono)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **Leading form in a chart.** Let `C` be a regular local chart and `h ∈ R` not of the form
`∑ g_i z_i` with `g_i ∈ R`. Then `h = ∑ g_i z_i + P(y)` with `g_i ∈ R` and `P` homogeneous of some
degree `d`, with coefficients in `R` and one coefficient of absolute value `1`. -/
theorem IsRegularLocalChart.exists_eq_add_eval_isHomogeneous {L : IntermediateField k Ω}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {h : Ω} (hh : h ∈ C.ring)
    (hz : ¬∃ g : Fin C.r → Ω, (∀ i, g i ∈ C.ring) ∧ h = ∑ i, g i * C.z i) :
    ∃ (d : ℕ) (g : Fin C.r → Ω) (P : MvPolynomial (Fin C.c) Ω), (∀ i, g i ∈ C.ring) ∧
      (∀ β, P.coeff β ∈ C.ring) ∧ P.IsHomogeneous d ∧ (∃ β, absVal (P.coeff β) = 1) ∧
      h = ∑ i, g i * C.z i + eval C.y P := by
  classical
  have := Monomialization.IsRegularLocalChart.isLocalRing hC
  have := Monomialization.IsRegularLocalChart.isNoetherianRing hC
  set x : Fin C.r → C.ring := fun i => IsRegularLocalChart.coords hC (Sum.inl i)
  set y : Fin C.c → C.ring := fun j => IsRegularLocalChart.coords hC (Sum.inr j)
  have hrange : Set.range (IsRegularLocalChart.coords hC) = Set.range x ∪ Set.range y := by
    ext f
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i | j, rfl⟩
      exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨j, rfl⟩]
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have hspan :
      IsLocalRing.maximalIdeal C.ring = Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y) := by
    rw [← IsRegularLocalChart.span_coords hC, hrange, Ideal.span_union]
  have hh' : (⟨h, hh⟩ : C.ring) ∉ Ideal.span (Set.range x) := by
    intro hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
    refine hz ⟨fun i => c i, fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [x, IsRegularLocalChart.coords] using this.symm
  obtain ⟨d, a, P, ha, hP, ⟨β, hβ⟩, hPh⟩ := Charts.exists_eq_add_eval_isHomogeneous x y
    (le_sup_right.trans hspan.ge) hspan.le hh'
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  let φ : C.ring →+* Ω := C.ring.val.toRingHom
  refine ⟨d, fun i => c i, P.map φ, fun i => (c i).2, fun β => ?_, hP.map φ, ⟨β, ?_⟩, ?_⟩
  · rw [coeff_map]
    exact (P.coeff β).2
  · rw [coeff_map]
    refine le_antisymm (absVal_le_one_of_mem_localRing hC.model.2.2.2 (P.coeff β).2) ?_
    by_contra hlt
    exact hβ ((mem_maximalIdeal_localRing hC.model.2.2.2 (hR := ‹_›)).mpr (not_le.mp hlt))
  · have h1 := congrArg Subtype.val hPh
    have h2 : φ (eval y P) = eval C.y (P.map φ) := by
      rw [eval₂_comp, ← eval_map]
      rfl
    rw [← hc] at h1
    rw [← h2]
    simpa [x, φ, IsRegularLocalChart.coords] using h1

/-- A test of the leading form in a field, where `𝔪 = 0`: with no coordinates, a nonzero `h` is
the constant polynomial `h`, of degree `0`. -/
example (h : ℚ) (hh : h ≠ 0) :
    ∃ (d : ℕ) (a : ℚ) (P : MvPolynomial (Fin 0) ℚ),
      a ∈ Ideal.span (Set.range (Fin.elim0 : Fin 0 → ℚ)) ∧
      P.IsHomogeneous d ∧ (∃ β, P.coeff β ∉ maximalIdeal ℚ) ∧ h = a + eval Fin.elim0 P :=
  exists_eq_add_eval_isHomogeneous Fin.elim0 Fin.elim0 (by simp)
    (by simp [IsLocalRing.maximalIdeal_eq_bot])
    (by simpa using hh)

end Singularity.Charts
