/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Rescaled
import Singularity.Statements.StableChartFlat

/-!
# The radius of a visible loose translation

A translation `α` that is norm-nonincreasing at `ρ` but not tight there has `|coeff_e α(f)| ρ^e < |f|` for every `f ≠ 0` and `e ≥ 1`. This file shows that the strict bound passes to the extension `α'` of `α` to `L(u)` for a Gauss tuple `u` over `L` (`α'` fixes `u`). So a solution in which such a translation is visible has `ρ < c`, where `c` is the radius of the new variable of the translation. This is item E1-R of Statement C: for a loose translation the floor `ρ` is the exact radius, and the solution lies strictly above it.

## Main results

* `HasseSchmidtMap.coeff_mul_pow_lt_of_mul_eq`: if `b f = a` with `a`, `b`, `f` nonzero, and `a` and `b` satisfy the strict bound at `Λ`, then so does `f`.
* `Charts.IsNormNonincreasingAt.absVal_seriesCoeff_mul_lt_adjoinTuple`: the strict bound passes from `L` to `L(u)`.
* `Charts.IsNormNonincreasingAt.not_isTightAt_adjoinTuple`: `α'` is not tight at `ρ`.
* `Charts.Datum.Solution.IsFlatSolution.lt_c_of_visible`: a visible translation that is not tight at `ρ` has `ρ < c`.
* `Charts.Datum.Solution.IsSolution.lt_c_of_lt_cap`: the same for a solution below the cap.

## The proof

On polynomials `P(u)` the Gauss norm is a maximum over the finitely many terms of `P`, and each term of `coeff_e α'(P(u))` is strictly below the corresponding term of `P`. For a quotient `f = P / Q`, let `m ≥ 1`. The Leibniz formula gives `Q coeff_m α'(f) = coeff_m α'(P) − Σ_{i ≥ 1} coeff_i α'(Q) coeff_{m - i} α'(f)`, and every term on the right is strictly below `|Q| |f| ρ^{-m}`, by induction on `m`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace HasseSchmidtMap

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} (θ : HasseSchmidtMap K)

/-- The strict form of `coeff_mul_pow_le_of_mul_eq`: if `b f = a` with `b` and `f` nonzero, and `a` and `b` satisfy `v(θ_m g) Λ^m < v g` for every `m ≥ 1`, then so does `f`. -/
theorem coeff_mul_pow_lt_of_mul_eq {Λ : ℝ≥0} {a b f : K} (hb : b ≠ 0) (hf : f ≠ 0)
    (hab : b * f = a) (ha : ∀ m, 1 ≤ m → v (θ.coeff m a) * Λ ^ m < v a)
    (hb' : ∀ m, 1 ≤ m → v (θ.coeff m b) * Λ ^ m < v b) (m : ℕ) (hm : 1 ≤ m) :
    v (θ.coeff m f) * Λ ^ m < v f := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hvb : 0 < v b := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hb)
  have hvf : 0 < v f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hf)
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · rw [zero_pow (by omega), mul_zero]
    exact hvf
  have hΛm : 0 < Λ ^ m := pow_pos (pos_iff_ne_zero.2 hΛ) m
  have hle : ∀ j, j < m → v (θ.coeff j f) * Λ ^ j ≤ v f := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [coeff_zero_apply, pow_zero, mul_one, le_refl]
    · exact (ih j hj hj0).le
  have key : b * θ.coeff m f = θ.coeff m a -
      ∑ i ∈ Finset.range m, θ.coeff (i + 1) b * θ.coeff (m - (i + 1)) f := by
    have := θ.coeff_mul m b f
    rw [hab, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at this
    simp only [coeff_zero_apply, Nat.sub_zero] at this
    rw [this]
    ring
  have hbound : v (b * θ.coeff m f) < v b * v f / Λ ^ m := by
    rw [key, sub_eq_add_neg]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [lt_div_iff₀ hΛm, ← map_mul, hab]
      exact ha m hm
    · rw [Valuation.map_neg]
      refine Valuation.map_sum_lt v (div_pos (mul_pos hvb hvf) hΛm).ne' fun i hi => ?_
      have hi : i < m := Finset.mem_range.1 hi
      rw [lt_div_iff₀ hΛm, map_mul, ← Nat.add_sub_cancel' hi, pow_add,
        Nat.add_sub_cancel' hi]
      calc v (θ.coeff (i + 1) b) * v (θ.coeff (m - (i + 1)) f) * (Λ ^ (i + 1) * Λ ^ (m - (i + 1)))
          = (v (θ.coeff (i + 1) b) * Λ ^ (i + 1)) *
            (v (θ.coeff (m - (i + 1)) f) * Λ ^ (m - (i + 1))) := by ring
        _ ≤ (v (θ.coeff (i + 1) b) * Λ ^ (i + 1)) * v f := mul_le_mul' le_rfl (hle _ (by omega))
        _ < v b * v f := mul_lt_mul_of_pos_right (hb' (i + 1) (by omega)) hvf
  rw [lt_div_iff₀ hΛm, map_mul, mul_assoc] at hbound
  exact lt_of_mul_lt_mul_left hbound hvb.le

end HasseSchmidtMap

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {u : ι → HahnSeries ℝ κ}
  {α : L → PowerSeries L}
  {α' : Charts.adjoinTuple L u →+* PowerSeries (Charts.adjoinTuple L u)}

/-- The strict bound on polynomials: if `|coeff_e α(f)| s^e < |f|` for every `f ≠ 0` of `L` and `e ≥ 1`, then `|coeff_e α'(P(u))| s^e < |P(u)|` for every `P` with `P(u) ≠ 0`. The Gauss norm of `coeff_e α'(P(u))` is the largest of its finitely many terms, and each is below the corresponding term of `P`. -/
theorem absVal_seriesCoeff_aeval_mul_lt {c : ι → ℝ≥0} (hu : IsGaussTuple L u c)
    (hext : ∀ f ∈ L, ∀ e, seriesCoeff (adjoinTuple L u) α' e f = seriesCoeff L α e f)
    (hfix : ∀ i, α' (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {s : ℝ≥0}
    (h : ∀ f : L, f ≠ 0 → ∀ e, 1 ≤ e →
      absVal (seriesCoeff L α e f) * s ^ e < absVal (f : HahnSeries ℝ κ))
    (P : MvPolynomial ι L) (hP : MvPolynomial.aeval u P ≠ 0) {e : ℕ} (he : 1 ≤ e) :
    absVal (seriesCoeff (adjoinTuple L u) α' e (MvPolynomial.aeval u P)) * s ^ e <
      absVal (MvPolynomial.aeval u P) := by
  classical
  have hP' : absVal (MvPolynomial.aeval u P) = gaussNorm P c := hu P
  have hpos : 0 < gaussNorm P c := by
    rw [← hP']
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hP)
  rw [seriesCoeff_aeval_of_extension hext hfix, hu, hu]
  change gaussNorm _ c * s ^ e < gaussNorm P c
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_pow (by omega), mul_zero]
    exact hpos
  have hse : 0 < s ^ e := pow_pos (pos_iff_ne_zero.2 hs) e
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    rintro rfl
    exact hP (map_zero _)
  let g : (ι →₀ ℕ) → ℝ≥0 := fun d =>
    gaussNorm (MvPolynomial.monomial d (PowerSeries.coeff e (α (P.coeff d)))) c
  obtain ⟨d₀, hd₀, hμ⟩ := Finset.exists_mem_eq_sup P.support hne g
  rw [← lt_div_iff₀ hse]
  refine lt_of_le_of_lt (gaussNorm_sum_le (μ := g d₀) _ _ fun d hd =>
    (Finset.le_sup (f := g) hd).trans hμ.le) ?_
  rw [lt_div_iff₀ hse]
  change gaussNorm (MvPolynomial.monomial d₀ (PowerSeries.coeff e (α (P.coeff d₀)))) c * s ^ e <
    gaussNorm P c
  rw [gaussNorm_monomial]
  have hd : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hlt := h (P.coeff d₀) hd e he
  rw [seriesCoeff, ofAmbient_coe] at hlt
  rcases eq_or_ne (d₀.prod fun i e => c i ^ e) 0 with h0 | h0
  · rw [h0, mul_zero, zero_mul]
    exact hpos
  calc absVal ((PowerSeries.coeff e (α (P.coeff d₀)) : L) : HahnSeries ℝ κ) *
        (d₀.prod fun i e => c i ^ e) * s ^ e
      = absVal ((PowerSeries.coeff e (α (P.coeff d₀)) : L) : HahnSeries ℝ κ) * s ^ e *
        (d₀.prod fun i e => c i ^ e) := by ring
    _ < absVal (P.coeff d₀ : HahnSeries ℝ κ) * (d₀.prod fun i e => c i ^ e) :=
      mul_lt_mul_of_pos_right hlt (pos_iff_ne_zero.2 h0)
    _ ≤ gaussNorm P c := coeff_mul_le_gaussNorm P c d₀

/-- **Item E1-R.** Let `u` be a Gauss tuple over `L`, `α` a map `L → L[[X]]` with constant coefficient the identity, and `α'` a ring map of `L(u)` that agrees with `α` on `L` and fixes `u`. If `α` is norm-nonincreasing at `s` and not tight there, then `|coeff_e α'(f)| s^e < |f|` for every `f ≠ 0` of `L(u)` and `e ≥ 1`. -/
theorem IsNormNonincreasingAt.absVal_seriesCoeff_mul_lt_adjoinTuple {c : ι → ℝ≥0}
    (hu : IsGaussTuple L u c) (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hext : ∀ f ∈ L, ∀ e, seriesCoeff (Charts.adjoinTuple L u) α' e f = seriesCoeff L α e f)
    (hfix : ∀ i, α' (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {s : ℝ≥0}
    (h : IsNormNonincreasingAt L α s) (ht : ¬ IsTightAt L α s) (f : Charts.adjoinTuple L u)
    (hf : f ≠ 0) (e : ℕ) (he : 1 ≤ e) :
    absVal (seriesCoeff (Charts.adjoinTuple L u) α' e f) * s ^ e < absVal (f : HahnSeries ℝ κ) := by
  classical
  have hL : ∀ g : L, g ≠ 0 → ∀ e, 1 ≤ e →
      absVal (seriesCoeff L α e g) * s ^ e < absVal (g : HahnSeries ℝ κ) :=
    fun g hg e he => lt_of_le_of_ne (h g e) fun heq => ht ⟨h, g, hg, e, he, heq⟩
  have hmem : ∀ P : MvPolynomial ι L, MvPolynomial.aeval u P ∈ Charts.adjoinTuple L u :=
    aeval_mem_of_le (le_adjoinTuple L u) (mem_adjoinTuple L u)
  have hP0 : ∀ P : MvPolynomial ι L,
      seriesCoeff (Charts.adjoinTuple L u) α' 0 (MvPolynomial.aeval u P) =
        MvPolynomial.aeval u P := by
    intro P
    rw [seriesCoeff_aeval_of_extension hext hfix]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0]
    rw [← P.as_sum]
  obtain ⟨P, Q, hQ, hfPQ⟩ := exists_eq_div_of_mem_adjoinTuple f.2
  have hQ' : (⟨_, hmem Q⟩ : Charts.adjoinTuple L u) ≠ 0 := fun h0 => hQ (congrArg Subtype.val h0)
  have hmul : (⟨_, hmem Q⟩ : Charts.adjoinTuple L u) * f = ⟨_, hmem P⟩ := by
    refine Subtype.ext ?_
    change MvPolynomial.aeval u Q * (f : HahnSeries ℝ κ) = MvPolynomial.aeval u P
    rw [hfPQ, mul_div_cancel₀ _ hQ]
  have hR0 : ∀ R : MvPolynomial ι L,
      PowerSeries.constantCoeff (α' ⟨_, hmem R⟩) = ⟨_, hmem R⟩ := fun R => by
    have := hP0 R
    rw [seriesCoeff, ofAmbient_of_mem (hmem R), PowerSeries.coeff_zero_eq_constantCoeff_apply]
      at this
    exact Subtype.ext this
  have hcc : ∀ g : Charts.adjoinTuple L u, PowerSeries.constantCoeff (α' g) = g := by
    intro g
    obtain ⟨P', Q', hQ'0, hg⟩ := exists_eq_div_of_mem_adjoinTuple g.2
    have hQg : (⟨_, hmem Q'⟩ : Charts.adjoinTuple L u) * g = ⟨_, hmem P'⟩ := by
      refine Subtype.ext ?_
      change MvPolynomial.aeval u Q' * (g : HahnSeries ℝ κ) = MvPolynomial.aeval u P'
      rw [hg, mul_div_cancel₀ _ hQ'0]
    have := congrArg (fun x => PowerSeries.constantCoeff (α' x)) hQg
    simp only [map_mul, hR0] at this
    exact mul_left_cancel₀ (fun h0 => hQ'0 (congrArg Subtype.val h0)) (this.trans hQg.symm)
  let θ : HasseSchmidtMap (Charts.adjoinTuple L u) := ⟨α', hcc⟩
  have hb : ∀ R : MvPolynomial ι L, (⟨_, hmem R⟩ : Charts.adjoinTuple L u) ≠ 0 → ∀ m, 1 ≤ m →
      absVal.comap (algebraMap (Charts.adjoinTuple L u) (HahnSeries ℝ κ)) (θ.coeff m ⟨_, hmem R⟩) *
        s ^ m < absVal.comap (algebraMap (Charts.adjoinTuple L u) (HahnSeries ℝ κ)) ⟨_, hmem R⟩ :=
    fun R hR m hm => by
      have := absVal_seriesCoeff_aeval_mul_lt hu hext hfix hL R
        (fun h0 => hR (Subtype.ext h0)) hm
      rw [seriesCoeff, ofAmbient_of_mem (hmem R)] at this
      exact this
  have hPne : (⟨_, hmem P⟩ : Charts.adjoinTuple L u) ≠ 0 := hmul ▸ mul_ne_zero hQ' hf
  have := θ.coeff_mul_pow_lt_of_mul_eq hQ' hf hmul (hb P hPne) (hb Q hQ') e he
  rw [seriesCoeff, ofAmbient_coe]
  exact this

/-- **Item E1-R.** Under the hypotheses of `absVal_seriesCoeff_mul_lt_adjoinTuple`, the extension `α'` is not tight at `s`. -/
theorem IsNormNonincreasingAt.not_isTightAt_adjoinTuple {c : ι → ℝ≥0} (hu : IsGaussTuple L u c)
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hext : ∀ f ∈ L, ∀ e, seriesCoeff (Charts.adjoinTuple L u) α' e f = seriesCoeff L α e f)
    (hfix : ∀ i, α' (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {s : ℝ≥0}
    (h : IsNormNonincreasingAt L α s) (ht : ¬ IsTightAt L α s) :
    ¬ IsTightAt (Charts.adjoinTuple L u) α' s := fun ⟨_, f, hf, e, he, heq⟩ =>
  (IsNormNonincreasingAt.absVal_seriesCoeff_mul_lt_adjoinTuple hu hα0 hext hfix h ht f hf e
    he).ne heq

/-- **Item E1-R** (Statement C, loose translations). Let `α_l` be norm-nonincreasing at `ρ` and not tight there, with constant coefficient the identity. If `α_l` is visible in a flat solution, in the form of clause (3c), then `ρ < c_{ℓ(l)}`. Otherwise `c_{ℓ(l)} ≤ ρ`, and every rescaled coefficient `v^e coeff_e α'_l(f)` with `e ≥ 1` and `f ≠ 0` has absolute value at most `|coeff_e α'_l(f)| ρ^e < |f|`, by `absVal_seriesCoeff_mul_lt_adjoinTuple`. -/
theorem Datum.Solution.IsFlatSolution.lt_c_of_visible
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {D : Datum k κ} {S : D.Solution}
    (hS : S.IsFlatSolution G) {l : Fin D.m}
    (hα0 : ∀ f, PowerSeries.constantCoeff (D.α l f) = f) {ρ : ℝ≥0}
    (h : IsNormNonincreasingAt D.field (D.α l) ρ) (ht : ¬ IsTightAt D.field (D.α l) ρ)
    (hvis : ∃ e, 1 ≤ e ∧
      ((∃ f ∈ S.C.ring, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
        ∃ i, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i) = 1)) :
    ρ < S.c (S.ℓ l) := by
  refine not_le.1 fun hcρ => ?_
  have hu := hS.gauss.mono (le_adjoinTuple D.field D.a)
  have hN := IsNormNonincreasingAt.adjoinTuple hu hα0 (hS.extension l) (hS.extension_fix l) h
  have hv : absVal (S.u (S.ℓ l)) = S.c (S.ℓ l) := hS.gauss.absVal_eq _
  have hle : ∀ g e, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e g) ≤
      absVal (seriesCoeff S.field (S.α' l) e g) * ρ ^ e := fun g e => by
    rw [map_mul, map_pow, hv, mul_comm (S.c (S.ℓ l) ^ e)]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hcρ e)
  have hlt : ∀ g ∈ S.field, g ≠ 0 → ∀ e, 1 ≤ e →
      absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e g) < absVal g :=
    fun g hg hg0 e he => (hle g e).trans_lt
      (IsNormNonincreasingAt.absVal_seriesCoeff_mul_lt_adjoinTuple hu hα0 (hS.extension l)
        (hS.extension_fix l) h ht
        ⟨g, hg⟩ (fun h0 => hg0 (congrArg Subtype.val h0)) e he)
  have hmem : ∀ f ∈ S.C.ring, f ∈ S.field := fun f hf => hS.chart.model.localRing_subset hf
  obtain ⟨e, he, ⟨f, hf, hf1⟩ | ⟨i, hi⟩⟩ := hvis
  · rcases eq_or_ne f 0 with rfl | hf0
    · have := (hle 0 e).trans (hN ⟨0, hmem 0 hf⟩ e)
      rw [hf1] at this
      simp at this
    · have := (hlt f (hmem f hf) hf0 e he).trans_le (hS.chart.model.absVal_le_one hf)
      rw [hf1] at this
      exact lt_irrefl _ this
  · have hz0 : absVal (S.C.z i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hS.chart.z_ne_zero i)
    have := hlt _ (hmem _ (hS.chart.z_mem i)) (hS.chart.z_ne_zero i) e he
    rw [map_div₀, div_eq_one_iff_eq hz0] at hi
    rw [hi] at this
    exact lt_irrefl _ this

/-- **Item E1-R** for a solution of Statement C: a translation that is norm-nonincreasing at `ρ`, not tight there, and below the cap has `ρ < c_{ℓ(l)}`, by visibility (3c). -/
theorem Datum.Solution.IsSolution.lt_c_of_lt_cap
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {D : Datum k κ} {S : D.Solution}
    (hS : S.IsSolution G) {l : Fin D.m} (hα0 : ∀ f, PowerSeries.constantCoeff (D.α l f) = f)
    {ρ : ℝ≥0} (h : IsNormNonincreasingAt D.field (D.α l) ρ) (ht : ¬ IsTightAt D.field (D.α l) ρ)
    (hlt : S.c (S.ℓ l) < D.cap l) : ρ < S.c (S.ℓ l) :=
  hS.isFlatSolution.lt_c_of_visible hα0 h ht (hS.visible l hlt)

end Charts

end Singularity
