/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChainExtract
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Valuation.KeyPolynomial.MacLaneStep
import Singularity.Valuation.KeyPolynomial.MacLaneUnique
import Singularity.Valuation.T3LimitStepRF

/-!
# Essential limit steps towards `|·(x)|`: truncation, reduction and irreducibility

Item LC-ex-4b, part 1, of issue #1435. Let `F` be a continuous family `μᵢ = [μ; Qᵢ, γᵢ]` on `L[X]` below `ν = |·(x)|` that agrees with `ν` below its degree `d`, is essential, and has a limit key polynomial `φ` of degree `D > d`. These are the hypotheses of `Charts.SepLim`, collected in the structure `Charts.IsEssentialLimitStep`. The truncation of `ν` at `Qᵢ` is `λᵢ = [μ; Qᵢ, δᵢ]` with `δᵢ = ν(Qᵢ)`, the true value of `Qᵢ`.

1. Sandwich. `ν ≤ λᵢ ≤ μᵢ`, and `μⱼ ≤ λᵢ` for each `j` with `γⱼ < δᵢ`. Essentiality gives such a `j`, and then every larger `j` works. For the second claim, `ν(Qⱼ) ≤ γⱼ < δᵢ` gives `μ(Qⱼ - Qᵢ) = ν(Qⱼ - Qᵢ) ≤ δᵢ`, so `λᵢ = [μ; Qⱼ, δᵢ]`, and `γⱼ ≤ δᵢ`.
2. Reduction to degree `< d`. A nonzero `R` of degree less than `D` is stable, so `μᵢ R = μⱼ R` for some `i < j`. Then `R` is `μⱼ`-equivalent to its remainder `S` modulo `Qⱼ`, and `ν(R - S) ≤ μⱼ(R - S) < μⱼ(R) = μ(S) = ν(S)`.
3. Irreducibility over the henselization. If `x` is transcendental over `L`, the hypotheses give `T3LimitStepRF.LimitData`. The coefficients in `L^h` are limits of elements of `L`, so `φ` has no factorization over `L^h` into factors of smaller degree (`T3LimitStepRF.LimitData.false_of_map_eq_mul`). Thus each root `θ` of `φ` has degree `D` over `L^h`.

## Main results

* `Charts.IsEssentialLimitStep` and `Charts.sepLim_iff`: `SepLim L x D` says that each essential limit step has `D < deg φ`.
* `Charts.IsEssentialLimitStep.le_truncation` and `Charts.IsEssentialLimitStep.exists_forall_le_truncation`: the sandwich.
* `Charts.IsEssentialLimitStep.exists_sub_lt`: each nonzero polynomial of degree less than `D` is `ν`-equivalent to a polynomial of degree less than `d`.
* `Charts.IsEssentialLimitStep.natDegree_minpoly`: the roots of `φ` have degree `D` over `L^h`.
-/

universe u

open scoped NNReal

open Polynomial

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
  {μ : Valuation L[X] ℝ≥0} {ι : Type} [LinearOrder ι]

variable (L x) in
/-- The hypotheses of `Charts.SepLim` on one family: the continuous family `F` lies below `|·(x)|`, agrees with `|·(x)|` below its degree, has the limit key polynomial `φ` of larger degree, and is essential. -/
structure IsEssentialLimitStep (F : ContinuousFamily μ ι) (φ : L[X]) : Prop where
  le : ∀ i f, evalValuation L x f ≤ augmentedValuationFun μ (F.key i) (F.value i) f
  low : ∀ i (a : L[X]), a.degree < (F.key i).degree → evalValuation L x a = μ a
  isLimitKey : F.IsLimitKeyPolynomial φ
  natDegree_lt : ∀ i, (F.key i).natDegree < φ.natDegree
  essential : F.IsEssential (evalValuation L x)

/-- `SepLim L x D` says that each essential limit step towards `|·(x)|` has `D < deg φ`. -/
theorem sepLim_iff {D : ℕ} : SepLim L x D ↔ ∀ (μ : Valuation L[X] ℝ≥0) (ι : Type) [LinearOrder ι]
    [Nonempty ι] [NoMaxOrder ι] (F : ContinuousFamily μ ι) (φ : L[X]),
    IsEssentialLimitStep L x F φ → D < φ.natDegree :=
  ⟨fun h μ ι _ _ _ F φ hs => h μ ι F φ hs.le hs.low hs.isLimitKey hs.natDegree_lt hs.essential,
    fun h μ ι _ _ _ F φ h1 h2 h3 h4 h5 => h μ ι F φ ⟨h1, h2, h3, h4, h5⟩⟩

/-- For `x` transcendental over `L`, the value `|R(x)|` of a nonzero `R` is nonzero. -/
theorem evalValuation_ne_zero (hx : Transcendental L x) {R : L[X]} (hR : R ≠ 0) :
    evalValuation L x R ≠ 0 := fun h0 => by
  change absVal (aeval x R) = 0 at h0
  exact hx ⟨R, hR, (Valuation.zero_iff _).1 h0⟩

namespace IsEssentialLimitStep

variable {F : ContinuousFamily μ ι} {φ : L[X]} (h : IsEssentialLimitStep L x F φ)
include h

/-- The true value `δᵢ = |Qᵢ(x)|` is at most `γᵢ`. -/
theorem map_key_le (i : ι) : evalValuation L x (F.key i) ≤ F.value i := by
  have := h.le i (F.key i)
  rwa [augmentedValuationFun_self (F.keyPolynomial i).monic (F.keyPolynomial i).natDegree_pos]
    at this

/-- Some value of the family lies below `δᵢ = |Qᵢ(x)|`, by essentiality. -/
theorem exists_value_lt [NoMaxOrder ι] (i : ι) : ∃ j, F.value j < evalValuation L x (F.key i) := by
  obtain ⟨j, hj⟩ := h.essential (F.key i) (F.keyPolynomial i).monic i rfl
  obtain ⟨j', hj'⟩ := exists_gt j
  exact ⟨j', (F.value_strictAnti hj').trans_le hj⟩

/-- The sandwich `|·(x)| ≤ λᵢ ≤ μᵢ` for the truncation `λᵢ = [μ; Qᵢ, δᵢ]` at the true value `δᵢ = |Qᵢ(x)|`. -/
theorem le_truncation (i : ι) (f : L[X]) :
    evalValuation L x f ≤ augmentedValuationFun μ (F.key i) (evalValuation L x (F.key i)) f ∧
      augmentedValuationFun μ (F.key i) (evalValuation L x (F.key i)) f ≤
        augmentedValuationFun μ (F.key i) (F.value i) f :=
  ⟨map_le_augmentedValuationFun_of_map_eq (F.keyPolynomial i).monic
      (F.keyPolynomial i).natDegree_pos (h.low i) f,
    augmentedValuationFun_mono (F.keyPolynomial i).monic (F.keyPolynomial i).natDegree_pos
      (h.map_key_le i) f⟩

/-- If `γⱼ < δᵢ`, then `μⱼ ≤ λᵢ`. Here `μ(Qⱼ - Qᵢ) = |(Qⱼ - Qᵢ)(x)| ≤ δᵢ`, so `λᵢ = [μ; Qⱼ, δᵢ]`. -/
theorem le_truncation_of_value_lt {i j : ι} (hj : F.value j < evalValuation L x (F.key i))
    (f : L[X]) : augmentedValuationFun μ (F.key j) (F.value j) f ≤
      augmentedValuationFun μ (F.key i) (evalValuation L x (F.key i)) f := by
  have hi := F.keyPolynomial i
  have hj' := F.keyPolynomial j
  have hδ := h.map_key_le i
  have hij : i < j := lt_of_not_ge fun hji =>
    absurd ((F.value_strictAnti.antitone hji).trans_lt hj) (not_lt.2 hδ)
  have hlt : (F.key i - F.key j).degree < (F.key j).degree := by
    have := degree_sub_lt_left (F.degree_key_eq i j) hi.monic.ne_zero
      (by rw [hi.monic.leadingCoeff, hj'.monic.leadingCoeff])
    rwa [F.degree_key_eq i j] at this
  have hsub : μ (F.key j - F.key i) ≤ evalValuation L x (F.key i) := by
    rw [Valuation.map_sub_swap, ← h.low j (F.key i - F.key j) hlt]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl ((h.map_key_le j).trans hj.le))
  have hμi : evalValuation L x (F.key i) ≤ μ (F.key i) := hδ.trans (F.value_lt i).le
  have hμj : evalValuation L x (F.key i) ≤ μ (F.key j) := by
    rw [F.map_key_eq_of_lt hij]
    exact hμi
  rw [hi.augmentedValuationFun_eq_of_map_sub_le hj' (F.natDegree_eq j i) hμi hμj hsub f]
  exact augmentedValuationFun_mono hj'.monic hj'.natDegree_pos hj.le f

/-- For all large `j`, `μⱼ ≤ λᵢ`. -/
theorem exists_forall_le_truncation [NoMaxOrder ι] (i : ι) :
    ∃ j₀, ∀ j, j₀ ≤ j → ∀ f, augmentedValuationFun μ (F.key j) (F.value j) f ≤
      augmentedValuationFun μ (F.key i) (evalValuation L x (F.key i)) f := by
  obtain ⟨j₀, hj₀⟩ := h.exists_value_lt i
  exact ⟨j₀, fun j hj =>
    h.le_truncation_of_value_lt ((F.value_strictAnti.antitone hj).trans_lt hj₀)⟩

/-- **Reduction to degree `< d`.** A nonzero `R` of degree less than `D` is `ν`-equivalent to a polynomial `S` of degree less than `d`: `|(R - S)(x)| < |R(x)|`. Take `S` the remainder of `R` modulo `Qⱼ` for `j` large. -/
theorem exists_sub_lt [NoMaxOrder ι] (hx : Transcendental L x) (i : ι) {R : L[X]} (hR : R ≠ 0)
    (hRd : R.natDegree < φ.natDegree) :
    ∃ S : L[X], S.degree < (F.key i).degree ∧
      evalValuation L x (R - S) < evalValuation L x R := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := (h.isLimitKey.isStable_of_degree_lt (degree_lt_degree hRd)).exists_forall_eq
  obtain ⟨j, hij⟩ := exists_gt i₀
  have hc : F.val i₀ R = F.val j R := (hi₀ i₀ le_rfl).trans (hi₀ j hij.le).symm
  have hf0 : F.val j R ≠ 0 := fun h0 =>
    evalValuation_ne_zero hx hR (le_zero_iff.1 ((h.le j R).trans_eq h0))
  set r := R %ₘ F.key j
  have hr : r.degree < (F.key j).degree := degree_modByMonic_lt R (F.keyPolynomial j).monic
  have hlt := F.val_sub_modByMonic_lt hij hc hf0
  have hrj : F.val j r = F.val j R := (show MuEquiv (F.val j) R r from hlt).map_eq.symm
  have hνr : evalValuation L x r = F.val j R := by
    rw [h.low j r hr, ← F.val_of_degree_lt hr j, hrj]
  have hsub : evalValuation L x (R - r) < evalValuation L x r := by
    rw [hνr]
    exact (h.le j _).trans_lt hlt
  have hR' : evalValuation L x R = evalValuation L x r :=
    calc evalValuation L x R = evalValuation L x (r + (R - r)) := by rw [add_sub_cancel]
      _ = evalValuation L x r := Valuation.map_add_eq_of_lt_left _ hsub
  refine ⟨r, by rwa [F.degree_key_eq i j], ?_⟩
  rw [hR']
  exact hsub

/-- For `x` transcendental over `L`, an essential limit step gives the setting `T3LimitStepRF.LimitData` of the limit step in rank one. -/
theorem limitData [hne : Nonempty ι] (hx : Transcendental L x) :
    T3LimitStepRF.LimitData (evalValuation L x) F φ := by
  obtain ⟨i⟩ := hne
  refine ⟨fun c => h.low i (C c) (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.1 (F.keyPolynomial i).natDegree_pos)), h.le, h.low,
    h.isLimitKey, fun f hf => ?_⟩
  by_contra hf0
  exact evalValuation_ne_zero hx hf0 hf

/-- **Irreducibility over the henselization.** For `x` transcendental over `L`, each root `θ` of `φ` has degree `D = deg φ` over `L^h`. A smaller minimal polynomial would give a factorization of `φ` over `L^h` into factors of degree less than `D`, whose coefficients are limits of elements of `L`. -/
theorem natDegree_minpoly [IsAlgClosed (HahnSeries ℝ κ)] [Nonempty ι] (hx : Transcendental L x)
    {θ : HahnSeries ℝ κ} (hθ : aeval θ φ = 0) : (minpoly (henselizationIn L) θ).natDegree = φ.natDegree := by
  classical
  set H := henselizationIn L
  have hLH : L ≤ H := le_henselizationIn L
  set φH : H[X] := φ.map (IntermediateField.inclusion hLH).toRingHom
  have hm := h.isLimitKey.monic
  have hcomp : (algebraMap H (HahnSeries ℝ κ)).comp (IntermediateField.inclusion hLH).toRingHom =
      algebraMap L (HahnSeries ℝ κ) := RingHom.ext fun _ => rfl
  have hmapΩ : φH.map (algebraMap H (HahnSeries ℝ κ)) = φ.map (algebraMap L (HahnSeries ℝ κ)) := by
    rw [Polynomial.map_map, hcomp]
  have hθH : aeval θ φH = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hmapΩ, ← eval₂_eq_eval_map, ← aeval_def, hθ]
  have hint : IsIntegral H θ := ⟨φH, hm.map _, by rwa [aeval_def] at hθH⟩
  obtain ⟨B, hB⟩ := minpoly.dvd H θ hθH
  have hφH0 : φH ≠ 0 := (hm.map _).ne_zero
  have hnat : φH.natDegree = φ.natDegree := hm.natDegree_map _
  refine le_antisymm (hnat ▸ natDegree_le_of_dvd ⟨B, hB⟩ hφH0) (not_lt.1 fun hlt => ?_)
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hB
    exact hφH0 hB
  have hdeg : φ.natDegree = (minpoly H θ).natDegree + B.natDegree := by
    rw [← hnat, hB, natDegree_mul (minpoly.ne_zero hint) hB0]
  have hpos := minpoly.natDegree_pos hint
  set W := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring
  have hW := Valuation.isEquiv_valuation_valuationSubring (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0)
  have harch : ∀ e y : HahnSeries ℝ κ, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun e y he hy => by
    rw [← map_one W.valuation, ← hW.lt_iff_lt, map_one] at he
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy)) he
    refine ⟨n, ?_⟩
    rw [← map_pow, ← hW.lt_iff_lt, map_pow]
    exact hn
  have hlim : ∀ c : H, IsValuationLimit L W (algebraMap H (HahnSeries ℝ κ) c) := fun c =>
    henselizationOver_le_valuationClosure (F := L) W harch
      ((IntermediateField.mem_restrictScalars k).1 c.2)
  refine (h.limitData hx).false_of_map_eq_mul W (fun a b hab => ?_)
    (fun δ hδ => T3LimitStepRF.exists_const_lt (ν := evalValuation L x)
      (fun a δ' ha hδ' => exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hδ') ha) hδ)
    (A := (minpoly H θ).map (algebraMap H (HahnSeries ℝ κ)))
    (B := B.map (algebraMap H (HahnSeries ℝ κ)))
    (fun n => by rw [coeff_map]; exact hlim _) (fun n => by rw [coeff_map]; exact hlim _)
    (by rw [natDegree_map]; exact hlt) (by rw [natDegree_map]; omega)
    (by rw [← hmapΩ, hB, Polynomial.map_mul])
  change absVal (aeval x (C a)) < absVal (aeval x (C b))
  rw [aeval_C, aeval_C]
  exact hW.lt_iff_lt.2 hab

end IsEssentialLimitStep

end Singularity.Charts
