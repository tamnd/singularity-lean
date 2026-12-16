/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaExpansion

/-!
# Bounded power series expansions of the chart tower

The push of route Θ reads the chart tower through `ChartTowerθ.HasLaurentExpansion`, which asks for one Laurent series in `s`, with coefficients bounded by `|f|`, on Gauss tuples of radius `t ∈ (1, ρ]` and on the region of each outer patch. A tower whose values over the inclusion are one convergent power series on the whole polydisc `|s| ≤ ρ` gives this, as soon as the coefficients are bounded by `|f|`: the Laurent coefficients are the power series coefficients on tuples with non-negative entries, and `0` elsewhere. The bound holds when the tower does not raise absolute values at one Gauss tuple of radius `1`, since there the value is at least every term.

## Main definitions and results

* `Charts.powerToLaurent`: the coefficients of a power series in `e` variables, as the coefficients of a Laurent series.
* `Charts.tendsto_laurentSum_of_tendsto_sum`: a convergent power series is a convergent Laurent series with these coefficients.
* `Charts.ChartTowerθ.HasBoundedExpansion`: over the inclusion, the tower is a convergent power series on `|s| ≤ ρ`, with coefficients bounded by `|f|` that are limits of elements of `L(a)`.
* `Charts.ChartTowerθ.HasExpansion.hasBoundedExpansion`: an expansion gives a bounded expansion when the tower does not raise absolute values at a Gauss tuple of radius `1`.
* `Charts.ChartTowerθ.HasBoundedExpansion.hasLaurentExpansion`: a bounded expansion is a Laurent expansion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The coefficients `b` of a power series in `e` variables, as the coefficients of a Laurent series: `b` at tuples with non-negative entries, and `0` at the others. -/
noncomputable def powerToLaurent {e : ℕ} (b : (Fin e → ℕ) → Ω) : (Fin e → ℤ) → Ω := fun n =>
  if ∀ i, 0 ≤ n i then b fun i => (n i).toNat else 0

theorem powerToLaurent_natCast {e : ℕ} (b : (Fin e → ℕ) → Ω) (m : Fin e → ℕ) :
    powerToLaurent b (fun i => (m i : ℤ)) = b m := by
  simp [powerToLaurent]

/-- A power series `Σ_n b_n s^n` that converges to `v` along finite sets of exponents in `ℕ^e` converges to `v` as the Laurent series with coefficients `powerToLaurent b`. -/
theorem tendsto_laurentSum_of_tendsto_sum {e : ℕ} {s : Fin e → Ω} {b : (Fin e → ℕ) → Ω} {v : Ω}
    (hv : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
      absVal (v - ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
      absVal (v - ∑ n ∈ M', powerToLaurent b n * ∏ i, s i ^ n i) < ε := by
  classical
  intro ε hε
  obtain ⟨M, hM⟩ := hv ε hε
  let ι : (Fin e → ℕ) → (Fin e → ℤ) := fun m i => (m i : ℤ)
  have hι : Function.Injective ι := fun m m' h => funext fun i => by
    simpa [ι] using congrFun h i
  refine ⟨M.image ι, fun M' hM' => ?_⟩
  have hg : ∀ n ∈ M', n ∉ Set.range ι → powerToLaurent b n * ∏ i, s i ^ n i = 0 := by
    intro n _ hn
    have h : ¬ ∀ i, 0 ≤ n i := fun h =>
      hn ⟨fun i => (n i).toNat, funext fun i => Int.toNat_of_nonneg (h i)⟩
    simp [powerToLaurent, h]
  rw [← Finset.sum_preimage ι M' hι.injOn (fun n => powerToLaurent b n * ∏ i, s i ^ n i) hg]
  have hpre : ∑ m ∈ M'.preimage ι hι.injOn, powerToLaurent b (ι m) * ∏ i, s i ^ ι m i =
      ∑ m ∈ M'.preimage ι hι.injOn, b m * ∏ i, s i ^ m i :=
    Finset.sum_congr rfl fun m _ => by simp only [ι, powerToLaurent_natCast, zpow_natCast]
  rw [hpre]
  exact hM _ fun m hm => Finset.mem_preimage.2 (hM' (Finset.mem_image_of_mem ι hm))

/-- **Bounded expansions.** Over the inclusion, the tower is a convergent power series in `s` on `|s| ≤ ρ`, with coefficients bounded by `|f|` that are limits of elements of `L(a)`. -/
def ChartTowerθ.HasBoundedExpansion {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (T : ChartTowerθ L a ϑ Θ) : Prop :=
  ∀ f : chartHenselSubring T.H.C a, ∃ b : (Fin e → ℕ) → Ω,
    (∀ n, absVal (b n) ≤ absVal (f : Ω)) ∧
    (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple L a, absVal (b n - y) < ε) ∧
    ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ T.ρ) → ∀ ε : ℝ≥0, 0 < ε →
      ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f -
          ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε

/-- If the tower has an expansion and does not raise absolute values at a Gauss tuple `s₁` of radius `1` over `L(a)`, then the coefficients of the expansion are bounded by `|f|`: at `s₁` the value is at least every term `|b_n|`. -/
theorem ChartTowerθ.HasExpansion.hasBoundedExpansion {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)}
    {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) {s₁ : Fin e → Ω}
    (hs₁ : IsGaussTuple (adjoinTuple L a) s₁ fun _ => 1)
    (hle : ∀ f : chartHenselSubring T.H.C a,
      absVal (T.eval (chartHenselSubring T.H.C' a).subtype s₁ f) ≤ absVal (f : Ω)) :
    T.HasBoundedExpansion := by
  intro f
  obtain ⟨b, -, hcl, hsum⟩ := hT f
  refine ⟨b, fun n => ?_, hcl, hsum⟩
  have h := (hs₁.absVal_of_tendsto_sum hcl
    (hsum s₁ fun i => (hs₁.absVal_eq i).trans_le T.one_lt_ρ.le)).1 n
  rw [one_pow, mul_one] at h
  exact h.trans (hle f)

/-- **A bounded expansion is a Laurent expansion.** The Laurent coefficients are `powerToLaurent b`. Gauss tuples of radius `t ≤ ρ` and the regions of the outer patches lie in the polydisc `|s| ≤ ρ`, where the power series converges. -/
theorem ChartTowerθ.HasBoundedExpansion.hasLaurentExpansion {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)}
    {T : ChartTowerθ L a ϑ Θ} (hT : T.HasBoundedExpansion) : T.HasLaurentExpansion := by
  intro f
  obtain ⟨b, hbf, hcl, hsum⟩ := hT f
  refine ⟨powerToLaurent b, fun n => ?_, fun n ε hε => ?_, fun t _ ht s hs => ?_,
    fun t _ ht i₀ s _ hs => ?_⟩
  · unfold powerToLaurent
    split_ifs
    · exact hbf _
    · rw [map_zero]
      exact zero_le
  · unfold powerToLaurent
    split_ifs
    · exact hcl _ ε hε
    · exact ⟨0, zero_mem _, by rwa [sub_zero, map_zero]⟩
  · exact tendsto_laurentSum_of_tendsto_sum (hsum s fun i => (hs.absVal_eq i).trans_le ht)
  · exact tendsto_laurentSum_of_tendsto_sum (hsum s fun j => (hs j).trans ht)

end Singularity.Charts
