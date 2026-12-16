/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.FlowFamilyLaw

/-!
# Pole divisibility of scaled series

Let `C` be a chart with ring `R`, `a` a tuple, `v ∈ R` with `|v| < 1` and `d_e ∈ R`, with `s = Σ_e d_e (v a_{i₀})^e` a small sum. If every tail of `s` divided by the matching power of `v` lies in `H(C, a)`, and `s / μ ∈ H(C, a)` for a monomial `μ` of `C`, then each scaled coefficient `v^e d_e / μ` lies in `R`. For a monomial chart (`IsMonomialChart`) and a Gauss tuple `a` of radius `1`, this is the pole divisibility step of the tight form of `C♭`. It is recorded here as the hypothesis `Charts.IsPoleDivisible C a`, which the scaled-coefficient step of the tight descent takes. The proof (a point of `R` moving one `z_i`, a point of `H(C, a)` sending `a` to a fresh Gauss tuple, and induction on the exponents of `μ`) is owed as `pole_div_mem`.

## Main definitions and results

* `Charts.IsPoleDivisible`: the pole divisibility of `(C, a)`.
* `Charts.pow_mul_div_one_mem_ring`: the statement at `μ = 1` holds for every chart, since `v, d_e ∈ R`.
* `Charts.z_mul_div_z_mem_ring`: for `s = z_i ε` with `ε ∈ R` and `μ = z_i`, the conclusion `s / μ ∈ R` holds, so the statement is not empty on such sums.
* `Charts.inv_z_not_mem_chartHensel`: for a regular local chart and `|a| ≤ 1`, `1 / z_i ∉ H(C, a)`, so a pole of `s / μ` is not allowed by the hypotheses.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **Pole divisibility of `(C, a)`.** For every index `i₀`, every `v ∈ R` with `|v| < 1` and coefficients `d_e ∈ R` with `s = Σ_e d_e (v a_{i₀})^e` a small sum, and every monomial `μ` of `C`: if each tail `(s - Σ_{e < E} d_e (v a_{i₀})^e) / v^E` lies in `H(C, a)` and `s / μ ∈ H(C, a)`, then `v^e d_e / μ ∈ R` for every `e`. For a monomial chart (`IsMonomialChart`) and a Gauss tuple `a` of radius `1` this is owed as `pole_div_mem`; the tight descent takes it as a hypothesis until then. -/
def IsPoleDivisible (C : Chart k κ) {N : ℕ} (a : Fin N → Ω) : Prop :=
  ∀ (i₀ : Fin N) {v : Ω}, v ∈ C.ring → absVal v < 1 → ∀ {d : ℕ → Ω}, (∀ e, d e ∈ C.ring) →
    ∀ (hs : IsSmall fun e => d e * (v * a i₀) ^ e) {μ : Ω}, IsMonomial C μ →
      (∀ E : ℕ, (hs.family.hsum - ∑ e ∈ Finset.range E, d e * (v * a i₀) ^ e) / v ^ E ∈
        chartHensel C a) →
      hs.family.hsum / μ ∈ chartHensel C a → ∀ e, v ^ e * d e / μ ∈ C.ring

/-- At `μ = 1` the conclusion of `Charts.IsPoleDivisible` holds for every chart: `v^e d_e ∈ R`. -/
theorem pow_mul_div_one_mem_ring (C : Chart k κ) {v : Ω} (hv : v ∈ C.ring) {d : ℕ → Ω}
    (hd : ∀ e, d e ∈ C.ring) (e : ℕ) : v ^ e * d e / 1 ∈ C.ring := by
  rw [div_one]
  exact C.ring.mul_mem (C.ring.pow_mem hv e) (hd e)

/-- For `s = z_i ε` with `ε ∈ R` and `μ = z_i`, the conclusion `s / μ ∈ R` of `Charts.IsPoleDivisible` (at `d_0 = s` and `d_e = 0` for `e > 0`) holds. -/
theorem z_mul_div_z_mem_ring {L : IntermediateField k Ω} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (i : Fin C.r) {ε : Ω} (hε : ε ∈ C.ring) :
    C.z i * ε / C.z i ∈ C.ring := by
  rwa [mul_div_cancel_left₀ _ (hC.z_ne_zero i)]

/-- For a regular local chart `C` and `|a| ≤ 1`, `1 / z_i ∉ H(C, a)`, since `H(C, a) ⊆ 𝒪` and `|1 / z_i| > 1`. So for `s = 1` and `μ = z_i` the hypothesis `s / μ ∈ H(C, a)` of `Charts.IsPoleDivisible` fails, as its conclusion `1 / z_i ∈ R` does. -/
theorem inv_z_not_mem_chartHensel {L : IntermediateField k Ω} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω} (ha : ∀ i, absVal (a i) ≤ 1)
    (i : Fin C.r) : 1 / C.z i ∉ chartHensel C a := by
  intro h
  have hD : Subring.closure ((C.ring : Set Ω) ∪ Set.range a) ≤ (absVal (κ := κ)).integer :=
    Subring.closure_le.2 (Set.union_subset
      (fun f hf => absVal_le_one_of_mem_localRing hC.model.2.2.2 hf)
      (by rintro _ ⟨i, rfl⟩; exact ha i))
  have h1 : absVal (1 / C.z i) ≤ 1 := hensClosure_le_integer hD h
  have hz := hC.absVal_z_lt_one i
  have hz0 : absVal (C.z i) ≠ 0 := by simpa using hC.z_ne_zero i
  rw [map_div₀, map_one] at h1
  exact absurd hz (not_lt.2 ((div_le_one₀ (pos_iff_ne_zero.2 hz0)).1 h1))

end Singularity.Charts
