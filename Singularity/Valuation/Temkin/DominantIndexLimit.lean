/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DominantIndexPower

/-!
# The finite set of crossings and the passage to the limit

This file proves two pieces of real arithmetic from Volume 5, Section 4.5, of the handbook.

The first piece is the finite set `E_h` of Lemma 4.5.9, part 2. For a finite set `S` of indices and real numbers `ψ_j`, the functions `ρ ↦ ψ_j + jρ` are lines with distinct slopes. Two of them meet in at most one point. So there is a finite set `E` of real numbers such that for `ρ ∉ E` the values `ψ_j + jρ`, `j ∈ S`, are pairwise different, and the least value is attained at exactly one index. The least value `m_h(ρ)` is strictly increasing in `ρ` when each index is at least `1`.

The second piece is the passage to the limit `Λ` in Lemma 4.5.10. The proof of the handbook finds one real number `ρ < Λ` with `φ_i < φ_k + (k - i)ρ`. Then `φ_i + iΛ < φ_k + kΛ`, because `k - i > 0`. The file combines this step with `Singularity.exists_eq_pow_of_isMin` and `Singularity.exists_pow_dominant_index_window`.

## Main results

* `Singularity.exists_finset_line_values_ne`: the finite set `E` off which the values `ψ_j + jρ` are pairwise different.
* `Singularity.exists_finset_unique_min_line`: off the same finite set, the least value of `ψ_j + jρ` on a nonempty set `S` is attained at exactly one index.
* `Singularity.line_min_lt_of_lt`: if `j₀` gives the least value at `ρ`, each index is at least `1`, and `ρ < ρ'`, then `ψ_{j₀} + j₀ρ < ψ_j + jρ'` for each `j ∈ S`. So the minimum `m_h` is strictly increasing.
* `Singularity.add_mul_lt_of_lt_add_mul`: if `i < k`, `ρ < Λ` and `φ_i < φ_k + (k - i)ρ`, then `φ_i + iΛ < φ_k + kΛ`.
* `Singularity.forall_lt_of_near`: the hypothesis of Lemma 4.5.10 at `Λ` from the inequality at one `ρ < Λ` for each pair of indices.
* `Singularity.exists_eq_pow_of_isMin_of_near` and `Singularity.exists_pow_dominant_index_window_of_near`: the conclusions of Lemmas 4.5.10 and 4.5.11 from the inequality at one `ρ < Λ` for each pair of indices.

## The proof

Let `E` be the image of `S × S` under `(j, j') ↦ (ψ_{j'} - ψ_j) / (j - j')`. If `j ≠ j'` and `ψ_j + jρ = ψ_{j'} + j'ρ`, then `ρ = (ψ_{j'} - ψ_j) / (j - j')`, so `ρ ∈ E`. Off `E`, a minimum of `ψ_j + jρ` on `S` is strictly smaller than each other value. For the passage to the limit, `(k - i)ρ < (k - i)Λ`, and so `φ_i < φ_k + (k - i)Λ`.

## What is not proved

* The link to the valuation of `F` is not proved here. The file does not prove that `ν(h(c) - h(x)) = m_h(ν(x - c))` for `ν(x - c) ∉ E`, and it does not prove part 1 of Lemma 4.5.9.
* The choice of the element `c ∈ K` in the proof of Lemma 4.5.10 is not proved here. The existence of `ρ < Λ` with `φ_i < φ_k + (k - i)ρ` is a hypothesis.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 5, Chapter 4, Section 4.5, Lemmas 4.5.9, 4.5.10 and 4.5.11.
-/

namespace Singularity

/-- **The finite set `E_h`** (Volume 5, Lemma 4.5.9, part 2, of the handbook). For a finite set `S` of indices and real numbers `ψ_j`, there is a finite set `E` of real numbers such that for `ρ ∉ E` the values `ψ_j + jρ`, `j ∈ S`, are pairwise different. -/
theorem exists_finset_line_values_ne (S : Finset ℕ) (ψ : ℕ → ℝ) :
    ∃ E : Finset ℝ, ∀ ρ ∉ E, ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → ψ j + j * ρ ≠ ψ j' + j' * ρ := by
  classical
  refine ⟨(S ×ˢ S).image fun q => (ψ q.2 - ψ q.1) / ((q.1 : ℝ) - q.2), ?_⟩
  intro ρ hρ j hj j' hj' hne heq
  apply hρ
  rw [Finset.mem_image]
  refine ⟨(j, j'), Finset.mem_product.mpr ⟨hj, hj'⟩, ?_⟩
  have hd : (j : ℝ) - j' ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  show (ψ j' - ψ j) / ((j : ℝ) - j') = ρ
  rw [div_eq_iff hd]
  linarith

/-- **One index of the minimum off `E_h`** (Volume 5, Lemma 4.5.9, part 2, of the handbook). There is a finite set `E` of real numbers such that for `ρ ∉ E` and a nonempty set `S`, one index `j ∈ S` gives a value `ψ_j + jρ` that is strictly smaller than the value at each other index of `S`. -/
theorem exists_finset_unique_min_line (S : Finset ℕ) (ψ : ℕ → ℝ) :
    ∃ E : Finset ℝ, ∀ ρ ∉ E, S.Nonempty →
      ∃ j ∈ S, ∀ j' ∈ S, j' ≠ j → ψ j + j * ρ < ψ j' + j' * ρ := by
  obtain ⟨E, hE⟩ := exists_finset_line_values_ne S ψ
  refine ⟨E, fun ρ hρ hne => ?_⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun j => ψ j + j * ρ) hne
  exact ⟨j, hj, fun j' hj' hne' =>
    lt_of_le_of_ne (hmin j' hj') (hE ρ hρ j hj j' hj' (Ne.symm hne'))⟩

/-- **The minimum `m_h` is strictly increasing** (Volume 5, Lemma 4.5.9, part 2, of the handbook). Let each index of `S` be at least `1`, let `j₀ ∈ S` give the least value of `ψ_j + jρ` on `S`, and let `ρ < ρ'`. Then `ψ_{j₀} + j₀ρ < ψ_j + jρ'` for each `j ∈ S`. -/
theorem line_min_lt_of_lt (S : Finset ℕ) (ψ : ℕ → ℝ) (hS : ∀ j ∈ S, 1 ≤ j) {ρ ρ' : ℝ}
    (h : ρ < ρ') {j₀ : ℕ} (hmin : ∀ j ∈ S, ψ j₀ + j₀ * ρ ≤ ψ j + j * ρ) :
    ∀ j ∈ S, ψ j₀ + j₀ * ρ < ψ j + j * ρ' := by
  intro j hj
  have hj1 := hS j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hlt : (j : ℝ) * ρ < j * ρ' := mul_lt_mul_of_pos_left h hj0
  linarith [hmin j hj]

/-- **The passage to the limit** (Volume 5, Lemma 4.5.10, of the handbook). If `i < k`, `ρ < Λ` and `φ_i < φ_k + (k - i)ρ`, then `φ_i + iΛ < φ_k + kΛ`. -/
theorem add_mul_lt_of_lt_add_mul {φk φi Λ ρ : ℝ} {i k : ℕ} (hik : i < k) (hρ : ρ < Λ)
    (h : φi < φk + ((k : ℝ) - i) * ρ) : φi + i * Λ < φk + k * Λ := by
  have h1 : (i : ℝ) < k := by exact_mod_cast hik
  have h2 : ((k : ℝ) - i) * ρ < ((k : ℝ) - i) * Λ := mul_lt_mul_of_pos_left hρ (sub_pos.mpr h1)
  linarith

/-- The hypothesis of `Singularity.exists_eq_pow_of_isMin` at `Λ` from the inequality at one `ρ < Λ` for each pair of indices. This is the last step of the proof of Volume 5, Lemma 4.5.10, of the handbook. -/
theorem forall_lt_of_near {p : ℕ} (S : Finset ℕ) (φ : ℕ → ℝ) (Λ : ℝ)
    (H' : ∀ k ∈ S, ∀ i, 0 < i → i < k → ¬ p ∣ k.choose i →
      i ∈ S ∧ ∃ ρ < Λ, φ i < φ k + ((k : ℝ) - i) * ρ) :
    ∀ k ∈ S, ∀ i, 0 < i → i < k → ¬ p ∣ k.choose i → i ∈ S ∧ φ i + i * Λ < φ k + k * Λ := by
  intro k hk i hi0 hik hpk
  obtain ⟨hiS, ρ, hρ, h⟩ := H' k hk i hi0 hik hpk
  exact ⟨hiS, add_mul_lt_of_lt_add_mul hik hρ h⟩

/-- **Volume 5, Lemma 4.5.10, the index is a power of `p`**, of the handbook, with the inequality at one `ρ < Λ` for each pair of indices as the hypothesis. Each index where `k ↦ φ_k + kΛ` has its minimum on `S` is a power of `p`. -/
theorem exists_eq_pow_of_isMin_of_near {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (φ : ℕ → ℝ)
    (Λ : ℝ) (hS : ∀ k ∈ S, 1 ≤ k)
    (H' : ∀ k ∈ S, ∀ i, 0 < i → i < k → ¬ p ∣ k.choose i →
      i ∈ S ∧ ∃ ρ < Λ, φ i < φ k + ((k : ℝ) - i) * ρ)
    {kstar : ℕ} (hk : kstar ∈ S) (hmin : ∀ k ∈ S, φ kstar + kstar * Λ ≤ φ k + k * Λ) :
    ∃ a, kstar = p ^ a :=
  exists_eq_pow_of_isMin hp S φ Λ hS (forall_lt_of_near S φ Λ H') hk hmin

/-- **Volume 5, Lemma 4.5.11, the window**, of the handbook, with the inequality at one `ρ < Λ` for each pair of indices as the hypothesis. There is a power `p^a ∈ S` and a number `κ > 0` such that for each `μ` in `(Λ - κ, Λ)` the index `p^a` gives the strictly least value of `φ_k + kμ` on `S`. -/
theorem exists_pow_dominant_index_window_of_near {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (φ : ℕ → ℝ) (Λ : ℝ) (hne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k)
    (H' : ∀ k ∈ S, ∀ i, 0 < i → i < k → ¬ p ∣ k.choose i →
      i ∈ S ∧ ∃ ρ < Λ, φ i < φ k + ((k : ℝ) - i) * ρ) :
    ∃ a, p ^ a ∈ S ∧ ∃ κ > 0, ∀ μ, Λ - κ < μ → μ < Λ → ∀ k ∈ S, k ≠ p ^ a →
      φ (p ^ a) + ((p ^ a : ℕ) : ℝ) * μ < φ k + k * μ :=
  exists_pow_dominant_index_window hp S φ Λ hne hS (forall_lt_of_near S φ Λ H')

end Singularity
