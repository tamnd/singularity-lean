/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Bridge
import Singularity.Monomialization.Abhyankar.ValueGroup
import Singularity.Monomialization.Main.Dichotomy
import Singularity.Monomialization.Thick.Discrete

/-!
# Divisorial valuations are thick

Proposition 18.4.5 of Volume 10: let `K/k` be a function field of transcendence degree `n ≥ 1`
and `v` a nontrivial valuation of `K`, trivial on `k`, with `s(v) = n - 1`. Then `v` is discrete
of rank one, and it is thick.

This file proves the proposition in the big field `Ω = HahnSeries ℝ κ` of Part IV, for a
subfield `L` of `Ω` finitely generated over a perfect field `k` of characteristic `p`, with the
absolute value of `Ω`. The handbook states it over an F-finite field `k` for an abstract
valuation, and proves thickness through Cohen's structure theorem for the completion; that
general form is in `Singularity.Flows.DivisorialFFinite`, by a reduction to Proposition 17.6.2(b).

The proof is the first paragraph of the proof in the handbook. Since `|·|` is nontrivial on `L`,
`rr(L) ≥ 1`, and Abhyankar's inequality `rr(L) + s(L) ≤ n` gives `rr(L) = 1`, so the corank
of `L` is `0`. The value group of a subfield of corank `0` has a basis (Theorem 4.3.2, the
equality case), here one element, so `|L^×|` is cyclic. Thickness then follows from
Proposition 16.4.3, which for a discrete absolute value says that `L` is thick exactly when
`s + 1 = n`.

## Main results

* `Singularity.Monomialization.ratRank_eq_one_of_residueTrdeg_add_one_eq`: `rr(L) = 1` and
  the corank of `L` is `0`.
* `Singularity.Monomialization.exists_absVal_zpow_of_residueTrdeg_add_one_eq`: the absolute
  value of `L` is discrete of rank one.
* `Singularity.Monomialization.isThickValuation_of_residueTrdeg_add_one_eq`: Proposition
  18.4.5, the valuation of `L` is thick for every finite `p`-basis.
* `Singularity.Monomialization.hasBoundedDerivations_of_residueTrdeg_add_one_eq`: Proposition
  18.4.5, `L` has bounded derivations.
-/

universe u

namespace Singularity.Monomialization

open Charts Submodule Singularity.Algebra
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- Proposition 18.4.5 of Volume 10, the rank: if the absolute value of a finitely generated
subfield `L` of `Ω` is nontrivial and `s(L) + 1 = trdeg_k L`, then `rr(L) = 1` and the corank
of `L` is `0`, by Abhyankar's inequality. -/
theorem ratRank_eq_one_of_residueTrdeg_add_one_eq (hL : L.FG) {π : L}
    (hπ0 : 0 < absVal (π : HahnSeries ℝ κ)) (hπ1 : absVal (π : HahnSeries ℝ κ) < 1)
    (hs : (residueTrdeg L).toNat + 1 = (Algebra.trdeg k L).toNat) :
    (ratRank L).toNat = 1 ∧ corank L = 0 := by
  obtain ⟨hrr, -, hle⟩ := ratRank_add_residueTrdeg_le hL
  have h1 := one_le_toNat_ratRank hπ0 hπ1 hrr
  refine ⟨by omega, ?_⟩
  unfold corank
  omega

/-- Proposition 18.4.5 of Volume 10, discreteness: if the absolute value of a finitely generated
subfield `L` of `Ω` is nontrivial and `s(L) + 1 = trdeg_k L`, then it is discrete of rank one:
there is `ϖ ∈ L` with `0 < |ϖ| < 1` such that every `|x|`, `x ∈ L^×`, is an integer power of
`|ϖ|`. -/
theorem exists_absVal_zpow_of_residueTrdeg_add_one_eq (hL : L.FG) {π : L}
    (hπ0 : 0 < absVal (π : HahnSeries ℝ κ)) (hπ1 : absVal (π : HahnSeries ℝ κ) < 1)
    (hs : (residueTrdeg L).toNat + 1 = (Algebra.trdeg k L).toNat) :
    ∃ ϖ : L, 0 < absVal (ϖ : HahnSeries ℝ κ) ∧ absVal (ϖ : HahnSeries ℝ κ) < 1 ∧
      ∀ x : L, x ≠ 0 → ∃ n : ℤ,
        absVal (x : HahnSeries ℝ κ) = absVal (ϖ : HahnSeries ℝ κ) ^ n := by
  obtain ⟨hr, h0⟩ := ratRank_eq_one_of_residueTrdeg_add_one_eq hL hπ0 hπ1 hs
  obtain ⟨x, hx, hli, hspan⟩ := exists_basis_valueGroup hL h0
  set i0 : Fin (ratRank L).toNat := ⟨0, by omega⟩
  have hsub : span ℤ (Set.range fun i => (x i).order) ≤ span ℤ {(x i0).order} :=
    span_le.2 (Set.range_subset_iff.2 fun i => by
      rw [show i = i0 from Fin.ext (by omega)]
      exact subset_span rfl)
  set y : L := ⟨x i0, (hx i0).1⟩
  have hy : (y : HahnSeries ℝ κ) ≠ 0 := (hx i0).2
  have hkey : ∀ z : L, z ≠ 0 → ∃ n : ℤ,
      absVal (z : HahnSeries ℝ κ) = absVal (y : HahnSeries ℝ κ) ^ n := by
    intro z hz
    have hz' : (z : HahnSeries ℝ κ) ≠ 0 := fun h => hz (Subtype.ext h)
    obtain ⟨n, hn⟩ := mem_span_singleton.1 (hsub (hspan _ z.2 hz'))
    refine ⟨n, ?_⟩
    rw [absVal_of_ne_zero hz', absVal_of_ne_zero hy, ← Real.toNNReal_zpow (Real.exp_pos _).le,
      ← Real.rpow_intCast, ← Real.exp_mul, ← hn]
    congr 2
    show -(n • (x i0).order) = -(x i0).order * n
    rw [zsmul_eq_mul]
    ring
  have hπ : π ≠ 0 := by
    rintro rfl
    simp at hπ0
  have hy0 : 0 < absVal (y : HahnSeries ℝ κ) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy)
  have hy1 : absVal (y : HahnSeries ℝ κ) ≠ 1 := fun h1 => by
    obtain ⟨m, hm⟩ := hkey π hπ
    rw [hm, h1, one_zpow] at hπ1
    exact lt_irrefl _ hπ1
  rcases lt_or_gt_of_ne hy1 with h | h
  · exact ⟨y, hy0, h, hkey⟩
  · have hinv : absVal ((y⁻¹ : L) : HahnSeries ℝ κ) = (absVal (y : HahnSeries ℝ κ))⁻¹ := by
      rw [IntermediateField.coe_inv, map_inv₀]
    refine ⟨y⁻¹, hinv ▸ inv_pos.2 hy0, hinv ▸ inv_lt_one_of_one_lt₀ h, fun z hz => ?_⟩
    obtain ⟨n, hn⟩ := hkey z hz
    exact ⟨-n, by rw [hn, hinv, inv_zpow', neg_neg]⟩

/-- **Proposition 18.4.5** of Volume 10 (divisorial valuations are thick), in the big field
`Ω = κ((t^ℝ))` over a perfect field `k` of characteristic `p`: let `L ⊆ Ω` be finitely generated
over `k`, of transcendence degree `n`, with a nontrivial absolute value and `s(L) = n - 1`. Then
the valuation of `L` is thick (Definition 16.4.1) for every finite `p`-basis `B` of `L` over
`k`. The absolute value is discrete of rank one by
`exists_absVal_zpow_of_residueTrdeg_add_one_eq`, and Proposition 16.4.3 gives thickness. -/
theorem isThickValuation_of_residueTrdeg_add_one_eq {p : ℕ} [Fact p.Prime] [CharP k p]
    [PerfectField k] (hL : L.FG) {B : Finset L} (hB : IsPBasis k p B) {π : L}
    (hπ0 : 0 < absVal (π : HahnSeries ℝ κ)) (hπ1 : absVal (π : HahnSeries ℝ κ) < 1)
    (hs : (residueTrdeg L).toNat + 1 = (Algebra.trdeg k L).toNat) :
    IsThickValuation L p B := by
  obtain ⟨ϖ, h0, h1, hcyc⟩ := exists_absVal_zpow_of_residueTrdeg_add_one_eq hL hπ0 hπ1 hs
  exact (isThickValuation_iff_residueTrdeg_add_one_eq L hL hB ϖ h0 h1 hcyc).2 hs

/-- **Proposition 18.4.5** of Volume 10 (divisorial valuations are thick), in the form of
bounded derivations (Definition 17.1.1), in the big field `Ω` over a perfect field `k` of
characteristic `p`: a finitely generated subfield `L ⊆ Ω` with a nontrivial absolute value and
`s(L) + 1 = trdeg_k L` has bounded derivations. A separating transcendence basis is a finite
`p`-basis, and Theorem 16.4.2 turns its thickness into bounded derivations. -/
theorem hasBoundedDerivations_of_residueTrdeg_add_one_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectField k] (hL : L.FG) {π : L}
    (hπ0 : 0 < absVal (π : HahnSeries ℝ κ)) (hπ1 : absVal (π : HahnSeries ℝ κ) < 1)
    (hs : (residueTrdeg L).toNat + 1 = (Algebra.trdeg k L).toNat) :
    HasBoundedDerivations L := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hπ : (π : HahnSeries ℝ κ) ≠ 0 := fun h => by simp [h] at hπ0
  obtain ⟨s, hs', hsep⟩ :=
    exists_isSeparatingBasisIn ⟨hL, π, π.2, (Valuation.ne_zero_iff _).2 hπ, hπ1.ne⟩
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → L))) L := by
    rw [Subtype.range_coe_subtype]
    exact hsep
  have hB := Singularity.Algebra.isPBasis_of_algebraicIndependent (p := p) hs'.1
  exact (isThick_iff_isThickValuation hB).2
    (isThickValuation_of_residueTrdeg_add_one_eq hL hB hπ0 hπ1 hs)

end Singularity.Monomialization
