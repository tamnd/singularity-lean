/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisExistence
import Singularity.Monomialization.Main.CoefficientBound
import Singularity.Monomialization.PBasis.Infinite
import Singularity.Monomialization.Thick.PPowerCriterion
import Singularity.Monomialization.Wild.PRootExpansion

/-!
# Log-dual derivations detect `p`-th powers

A step towards the inside case of Statement 16.6.4 of Volume 10 of the handbook, over a perfect field `k` of characteristic `p`, in the big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed. Let `C` be a regular local chart of a field `l ⊆ Ω` over `k`, for instance a monomial chart, with coordinates `z_j` and log-dual derivations `d_j` (Lemma 13.3.6). Then for every `a ∈ l`,

`dist(a, l^p) ≤ max_j |d_j(a)|`.

This is the first inequality of Theorem 16.4.6 without a thickness constant: a chart gives it with the constant `1`. The second inequality of Theorem 16.4.6 needs thickness and is not used here.

## Proof

Let `0 < ϱ ≤ dist(a, l^p)`, write `L = k l^p` and `L(T)` for the field that `T ⊆ l` generates over `L`, and let `μ > 1`. We build, one coordinate at a time, a `p`-independent set `{a} ∪ Y` with `L(a, Y) = L(a, z)`, such that every `k`-derivation `D` of `l` with `D(a) = 1` and `D(Y) = 0` has `|D(z_j)| ϱ ≤ μ^N |z_j|`, with `N` depending only on `p` and the number of coordinates.

* At the bottom, `t ∈ L(a)` has an expansion `t = ∑_j c_j (a - h)^j` with `c_j, h ∈ L` almost orthogonal (`exists_expansion_almostOrthogonal`). Since `k` is perfect, `h` is a `p`-th power, so `|a - h| ≥ ϱ`, and `D` kills `c_j` and `h`, so `|D(t)| ϱ ≤ max_j |c_j| |a - h|^(j-1) ϱ ≤ μ^(p-1) |t|`.
* At a coordinate `z ∉ E = L(a, z_1, ..., z_m)`, an element `t ∈ E(z)` has an almost orthogonal expansion `t = ∑_j c_j (z - h)^j` around a centre `h ∈ E`, and `y = z - h` joins `Y`. Then `D(t) = ∑_j D(c_j) y^j`, and the bound for the `c_j ∈ E` gives the bound for `t`.

Then `{a} ∪ Y` is a `p`-basis, so a `D` with `D(a) = 1` and `D(Y) = 0` exists, and Lemma 13.3.6 gives `1 = D(a) = ∑_j ν_j⁻¹ d_j(a) D(z_j)`, with `|z_j| ≤ |ν_j|`. So `ϱ ≤ μ^N max_j |d_j(a)|`, and `μ → 1` gives the bound.

## Main results

* `exists_pIndependent_derivation_bound`: the tower, by induction on the set of coordinates.
* `pPowerDistance_le_sup_logDual`: `dist(a, l^p) ≤ max_j |d_j(a)|` for a regular local chart over a perfect field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial Singularity.Algebra

open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- The coordinates of a regular local chart have `|z_j| ≤ |ν_j|`: equality for a monomial coordinate, and `|z_j| ≤ 1` otherwise. -/
theorem absVal_coordIn_le_normalizerIn (hC : IsRegularLocalChart L C) (m : C.Idx) :
    absVal (C.coord m) ≤ absVal (C.normalizer m) := by
  rcases m with i | j | j
  · exact le_rfl
  · simpa [Chart.coord, Chart.normalizer] using (hC.absVal_y_lt_one j).le
  · simpa [Chart.coord, Chart.normalizer] using hC.model.absVal_le_one (hC.w_mem j)

end IsRegularLocalChart

variable {l : IntermediateField k (HahnSeries ℝ κ)} {p : ℕ} [Fact p.Prime] [CharP k p]
  [PerfectField k]

/-- The elements of `L(∅) = k l^p` are `p`-th powers, over a perfect field `k`. -/
theorem exists_pow_eq_of_mem_adjoin_empty {x : l}
    (hx : x ∈ IntermediateField.adjoin (pSubring (K := l) k p) ((∅ : Finset l) : Set l)) :
    ∃ b : l, b ^ p = x := by
  have : CharP l p := charP_of_injective_algebraMap (algebraMap k l).injective p
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact exists_pow_eq_of_mem_pSubring (k := k) y.2

omit [Fact p.Prime] [PerfectField k] in
/-- A `k`-derivation of `l` kills the `p`-th powers. -/
theorem derivation_pow_char (D : Derivation k l l) (b : l) : D (b ^ p) = 0 := by
  have : CharP l p := charP_of_injective_algebraMap (algebraMap k l).injective p
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [Fact p.Prime] [CharP k p] [PerfectField k] in
/-- `dist(a, l^p) ≤ |a - b^p|`. -/
theorem pPowerDistance_le (a b : l) :
    pPowerDistance l p a ≤ absVal ((a - b ^ p : l) : HahnSeries ℝ κ) :=
  ciInf_le (OrderBot.bddBelow _) b

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **The tower.** Let `0 < ϱ ≤ dist(a, l^p)`, `μ > 1`, and let `S ⊆ l` be finite. For every finite `F ⊆ L(a, S)`, with `L = k l^p`, there is a finite `Y` with `a ∉ Y`, `{a} ∪ Y` `p`-independent and `L(a, Y) = L(a, S)`, such that every `k`-derivation `D` of `l` with `D(a) = 1` and `D(Y) = 0` has `|D(t)| ϱ ≤ μ^((p-1)(|S|+1)) |t|` for `t ∈ F`. -/
theorem exists_pIndependent_derivation_bound [DecidableEq l] {a : l} {ϱ : ℝ≥0}
    (hϱ : ϱ ≤ pPowerDistance l p a) (hϱ0 : 0 < ϱ) {μ : ℝ≥0} (hμ : 1 < μ) (S : Finset l) :
    ∀ F : Finset l, (∀ t ∈ F, t ∈ IntermediateField.adjoin (pSubring (K := l) k p)
        ((insert a S : Finset l) : Set l)) →
      ∃ Y : Finset l, a ∉ Y ∧ IsPIndependent k p (insert a Y) ∧
        IntermediateField.adjoin (pSubring (K := l) k p) ((insert a Y : Finset l) : Set l) =
          IntermediateField.adjoin (pSubring (K := l) k p) ((insert a S : Finset l) : Set l) ∧
        ∀ D : Derivation k l l, D a = 1 → (∀ y ∈ Y, D y = 0) → ∀ t ∈ F,
          absVal ((D t : l) : HahnSeries ℝ κ) * ϱ ≤
            μ ^ ((p - 1) * (S.card + 1)) * absVal (t : HahnSeries ℝ κ) := by
  have : CharP l p := charP_of_injective_algebraMap (algebraMap k l).injective p
  set Lp := pSubring (K := l) k p
  induction S using Finset.induction_on with
  | empty =>
    intro F hF
    have haE : a ∉ IntermediateField.adjoin Lp ((∅ : Finset l) : Set l) := by
      intro ha
      obtain ⟨b, hb⟩ := exists_pow_eq_of_mem_adjoin_empty ha
      have := hϱ.trans (pPowerDistance_le a b)
      rw [hb, sub_self, ZeroMemClass.coe_zero, map_zero] at this
      exact hϱ0.ne' (le_antisymm this zero_le)
    refine ⟨∅, Finset.notMem_empty a, isPIndependent_insert isPIndependent_empty haE, rfl, ?_⟩
    intro D hDa _ t ht
    obtain ⟨h, hhE, hexp⟩ := exists_expansion_almostOrthogonal _ a F
      (fun t ht => mem_adjoin_simple_of_mem_adjoin_insert (hF t ht)) hμ
    obtain ⟨c, hcE, hct, hcb⟩ := hexp t ht
    obtain ⟨b, rfl⟩ := exists_pow_eq_of_mem_adjoin_empty hhE
    have hρy : ϱ ≤ absVal ((a - b ^ p : l) : HahnSeries ℝ κ) := hϱ.trans (pPowerDistance_le a b)
    have hDc : ∀ j, D (c j) = 0 := fun j => by
      obtain ⟨d, hd⟩ := exists_pow_eq_of_mem_adjoin_empty (hcE j)
      rw [← hd, derivation_pow_char]
    have hDt : D t = ∑ j ∈ Finset.range p, c j * (j • (a - b ^ p) ^ (j - 1)) := by
      conv_lhs => rw [hct]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, hDa, derivation_pow_char, hDc,
        sub_zero]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    set v := absVal.comap (algebraMap l (HahnSeries ℝ κ))
    have hv : ∀ x, v x = absVal (x : HahnSeries ℝ κ) := fun _ => rfl
    have hterm : ∀ j ∈ Finset.range p, v (c j * (j • (a - b ^ p) ^ (j - 1))) ≤
        μ ^ (p - 1) * absVal (t : HahnSeries ℝ κ) / ϱ := by
      intro j _
      rw [le_div_iff₀ hϱ0, Valuation.map_mul]
      rcases j with _ | j
      · simp
      refine le_trans ?_ (hcb (j + 1))
      rw [hv, hv, mul_assoc, pow_succ]
      refine mul_le_mul' le_rfl (mul_le_mul' ?_ hρy)
      rw [Nat.add_sub_cancel, ← map_pow]
      calc absVal ((((j + 1) • (a - b ^ p) ^ j : l)) : HahnSeries ℝ κ)
          = absVal ((j + 1) • ((a - b ^ p : l) : HahnSeries ℝ κ) ^ j) := by norm_cast
        _ ≤ _ := absVal_nsmul_le _ _
    rw [Finset.card_empty, zero_add, mul_one, ← hv, hDt]
    exact (mul_le_mul_of_nonneg_right (Valuation.map_sum_le v hterm) zero_le).trans_eq
      (div_mul_cancel₀ _ hϱ0.ne')
  | @insert z S hzS ih =>
    intro F hF
    set E := IntermediateField.adjoin Lp ((insert a S : Finset l) : Set l) with hE
    have hFz : ∀ t ∈ F, t ∈ IntermediateField.adjoin E {z} := fun t ht =>
      mem_adjoin_simple_of_mem_adjoin_insert (by rw [Finset.insert_comm]; exact hF t ht)
    have hEle : E ≤ IntermediateField.adjoin Lp ((insert a (insert z S) : Finset l) : Set l) :=
      IntermediateField.adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.insert_subset_insert _
        (Finset.subset_insert _ _)))
    have haE : a ∈ E := IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self _ _)
    have hcard : (p - 1) * ((insert z S).card + 1) = (p - 1) * (S.card + 1) + (p - 1) := by
      rw [Finset.card_insert_of_notMem hzS]
      ring
    by_cases hzE : z ∈ E
    · have hadj : IntermediateField.adjoin Lp ((insert a (insert z S) : Finset l) : Set l) = E := by
        refine le_antisymm (IntermediateField.adjoin_le_iff.2 fun x hx => ?_) hEle
        rw [Finset.coe_insert, Finset.coe_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact haE
        · exact hzE
        · exact IntermediateField.subset_adjoin _ _ (Finset.mem_insert_of_mem hx)
      have hFE : ∀ t ∈ F, t ∈ E := fun t ht => by rw [← hadj]; exact hF t ht
      obtain ⟨Y, haY, hind, hYadj, hD⟩ := ih F hFE
      refine ⟨Y, haY, hind, hYadj.trans hadj.symm, fun D hDa hDY t ht => ?_⟩
      refine (hD D hDa hDY t ht).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      rw [hcard, pow_add]
      exact le_mul_of_one_le_right zero_le (one_le_pow₀ hμ.le)
    obtain ⟨h, hhE, hexp⟩ := exists_expansion_almostOrthogonal E z F hFz hμ
    choose c hcE hct hcb using hexp
    let F' : Finset l := F.attach.biUnion fun t => (Finset.range p).image (c t.1 t.2)
    have hF' : ∀ x ∈ F', x ∈ E := by
      intro x hx
      obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hcE t.1 t.2 j
    obtain ⟨Y, haY, hind, hYadj, hD⟩ := ih F' hF'
    have hyE : z - h ∉ E := fun hy => hzE (by simpa using E.add_mem hy hhE)
    have hYE : IntermediateField.adjoin Lp ((insert a Y : Finset l) : Set l) ≤
        IntermediateField.adjoin Lp ((insert a (insert (z - h) Y) : Finset l) : Set l) :=
      IntermediateField.adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.insert_subset_insert _
        (Finset.subset_insert _ _)))
    refine ⟨insert (z - h) Y, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨fun ha => hyE (ha ▸ haE), haY⟩
    · rw [Finset.insert_comm]
      exact isPIndependent_insert hind (by rwa [hYadj])
    · refine le_antisymm (IntermediateField.adjoin_le_iff.2 fun x hx => ?_)
        (IntermediateField.adjoin_le_iff.2 fun x hx => ?_)
      · rw [Finset.coe_insert, Finset.coe_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact hEle haE
        · exact sub_mem (IntermediateField.subset_adjoin _ _
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hEle hhE)
        · exact hEle (hYadj ▸ IntermediateField.subset_adjoin _ _ (Finset.mem_insert_of_mem hx))
      · rw [Finset.coe_insert, Finset.coe_insert] at hx
        have hhY : h ∈ IntermediateField.adjoin Lp ((insert a (insert (z - h) Y) : Finset l) : Set l) :=
          hYE (hYadj ▸ hhE)
        rcases hx with rfl | hx | hx
        · exact IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self _ _)
        · rw [hx]
          have hy : z - h ∈ IntermediateField.adjoin Lp
              ((insert a (insert (z - h) Y) : Finset l) : Set l) :=
            IntermediateField.subset_adjoin _ _
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          simpa using add_mem hy hhY
        · exact hYE (hYadj ▸ IntermediateField.subset_adjoin _ _ (Finset.mem_insert_of_mem hx))
    · intro D hDa hDY t ht
      have hDy : D (z - h) = 0 := hDY _ (Finset.mem_insert_self _ _)
      have hDY' : ∀ y ∈ Y, D y = 0 := fun y hy => hDY y (Finset.mem_insert_of_mem hy)
      have hDt : D t = ∑ j ∈ Finset.range p, (z - h) ^ j * D (c t ht j) := by
        conv_lhs => rw [hct t ht]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Derivation.leibniz, Derivation.leibniz_pow, hDy, smul_eq_mul, mul_zero, smul_zero,
          zero_add]
      set v := absVal.comap (algebraMap l (HahnSeries ℝ κ))
      have hv : ∀ x, v x = absVal (x : HahnSeries ℝ κ) := fun _ => rfl
      have hterm : ∀ j ∈ Finset.range p, v ((z - h) ^ j * D (c t ht j)) ≤
          μ ^ ((p - 1) * ((insert z S).card + 1)) * absVal (t : HahnSeries ℝ κ) / ϱ := by
        intro j hj
        rw [le_div_iff₀ hϱ0, Valuation.map_mul, map_pow, mul_assoc, hv, hv, hcard, pow_add,
          mul_assoc]
        have hc := hD D hDa hDY' (c t ht j) (Finset.mem_biUnion.2 ⟨⟨t, ht⟩, Finset.mem_attach _ _,
          Finset.mem_image.2 ⟨j, hj, rfl⟩⟩)
        calc absVal ((z - h : l) : HahnSeries ℝ κ) ^ j * (absVal ((D (c t ht j) : l) :
              HahnSeries ℝ κ) * ϱ)
            ≤ absVal ((z - h : l) : HahnSeries ℝ κ) ^ j * (μ ^ ((p - 1) * (S.card + 1)) *
              absVal ((c t ht j : l) : HahnSeries ℝ κ)) := mul_le_mul' le_rfl hc
          _ = μ ^ ((p - 1) * (S.card + 1)) * (absVal ((c t ht j : l) : HahnSeries ℝ κ) *
              absVal ((z - h : l) : HahnSeries ℝ κ) ^ j) := by ring
          _ ≤ _ := mul_le_mul' le_rfl (hcb t ht j)
      rw [← hv, hDt]
      exact (mul_le_mul_of_nonneg_right (Valuation.map_sum_le v hterm) zero_le).trans_eq
        (div_mul_cancel₀ _ hϱ0.ne')

open scoped Classical in
/-- **Log-dual derivations detect `p`-th powers.** Let `k` be a perfect field of characteristic `p`, `Ω` algebraically closed, and `C` a regular local chart of `l` (for instance a monomial chart) with log-dual derivations `d_j` (Lemma 13.3.6). Then `dist(a, l^p) ≤ max_j |d_j(a)|` for every `a ∈ l`. -/
theorem pPowerDistance_le_sup_logDual {C : Chart k κ} (hC : IsRegularLocalChart l C) (a : l) :
    pPowerDistance l p a ≤
      Finset.univ.sup fun j => absVal ((IsRegularLocalChart.logDual hC j a : l) : HahnSeries ℝ κ) := by
  have : CharP l p := charP_of_injective_algebraMap (algebraMap k l).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set M := Finset.univ.sup fun j => absVal ((IsRegularLocalChart.logDual hC j a : l) : HahnSeries ℝ κ)
  set ϱ := pPowerDistance l p a
  rcases eq_or_lt_of_le (zero_le : 0 ≤ ϱ) with hϱ0 | hϱ0
  · rw [← hϱ0]
    exact zero_le
  set S := Finset.univ.image (IsRegularLocalChart.coordIn hC)
  set N := (p - 1) * (S.card + 1)
  have hS : IsPBasis k p S := IsRegularLocalChart.isPBasis_coordIn (p := p) hC
  -- For every `λ > 1`, `ϱ ≤ λ M`.
  have key : ∀ lam : ℝ≥0, 1 < lam → ϱ ≤ lam * M := by
    intro lam hlam
    set μ : ℝ≥0 := lam ^ (1 / ((N : ℝ) + 1))
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hμ : 1 < μ := NNReal.one_lt_rpow hlam hpos
    have hμN : μ ^ N ≤ lam := by
      rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
      refine (NNReal.rpow_le_rpow_of_exponent_le hlam.le ?_).trans_eq (NNReal.rpow_one _)
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      linarith
    obtain ⟨Y, haY, hind, hadj, hD⟩ := exists_pIndependent_derivation_bound le_rfl hϱ0 hμ S S
      fun t ht => IntermediateField.subset_adjoin _ _ (Finset.mem_insert_of_mem ht)
    have hall : ∀ x : l, x ∈ IntermediateField.adjoin (pSubring (K := l) k p) (S : Set l) := by
      intro x
      have := hS.2 (Submodule.mem_top (x := x))
      rwa [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, Subalgebra.mem_toSubmodule,
        IntermediateField.mem_toSubalgebra] at this
    have hB : IsPBasis k p (insert a Y) := by
      refine ⟨hind, fun x _ => ?_⟩
      rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, Subalgebra.mem_toSubmodule,
        IntermediateField.mem_toSubalgebra, hadj]
      exact IntermediateField.adjoin.mono _ _ _
        (Finset.coe_subset.2 (Finset.subset_insert _ _)) (hall x)
    obtain ⟨D, hDf, -⟩ := existsUnique_derivation_pBasis hB
      fun b => if (b : l) = a then 1 else 0
    have hDa : D a = 1 := by
      simpa using hDf ⟨a, Finset.mem_insert_self _ _⟩
    have hDY : ∀ y ∈ Y, D y = 0 := fun y hy => by
      simpa [show y ≠ a from fun h => haY (h ▸ hy)] using hDf ⟨y, Finset.mem_insert_of_mem hy⟩
    set v := absVal.comap (algebraMap l (HahnSeries ℝ κ))
    have hv : ∀ x, v x = absVal (x : HahnSeries ℝ κ) := fun _ => rfl
    have hsum := IsRegularLocalChart.derivation_eq_sum_logDual hC D a
    rw [hDa] at hsum
    have h1 : (1 : ℝ≥0) ≤ Finset.univ.sup fun j =>
        v (((IsRegularLocalChart.normalizerIn hC j)⁻¹ * IsRegularLocalChart.logDual hC j a) • D (IsRegularLocalChart.coordIn hC j)) := by
      calc (1 : ℝ≥0) = v 1 := (map_one v).symm
        _ = v (∑ j, ((IsRegularLocalChart.normalizerIn hC j)⁻¹ * IsRegularLocalChart.logDual hC j a) • D (IsRegularLocalChart.coordIn hC j)) := by
            rw [← hsum]
        _ ≤ _ := Valuation.map_sum_le v fun j hj => Finset.le_sup (f := fun j =>
            v (((IsRegularLocalChart.normalizerIn hC j)⁻¹ * IsRegularLocalChart.logDual hC j a) • D (IsRegularLocalChart.coordIn hC j))) hj
    obtain ⟨j, -, hj⟩ := (Finset.le_sup_iff zero_lt_one).1 h1
    have hν : absVal ((IsRegularLocalChart.normalizerIn hC j : l) : HahnSeries ℝ κ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff, ZeroMemClass.coe_eq_zero]
      exact IsRegularLocalChart.normalizerIn_ne_zero hC j
    have hzν : absVal ((IsRegularLocalChart.coordIn hC j : l) : HahnSeries ℝ κ) ≤
        absVal ((IsRegularLocalChart.normalizerIn hC j : l) : HahnSeries ℝ κ) := by
      rw [IsRegularLocalChart.coe_coordIn hC, IsRegularLocalChart.coe_normalizerIn hC]
      exact IsRegularLocalChart.absVal_coordIn_le_normalizerIn hC j
    have hDz := hD D hDa hDY _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [smul_eq_mul, Valuation.map_mul, Valuation.map_mul, map_inv₀, hv, hv, hv] at hj
    calc ϱ ≤ ϱ * ((absVal ((IsRegularLocalChart.normalizerIn hC j : l) : HahnSeries ℝ κ))⁻¹ *
          absVal ((IsRegularLocalChart.logDual hC j a : l) : HahnSeries ℝ κ) *
          absVal ((D (IsRegularLocalChart.coordIn hC j) : l) : HahnSeries ℝ κ)) := le_mul_of_one_le_right zero_le hj
      _ = (absVal ((IsRegularLocalChart.normalizerIn hC j : l) : HahnSeries ℝ κ))⁻¹ *
          absVal ((IsRegularLocalChart.logDual hC j a : l) : HahnSeries ℝ κ) *
          (absVal ((D (IsRegularLocalChart.coordIn hC j) : l) : HahnSeries ℝ κ) * ϱ) := by ring
      _ ≤ (absVal ((IsRegularLocalChart.normalizerIn hC j : l) : HahnSeries ℝ κ))⁻¹ *
          absVal ((IsRegularLocalChart.logDual hC j a : l) : HahnSeries ℝ κ) *
          (μ ^ N * absVal ((IsRegularLocalChart.normalizerIn hC j : l) : HahnSeries ℝ κ)) :=
          mul_le_mul' le_rfl (hDz.trans (mul_le_mul' le_rfl hzν))
      _ = μ ^ N * absVal ((IsRegularLocalChart.logDual hC j a : l) : HahnSeries ℝ κ) := by
          field_simp
      _ ≤ lam * M := mul_le_mul' hμN (Finset.le_sup (f := fun j =>
          absVal ((IsRegularLocalChart.logDual hC j a : l) : HahnSeries ℝ κ)) (Finset.mem_univ j))
  refine NNReal.le_of_forall_lt_one_mul_le fun ε hε => ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ ε) with rfl | hε0
  · rw [zero_mul]
    exact zero_le
  calc ε * ϱ ≤ ε * (ε⁻¹ * M) := mul_le_mul' le_rfl (key _ (one_lt_inv₀ hε0 |>.2 hε))
    _ = M := by rw [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul]

end Singularity.Monomialization
