/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Étale ascent along the root of a unit Hensel datum

Proposition 13.3.4(a) of Volume 10 of the handbook. Let `C = (R; x; y; W)` be a monomial chart of a function field `K` in `Ω`, `H` a unit Hensel datum over `R` with root `Z`, and `R'` the local ring at the centre of `R[Z]`. Then `C' = (R'; x; y; W)` is a monomial chart of `K(Z)`, `R → R'` is faithfully flat with `m_R R' = m_{R'}` and `κ(R') = κ(R)`, and `R' ∩ K = R`. An element of `K` is a monomial, an adapted monomial, or a multiple of the full monomial of `C` if and only if it is one of `C'`. If `C` has monomial denominators over a ring `A`, then `C'` has monomial denominators over `A[Z]`.

In Lean the chart `C'` is `rootChart C Z`, the chart `C` with model `B[Z]`, where `B` is the model of `C`. Its ring is `R'` (`localRing_adjoin_insert_localRing`).

## Main results

* `exists_eq_add_mul_of_mem_localRing_adjoin_insert`: every element of `R'` is `g + H(0) ρ` with `g ∈ R` and `ρ ∈ R'`, the identity `(*)` of Step 1 at `w = 0`.
* `isMonomialChart_rootChart`: Proposition 13.3.4(a).

## Departure from the book

The book identifies `R'` with the localization `S` of `R[X]/(H)` at `(m_R, X)` by a dimension count, and reads off `m_{R'} = (x, y)R'` and `κ(R') = κ(R)` from `S`. Here these two facts come first, from `(*)`: an element `f ∈ R'` is `g + H(0) ρ` with `g ∈ R`, and `|H(0)| < 1`. They give the conditions (C1) to (C4) for `C'`, hence `dim R' = r + c` by Lemma 13.1.8(a). The dimension count of the book then gives the faithful flatness (`faithfullyFlat_localRing_adjoin_insert_of_ringKrullDim`), and `R' ∩ K = R` and the monomial criterion follow as in Step 2. The book asks `H ∈ A[X]` for the last claim; the proof does not use it, since `Z ∈ A[Z]` and the model of `C'` is `B[Z]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The chart `C' = (R'; x; y; W)` of Proposition 13.3.4(a): the chart `C` with model `B[Z]`, where `B` is the model of `C`. Its ring is the local ring `R'` at the centre of `R[Z]`. -/
noncomputable def rootChart (C : Chart k κ) (Z : HahnSeries ℝ κ) : Chart k κ :=
  { C with model := Algebra.adjoin k (insert Z (C.model : Set (HahnSeries ℝ κ))) }

section Key

variable {A : Subalgebra k (HahnSeries ℝ κ)} {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ}

/-- The identity `(*)` of Step 1 of the proof of Proposition 13.3.4 of Volume 10 at `w = 0`. Let `R = R_A` with `|a| ≤ 1` on `A`, `Z` the root of a unit Hensel datum `H` over `R`, and `R'` the local ring at the centre of `R[Z]`. Then every `f ∈ R'` is `g + H(0) ρ` with `g ∈ R` and `ρ ∈ R'`. -/
theorem exists_eq_add_mul_of_mem_localRing_adjoin_insert (hA : ∀ a ∈ A, absVal a ≤ 1)
    (hH : IsUnitHenselDatumRoot (localRing A) H Z) {f : HahnSeries ℝ κ}
    (hf : f ∈ localRing (Algebra.adjoin k (insert Z (localRing A : Set (HahnSeries ℝ κ))))) :
    ∃ g ∈ localRing A, ∃ ρ ∈ localRing (Algebra.adjoin k
      (insert Z (localRing A : Set (HahnSeries ℝ κ)))), f = g + H.eval 0 * ρ := by
  set B := Algebra.adjoin k (insert Z (localRing A : Set (HahnSeries ℝ κ)))
  obtain ⟨⟨hcoeff, hH0, hH1⟩, hHZ, hZ1⟩ := hH
  have hR1 : ∀ x ∈ localRing A, absVal x ≤ 1 := fun _ hx => absVal_le_one_of_mem_localRing hA hx
  have hB : ∀ x ∈ B, absVal x ≤ 1 := fun _ hx => absVal_le_one_of_mem_adjoin_insert hR1 hZ1.le hx
  have hle : localRing A ≤ localRing B := le_localRing_adjoin_insert
  have hZB : Z ∈ localRing B := mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  -- `(*)` at `w = 0`: `q(Z) = q(0) + H(0) s` for `q` over `R`
  have hstar : ∀ x ∈ B, ∃ x₀ ∈ localRing A, ∃ s ∈ localRing B, x = x₀ + H.eval 0 * s := by
    intro x hx
    obtain ⟨p, rfl⟩ := mem_adjoin_insert_iff.1 hx
    obtain ⟨s, hs, hqs⟩ := exists_eval_sub_eval_eq_mul (R := localRing B)
      (fun _ hy => absVal_le_one_of_mem_localRing hB hy) (fun _ hy hy1 => inv_mem_localRing hy hy1)
      (fun i => hle (hcoeff i)) (Q := p.map (algebraMap (localRing A) (HahnSeries ℝ κ)))
      (fun i => by rw [coeff_map]; exact hle (p.coeff i).2) hZB (zero_mem _) hHZ hH1
      (by rwa [sub_zero])
    refine ⟨(p.map (algebraMap (localRing A) (HahnSeries ℝ κ))).eval 0, ?_, s, hs, ?_⟩
    · rw [← coeff_zero_eq_eval_zero, coeff_map]
      exact (p.coeff 0).2
    · rw [aeval_eq_eval_map]
      linear_combination hqs
  have hsmall : ∀ s ∈ localRing B, absVal (H.eval 0 * s) < 1 := fun s hs => by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (absVal_le_one_of_mem_localRing hB hs)).trans_lt hH0
  obtain ⟨a, ha, u, hu, hu1, hfe⟩ := mem_localRing.1 hf
  obtain ⟨a₀, ha₀, sa, hsa, rfl⟩ := hstar a ha
  obtain ⟨u₀, hu₀, su, hsu, rfl⟩ := hstar u hu
  have hu₀1 : absVal u₀ = 1 := by
    rw [← hu1]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [show u₀ - (u₀ + H.eval 0 * su) = -(H.eval 0 * su) by ring, Valuation.map_neg, hu1]
    exact hsmall su hsu
  have hu₀0 : u₀ ≠ 0 := fun h => by simp [h] at hu₀1
  have hD0 : u₀ + H.eval 0 * su ≠ 0 := fun h => by simp [h] at hu1
  have hu₀i : u₀⁻¹ ∈ localRing A := inv_mem_localRing hu₀ hu₀1
  refine ⟨a₀ * u₀⁻¹, mul_mem ha₀ hu₀i, (sa - f * su) * u₀⁻¹,
    mul_mem (sub_mem hsa (mul_mem hf hsu)) (hle hu₀i), ?_⟩
  have hfD : f * (u₀ + H.eval 0 * su) = a₀ + H.eval 0 * sa := by
    rw [hfe, div_mul_cancel₀ _ hD0]
  have hinv : u₀ * u₀⁻¹ = 1 := mul_inv_cancel₀ hu₀0
  linear_combination u₀⁻¹ * hfD - f * hinv

end Key

section Ascent

variable {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {H : (HahnSeries ℝ κ)[X]}
  {Z : HahnSeries ℝ κ}

/-- **Proposition 13.3.4(a) (étale ascent).** Let `C = (R; x; y; W)` be a monomial chart of `K`, `H` a unit Hensel datum over `R` with root `Z`, and `R'` the local ring at the centre of `R[Z]`. Then:
* `C' = (R'; x; y; W)` (`rootChart C Z`) is a monomial chart of `K(Z)`, and its ring is `R'`;
* `R → R'` is faithfully flat;
* `m_R R' = m_{R'}`: the elements of `R'` of absolute value less than `1` are the combinations, with coefficients in `R'`, of elements of `R` of absolute value less than `1`;
* `κ(R') = κ(R)`: the residues of `R'` and of `R` in `κ` are the same (the residue map embeds `κ(R)` into `κ`);
* `R' ∩ K = R`;
* an element of `K` is a monomial, an adapted monomial, or a multiple of the full monomial `x_1 ⋯ x_r` of `C` if and only if it is one of `C'`;
* if `C` has monomial denominators over a ring `A`, then `C'` has monomial denominators over `A[Z]`.

The book asks `H ∈ A[X]` for the last claim; the proof does not use it. -/
theorem isMonomialChart_rootChart (hC : IsMonomialChart K C)
    (hH : IsUnitHenselDatumRoot C.ring H Z) :
    IsMonomialChart (adjoinOne K Z) (rootChart C Z) ∧
      (rootChart C Z).ring =
        localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ)))) ∧
      RingHom.FaithfullyFlat (Subalgebra.inclusion (le_localRing_adjoin_insert
        (R := C.ring) (Z := Z)) : C.ring →+*
          localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ))))) ∧
      (∀ f ∈ (rootChart C Z).ring, absVal f < 1 ↔
        ∃ (n : ℕ) (g v : Fin n → HahnSeries ℝ κ), (∀ i, g i ∈ (rootChart C Z).ring) ∧
          (∀ i, v i ∈ C.ring ∧ absVal (v i) < 1) ∧ f = ∑ i, g i * v i) ∧
      residue '' ((rootChart C Z).ring : Set (HahnSeries ℝ κ)) =
        residue '' (C.ring : Set (HahnSeries ℝ κ)) ∧
      (∀ g ∈ K, g ∈ (rootChart C Z).ring ↔ g ∈ C.ring) ∧
      (∀ g ∈ K, (IsMonomial C g ↔ IsMonomial (rootChart C Z) g) ∧
        (IsAdapted C g ↔ IsAdapted (rootChart C Z) g) ∧
        (g / ∏ i, C.z i ∈ C.ring ↔ g / ∏ i, (rootChart C Z).z i ∈ (rootChart C Z).ring)) ∧
      ∀ A : Subalgebra k (HahnSeries ℝ κ), HasMonomialDenominators C A →
        HasMonomialDenominators (rootChart C Z)
          (Algebra.adjoin k (insert Z (A : Set (HahnSeries ℝ κ)))) := by
  set C' := rootChart C Z
  have hA1 : ∀ a ∈ C.model, absVal a ≤ 1 := hC.model.2.2.2
  have hZ1 : absVal Z < 1 := hH.2.2
  have hH0 : absVal (H.eval 0) < 1 := hH.1.2.1
  have hB : IsAffineModelIn (adjoinOne K Z) C'.model :=
    isAffineModelIn_adjoin_insert hC.model hZ1.le
  have hB1 : ∀ a ∈ C'.model, absVal a ≤ 1 := hB.2.2.2
  have hR' : C'.ring = localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ)))) :=
    (localRing_adjoin_insert_localRing (T := C.model)).symm
  have hRR' : C.ring ≤ C'.ring := by
    rw [hR']
    exact le_localRing_adjoin_insert
  have hZ : IsAlgebraic K Z := isAlgebraic_of_coeff_mem hH.ne_zero
    (fun i => hC.model.localRing_subset (hH.1.1 i)) hH.2.1
  have hkey : ∀ f ∈ C'.ring, ∃ g ∈ C.ring, ∃ ρ ∈ C'.ring, f = g + H.eval 0 * ρ := by
    intro f hf
    rw [hR'] at hf
    obtain ⟨g, hg, ρ, hρ, h⟩ := exists_eq_add_mul_of_mem_localRing_adjoin_insert hA1 hH hf
    exact ⟨g, hg, ρ, by rw [hR']; exact hρ, h⟩
  have hsmall : ∀ ρ ∈ C'.ring, absVal (H.eval 0 * ρ) < 1 := fun ρ hρ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (absVal_le_one_of_mem_localRing hB1 hρ)).trans_lt hH0
  have hres : ∀ f ∈ C'.ring, ∃ g ∈ C.ring, absVal (f - g) < 1 := fun f hf => by
    obtain ⟨g, hg, ρ, hρ, rfl⟩ := hkey f hf
    exact ⟨g, hg, by rw [add_sub_cancel_left]; exact hsmall ρ hρ⟩
  have hH0R : H.eval 0 ∈ C.ring := by
    rw [← coeff_zero_eq_eval_zero]
    exact hH.1.1 0
  have hcoord : ∀ g ∈ C.ring, absVal g < 1 → IsInCoordIdeal C' g := fun g hg hg1 =>
    IsInCoordIdeal.of_subset hRR' (fun i => isInCoordIdeal_z (C := C') i)
      (fun j => isInCoordIdeal_y (C := C') j) ((hC.maximalIdeal g hg).1 hg1)
  -- (C1) to (C4) for `C'`
  have hC' : IsMonomialChart (adjoinOne K Z) C' :=
    { model := hB
      z_mem := fun i => hRR' (hC.z_mem i)
      y_mem := fun j => hRR' (hC.y_mem j)
      w_mem := fun l => hRR' (hC.w_mem l)
      z_ne_zero := hC.z_ne_zero
      absVal_z_lt_one := hC.absVal_z_lt_one
      absVal_y_lt_one := hC.absVal_y_lt_one
      maximalIdeal := by
        intro f hf
        refine ⟨fun hf1 => ?_, fun h => IsInCoordIdeal.absVal_lt_one (C := C') hB1
          hC.absVal_z_lt_one hC.absVal_y_lt_one h⟩
        obtain ⟨g, hg, ρ, hρ, rfl⟩ := hkey f hf
        have hg1 : absVal g < 1 := by
          rw [show g = g + H.eval 0 * ρ + -(H.eval 0 * ρ) by ring]
          exact absVal.map_add_lt hf1 (by rw [Valuation.map_neg]; exact hsmall ρ hρ)
        have h := (hcoord _ hH0R hH0).mul_left hρ
        rw [mul_comm] at h
        exact (hcoord g hg hg1).add h
      residue_algebraicIndependent := hC.residue_algebraicIndependent
      residue_isSeparable := fun f hf => by
        obtain ⟨g, hg, hfg⟩ := hres f hf
        rw [residue_eq_of_absVal_sub_lt_one hfg]
        exact hC.residue_isSeparable g hg
      card_eq_trdeg := hC.card_eq_trdeg.trans (trdeg_adjoinOne_of_isAlgebraic hZ).symm
      order_linearIndependent := hC.order_linearIndependent
      r_eq := hC.r_eq.trans (ratRank_adjoinOne_of_isAlgebraic hZ).symm
      s_eq := hC.s_eq.trans (residueTrdeg_adjoinOne_of_isAlgebraic hZ).symm }
  -- faithful flatness, by the dimension count `dim R' = r + c`
  have hdim : ringKrullDim (localRing (Algebra.adjoin k
      (insert Z (C.ring : Set (HahnSeries ℝ κ))))) = (C.r + C.c : ℕ) := by
    rw [← hR']
    exact IsRegularLocalChart.ringKrullDim_ring hC'.1
  have hff : RingHom.FaithfullyFlat (Subalgebra.inclusion (le_localRing_adjoin_insert
      (R := C.ring) (Z := Z)) : C.ring →+*
        localRing (Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ))))) :=
    faithfullyFlat_localRing_adjoin_insert_of_ringKrullDim (A := C.model) hA1 hC.model.1 hH
      (v := Sum.elim C.z C.y) (fun | .inl i => hC.z_mem i | .inr j => hC.y_mem j)
      (fun | .inl i => hC.absVal_z_lt_one i | .inr j => hC.absVal_y_lt_one j)
      (fun f hf hf1 => by
        obtain ⟨g, h, hg, hh, hfe⟩ := (hC.maximalIdeal f hf).1 hf1
        refine ⟨Sum.elim g h, fun | .inl i => hg i | .inr j => hh j, ?_⟩
        rw [Fintype.sum_sum_type]
        exact hfe)
      (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hdim.ge)
  -- `R' ∩ K = R`
  have hK : ∀ g ∈ K, g ∈ C'.ring → g ∈ C.ring := fun g hg hg' => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hC.model.2.2.1 g hg
    rw [hR'] at hg'
    exact div_mem_of_div_mem_localRing_adjoin_insert (A := C.model) hff
      (mem_localRing_of_mem ha) (mem_localRing_of_mem hb) hb0 hg'
  have hzK : ∀ i, C.z i ∈ K := fun i => hC.model.localRing_subset (hC.z_mem i)
  have hu : ∀ i, IsUnitIn C'.ring (C.z i / C'.z ((Equiv.refl (Fin C.r)) i)) := fun i => by
    show IsUnitIn C'.ring (C.z i / C.z i)
    rw [div_self (hC.z_ne_zero i)]
    exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  refine ⟨hC', hR', hff, fun f hf => ⟨fun hf1 => ?_, ?_⟩, ?_,
    fun g hg => ⟨hK g hg, fun h => hRR' h⟩, fun g hg =>
      ⟨isMonomial_iff_of_isUnitIn_div (C := C) (C' := C') (Equiv.refl _) hRR' hK hzK hu hg,
        isAdapted_iff_of_isUnitIn_div (C := C) (C' := C') (Equiv.refl _) hRR' hK hzK hu hg,
        div_prod_mem_iff_of_isUnitIn_div (C := C) (C' := C') (Equiv.refl _) hRR' hK hzK hu
          hg⟩, ?_⟩
  · -- `m_{R'} ⊆ m_R R'`
    obtain ⟨g, hg, ρ, hρ, rfl⟩ := hkey f hf
    have hg1 : absVal g < 1 := by
      rw [show g = g + H.eval 0 * ρ + -(H.eval 0 * ρ) by ring]
      exact absVal.map_add_lt hf1 (by rw [Valuation.map_neg]; exact hsmall ρ hρ)
    refine ⟨2, ![1, ρ], ![g, H.eval 0], Fin.forall_fin_two.2 ⟨one_mem _, hρ⟩,
      Fin.forall_fin_two.2 ⟨⟨hg, hg1⟩, ⟨hH0R, hH0⟩⟩, ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · -- `m_R R' ⊆ m_{R'}`
    rintro ⟨n, g, v, hg, hv, rfl⟩
    refine absVal.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (absVal_le_one_of_mem_localRing hB1 (hg i))).trans_lt
      (hv i).2
  · -- `κ(R') = κ(R)`
    refine Set.Subset.antisymm ?_ (Set.image_mono fun x hx => hRR' hx)
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hres f hf
    exact ⟨g, hg, (residue_eq_of_absVal_sub_lt_one hfg).symm⟩
  · -- monomial denominators over `A[Z]`
    rintro A ⟨hAR, hAm⟩
    have hmono : ∀ b, IsMonomial C b → IsMonomial C' b := fun b ⟨e, ⟨he, he0, hei⟩, m, hb⟩ =>
      ⟨e, ⟨hRR' he, he0, hRR' hei⟩, m, hb⟩
    have hZC' : Z ∈ C'.ring := mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    refine hasMonomialDenominators_of_adjoin (C := C') hC.z_ne_zero
      (S := insert Z (C.model : Set (HahnSeries ℝ κ))) hB1 rfl
      (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hZC', fun a ha => hRR' (hAR ha)⟩))
      fun s hs => ?_
    rcases Set.mem_insert_iff.1 hs with rfl | hs
    · exact .of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    · obtain ⟨b, hb, hbm, hsb⟩ := hAm s (mem_localRing_of_mem hs)
      exact ⟨b, Algebra.subset_adjoin (Set.mem_insert_of_mem _ hb), hmono b hbm,
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ hsb)⟩

end Ascent

end Singularity.Monomialization
