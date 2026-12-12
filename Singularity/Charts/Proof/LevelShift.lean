/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelLinear
import Singularity.Monomialization.Chart.EtaleDescent

/-!
# Shifts and the first level

Item LC3a of the proof of Statement C. A level chart of `L(x)` starts at a first level, the chart of Lemma V for `x - a`, and later moves its level coordinate `y_{j₀}` by an admissible shift `ρ ∈ (z, y)` whose coefficient of `y_{j₀}` lies in the maximal ideal. A shift keeps the model, the ring and the monomial coordinates, so it keeps the monomial chart, the monomials, the adapted monomials, the monomial denominators and stability.

## Main results

* `Charts.adjoinTuple_sub_eq`: `L(x - a) = L(x)` for `a ∈ L`.
* `Charts.Chart.shiftY` and `Charts.IsShiftAdmissible`: the shift of the level coordinate.
* `Charts.isMonomialChart_shiftY` and `Charts.isStableAt_shiftY`: an admissible shift of a monomial chart is a monomial chart of the same field, and stability does not see a shift.
* `Charts.hasMonomialDenominators_of_adjoin_singleton`: removing an element with a monomial multiplier from the base of monomial denominators.
* `Charts.IsFirstLevel` and `Charts.IsExchangeData.isFirstLevel`: the chart of Lemma V for `x - a` is a first level of `x`, with level coordinate `h(ϖ) = P(x) / z^{d ν}`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- `L(y + b) ⊆ L(y)` for `b ∈ L`. -/
theorem adjoinTuple_add_le {y b : HahnSeries ℝ κ} (hb : b ∈ L) :
    adjoinTuple L ![y + b] ≤ adjoinTuple L ![y] := by
  have hL : (L : Set (HahnSeries ℝ κ)) ⊆ adjoinTuple L ![y] := fun c hc =>
    IntermediateField.subset_adjoin k ((L : Set (HahnSeries ℝ κ)) ∪ Set.range ![y]) (Or.inl hc)
  refine IntermediateField.adjoin_le_iff.2 (Set.union_subset hL (Set.range_subset_iff.2 fun i => ?_))
  rw [Matrix.cons_val_fin_one]
  exact add_mem (IntermediateField.subset_adjoin k ((L : Set (HahnSeries ℝ κ)) ∪ Set.range ![y])
    (Or.inr ⟨0, rfl⟩)) (hL hb)

/-- Translating by an element of `L` does not change `L(x)`. -/
theorem adjoinTuple_sub_eq {x a : HahnSeries ℝ κ} (ha : a ∈ L) :
    adjoinTuple L ![x - a] = adjoinTuple L ![x] := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact adjoinTuple_add_le (neg_mem ha)
  · simpa only [sub_add_cancel] using adjoinTuple_add_le (y := x - a) ha

/-- Replace the non-monomial coordinate `y_{j₀}` by `y_{j₀} + ρ`. The model, the ring and all other coordinates are unchanged. -/
noncomputable def Chart.shiftY (C : Chart k κ) (j₀ : Fin C.c) (ρ : HahnSeries ℝ κ) :
    Chart k κ :=
  { C with y := Function.update C.y j₀ (C.y j₀ + ρ) }

/-- An admissible shift of `y_{j₀}`: `ρ = Σ g_i z_i + Σ h_j y_j` with `g, h` in `R` and `|h_{j₀}| < 1`. Then `z` and `y` with `y_{j₀}` replaced by `y_{j₀} + ρ` generate the same ideal as `(z, y)`, because `1 + h_{j₀}` is a unit. -/
def IsShiftAdmissible (C : Chart k κ) (j₀ : Fin C.c) (ρ : HahnSeries ℝ κ) : Prop :=
  ∃ (g : Fin C.r → HahnSeries ℝ κ) (h : Fin C.c → HahnSeries ℝ κ), (∀ i, g i ∈ C.ring) ∧
    (∀ j, h j ∈ C.ring) ∧ absVal (h j₀) < 1 ∧ ρ = ∑ i, g i * C.z i + ∑ j, h j * C.y j

variable {C : Chart k κ} {j₀ : Fin C.c}

theorem ring_shiftY (ρ : HahnSeries ℝ κ) : (C.shiftY j₀ ρ).ring = C.ring := rfl

theorem z_shiftY (ρ : HahnSeries ℝ κ) : (C.shiftY j₀ ρ).z = C.z := rfl

theorem y_shiftY_self (ρ : HahnSeries ℝ κ) : (C.shiftY j₀ ρ).y j₀ = C.y j₀ + ρ :=
  Function.update_self ..

theorem y_shiftY_of_ne {ρ : HahnSeries ℝ κ} {j : Fin C.c} (hj : j ≠ j₀) :
    (C.shiftY j₀ ρ).y j = C.y j :=
  Function.update_of_ne hj _ _

/-- Monomials do not see a shift: `IsMonomial` reads only `ring` and `z`. -/
theorem isMonomial_shiftY_iff {ρ ψ : HahnSeries ℝ κ} :
    IsMonomial (C.shiftY j₀ ρ) ψ ↔ IsMonomial C ψ := Iff.rfl

/-- Adapted monomials do not see a shift. -/
theorem isAdapted_shiftY_iff {ρ ψ : HahnSeries ℝ κ} :
    IsAdapted (C.shiftY j₀ ρ) ψ ↔ IsAdapted C ψ := Iff.rfl

/-- Monomial denominators do not see a shift. -/
theorem hasMonomialDenominators_shiftY_iff {ρ : HahnSeries ℝ κ} {A : Set (HahnSeries ℝ κ)} :
    HasMonomialDenominators (C.shiftY j₀ ρ) A ↔ HasMonomialDenominators C A := Iff.rfl

/-- **An admissible shift of a monomial chart is a monomial chart of the same field.** Only `|y_{j₀} + ρ| < 1` and (C1) need an argument. `ρ` lies in `(z, y)`, so in the maximal ideal. Conversely `(1 + h_{j₀}) ρ` lies in the ideal of the shifted coordinates, and `1 + h_{j₀}` is a unit, so `ρ` and then `y_{j₀}` lie there too; the two ideals agree. -/
theorem isMonomialChart_shiftY (hC : IsMonomialChart L C) {ρ : HahnSeries ℝ κ}
    (hρ : IsShiftAdmissible C j₀ ρ) : IsMonomialChart L (C.shiftY j₀ ρ) := by
  obtain ⟨g, h, hg, hh, hh1, hρeq⟩ := hρ
  have hI : IsInCoordIdeal C ρ := ⟨g, h, hg, hh, hρeq⟩
  have hρ1 : absVal ρ < 1 :=
    hI.absVal_lt_one hC.model.2.2.2 hC.absVal_z_lt_one hC.absVal_y_lt_one
  set C' := C.shiftY j₀ ρ with hC'
  have hy' : ∀ j : Fin C.c, C'.y j = C.y j + if j = j₀ then ρ else 0 := fun j => by
    show Function.update C.y j₀ (C.y j₀ + ρ) j = _
    rw [Function.update_apply]
    split_ifs with hj
    · rw [hj]
    · rw [add_zero]
  have hyC' : ∀ j : Fin C.c, IsInCoordIdeal C' (C'.y j) := fun j => isInCoordIdeal_y (C := C') j
  have hzC' : ∀ i : Fin C.r, IsInCoordIdeal C' (C.z i) := fun i => isInCoordIdeal_z (C := C') i
  have hI' : IsInCoordIdeal C' ρ := by
    have he : absVal (1 + h j₀) = 1 := absVal.map_one_add_of_lt hh1
    have he0 : 1 + h j₀ ≠ 0 := fun h0 => by
      rw [h0, map_zero] at he
      exact zero_ne_one he
    have hmul : IsInCoordIdeal C' (∑ i, g i * C.z i + ∑ j, h j * C'.y j) :=
      (isInCoordIdeal_sum (C := C') _ fun i _ =>
        IsInCoordIdeal.mul_left (C := C') (hg i) (hzC' i)).add
        (isInCoordIdeal_sum (C := C') _ fun j _ =>
          IsInCoordIdeal.mul_left (C := C') (hh j) (hyC' j))
    have hsum : ∑ j, h j * C'.y j = ∑ j, h j * C.y j + h j₀ * ρ := by
      simp only [hy', mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, ← add_assoc, ← hρeq,
      show ρ + h j₀ * ρ = (1 + h j₀) * ρ by ring] at hmul
    have := IsInCoordIdeal.mul_left (C := C')
      (inv_mem_localRing (add_mem (one_mem _) (hh j₀)) he) hmul
    rwa [inv_mul_cancel_left₀ he0] at this
  have hto : ∀ f, IsInCoordIdeal C f → IsInCoordIdeal C' f := fun f =>
    IsInCoordIdeal.of_subset (C := C) (C' := C') le_rfl hzC' fun j => by
      have e : C.y j = C'.y j + -1 * (if j = j₀ then ρ else 0) := by
        rw [hy' j]
        ring
      rw [e]
      refine (hyC' j).add (IsInCoordIdeal.mul_left (C := C') (neg_mem (one_mem _)) ?_)
      split_ifs
      exacts [hI', isInCoordIdeal_zero]
  have hfrom : ∀ f, IsInCoordIdeal C' f → IsInCoordIdeal C f := fun f =>
    IsInCoordIdeal.of_subset (C := C') (C' := C) le_rfl (fun i => isInCoordIdeal_z (C := C) i)
      fun j => by
        rw [hy' j]
        refine (isInCoordIdeal_y (C := C) j).add ?_
        split_ifs
        · exact hI
        · exact isInCoordIdeal_zero
  have hρR : ρ ∈ C.ring := by
    rw [hρeq]
    exact add_mem (sum_mem fun i _ => mul_mem (hg i) (hC.z_mem i))
      (sum_mem fun j _ => mul_mem (hh j) (hC.y_mem j))
  refine ⟨⟨hC.model, hC.z_mem, fun j => ?_, hC.w_mem, hC.z_ne_zero, hC.absVal_z_lt_one,
    fun j => ?_, fun f hf => (hC.maximalIdeal f hf).trans ⟨hto f, hfrom f⟩,
    hC.residue_algebraicIndependent, hC.residue_isSeparable, hC.card_eq_trdeg⟩,
    hC.order_linearIndependent, hC.r_eq, hC.s_eq⟩
  · rw [hy' j]
    split_ifs
    · exact add_mem (hC.y_mem j) hρR
    · rw [add_zero]
      exact hC.y_mem j
  · rw [hy' j]
    split_ifs
    · exact absVal.map_add_lt (hC.absVal_y_lt_one j) hρ1
    · rw [add_zero]
      exact hC.absVal_y_lt_one j

/-- Stability does not see a shift. -/
theorem isStableAt_shiftY {n : ℕ} {a : Fin n → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {ρ : HahnSeries ℝ κ} (hst : IsStableAt C a g) :
    IsStableAt (C.shiftY j₀ ρ) a g :=
  isStableAt_of_ring_eq rfl rfl hst

/-- Adjoining an element with a monomial multiplier keeps monomial denominators. If `C'` has monomial denominators over `B[y]`, `C` has them over `B`, `y ∈ R_C`, `B ⊆ R_{C'}`, and monomials of `C` are monomials of `C'`, then `C'` has monomial denominators over `B`: `y` has a monomial multiplier `b ∈ B` from `C`, and Lemma 13.2.1(a) applies. -/
theorem hasMonomialDenominators_of_adjoin_singleton {C C' : Chart k κ} (hz : ∀ i, C'.z i ≠ 0)
    {B : Subalgebra k (HahnSeries ℝ κ)} {y : HahnSeries ℝ κ}
    (hB : HasMonomialDenominators C (B : Set (HahnSeries ℝ κ))) (hy : y ∈ C.ring)
    (hmono : ∀ ψ, IsMonomial C ψ → IsMonomial C' ψ)
    (hBR : (B : Set (HahnSeries ℝ κ)) ⊆ C'.ring)
    (h' : HasMonomialDenominators C' (Algebra.adjoin k ((B : Set (HahnSeries ℝ κ)) ∪ {y}))) :
    HasMonomialDenominators C' (B : Set (HahnSeries ℝ κ)) :=
  hasMonomialDenominators_trans (A := B.toSubring) hz hBR h' fun _ hd =>
    HasMonomialMultiple.of_mem_adjoin hz (fun s hs => by
      rcases hs with hs | hs
      · exact .of_mem hs
      · rw [Set.mem_singleton_iff.1 hs]
        obtain ⟨b, hb, hbm, hyb⟩ := hB.2 y hy
        exact ⟨b, hb, hmono b hbm, hyb⟩) hd

/-- A first level of `x` over the chart `C` of `L`, with level coordinate `y_{j₁}`: a monomial chart of `L(x)` that dominates `C`, keeps monomials and adapted monomials of `C`, has monomial denominators over `A[x]`, and whose level coordinate is `P(x) / m` for a monic `P` over `L` and a monomial `m`. -/
structure IsFirstLevel (L : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ)
    (x : HahnSeries ℝ κ) (C₁ : Chart k κ) (j₁ : Fin C₁.c) : Prop where
  isMonomialChart : IsMonomialChart (adjoinTuple L ![x]) C₁
  ring_le : C.ring ≤ C₁.ring
  isMonomial : ∀ ψ, IsMonomial C ψ → IsMonomial C₁ ψ
  isAdapted : ∀ ψ, IsAdapted C ψ → IsAdapted C₁ ψ
  hasMonomialDenominators : ∀ A : Subalgebra k (HahnSeries ℝ κ),
    HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)) →
      HasMonomialDenominators C₁ (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ {x}))
  y_eq : ∃ (P : Polynomial (HahnSeries ℝ κ)) (m : HahnSeries ℝ κ), P.Monic ∧
    (∀ j, P.coeff j ∈ L) ∧ IsMonomial C₁ m ∧ m ≠ 0 ∧ C₁.y j₁ = P.eval x / m

variable {N : ℕ} {ν : Fin C.r → ℤ} {h : Polynomial (HahnSeries ℝ κ)}
  {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}

/-- **Lemma V for `x - a` is a first level.** The level coordinate is the new coordinate `h(ϖ)` at index `Fin.last C.c`, and `h(ϖ) = P(x) / z^{d ν}` with `d = deg h` and `P = z^{d ν} h((X - a)^N / z^ν)`, monic of degree `N d` with coefficients in `L`. Monomial denominators over `A[x - a]` give them over `A[x]`, since `a` has a monomial multiplier in `A`. -/
theorem IsExchangeData.isFirstLevel (hC : IsMonomialChart L C) {x a : HahnSeries ℝ κ}
    (haL : a ∈ L) (haR : a ∈ C.ring) (hN : 0 < N)
    (hX : IsExchangeData L C (x - a) N ν h ζ w') :
    IsFirstLevel L C x (exchangeChart C (x - a) N ν h ζ w') (Fin.last C.c) := by
  have hR := ring_le_exchangeChart (C := C) (u := x - a) (N := N) (ν := ν) (h := h) (ζ := ζ)
    (w' := w')
  have hRL : ∀ f ∈ C.ring, f ∈ L := fun f hf => hC.model.localRing_subset hf
  refine ⟨?_, hR, fun ψ hψ => hX.isMonomial_of_isMonomial hψ, fun ψ hψ => hX.isAdapted hC hψ,
    fun A hA => ?_, ?_⟩
  · rw [← adjoinTuple_sub_eq haL]
    exact hX.isMonomialChart hC
  · have hz : ∀ i, (exchangeChart C (x - a) N ν h ζ w').z i ≠ 0 := hX.ζ_ne_zero
    have hxR : x ∈ (exchangeChart C (x - a) N ν h ζ w').ring := by
      have := add_mem hX.u_mem (hR haR)
      rwa [sub_add_cancel] at this
    refine hasMonomialDenominators_trans
      (A := (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ {x})).toSubring) hz
      (fun y hy => Algebra.adjoin_le (Set.union_subset (fun b hb => hR (hA.1 hb))
        (Set.singleton_subset_iff.2 hxR)) hy)
      (hX.hasMonomialDenominators hC hA) fun d hd => ?_
    refine HasMonomialMultiple.of_mem_adjoin hz (fun s hs => ?_) hd
    rcases hs with hs | hs
    · exact .of_mem (Algebra.subset_adjoin (Or.inl hs))
    · rw [Set.mem_singleton_iff.1 hs]
      obtain ⟨b, hb, hbm, hab⟩ := hA.2 a haR
      refine ⟨b, Algebra.subset_adjoin (Or.inl hb), hX.isMonomial_of_isMonomial hbm, ?_⟩
      rw [sub_mul]
      exact sub_mem (mul_mem (Algebra.subset_adjoin (Or.inr rfl))
        (Algebra.subset_adjoin (Or.inl hb))) (Algebra.subset_adjoin (Or.inl hab))
  · have hsL : zMonomial C ν ∈ L := prod_mem fun i _ => zpow_mem (hRL _ (hC.z_mem i)) _
    have hs0 : zMonomial C ν ≠ 0 := zMonomial_ne_zero hC.z_ne_zero ν
    have hcL : ∀ i, h.coeff i ∈ L := fun i => hRL _ (hX.minpoly.coeff_mem i)
    refine ⟨(h.scaleRoots (zMonomial C ν)).comp ((Polynomial.X - Polynomial.C a) ^ N),
      zMonomial C ν ^ h.natDegree, ?_, fun j => ?_, ?_, pow_ne_zero _ hs0, ?_⟩
    · refine ((Polynomial.monic_scaleRoots_iff _).2 hX.minpoly.monic).comp
        ((Polynomial.monic_X_sub_C a).pow N) ?_
      rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      exact hN.ne'
    · have hl : (h.scaleRoots (zMonomial C ν)).comp ((Polynomial.X - Polynomial.C a) ^ N) ∈
          Polynomial.lifts (algebraMap L (HahnSeries ℝ κ)) := by
        obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).1
          ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L (HahnSeries ℝ κ))
            (h.scaleRoots (zMonomial C ν))).2
          fun i => ⟨(⟨_, mul_mem (hcL i) (pow_mem hsL (h.natDegree - i))⟩ : L), by
            rw [Polynomial.coeff_scaleRoots]
            rfl⟩)
        refine (Polynomial.mem_lifts _).2
          ⟨p.comp ((Polynomial.X - Polynomial.C (⟨a, haL⟩ : L)) ^ N), ?_⟩
        rw [Polynomial.map_comp, hp, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C]
        rfl
      obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hl j
      rw [← hc]
      exact c.2
    · exact hX.isMonomial_of_isMonomial
        (isMonomial_pow hC.z_ne_zero ⟨1, isUnitIn_one, ν, by rw [one_mul, zMonomial]⟩ _)
    · show Fin.snoc (α := fun _ => HahnSeries ℝ κ) C.y (h.eval (exchangeUnit C (x - a) N ν))
        (Fin.last C.c) = _
      rw [Fin.snoc_last, eq_div_iff (pow_ne_zero _ hs0), Polynomial.eval_comp,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        show (x - a) ^ N = zMonomial C ν * exchangeUnit C (x - a) N ν by
          rw [exchangeUnit, mul_div_assoc', mul_div_cancel_left₀ _ hs0],
        Polynomial.scaleRoots_eval_mul, mul_comm]

end Singularity.Charts
