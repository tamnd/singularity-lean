/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Refinement

/-!
# Toric refinements of monomial charts

Lemma 20.3.3(a) of Volume 10 of the handbook. Let `C' = (R'; z'; y; w')` be a toric refinement of a monomial chart `C = (R; z; y; w)` of `L`. Then `C'` is a monomial chart of `L`, with maximal ideal `(z', y)R'` and the residue field of `R`. Every monomial and every adapted monomial of `C` is one of `C'`. `C'` has monomial denominators over `R` and over every ring over which `C` has them, and it dominates `C`. A toric refinement of `C'` is a toric refinement of `C`. That `R ⊆ R'` is `Charts.Chart.ring_subset_refine`.

The proof that `C'` is a monomial chart is that of Proposition 13.2.2(b), which `Monomialization.isMonomialChart_refine` carries out for any new monomial coordinates `z'` that lie in `L`, are nonzero with `|z'_j| < 1` and independent orders, and make each `z_i` an element of the ideal `(z', y)` of `R'`. For a toric refinement with exponent matrix `M`:

* each `z_i = ∏_j z'_j ^ M_ij` has some `M_ij ≥ 1`, since `M` has no zero row, so `z_i ∈ z'_j R'`;
* `ord(z_i) = ∑_j M_ij ord(z'_j)`, and `M` is invertible over `ℤ`, so the orders of the `z'_j` are independent because those of the `z_i` are.

The monomials, adapted monomials and monomial denominators come from Lemma 13.2.1(b) and the computation of Proposition 13.2.2(b), since each `z'_j` is a Laurent monomial in `z`. Domination is stated without the perfectness of `k` that the book asks for, because `Charts.Chart.Dominates` does not need it.

## Main results

* `Charts.IsToricRefinement.ne_zero`, in `Singularity.Charts.Stable`: the `z'_j` are nonzero.
* `Charts.IsToricRefinement.isInCoordIdeal_z`: each `z_i` lies in the ideal `(z', y)` of `R'`.
* `Charts.IsToricRefinement.order_linearIndependent`: (C2) for `C'`.
* `Charts.IsToricRefinement.exists_residue_eq`: `κ(R') = κ(R)`.
* `Charts.IsToricRefinement.isMonomialChart`: `C'` is a monomial chart of `L`.
* `Charts.IsToricRefinement.isMonomial`, `Charts.IsToricRefinement.isAdapted`: monomials and adapted monomials of `C` are monomials and adapted monomials of `C'`.
* `Charts.IsToricRefinement.hasMonomialDenominators`, `Charts.IsToricRefinement.hasMonomialDenominators_of`: monomial denominators over `R` and over every ring over which `C` has them.
* `Charts.IsToricRefinement.dominates`: `C'` dominates `C`.
* `Charts.IsToricRefinement.trans`: a toric refinement of `C'` is a toric refinement of `C`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Charts

open Monomialization

open scoped Matrix

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {z' : Fin C.r → HahnSeries ℝ κ}
  {w' : Fin C.s → HahnSeries ℝ κ} {M : Matrix (Fin C.r) (Fin C.r) ℕ}

/-- Each monomial coordinate `z_i` of `C` lies in the ideal `(z', y)` of the ring `R'` of a toric refinement (proof of Lemma 20.3.3(a)): the row `i` of the exponent matrix is not zero, so `z_i = (z'_j ^ (M_ij - 1) ∏_{l ≠ j} z'_l ^ M_il) z'_j` for some `j` with `M_ij ≥ 1`. -/
theorem IsToricRefinement.isInCoordIdeal_z (hT : IsToricRefinement L C z' w' M) (i : Fin C.r) :
    IsInCoordIdeal (C.refine z' w') (C.z i) := by
  classical
  obtain ⟨j, hj⟩ := hT.exists_ne_zero_row i
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hzR : ∀ l, z' l ∈ (C.refine z' w').ring := fun l =>
    mem_localRing_of_mem (z_mem_refine_model (C := C) (w' := w') l)
  have he : C.z i = (z' j ^ n * ∏ l ∈ Finset.univ.erase j, z' l ^ M i l) * z' j := by
    rw [hT.z_eq i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hn, pow_succ]
    ring
  rw [he]
  exact (Monomialization.isInCoordIdeal_z (C := C.refine z' w') j).mul_left (mul_mem
    (pow_mem (hzR j) n) (prod_mem fun l _ => pow_mem (hzR l) _))

/-- The orders of the new monomial coordinates of a toric refinement are linearly independent over `ℤ` when those of `z` are, which is (C2) for `C'` (proof of Lemma 20.3.3(a)). If `∑_j g_j ord(z'_j) = 0`, put `m = g M⁻¹`: then `∑_i m_i ord(z_i) = ∑_j (m M)_j ord(z'_j) = 0`, so `m = 0` and `g = m M = 0`. -/
theorem IsToricRefinement.order_linearIndependent (hT : IsToricRefinement L C z' w' M)
    (hz : ∀ i, C.z i ≠ 0) (hC : LinearIndependent ℤ fun i => (C.z i).order) :
    LinearIndependent ℤ fun j => (z' j).order := by
  classical
  have hz' := hT.ne_zero hz
  have hord : ∀ i, (C.z i).order = ∑ j, ((M i j : ℤ) : ℝ) * (z' j).order := by
    intro i
    have hzm : C.z i = zMonomial (C.refine z' w') fun j => (M i j : ℤ) := by
      rw [hT.z_eq i]
      simp only [zMonomial, zpow_natCast]
      rfl
    rw [hzm, order_zMonomial (C := C.refine z' w') hz']
    rfl
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : zOrder (C.refine z' w') g = 0 := by
    show ∑ j, (g j : ℝ) * (z' j).order = 0
    simpa [zsmul_eq_mul] using hg
  have hm : g ᵥ* (M.map (Nat.cast : ℕ → ℤ))⁻¹ ᵥ* M.map (Nat.cast : ℕ → ℤ) = g := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hT.isUnit_det, Matrix.vecMul_one]
  generalize g ᵥ* (M.map (Nat.cast : ℕ → ℤ))⁻¹ = m at hm
  have hC0 : zOrder C m = zOrder C 0 := by
    rw [map_zero, ← hg', ← hm]
    show ∑ l, (m l : ℝ) * (C.z l).order =
      ∑ j, ((m ᵥ* M.map (Nat.cast : ℕ → ℤ) : Fin C.r → ℤ) j : ℝ) * (z' j).order
    simp only [hord, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul,
      Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hm0 := zOrder_injective hC hC0
  rw [hm0, Matrix.zero_vecMul] at hm
  rw [← hm]
  rfl

/-- The residue field of the ring `R'` of a toric refinement of a monomial chart is that of `R` (Lemma 20.3.3(a)): every element of `R'` has the residue of an element of `R`. The other inclusion holds since `R ⊆ R'` (`Charts.Chart.ring_subset_refine`). -/
theorem IsToricRefinement.exists_residue_eq (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) {f : HahnSeries ℝ κ} (hf : f ∈ (C.refine z' w').ring) :
    ∃ f₀ ∈ C.ring, residue f = residue f₀ :=
  exists_residue_eq_refine hC.model.2.2.2 hT.absVal_lt_one hC.absVal_y_lt_one hf

/-- Lemma 20.3.3(a) of Volume 10, the chart: a toric refinement `C.refine z' w'` of a monomial chart `C` of `L` is a monomial chart of `L`. In particular its maximal ideal is `(z', y)R'` (the field `maximalIdeal` of `Charts.IsRegularLocalChart`). -/
theorem IsToricRefinement.isMonomialChart (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) : IsMonomialChart L (C.refine z' w') :=
  isMonomialChart_refine hC hT.mem hT.absVal_lt_one (hT.ne_zero hC.z_ne_zero) hT.isInCoordIdeal_z
    (hT.order_linearIndependent hC.z_ne_zero hC.order_linearIndependent) hT.w_mem
    hT.residue_algebraicIndependent hT.residue_isSeparable

/-- Each `z_i` is the monomial `∏_j z'_j ^ M_ij` of the toric refinement, written with integer exponents. -/
theorem IsToricRefinement.z_eq_zpow (hT : IsToricRefinement L C z' w' M) (i : Fin C.r) :
    C.z i = ∏ j, (C.refine z' w').z j ^ (M i j : ℤ) := by
  rw [hT.z_eq i]
  exact Finset.prod_congr rfl fun j _ => (zpow_natCast _ _).symm

/-- The monomial coordinates of `C` are monomials of a toric refinement. -/
theorem IsToricRefinement.isMonomial_z (hT : IsToricRefinement L C z' w' M) (i : Fin C.r) :
    IsMonomial (C.refine z' w') (C.z i) :=
  ⟨1, isUnitIn_one, fun j => (M i j : ℤ), by rw [one_mul]; exact hT.z_eq_zpow i⟩

/-- Every monomial of a monomial chart `C` is a monomial of a toric refinement `C'` of `C` (Lemma 20.3.3(a)), by Lemma 13.2.1(b): a unit of `R` is a unit of `R'`, and `z^m = z'^{mM}`. -/
theorem IsToricRefinement.isMonomial (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) {f : HahnSeries ℝ κ} (hf : IsMonomial C f) :
    IsMonomial (C.refine z' w') f :=
  isMonomial_of_dominates hC.model.2.2.2 (hT.isMonomialChart hC).model.2.2.2
    (hT.ne_zero hC.z_ne_zero) (C.ring_subset_refine z' w') (u := fun _ => 1)
    (fun _ => isUnitIn_one) (α := fun i j => (M i j : ℤ))
    (fun i => by rw [one_mul]; exact hT.z_eq_zpow i) hf

/-- Every adapted monomial of a monomial chart `C` is an adapted monomial of a toric refinement `C'` of `C` (Lemma 20.3.3(a)). If `|f| < 1`, then `f / (z_1 ⋯ z_r) ∈ R`, and `z_1 ⋯ z_r = ∏_j z'_j ^ c_j` with `c_j ≥ 1` the sum of the column `j` of the exponent matrix, which is not zero. So `f / (z'_1 ⋯ z'_r) = (f / (z_1 ⋯ z_r)) ∏_j z'_j ^ (c_j - 1) ∈ R'`. -/
theorem IsToricRefinement.isAdapted (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) {f : HahnSeries ℝ κ} (hf : IsAdapted C f) :
    IsAdapted (C.refine z' w') f := by
  have hz' := hT.ne_zero hC.z_ne_zero
  have hR := C.ring_subset_refine z' w'
  refine ⟨hT.isMonomial hC hf.1, fun h => hR (hf.2.1 h), fun h => ?_⟩
  have hzR : ∀ l, z' l ∈ (C.refine z' w').ring := fun l =>
    mem_localRing_of_mem (z_mem_refine_model (C := C) (w' := w') l)
  have hc : ∀ j, 1 ≤ ∑ i, M i j := fun j => by
    obtain ⟨i, hi⟩ := hT.exists_ne_zero_col j
    exact le_trans (Nat.one_le_iff_ne_zero.2 hi)
      (Finset.single_le_sum (f := fun i => M i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hP1 : ∏ i, C.z i = ∏ j, z' j ^ ∑ i, M i j := by
    simp only [hT.z_eq]
    rw [Finset.prod_comm]
    simp only [Finset.prod_pow_eq_pow_sum]
  have hP2 : ∏ j, z' j ^ ∑ i, M i j = (∏ j, z' j ^ (∑ i, M i j - 1)) * ∏ j, z' j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (hc j)]
  have hQ : ∏ j, z' j ^ (∑ i, M i j - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz' j)
  have hP : ∏ j, z' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hz' j
  have he : f / ∏ j, z' j = (f / ∏ i, C.z i) * ∏ j, z' j ^ (∑ i, M i j - 1) := by
    rw [hP1, hP2]
    field_simp
  show f / ∏ j, z' j ∈ (C.refine z' w').ring
  rw [he]
  exact mul_mem (hR (hf.2.2 h)) (prod_mem fun j _ => pow_mem (hzR j) _)

/-- Each new monomial coordinate `z'_j` of a toric refinement is a Laurent monomial `z^a` in the coordinates of `C`, with `a` the row `j` of the inverse of the exponent matrix: the Laurent monomials in `z` form a group of units that contains each `z_i = ∏_l z'_l ^ M_il`, so it contains each `z'_j` (`Charts.mem_of_prod_pow_mem`). -/
theorem IsToricRefinement.exists_eq_zMonomial (hT : IsToricRefinement L C z' w' M)
    (hz : ∀ i, C.z i ≠ 0) (j : Fin C.r) : ∃ a, z' j = zMonomial C a := by
  have hz' := hT.ne_zero hz
  let S : Subgroup (HahnSeries ℝ κ)ˣ :=
    { carrier := {v | ∃ a, (v : HahnSeries ℝ κ) = zMonomial C a}
      mul_mem' := fun {u v} hu hv => by
        obtain ⟨a, ha⟩ := hu
        obtain ⟨b, hb⟩ := hv
        exact ⟨a + b, by rw [Units.val_mul, ha, hb, zMonomial_add hz]⟩
      one_mem' := ⟨0, by rw [Units.val_one, zMonomial_zero]⟩
      inv_mem' := fun {v} hv => by
        obtain ⟨a, ha⟩ := hv
        exact ⟨(-1 : ℤ) • a, by rw [Units.val_inv_eq_inv_val, ha, zMonomial_zsmul, zpow_neg_one]⟩ }
  obtain ⟨a, ha⟩ := mem_of_prod_pow_mem (S := S) (x := fun j => Units.mk0 (z' j) (hz' j))
    hT.isUnit_det (fun i => by
      show ∃ a, ((∏ j, Units.mk0 (z' j) (hz' j) ^ M i j : (HahnSeries ℝ κ)ˣ) : HahnSeries ℝ κ) =
        zMonomial C a
      refine ⟨Pi.single i 1, ?_⟩
      simp only [Units.coe_prod, Units.val_pow_eq_pow_val, Units.val_mk0]
      rw [← hT.z_eq i, zMonomial_single]) j
  exact ⟨a, ha⟩

/-- A toric refinement `C'` of a monomial chart `C` has monomial denominators over the ring `R` of `C` (Lemma 20.3.3(a)), by the computation of Proposition 13.2.2(b) (`Monomialization.hasMonomialDenominators_refine`). -/
theorem IsToricRefinement.hasMonomialDenominators (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) : HasMonomialDenominators (C.refine z' w') C.ring :=
  hasMonomialDenominators_refine hC (hT.isMonomialChart hC) hT.isMonomial_z
    (hT.exists_eq_zMonomial hC.z_ne_zero)

/-- A toric refinement `C'` of a monomial chart `C` has monomial denominators over every ring `A` over which `C` has monomial denominators (Lemma 20.3.3(a)), by Lemma 13.2.1(b). -/
theorem IsToricRefinement.hasMonomialDenominators_of (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) {A : Subring (HahnSeries ℝ κ)}
    (hA : HasMonomialDenominators C A) : HasMonomialDenominators (C.refine z' w') A :=
  hasMonomialDenominators_of_dominates hC.model.2.2.2 (hT.isMonomialChart hC).model.2.2.2
    (hT.ne_zero hC.z_ne_zero) (C.ring_subset_refine z' w') (u := fun _ => 1)
    (fun _ => isUnitIn_one) (α := fun i j => (M i j : ℤ))
    (fun i => by rw [one_mul]; exact hT.z_eq_zpow i) hA (hT.hasMonomialDenominators hC)

/-- A toric refinement `C'` of a monomial chart `C` dominates `C` (Lemma 20.3.3(a)): it has monomial denominators over `R`, and each `z_i` is a monomial of `C'`. The book asks that `k` is perfect here, because its Definition 20.1.6(a) of domination does; `Charts.Chart.Dominates` has no such condition. -/
theorem IsToricRefinement.dominates (hC : IsMonomialChart L C)
    (hT : IsToricRefinement L C z' w' M) : (C.refine z' w').Dominates C :=
  ⟨hT.hasMonomialDenominators hC, hT.isMonomial_z⟩

/-- The refinement by `z''` of a toric refinement `C.refine z' w'` has the model of `C.refine z'' w''`, when each `z'_j` is a product of powers of the `z''_l` (proof of Lemma 20.3.3(a)): `A[z'][z''] = A[z'']`, because `z' ∈ k[z'']`. -/
theorem IsToricRefinement.refine_model_eq {z'' : Fin C.r → HahnSeries ℝ κ}
    {w'' : Fin C.s → HahnSeries ℝ κ} {M' : Matrix (Fin C.r) (Fin C.r) ℕ}
    (hT' : IsToricRefinement L (C.refine z' w') z'' w'' M') :
    ((C.refine z' w').refine z'' w'').model = (C.refine z'' w'').model := by
  refine le_antisymm (Algebra.adjoin_le ?_)
    (Algebra.adjoin_mono (Set.union_subset_union_left _ fun x hx => model_le_refine hx))
  rintro x (hx | ⟨l, rfl⟩)
  · refine (Algebra.adjoin_le ?_ : (C.refine z' w').model ≤ (C.refine z'' w'').model) hx
    rintro y (hy | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hy)
    · rw [show z' j = ∏ l, z'' l ^ M' j l from hT'.z_eq j]
      exact prod_mem fun l _ => pow_mem (z_mem_refine_model (C := C) (w' := w'') l) _
  · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

/-- A toric refinement of a toric refinement of `C` is a toric refinement of `C` (Lemma 20.3.3(a)), with the product of the exponent matrices: `z_i = ∏_l z''_l ^ (M M')_il`, and the two refinements of `C` by `z''` have the same ring (`Charts.IsToricRefinement.refine_model_eq`). -/
theorem IsToricRefinement.trans {z'' : Fin C.r → HahnSeries ℝ κ}
    {w'' : Fin C.s → HahnSeries ℝ κ} {M' : Matrix (Fin C.r) (Fin C.r) ℕ}
    (hT : IsToricRefinement L C z' w' M) (hT' : IsToricRefinement L (C.refine z' w') z'' w'' M') :
    IsToricRefinement L C z'' w'' (M * M') := by
  have hR : ((C.refine z' w').refine z'' w'').ring = (C.refine z'' w'').ring := by
    show localRing _ = localRing _
    rw [hT'.refine_model_eq]
  refine ⟨hT'.mem, hT'.absVal_lt_one, ?_, fun i => ?_, fun l => hR ▸ hT'.w_mem l,
    hT'.residue_algebraicIndependent, hR ▸ hT'.residue_isSeparable⟩
  · rw [show (M * M').map (Nat.cast : ℕ → ℤ) = M.map Nat.cast * M'.map Nat.cast from
      Matrix.map_mul (f := Nat.castRingHom ℤ), Matrix.det_mul]
    exact hT.isUnit_det.mul hT'.isUnit_det
  · rw [hT.z_eq i]
    simp only [show ∀ j, z' j = ∏ l, z'' l ^ M' j l from hT'.z_eq, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, Matrix.mul_apply]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)

end Charts

end Singularity
