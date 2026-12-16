/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.MonomialChart
import Singularity.Charts.RadiusPos
import Singularity.Charts.Stable
import Singularity.Monomialization.Chart.Toric

/-!
# Toric refinement

Proposition 13.2.2(b) of Volume 10 of the handbook, toric refinement. Let `C = (R_C; x; y; W)` be a monomial chart of `L` and `b_1, …, b_r` a basis of `ℤ^r`. The chart `C' = (R_{C'}; x'; y; W)` has the monomial coordinates `x'_j = x^{b_j}` and the ring `R_{C'}`, the local ring of `R_C[x']` at its centre (`Singularity.Charts.Chart.refine`). If `|x'_j| < 1` for all `j`, and each `x_i = x'^{α_i}` has all exponents `α_{ij} ≥ 1`, then `C'` is a monomial chart of `L` (`isMonomialChart_toricChart`). For a finite set `Ψ` of monomials of `C`, Proposition 13.2.2(a) gives a basis for which `C'` dominates `C`, has monomial denominators over `R_C`, and makes every `ψ ∈ Ψ` and every quotient `ψ / φ` with `|ψ / φ| ≤ 1` an adapted monomial (`exists_toricRefinement`).

The proof follows the book. Every element of `B[x']` is congruent to an element of `B` modulo `(x')`, where `B` is the affine model of `C` (`exists_sub_isInCoordIdeal_refine`). So an element of `R_{C'}` of absolute value less than `1` lies in `(x, y) + (x') ⊆ (x', y)`, which is (C1). Its residue is the residue of an element of `R_C`, so (C3) passes from `C` to `C'`. The values `|x'_j|` are independent because the `b_j` form a basis, which is (C2). Every element `t` of `B[x']` has `t (x_1 ⋯ x_r)^M ∈ R_C` for `M` large, which gives the monomial denominators over `R_C`.

## Main definitions

* `IsInCoordIdeal C f`: `f` lies in the ideal `(z, y)` of `R_C`.
* `zMonomial C a`: the Laurent monomial `x^a` in the monomial coordinates of `C`.
* `zOrder C`: the additive map `a ↦ ∑_i a_i ord(x_i)`, which is `a ↦ ord(x^a)`.
* `toricChart C b`: the chart `C'` with `x'_j = x^{b_j}`.

## Main results

* `isMonomialChart_refine`: the chart `C.refine z' w'` is a monomial chart under conditions on `z'` and `w'`, which `Charts.IsToricRefinement.isMonomialChart` also uses.
* `isMonomialChart_refine_of`: the same for a chart `C` that is not a chart of the field, used for Gauss extensions.
* `exists_residue_eq_refine`: the residue field of `C.refine z' w'` is that of `C`.
* `isMonomialChart_toricChart`: the chart `C'` of Proposition 13.2.2(b) is a monomial chart.
* `hasMonomialDenominators_toricChart`: Proposition 13.2.2(b), item 2, `C'` has monomial denominators over `R_C`, through `hasMonomialDenominators_refine`.
* `isAdapted_toricChart`: Proposition 13.2.2(b), item 3, for one monomial.
* `exists_toricRefinement`: Proposition 13.2.2(b).
* `residue_mul`, `residue_div`: the residue is multiplicative on elements of absolute value at most `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section LocalRing

variable {A : Subalgebra k (HahnSeries ℝ κ)}

end LocalRing

section Residue

/-- The residue is additive. -/
theorem residue_add (f g : HahnSeries ℝ κ) : residue (f + g) = residue f + residue g :=
  HahnSeries.coeff_add

/-- An element of absolute value less than `1` has residue `0`. -/
theorem residue_eq_zero_of_absVal_lt_one {f : HahnSeries ℝ κ} (hf : absVal f < 1) :
    residue f = 0 := by
  by_cases hf0 : f = 0
  · simp [residue, hf0]
  rw [absVal_of_ne_zero hf0, Real.toNNReal_lt_one, Real.exp_lt_one_iff] at hf
  exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)

/-- Elements at distance less than `1` have the same residue. -/
theorem residue_eq_of_absVal_sub_lt_one {f g : HahnSeries ℝ κ} (h : absVal (f - g) < 1) :
    residue f = residue g := by
  have h0 := residue_eq_zero_of_absVal_lt_one h
  rw [show f = (f - g) + g by ring, residue_add, h0, zero_add]

theorem residue_C (c : κ) : residue (HahnSeries.C c : HahnSeries ℝ κ) = c := by
  simp [residue, HahnSeries.C_apply]

/-- The residue is multiplicative on elements of absolute value at most `1`. -/
theorem residue_mul {f g : HahnSeries ℝ κ} (hf : absVal f ≤ 1) (hg : absVal g ≤ 1) :
    residue (f * g) = residue f * residue g := by
  rw [← residue_C (residue f * residue g)]
  apply residue_eq_of_absVal_sub_lt_one
  have h : f * g - HahnSeries.C (residue f * residue g) =
      (f - HahnSeries.C (residue f)) * g +
        HahnSeries.C (residue f) * (g - HahnSeries.C (residue g)) := by
    rw [map_mul]
    ring
  rw [h]
  apply absVal.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hg) (absVal_sub_C_residue_lt_one hf)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (absVal_C_le_one _))
      (absVal_sub_C_residue_lt_one hg)

/-- A non-zero series of absolute value `1` has order `0`. -/
theorem order_eq_zero_of_absVal_eq_one {f : HahnSeries ℝ κ} (hf : absVal f = 1) : f.order = 0 := by
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  exact le_antisymm (not_lt.1 fun h => (absVal_lt_one_of_order_pos h).ne hf)
    (order_nonneg_of_absVal_le_one hf0 hf.le)

/-- An element of absolute value `1` has a non-zero residue. -/
theorem residue_ne_zero_of_absVal_eq_one {f : HahnSeries ℝ κ} (hf : absVal f = 1) :
    residue f ≠ 0 := by
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  have h := mt HahnSeries.coeff_order_eq_zero.1 hf0
  rwa [order_eq_zero_of_absVal_eq_one hf] at h

/-- The residue of `a / s` with `|a| ≤ 1` and `|s| = 1` is the quotient of the residues. -/
theorem residue_div {a s : HahnSeries ℝ κ} (ha : absVal a ≤ 1) (hs : absVal s = 1) :
    residue (a / s) = residue a / residue s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have has : absVal (a / s) ≤ 1 := by rwa [map_div₀, hs, div_one]
  rw [eq_div_iff (residue_ne_zero_of_absVal_eq_one hs), ← residue_mul has hs.le,
    div_mul_cancel₀ a hs0]

end Residue

section CoordIdeal

/-- The element `f` lies in the ideal `(z_1, …, z_r, y_1, …, y_c)` of the ring `R_C` of the chart `C`, the right side of (C1) (Definition 13.1.4). -/
def IsInCoordIdeal (C : Chart k κ) (f : HahnSeries ℝ κ) : Prop :=
  ∃ (g : Fin C.r → HahnSeries ℝ κ) (h : Fin C.c → HahnSeries ℝ κ),
    (∀ i, g i ∈ C.ring) ∧ (∀ j, h j ∈ C.ring) ∧ f = ∑ i, g i * C.z i + ∑ j, h j * C.y j

variable {C : Chart k κ}

theorem isInCoordIdeal_zero : IsInCoordIdeal C 0 :=
  ⟨0, 0, fun _ => mem_localRing_of_mem C.model.zero_mem,
    fun _ => mem_localRing_of_mem C.model.zero_mem, by simp⟩

theorem IsInCoordIdeal.add {f g : HahnSeries ℝ κ} (hf : IsInCoordIdeal C f)
    (hg : IsInCoordIdeal C g) : IsInCoordIdeal C (f + g) := by
  obtain ⟨g₁, h₁, hg₁, hh₁, rfl⟩ := hf
  obtain ⟨g₂, h₂, hg₂, hh₂, rfl⟩ := hg
  refine ⟨g₁ + g₂, h₁ + h₂, fun i => add_mem (hg₁ i) (hg₂ i),
    fun j => add_mem (hh₁ j) (hh₂ j), ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem IsInCoordIdeal.mul_left {f e : HahnSeries ℝ κ} (he : e ∈ C.ring)
    (hf : IsInCoordIdeal C f) : IsInCoordIdeal C (e * f) := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  refine ⟨fun i => e * g i, fun j => e * h j, fun i => mul_mem he (hg i),
    fun j => mul_mem he (hh j), ?_⟩
  simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem isInCoordIdeal_sum {ι : Type*} (s : Finset ι) {f : ι → HahnSeries ℝ κ}
    (hf : ∀ i ∈ s, IsInCoordIdeal C (f i)) : IsInCoordIdeal C (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInCoordIdeal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isInCoordIdeal_z (i : Fin C.r) : IsInCoordIdeal C (C.z i) := by
  classical
  refine ⟨fun i' => if i' = i then 1 else 0, 0, fun i' => ?_,
    fun _ => mem_localRing_of_mem C.model.zero_mem, by simp⟩
  dsimp only
  split_ifs
  · exact one_mem _
  · exact mem_localRing_of_mem C.model.zero_mem

theorem isInCoordIdeal_y (j : Fin C.c) : IsInCoordIdeal C (C.y j) := by
  classical
  refine ⟨0, fun j' => if j' = j then 1 else 0, fun _ => mem_localRing_of_mem C.model.zero_mem,
    fun j' => ?_, by simp⟩
  dsimp only
  split_ifs
  · exact one_mem _
  · exact mem_localRing_of_mem C.model.zero_mem

/-- The ideal `(z, y)` lies in the maximal ideal `{|f| < 1}`, when `|b| ≤ 1` on the model and `|z_i|, |y_j| < 1` (the easy half of (C1)). -/
theorem IsInCoordIdeal.absVal_lt_one (hA : ∀ a ∈ C.model, absVal a ≤ 1)
    (hz : ∀ i, absVal (C.z i) < 1) (hy : ∀ j, absVal (C.y j) < 1) {f : HahnSeries ℝ κ}
    (hf : IsInCoordIdeal C f) : absVal f < 1 := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  refine absVal.map_add_lt (absVal.map_sum_lt one_ne_zero fun i _ => ?_)
    (absVal.map_sum_lt one_ne_zero fun j _ => ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
      (absVal_le_one_of_mem_localRing hA (hg i))) (hz i)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le
      (absVal_le_one_of_mem_localRing hA (hh j))) (hy j)

/-- The ideal `(z, y)` of `C` lies in that of `C'` when `R_C ⊆ R_{C'}` and the coordinates of `C` lie in the ideal of `C'`. -/
theorem IsInCoordIdeal.of_subset {C' : Chart k κ} (hR : C.ring ≤ C'.ring)
    (hz : ∀ i, IsInCoordIdeal C' (C.z i)) (hy : ∀ j, IsInCoordIdeal C' (C.y j))
    {f : HahnSeries ℝ κ} (hf : IsInCoordIdeal C f) : IsInCoordIdeal C' f := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  exact (isInCoordIdeal_sum _ fun i _ => (hz i).mul_left (hR (hg i))).add
    (isInCoordIdeal_sum _ fun j _ => (hy j).mul_left (hR (hh j)))

end CoordIdeal

section Refine

variable {C : Chart k κ} {z' : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}

theorem model_le_refine : C.model ≤ (C.refine z' w').model :=
  fun _ ha => Algebra.subset_adjoin (Or.inl ha)

theorem z_mem_refine_model (j : Fin C.r) : z' j ∈ (C.refine z' w').model :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

/-- If `|b| ≤ 1` on the model `B` of `C` and `|z'_j| ≤ 1`, then `|b| ≤ 1` on `B[z']`. -/
theorem absVal_le_one_refine (hA : ∀ a ∈ C.model, absVal a ≤ 1) (hz' : ∀ j, absVal (z' j) ≤ 1)
    {a : HahnSeries ℝ κ} (ha : a ∈ (C.refine z' w').model) : absVal a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact hA x hx
    · exact hz' j
  | algebraMap c => exact hA _ (C.model.algebraMap_mem c)
  | add x y _ _ hx hy => exact absVal.map_add_le hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

/-- The model `B[z']` of `C.refine z' w'` is an affine model of `L` when `B` is one and the `z'_j ∈ L` have `|z'_j| ≤ 1` (proof of Proposition 13.2.2(b)). -/
theorem isAffineModelIn_refine {L : IntermediateField k (HahnSeries ℝ κ)}
    (hA : IsAffineModelIn L C.model) (hz'L : ∀ j, z' j ∈ L) (hz' : ∀ j, absVal (z' j) ≤ 1) :
    IsAffineModelIn L (C.refine z' w').model := by
  refine ⟨?_, ?_, fun f hf => ?_, fun a ha => absVal_le_one_refine hA.2.2.2 hz' ha⟩
  · show (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range z')).FG
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hA.1.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range z', rfl⟩)
  · have h : Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range z') ≤
        L.toSubalgebra :=
      Algebra.adjoin_le (Set.union_subset hA.2.1 (Set.range_subset_iff.2 hz'L))
    exact fun x hx => h hx
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.2.1 f hf
    exact ⟨a, model_le_refine ha, b, model_le_refine hb, hb0, rfl⟩

/-- Every element of `B[z']` is congruent to an element of `B` modulo the ideal `(z', y)` of `C' = C.refine z' w'` (proof of Proposition 13.2.2(b)). -/
theorem exists_sub_isInCoordIdeal_refine {a : HahnSeries ℝ κ}
    (ha : a ∈ (C.refine z' w').model) :
    ∃ a₀ ∈ C.model, IsInCoordIdeal (C.refine z' w') (a - a₀) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact ⟨x, hx, by rw [sub_self]; exact isInCoordIdeal_zero⟩
    · exact ⟨0, C.model.zero_mem, by rw [sub_zero]; exact isInCoordIdeal_z (C := C.refine z' w') j⟩
  | algebraMap c =>
    exact ⟨_, C.model.algebraMap_mem c, by rw [sub_self]; exact isInCoordIdeal_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨x₀, hx₀, hx⟩ := hx
    obtain ⟨y₀, hy₀, hy⟩ := hy
    refine ⟨x₀ + y₀, C.model.add_mem hx₀ hy₀, ?_⟩
    rw [show x + y - (x₀ + y₀) = (x - x₀) + (y - y₀) by ring]
    exact hx.add hy
  | mul x y _ hy' hx hy =>
    obtain ⟨x₀, hx₀, hx⟩ := hx
    obtain ⟨y₀, hy₀, hy⟩ := hy
    refine ⟨x₀ * y₀, C.model.mul_mem hx₀ hy₀, ?_⟩
    rw [show x * y - x₀ * y₀ = y * (x - x₀) + x₀ * (y - y₀) by ring]
    exact (hx.mul_left (mem_localRing_of_mem hy')).add
      (hy.mul_left (mem_localRing_of_mem (model_le_refine hx₀)))

/-- The residues of the elements of `R_{C'}`, for `C' = C.refine z' w'`, are residues of elements of `R_C`, so the residue fields agree, when `|b| ≤ 1` on the model of `C` and `|z'_j|, |y_j| < 1` (proof of Proposition 13.2.2(b) and of Lemma 20.3.3(a)). An element `a / s` of `R_{C'}` has `a ≡ a₀` and `s ≡ s₀` modulo `(z', y)` with `a₀, s₀` in the model of `C`, and then `residue (a / s) = residue (a₀ / s₀)`. -/
theorem exists_residue_eq_refine (hA : ∀ a ∈ C.model, absVal a ≤ 1)
    (hz' : ∀ j, absVal (z' j) < 1) (hy : ∀ j, absVal (C.y j) < 1) {f : HahnSeries ℝ κ}
    (hf : f ∈ (C.refine z' w').ring) : ∃ f₀ ∈ C.ring, residue f = residue f₀ := by
  obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
  have habs : ∀ a ∈ (C.refine z' w').model, absVal a ≤ 1 := fun a ha =>
    absVal_le_one_refine hA (fun j => (hz' j).le) ha
  obtain ⟨a₀, ha₀, had⟩ := exists_sub_isInCoordIdeal_refine ha
  obtain ⟨s₀, hs₀, hsd⟩ := exists_sub_isInCoordIdeal_refine hs
  have hadl : absVal (a - a₀) < 1 :=
    IsInCoordIdeal.absVal_lt_one (C := C.refine z' w') habs hz' hy had
  have hsdl : absVal (s - s₀) < 1 :=
    IsInCoordIdeal.absVal_lt_one (C := C.refine z' w') habs hz' hy hsd
  have hs₀1 : absVal s₀ = 1 := by
    rw [show s₀ = s - (s - s₀) by ring, Valuation.map_sub_eq_of_lt_left _ (by rwa [hs1]), hs1]
  refine ⟨a₀ / s₀, ⟨a₀, ha₀, s₀, hs₀, hs₀1, rfl⟩, ?_⟩
  rw [residue_div (habs a ha) hs1, residue_div (hA a₀ ha₀) hs₀1,
    residue_eq_of_absVal_sub_lt_one hadl, residue_eq_of_absVal_sub_lt_one hsdl]

/-- The chart `C.refine z' w'` is a monomial chart of `L` when its model is an affine model of `L`, the elements of absolute value less than `1` of the model of `C` lie in the ideal `(z, y)` of `C`, the `y_j` lie in `R_C` with `|y_j| < 1`, the numbers of coordinates are those of a monomial chart of `L`, the `z'_j` are nonzero with `|z'_j| < 1` and independent orders, each `z_i` lies in the ideal `(z', y)` of the new ring `R'`, and `w'` satisfies (C3) in `R'`. The chart `C` need not be a chart of `L`: for a Gauss extension `F(a)` (Proposition 13.2.4) it is a chart of `F` with the coordinate `a` added. By `exists_sub_isInCoordIdeal_refine`, an element of `R'` of absolute value less than `1` lies in `(z, y) + (z') ⊆ (z', y)`, which is (C1). -/
theorem isMonomialChart_refine_of {L : IntermediateField k (HahnSeries ℝ κ)}
    (hmodel : IsAffineModelIn L (C.refine z' w').model) (hy : ∀ j, C.y j ∈ C.ring)
    (hy1 : ∀ j, absVal (C.y j) < 1)
    (hmax : ∀ a ∈ C.model, absVal a < 1 → IsInCoordIdeal C a)
    (hcard : ((C.r + C.c + C.s : ℕ) : Cardinal) = Algebra.trdeg k L)
    (hr : (C.r : Cardinal) = ratRank L) (hs : (C.s : Cardinal) = residueTrdeg L)
    (hz'1 : ∀ j, absVal (z' j) < 1) (hz'0 : ∀ j, z' j ≠ 0)
    (hzI : ∀ i, IsInCoordIdeal (C.refine z' w') (C.z i))
    (hord : LinearIndependent ℤ fun j => (z' j).order) (hw : ∀ l, w' l ∈ (C.refine z' w').ring)
    (hwi : AlgebraicIndependent k fun l => residue (w' l))
    (hws : ∀ f ∈ (C.refine z' w').ring,
      IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f)) :
    IsMonomialChart L (C.refine z' w') := by
  have habs : ∀ a ∈ (C.refine z' w').model, absVal a ≤ 1 := hmodel.2.2.2
  have hR : C.ring ≤ (C.refine z' w').ring := C.ring_subset_refine z' w'
  exact
  { model := hmodel
    z_mem := fun j => mem_localRing_of_mem (z_mem_refine_model (C := C) (w' := w') j)
    y_mem := fun j => hR (hy j)
    w_mem := hw
    z_ne_zero := hz'0
    absVal_z_lt_one := hz'1
    absVal_y_lt_one := hy1
    maximalIdeal := by
      intro f hf
      refine ⟨fun hf1 => ?_, fun h => IsInCoordIdeal.absVal_lt_one (C := C.refine z' w') habs hz'1
        hy1 h⟩
      obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
      have ha1 : absVal a < 1 := by rwa [map_div₀, hs1, div_one] at hf1
      obtain ⟨a₀, ha₀, had⟩ := exists_sub_isInCoordIdeal_refine ha
      have hadl : absVal (a - a₀) < 1 :=
        IsInCoordIdeal.absVal_lt_one (C := C.refine z' w') habs hz'1 hy1 had
      have ha₀1 : absVal a₀ < 1 := by
        rw [show a₀ = a + -(a - a₀) by ring]
        exact absVal.map_add_lt ha1 (by rwa [Valuation.map_neg])
      have hc' : IsInCoordIdeal (C.refine z' w') a₀ :=
        (hmax a₀ ha₀ ha₀1).of_subset hR hzI (isInCoordIdeal_y (C := C.refine z' w'))
      rw [show a / s = s⁻¹ * (a₀ + (a - a₀)) by ring]
      exact (hc'.add had).mul_left (inv_mem_localRing (mem_localRing_of_mem hs) hs1)
    residue_algebraicIndependent := hwi
    residue_isSeparable := hws
    card_eq_trdeg := hcard
    order_linearIndependent := hord
    r_eq := hr
    s_eq := hs }

/-- The chart `C.refine z' w'` is a monomial chart of `L` when `C` is one, the `z'_j ∈ L` are nonzero with `|z'_j| < 1` and independent orders, each `z_i` lies in the ideal `(z', y)` of the new ring `R'`, and `w'` satisfies (C3) in `R'` (proof of Proposition 13.2.2(b) and of Lemma 20.3.3(a)). -/
theorem isMonomialChart_refine {L : IntermediateField k (HahnSeries ℝ κ)} (hC : IsMonomialChart L C)
    (hz'L : ∀ j, z' j ∈ L) (hz'1 : ∀ j, absVal (z' j) < 1) (hz'0 : ∀ j, z' j ≠ 0)
    (hzI : ∀ i, IsInCoordIdeal (C.refine z' w') (C.z i))
    (hord : LinearIndependent ℤ fun j => (z' j).order) (hw : ∀ l, w' l ∈ (C.refine z' w').ring)
    (hwi : AlgebraicIndependent k fun l => residue (w' l))
    (hws : ∀ f ∈ (C.refine z' w').ring,
      IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f)) :
    IsMonomialChart L (C.refine z' w') :=
  isMonomialChart_refine_of (isAffineModelIn_refine hC.model hz'L fun j => (hz'1 j).le) hC.y_mem
    hC.absVal_y_lt_one (fun a ha ha1 => (hC.maximalIdeal a (mem_localRing_of_mem ha)).1 ha1)
    hC.card_eq_trdeg hC.r_eq hC.s_eq hz'1 hz'0 hzI hord hw hwi hws

end Refine

section ZMonomial

variable {C : Chart k κ}

/-- The Laurent monomial `x^a = x_1^{a_1} ⋯ x_r^{a_r}` in the monomial coordinates of `C`, for `a ∈ ℤ^r` (Section 13.2). -/
noncomputable def zMonomial (C : Chart k κ) (a : Fin C.r → ℤ) : HahnSeries ℝ κ :=
  ∏ i, C.z i ^ a i

theorem zMonomial_zero : zMonomial C 0 = 1 := by
  simp [zMonomial]

theorem zMonomial_add (hz : ∀ i, C.z i ≠ 0) (a a' : Fin C.r → ℤ) :
    zMonomial C (a + a') = zMonomial C a * zMonomial C a' := by
  simp only [zMonomial, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]

theorem zMonomial_zsmul (n : ℤ) (a : Fin C.r → ℤ) : zMonomial C (n • a) = zMonomial C a ^ n := by
  simp only [zMonomial, Pi.smul_apply, smul_eq_mul, zpow_mul', Finset.prod_zpow]

theorem zMonomial_sum (hz : ∀ i, C.z i ≠ 0) {ι : Type*} (s : Finset ι) (a : ι → Fin C.r → ℤ) :
    zMonomial C (∑ j ∈ s, a j) = ∏ j ∈ s, zMonomial C (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zMonomial_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zMonomial_add hz, ih]

/-- The monomial coordinate `x_i` is `x^{e_i}`. -/
theorem zMonomial_single (i : Fin C.r) : zMonomial C (Pi.single i 1) = C.z i := by
  classical
  rw [zMonomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem zMonomial_ne_zero (hz : ∀ i, C.z i ≠ 0) (a : Fin C.r → ℤ) : zMonomial C a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz i)

/-- In the basis `b`, `x^a = ∏_j (x^{b_j})^{α_j}` with `α_j` the coordinates of `a`. -/
theorem zMonomial_basis (hz : ∀ i, C.z i ≠ 0) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (Fin C.r → ℤ)) (a : Fin C.r → ℤ) :
    zMonomial C a = ∏ j, zMonomial C (b j) ^ b.repr a j := by
  conv_lhs => rw [← b.sum_repr a]
  rw [zMonomial_sum hz]
  simp only [zMonomial_zsmul]

/-- The additive map `a ↦ ∑_i a_i ord(x_i)` on `ℤ^r`, which is `a ↦ ord(x^a) = -log |x^a|` (`order_zMonomial`), the map `ω` of the proof of Proposition 13.2.2(b). -/
noncomputable def zOrder (C : Chart k κ) : (Fin C.r → ℤ) →+ ℝ where
  toFun a := ∑ i, (a i : ℝ) * (C.z i).order
  map_zero' := by simp
  map_add' a a' := by simp [add_mul, Finset.sum_add_distrib]

theorem order_zMonomial (hz : ∀ i, C.z i ≠ 0) (a : Fin C.r → ℤ) :
    (zMonomial C a).order = zOrder C a := by
  classical
  let φ : (Fin C.r → ℤ) →+ ℝ := AddMonoidHom.mk' (fun a => (zMonomial C a).order) fun a a' => by
    rw [zMonomial_add hz, HahnSeries.order_mul (zMonomial_ne_zero hz a) (zMonomial_ne_zero hz a')]
  have ha : a = ∑ i, a i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  show φ a = _
  rw [ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  show a i • (zMonomial C (Pi.single i 1)).order = a i • zOrder C (Pi.single i 1)
  rw [zMonomial_single]
  simp [zOrder, Pi.single_apply]

/-- (C2) makes `ω` injective: if the orders of the `x_i` are linearly independent over `ℤ`, then `a ↦ ord(x^a)` is injective. -/
theorem zOrder_injective (h : LinearIndependent ℤ fun i => (C.z i).order) :
    Function.Injective (zOrder C) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => funext fun i => ?_
  refine Fintype.linearIndependent_iff.1 h a ?_ i
  simpa [zOrder, zsmul_eq_mul] using ha

end ZMonomial

section ToricChart

/-- The chart `C' = (R_{C'}; x'; y; W)` of Proposition 13.2.2(b) for a basis `b` of `ℤ^r`: its monomial coordinates are `x'_j = x^{b_j}`, its ring is the local ring of `R_C[x']` at its centre, and its other coordinates are those of `C`. -/
noncomputable def toricChart (C : Chart k κ) (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)) :
    Chart k κ :=
  C.refine (fun j => zMonomial C (b j)) C.w

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- If all exponents of `x_i = x'^{α_i}` are at least `1`, then `x_i` lies in the ideal `(x')` of `R_{C'}` (proof of Proposition 13.2.2(b)). -/
theorem isInCoordIdeal_toricChart_z (hz : ∀ i, C.z i ≠ 0)
    (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)) (hα : ∀ i j, 1 ≤ b.repr (Pi.single i 1) j)
    (i : Fin C.r) : IsInCoordIdeal (toricChart C b) (C.z i) := by
  classical
  let z' : Fin C.r → HahnSeries ℝ κ := fun j => zMonomial C (b j)
  have hz' : ∀ j, z' j ≠ 0 := fun j => zMonomial_ne_zero hz (b j)
  have hz'mem : ∀ j, z' j ∈ (toricChart C b).ring := fun j =>
    mem_localRing_of_mem (z_mem_refine_model (C := C) (w' := C.w) j)
  have hx : ∀ i, C.z i = 1 * ∏ j, z' j ^ b.repr (Pi.single i 1) j := fun i => by
    rw [one_mul, ← zMonomial_single i]
    exact zMonomial_basis hz b _
  have hq : C.z i / ∏ j, z' j ∈ (toricChart C b).ring :=
    z_div_prod_mem (C := C) (C' := toricChart C b) hz' (u := fun _ => 1)
      (fun _ => isUnitIn_one) hx hz'mem (i := i) (hα i)
  have hP : ∏ j, z' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hz' j
  have he : C.z i = ((C.z i / ∏ j, z' j) * ∏ j ∈ Finset.univ.erase i, z' j) * z' i := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i), div_mul_cancel₀ _ hP]
  rw [he]
  exact (isInCoordIdeal_z (C := toricChart C b) i).mul_left
    (mul_mem hq (prod_mem fun j _ => hz'mem j))

/-- Proposition 13.2.2(b), the chart: let `C` be a monomial chart of `L` and `b` a basis of `ℤ^r` with `|x^{b_j}| < 1`, such that `x_i = x'^{α_i}` with all `α_{ij} ≥ 1`, where `x'_j = x^{b_j}`. Then `C' = (R_{C'}; x'; y; W)`, with `R_{C'}` the local ring of `R_C[x']` at its centre, is a monomial chart of `L`. -/
theorem isMonomialChart_toricChart (hC : IsMonomialChart L C)
    (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)) (hb : ∀ j, absVal (zMonomial C (b j)) < 1)
    (hα : ∀ i j, 1 ≤ b.repr (Pi.single i 1) j) : IsMonomialChart L (toricChart C b) := by
  have hz := hC.z_ne_zero
  have hR : C.ring ≤ (toricChart C b).ring := C.ring_subset_refine _ _
  refine isMonomialChart_refine (z' := fun j => zMonomial C (b j)) (w' := C.w) hC
    (fun j => prod_mem fun i _ => zpow_mem (hC.model.localRing_subset (hC.z_mem i)) _) hb
    (fun j => zMonomial_ne_zero hz (b j)) (isInCoordIdeal_toricChart_z hz b hα) ?_
    (fun l => hR (hC.w_mem l)) hC.residue_algebraicIndependent fun f hf => ?_
  · have h := b.linearIndependent.map' (zOrder C).toIntLinearMap
      (LinearMap.ker_eq_bot.2 (zOrder_injective hC.order_linearIndependent))
    have heq : ⇑(zOrder C).toIntLinearMap ∘ ⇑b = fun j => (zMonomial C (b j)).order :=
      funext fun j => (order_zMonomial hz (b j)).symm
    rw [heq] at h
    exact h
  · obtain ⟨f₀, hf₀, he⟩ := exists_residue_eq_refine hC.model.2.2.2 hb hC.absVal_y_lt_one hf
    rw [he]
    exact hC.residue_isSeparable f₀ hf₀

/-- Products `∏_j z_j^{α_j}` with all `α_j ≥ 0` of elements of `R_B` lie in `R_B`. -/
theorem prod_zpow_mem_localRing {A : Subalgebra k (HahnSeries ℝ κ)} {ι : Type*} [Fintype ι]
    {z : ι → HahnSeries ℝ κ} (hz : ∀ j, z j ∈ localRing A) {α : ι → ℤ} (hα : ∀ j, 0 ≤ α j) :
    ∏ j, z j ^ α j ∈ localRing A :=
  prod_mem fun j _ => by
    rw [← Int.toNat_of_nonneg (hα j), zpow_natCast]
    exact pow_mem (hz j) _

/-- `|x^a| < 1` exactly when `ω(a) = ord(x^a) > 0`. -/
theorem absVal_zMonomial_lt_one_iff (hz : ∀ i, C.z i ≠ 0) (a : Fin C.r → ℤ) :
    absVal (zMonomial C a) < 1 ↔ 0 < zOrder C a := by
  rw [absVal_of_ne_zero (zMonomial_ne_zero hz a), Real.toNNReal_lt_one, Real.exp_lt_one_iff,
    order_zMonomial hz, neg_lt_zero]

/-- `|x^a| = 1` exactly when `ω(a) = ord(x^a) = 0`. -/
theorem absVal_zMonomial_eq_one_iff (hz : ∀ i, C.z i ≠ 0) (a : Fin C.r → ℤ) :
    absVal (zMonomial C a) = 1 ↔ zOrder C a = 0 := by
  rw [absVal_of_ne_zero (zMonomial_ne_zero hz a), Real.toNNReal_eq_one, Real.exp_eq_one_iff,
    order_zMonomial hz, neg_eq_zero]

/-- Every element `t` of `B[z']` has `t (x_1 ⋯ x_r)^N ∈ R_C` for all large `N`, when every `z'_j` has this property (proof of Proposition 13.2.2(b), monomial denominators). -/
theorem exists_mul_pow_mem_of_refine {z' : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}
    (hzmem : ∀ i, C.z i ∈ C.ring)
    (hz' : ∀ j, ∃ M : ℕ, ∀ N, M ≤ N → z' j * (∏ i, C.z i) ^ N ∈ C.ring) {t : HahnSeries ℝ κ}
    (ht : t ∈ (C.refine z' w').model) :
    ∃ M : ℕ, ∀ N, M ≤ N → t * (∏ i, C.z i) ^ N ∈ C.ring := by
  have hP : ∀ N, (∏ i, C.z i) ^ N ∈ C.ring := fun N =>
    pow_mem (prod_mem fun i _ => hzmem i) N
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact ⟨0, fun N _ => mul_mem (mem_localRing_of_mem hx) (hP N)⟩
    · exact hz' j
  | algebraMap c =>
    exact ⟨0, fun N _ => mul_mem (mem_localRing_of_mem (C.model.algebraMap_mem c)) (hP N)⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    refine ⟨max M M', fun N hN => ?_⟩
    rw [add_mul]
    exact add_mem (hM N (le_of_max_le_left hN)) (hM' N (le_of_max_le_right hN))
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    refine ⟨M + M', fun N hN => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [show x * y * (∏ i, C.z i) ^ (M + M' + d) =
      (x * (∏ i, C.z i) ^ (M + d)) * (y * (∏ i, C.z i) ^ M') by ring]
    exact mul_mem (hM _ (by omega)) (hM' _ le_rfl)

/-- Every Laurent monomial `x^a` has `x^a (x_1 ⋯ x_r)^N ∈ R_C` for all large `N`. -/
theorem exists_zMonomial_mul_pow_mem (hz : ∀ i, C.z i ≠ 0) (hzmem : ∀ i, C.z i ∈ C.ring)
    (a : Fin C.r → ℤ) : ∃ M : ℕ, ∀ N, M ≤ N → zMonomial C a * (∏ i, C.z i) ^ N ∈ C.ring := by
  refine ⟨∑ i, (a i).natAbs, fun N hN => ?_⟩
  have h : zMonomial C a * (∏ i, C.z i) ^ N = ∏ i, C.z i ^ (a i + N) := by
    rw [zMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_add₀ (hz i), zpow_natCast]
  rw [h]
  refine prod_zpow_mem_localRing hzmem fun i => ?_
  have hi : (a i).natAbs ≤ ∑ i, (a i).natAbs :=
    Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- The chart `C' = C.refine z' w'` has monomial denominators over `R_C` when `C` and `C'` are monomial charts, the `z_i` are monomials of `C'` and every `z'_j` is a Laurent monomial `z^a` in the coordinates of `C` (proof of Proposition 13.2.2(b), item 2, and of Lemma 20.3.3(a)). An element of `R_{C'}` is `t / u` with `t, u ∈ B[z']` and `|u| = 1`; for `M` large, `b = u (z_1 ⋯ z_r)^M` and `(t / u) b = t (z_1 ⋯ z_r)^M` lie in `R_C`, and `b` is a monomial of `C'`. -/
theorem hasMonomialDenominators_refine {z' : Fin C.r → HahnSeries ℝ κ}
    {w' : Fin C.s → HahnSeries ℝ κ} (hC : IsMonomialChart L C)
    (hC' : IsMonomialChart L (C.refine z' w')) (hmon : ∀ i, IsMonomial (C.refine z' w') (C.z i))
    (hz'C : ∀ j, ∃ a, z' j = zMonomial C a) : HasMonomialDenominators (C.refine z' w') C.ring := by
  have hz := hC.z_ne_zero
  have hz' := hC'.z_ne_zero
  have key : ∀ t ∈ (C.refine z' w').model, ∃ M : ℕ, ∀ N, M ≤ N →
      t * (∏ i, C.z i) ^ N ∈ C.ring := fun t ht =>
    exists_mul_pow_mem_of_refine hC.z_mem (fun j => by
      obtain ⟨a, ha⟩ := hz'C j
      rw [ha]
      exact exists_zMonomial_mul_pow_mem hz hC.z_mem a) ht
  refine ⟨C.ring_subset_refine _ _, fun f hf => ?_⟩
  obtain ⟨t, ht, u, hu, hu1, rfl⟩ := hf
  obtain ⟨M, hM⟩ := key t ht
  obtain ⟨M', hM'⟩ := key u hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu1
    exact zero_ne_one hu1
  refine ⟨u * (∏ i, C.z i) ^ max M M', hM' _ (le_max_right _ _), ?_, ?_⟩
  · exact isMonomial_mul hz' (isMonomial_of_isUnitIn ((isUnitIn_localRing_iff hC'.model.2.2.2).2
      ⟨mem_localRing_of_mem hu, hu1⟩))
      (isMonomial_pow hz' (isMonomial_prod hz' _ fun i _ => hmon i) _)
  · rw [show t / u * (u * (∏ i, C.z i) ^ max M M') = t * (∏ i, C.z i) ^ max M M' by
      field_simp]
    exact hM _ (le_max_left _ _)

/-- Proposition 13.2.2(b), item 2: the chart `C'` has monomial denominators over `R_C`. -/
theorem hasMonomialDenominators_toricChart (hC : IsMonomialChart L C)
    (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)) (hb : ∀ j, absVal (zMonomial C (b j)) < 1)
    (hα : ∀ i j, 1 ≤ b.repr (Pi.single i 1) j) :
    HasMonomialDenominators (toricChart C b) C.ring :=
  hasMonomialDenominators_refine (z' := fun j => zMonomial C (b j)) (w' := C.w) hC
    (isMonomialChart_toricChart hC b hb hα) (fun i =>
      ⟨1, isUnitIn_one, b.repr (Pi.single i 1), by
        rw [one_mul, ← zMonomial_single i]
        exact zMonomial_basis hC.z_ne_zero b _⟩) fun j => ⟨b j, rfl⟩

/-- Proposition 13.2.2(b), adaptedness: a monomial `m = e x^a` of `C`, with `e` a unit of `R_C`, is an adapted monomial of `C'` when the coordinates of `a` in the basis `b` are at least `1` as soon as `|m| < 1`. If `|m| = 1` then `a = 0` by (C2), and `m = e` is a unit; if `|m| < 1` then `m = e x'^α` with `α` positive. -/
theorem isAdapted_toricChart (hC : IsMonomialChart L C)
    (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)) (hb : ∀ j, absVal (zMonomial C (b j)) < 1)
    (hα : ∀ i j, 1 ≤ b.repr (Pi.single i 1) j) {e : HahnSeries ℝ κ} (he : IsUnitIn C.ring e)
    {a : Fin C.r → ℤ} (ha : 0 < zOrder C a → ∀ j, 1 ≤ b.repr a j) :
    IsAdapted (toricChart C b) (e * zMonomial C a) := by
  have hz := hC.z_ne_zero
  have hC' := isMonomialChart_toricChart hC b hb hα
  have hA := hC.model.2.2.2
  have he' : IsUnitIn (toricChart C b).ring e :=
    isUnitIn_of_ring_subset hA hC'.model.2.2.2 (C.ring_subset_refine _ _) he
  have hz'mem : ∀ j, zMonomial C (b j) ∈ (toricChart C b).ring := hC'.z_mem
  have hz' : ∀ j, zMonomial C (b j) ≠ 0 := hC'.z_ne_zero
  have hx : zMonomial C a = ∏ j, zMonomial C (b j) ^ b.repr a j := zMonomial_basis hz b a
  have habs : absVal (e * zMonomial C a) = absVal (zMonomial C a) := by
    rw [map_mul, ((isUnitIn_localRing_iff hA).1 he).2, one_mul]
  refine ⟨⟨e, he', b.repr a, by rw [hx]; rfl⟩, fun h1 => ?_, fun h1 => ?_⟩
  · rw [habs] at h1
    rcases lt_or_eq_of_le h1 with h1 | h1
    · rw [hx]
      exact mul_mem he'.1 (prod_zpow_mem_localRing hz'mem fun j => by
        linarith [ha ((absVal_zMonomial_lt_one_iff hz a).1 h1) j])
    · have h0 : a = 0 := zOrder_injective hC.order_linearIndependent
        (((absVal_zMonomial_eq_one_iff hz a).1 h1).trans (map_zero _).symm)
      rw [h0, zMonomial_zero, mul_one]
      exact he'.1
  · rw [habs] at h1
    have hpos := ha ((absVal_zMonomial_lt_one_iff hz a).1 h1)
    show e * zMonomial C a / ∏ j, zMonomial C (b j) ∈ (toricChart C b).ring
    have h : (∏ j, zMonomial C (b j) ^ b.repr a j) / ∏ j, zMonomial C (b j) =
        ∏ j, zMonomial C (b j) ^ (b.repr a j - 1) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zpow_sub_one₀ (hz' j), div_eq_mul_inv]
    rw [hx, mul_div_assoc, h]
    exact mul_mem he'.1 (prod_zpow_mem_localRing hz'mem fun j => by
      linarith [hpos j])

/-- Proposition 13.2.2(b), toric refinement: let `C = (R_C; x; y; W)` be a monomial chart of `L` and `Ψ` a finite set of monomials of `C`. There are a basis `b_1, …, b_r` of `ℤ^r` and the monomial chart `C' = (R_{C'}; x'; y; W)` of `L` with `x'_j = x^{b_j}`, the same corank and residue coordinates, and `R_{C'}` the local ring of `R_C[x']` at its centre (`toricChart C b`), such that:

1. `R_C ⊆ R_{C'}` and `x_i = x'^{α_i}` with all entries of `α_i` at least `1`, so `C'` dominates `C`;
2. `C'` has monomial denominators over `R_C`, hence over every subring over which `C` has monomial denominators;
3. every `ψ ∈ Ψ` and every quotient `ψ / φ` with `ψ, φ ∈ Ψ` and `|ψ / φ| ≤ 1` is an adapted monomial of `C'`.

The basis comes from Proposition 13.2.2(a) (`exists_basis_one_le_repr`) for `ω(a) = ord(x^a)` and the set `S⁺` of the unit vectors, the exponents of the `ψ` and the differences of these exponents with `ω > 0`. -/
theorem exists_toricRefinement (hC : IsMonomialChart L C) (Ψ : Finset (HahnSeries ℝ κ))
    (hΨ : ∀ ψ ∈ Ψ, IsMonomial C ψ) :
    ∃ b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ), IsMonomialChart L (toricChart C b) ∧
      C.ring ≤ (toricChart C b).ring ∧
      (∀ i, C.z i = ∏ j, zMonomial C (b j) ^ b.repr (Pi.single i 1) j) ∧
      (∀ i j, 1 ≤ b.repr (Pi.single i 1) j) ∧ (toricChart C b).Dominates C ∧
      (∀ A : Subring (HahnSeries ℝ κ), HasMonomialDenominators C A →
        HasMonomialDenominators (toricChart C b) A) ∧
      (∀ ψ ∈ Ψ, IsAdapted (toricChart C b) ψ) ∧
      ∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, absVal (ψ / φ) ≤ 1 → IsAdapted (toricChart C b) (ψ / φ) := by
  classical
  have hz := hC.z_ne_zero
  have hA := hC.model.2.2.2
  have hΨ' : ∀ ψ : Ψ, ∃ e, IsUnitIn C.ring e ∧ ∃ m : Fin C.r → ℤ,
      (ψ : HahnSeries ℝ κ) = e * zMonomial C m := fun ψ => hΨ ψ ψ.2
  choose e he a ha using hΨ'
  let S : Finset (Fin C.r → ℤ) := Finset.univ.image (fun i => Pi.single i 1) ∪
    Finset.univ.image a ∪ Finset.univ.image (fun p : Ψ × Ψ => a p.1 - a p.2)
  obtain ⟨b₀, hb₀, hb₀S⟩ := exists_basis_one_le_repr (zOrder C)
    (zOrder_injective hC.order_linearIndependent) (S.filter fun x => 0 < zOrder C x)
    (fun x hx => (Finset.mem_filter.1 hx).2)
  let b := b₀.reindex (finCongr (Module.finrank_fin_fun ℤ))
  have hbS : ∀ x ∈ S, 0 < zOrder C x → ∀ j, 1 ≤ b.repr x j := fun x hx hx0 j => by
    rw [Module.Basis.repr_reindex_apply]
    exact hb₀S x (Finset.mem_filter.2 ⟨hx, hx0⟩) _
  have hb : ∀ j, absVal (zMonomial C (b j)) < 1 := fun j => by
    rw [absVal_zMonomial_lt_one_iff hz, Module.Basis.reindex_apply]
    exact hb₀ _
  have hα : ∀ i j, 1 ≤ b.repr (Pi.single i 1) j := fun i =>
    hbS _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      ((absVal_zMonomial_lt_one_iff hz _).1 (by
        rw [zMonomial_single]
        exact hC.absVal_z_lt_one i))
  have hC' := isMonomialChart_toricChart hC b hb hα
  have hR : C.ring ≤ (toricChart C b).ring := C.ring_subset_refine _ _
  have hx : ∀ i, C.z i = ∏ j, zMonomial C (b j) ^ b.repr (Pi.single i 1) j := fun i => by
    rw [← zMonomial_basis hz b, zMonomial_single]
  have hD := hasMonomialDenominators_toricChart hC b hb hα
  have hmon : ∀ i, IsMonomial (toricChart C b) (C.z i) := fun i =>
    ⟨1, isUnitIn_one, b.repr (Pi.single i 1), by rw [one_mul]; exact hx i⟩
  have hadapt : ∀ u, IsUnitIn C.ring u → ∀ x ∈ S, IsAdapted (toricChart C b) (u * zMonomial C x) :=
    fun u hu x hxS => isAdapted_toricChart hC b hb hα hu (hbS x hxS)
  refine ⟨b, hC', hR, hx, hα, ⟨hD, hmon⟩, fun A hAm => ?_, fun ψ hψ => ?_,
    fun ψ hψ φ hφ _ => ?_⟩
  · exact hasMonomialDenominators_of_dominates hA hC'.model.2.2.2 hC'.z_ne_zero hR
      (u := fun _ => 1) (fun _ => isUnitIn_one) (α := fun i j => b.repr (Pi.single i 1) j)
      (fun i => by rw [one_mul]; exact hx i) hAm hD
  · rw [show ψ = _ from ha ⟨ψ, hψ⟩]
    exact hadapt _ (he _) _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  · have hsub : zMonomial C (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) =
        zMonomial C (a ⟨ψ, hψ⟩) / zMonomial C (a ⟨φ, hφ⟩) := by
      rw [eq_div_iff (zMonomial_ne_zero hz _), ← zMonomial_add hz, sub_add_cancel]
    rw [show ψ = _ from ha ⟨ψ, hψ⟩, show φ = _ from ha ⟨φ, hφ⟩,
      show e ⟨ψ, hψ⟩ * zMonomial C (a ⟨ψ, hψ⟩) / (e ⟨φ, hφ⟩ * zMonomial C (a ⟨φ, hφ⟩)) =
        (e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹) * zMonomial C (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) by
      rw [hsub, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring]
    exact hadapt _ (isUnitIn_mul (he _) (isUnitIn_inv (he _))) _
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(⟨ψ, hψ⟩, ⟨φ, hφ⟩), Finset.mem_univ _, rfl⟩))

end ToricChart

end Singularity.Monomialization
