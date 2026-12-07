/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.MonomialChart
import Singularity.Charts.RadiusPos
import Singularity.Charts.Stable
import Singularity.Monomialization.Chart.Toric

/-!
# The chart of a toric refinement

Part of Proposition 13.2.2(b) of Volume 10 of the handbook: the chart and the ring of a toric refinement. Let `C = (R_C; x; y; W)` be a monomial chart of `L` and `b_1, …, b_r` a basis of `ℤ^r`. The chart `C' = (R_{C'}; x'; y; W)` has the monomial coordinates `x'_j = x^{b_j}` and the ring `R_{C'}`, the local ring of `R_C[x']` at its centre (`Singularity.Charts.Chart.refine`). If `|x'_j| < 1` for all `j`, and each `x_i = x'^{α_i}` has all exponents `α_{ij} ≥ 1`, then `C'` is a monomial chart of `L` (`isMonomialChart_toricChart`).

The proof follows the book. Every element of `B[x']` is congruent to an element of `B` modulo `(x')`, where `B` is the affine model of `C` (`exists_sub_isInCoordIdeal_refine`). So an element of `R_{C'}` of absolute value less than `1` lies in `(x, y) + (x') ⊆ (x', y)`, which is (C1). Its residue is the residue of an element of `R_C`, so (C3) passes from `C` to `C'`. The values `|x'_j|` are independent because the `b_j` form a basis, which is (C2).

## Main definitions

* `IsInCoordIdeal C f`: `f` lies in the ideal `(z, y)` of `R_C`.
* `zMonomial C a`: the Laurent monomial `x^a` in the monomial coordinates of `C`.
* `zOrder C`: the additive map `a ↦ ∑_i a_i ord(x_i)`, which is `a ↦ ord(x^a)`.
* `toricChart C b`: the chart `C'` with `x'_j = x^{b_j}`.

## Main results

* `isMonomialChart_toricChart`: the chart `C'` of Proposition 13.2.2(b) is a monomial chart.
* `residue_mul`, `residue_div`: the residue is multiplicative on elements of absolute value at most `1`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section LocalRing

variable {A B : Subalgebra k (HahnSeries ℝ κ)}

/-- The local ring `R_B` is closed under sums (Definition 13.1.3). -/
theorem add_mem_localRing {f g : HahnSeries ℝ κ} (hf : f ∈ localRing A) (hg : g ∈ localRing A) :
    f + g ∈ localRing A := by
  obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
  obtain ⟨b, hb, t, ht, ht1, rfl⟩ := hg
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht1
  exact ⟨a * t + s * b, A.add_mem (A.mul_mem ha ht) (A.mul_mem hs hb), s * t, A.mul_mem hs ht,
    by rw [map_mul, hs1, ht1, one_mul], div_add_div a b hs0 ht0⟩

/-- A larger model has a larger local ring (Definition 13.1.3). -/
theorem localRing_mono (h : A ≤ B) : localRing A ⊆ localRing B := by
  rintro f ⟨a, ha, s, hs, hs1, rfl⟩
  exact ⟨a, h ha, s, h hs, hs1, rfl⟩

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
  refine ⟨g₁ + g₂, h₁ + h₂, fun i => add_mem_localRing (hg₁ i) (hg₂ i),
    fun j => add_mem_localRing (hh₁ j) (hh₂ j), ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem IsInCoordIdeal.mul_left {f e : HahnSeries ℝ κ} (he : e ∈ C.ring)
    (hf : IsInCoordIdeal C f) : IsInCoordIdeal C (e * f) := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  refine ⟨fun i => e * g i, fun j => e * h j, fun i => mul_mem_localRing he (hg i),
    fun j => mul_mem_localRing he (hh j), ?_⟩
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
  · exact one_mem_localRing
  · exact mem_localRing_of_mem C.model.zero_mem

theorem isInCoordIdeal_y (j : Fin C.c) : IsInCoordIdeal C (C.y j) := by
  classical
  refine ⟨0, fun j' => if j' = j then 1 else 0, fun _ => mem_localRing_of_mem C.model.zero_mem,
    fun j' => ?_, by simp⟩
  dsimp only
  split_ifs
  · exact one_mem_localRing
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
theorem IsInCoordIdeal.of_subset {C' : Chart k κ} (hR : C.ring ⊆ C'.ring)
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

/-- The ring `R_C` lies in the ring `R_{C'}` of `C' = C.refine z' w'`, the local ring of `R_C[z']` at its centre (Proposition 13.2.2(b), item 1). -/
theorem ring_subset_refine : C.ring ⊆ (C.refine z' w').ring :=
  localRing_mono model_le_refine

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
    (mul_mem_localRing hq (prod_mem_localRing _ fun j _ => hz'mem j))

/-- Proposition 13.2.2(b), the chart: let `C` be a monomial chart of `L` and `b` a basis of `ℤ^r` with `|x^{b_j}| < 1`, such that `x_i = x'^{α_i}` with all `α_{ij} ≥ 1`, where `x'_j = x^{b_j}`. Then `C' = (R_{C'}; x'; y; W)`, with `R_{C'}` the local ring of `R_C[x']` at its centre, is a monomial chart of `L`. -/
theorem isMonomialChart_toricChart (hC : IsMonomialChart L C)
    (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)) (hb : ∀ j, absVal (zMonomial C (b j)) < 1)
    (hα : ∀ i j, 1 ≤ b.repr (Pi.single i 1) j) : IsMonomialChart L (toricChart C b) := by
  have hz := hC.z_ne_zero
  have hzL : ∀ i, C.z i ∈ L := fun i => hC.model.localRing_subset (hC.z_mem i)
  have hz'L : ∀ j, zMonomial C (b j) ∈ L := fun j =>
    prod_mem fun i _ => zpow_mem (hzL i) _
  have hmodel : IsAffineModelIn L (toricChart C b).model :=
    isAffineModelIn_refine hC.model hz'L fun j => (hb j).le
  have habs : ∀ a ∈ (toricChart C b).model, absVal a ≤ 1 := hmodel.2.2.2
  have hR : C.ring ⊆ (toricChart C b).ring := ring_subset_refine
  exact
  { model := hmodel
    z_mem := fun j => mem_localRing_of_mem (z_mem_refine_model (C := C) (w' := C.w) j)
    y_mem := fun j => hR (hC.y_mem j)
    w_mem := fun l => hR (hC.w_mem l)
    z_ne_zero := fun j => zMonomial_ne_zero hz (b j)
    absVal_z_lt_one := hb
    absVal_y_lt_one := hC.absVal_y_lt_one
    maximalIdeal := by
      intro f hf
      refine ⟨fun hf1 => ?_, fun h => IsInCoordIdeal.absVal_lt_one (C := toricChart C b) habs hb
        hC.absVal_y_lt_one h⟩
      obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
      have ha1 : absVal a < 1 := by rwa [map_div₀, hs1, div_one] at hf1
      obtain ⟨a₀, ha₀, had⟩ := exists_sub_isInCoordIdeal_refine ha
      have hadl : absVal (a - a₀) < 1 :=
        IsInCoordIdeal.absVal_lt_one (C := toricChart C b) habs hb hC.absVal_y_lt_one had
      have ha₀1 : absVal a₀ < 1 := by
        rw [show a₀ = a + -(a - a₀) by ring]
        exact absVal.map_add_lt ha1 (by rwa [Valuation.map_neg])
      have hc : IsInCoordIdeal C a₀ := (hC.maximalIdeal a₀ (mem_localRing_of_mem ha₀)).1 ha₀1
      have hc' : IsInCoordIdeal (toricChart C b) a₀ :=
        hc.of_subset hR (isInCoordIdeal_toricChart_z hz b hα)
          (isInCoordIdeal_y (C := toricChart C b))
      rw [show a / s = s⁻¹ * (a₀ + (a - a₀)) by ring]
      exact (hc'.add had).mul_left (inv_mem_localRing (mem_localRing_of_mem hs) hs1)
    residue_algebraicIndependent := hC.residue_algebraicIndependent
    residue_isSeparable := by
      intro f hf
      obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
      obtain ⟨a₀, ha₀, had⟩ := exists_sub_isInCoordIdeal_refine ha
      obtain ⟨s₀, hs₀, hsd⟩ := exists_sub_isInCoordIdeal_refine hs
      have hadl : absVal (a - a₀) < 1 :=
        IsInCoordIdeal.absVal_lt_one (C := toricChart C b) habs hb hC.absVal_y_lt_one had
      have hsdl : absVal (s - s₀) < 1 :=
        IsInCoordIdeal.absVal_lt_one (C := toricChart C b) habs hb hC.absVal_y_lt_one hsd
      have hs₀1 : absVal s₀ = 1 := by
        rw [show s₀ = s - (s - s₀) by ring, Valuation.map_sub_eq_of_lt_left _ (by rwa [hs1]),
          hs1]
      have hres : residue (a / s) = residue (a₀ / s₀) := by
        rw [residue_div (habs a ha) hs1, residue_div (hC.model.2.2.2 a₀ ha₀) hs₀1,
          residue_eq_of_absVal_sub_lt_one hadl, residue_eq_of_absVal_sub_lt_one hsdl]
      rw [hres]
      exact hC.residue_isSeparable _ ⟨a₀, ha₀, s₀, hs₀, hs₀1, rfl⟩
    card_eq_trdeg := hC.card_eq_trdeg
    order_linearIndependent := by
      have h := b.linearIndependent.map' (zOrder C).toIntLinearMap
        (LinearMap.ker_eq_bot.2 (zOrder_injective hC.order_linearIndependent))
      have heq : ⇑(zOrder C).toIntLinearMap ∘ ⇑b = fun j => (zMonomial C (b j)).order :=
        funext fun j => (order_zMonomial hz (b j)).symm
      rw [heq] at h
      exact h
    r_eq := hC.r_eq
    s_eq := hC.s_eq }

end ToricChart

end Singularity.Monomialization
