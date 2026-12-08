/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Adjunction

/-!
# The chart of toric adjunction

Proposition 13.2.3(c) of Volume 10 of the handbook, the construction of the chart. Let `C = (R_C; x; y; W)` be a monomial chart of `l`, let `U ≠ 0` with `|U| < 1`, let `ν` span the kernel of `a ↦ |(U, x)^a|` on `ℤ × ℤ^r`, and let `ν, b_1, …, b_r` be a basis of `ℤ × ℤ^r` as in Step 3 of the proof (`exists_adjBasis`). Put `ζ = (U, x)^ν` and `x'_j = (U, x)^{b_j}`. For an element `θ` of `Ω` and residue coordinates `W'`, the chart `adjChart C U B θ W'` is `C' = (R_{C'}; x'; θ, y; W')`, where `R_{C'}` is the local ring at the centre of the model `A[x', ζ, ζ^{-1}]`, with `A` the model of `C`. In the book `θ = h(ζ)` for a monic lift `h` of the minimal polynomial of the residue of `ζ`.

This file proves the parts of Steps 3 to 5 of the proof that do not involve `θ`: the model of `C'` is an affine model of `l(U)` when `|x'_j| ≤ 1`, `|ζ| = 1` and `U = x'^α ζ^β` with `α ≥ 0`; each `(U, x)^a` whose coordinates along the `b_j` are all at least `1`, in particular each `x_i` when its coordinates are, lies in the ideal `(x', θ, y)` of `R_{C'}`; and the orders of the `x'_j` are linearly independent, which is (C2).

## Main definitions

* `adjChart C U B θ W'`: the chart `(R_{C'}; x'; θ, y; W')` of Proposition 13.2.3(c).

## Main results

* `absVal_le_one_adjChart`: `|f| ≤ 1` on the model of `C'`.
* `adjMonomial_mem_adjChart_model`: `(U, x)^a = x'^α ζ^β` lies in the model when `α ≥ 0`.
* `isAffineModelIn_adjChart`: the model of `C'` is an affine model of `l(U)`.
* `isInCoordIdeal_adjChart_adjMonomial`: `(U, x)^a` lies in the ideal `(x', θ, y)` when `α ≥ 1`.
* `isInCoordIdeal_adjChart_y`, `isInCoordIdeal_adjChart_θ`: so do `y_j` and `θ`.
* `linearIndependent_order_adjChart`: the orders of the `x'_j` are linearly independent over `ℤ`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The chart `C' = (R_{C'}; x'; θ, y; W')` of Proposition 13.2.3(c), for a basis `B` of `ℤ × ℤ^r`, with `ζ = (U, x)^{B none}` and `x'_j = (U, x)^{B (some j)}`. Its model is `A[x', ζ, ζ^{-1}]` for the model `A` of `C`, its non-monomial coordinates are `θ` followed by those of `C`, and its residue coordinates are `W'`. In the book `θ = h(ζ)`. -/
noncomputable def adjChart (C : Chart k κ) (U : HahnSeries ℝ κ)
    (B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ))) (θ : HahnSeries ℝ κ)
    (w' : Fin C.s → HahnSeries ℝ κ) : Chart k κ where
  model := Algebra.adjoin k (insert (adjMonomial C U (B none))
    (insert (adjMonomial C U (B none))⁻¹
      ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range fun j => adjMonomial C U (B (some j)))))
  r := C.r
  c := C.c + 1
  s := C.s
  z j := adjMonomial C U (B (some j))
  y := Fin.cons θ C.y
  w := w'

variable {C : Chart k κ} {U : HahnSeries ℝ κ}
  {B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ))} {θ : HahnSeries ℝ κ}
  {w' : Fin C.s → HahnSeries ℝ κ}

theorem model_le_adjChart : C.model ≤ (adjChart C U B θ w').model := fun _ ha =>
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl ha)))

/-- The ring of `C` lies in the ring of `C' = adjChart C U B θ W'`. -/
theorem ring_le_adjChart : C.ring ≤ (adjChart C U B θ w').ring := by
  rintro f ⟨a, ha, s, hs, h1, rfl⟩
  exact ⟨a, model_le_adjChart ha, s, model_le_adjChart hs, h1, rfl⟩

theorem zeta_mem_adjChart_model : adjMonomial C U (B none) ∈ (adjChart C U B θ w').model :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem zeta_inv_mem_adjChart_model :
    (adjMonomial C U (B none))⁻¹ ∈ (adjChart C U B θ w').model :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem z_mem_adjChart_model (j : Fin C.r) :
    adjMonomial C U (B (some j)) ∈ (adjChart C U B θ w').model :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))

theorem zeta_zpow_mem_adjChart_model (n : ℤ) :
    adjMonomial C U (B none) ^ n ∈ (adjChart C U B θ w').model := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem zeta_mem_adjChart_model m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem zeta_inv_mem_adjChart_model m

/-- `(U, x)^a = x'^α ζ^β` lies in the model `A[x', ζ, ζ^{-1}]` of `C'` when its coordinates `α` along the `b_j` are nonnegative (Step 3 of the proof of Proposition 13.2.3). -/
theorem adjMonomial_mem_adjChart_model (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0)
    {a : ℤ × (Fin C.r → ℤ)} (ha : ∀ j, 0 ≤ B.repr a (some j)) :
    adjMonomial C U a ∈ (adjChart C U B θ w').model := by
  rw [adjMonomial_basis hU hz B a, Fintype.prod_option]
  refine mul_mem (zeta_zpow_mem_adjChart_model _) (prod_mem fun j _ => ?_)
  rw [← Int.toNat_of_nonneg (ha j), zpow_natCast]
  exact pow_mem (z_mem_adjChart_model j) _

/-- `|f| ≤ 1` on the model `A[x', ζ, ζ^{-1}]` of `C'` when it holds on `A`, `|x'_j| ≤ 1` and `|ζ| = 1`. -/
theorem absVal_le_one_adjChart (hA : ∀ a ∈ C.model, absVal a ≤ 1)
    (hx' : ∀ j, absVal (adjMonomial C U (B (some j))) ≤ 1)
    (hζ : absVal (adjMonomial C U (B none)) = 1) {a : HahnSeries ℝ κ}
    (ha : a ∈ (adjChart C U B θ w').model) : absVal a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | hx | ⟨j, rfl⟩
    · exact hζ.le
    · rw [map_inv₀, hζ, inv_one]
    · exact hA x hx
    · exact hx' j
  | algebraMap c => exact hA _ (C.model.algebraMap_mem c)
  | add x y _ _ hx hy => exact absVal.map_add_le hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

variable {l : IntermediateField k (HahnSeries ℝ κ)}

/-- If the field `l` lies in the field generated by the subalgebra `A`, every element of `l` is a quotient `a / b` with `a, b ∈ A` and `b ≠ 0`. -/
theorem exists_div_of_le_adjoin {A : Subalgebra k (HahnSeries ℝ κ)}
    (hle : l ≤ IntermediateField.adjoin k (A : Set (HahnSeries ℝ κ))) {f : HahnSeries ℝ κ}
    (hf : f ∈ l) : ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f = a / b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hle hf)
  rw [Algebra.adjoin_eq] at ha hb
  by_cases hb0 : b = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hb0]⟩
  · exact ⟨a, ha, b, hb, hb0, rfl⟩

/-- Step 4 of the proof of Proposition 13.2.3: the model `A[x', ζ, ζ^{-1}]` of `C'` is an affine model of `l(U)`, when `|x'_j| ≤ 1`, `|ζ| = 1` and `U = x'^α ζ^β` with `α ≥ 0`. It contains `A` and `U`, so its fraction field contains `l` and `U`. -/
theorem isAffineModelIn_adjChart (hC : IsMonomialChart l C) (hU : U ≠ 0)
    (hx' : ∀ j, absVal (adjMonomial C U (B (some j))) ≤ 1)
    (hζ : absVal (adjMonomial C U (B none)) = 1) (hU1 : ∀ j, 0 ≤ B.repr (1, 0) (some j)) :
    IsAffineModelIn (adjoinOne l U) (adjChart C U B θ w').model := by
  have hz := hC.z_ne_zero
  refine ⟨?_, ?_, fun f hf => ?_, fun a ha => absVal_le_one_adjChart hC.model.2.2.2 hx' hζ ha⟩
  · show (Algebra.adjoin k _).FG
    simp only [← Set.union_insert]
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hC.model.1.sup (Subalgebra.fg_def.2 ⟨_, ((Set.finite_range _).insert _).insert _, rfl⟩)
  · have hle : (adjChart C U B θ w').model ≤ (adjoinOne l U).toSubalgebra := by
      refine Algebra.adjoin_le fun x hx => ?_
      show x ∈ adjoinOne l U
      rcases hx with rfl | rfl | hx | ⟨j, rfl⟩
      · exact adjMonomial_mem hC _
      · exact inv_mem (adjMonomial_mem hC _)
      · exact IntermediateField.subset_adjoin k _ (Or.inl (hC.model.2.1 hx))
      · exact adjMonomial_mem hC _
    exact fun x hx => hle hx
  · have hUmem : U ∈ (adjChart C U B θ w').model := by
      have h10 : adjMonomial C U (1, 0) = U := by simp [adjMonomial, zMonomial_zero]
      have hmem := adjMonomial_mem_adjChart_model (θ := θ) (w' := w') hU hz hU1
      rwa [h10] at hmem
    refine exists_div_of_le_adjoin ?_ hf
    rw [adjoinOne, adjoinTuple, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨_, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 x hx
      exact div_mem (IntermediateField.subset_adjoin k _ (model_le_adjChart ha))
        (IntermediateField.subset_adjoin k _ (model_le_adjChart hb))
    · exact IntermediateField.subset_adjoin k _ hUmem

/-- Step 3 of the proof of Proposition 13.2.3: if the coordinates `α` of `a` along the `b_j` are all at least `1`, then `(U, x)^a = x'^α ζ^β` lies in the ideal `(x')` of `R_{C'}`, a multiple of `x'_i`. -/
theorem isInCoordIdeal_adjChart_adjMonomial (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0)
    {a : ℤ × (Fin C.r → ℤ)} (ha : ∀ j, 1 ≤ B.repr a (some j)) (i : Fin C.r) :
    IsInCoordIdeal (adjChart C U B θ w') (adjMonomial C U a) := by
  classical
  have hsplit : adjMonomial C U a =
      adjMonomial C U (a - B (some i)) * adjMonomial C U (B (some i)) := by
    rw [← adjMonomial_add hU hz, sub_add_cancel]
  have hmem : adjMonomial C U (a - B (some i)) ∈ (adjChart C U B θ w').model := by
    refine adjMonomial_mem_adjChart_model hU hz fun j => ?_
    rw [map_sub, Finsupp.sub_apply, B.repr_self, Finsupp.single_apply]
    have := ha j
    split_ifs <;> omega
  rw [hsplit]
  exact (isInCoordIdeal_z (C := adjChart C U B θ w') i).mul_left (mem_localRing_of_mem hmem)

/-- The non-monomial coordinates `y_j` of `C` lie in the ideal `(x', θ, y)` of `R_{C'}`. -/
theorem isInCoordIdeal_adjChart_y (j : Fin C.c) :
    IsInCoordIdeal (adjChart C U B θ w') (C.y j) :=
  isInCoordIdeal_y (C := adjChart C U B θ w') (j.succ : Fin (C.c + 1))

/-- The new non-monomial coordinate `θ`, which is `h(ζ)` in the book, lies in the ideal `(x', θ, y)` of `R_{C'}`. -/
theorem isInCoordIdeal_adjChart_θ : IsInCoordIdeal (adjChart C U B θ w') θ :=
  isInCoordIdeal_y (C := adjChart C U B θ w') (0 : Fin (C.c + 1))

/-- Step 5 of the proof of Proposition 13.2.3, (C2): if the kernel of `ω = adjOrder C U` is `ℤν` and `B none = ν`, then the orders `ω(b_j)` of the `x'_j` are linearly independent over `ℤ`. -/
theorem linearIndependent_order_adjChart (hU : U ≠ 0) (hz : ∀ i, C.z i ≠ 0)
    {ν : ℤ × (Fin C.r → ℤ)} (hker : ∀ a, adjOrder C U a = 0 ↔ ∃ t : ℤ, a = t • ν)
    (hB : B none = ν) : LinearIndependent ℤ fun j => (adjMonomial C U (B (some j))).order := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : adjOrder C U (∑ j, g j • B (some j)) = 0 := by
    rw [map_sum]
    simp only [map_zsmul]
    simp only [← order_adjMonomial hU hz]
    exact hg
  obtain ⟨t, ht⟩ := (hker _).1 h0
  rw [← hB] at ht
  have hsum : ∑ o, (fun o : Option (Fin C.r) => o.elim (-t) g) o • B o = 0 := by
    rw [Fintype.sum_option]
    show (-t) • B none + ∑ j, g j • B (some j) = 0
    rw [ht, neg_smul, neg_add_cancel]
  exact fun j => Fintype.linearIndependent_iff.1 B.linearIndependent _ hsum (some j)

end Singularity.Monomialization
