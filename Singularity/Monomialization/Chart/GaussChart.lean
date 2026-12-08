/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.GaussInvariants

/-!
# The chart of a Gauss extension in Case 1

Proposition 13.2.4 of Volume 10 of the handbook (Gauss extensions), the chart of `F(a)` in Case 1. Let `S = (R_S; x; y; W)` be a monomial chart of `F` and `a` a Gauss element over `F` of radius `|a|`, with `|a| < 1`, such that no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`. Then `a` becomes a new monomial coordinate: the chart `(R'; x, a; y; W)`, where `R'` is the local ring at its centre of the model `B[x, a]` for the model `B` of `S`, is a monomial chart of `F(a)` (`isMonomialChart_gaussChart`).

The proof is that of Proposition 13.2.2(b) (`isMonomialChart_refine_of`). (C1): an element of `B[x, a]` is congruent modulo `(x, a, y)` to an element of `B`, and the elements of `B` of absolute value less than `1` lie in `(x, y)` by (C1) for `S`. For the same reason the residue field of `R'` is that of `R_S`, which gives (C3). (C2): if `|x^m a^n| = 1` then `n = 0` by the hypothesis of Case 1, and then `m = 0` by (C2) for `S`. (C4): Step 3 of the book, `rr(F(a)) = rr(F) + 1` and `s(F(a)) = s(F)` (`Chart/GaussInvariants.lean`), and `trdeg_k F(a) = trdeg_k F + 1`.

The book applies Proposition 13.2.2(a) at once to the exponents of `(a, x)` and of the terms of the polynomials to be made monomials. Here the chart `(R'; x, a; y; W)` comes first, and toric refinement is applied to it afterwards.

## Main definitions

* `snocChart S a`: the chart `S` with the monomial coordinates `(x, a)` and the model of `S`, as data.
* `gaussChart S a`: the chart `(R'; x, a; y; W)`, the refinement of `snocChart S a` with the same coordinates.

## Main results

* `isAffineModelIn_gaussChart`: the model `B[x, a]` is an affine model of `F(a)`.
* `isMonomialChart_gaussChart`: in Case 1, `(R'; x, a; y; W)` is a monomial chart of `F(a)`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The chart `S = (R_S; x; y; W)` with the monomial coordinates `(x, a)` and the model of `S`. It is not a chart of `F(a)`; it is the data from which `gaussChart S a` is built. -/
def snocChart (S : Chart k κ) (a : HahnSeries ℝ κ) : Chart k κ where
  model := S.model
  r := S.r + 1
  c := S.c
  s := S.s
  z := Fin.snoc (α := fun _ => HahnSeries ℝ κ) S.z a
  y := S.y
  w := S.w

/-- The chart `(R'; x, a; y; W)` of `F(a)` in Case 1 of Proposition 13.2.4, for a chart `S = (R_S; x; y; W)` of `F`: its model is `B[x, a]` for the model `B` of `S`, and `R'` is the local ring of `B[x, a]` at its centre. -/
noncomputable def gaussChart (S : Chart k κ) (a : HahnSeries ℝ κ) : Chart k κ :=
  (snocChart S a).refine (snocChart S a).z S.w

variable {S : Chart k κ} {a : HahnSeries ℝ κ}

theorem snocChart_z_castSucc (i : Fin S.r) : (snocChart S a).z i.castSucc = S.z i :=
  Fin.snoc_castSucc (α := fun _ => HahnSeries ℝ κ) ..

theorem snocChart_z_last : (snocChart S a).z (Fin.last S.r) = a :=
  Fin.snoc_last (α := fun _ => HahnSeries ℝ κ) ..

theorem model_le_gaussChart : S.model ≤ (gaussChart S a).model :=
  model_le_refine (C := snocChart S a)

/-- The ring of `S` lies in the ring `R'` of `gaussChart S a`. -/
theorem ring_le_gaussChart : S.ring ≤ (gaussChart S a).ring :=
  (snocChart S a).ring_subset_refine _ _

/-- The ideal `(x, y)` of `R_S` lies in the ideal `(x, a, y)` of `snocChart S a` with the same ring. -/
theorem isInCoordIdeal_snocChart {f : HahnSeries ℝ κ} (hf : IsInCoordIdeal S f) :
    IsInCoordIdeal (snocChart S a) f :=
  IsInCoordIdeal.of_subset (C := S) (C' := snocChart S a) le_rfl (fun (i : Fin S.r) => by
    have h := isInCoordIdeal_z (C := snocChart S a) i.castSucc
    rwa [snocChart_z_castSucc] at h) (isInCoordIdeal_y (C := snocChart S a)) hf

/-- The model `B[x, a]` of `gaussChart S a` is an affine model of `F(a)` when the model `B` of `S` is an affine model of `F`, the `x_i ∈ F` have `|x_i| ≤ 1`, and `|a| ≤ 1`. -/
theorem isAffineModelIn_gaussChart {F : IntermediateField k (HahnSeries ℝ κ)}
    (hS : IsAffineModelIn F S.model) (hzF : ∀ i, S.z i ∈ F) (hz1 : ∀ i, absVal (S.z i) ≤ 1)
    (ha1 : absVal a ≤ 1) : IsAffineModelIn (adjoinOne F a) (gaussChart S a).model := by
  have hzL : ∀ j, (snocChart S a).z j ∈ adjoinOne F a := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [snocChart_z_last]
      exact mem_adjoinOne_self
    · rw [snocChart_z_castSucc]
      exact le_adjoinOne F a (hzF i)
  have hz'1 : ∀ j, absVal ((snocChart S a).z j) ≤ 1 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rwa [snocChart_z_last]
    · rw [snocChart_z_castSucc]
      exact hz1 i
  have hsub : (F : Set (HahnSeries ℝ κ)) ∪ Set.range (fun _ : Unit => a) ⊆
      IntermediateField.adjoin k ((gaussChart S a).model : Set (HahnSeries ℝ κ)) := by
    rintro x (hx | ⟨_, rfl⟩)
    · obtain ⟨p, hp, q, hq, -, rfl⟩ := hS.2.2.1 x hx
      exact div_mem (IntermediateField.subset_adjoin k _ (model_le_gaussChart hp))
        (IntermediateField.subset_adjoin k _ (model_le_gaussChart hq))
    · have h := z_mem_refine_model (C := snocChart S a) (z' := (snocChart S a).z) (w' := S.w) (Fin.last S.r)
      rw [snocChart_z_last] at h
      exact IntermediateField.subset_adjoin k _ h
  refine ⟨?_, ?_, fun f hf => ?_, fun b hb => absVal_le_one_refine (C := snocChart S a) (z' := (snocChart S a).z) (w' := S.w) hS.2.2.2 hz'1 hb⟩
  · show (Algebra.adjoin k ((S.model : Set (HahnSeries ℝ κ)) ∪ Set.range (snocChart S a).z)).FG
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hS.1.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  · have h : Algebra.adjoin k ((S.model : Set (HahnSeries ℝ κ)) ∪ Set.range (snocChart S a).z) ≤
        (adjoinOne F a).toSubalgebra :=
      Algebra.adjoin_le (Set.union_subset (fun x hx => le_adjoinOne F a (hS.2.1 hx))
        (Set.range_subset_iff.2 hzL))
    exact fun x hx => h hx
  · obtain ⟨p, hp, q, hq, hq0, rfl⟩ :=
      exists_div_of_mem_adjoin ((IntermediateField.adjoin_le_iff.2 hsub) hf)
    rw [Algebra.adjoin_eq] at hp hq
    exact ⟨p, hp, q, hq, hq0, rfl⟩

/-- (C2) for `(R'; x, a; y; W)` in Case 1: if `|x^m a^n| = 1` then `n = 0` by the hypothesis of Case 1, and then `m = 0` by (C2) for `S`. -/
theorem linearIndependent_order_snocChart {F : IntermediateField k (HahnSeries ℝ κ)}
    (hS : IsMonomialChart F S) (ha : a ≠ 0)
    (h1 : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0) :
    LinearIndependent ℤ fun j => ((snocChart S a).z j).order := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ i : Fin (S.r + 1), g i • ((snocChart S a).z i).order = 0 := hg
  rw [Fin.sum_univ_castSucc] at hg'
  simp only [snocChart_z_castSucc, snocChart_z_last, zsmul_eq_mul] at hg'
  have hker : adjOrder S a (g (Fin.last S.r), fun i => g i.castSucc) = 0 := by
    rw [adjOrder_apply]
    show g (Fin.last S.r) • a.order + ∑ i, (g i.castSucc : ℝ) * (S.z i).order = 0
    rw [zsmul_eq_mul]
    linarith
  have hmF : zMonomial S (fun i => g i.castSucc) ∈ F := by
    unfold zMonomial
    exact prod_mem fun i _ => zpow_mem (hS.model.localRing_subset (hS.z_mem i)) _
  have hn : g (Fin.last S.r) = 0 := by
    refine h1 _ hmF _ ?_
    have h := (absVal_adjMonomial_eq_one_iff ha hS.z_ne_zero _).2 hker
    rw [adjMonomial] at h
    rwa [mul_comm]
  have hm : ∀ i : Fin S.r, g i.castSucc = 0 := by
    refine Fintype.linearIndependent_iff.1 hS.order_linearIndependent (fun (i : Fin S.r) => g i.castSucc) ?_
    rw [hn, Int.cast_zero, zero_mul, add_zero] at hg'
    simpa only [zsmul_eq_mul] using hg'
  exact fun j => Fin.lastCases hn hm j

/-- Proposition 13.2.4 of Volume 10, the chart in Case 1: let `S = (R_S; x; y; W)` be a monomial chart of `F` and `a ≠ 0` a Gauss element over `F` of radius `|a| < 1` such that no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`. Then `(R'; x, a; y; W)`, with `R'` the local ring of `B[x, a]` at its centre, is a monomial chart of `F(a)`. -/
theorem isMonomialChart_gaussChart {F : IntermediateField k (HahnSeries ℝ κ)}
    (hS : IsMonomialChart F S) (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a)
    (ha : a ≠ 0) (ha1 : absVal a < 1)
    (h1 : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0) :
    IsMonomialChart (adjoinOne F a) (gaussChart S a) := by
  have hzF : ∀ i, S.z i ∈ F := fun i => hS.model.localRing_subset (hS.z_mem i)
  have hz'1 : ∀ j, absVal ((snocChart S a).z j) < 1 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rwa [snocChart_z_last]
    · rw [snocChart_z_castSucc]
      exact hS.absVal_z_lt_one i
  have hz'0 : ∀ j, (snocChart S a).z j ≠ 0 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rwa [snocChart_z_last]
    · rw [snocChart_z_castSucc]
      exact hS.z_ne_zero i
  refine isMonomialChart_refine_of (C := snocChart S a) (z' := (snocChart S a).z) (w' := S.w)
    (isAffineModelIn_gaussChart hS.model hzF (fun i => (hS.absVal_z_lt_one i).le) ha1.le)
    hS.y_mem hS.absVal_y_lt_one
    (fun b hb hb1 => isInCoordIdeal_snocChart ((hS.maximalIdeal b (mem_localRing_of_mem hb)).1 hb1)) ?_ ?_ ?_ hz'1
    hz'0 (isInCoordIdeal_z (C := gaussChart S a)) ?_ (fun l => ring_le_gaussChart (hS.w_mem l))
    hS.residue_algebraicIndependent fun f hf => ?_
  · show ((S.r + 1 + S.c + S.s : ℕ) : Cardinal) = _
    rw [trdeg_adjoinOne_of_transcendental (transcendental_of_isGaussTuple hG ha),
      ← hS.card_eq_trdeg]
    push_cast
    ring
  · show ((S.r + 1 : ℕ) : Cardinal) = _
    rw [ratRank_adjoinOne_of_isGaussTuple hG ha h1, ← hS.r_eq, Nat.cast_add, Nat.cast_one]
  · show (S.s : Cardinal) = _
    rw [residueTrdeg_adjoinOne_of_isGaussTuple hG ha h1]
    exact hS.s_eq
  · exact linearIndependent_order_snocChart hS ha h1
  · obtain ⟨f₀, hf₀, hr⟩ :=
      exists_residue_eq_refine (C := snocChart S a) hS.model.2.2.2 hz'1 hS.absVal_y_lt_one hf
    rw [hr]
    exact hS.residue_isSeparable f₀ hf₀

end Singularity.Monomialization
