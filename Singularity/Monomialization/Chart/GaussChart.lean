/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Chart.OneModel

/-!
# Gauss extensions in Case 1

Proposition 13.2.4 of Volume 10 of the handbook (Gauss extensions), the chart of `F(a)` in Case 1. Let `S = (R_S; x; y; W)` be a monomial chart of `F` and `a` a Gauss element over `F` of radius `|a|`, with `|a| < 1`, such that no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`. Then `a` becomes a new monomial coordinate: the chart `(R'; x, a; y; W)`, where `R'` is the local ring at its centre of the model `B[x, a]` for the model `B` of `S`, is a monomial chart of `F(a)` (`isMonomialChart_gaussChart`). If `S` has monomial denominators over an affine model `A_F` of `F`, this chart has monomial denominators over `A_F[a]` (Step 8), and a toric refinement of it makes finitely many given `P(a)` monomials (Step 7). With Lemma 13.2.5 this proves that `F(a)` has LM in Case 1 when `F` is finitely generated and has LM (`hasLM_adjoinOne_caseOne`).

The proof is that of Proposition 13.2.2(b) (`isMonomialChart_refine_of`). (C1): an element of `B[x, a]` is congruent modulo `(x, a, y)` to an element of `B`, and the elements of `B` of absolute value less than `1` lie in `(x, y)` by (C1) for `S`. For the same reason the residue field of `R'` is that of `R_S`, which gives (C3). (C2): if `|x^m a^n| = 1` then `n = 0` by the hypothesis of Case 1, and then `m = 0` by (C2) for `S`. (C4): Step 3 of the book, `rr(F(a)) = rr(F) + 1` and `s(F(a)) = s(F)` (`Chart/GaussInvariants.lean`), and `trdeg_k F(a) = trdeg_k F + 1`.

The book applies Proposition 13.2.2(a) at once to the exponents of `(a, x)` and of the terms of the polynomials to be made monomials. Here the chart `(R'; x, a; y; W)` comes first, and toric refinement is applied to it afterwards.

## Main definitions

* `snocChart S a`: the chart `S` with the monomial coordinates `(x, a)` and the model of `S`, as data.
* `gaussChart S a`: the chart `(R'; x, a; y; W)`, the refinement of `snocChart S a` with the same coordinates.

## Main results

* `isAffineModelIn_gaussChart`: the model `B[x, a]` is an affine model of `F(a)`.
* `isMonomialChart_gaussChart`: in Case 1, `(R'; x, a; y; W)` is a monomial chart of `F(a)`.
* `isMonomial_aeval_of_dominant`, `isMonomial_aeval_of_isGaussTuple`: Step 7, `P(a)` is a monomial once its terms are monomials, one of them is dominant, and their quotients of absolute value at most `1` lie in the ring.
* `exists_chart_isMonomial_aeval_caseOne` and `hasLM_adjoinOne_caseOne`: in Case 1, finitely many `P(a)` are monomials of one chart with monomial denominators over `A_F[a]`, so `F(a)` has LM. `hasLMWith_adjoinOne_caseOne` keeps a property of the charts (`HasLMWith`).
* `hasMonomialDenominators_gaussChart`: if `S` has monomial denominators over an affine model `A_F` of `F`, then `(R'; x, a; y; W)` has monomial denominators over `A_F[a]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts Polynomial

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

/-- The monomial coordinates `x, a` of `gaussChart S a` are non-zero when `a` and the `x_i` are. -/
theorem gaussChart_z_ne_zero (hz : ∀ i, S.z i ≠ 0) (ha : a ≠ 0) (j : Fin (gaussChart S a).r) :
    (gaussChart S a).z j ≠ 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact (snocChart_z_last (S := S) (a := a)).symm ▸ ha
  · exact (snocChart_z_castSucc (S := S) (a := a) i).symm ▸ hz i

/-- The model `B[x, a]` of `gaussChart S a` has absolute values at most `1` when `S` is a monomial chart and `|a| ≤ 1`. -/
theorem absVal_le_one_gaussChart {F : IntermediateField k (HahnSeries ℝ κ)}
    (hS : IsMonomialChart F S) (ha1 : absVal a ≤ 1) :
    ∀ b ∈ (gaussChart S a).model, absVal b ≤ 1 :=
  (isAffineModelIn_gaussChart hS.model (fun i => hS.model.localRing_subset (hS.z_mem i))
    (fun i => (hS.absVal_z_lt_one i).le) ha1).2.2.2

/-- A monomial of `S` is a monomial of `gaussChart S a`: the units of `R_S` are units of `R'`, and the `x_i` are coordinates of `gaussChart S a`. -/
theorem isMonomial_gaussChart {F : IntermediateField k (HahnSeries ℝ κ)}
    (hS : IsMonomialChart F S) (ha : a ≠ 0) (ha1 : absVal a ≤ 1) {d : HahnSeries ℝ κ}
    (hd : IsMonomial S d) : IsMonomial (gaussChart S a) d :=
  isMonomial_of_subchart hS.model.2.2.2 (absVal_le_one_gaussChart hS ha1)
    (gaussChart_z_ne_zero hS.z_ne_zero ha) ring_le_gaussChart (fun i => by
      have h := isMonomial_z (C := gaussChart S a) i.castSucc
      rwa [show (gaussChart S a).z i.castSucc = S.z i from snocChart_z_castSucc i] at h) hd

/-- The element `a` is a monomial of `gaussChart S a`, its last coordinate. -/
theorem isMonomial_self_gaussChart : IsMonomial (gaussChart S a) a := by
  have h := isMonomial_z (C := gaussChart S a) (Fin.last S.r)
  rwa [show (gaussChart S a).z (Fin.last S.r) = a from snocChart_z_last] at h

/-- Every element `t` of `R_S[a]` has a monomial `d ∈ A_F` of `S` with `t d ∈ A_F[a]`, when `S` has monomial denominators over `A_F`: the coefficients of `t` are cleared one by one. -/
theorem exists_mul_mem_adjoin_insert {A : Subalgebra k (HahnSeries ℝ κ)} (hz : ∀ i, S.z i ≠ 0)
    (hA : HasMonomialDenominators S A) {t : HahnSeries ℝ κ}
    (ht : t ∈ Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ)))) :
    ∃ d ∈ A, IsMonomial S d ∧ t * d ∈ Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ))) := by
  have hAa : ∀ x ∈ A, x ∈ Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ))) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, A.one_mem, isMonomial_one, by
        rw [mul_one]
        exact Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    · obtain ⟨d, hd, hdm, hxd⟩ := hA.2 x hx
      exact ⟨d, hd, hdm, hAa _ hxd⟩
  | algebraMap c =>
    exact ⟨1, A.one_mem, isMonomial_one, by
      rw [mul_one]
      exact Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hm₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hm₂, h₂⟩ := hy
    refine ⟨d₁ * d₂, A.mul_mem hd₁ hd₂, isMonomial_mul hz hm₁ hm₂, ?_⟩
    rw [show (x + y) * (d₁ * d₂) = x * d₁ * d₂ + y * d₂ * d₁ by ring]
    exact add_mem (mul_mem h₁ (hAa _ hd₂)) (mul_mem h₂ (hAa _ hd₁))
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hm₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hm₂, h₂⟩ := hy
    refine ⟨d₁ * d₂, A.mul_mem hd₁ hd₂, isMonomial_mul hz hm₁ hm₂, ?_⟩
    rw [show x * y * (d₁ * d₂) = x * d₁ * (y * d₂) by ring]
    exact mul_mem h₁ h₂

/-- Proposition 13.2.4 of Volume 10, Step 8 in Case 1: if the monomial chart `S` of `F` has monomial denominators over `A_F` and `|a| ≤ 1`, then `(R'; x, a; y; W)` has monomial denominators over `A_F[a]`. An element of `R'` is `t / u` with `t, u ∈ B[x, a] ⊆ R_S[a]` and `|u| = 1`; with monomials `d, d' ∈ A_F` of `S` such that `t d` and `u d'` lie in `A_F[a]`, the monomial `u d d'` lies in `A_F[a]` and so does `(t / u) u d d'`. -/
theorem hasMonomialDenominators_gaussChart {F : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hS : IsMonomialChart F S)
    (hA : HasMonomialDenominators S A) (ha : a ≠ 0) (ha1 : absVal a ≤ 1) :
    HasMonomialDenominators (gaussChart S a)
      (Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ)))) := by
  have hz := gaussChart_z_ne_zero hS.z_ne_zero ha
  have hB := absVal_le_one_gaussChart hS ha1
  have haR : a ∈ (gaussChart S a).ring := by
    have h := z_mem_refine_model (C := snocChart S a) (z' := (snocChart S a).z) (w' := S.w)
      (Fin.last S.r)
    rw [snocChart_z_last] at h
    exact mem_localRing_of_mem h
  have hmon : ∀ d, IsMonomial S d → IsMonomial (gaussChart S a) d :=
    fun d hd => isMonomial_gaussChart hS ha ha1 hd
  have hBR : ∀ t ∈ (gaussChart S a).model,
      t ∈ Algebra.adjoin k (insert a (S.ring : Set (HahnSeries ℝ κ))) := by
    intro t ht
    refine (Algebra.adjoin_le (Set.union_subset (fun x hx => ?_) (Set.range_subset_iff.2 fun j => ?_))) ht
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (mem_localRing_of_mem hx))
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [snocChart_z_last]
        exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · rw [snocChart_z_castSucc]
        exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hS.z_mem i))
  refine ⟨fun x hx => (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨haR,
    fun y hy => ring_le_gaussChart (hA.1 hy)⟩)) hx, fun f hf => ?_⟩
  obtain ⟨t, ht, u, hu, hu1, rfl⟩ := hf
  obtain ⟨d, hd, hdm, htd⟩ := exists_mul_mem_adjoin_insert hS.z_ne_zero hA (hBR t ht)
  obtain ⟨d', hd', hdm', hud'⟩ := exists_mul_mem_adjoin_insert hS.z_ne_zero hA (hBR u hu)
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
  have hAa : ∀ x ∈ A, x ∈ Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ))) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  refine ⟨u * d' * d, mul_mem hud' (hAa _ hd), isMonomial_mul hz (isMonomial_mul hz
    (isMonomial_of_isUnitIn ((isUnitIn_localRing_iff hB).2 ⟨mem_localRing_of_mem hu, hu1⟩))
    (hmon _ hdm')) (hmon _ hdm), ?_⟩
  rw [show t / u * (u * d' * d) = t * d * d' by field_simp]
  exact mul_mem htd (hAa _ hd')

/-- Step 7 of the proof of Proposition 13.2.4 and Step 6 of the proof of Theorem 15.2.3 of Volume 10: let `P ≠ 0` be a polynomial over `F` and `a ≠ 0` such that some term `G_{i_0} a^{i_0}` with `G_{i_0} ≠ 0` has `|P(a)| = |G_{i_0}| |a|^{i_0}` and every term has `|G_i| |a|^i ≤ |P(a)|`. If, in a chart `C` whose model has absolute values at most `1`, every term `G_i a^i` with `G_i ≠ 0` is a monomial and every quotient `G_i a^i / G_{i_0} a^{i_0}` of absolute value at most `1` lies in `R_C`, then `P(a)` is a monomial of `C`: `P(a) = G_{i_0} a^{i_0} Σ` where `Σ ∈ R_C` and `|Σ| = 1`, so `Σ` is a unit of `R_C`. -/
theorem isMonomial_aeval_of_dominant {F : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (ha : a ≠ 0) (hB : ∀ b ∈ C.model, absVal b ≤ 1) (hz : ∀ i, C.z i ≠ 0)
    {p : F[X]} {i₀ : ℕ} (hi₀ : p.coeff i₀ ≠ 0)
    (habs : absVal (aeval a p) = absVal (p.coeff i₀ : HahnSeries ℝ κ) * absVal a ^ i₀)
    (hle : ∀ i, absVal (p.coeff i : HahnSeries ℝ κ) * absVal a ^ i ≤ absVal (aeval a p))
    (hmon : ∀ i, p.coeff i ≠ 0 → IsMonomial C ((p.coeff i : HahnSeries ℝ κ) * a ^ i))
    (hdiv : ∀ i, p.coeff i ≠ 0 →
      absVal ((p.coeff i : HahnSeries ℝ κ) * a ^ i / ((p.coeff i₀ : HahnSeries ℝ κ) * a ^ i₀)) ≤ 1 →
      (p.coeff i : HahnSeries ℝ κ) * a ^ i / ((p.coeff i₀ : HahnSeries ℝ κ) * a ^ i₀) ∈ C.ring) :
    IsMonomial C (aeval a p) := by
  set φ : HahnSeries ℝ κ := (p.coeff i₀ : HahnSeries ℝ κ) * a ^ i₀ with hφdef
  have hφ0 : φ ≠ 0 := mul_ne_zero (by simpa using hi₀) (pow_ne_zero _ ha)
  have hφ : absVal (aeval a p) = absVal φ := by rw [habs, hφdef, map_mul, map_pow]
  have hsum : aeval a p = φ * ∑ i ∈ Finset.range (p.natDegree + 1),
      (p.coeff i : HahnSeries ℝ κ) * a ^ i / φ := by
    rw [Finset.mul_sum, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_div_assoc', mul_div_right_comm, div_self hφ0, one_mul]
    rfl
  have hsumR : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : HahnSeries ℝ κ) * a ^ i / φ ∈
      C.ring := by
    refine sum_mem fun i _ => ?_
    by_cases hi : p.coeff i = 0
    · simp [hi, zero_mem]
    · refine hdiv i hi ?_
      rw [map_div₀]
      refine div_le_one_of_le₀ ?_ (by positivity)
      rw [map_mul, map_pow, ← hφ]
      exact hle i
  have hsum1 : absVal (∑ i ∈ Finset.range (p.natDegree + 1),
      (p.coeff i : HahnSeries ℝ κ) * a ^ i / φ) = 1 := by
    have h := congrArg absVal hsum
    rw [map_mul, hφ] at h
    exact (mul_eq_left₀ ((Valuation.ne_zero_iff _).2 hφ0)).1 h.symm
  rw [hsum]
  exact isMonomial_mul hz (hmon i₀ hi₀)
    (isMonomial_of_isUnitIn ((isUnitIn_localRing_iff hB).2 ⟨hsumR, hsum1⟩))

/-- Proposition 13.2.4 of Volume 10, Step 7: let `a ≠ 0` be a Gauss element over `F` and `P ≠ 0` a polynomial over `F`. If, in a chart `C` whose model has absolute values at most `1`, every term `G_i a^i` of `P(a)` with `G_i ≠ 0` is a monomial and every quotient of two such terms of absolute value at most `1` lies in `R_C`, then `P(a)` is a monomial of `C`, by `isMonomial_aeval_of_dominant` for a term `G_{i_0} a^{i_0}` of largest absolute value. -/
theorem isMonomial_aeval_of_isGaussTuple {F : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a) (ha : a ≠ 0)
    (hB : ∀ b ∈ C.model, absVal b ≤ 1) (hz : ∀ i, C.z i ≠ 0) {p : F[X]} (hp : p ≠ 0)
    (hmon : ∀ i, p.coeff i ≠ 0 → IsMonomial C ((p.coeff i : HahnSeries ℝ κ) * a ^ i))
    (hdiv : ∀ i j, p.coeff i ≠ 0 → p.coeff j ≠ 0 →
      absVal ((p.coeff i : HahnSeries ℝ κ) * a ^ i / ((p.coeff j : HahnSeries ℝ κ) * a ^ j)) ≤ 1 →
      (p.coeff i : HahnSeries ℝ κ) * a ^ i / ((p.coeff j : HahnSeries ℝ κ) * a ^ j) ∈ C.ring) :
    IsMonomial C (aeval a p) := by
  obtain ⟨i₀, hi₀, habs⟩ := exists_absVal_aeval_eq_of_isGaussTuple hG hp
  exact isMonomial_aeval_of_dominant ha hB hz hi₀ habs
    (fun i => absVal_coeff_mul_le_of_isGaussTuple hG p i) hmon fun i hi => hdiv i i₀ hi hi₀

/-- Proposition 13.2.4 of Volume 10, Steps 4 to 8 in Case 1: let `F` have LM with charts satisfying `Φ`, `A_F` an affine model of `F`, and `a ≠ 0` a Gauss element over `F` with `|a| < 1` such that no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`. For every finite set `𝒫` of non-zero polynomials over `F` there is a monomial chart of `F(a)` with monomial denominators over `A_F[a]` in which every `P(a)`, `P ∈ Ps`, is a monomial. The chart is a toric refinement (Proposition 13.2.2(b)) of `(R'; x, a; y; W)` for a chart `S` of `F` in which the coefficients of the `P` are monomials; it makes the terms `G_{P,i} a^i` and their quotients of absolute value at most `1` adapted, and Step 7 applies. If toric refinements keep a property `Φ'` of charts, and the chart `(R'; x, a; y; W)` built on a chart of `F` with property `Φ` has `Φ'`, then the chart has `Φ'`. -/
theorem exists_chart_isMonomial_aeval_caseOne {F : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} {Φ Φ' : Chart k κ → Prop} (hF : HasLMWith F Φ)
    (hΦ : ∀ S : Chart k κ, Φ S → Φ' (gaussChart S a))
    (hΦt : ∀ (C : Chart k κ) (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)), Φ' C →
      Φ' (toricChart C b))
    (hA : IsAffineModelIn F A)
    (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a) (ha : a ≠ 0)
    (ha1 : absVal a < 1) (h1 : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0)
    (Ps : Finset F[X]) (hPs : ∀ P ∈ Ps, P ≠ 0) :
    ∃ C : Chart k κ, IsMonomialChart (adjoinOne F a) C ∧
      HasMonomialDenominators C (Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ)))) ∧
      (∀ P ∈ Ps, IsMonomial C (aeval a P)) ∧ Φ' C := by
  classical
  let Ψ₀ : Finset (HahnSeries ℝ κ) :=
    Ps.biUnion fun P => P.support.image fun i => (P.coeff i : HahnSeries ℝ κ)
  have hΨ₀ : ∀ ψ ∈ Ψ₀, ψ ∈ F ∧ ψ ≠ 0 := by
    intro ψ hψ
    obtain ⟨P, -, hψ⟩ := Finset.mem_biUnion.1 hψ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨(P.coeff i).2, by simpa using mem_support_iff.1 hi⟩
  obtain ⟨S, hS, hSA, hSΨ, hΦS⟩ := hF A hA Ψ₀ hΨ₀
  let Ψ : Finset (HahnSeries ℝ κ) :=
    Ps.biUnion fun P => P.support.image fun i => (P.coeff i : HahnSeries ℝ κ) * a ^ i
  have hmemΨ : ∀ P ∈ Ps, ∀ i, P.coeff i ≠ 0 → (P.coeff i : HahnSeries ℝ κ) * a ^ i ∈ Ψ :=
    fun P hP i hi => Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩⟩
  have hz := gaussChart_z_ne_zero hS.z_ne_zero ha
  have hΨ : ∀ ψ ∈ Ψ, IsMonomial (gaussChart S a) ψ := by
    intro ψ hψ
    obtain ⟨P, hP, hψ⟩ := Finset.mem_biUnion.1 hψ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
    have hc : (P.coeff i : HahnSeries ℝ κ) ∈ Ψ₀ :=
      Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
    exact isMonomial_mul hz (isMonomial_gaussChart hS ha ha1.le (hSΨ _ hc).1)
      (isMonomial_pow hz isMonomial_self_gaussChart i)
  obtain ⟨b, hT, -, -, -, -, hmd, had, hdiv⟩ :=
    exists_toricRefinement (isMonomialChart_gaussChart hS hG ha ha1 h1) Ψ hΨ
  refine ⟨toricChart (gaussChart S a) b, hT,
    hmd (Algebra.adjoin k (insert a (A : Set (HahnSeries ℝ κ)))).toSubring
      (hasMonomialDenominators_gaussChart hS hSA ha ha1.le), fun P hP => ?_,
    hΦt _ b (hΦ S hΦS)⟩
  exact isMonomial_aeval_of_isGaussTuple hG ha hT.model.2.2.2 hT.z_ne_zero (hPs P hP)
    (fun i hi => (had _ (hmemΨ P hP i hi)).1)
    (fun i j hi hj h => (hdiv _ (hmemΨ P hP i hi) _ (hmemΨ P hP j hj) h).2.1 h)

/-- Proposition 13.2.4 of Volume 10 in Case 1: let `F` be finitely generated over `k` with LM, and `a ≠ 0` a Gauss element over `F` with `|a| < 1` such that no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`. Then `F(a)` has LM, with charts satisfying any property `Φ'` that toric refinements keep and that the charts `(R'; x, a; y; W)` built on charts of `F` with property `Φ` have, when `F` has LM with charts satisfying `Φ`. By Lemma 13.2.5 (`hasLMWith_of_oneModel`) with the affine model `A_F[a]`, it is enough to make finitely many elements `P(a) / Q(a)` of `F(a)^×` monomials of one chart (`exists_chart_isMonomial_aeval_caseOne`). -/
theorem hasLMWith_adjoinOne_caseOne {F : IntermediateField k (HahnSeries ℝ κ)}
    {Φ Φ' : Chart k κ → Prop} (hF : HasLMWith F Φ)
    (hΦ : ∀ S : Chart k κ, Φ S → Φ' (gaussChart S a))
    (hΦt : ∀ (C : Chart k κ) (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)), Φ' C →
      Φ' (toricChart C b))
    (hFG : F.FG) (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a)
    (ha : a ≠ 0) (ha1 : absVal a < 1)
    (h1 : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0) : HasLMWith (adjoinOne F a) Φ' := by
  classical
  obtain ⟨A, hA⟩ := exists_isAffineModelIn hFG
  refine hasLMWith_of_oneModel (isAffineModelIn_adjoin_insert hA ha1.le) hΦt fun Ψ hΨ => ?_
  have hpq : ∀ ψ : Ψ, ∃ p q : F[X], (ψ : HahnSeries ℝ κ) = aeval a p / aeval a q :=
    fun ψ => exists_eq_div_of_mem_adjoinOne (hΨ ψ ψ.2).1
  choose p q hpq using hpq
  have hp : ∀ ψ, p ψ ≠ 0 := fun ψ h => (hΨ ψ ψ.2).2 (by rw [hpq ψ, h, map_zero, zero_div])
  have hq : ∀ ψ, q ψ ≠ 0 := fun ψ h => (hΨ ψ ψ.2).2 (by rw [hpq ψ, h, map_zero, div_zero])
  obtain ⟨C, hC, hmd, hmon, hΦC⟩ :=
    exists_chart_isMonomial_aeval_caseOne hF hΦ hΦt hA hG ha ha1 h1
    (Finset.univ.image p ∪ Finset.univ.image q) (by
      intro P hP
      rcases Finset.mem_union.1 hP with hP | hP <;> obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hP
      exacts [hp ψ, hq ψ])
  refine ⟨C, hC, hmd, fun ψ hψ => ?_, hΦC⟩
  rw [show ψ = aeval a (p ⟨ψ, hψ⟩) / aeval a (q ⟨ψ, hψ⟩) from hpq ⟨ψ, hψ⟩, div_eq_mul_inv]
  exact isMonomial_mul hC.z_ne_zero
    (hmon _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    (isMonomial_inv (hmon _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))

/-- Proposition 13.2.4 of Volume 10 in Case 1: let `F` be finitely generated over `k` with LM, and `a ≠ 0` a Gauss element over `F` with `|a| < 1` such that no `g a^n` with `g ∈ F` and `n ≠ 0` has absolute value `1`. Then `F(a)` has LM. This is `hasLMWith_adjoinOne_caseOne` with the true property. -/
theorem hasLM_adjoinOne_caseOne {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : HasLM F) (hFG : F.FG) (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a)
    (ha : a ≠ 0) (ha1 : absVal a < 1)
    (h1 : ∀ g ∈ F, ∀ n : ℤ, absVal (g * a ^ n) = 1 → n = 0) : HasLM (adjoinOne F a) :=
  (hasLMWith_adjoinOne_caseOne (Φ' := fun _ => True) (hasLM_iff_hasLMWith.1 hF)
    (fun _ _ => trivial) (fun _ _ _ => trivial) hFG hG ha ha1 h1).hasLM

end Singularity.Monomialization
