/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Defectless
import Singularity.Monomialization.Abhyankar.NormalForm
import Singularity.Monomialization.Induction.Relative

/-!
# The henselization of the normal form

Proposition 13.4.2(d) and Corollary 13.4.4 of Volume 10 of the handbook. Let `K` be a function field in `Ω` of corank `0`, with `r = rr(K)`, and let `κ₀ ⊆ K^h` and `x₁, …, x_r ∈ K` be a normal form as in Proposition 13.4.2 (`IsNormalForm`): `κ₀ = k(W, θ)` is the field of the book, trivially valued with the residue field of `K`, and the orders of the `x_i` form a basis of the value group of `K`. Then `K_0 = κ₀(x₁, …, x_r)` lies in `K^h` and has the value group and the residue field of `K` (13.4.2(d)), and `K_0^h = K^h` (13.4.4).

By (H2), `K_0^h ⊆ K^h`. The value groups and residue fields of `K_0`, `K_0^h` and `K^h` agree, so for `a ∈ K^h` the finite extension `L = K_0^h(a)` of `K_0^h` has `e = f = 1`. By Theorem 13.4.3 in the case that the book uses, `K_0^h` has no proper finite immediate extension in `Ω` (`mem_henselizationIn_gaussTower` of `Abhyankar/Defectless.lean`), so `L = K_0^h` and `a ∈ K_0^h`. The element `a` is algebraic over `K_0`, since `K_0` contains `x` and elements `W` with algebraically independent residues, `r + s(K)` elements algebraically independent over `k`, and `trdeg_k K^h = trdeg_k K = r + s(K)`.

## Main results

* `henselizationIn_le`: (H2) of Proposition 13.3.2, `F ⊆ K^h` implies `F^h ⊆ K^h`.
* `valueGroup_henselizationIn`: by (H1), `K^h` has the value group of `K`.
* `IsNormalForm.gaussTower_le_henselizationIn`, `IsNormalForm.valueGroup_gaussTower` and
  `IsNormalForm.residueField_gaussTower`: Proposition 13.4.2(d).
* `IsNormalForm.henselizationIn_gaussTower_eq`: Corollary 13.4.4.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal Submodule

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F K : IntermediateField k (HahnSeries ℝ κ)} [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Proposition 13.3.2 (H2)**: if `F ⊆ K^h`, then `F^h ⊆ K^h`, since `K^h` is henselian. -/
theorem henselizationIn_le (h : F ≤ henselizationIn K) : henselizationIn F ≤ henselizationIn K :=
  (isHenselizationIn_henselization absVal F).le_of_isHenselianIn _
    (isHenselizationIn_henselization absVal K).isHenselianIn h

/-- By **Proposition 13.3.2 (H1)**: the henselization `K^h` has the value group of `K`. An element `z ≠ 0` of `K^h` has an approximation `c ∈ K` with `|z - c| < |z|`, so `|c| = |z|`. -/
theorem valueGroup_henselizationIn (K : IntermediateField k (HahnSeries ℝ κ)) :
    valueGroup (henselizationIn K) = valueGroup K := by
  refine le_antisymm ?_ (valueGroup_mono (le_henselizationIn K))
  rintro _ ⟨z, hz, hz0, rfl⟩
  obtain ⟨c, hc, hzc⟩ := exists_absVal_sub_lt_of_mem_henselizationIn hz
    ((Valuation.pos_iff _).2 hz0)
  have h := absVal.map_sub_eq_of_lt_left hzc
  rw [sub_sub_cancel] at h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at h
    exact hz0 h
  exact ⟨c, hc, hc0, order_eq_of_absVal_eq hc0 hz0 h⟩

namespace IsNormalForm

variable {κ₀ : IntermediateField k (HahnSeries ℝ κ)} {x : ℕ → HahnSeries ℝ κ}
  (h : IsNormalForm K κ₀ x)
include h

omit [IsAlgClosed (HahnSeries ℝ κ)] in
/-- **Proposition 13.4.2(d)**: `K_0 = κ₀(x₁, …, x_r) ⊆ K^h`. -/
theorem gaussTower_le_henselizationIn :
    gaussTower κ₀ x (ratRank K).toNat ≤ henselizationIn K :=
  gaussTower_le h.le_henselization fun i hi => le_henselizationIn K (h.mem i hi)

/-- **Proposition 13.4.2(d)**: `K_0` has the value group of `K`. It lies in `K^h`, which has the value group of `K`, and it contains the `x_i`, whose orders span the value group of `K`. -/
theorem valueGroup_gaussTower : valueGroup (gaussTower κ₀ x (ratRank K).toNat) = valueGroup K := by
  refine le_antisymm ?_ ?_
  · rw [← valueGroup_henselizationIn K]
    exact valueGroup_mono h.gaussTower_le_henselizationIn
  · rintro _ ⟨f, hf, hf0, rfl⟩
    refine (span_le (p := (valueGroup (gaussTower κ₀ x (ratRank K).toNat)).toIntSubmodule)).2 ?_
      (h.order_mem_span f hf hf0)
    rintro _ ⟨i, rfl⟩
    exact mem_valueGroup.2 ⟨x i, mem_gaussTower i.2,
      ne_zero_of_linearIndependent_order h.linearIndependent i.2, rfl⟩

/-- **Proposition 13.4.2(d)**: `K_0` has the residue field `κ_K` of `K`. It contains `κ₀`, which has residue field `κ_K`, and it lies in `K^h`, which has residue field `κ_K`. -/
theorem residueField_gaussTower :
    residueField (gaussTower κ₀ x (ratRank K).toNat) = residueField K := by
  refine le_antisymm ?_ ?_
  · rw [← residueField_henselizationIn K]
    exact residueField_mono h.gaussTower_le_henselizationIn
  · rw [← h.residueField_eq]
    exact residueField_mono (le_gaussTower _)

omit [IsAlgClosed (HahnSeries ℝ κ)] in
/-- Every `a ∈ K^h` is algebraic over each field `E` between `K_0` and `K^h`: `K_0` contains `x` and elements `W` with algebraically independent residues, `r + s(K)` elements algebraically independent over `k`, and `trdeg_k K^h = trdeg_k K = r + s(K)`. -/
theorem isAlgebraic_of_le (hK : K.FG) (h0 : corank K = 0)
    {E : IntermediateField k (HahnSeries ℝ κ)} (hE : gaussTower κ₀ x (ratRank K).toNat ≤ E)
    (hEK : E ≤ henselizationIn K) {a : HahnSeries ℝ κ} (ha : a ∈ henselizationIn K) :
    IsAlgebraic E a := by
  obtain ⟨W, hW, hWres⟩ := exists_algebraicIndependent_residue h.fg
  have hs : Charts.residueTrdeg κ₀ = Charts.residueTrdeg K := by
    have hset : residueSet κ₀ = residueSet K :=
      congrArg (fun E : IntermediateField k κ => (E : Set κ)) h.residueField_eq
    rw [Charts.residueTrdeg, Charts.residueTrdeg, hset]
  refine isAlgebraic_of_algebraicIndependent hEK
    (v := Sum.elim (fun i : Fin (ratRank K).toNat => x i) W) ?_
    (algebraicIndependent_sumElim (fun l => (hW l).2) hWres
      (fun i => ne_zero_of_linearIndependent_order h.linearIndependent i.2) h.linearIndependent)
    ?_ ha
  · rintro (i | l)
    exacts [hE (mem_gaussTower i.2), hE (le_gaussTower _ (hW l).1)]
  · refine (trdeg_le_of_isAlgebraic (F := K) fun _ hf =>
      isAlgebraic_of_mem_henselizationIn hf).trans ?_
    rw [trdeg_eq_of_corank_eq_zero hK h0, Nat.card_sum, Nat.card_fin, Nat.card_fin, hs]

/-- **Corollary 13.4.4**: in Proposition 13.4.2, `K^h = K_0^h`. By (H2), `K_0^h ⊆ K^h`. For `a ∈ K^h`, the finite extension `L = K_0^h(a)` of `K_0^h` has `e = f = 1`, since `K_0`, `K_0^h` and `K^h` have the same value group and residue field. The book shows that `K_0` is defectless by Theorem 13.4.3, so `[L : K_0^h] = ef = 1` and `a ∈ K_0^h`. Only the case `e = f = 1` is used, and it is proved (`mem_henselizationIn_gaussTower`). -/
theorem henselizationIn_gaussTower_eq (hK : K.FG)
    (h0 : corank K = 0) :
    henselizationIn (gaussTower κ₀ x (ratRank K).toNat) = henselizationIn K := by
  set K₀ := gaussTower κ₀ x (ratRank K).toNat
  set H := henselizationIn K₀
  have hHK : H ≤ henselizationIn K := henselizationIn_le h.gaussTower_le_henselizationIn
  refine le_antisymm hHK fun a ha => ?_
  -- The value group and the residue field of `K^h` are those of `K_0^h`.
  have hval : valueGroup (henselizationIn K) ≤ valueGroup H := by
    rw [valueGroup_henselizationIn, ← h.valueGroup_gaussTower]
    exact valueGroup_mono (le_henselizationIn K₀)
  have hresle : residueField (henselizationIn K) ≤ residueField H := by
    rw [residueField_henselizationIn, ← h.residueField_gaussTower]
    exact residueField_mono (le_henselizationIn K₀)
  have halg : IsAlgebraic H a := h.isAlgebraic_of_le hK h0 (le_henselizationIn K₀) hHK ha
  -- `L = K_0^h(a)` has the value group and the residue field of `K_0^h`, so `a ∈ K_0^h`.
  set L := (IntermediateField.adjoin H {a}).restrictScalars k
  have hLK : L ≤ henselizationIn K := (IntermediateField.le_extendScalars_iff hHK _).1
    (IntermediateField.adjoin_simple_le_iff.2 ha)
  exact mem_henselizationIn_gaussTower h.absVal_eq_one h.linearIndependent halg
    ((valueGroup_mono hLK).trans hval) ((residueField_mono hLK).trans hresle)

end IsNormalForm

end Singularity.Monomialization
