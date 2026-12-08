/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.NormalForm
import Singularity.Monomialization.Abhyankar.Stability
import Singularity.Monomialization.Induction.Relative

/-!
# The henselization of the normal form

Corollary 13.4.4 of Volume 10 of the handbook. Let `K` be a function field in `Ω` of corank `0`, with `r = rr(K)`, and let `κ₀ ⊆ K^h` and `x₁, …, x_r ∈ K` be as in Proposition 13.4.2: `κ₀` is trivially valued with the residue field of `K`, and the orders of the `x_i` form a basis of the value group of `K`. Then `K_0 = κ₀(x₁, …, x_r)` has `K_0^h = K^h`.

By (H2), `K_0^h ⊆ K^h`. The value groups and residue fields of `K_0`, `K_0^h` and `K^h` agree, so for `a ∈ K^h` the finite extension `L = K_0^h(a)` of `K_0^h` has `e = f = 1`. The field `K_0` is defectless by Theorem 13.4.3 (`isDefectlessIn_gaussTower`), so `[L : K_0^h] = ef = 1` and `a ∈ K_0^h`. The element `a` is algebraic over `K_0`, since `K_0` contains `x` and elements `W` with algebraically independent residues, `r + s(K)` elements algebraically independent over `k`, and `trdeg_k K^h = trdeg_k K = r + s(K)`.

## Main results

* `henselizationIn_le`: (H2) of Proposition 13.3.2, `F ⊆ K^h` implies `F^h ⊆ K^h`.
* `valueGroup_henselizationIn`: by (H1), `K^h` has the value group of `K`.
* `exists_henselizationIn_gaussTower_eq`: Corollary 13.4.4.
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

/-- **Corollary 13.4.4**. Let `K` be a function field in `Ω` of corank `0`, with `r = rr(K)`. There are a trivially valued subfield `κ₀`, finitely generated over `k`, and `x₁, …, x_r` with orders independent over `ℤ`, such that `K_0 = κ₀(x₁, …, x_r)` has `K_0^h = K^h`. -/
theorem exists_henselizationIn_gaussTower_eq [PerfectField k] (hS : GeneralizedStability k κ)
    (hK : K.FG) (h0 : corank K = 0) :
    ∃ (κ₀ : IntermediateField k (HahnSeries ℝ κ)) (x : ℕ → HahnSeries ℝ κ), κ₀.FG ∧
      (∀ c ∈ κ₀, c ≠ 0 → absVal c = 1) ∧
      (LinearIndependent ℤ fun i : Fin (ratRank K).toNat => (x i).order) ∧
      henselizationIn (gaussTower κ₀ x (ratRank K).toNat) = henselizationIn K := by
  set r := (ratRank K).toNat
  obtain ⟨κ₀, hfg, hκK, hκ, hres⟩ := exists_trivial_residueField_eq hK h0
  obtain ⟨y, hy, hyi, hyspan⟩ := exists_basis_valueGroup hK h0
  set x : ℕ → HahnSeries ℝ κ := Function.extend Fin.val y 0
  have hxy (i : Fin r) : x i = y i := Fin.val_injective.extend_apply y 0 i
  have hxi : LinearIndependent ℤ fun i : Fin r => (x i).order := by simpa only [hxy] using hyi
  set K₀ := gaussTower κ₀ x r
  have hyK₀ (i : Fin r) : y i ∈ K₀ := by
    rw [← hxy]
    exact mem_gaussTower i.2
  set H := henselizationIn K₀
  -- `K_0 ⊆ K^h`, so `K_0^h ⊆ K^h` by (H2).
  have hHK : H ≤ henselizationIn K := henselizationIn_le (gaussTower_le hκK fun i hi => by
    rw [show x i = y ⟨i, hi⟩ from hxy ⟨i, hi⟩]
    exact le_henselizationIn K (hy _).1)
  refine ⟨κ₀, x, hfg, hκ, hxi, le_antisymm hHK fun a ha => ?_⟩
  -- The value group and the residue field of `K^h` are those of `K_0^h`.
  have hval : valueGroup (henselizationIn K) ≤ valueGroup H := by
    rw [valueGroup_henselizationIn]
    rintro _ ⟨f, hf, hf0, rfl⟩
    refine valueGroup_mono (le_henselizationIn K₀)
      ((span_le (p := (valueGroup K₀).toIntSubmodule)).2 ?_ (hyspan f hf hf0))
    rintro _ ⟨i, rfl⟩
    exact show _ ∈ valueGroup K₀ from mem_valueGroup.2 ⟨y i, hyK₀ i, (hy i).2, rfl⟩
  have hresle : residueField (henselizationIn K) ≤ residueField H := by
    rw [residueField_henselizationIn, ← hres]
    exact residueField_mono ((le_gaussTower r).trans (le_henselizationIn K₀))
  -- `a` is algebraic over `K_0^h`.
  obtain ⟨W, hW, hWres⟩ := exists_algebraicIndependent_residue hfg
  have hs : residueTrdeg κ₀ = residueTrdeg K := by
    have h : residueSet κ₀ = residueSet K := congrArg (fun E : IntermediateField k κ => (E : Set κ)) hres
    rw [residueTrdeg, residueTrdeg, h]
  have halg : IsAlgebraic H a := isAlgebraic_of_algebraicIndependent hHK (v := Sum.elim y W)
    (by
      rintro (i | l)
      exacts [le_henselizationIn K₀ (hyK₀ i), le_henselizationIn K₀ (le_gaussTower r (hW l).1)])
    (algebraicIndependent_sumElim (fun l => (hW l).2) hWres (fun i => (hy i).2) hyi)
    (by
      refine (trdeg_le_of_isAlgebraic (F := K) fun _ hf =>
        isAlgebraic_of_mem_henselizationIn hf).trans ?_
      rw [trdeg_eq_of_corank_eq_zero hK h0, Nat.card_sum, Nat.card_fin, Nat.card_fin, hs])
    ha
  -- `L = K_0^h(a)` is a finite extension of `K_0^h` with `e = f = 1`, so `L = K_0^h`.
  set L := (IntermediateField.adjoin H {a}).restrictScalars k
  have hHL : H ≤ L := fun c hc => (IntermediateField.mem_restrictScalars k).2
    ((IntermediateField.adjoin H {a}).algebraMap_mem ⟨c, hc⟩)
  have hLK : L ≤ henselizationIn K := (IntermediateField.le_extendScalars_iff hHK _).1
    (IntermediateField.adjoin_simple_le_iff.2 ha)
  have hfin : H.relfinrank L ≠ 0 := by
    have : FiniteDimensional H (IntermediateField.adjoin H {a}) :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have he : IntermediateField.extendScalars hHL = IntermediateField.adjoin H {a} :=
      IntermediateField.ext fun _ => Iff.rfl
    rw [IntermediateField.relfinrank_eq_finrank_of_le hHL, he]
    exact Module.finrank_pos.ne'
  have hdef : H.relfinrank L = (valueGroup H).relIndex (valueGroup L) *
      (residueField H).relfinrank (residueField L) :=
    isDefectlessIn_gaussTower hS hκ hxi L hHL hfin
  rw [AddSubgroup.relIndex_eq_one.2 ((valueGroup_mono hLK).trans hval),
    IntermediateField.relfinrank_eq_one_iff.2 ((residueField_mono hLK).trans hresle), one_mul,
    IntermediateField.relfinrank_eq_one_iff] at hdef
  exact hdef ((IntermediateField.mem_restrictScalars k).2
    (IntermediateField.mem_adjoin_simple_self H a))

end Singularity.Monomialization
