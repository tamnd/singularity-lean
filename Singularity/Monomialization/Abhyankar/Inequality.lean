/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Singularity.Monomialization.Abhyankar.Gauss
import Singularity.Monomialization.Basic.Setting

/-!
# Abhyankar's inequality in `Ω` and Abhyankar subfields

Abhyankar's inequality `rr(L) + s(L) ≤ trdeg_k L` for the subfields `L` of `Ω = κ((t^ℝ))`, and Definition 13.4.1 of Volume 10 of the handbook. The inequality is Theorem 4.3.2 for the absolute value of `L`. Here it is proved directly in `Ω`: elements of `L` with `ℚ`-independent orders and elements with algebraically independent residues together form an algebraically independent family (`algebraicIndependent_sumElim`).

## Main results

* `lift_ratRank_add_residueTrdeg_le`: `rr(L) + s(L) ≤ trdeg_k L` for every subfield `L` of `Ω`.
* `ratRank_add_residueTrdeg_le`: for `L` finitely generated over `k`, `rr(L)` and `s(L)` are finite and `rr(L) + s(L) ≤ trdeg_k L` as natural numbers.
* `IsAbhyankarIn`: Definition 13.4.1, `rr(L) + s(L) = trdeg_k L`.
* `isAbhyankarIn_iff_corank_eq_zero`: for `L` finitely generated, `L` is Abhyankar if and only if `cork(L) = 0`.
* `trdeg_eq_of_corank_eq_zero` and `isAlgebraic_of_corank_eq_zero`: for `L` finitely generated of corank `0`, `trdeg_k L = rr(L) + s(L)`, and `L` is algebraic over every subfield that contains `rr(L)` elements with independent orders and `s(L)` elements with independent residues.
-/

open Cardinal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The rational rank `rr(L)` is the cardinal of a `ℚ`-independent set of orders of non-zero elements of `L`. -/
theorem exists_linearIndependent_ratRank (L : IntermediateField k (HahnSeries ℝ κ)) :
    ∃ B : Set ℝ, (∀ γ ∈ B, ∃ f ∈ L, f ≠ 0 ∧ f.order = γ) ∧
      LinearIndependent ℚ ((↑) : B → ℝ) ∧ ratRank L = #B := by
  obtain ⟨B, hBS, hspan, hB⟩ :=
    exists_linearIndependent ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}
  exact ⟨B, hBS, hB, by rw [ratRank, ← hspan, rank_span_set hB]⟩

/-- The residue transcendence degree `s(L)` is the cardinal of an algebraically independent family of residues of elements `f ∈ L` with `|f| ≤ 1`. -/
theorem exists_algebraicIndependent_residueTrdeg (L : IntermediateField k (HahnSeries ℝ κ)) :
    ∃ (T : Type u) (w : T → κ), (∀ t, w t ∈ residueSet L) ∧ AlgebraicIndependent k w ∧
      residueTrdeg L = #T := by
  set A := IntermediateField.adjoin k (residueSet L)
  set s : Set A := ((↑) : A → κ) ⁻¹' residueSet L
  have hs (a : A) : a ∈ IntermediateField.adjoin k s := by
    have h : (a : κ) ∈ (IntermediateField.adjoin k s).map A.val := by
      rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
        Set.image_preimage_eq_of_subset fun y hy => ⟨⟨y, IntermediateField.subset_adjoin k _ hy⟩, rfl⟩]
      exact a.2
    obtain ⟨b, hb, hba⟩ := h
    rwa [← Subtype.ext hba]
  have : Algebra.IsAlgebraic (Algebra.adjoin k s) A :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1
      ⟨fun a => isAlgebraic_algebraMap (⟨a, hs a⟩ : IntermediateField.adjoin k s)⟩
  obtain ⟨T, hTs, hT⟩ := exists_isTranscendenceBasis_subset (R := k) s
  exact ⟨T, fun t => ((t : A) : κ), fun t => hTs t.2, hT.1.map' (f := A.val) Subtype.val_injective,
    hT.cardinalMk_eq_trdeg.symm⟩

/-- **Abhyankar's inequality in `Ω`** (Theorem 4.3.2 for the absolute value of `L`): `rr(L) + s(L) ≤ trdeg_k L` for every subfield `L` of `Ω`. -/
theorem lift_ratRank_add_residueTrdeg_le (L : IntermediateField k (HahnSeries ℝ κ)) :
    lift.{u} (ratRank L) + residueTrdeg L ≤ Algebra.trdeg k L := by
  obtain ⟨B, hBL, hBi, hB⟩ := exists_linearIndependent_ratRank L
  obtain ⟨T, w, hwL, hwi, hT⟩ := exists_algebraicIndependent_residueTrdeg L
  choose x hxL hx0 hxo using fun γ : B => hBL γ γ.2
  choose W hW hWw using hwL
  have hxi : LinearIndependent ℤ fun γ => (x γ).order := by
    simp only [hxo]
    exact hBi.restrict_scalars' (R := ℤ)
  have hres : AlgebraicIndependent k fun t => residue (W t) := by
    simp only [hWw]
    exact hwi
  have h := (AlgebraicIndependent.of_comp (x := fun i => (⟨Sum.elim x W i, by
    rcases i with i | i
    exacts [hxL i, (hW i).1]⟩ : L)) L.val
    (algebraicIndependent_sumElim (fun t => (hW t).2) hres hx0 hxi)).cardinalMk_le_trdeg
  rwa [mk_sum, lift_uzero, ← hB, ← hT] at h

/-- A subfield of `Ω` finitely generated over `k` has finite transcendence degree. -/
theorem trdeg_lt_aleph0_of_fg {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) :
    Algebra.trdeg k L < ℵ₀ := by
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.2 hL
  exact trdeg_lt_aleph0 k L

/-- Abhyankar's inequality for a subfield `L` of `Ω` finitely generated over `k`: `rr(L)` and `s(L)` are finite, and `rr(L) + s(L) ≤ trdeg_k L`. -/
theorem ratRank_add_residueTrdeg_le {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) :
    ratRank L < ℵ₀ ∧ residueTrdeg L < ℵ₀ ∧
      (ratRank L).toNat + (residueTrdeg L).toNat ≤ (Algebra.trdeg k L).toNat := by
  have h := lift_ratRank_add_residueTrdeg_le L
  have ht := trdeg_lt_aleph0_of_fg hL
  have hr : ratRank L < ℵ₀ := lift_lt_aleph0.1 ((le_self_add.trans h).trans_lt ht)
  have hs : residueTrdeg L < ℵ₀ := (le_add_self.trans h).trans_lt ht
  refine ⟨hr, hs, ?_⟩
  have := toNat_le_toNat h ht
  rwa [toNat_add (lift_lt_aleph0.2 hr) hs, toNat_lift] at this

/-- **Definition 13.4.1.** A subfield `L` of `Ω` is *Abhyankar*, and its absolute value is an *Abhyankar valuation*, if equality holds in Abhyankar's inequality: `rr(L) + s(L) = trdeg_k L`. -/
def IsAbhyankarIn (L : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  lift.{u} (ratRank L) + residueTrdeg L = Algebra.trdeg k L

/-- A subfield `L` of `Ω` finitely generated over `k` is Abhyankar if and only if `cork(L) = 0`. -/
theorem isAbhyankarIn_iff_corank_eq_zero {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) :
    IsAbhyankarIn L ↔ corank L = 0 := by
  obtain ⟨hr, hs, hle⟩ := ratRank_add_residueTrdeg_le hL
  have hr' : lift.{u} (ratRank L) < ℵ₀ := lift_lt_aleph0.2 hr
  rw [IsAbhyankarIn, corank, Nat.sub_sub, Nat.sub_eq_zero_iff_le, ← toNat_lift.{u} (ratRank L),
    ← toNat_add hr' hs]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (toNat_injOn (add_lt_aleph0 hr' hs) (trdeg_lt_aleph0_of_fg hL)
      ((toNat_le_toNat (lift_ratRank_add_residueTrdeg_le L) (trdeg_lt_aleph0_of_fg hL)).antisymm h))

/-- A finitely generated `L` of corank `0` has `trdeg_k L = rr(L) + s(L)`. -/
theorem trdeg_eq_of_corank_eq_zero {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG)
    (h0 : corank L = 0) :
    Algebra.trdeg k L = ((ratRank L).toNat + (residueTrdeg L).toNat : ℕ) := by
  obtain ⟨hr, hs, -⟩ := ratRank_add_residueTrdeg_le hL
  have h : lift.{u} (ratRank L) + residueTrdeg L = Algebra.trdeg k L :=
    (isAbhyankarIn_iff_corank_eq_zero hL).2 h0
  rw [← h, Nat.cast_add, ← lift_natCast.{u, 0} (ratRank L).toNat, cast_toNat_of_lt_aleph0 hr,
    cast_toNat_of_lt_aleph0 hs]

/-- Let `E ⊆ L` be subfields of `Ω`. If `E` contains a finite family `v` algebraically independent over `k` with `trdeg_k L ≤ #v`, then `L` is algebraic over `E`. -/
theorem isAlgebraic_of_algebraicIndependent {E L : IntermediateField k (HahnSeries ℝ κ)}
    (hEL : E ≤ L) {ι : Type*} [Finite ι] {v : ι → HahnSeries ℝ κ} (hvE : ∀ i, v i ∈ E)
    (hv : AlgebraicIndependent k v) (hL : Algebra.trdeg k L ≤ Nat.card ι)
    {f : HahnSeries ℝ κ} (hf : f ∈ L) : IsAlgebraic E f := by
  by_contra h
  have ht : Transcendental (Algebra.adjoin k (Set.range v)) f :=
    Transcendental.of_tower_top_of_subalgebra_le (B := E.toSubalgebra)
      (Algebra.adjoin_le (Set.range_subset_iff.2 hvE)) h
  have hi := (AlgebraicIndependent.of_comp (x := fun o : Option ι => (⟨o.elim f v, by
    cases o
    exacts [hf, hEL (hvE _)]⟩ : L)) L.val ((hv.option_iff_transcendental f).2 ht)).lift_cardinalMk_le_trdeg
  rw [← Nat.cast_card, lift_natCast, Finite.card_option] at hi
  have h' := hi.trans (lift_le.2 hL)
  rw [lift_natCast, Nat.cast_le] at h'
  exact Nat.not_succ_le_self _ h'

/-- Let `L` be finitely generated of corank `0`, with `r = rr(L)` and `s = s(L)`, and let `E ⊆ L` contain `x_1, …, x_r`, non-zero with `ℤ`-independent orders, and `W_1, …, W_s` with `|W_l| ≤ 1` and algebraically independent residues. Then `L` is algebraic over `E`. -/
theorem isAlgebraic_of_corank_eq_zero {L E : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG)
    (h0 : corank L = 0) (hEL : E ≤ L) {x : Fin (ratRank L).toNat → HahnSeries ℝ κ}
    {W : Fin (residueTrdeg L).toNat → HahnSeries ℝ κ} (hxE : ∀ i, x i ∈ E) (hx0 : ∀ i, x i ≠ 0)
    (hx : LinearIndependent ℤ fun i => (x i).order) (hWE : ∀ l, W l ∈ E)
    (hW : ∀ l, absVal (W l) ≤ 1) (hres : AlgebraicIndependent k fun l => residue (W l))
    {f : HahnSeries ℝ κ} (hf : f ∈ L) : IsAlgebraic E f :=
  isAlgebraic_of_algebraicIndependent hEL (v := Sum.elim x W)
    (by rintro (i | l); exacts [hxE i, hWE l]) (algebraicIndependent_sumElim hW hres hx0 hx)
    (by rw [trdeg_eq_of_corank_eq_zero hL h0, Nat.card_sum, Nat.card_fin, Nat.card_fin]) hf

end Singularity.Monomialization
