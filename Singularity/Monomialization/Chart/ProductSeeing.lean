/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.ProductChart
import Singularity.Monomialization.Chart.Refinement

/-!
# Product charts that see given monomials

Let `C = (R_C; z; y; w)` be a monomial chart of `L` and `a` a Gauss element of radius `1` over `L`. For a finite set `S` of exponents `n = (n_0, n_1, …, n_r)`, there is a toric refinement `C'` of the product chart `P = productChart C ![a]`, with new monomial coordinates `z'_i = ∏_j z_j ^ E_ij` and model `B_P[z']`, which is a monomial chart of `L(a)`, dominates `P`, and in which every `a^{n_0} z_1^{n_1} ⋯ z_r^{n_r}` with `n ∈ S` is an adapted monomial (`IsMonomialChart.exists_product_seeing`).

Since `|a| = 1` and `a` lies in the model of `P`, the power `a^{n_0}` is a unit of the ring of `P`, so each `a^{n_0} z^{n'}` is a monomial of `P`. Toric refinement (`exists_toricRefinement`) of the monomial chart `P` of `L(a)` (`isMonomialChart_productChart`) then makes these monomials adapted, and the refined chart keeps the residue coordinates `w, a` and the coordinates `y` of `P`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The chart `P` with new monomial coordinates `z'` and model `B_P[z']` is the toric chart of `P` for the basis whose vectors are the exponents of `z'`. -/
theorem toricChart_eq_mk (P : Chart k κ) (b : Module.Basis (Fin P.r) ℤ (Fin P.r → ℤ)) :
    toricChart P b = { P with
      model := P.model ⊔ Algebra.adjoin k (Set.range fun j => zMonomial P (b j))
      z := fun j => zMonomial P (b j) } := by
  show Chart.mk _ _ _ _ _ _ _ = Chart.mk _ _ _ _ _ _ _
  congr 1
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]

/-- **Product charts that see given monomials.** Let `C` be a monomial chart of `L`, `a` a Gauss element of radius `1` over `L` and `S` a finite set of exponents. There are Laurent monomials `z'_i = ∏_j z_j ^ E_ij` such that the chart `C'` obtained from the product chart `P = productChart C ![a]` by taking `z'` as monomial coordinates and `B_P[z']` as model is a monomial chart of `L(a)` that dominates `P`, and in which every `a^{n_0} ∏_i z_i^{n_i}` with `n ∈ S` is an adapted monomial. -/
theorem IsMonomialChart.exists_product_seeing {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsMonomialChart L C) {a : HahnSeries ℝ κ}
    (ha : IsGaussTuple L ![a] fun _ => 1) (S : Finset (Option (Fin C.r) → ℤ)) :
    ∃ (z' : Fin C.r → HahnSeries ℝ κ) (E : Fin C.r → Fin C.r → ℤ), (∀ i, z' i = ∏ j, C.z j ^ E i j) ∧
      let P := productChart C ![a]
      let C' : Chart k κ := { P with model := P.model ⊔ Algebra.adjoin k (Set.range z'), z := z' }
      IsMonomialChart (adjoinTuple L ![a]) C' ∧ C'.Dominates P ∧
      ∀ n ∈ S, IsAdapted C' (a ^ n none * ∏ i, C.z i ^ n (some i)) := by
  classical
  set P := productChart C ![a]
  have hP : IsMonomialChart (adjoinTuple L ![a]) P := isMonomialChart_productChart hC ha
  have ha1 : absVal a = 1 := by simpa using ha.absVal_eq 0
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha1
  have haR : a ∈ P.ring := mem_localRing_of_mem (mem_productChart_model (C := C) (a := ![a]) 0)
  have haR' : a⁻¹ ∈ P.ring := inv_mem_localRing haR ha1
  have hpow : ∀ m : ℤ, a ^ m ∈ P.ring := fun m => by
    rcases m with m | m
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem haR m
    · rw [zpow_negSucc, ← inv_pow]
      exact pow_mem haR' _
  have hunit : ∀ m : ℤ, IsUnitIn P.ring (a ^ m) := fun m =>
    ⟨hpow m, zpow_ne_zero m ha0, by rw [← zpow_neg]; exact hpow _⟩
  let Ψ : Finset (HahnSeries ℝ κ) := S.image fun n => a ^ n none * ∏ i, C.z i ^ n (some i)
  have hΨ : ∀ ψ ∈ Ψ, IsMonomial P ψ := by
    intro ψ hψ
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨a ^ n none, hunit _, fun i => n (some i), rfl⟩
  obtain ⟨b, hb, -, -, -, hdom, -, hadapt, -⟩ := exists_toricRefinement hP Ψ hΨ
  refine ⟨fun j => zMonomial P (b j), fun i j => b i j, fun i => rfl, ?_⟩
  intro P' C'
  have hC' : C' = toricChart P b := (toricChart_eq_mk P b).symm
  rw [hC']
  exact ⟨hb, hdom, fun n hn => hadapt _ (Finset.mem_image_of_mem _ hn)⟩

end Singularity.Monomialization
