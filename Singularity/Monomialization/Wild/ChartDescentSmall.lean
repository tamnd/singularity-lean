/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.Descent
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# Descent of resolving charts along a Hensel root, from smallness

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case. `Wild/ChartDescentOut.lean` carries a monomial `β ∈ K = l(U)` of the
chart `D` of `K(Z)` down to the resolving chart `C` of `K`. In the outside case the element
`U^q - a = β₀ (ζ^{q/e} - α)` is only known to be `β₀` times a multiple of the full monomial
`z_1 ⋯ z_r` of `D`, and that full monomial need not lie in `K`. This file descends that form
instead: if `g / β₀` is small for `D`, with `β₀ ∈ K` a monomial of `D` and `|β₀| ≤ ε`, then
`β = β₀ x_1 ⋯ x_r`, with `x_1, …, x_r` the monomial coordinates of the descended chart `C`, is a
monomial of `C` with `|β| < ε` and `g / β ∈ R_C`. Smallness passes to the toric refinement of
`D` (`IsSmallFor.of_ring_le`) and down to `C` by Proposition 13.3.4(b)
(`exists_isMonomialChart_descent`), and `|x_1 ⋯ x_r| < 1` since `D` has at least one monomial
coordinate.

## Main results

* `exists_isResolvingChart_of_henselDescent_of_chart_small`: the descent over a given chart `S`
  of `l`, with `g / β₀` small for the chart of `K(Z)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

set_option maxHeartbeats 400000 in
/-- Descent of resolving charts along a Hensel root over a given chart of `l`, from smallness,
for the fourth claim after Statement 16.5.6 of Volume 10. The setting is that of
`exists_isResolvingChart_of_henselDescent_of_chart`: `|U| ≤ 1`, `K = l(U)`, `Z` the root of a
unit Hensel datum `H` over a finitely generated `B ⊆ l` with `|B| ≤ 1` and
`deg H = [K(Z) : K]`, a monomial chart `S` of `l` with monomial denominators over `A` and
`B ⊆ R_S`, and a monomial chart `D` of `K(Z)` with monomial denominators over `D₀[U, Z]`, in
which `Ψ`, the coordinates of `S`, `ψ(U)` and `U` (when `|U| < 1`) are as there and `H(0)` is a
combination of small monomials. Assume that `D` has at least one monomial coordinate, and let
`β₀ ∈ K` be a monomial of `D` with `|β₀| ≤ ε` such that `g / β₀` is small for `D`. Then there
are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a monomial `β` of `C` with `|β| < ε` and
`g / β ∈ R_C`, namely `β = β₀ x_1 ⋯ x_r` with `x` the monomial coordinates of `C`. -/
theorem exists_isResolvingChart_of_henselDescent_of_chart_small
    {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} (hU1 : absVal U ≤ 1) {ψ : l[X]}
    {B : Subalgebra k (HahnSeries ℝ κ)} (hBfg : B.FG) (hBl : (B : Set (HahnSeries ℝ κ)) ⊆ l)
    {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ} (hH : IsUnitHenselDatumRoot B H Z)
    (hdeg : H.natDegree = (adjoinOne l U).relfinrank (adjoinOne (adjoinOne l U) Z))
    {g : HahnSeries ℝ κ} (hg : g ∈ adjoinOne l U) {ε : ℝ≥0}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn l A)
    {Ψ : Finset (HahnSeries ℝ κ)} (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0)
    {S : Chart k κ} (hS : IsMonomialChart l S) (hSA : HasMonomialDenominators S A)
    (hBS : B ≤ S.ring) {D : Chart k κ} (hD : IsMonomialChart (adjoinOne (adjoinOne l U) Z) D)
    (hDden : HasMonomialDenominators D (Algebra.adjoin k (insert Z (insert U
      ((S.model ⊔ A ⊔ B : Subalgebra k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ))))))
    (hDΨ : ∀ f ∈ Ψ, IsMonomial D f) (hDS : ∀ i, IsMonomial D (S.z i))
    (hDψ : IsMonomial D (aeval U ψ))
    (hDU : absVal U < 1 → IsMonomial D U ∨ ∃ v w : HahnSeries ℝ κ, IsMonomial D v ∧
      IsMonomial D w ∧ absVal w < 1 ∧ U = v * (1 + w))
    {T₀ : Finset (HahnSeries ℝ κ)} {r : HahnSeries ℝ κ → HahnSeries ℝ κ}
    (hT₀ : ∀ t ∈ T₀, IsMonomial D t ∧ absVal t < 1 ∧ r t ∈ D.ring)
    (hH0 : H.eval 0 = ∑ t ∈ T₀, r t * t) (hr : D.r ≠ 0) {β₀ : HahnSeries ℝ κ}
    (hβK : β₀ ∈ adjoinOne l U) (hβ : IsMonomial D β₀) (hβε : absVal β₀ ≤ ε)
    (hgβ : IsSmallFor D (g / β₀)) :
    ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
      IsMonomial C β ∧ absVal β < ε ∧ g / β ∈ C.ring := by
  classical
  have hlU := le_adjoinOne l U
  -- Step 1: the affine model `D₀ = k[S] + A + B` of `l`.
  have hSm : ∀ x ∈ S.model, absVal x ≤ 1 := hS.model.2.2.2
  set D₀ := S.model ⊔ A ⊔ B with hD₀def
  have hAD₀ : A ≤ D₀ := le_sup_right.trans le_sup_left
  have hSD₀ : S.model ≤ D₀ := le_sup_left.trans le_sup_left
  have hBD₀ : B ≤ D₀ := le_sup_right
  have hD₀S : D₀ ≤ S.ring := sup_le (sup_le (fun x hx => mem_localRing_of_mem hx)
    fun x hx => hSA.1 hx) hBS
  have hD₀l : D₀ ≤ l.toSubalgebra := sup_le (sup_le (fun x hx => hS.model.2.1 hx)
    fun x hx => hA.2.1 hx) fun x hx => hBl hx
  have hD₀ : IsAffineModelIn l D₀ := by
    refine ⟨(hS.model.1.sup hA.1).sup hBfg, fun x hx => hD₀l hx, fun f hf => ?_,
      fun x hx => absVal_le_one_of_mem_localRing hSm (hD₀S hx)⟩
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hA.2.2.1 f hf
    exact ⟨x, hAD₀ hx, y, hAD₀ hy, hy0, rfl⟩
  -- Step 2: a toric refinement of `D` in which `Ψ`, the coordinates of `S`, the monomials of
  -- `H(0)`, `ψ(U)`, `β₀`, the full monomial of `D` and, when `|U| < 1`, `U` or the factors `v` and `w` of `U` are adapted.
  obtain ⟨T, hT, hTU⟩ : ∃ T : Finset (HahnSeries ℝ κ), (∀ f ∈ T, IsMonomial D f) ∧
      (absVal U < 1 → U ∈ T ∨ ∃ v w : HahnSeries ℝ κ, v ∈ T ∧ w ∈ T ∧ absVal w < 1 ∧
        U = v * (1 + w)) := by
    by_cases hU' : absVal U < 1
    · rcases hDU hU' with hU | ⟨v, w, hv, hw, hw1, hUvw⟩
      · exact ⟨{U}, by simpa using hU, fun _ => Or.inl (Finset.mem_singleton_self _)⟩
      · refine ⟨{v, w}, fun f hf => ?_, fun _ => Or.inr ⟨v, w, by simp, by simp, hw1, hUvw⟩⟩
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hv
        · rw [Finset.mem_singleton.1 hf]
          exact hw
    · exact ⟨∅, by simp, fun h => absurd h hU'⟩
  obtain ⟨b, hD', hR, -, -, -, hmd, had, -⟩ := exists_toricRefinement hD
    (Ψ ∪ Finset.univ.image S.z ∪ T₀ ∪ insert (aeval U ψ) (insert β₀ (insert (∏ i, D.z i) T)))
      fun f hf => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      rcases hf with ((hf | ⟨i, rfl⟩) | hf) | rfl | rfl | rfl | hf
      · exact hDΨ f hf
      · exact hDS i
      · exact (hT₀ f hf).1
      · exact hDψ
      · exact hβ
      · exact isMonomial_prod hD.z_ne_zero _ fun i _ => isMonomial_z i
      · exact hT f hf
  have hUmon : absVal U < 1 → IsMonomial (toricChart D b) U := fun hU => by
    rcases hTU hU with hUT | ⟨v, w, hv, hw, hw1, hUvw⟩
    · exact (had U (by simp [hUT])).1
    · have hav := had v (by simp [hv])
      have haw := had w (by simp [hw])
      have hu : IsUnitIn (toricChart D b).ring (1 + w) :=
        (isUnitIn_localRing_iff hD'.model.2.2.2).2
          ⟨add_mem (one_mem _) (haw.2.1 hw1.le), Valuation.map_one_add_of_lt _ hw1⟩
      rw [hUvw]
      exact isMonomial_mul hD'.z_ne_zero hav.1 (isMonomial_of_isUnitIn hu)
  -- Step 3: descent to a chart `C` of `K` with monomial denominators over `E = D₀[U]`, by
  -- Proposition 13.3.4(b).
  have hE : IsAffineModelIn (adjoinOne l U)
      (Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ)))) :=
    isAffineModelIn_adjoin_insert hD₀ hU1
  set E := Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ))) with hEdef
  have hD₀E : D₀ ≤ E := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hden : HasMonomialDenominators (toricChart D b)
      (Algebra.adjoin k (insert Z (E : Set (HahnSeries ℝ κ)))) := by
    rw [hEdef, Algebra.adjoin_insert_adjoin]
    exact hmd (Algebra.adjoin k (insert Z (insert U (D₀ : Set (HahnSeries ℝ κ))))).toSubring hDden
  have hH0' : H.eval 0 / ∏ j, (toricChart D b).z j ∈ (toricChart D b).ring := by
    rw [hH0, Finset.sum_div]
    refine sum_mem fun t ht => ?_
    rw [mul_div_assoc]
    exact mul_mem (hR (hT₀ t ht).2.2) ((had t (by simp [ht])).2.2 (hT₀ t ht).2.1)
  obtain ⟨C, hCm, hCE, -, -, ⟨σ, -⟩, htr⟩ := exists_isMonomialChart_descent hE.1 hE.2.1
    hE.2.2.2 (hH.mono (hBD₀.trans hD₀E)) hdeg hD' hden hH0'
  -- Step 4: `C` is a resolving chart for `(l, U, ψ; A, Ψ)`, with `β = β₀ x_1 ⋯ x_r`.
  have hCmod : ∀ x ∈ C.model, absVal x ≤ 1 := hCm.model.2.2.2
  have hz := hCm.z_ne_zero
  have haevalK : aeval U ψ ∈ adjoinOne l U := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact mul_mem (hlU (ψ.coeff i).2) (pow_mem mem_adjoinOne_self i)
  -- The full monomial of `C` has absolute value less than `1`, since `C.r = D.r ≠ 0`.
  have hCr : C.r ≠ 0 := fun h => hr (by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin] at this
    exact this ▸ h)
  have hz1 : absVal (∏ i, C.z i) < 1 := by
    have i : Fin C.r := ⟨0, Nat.pos_of_ne_zero hCr⟩
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one fun j _ =>
      (hCm.absVal_z_lt_one j).le)).trans_lt (hCm.absVal_z_lt_one i)
  have hβ₀C : IsMonomial C β₀ := (htr β₀ hβK).1.2 (had β₀ (by simp)).1
  have hβ₀0 : β₀ ≠ 0 := by
    obtain ⟨e, he, m, rfl⟩ := hβ
    exact mul_ne_zero he.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hD.z_ne_zero i))
  refine ⟨C, β₀ * ∏ i, C.z i, ⟨hCm, ?_, fun f hf => (htr f (hlU (hΨ f hf).1)).2.1.2
    (had f (by simp [hf])), (htr _ haevalK).1.2 (had _ (by simp)).1,
    fun hU => ⟨U, (htr U mem_adjoinOne_self).1.2 (hUmon hU), rfl, ?_⟩⟩,
    isMonomial_mul hz hβ₀C (isMonomial_prod hz _ fun i _ => isMonomial_z i), ?_, ?_⟩
  · -- Monomial denominators over `A[U]`, through `E`.
    have hSC : S.ring ≤ C.ring := localRing_le_localRing fun x hx => hCE.1 (hD₀E (hSD₀ hx))
    have hSz : ∀ i, IsMonomial C (S.z i) := fun i =>
      (htr _ (hlU (hS.model.localRing_subset (hS.z_mem i)))).1.2 (had _ (by simp)).1
    have hAU : Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) ≤ E :=
      Algebra.adjoin_mono (Set.insert_subset_insert fun x hx => hAD₀ hx)
    refine hasMonomialDenominators_trans hz
      (A := (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))).toSubring)
      (fun x hx => hCE.1 (hAU hx)) hCE fun d hd => ?_
    have hd' : d ∈ Algebra.adjoin k (insert U (D₀ : Set (HahnSeries ℝ κ))) := hd
    clear hd
    induction hd' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, one_mem _, isMonomial_one, by
          rw [mul_one]
          exact Algebra.subset_adjoin (Set.mem_insert _ _)⟩
      · obtain ⟨c, hcA, hc, hxc⟩ := hSA.2 x (hD₀S hx)
        exact ⟨c, Algebra.subset_adjoin (Set.mem_insert_of_mem _ hcA),
          isMonomial_of_subchart hSm hCmod hz hSC hSz hc,
          Algebra.subset_adjoin (Set.mem_insert_of_mem _ hxc)⟩
    | algebraMap c =>
      exact ⟨1, one_mem _, isMonomial_one, by
        rw [mul_one]
        exact Subalgebra.algebraMap_mem _ c⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hcm, hxc⟩ := hx
      obtain ⟨c', hc', hcm', hyc⟩ := hy
      refine ⟨c * c', mul_mem hc hc', isMonomial_mul hz hcm hcm', ?_⟩
      rw [show (x + y) * (c * c') = x * c * c' + c * (y * c') by ring]
      exact add_mem (mul_mem hxc hc') (mul_mem hc hyc)
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc, hcm, hxc⟩ := hx
      obtain ⟨c', hc', hcm', hyc⟩ := hy
      refine ⟨c * c', mul_mem hc hc', isMonomial_mul hz hcm hcm', ?_⟩
      rw [mul_mul_mul_comm]
      exact mul_mem hxc hyc
  · by_cases hU0 : U = 0
    · rw [hU0, div_zero]
      exact zero_mem _
    · rw [div_self hU0]
      exact one_mem _
  · rw [map_mul]
    calc absVal β₀ * absVal (∏ i, C.z i) < absVal β₀ * 1 :=
          mul_lt_mul_of_pos_left hz1 ((Valuation.pos_iff _).2 hβ₀0)
      _ ≤ ε := by rw [mul_one]; exact hβε
  · -- `g / β ∈ R_C`: `g / β₀` is small for the toric refinement of `D`, hence for `C`.
    have hsm : IsSmallFor (toricChart D b) (g / β₀) :=
      IsSmallFor.of_ring_le hD hD' hR (had _ (by simp)) hgβ
    rw [← div_div]
    exact ((htr _ (div_mem hg hβK)).2.2).2 hsm

end Singularity.Monomialization
