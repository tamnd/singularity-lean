/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.State
import Singularity.Monomialization.Induction.TerminalPairInvariants
import Singularity.Monomialization.Main.ChartTerminalPair
import Singularity.Monomialization.OneVariable.Outside
import Singularity.Monomialization.Wild.ResidueSection

/-!
# The exchanged field of the outside case

The third claim after Statement 16.5.6 of Volume 10 of the handbook (item O4 of the plan for
Statement M). Let `(l, U)` be a state, `C = (R; x; y; W)` a monomial chart of `l` with standard
étale presentation `(z, θ, G)`, `c_0 ∈ l` and `u = U - c_0`. Let `(e, -g)` generate the group of
exponents `(n, α)` with `|u^n x^α| = 1` (Lemma 16.5.2), with `A g_m + B e = 1`, so that the unit
monomial is `ζ = u^e x^{-g}` and the new monomial coordinate is `x' = u^A x_m^B`
(Definition 16.5.3). Let `θ_1` be the residue section of `θ` (the first claim,
`exists_residueSection`): a simple root of the specialization `G₀` of `G` along `x_1 ⋯ x_r = 0`
with `|θ - θ_1| < 1`. The exchanged field is `l' = l'_0(θ_1) = k(θ_1, x', x_2, …, x_r, y, W)`,
where `x_m` is replaced by `x'`.

Then `l'` is a function field in `Ω` with the transcendence degree, the rational rank and the
residue transcendence degree of `l`, `ζ` is transcendental over `l'`, and
`l(U)^h = l'(ζ)^h`.

## Main definitions

* `exchangedFieldOut C u g e m θ₁`: the exchanged field `l' = k(θ_1, x', x_2, …, x_r, y, W)`.

## Main results

* `trdeg_exchangedFieldOut`: `trdeg_k l' = trdeg_k l`.
* `transcendental_exchangedFieldOut`: `ζ` is transcendental over `l'`.
* `henselizationIn_adjoinOne_exchangedFieldOut`: `l(U)^h = l'(ζ)^h`.
* `ratRank_exchangedFieldOut` and `residueTrdeg_exchangedFieldOut`: `rr(l') = rr(l)` and
  `rtd(l') = rtd(l)`.
* `isFunctionFieldIn_exchangedFieldOut`: `l'` is a function field in `Ω`.
* `exists_exchangedFieldOut`: the third claim, with `θ_1` given by the first claim.

## Proof notes

The book follows the computation after Definition 16.5.3, where `l = k(x, y, W)`. Here
`k(x, y, W, u) = l'_0(ζ)` (`adjoin_insert_exchangedCoord`) and `x', x_2, …, x_r, y, W, ζ` are
algebraically independent (`algebraicIndependent_exchangedCoord`), with `c_0` replaced by `0`
and `U` by `u`. The element `θ_1` is algebraic over `l'_0`, since `G₀` has coefficients in
`k[y, W]`, so `trdeg_k l' = trdeg_k l'_0 = r + c + s = trdeg_k l` and `ζ` stays transcendental
over `l'`.

For the henselizations, Hensel's lemma is used twice, as in Step 4 of the proof of
Proposition 17.2.12 (`exists_isTerminalPair_of_isMonomialChart_of_root`). The coefficients of
`G - G₀` are sums `∑ x_i h_i` with `|h_i| ≤ 1`, so they have absolute value less than `1`. Over
`l'(ζ)`, which contains the coordinates and `θ_1`, the polynomial `G` has a root in `l'(ζ)^h`
near `θ_1`, and it is `θ` by the uniqueness of the Hensel root. So `k[z, θ]`, its local ring
`R` and the fraction field `l` of the model lie in `l'(ζ)^h`, and so does `U = u + c_0`. Over
`l(U)`, which contains `θ`, `y` and `W`, the polynomial `G₀` has a root in `l(U)^h` near `θ`, and
it is `θ_1`. So `l'(ζ) ⊆ l(U)^h`.

The upper bounds `rr(l') ≤ rr(l'(ζ)) = rr(l'(ζ)^h) = rr(l(U)^h) = rr(l(U)) = rr(l)` use that
`(l, U)` is a state, and the same holds for `rtd`. The lower bounds come from the chart: the
orders of `x', x_2, …, x_r` are independent (`exchangedOrder_injective`), and the residues of
`W` are algebraically independent over `k`, with `rr(l) = r` and `rtd(l) = s` by (C4).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The exchanged field of the third claim after Statement 16.5.6, `l' = l'_0(θ_1) = k(θ_1, x', x_2, …, x_r, y, W)`: the exchanged field `l'_0` of Definition 16.5.3(d) with the residue section `θ_1` adjoined. -/
noncomputable def exchangedFieldOut (C : Chart k κ) (u : HahnSeries ℝ κ) (g : Fin C.r → ℤ)
    (e : ℕ) (m : Fin C.r) (θ₁ : HahnSeries ℝ κ) : IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k (insert θ₁ (Set.range (exchangedCoord C u g e m)))

variable {C : Chart k κ} {u θ₁ : HahnSeries ℝ κ} {g : Fin C.r → ℤ} {e : ℕ} {m : Fin C.r}

section Basic

theorem self_mem_exchangedFieldOut : θ₁ ∈ exchangedFieldOut C u g e m θ₁ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

theorem exchangedCoord_mem_exchangedFieldOut (i : C.Idx) :
    exchangedCoord C u g e m i ∈ exchangedFieldOut C u g e m θ₁ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

/-- `l'_0 ⊆ l'`. -/
theorem exchangedField_le_exchangedFieldOut :
    exchangedField C u g e m ≤ exchangedFieldOut C u g e m θ₁ :=
  IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _)

/-- `k[y, W] ⊆ l'_0`: the coordinates `y` and `W` are not exchanged. -/
theorem adjoin_residueCoord_le_exchangedField :
    Algebra.adjoin k (Set.range (Sum.elim C.y C.w)) ≤ (exchangedField C u g e m).toSubalgebra :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨Sum.inr j, rfl⟩)

/-- The new monomial coordinates `x', x_2, …, x_r` are non-zero when `u` and the `x_i` are. -/
theorem exchangedCoord_inl_ne_zero (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (i : Fin C.r) :
    exchangedCoord C u g e m (Sum.inl i) ≠ 0 := by
  rw [exchangedCoord, Sum.elim_inl]
  by_cases hi : i = m
  · rw [hi, Function.update_self, newCoord]
    exact mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ (hz m))
  · rw [Function.update_of_ne hi]
    exact hz i

/-- If the kernel of `ω` is `ℤ(e, -g)` and `A g_m + B e = 1`, the orders of `x', x_2, …, x_r` are linearly independent over `ℤ` (`exchangedOrder_injective`). -/
theorem linearIndependent_order_exchangedCoord (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hker : ∀ b, adjOrder C u b = 0 → ∃ t : ℤ, b = t • ((e : ℤ), -g)) :
    LinearIndependent ℤ fun i => (exchangedCoord C u g e m (Sum.inl i)).order := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 : exchangedOrder C u g e m a = exchangedOrder C u g e m 0 := by
    rw [map_zero, ← ha]
    show ∑ i, ((a i : ℤ) : ℝ) * (Function.update C.z m (newCoord C u g e m) i).order = _
    exact Finset.sum_congr rfl fun i _ => (zsmul_eq_mul _ _).symm
  exact fun i => congrFun (exchangedOrder_injective hz hu hAB hker h0) i

/-- The elements of `l'` are algebraic over `l'_0`, since `θ_1` is a root of the monic `G₀` with coefficients in `k[y, W] ⊆ l'_0`. -/
theorem isAlgebraic_of_mem_exchangedFieldOut {G₀ : (HahnSeries ℝ κ)[X]}
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic) (hG₀θ₁ : G₀.eval θ₁ = 0) {y : HahnSeries ℝ κ}
    (hy : y ∈ exchangedFieldOut C u g e m θ₁) : IsAlgebraic (exchangedField C u g e m) y := by
  set E := exchangedField C u g e m
  have hθ₁ : IsAlgebraic E θ₁ := by
    obtain ⟨p, hp⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts (f := algebraMap E _) G₀).2
      fun n => ⟨⟨G₀.coeff n, adjoin_residueCoord_le_exchangedField (hG₀S n)⟩, rfl⟩)
    refine ⟨p, fun h0 => hG₀m.ne_zero (by rw [← hp, h0, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, ← eval_map, hp, hG₀θ₁]
  refine isAlgebraic_of_mem_adjoin ?_ hy
  rintro t (rfl | ⟨i, rfl⟩)
  · exact hθ₁
  · exact isAlgebraic_algebraMap (⟨_, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : E)

end Basic

section Transcendence

variable {l : IntermediateField k (HahnSeries ℝ κ)} {U c₀ : HahnSeries ℝ κ}

/-- `algebraicIndependent_exchangedCoord` for `c_0 ∈ l`: if `C` is a regular local chart of `l`, `U` is transcendental over `l` and `c_0 ∈ l`, then `ζ, x', x_2, …, x_r, y, W` are algebraically independent over `k`, for `u = U - c_0`. -/
theorem algebraicIndependent_exchangedCoord_of_mem (hC : IsRegularLocalChart l C)
    (hU : Transcendental l U) (hc₀ : c₀ ∈ l)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) :
    AlgebraicIndependent k fun o : Option C.Idx =>
      o.elim (adjMonomial C (U - c₀) ((e : ℤ), -g)) (exchangedCoord C (U - c₀) g e m) := by
  have hu : Transcendental l (U - c₀) := fun h => hU (by
    have h' := h.isIntegral.add (isIntegral_algebraMap (R := l) (x := (⟨c₀, hc₀⟩ : l)))
    rw [show U - c₀ + algebraMap l (HahnSeries ℝ κ) ⟨c₀, hc₀⟩ = U by simp] at h'
    exact h'.isAlgebraic)
  simpa only [sub_zero] using
    algebraicIndependent_exchangedCoord (U := U - c₀) (c₀ := 0) hC hu (zero_mem _) hAB

/-- The third claim after Statement 16.5.6, the transcendence degree: `trdeg_k l' = trdeg_k l`. The field `l'` is algebraic over `l'_0`, which has the transcendence basis `x', x_2, …, x_r, y, W` of `r + c + s = trdeg_k l` elements. -/
theorem trdeg_exchangedFieldOut (hC : IsRegularLocalChart l C) (hU : Transcendental l U)
    (hc₀ : c₀ ∈ l) (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    {G₀ : (HahnSeries ℝ κ)[X]}
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic) (hG₀θ₁ : G₀.eval θ₁ = 0) :
    Algebra.trdeg k (exchangedFieldOut C (U - c₀) g e m θ₁) = Algebra.trdeg k l := by
  rw [trdeg_eq_of_isAlgebraic exchangedField_le_exchangedFieldOut
    fun y hy => isAlgebraic_of_mem_exchangedFieldOut hG₀S hG₀m hG₀θ₁ hy, ← hC.card_eq_trdeg]
  have hind := (AlgebraicIndependent.option_iff.1
    (algebraicIndependent_exchangedCoord_of_mem hC hU hc₀ hAB)).1
  have h := (isTranscendenceBasis_adjoinRangeElem hind).lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at h
  simp only [Cardinal.lift_natCast, Cardinal.lift_id'] at h
  rw [exchangedField, ← h, add_assoc]

/-- The third claim after Statement 16.5.6: `ζ` is transcendental over `l'`, since it is transcendental over `l'_0` (`algebraicIndependent_exchangedCoord`) and `l'` is algebraic over `l'_0`. -/
theorem transcendental_exchangedFieldOut (hC : IsRegularLocalChart l C) (hU : Transcendental l U)
    (hc₀ : c₀ ∈ l) (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    {G₀ : (HahnSeries ℝ κ)[X]}
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic) (hG₀θ₁ : G₀.eval θ₁ = 0) :
    Transcendental (exchangedFieldOut C (U - c₀) g e m θ₁)
      (adjMonomial C (U - c₀) ((e : ℤ), -g)) := by
  have h : Transcendental (exchangedField C (U - c₀) g e m)
      (adjMonomial C (U - c₀) ((e : ℤ), -g)) :=
    IntermediateField.transcendental_adjoin_iff.2 (AlgebraicIndependent.option_iff.1
      (algebraicIndependent_exchangedCoord_of_mem hC hU hc₀ hAB)).2
  exact fun hζ => h (isAlgebraic_trans exchangedField_le_exchangedFieldOut
    (fun y hy => isAlgebraic_of_mem_exchangedFieldOut hG₀S hG₀m hG₀θ₁ hy) hζ)

end Transcendence

section Henselization

variable [IsAlgClosed (HahnSeries ℝ κ)] {l : IntermediateField k (HahnSeries ℝ κ)}
  {U c₀ θ : HahnSeries ℝ κ} {G G₀ : (HahnSeries ℝ κ)[X]}

/-- The third claim after Statement 16.5.6, the henselizations: `l(U)^h = l'(ζ)^h`. Here `C` is a regular local chart of `l` with standard étale presentation `(z, θ, G)`, and `θ_1` is a simple root of the specialization `G₀` of `G` with `|θ - θ_1| < 1`, as given by `exists_residueSection`. Hensel's lemma for `G` over `l'(ζ)` near `θ_1` gives `θ ∈ l'(ζ)^h`, so `l ⊆ l'(ζ)^h`, and Hensel's lemma for `G₀` over `l(U)` near `θ` gives `θ_1 ∈ l(U)^h`. -/
theorem henselizationIn_adjoinOne_exchangedFieldOut (hC : IsRegularLocalChart l C)
    (hc₀ : c₀ ∈ l) (hu : U - c₀ ≠ 0) (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hθR : θ ∈ C.ring) (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord))
    (hGm : G.Monic) (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic)
    (hdiff : ∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
      (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
        G.coeff n - G₀.coeff n = ∑ i, C.z i * h i)
    (hG₀θ₁ : G₀.eval θ₁ = 0) (hG₀' : absVal (G₀.derivative.eval θ₁) = 1)
    (hθθ₁ : absVal (θ - θ₁) < 1) :
    henselizationIn (adjoinOne l U) =
      henselizationIn (adjoinOne (exchangedFieldOut C (U - c₀) g e m θ₁)
        (adjMonomial C (U - c₀) ((e : ℤ), -g))) := by
  set u := U - c₀ with hu_def
  set ζ := adjMonomial C u ((e : ℤ), -g) with hζ
  set l' := exchangedFieldOut C u g e m θ₁ with hl'
  set M := adjoinOne l U with hM
  set N := adjoinOne l' ζ with hN
  set S := Algebra.adjoin k (Set.range C.coord) with hS
  have hcoordl : ∀ i, C.coord i ∈ l := fun i => hC.coord_mem i
  have hS1 : ∀ a ∈ S, absVal a ≤ 1 := fun a ha =>
    hC.model.absVal_le_one (IsRegularLocalChart.adjoin_coord_le hC ha)
  have hSl : S ≤ l.toSubalgebra := Algebra.adjoin_le (Set.range_subset_iff.2 hcoordl)
  have hYW : Algebra.adjoin k (Set.range (Sum.elim C.y C.w)) ≤ S :=
    Algebra.adjoin_mono (range_residueCoord_subset C)
  have hG1 : ∀ n, absVal (G.coeff n) ≤ 1 := fun n => hS1 _ (hGS n)
  have hG₀1 : ∀ n, absVal (G₀.coeff n) ≤ 1 := fun n => hS1 _ (hYW (hG₀S n))
  have hGG₀ : ∀ n, absVal (G.coeff n - G₀.coeff n) < 1 := fun n => by
    obtain ⟨h, hh, he⟩ := hdiff n
    rw [he]
    exact absVal_sum_z_mul_lt_one C hC.absVal_z_lt_one fun i => hS1 _ (hh i)
  have hG₀G : ∀ n, absVal (G₀.coeff n - G.coeff n) < 1 := fun n => by
    rw [Valuation.map_sub_swap]
    exact hGG₀ n
  have hθ1 : absVal θ ≤ 1 := hC.model.absVal_le_one hθR
  have hθl : θ ∈ l := hC.model.localRing_subset hθR
  have hθ₁1 : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = θ - (θ - θ₁) by ring]
    exact absVal.map_sub_le hθ1 hθθ₁.le
  -- `k(x, y, W, u) = l'_0(ζ)`.
  have hKeq := adjoin_insert_exchangedCoord hC.z_ne_zero (U := u) (c₀ := 0)
    (by rwa [sub_zero]) (zero_mem _) hAB
  simp only [sub_zero] at hKeq
  -- `l(U) ⊆ l'(ζ)^h`.
  have hKN : IntermediateField.adjoin k (insert u (Set.range C.coord)) ≤ N := by
    rw [← hKeq]
    refine IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨mem_adjoinOne_self, ?_⟩)
    rintro _ ⟨i, rfl⟩
    exact le_adjoinOne l' ζ (exchangedCoord_mem_exchangedFieldOut i)
  have huN : u ∈ N := hKN (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hcoordN : ∀ i, C.coord i ∈ N := fun i =>
    hKN (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hNH := le_henselizationIn N
  have hSN : S ≤ N.toSubalgebra := Algebra.adjoin_le (Set.range_subset_iff.2 hcoordN)
  have hθ₁N : θ₁ ∈ N := le_adjoinOne l' ζ self_mem_exchangedFieldOut
  obtain ⟨θ', hθ'N, hGθ', hθ'θ₁⟩ := exists_root_henselizationIn N hGm
    (fun n => hNH (hSN (hGS n))) hG1 (hNH hθ₁N) hθ₁1
    (by
      have := absVal_eval_sub_eval_lt_one hGG₀ hθ₁1
      rwa [hG₀θ₁, sub_zero] at this)
    (absVal_eq_one_of_absVal_sub_lt_one (absVal_derivative_eval_sub_eval_lt_one hGG₀ hθ₁1) hG₀')
  have hθ'θ : θ' = θ := eq_of_eval_eq_zero_of_absVal_sub_lt_one hG1 hθ1 hGθ hG' hGθ'
    (by
      rw [show θ' - θ = (θ' - θ₁) + (θ₁ - θ) by ring]
      exact absVal.map_add_lt hθ'θ₁ (by rwa [Valuation.map_sub_swap]))
  rw [hθ'θ] at hθ'N
  have hB : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ (henselizationIn N).toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθ'N, by
      rintro _ ⟨i, rfl⟩
      exact hNH (hcoordN i)⟩)
  have hmodel : ∀ y ∈ C.model, y ∈ henselizationIn N := fun y hy => by
    have hy' : y ∈ C.ring := mem_localRing_of_mem hy
    rw [hring] at hy'
    obtain ⟨a, ha, s, hs, -, rfl⟩ := hy'
    exact div_mem (hB ha) (hB hs)
  have hlN : l ≤ henselizationIn N := fun x hx => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 x hx
    exact div_mem (hmodel a ha) (hmodel b hb)
  have hMN : M ≤ henselizationIn N := adjoinOne_le hlN (by
    rw [show U = u + c₀ by rw [hu_def, sub_add_cancel]]
    exact add_mem (hNH huN) (hlN hc₀))
  -- `l'(ζ) ⊆ l(U)^h`.
  have hMH := le_henselizationIn M
  have hlM := le_adjoinOne l U
  have huM : u ∈ M := sub_mem mem_adjoinOne_self (hlM hc₀)
  have hKM : IntermediateField.adjoin k (insert u (Set.range C.coord)) ≤ M :=
    IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨huM, by
      rintro _ ⟨i, rfl⟩
      exact hlM (hcoordl i)⟩)
  rw [← hKeq] at hKM
  obtain ⟨θ'', hθ''M, hG₀θ'', hθ''θ⟩ := exists_root_henselizationIn M hG₀m
    (fun n => hMH (hlM (hSl (hYW (hG₀S n))))) hG₀1 (hMH (hlM hθl)) hθ1
    (by
      have := absVal_eval_sub_eval_lt_one hG₀G hθ1
      rwa [hGθ, sub_zero] at this)
    (absVal_eq_one_of_absVal_sub_lt_one (absVal_derivative_eval_sub_eval_lt_one hG₀G hθ1) hG')
  have hθ''θ₁ : θ'' = θ₁ := eq_of_eval_eq_zero_of_absVal_sub_lt_one hG₀1 hθ₁1 hG₀θ₁ hG₀' hG₀θ''
    (by
      rw [show θ'' - θ₁ = (θ'' - θ) + (θ - θ₁) by ring]
      exact absVal.map_add_lt hθ''θ hθθ₁)
  rw [hθ''θ₁] at hθ''M
  have hl'M : l' ≤ henselizationIn M := IntermediateField.adjoin_le_iff.2
    (Set.insert_subset_iff.2 ⟨hθ''M, by
      rintro _ ⟨i, rfl⟩
      exact hMH (hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))⟩)
  have hNM : N ≤ henselizationIn M :=
    adjoinOne_le hl'M (hMH (hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))))
  exact le_antisymm
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn N) hMN)
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn M) hNM)

/-- The third claim after Statement 16.5.6, the rational rank: `rr(l') = rr(l)`. The orders of `x', x_2, …, x_r` are independent, so `rr(l') ≥ r = rr(l)`, and `rr(l') ≤ rr(l'(ζ)^h) = rr(l(U)^h) = rr(l)` since `(l, U)` is a state. -/
theorem ratRank_exchangedFieldOut (hC : IsMonomialChart l C) (hU : IsState l U) (hc₀ : c₀ ∈ l)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hker : ∀ b, adjOrder C (U - c₀) b = 0 → ∃ t : ℤ, b = t • ((e : ℤ), -g))
    (hθR : θ ∈ C.ring) (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord))
    (hGm : G.Monic) (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic)
    (hdiff : ∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
      (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
        G.coeff n - G₀.coeff n = ∑ i, C.z i * h i)
    (hG₀θ₁ : G₀.eval θ₁ = 0) (hG₀' : absVal (G₀.derivative.eval θ₁) = 1)
    (hθθ₁ : absVal (θ - θ₁) < 1) :
    ratRank (exchangedFieldOut C (U - c₀) g e m θ₁) = ratRank l := by
  have hu : U - c₀ ≠ 0 := fun h => hU.transcendental (by
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap (⟨c₀, hc₀⟩ : l))
  have hh := henselizationIn_adjoinOne_exchangedFieldOut hC.toIsRegularLocalChart hc₀ hu hAB hθR
    hGS hGm hGθ hG' hring hG₀S hG₀m hdiff hG₀θ₁ hG₀' hθθ₁
  refine le_antisymm ?_ ?_
  · calc ratRank (exchangedFieldOut C (U - c₀) g e m θ₁)
        ≤ ratRank (adjoinOne (exchangedFieldOut C (U - c₀) g e m θ₁)
          (adjMonomial C (U - c₀) ((e : ℤ), -g))) := ratRank_mono (le_adjoinOne _ _)
      _ = ratRank l := by
        rw [← ratRank_henselizationIn, ← hh, ratRank_henselizationIn, hU.ratRank_eq]
  · rw [← hC.r_eq]
    have hv : LinearIndependent ℚ fun i =>
        (exchangedCoord C (U - c₀) g e m (Sum.inl i)).order :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).1
        (linearIndependent_order_exchangedCoord hC.z_ne_zero hu hAB hker)
    have hle : Submodule.span ℚ (Set.range fun i =>
        (exchangedCoord C (U - c₀) g e m (Sum.inl i)).order) ≤
        Submodule.span ℚ {x : ℝ | ∃ f ∈ exchangedFieldOut C (U - c₀) g e m θ₁,
          f ≠ 0 ∧ f.order = x} :=
      Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, exchangedCoord_mem_exchangedFieldOut (Sum.inl i),
          exchangedCoord_inl_ne_zero hC.z_ne_zero hu i, rfl⟩)
    have hrank := Submodule.rank_mono hle
    rw [rank_span hv, Cardinal.mk_range_eq _ hv.injective, Cardinal.mk_fin] at hrank
    exact hrank

/-- The third claim after Statement 16.5.6, the residue transcendence degree: `rtd(l') = rtd(l)`. The residues of `W` are algebraically independent, so `rtd(l') ≥ s = rtd(l)`, and `rtd(l') ≤ rtd(l'(ζ)^h) = rtd(l(U)^h) = rtd(l)` since `(l, U)` is a state. -/
theorem residueTrdeg_exchangedFieldOut (hC : IsMonomialChart l C) (hU : IsState l U)
    (hc₀ : c₀ ∈ l) (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hθR : θ ∈ C.ring) (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord))
    (hGm : G.Monic) (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    (hG₀S : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w)))
    (hG₀m : G₀.Monic)
    (hdiff : ∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
      (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
        G.coeff n - G₀.coeff n = ∑ i, C.z i * h i)
    (hG₀θ₁ : G₀.eval θ₁ = 0) (hG₀' : absVal (G₀.derivative.eval θ₁) = 1)
    (hθθ₁ : absVal (θ - θ₁) < 1) :
    Charts.residueTrdeg (exchangedFieldOut C (U - c₀) g e m θ₁) = Charts.residueTrdeg l := by
  have hu : U - c₀ ≠ 0 := fun h => hU.transcendental (by
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap (⟨c₀, hc₀⟩ : l))
  have hh := henselizationIn_adjoinOne_exchangedFieldOut hC.toIsRegularLocalChart hc₀ hu hAB hθR
    hGS hGm hGθ hG' hring hG₀S hG₀m hdiff hG₀θ₁ hG₀' hθθ₁
  set l' := exchangedFieldOut C (U - c₀) g e m θ₁ with hl'
  refine le_antisymm ?_ ?_
  · calc Charts.residueTrdeg l'
        ≤ Charts.residueTrdeg (adjoinOne l' (adjMonomial C (U - c₀) ((e : ℤ), -g))) :=
          residueTrdeg_mono (le_adjoinOne _ _)
      _ = Charts.residueTrdeg l := by
        rw [← residueTrdeg_henselizationIn, ← hh, residueTrdeg_henselizationIn,
          hU.residueTrdeg_eq]
  · rw [← hC.s_eq]
    have hwl : ∀ j, C.w j ∈ l' := fun j =>
      exchangedCoord_mem_exchangedFieldOut (Sum.inr (Sum.inr j))
    have hw1 : ∀ j, absVal (C.w j) ≤ 1 := fun j => hC.model.absVal_le_one (hC.w_mem j)
    have hW : AlgebraicIndependent k fun j =>
        (⟨residue (C.w j), IntermediateField.subset_adjoin k _ ⟨C.w j, ⟨hwl j, hw1 j⟩, rfl⟩⟩ :
          IntermediateField.adjoin k (residueSet l')) :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin k (residueSet l')).val
        hC.residue_algebraicIndependent
    have h : (C.s : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (residueSet l')) := by
      simpa using hW.lift_cardinalMk_le_trdeg
    exact h

end Henselization

section FunctionField

variable {l : IntermediateField k (HahnSeries ℝ κ)}

/-- The third claim after Statement 16.5.6: `l'` is a function field in `Ω`. It is generated by finitely many elements, and since `rr(l) = r` is positive, `x', x_2, …, x_r` is not empty and its first element has a non-zero order, so an absolute value different from `0` and `1`. -/
theorem isFunctionFieldIn_exchangedFieldOut (hC : IsMonomialChart l C) (hl : IsFunctionFieldIn l)
    (hu : u ≠ 0) (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hker : ∀ b, adjOrder C u b = 0 → ∃ t : ℤ, b = t • ((e : ℤ), -g)) :
    IsFunctionFieldIn (exchangedFieldOut C u g e m θ₁) := by
  have hr : 0 < C.r := by
    obtain ⟨f, hf, h0, h1⟩ := hl.2
    have hf0 : f ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have hord : f.order ≠ 0 := fun h => h1 (by rw [absVal_of_ne_zero hf0, h]; simp)
    have hpos : 0 < ratRank l := by
      rw [ratRank, rank_pos_iff_exists_ne_zero]
      exact ⟨⟨_, Submodule.subset_span ⟨f, hf, hf0, rfl⟩⟩, fun h => hord (congrArg Subtype.val h)⟩
    rw [← hC.r_eq] at hpos
    exact_mod_cast hpos
  have hx0 := exchangedCoord_inl_ne_zero (g := g) (e := e) (m := m) hC.z_ne_zero hu ⟨0, hr⟩
  have hord := (linearIndependent_order_exchangedCoord hC.z_ne_zero hu hAB hker).ne_zero ⟨0, hr⟩
  refine ⟨IntermediateField.fg_adjoin_of_finite ((Set.finite_range _).insert _), _,
    exchangedCoord_mem_exchangedFieldOut (Sum.inl ⟨0, hr⟩), (Valuation.ne_zero_iff _).2 hx0,
    fun h => hord ?_⟩
  rwa [absVal_of_ne_zero hx0, Real.toNNReal_eq_one, Real.exp_eq_one_iff, neg_eq_zero] at h

end FunctionField

section Claim

variable [IsAlgClosed (HahnSeries ℝ κ)] {l : IntermediateField k (HahnSeries ℝ κ)}
  {U c₀ : HahnSeries ℝ κ}

/-- **The third claim after Statement 16.5.6** (the exchanged field). Let `(l, U)` be a state, `C` a monomial chart of `l`, `c_0 ∈ l` and `u = U - c_0`, and let the kernel of `ω = adjOrder C u` be `ℤ(e, -g)` with `A g_m + B e = 1` (Lemma 16.5.2 and Definition 16.5.3). Let `θ ∈ R` be the étale generator of `C` and `θ_1` its residue section (the first claim, `exists_residueSection`): a simple root of the monic `G₀` with coefficients in `k[y, W]`, with `|θ - θ_1| < 1`. Then `l' = k(θ_1, x', x_2, …, x_r, y, W)` is a function field in `Ω` with the transcendence degree, the rational rank and the residue transcendence degree of `l`, `ζ = u^e x^{-g}` is transcendental over `l'`, and `l(U)^h = l'(ζ)^h`. -/
theorem exists_exchangedFieldOut (hC : IsMonomialChart l C) (hU : IsState l U) (hc₀ : c₀ ∈ l)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1)
    (hker : ∀ b, adjOrder C (U - c₀) b = 0 → ∃ t : ℤ, b = t • ((e : ℤ), -g)) :
    ∃ θ ∈ C.ring, ∃ (G₀ : (HahnSeries ℝ κ)[X]) (θ₁ : HahnSeries ℝ κ),
      (∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w))) ∧ G₀.Monic ∧
      G₀.eval θ₁ = 0 ∧ absVal (G₀.derivative.eval θ₁) = 1 ∧ absVal (θ - θ₁) < 1 ∧
      IsFunctionFieldIn (exchangedFieldOut C (U - c₀) g e m θ₁) ∧
      Algebra.trdeg k (exchangedFieldOut C (U - c₀) g e m θ₁) = Algebra.trdeg k l ∧
      ratRank (exchangedFieldOut C (U - c₀) g e m θ₁) = ratRank l ∧
      Charts.residueTrdeg (exchangedFieldOut C (U - c₀) g e m θ₁) = Charts.residueTrdeg l ∧
      Transcendental (exchangedFieldOut C (U - c₀) g e m θ₁)
        (adjMonomial C (U - c₀) ((e : ℤ), -g)) ∧
      henselizationIn (adjoinOne l U) =
        henselizationIn (adjoinOne (exchangedFieldOut C (U - c₀) g e m θ₁)
          (adjMonomial C (U - c₀) ((e : ℤ), -g))) := by
  have hR := hC.toIsRegularLocalChart
  obtain ⟨θ, hθR, G, G₀, θ₁, hGS, hGm, hGθ, hG', hring, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁,
    -⟩ := exists_residueSection hR
  have hu : U - c₀ ≠ 0 := fun h => hU.transcendental (by
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap (⟨c₀, hc₀⟩ : l))
  exact ⟨θ, hθR, G₀, θ₁, hG₀S, hG₀m, hG₀θ₁, hG₀', hθθ₁,
    isFunctionFieldIn_exchangedFieldOut hC hU.isFunctionFieldIn hu hAB hker,
    trdeg_exchangedFieldOut hR hU.transcendental hc₀ hAB hG₀S hG₀m hG₀θ₁,
    ratRank_exchangedFieldOut hC hU hc₀ hAB hker hθR hGS hGm hGθ hG' hring hG₀S hG₀m hdiff hG₀θ₁
      hG₀' hθθ₁,
    residueTrdeg_exchangedFieldOut hC hU hc₀ hAB hθR hGS hGm hGθ hG' hring hG₀S hG₀m hdiff hG₀θ₁
      hG₀' hθθ₁,
    transcendental_exchangedFieldOut hR hU.transcendental hc₀ hAB hG₀S hG₀m hG₀θ₁,
    henselizationIn_adjoinOne_exchangedFieldOut hR hc₀ hu hAB hθR hGS hGm hGθ hG' hring hG₀S
      hG₀m hdiff hG₀θ₁ hG₀' hθθ₁⟩

end Claim

end Singularity.Monomialization
