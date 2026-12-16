/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.NormalForm
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.Induction.NewtonHenselization
import Singularity.Monomialization.Induction.State
import Singularity.Monomialization.Induction.TerminalPairInvariants
import Singularity.Monomialization.Main.ChartTerminalPair
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.Wild.ExchangePrimitive

/-!
# The exchanged field and the new state of the inside wild case

The fifth claim after Statement 16.6.4 of Volume 10 of the handbook, without the truncation (item W9 of the plan on issue #1433). Let `C` be a monomial chart of `L ⊆ Ω` with coordinates `z`, let `L` be a function field in `Ω` and `T` transcendental over `L` with `L(T)` of the rational rank and residue transcendence degree of `L`, and let `(w_0, θ_0)` be the exchange point in direction `i` of `Wild/ExchangePoint.lean`, separable over `F = k(z_j : j ≠ i)(T)`, with its primitive element `c'` of `Wild/ExchangePrimitive.lean`. The *exchanged field* is `l' = F(w_0, θ_0) = F(c')`, and for a scale `ϖ ∈ l'` with `|z_i - w_0| < |ϖ|` the new variable is `U' = (z_i - w_0)/ϖ`. Then:

* `l'` is a function field in `Ω` with `trdeg_k l' = trdeg_k L`, `rr(l') = rr(L)` and `s(l') = s(L)`;
* `(l', U')` is a state with `|U'| < 1`;
* `L(T)(c')` and `l'(U')` have the same henselization, which is `L(T)^h`.

## Main definitions

* `exchangedFieldIn`: the field `l' = F(w_0, θ_0)`, as a subfield of `Ω` over `k`.

## Main results

* `exchangeSolution_mem_henselizationIn`, `IsRegularLocalChart.exchangePoint_mem_henselizationIn`: the exchange point lies in the henselization of every subfield that contains the data of the system (Proposition 14.1.4 (H6)).
* `trdeg_exchangedFieldIn`, `transcendental_exchangedFieldIn`: the transcendence degree, and `U'` is transcendental over `l'`.
* `IsMonomialChart.ratRank_exchangedFieldIn`, `IsMonomialChart.residueTrdeg_exchangedFieldIn`, `IsMonomialChart.isFunctionFieldIn_exchangedFieldIn`, `IsMonomialChart.isState_exchangedFieldIn`: the invariants and the new state.
* `IsRegularLocalChart.henselizationIn_adjoinOne_exchangedFieldIn`: `L(T)^h = l'(U')^h`.
* `IsMonomialChart.exists_exchangedState`: **the exchanged field and the new state**.

## The proof

Newton's method for the exchange system over the henselian field `L(T)^h` puts `w_0` and `θ_0` in `L(T)^h`, so `l'(U') ⊆ L(T)^h`. Conversely `z_i = w_0 + ϖ U'` and `T` lie in `l'(U')`, and Hensel's lemma for the étale polynomial `G(z; Y)` near `θ_0`, a simple root of `G(z with z_i ↦ w_0; Y)`, puts the étale generator `θ` in `l'(U')^h`; since the ring of `C` is the local ring of `k[z, θ]`, `L ⊆ l'(U')^h`. The field `l'` is algebraic over `F`, which has the transcendence basis `z_j (j ≠ i), T`, so `trdeg_k l' = trdeg_k L` and `z_i` is transcendental over `l'`. For the rational rank and the residue transcendence degree, `l' ⊆ L(T)^h` bounds them above by those of `L`. Below, the monomial and residue coordinates of `C` other than `z_i` lie in `l'`, and `w_0` replaces `z_i`: the bound `|z_i - w_0| < ω ≤ |d_i(a)| ≤ |ν_i|` gives `|w_0| = |z_i|` when `z_i` is a monomial coordinate (`ν_i = z_i`), and the same residue when it is a residue coordinate (`ν_i = 1`).

## Choices

The scale `ϖ` is left free: every `ϖ ∈ l'` with `|z_i - w_0| < |ϖ|` gives a state, for instance `ϖ = 1`; the Taylor map of the fourth claim fixes it. The henselization statement compares `L(T)(c')` and `l'(U')` for the field `L` of the chart, which is `l(a)` in the book.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Monomialization

open Charts

section Newton

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {ι : Type*} [DecidableEq ι]

/-- The coefficients of the exchange system over `{|c| ≤ 1}` lie in every subfield `K` that contains `t` and the `c_j`, `j ≠ i`. -/
theorem coeff_exchangeSystem_mem (K : IntermediateField k (HahnSeries ℝ κ)) (i : ι)
    {c : ι → (absVal (κ := κ)).integer} (hc : ∀ j, j ≠ i → (c j : HahnSeries ℝ κ) ∈ K)
    {t : (absVal (κ := κ)).integer} (ht : (t : HahnSeries ℝ κ) ∈ K)
    (G P Q : MvPolynomial (Option ι) k) (r : Fin 2) (s : Fin 2 →₀ ℕ) :
    (((exchangeSystem i toInteger c t G P Q r).coeff s : (absVal (κ := κ)).integer) :
      HahnSeries ℝ κ) ∈ K := by
  let M : Subring (MvPolynomial (Fin 2) (absVal (κ := κ)).integer) :=
    (MvPolynomial.map (algebraMap K (HahnSeries ℝ κ))).range.comap
      (MvPolynomial.map (absVal (κ := κ)).integer.subtype)
  have hCM : ∀ b : (absVal (κ := κ)).integer, (b : HahnSeries ℝ κ) ∈ K →
      MvPolynomial.C b ∈ M := fun b hb => ⟨MvPolynomial.C ⟨b, hb⟩, by simp⟩
  have hXM : ∀ n, (X n : MvPolynomial (Fin 2) (absVal (κ := κ)).integer) ∈ M :=
    fun n => ⟨X n, by simp⟩
  have hsub : ∀ f, exchangeSubst i (toInteger (k := k) (κ := κ)) c f ∈ M := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [exchangeSubst, coe_eval₂Hom, eval₂_C, RingHom.comp_apply]
      exact hCM _ (show ((toInteger (k := k) (κ := κ) r : (absVal (κ := κ)).integer) :
        HahnSeries ℝ κ) ∈ K from K.algebraMap_mem r)
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      rcases o with _ | j
      · simpa [exchangeSubst] using hXM 1
      · by_cases h : j = i
        · simpa [exchangeSubst, h] using hXM 0
        · simpa [exchangeSubst, h] using hCM _ (hc j h)
  have hS : exchangeSystem i toInteger c t G P Q r ∈ M := by
    fin_cases r
    · exact hsub G
    · exact sub_mem (hsub P) (mul_mem (hCM t ht) (hsub Q))
  obtain ⟨q, hq⟩ := RingHom.mem_range.1 (Subring.mem_comap.1 hS)
  have h := congrArg (fun f => f.coeff s) hq
  simp only [coeff_map] at h
  have h' : ((q.coeff s : K) : HahnSeries ℝ κ) =
      ((exchangeSystem i toInteger c t G P Q r).coeff s : HahnSeries ℝ κ) := h
  exact h' ▸ (q.coeff s).2

/-- **Proposition 14.1.4 (H6) for the exchange system.** In the setting of `exists_exchangeSolution`, a zero `(w_0, θ_0)` of the system with `|(w_0, θ_0) - (x_i, x_none)| < ρ` has its coordinates in the henselization `K^h` of every subfield `K` that contains `t` and all the `x_o`. -/
theorem exchangeSolution_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    {x : Option ι → HahnSeries ℝ κ} (hx : ∀ o, absVal (x o) ≤ 1) (i : ι) {t : HahnSeries ℝ κ}
    (ht : absVal t ≤ 1) {G P Q : MvPolynomial (Option ι) k} {ρ : ℝ≥0}
    (hG : aeval x G = 0) (hJ : absVal (exchangeJac i x t G P Q) = ρ)
    (hσ : absVal (aeval x P - t * aeval x Q) < ρ ^ 2) {w₀ θ₀ : HahnSeries ℝ κ}
    (h0 : aeval (exchangePt i x ![w₀, θ₀]) G = 0)
    (h1 : aeval (exchangePt i x ![w₀, θ₀]) P = t * aeval (exchangePt i x ![w₀, θ₀]) Q)
    (hb : vecAbs (![w₀, θ₀] - ![x (some i), x none]) < ρ)
    (K : IntermediateField k (HahnSeries ℝ κ)) (htK : t ∈ K) (hxK : ∀ o, x o ∈ K) :
    w₀ ∈ henselizationIn K ∧ θ₀ ∈ henselizationIn K := by
  let cI : ι → (absVal (κ := κ)).integer := fun j =>
    ⟨x (some j), (Valuation.mem_integer_iff _ _).2 (hx (some j))⟩
  let tI : (absVal (κ := κ)).integer := ⟨t, (Valuation.mem_integer_iff _ _).2 ht⟩
  set S := exchangeSystem i toInteger cI tI G P Q with hS
  have he : ∀ r, (absVal (κ := κ)).integer.subtype (toInteger r) =
      algebraMap k (HahnSeries ℝ κ) r := fun _ => rfl
  have hc : ∀ j, j ≠ i → (absVal (κ := κ)).integer.subtype (cI j) = x (some j) :=
    fun _ _ => rfl
  have hev : ∀ v, evalVec S v = ![aeval (exchangePt i x v) G,
      aeval (exchangePt i x v) P - t * aeval (exchangePt i x v) Q] := by
    intro v
    funext r
    fin_cases r
    · exact eval₂_exchangeSystem_zero _ he hc v
    · exact eval₂_exchangeSystem_one _ he hc v
  have hjac : ∀ v, (jacAt S v).det = exchangeJac i (exchangePt i x v) t G P Q :=
    fun v => det_exchangeSystem _ he hc v
  set a : Fin 2 → HahnSeries ℝ κ := ![x (some i), x none] with ha
  have hxa : exchangePt i x a = x := exchangePt_self i x
  have ha1 : vecAbs a ≤ 1 := vecAbs_le_iff.2 fun r => by
    fin_cases r
    exacts [hx _, hx _]
  have hJa : absVal (jacAt S a).det = ρ := by rw [hjac, hxa, hJ]
  have hSa : vecAbs (evalVec S a) ≤ absVal (aeval x P - t * aeval x Q) := by
    rw [hev, hxa]
    refine vecAbs_le_iff.2 fun r => ?_
    fin_cases r
    · simp [hG]
    · simp
  have hz : evalVec S ![w₀, θ₀] = 0 := by
    rw [hev, h0, h1, sub_self]
    funext r
    fin_cases r <;> rfl
  have hmem := newton_mem_henselizationIn ha1 ((hSa.trans_lt hσ).trans_eq (by rw [hJa]))
    (fun r s => coeff_exchangeSystem_mem K i (fun j _ => hxK (some j)) htK G P Q r s)
    (fun r => by
      fin_cases r
      exacts [hxK _, hxK _])
    hz (by rw [hJa]; exact hb)
  exact ⟨hmem 0, hmem 1⟩

end Newton

section Chart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- `|d_i(a)| ≤ |ν_i|` for `a ∈ R`, since `d_i = ν_i ∂_i` and `|∂_i a| ≤ 1`. -/
theorem IsRegularLocalChart.absVal_logDual_le_normalizer [DecidableEq C.Idx]
    (hC : IsRegularLocalChart L C) (j : C.Idx) {a : L} (ha : (a : HahnSeries ℝ κ) ∈ C.ring) :
    absVal (IsRegularLocalChart.logDual hC j a : HahnSeries ℝ κ) ≤ absVal (C.normalizer j) := by
  rw [IsRegularLocalChart.logDual_apply, IntermediateField.coe_mul, map_mul,
    IsRegularLocalChart.coe_normalizerIn hC]
  exact mul_le_of_le_one_right' (hC.model.absVal_le_one
    (IsRegularLocalChart.partialCoord_mem hC j ha))

/-- **The exchange point lies in the henselization.** In the setting of `IsRegularLocalChart.exists_exchangePoint`, a zero `(w_0, θ_0)` of the exchange system with `ω |(w_0, θ_0) - (z_i, θ)| ≤ σ` has `w_0, θ_0 ∈ K^h` for every subfield `K` containing `T`, `θ` and the coordinates `z`. -/
theorem IsRegularLocalChart.exchangePoint_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    [DecidableEq C.Idx] (hC : IsRegularLocalChart L C) {a : L}
    (ha : (a : HahnSeries ℝ κ) ∈ C.ring) (i : C.Idx) {ω : ℝ≥0}
    (hω : ω ≤ absVal (IsRegularLocalChart.logDual hC i a : HahnSeries ℝ κ))
    {T : HahnSeries ℝ κ} (hT : absVal T ≤ 1) {q : ℕ}
    (hσ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ω ^ 2) {θ : HahnSeries ℝ κ} (hθ : θ ∈ C.ring)
    {G P Q : MvPolynomial (Option C.Idx) k} (hG : aeval (etalePoint C θ) G = 0)
    (hGY : absVal (aeval (etalePoint C θ) (pderiv none G)) = 1)
    (hQ : absVal (aeval (etalePoint C θ) Q) = 1)
    (hPQ : aeval (etalePoint C θ) P = a * aeval (etalePoint C θ) Q)
    (hmem : ∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring)
    {w₀ θ₀ : HahnSeries ℝ κ} (h0 : aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0)
    (h1 : aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
      T ^ q * aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q)
    (hb : ω * vecAbs (![w₀, θ₀] - ![C.coord i, θ]) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ)))
    {K : IntermediateField k (HahnSeries ℝ κ)} (hTK : T ∈ K) (hθK : θ ∈ K)
    (hzK : ∀ j, C.coord j ∈ K) :
    w₀ ∈ henselizationIn K ∧ θ₀ ∈ henselizationIn K := by
  set ρ := absVal (IsRegularLocalChart.partialCoord hC i a : HahnSeries ℝ κ) with hρ
  have hωρ : ω ≤ ρ := hω.trans (IsRegularLocalChart.absVal_logDual_le_partialCoord hC i a)
  have hρ1 : ρ ≤ 1 :=
    hC.model.absVal_le_one (IsRegularLocalChart.partialCoord_mem hC i ha)
  have hσρ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ρ ^ 2 :=
    hσ.trans_le (pow_le_pow_left₀ zero_le hωρ 2)
  have hσ1 : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ρ :=
    hσρ.trans_le (by rw [sq]; exact mul_le_of_le_one_left' hρ1)
  have hx : ∀ o, absVal (etalePoint C θ o) ≤ 1 := fun o => hC.model.absVal_le_one (by
    rcases o with _ | j
    exacts [hθ, IsRegularLocalChart.coord_mem hC j])
  have hJ := IsRegularLocalChart.absVal_exchangeJac hC hθ hG hGY hQ hmem hPQ i hσ1
  have hPx : absVal (aeval (etalePoint C θ) P - T ^ q * aeval (etalePoint C θ) Q) =
      absVal (T ^ q - (a : HahnSeries ℝ κ)) := by
    rw [hPQ, ← sub_mul, map_mul, hQ, mul_one, Valuation.map_sub_swap]
  have hTq : absVal (T ^ q) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le hT
  have hv : vecAbs (![w₀, θ₀] - ![C.coord i, θ]) < ω :=
    lt_of_mul_lt_mul_left (hb.trans_lt (hσ.trans_eq (sq ω))) zero_le
  exact exchangeSolution_mem_henselizationIn hx i hTq hG hJ (by rw [hPx]; exact hσρ) h0 h1
    (hv.trans_le hωρ) K (pow_mem hTK q) fun o => by
      rcases o with _ | j
      exacts [hθK, hzK j]

end Chart

section Field

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {T w₀ θ₀ : HahnSeries ℝ κ}
  {i : C.Idx}

/-- The exchanged field `l' = F(w_0, θ_0)` of the inside case, for `F = k(z_j : j ≠ i)(T)` the field `insideExchangedField C T i`, as a subfield of `Ω` over `k`. -/
noncomputable def exchangedFieldIn (C : Chart k κ) (T : HahnSeries ℝ κ) (i : C.Idx)
    (w₀ θ₀ : HahnSeries ℝ κ) : IntermediateField k (HahnSeries ℝ κ) :=
  (IntermediateField.adjoin (insideExchangedField C T i) {w₀, θ₀}).restrictScalars k

theorem insideExchangedField_le_exchangedFieldIn :
    insideExchangedField C T i ≤ exchangedFieldIn C T i w₀ θ₀ := fun y hy =>
  (IntermediateField.adjoin (insideExchangedField C T i) {w₀, θ₀}).algebraMap_mem ⟨y, hy⟩

theorem left_mem_exchangedFieldIn : w₀ ∈ exchangedFieldIn C T i w₀ θ₀ :=
  (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin
    (insideExchangedField C T i) ({w₀, θ₀} : Set (HahnSeries ℝ κ)) (Set.mem_insert w₀ {θ₀}))

theorem right_mem_exchangedFieldIn : θ₀ ∈ exchangedFieldIn C T i w₀ θ₀ :=
  (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin
    (insideExchangedField C T i) ({w₀, θ₀} : Set (HahnSeries ℝ κ))
    (Set.mem_insert_of_mem w₀ (Set.mem_singleton θ₀)))

/-- `l' = k(w_0, θ_0, T, z_j : j ≠ i)`. -/
theorem exchangedFieldIn_eq : exchangedFieldIn C T i w₀ θ₀ =
    IntermediateField.adjoin k (insert w₀ (insert θ₀ (insert T (C.coord '' {i}ᶜ)))) := by
  rw [exchangedFieldIn, IntermediateField.restrictScalars_adjoin]
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_))
    (IntermediateField.adjoin_le_iff.2 ?_)
  · intro y hy
    exact (IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin k _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)) :
      insideExchangedField C T i ≤ _) hy
  · rintro y (rfl | rfl)
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rintro y (rfl | rfl | hy)
    · exact IntermediateField.subset_adjoin k _ (Or.inr (Set.mem_insert _ _))
    · exact IntermediateField.subset_adjoin k _
        (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ hy))

/-- `l'` is algebraic over `F` when `w_0` and `θ_0` are. -/
theorem isAlgebraic_of_mem_exchangedFieldIn (h0 : IsIntegral (insideExchangedField C T i) w₀)
    (h1 : IsIntegral (insideExchangedField C T i) θ₀) {y : HahnSeries ℝ κ}
    (hy : y ∈ exchangedFieldIn C T i w₀ θ₀) : IsAlgebraic (insideExchangedField C T i) y := by
  have := IntermediateField.isAlgebraic_adjoin_pair h0 h1
  exact (IntermediateField.isAlgebraic_iff
    (x := (⟨y, (IntermediateField.mem_restrictScalars k).1 hy⟩ :
      IntermediateField.adjoin (insideExchangedField C T i) {w₀, θ₀}))).1
    (Algebra.IsAlgebraic.isAlgebraic _)

/-- The coordinates of a regular local chart of `L` and an element `T` transcendental over `L` are algebraically independent over `k`. -/
theorem IsRegularLocalChart.algebraicIndependent_option_coord (hC : IsRegularLocalChart L C)
    (hT : Transcendental L T) :
    AlgebraicIndependent k fun o : Option C.Idx => o.elim T C.coord := by
  refine AlgebraicIndependent.option_iff.2
    ⟨Monomialization.IsRegularLocalChart.algebraicIndependent_coord hC, ?_⟩
  have hle : Algebra.adjoin k (Set.range C.coord) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun m => hC.coord_mem m)
  exact Transcendental.of_tower_top_of_subalgebra_le hle hT

/-- **The transcendence degree** of the exchanged field: `trdeg_k l' = trdeg_k L`, since `l'` is algebraic over `F`, which has the transcendence basis `z_j (j ≠ i), T`. -/
theorem trdeg_exchangedFieldIn (hC : IsRegularLocalChart L C) (hT : Transcendental L T)
    (h0 : IsIntegral (insideExchangedField C T i) w₀)
    (h1 : IsIntegral (insideExchangedField C T i) θ₀) :
    Algebra.trdeg k (exchangedFieldIn C T i w₀ θ₀) = Algebra.trdeg k L := by
  rw [trdeg_eq_of_isAlgebraic insideExchangedField_le_exchangedFieldIn
    (fun y hy => isAlgebraic_of_mem_exchangedFieldIn h0 h1 hy),
    trdeg_insideExchangedField (IsRegularLocalChart.algebraicIndependent_option_coord hC hT) i, ← hC.card_eq_trdeg]
  simp [Chart.Idx, Fintype.card_sum, add_assoc]

/-- **The new variable is transcendental**: `z_i` is transcendental over `F`, hence over `l'`, and so is `U' = (z_i - w_0)/ϖ` for `ϖ ∈ l'` non-zero. -/
theorem transcendental_exchangedFieldIn (hC : IsRegularLocalChart L C) (hT : Transcendental L T)
    (h0 : IsIntegral (insideExchangedField C T i) w₀)
    (h1 : IsIntegral (insideExchangedField C T i) θ₀) {ϖ : HahnSeries ℝ κ}
    (hϖ : ϖ ∈ exchangedFieldIn C T i w₀ θ₀) (hϖ0 : ϖ ≠ 0) :
    Transcendental (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ) := by
  have hz : Transcendental (exchangedFieldIn C T i w₀ θ₀) (C.coord i) := fun h =>
    transcendental_coord_insideExchangedField (IsRegularLocalChart.algebraicIndependent_option_coord hC hT) i
      (isAlgebraic_trans insideExchangedField_le_exchangedFieldIn
        (fun y hy => isAlgebraic_of_mem_exchangedFieldIn h0 h1 hy) h)
  intro h
  apply hz
  have hw : IsIntegral (exchangedFieldIn C T i w₀ θ₀) w₀ :=
    isIntegral_algebraMap (x := (⟨w₀, left_mem_exchangedFieldIn⟩ : exchangedFieldIn C T i w₀ θ₀))
  have hv : IsIntegral (exchangedFieldIn C T i w₀ θ₀) ϖ :=
    isIntegral_algebraMap (x := (⟨ϖ, hϖ⟩ : exchangedFieldIn C T i w₀ θ₀))
  have := (hv.mul h.isIntegral).add hw
  rw [mul_div_cancel₀ _ hϖ0, sub_add_cancel] at this
  exact this.isAlgebraic

/-- A monomial coordinate `z_j` of `C` has an element of `l'` with the same order: `z_j` itself for `j ≠ i`, and `w_0` for `j = i` when `|z_i - w_0| < |z_i|`. -/
theorem IsRegularLocalChart.exists_mem_exchangedFieldIn_order_eq (hC : IsRegularLocalChart L C)
    (hwz : absVal (w₀ - C.coord i) < absVal (C.normalizer i)) (j : Fin C.r) :
    ∃ f ∈ exchangedFieldIn C T i w₀ θ₀, f ≠ 0 ∧ f.order = (C.z j).order := by
  by_cases hj : Sum.inl j = i
  · subst hj
    have hz0 := hC.z_ne_zero j
    have hwz' : absVal (w₀ - C.z j) < absVal (C.z j) := hwz
    have hw : absVal w₀ = absVal (C.z j) := Valuation.map_eq_of_sub_lt _ hwz'
    have hw0 : w₀ ≠ 0 := fun h => hz0 (by
      rw [h, map_zero] at hw
      exact (Valuation.zero_iff _).1 hw.symm)
    exact ⟨w₀, left_mem_exchangedFieldIn, hw0, order_eq_of_absVal_eq hw0 hz0 hw⟩
  · exact ⟨C.z j, insideExchangedField_le_exchangedFieldIn
      (coord_mem_insideExchangedField (C := C) (j := Sum.inl j) hj), hC.z_ne_zero j, rfl⟩

/-- A residue coordinate `W_j` of `C` has an element of `l'` of absolute value at most `1` with the same residue: `W_j` itself for `j ≠ i`, and `w_0` for `j = i` when `|W_j - w_0| < 1`. -/
theorem IsRegularLocalChart.exists_mem_exchangedFieldIn_residue_eq (hC : IsRegularLocalChart L C)
    (hwz : absVal (w₀ - C.coord i) < absVal (C.normalizer i)) (j : Fin C.s) :
    ∃ f ∈ exchangedFieldIn C T i w₀ θ₀, absVal f ≤ 1 ∧ residue f = residue (C.w j) := by
  have hW1 : absVal (C.w j) ≤ 1 := hC.model.absVal_le_one (hC.w_mem j)
  by_cases hj : Sum.inr (Sum.inr j) = i
  · subst hj
    have hwz' : absVal (w₀ - C.w j) < 1 := by simpa [Chart.normalizer, Chart.coord] using hwz
    refine ⟨w₀, left_mem_exchangedFieldIn, ?_, residue_eq_of_absVal_sub_lt_one hwz'⟩
    rw [show w₀ = (w₀ - C.w j) + C.w j by ring]
    exact absVal.map_add_le hwz'.le hW1
  · exact ⟨C.w j, insideExchangedField_le_exchangedFieldIn
      (coord_mem_insideExchangedField (C := C) (j := Sum.inr (Sum.inr j)) hj), hW1, rfl⟩

end Field

section Henselization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  [IsAlgClosed (HahnSeries ℝ κ)] {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  {T w₀ θ₀ ϖ : HahnSeries ℝ κ} {i : C.Idx}

omit [IsAlgClosed (HahnSeries ℝ κ)] in
/-- `l'(U') ⊆ L(T)^h` when `l' ⊆ L(T)^h` and `ϖ ∈ l'`. -/
theorem adjoinOne_exchangedFieldIn_le (hC : IsRegularLocalChart L C)
    (hle : exchangedFieldIn C T i w₀ θ₀ ≤ henselizationIn (adjoinOne L T))
    (hϖ : ϖ ∈ exchangedFieldIn C T i w₀ θ₀) :
    adjoinOne (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ) ≤
      henselizationIn (adjoinOne L T) :=
  adjoinOne_le hle (div_mem (sub_mem (le_henselizationIn _ (le_adjoinOne L T (hC.coord_mem i)))
    (hle left_mem_exchangedFieldIn)) (hle hϖ))

/-- **The exchanged field lies in `L(T)^h`**: Newton's method for the exchange system over `L(T)^h` puts `w_0` and `θ_0` in `L(T)^h`. -/
theorem IsRegularLocalChart.exchangedFieldIn_le_henselizationIn [DecidableEq C.Idx]
    (hC : IsRegularLocalChart L C) {a : L} (ha : (a : HahnSeries ℝ κ) ∈ C.ring) {ω : ℝ≥0}
    (hω : ω ≤ absVal (IsRegularLocalChart.logDual hC i a : HahnSeries ℝ κ))
    (hT : absVal T ≤ 1) {q : ℕ} (hσ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ω ^ 2)
    {θ : HahnSeries ℝ κ} (hθ : θ ∈ C.ring) {G P Q : MvPolynomial (Option C.Idx) k}
    (hG : aeval (etalePoint C θ) G = 0)
    (hGY : absVal (aeval (etalePoint C θ) (pderiv none G)) = 1)
    (hQ : absVal (aeval (etalePoint C θ) Q) = 1)
    (hPQ : aeval (etalePoint C θ) P = a * aeval (etalePoint C θ) Q)
    (hmem : ∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring)
    (h0 : aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0)
    (h1 : aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
      T ^ q * aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q)
    (hb : ω * vecAbs (![w₀, θ₀] - ![C.coord i, θ]) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ))) :
    exchangedFieldIn C T i w₀ θ₀ ≤ henselizationIn (adjoinOne L T) := by
  have hLM := le_adjoinOne L T
  have hMH := le_henselizationIn (adjoinOne L T)
  obtain ⟨hw, hθ'⟩ := IsRegularLocalChart.exchangePoint_mem_henselizationIn hC ha i hω hT hσ hθ
    hG hGY hQ hPQ hmem h0 h1 hb mem_adjoinOne_self (hLM (hC.model.localRing_subset hθ))
    fun j => hLM (hC.coord_mem j)
  rw [exchangedFieldIn_eq]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y (rfl | rfl | rfl | ⟨j, -, rfl⟩)
  · exact hw
  · exact hθ'
  · exact hMH mem_adjoinOne_self
  · exact hMH (hLM (hC.coord_mem j))

/-- **`L ⊆ l'(U')^h`.** The coordinates and `T` lie in `l'(U')`, since `z_i = w_0 + ϖ U'`, and Hensel's lemma for `G(z; Y)` near `θ_0`, where `G(z with z_i ↦ w_0; θ_0) = 0`, puts the étale generator `θ` in `l'(U')^h`; the ring of the chart is the local ring of `k[z, θ]`. -/
theorem IsRegularLocalChart.adjoinOne_le_henselizationIn_exchangedFieldIn
    (hC : IsRegularLocalChart L C) {θ : HahnSeries ℝ κ} (hθ : θ ∈ C.ring)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    {G : MvPolynomial (Option C.Idx) k} {g : Polynomial (MvPolynomial C.Idx k)}
    (hGg : G = polyOption g) (hgm : (g.map (aeval C.coord).toRingHom).Monic)
    (hG : aeval (etalePoint C θ) G = 0)
    (hGY : absVal (aeval (etalePoint C θ) (pderiv none G)) = 1) [DecidableEq C.Idx]
    (h0 : aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0)
    (hw : absVal (w₀ - C.coord i) < 1) (hθθ : absVal (θ₀ - θ) < 1)
    (hϖ : ϖ ∈ exchangedFieldIn C T i w₀ θ₀) (hϖ0 : ϖ ≠ 0) :
    adjoinOne L T ≤
      henselizationIn (adjoinOne (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ)) := by
  set l' := exchangedFieldIn C T i w₀ θ₀ with hl'
  set N := adjoinOne l' ((C.coord i - w₀) / ϖ) with hN
  have hl'N := le_adjoinOne l' ((C.coord i - w₀) / ϖ)
  have hNH := le_henselizationIn N
  have hcoordN : ∀ j, C.coord j ∈ N := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [show C.coord j = ϖ * ((C.coord j - w₀) / ϖ) + w₀ by
        rw [mul_div_cancel₀ _ hϖ0, sub_add_cancel]]
      exact add_mem (mul_mem (hl'N hϖ) mem_adjoinOne_self) (hl'N left_mem_exchangedFieldIn)
    · exact hl'N (insideExchangedField_le_exchangedFieldIn (coord_mem_insideExchangedField hj))
  have hTN : T ∈ N :=
    hl'N (insideExchangedField_le_exchangedFieldIn (mem_insideExchangedField_self i))
  -- the polynomial `G(z; Y)` over `k[z]`
  have hpoly : ∀ p : MvPolynomial C.Idx k,
      aeval C.coord p ∈ Algebra.adjoin k (Set.range C.coord) := fun p => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact AlgHom.mem_range_self _ p
  set Gz := g.map (aeval C.coord).toRingHom with hGz_def
  have hSN : Algebra.adjoin k (Set.range C.coord) ≤ N.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 hcoordN)
  have hGz : ∀ y, Gz.eval y = aeval (etalePoint C y) G := fun y => by
    rw [hGg, aeval_polyOption]
    rfl
  have hGz' : ∀ y, Gz.derivative.eval y = aeval (etalePoint C y) (pderiv none G) := fun y => by
    rw [hGg, pderiv_none_polyOption, aeval_polyOption, hGz_def, Polynomial.derivative_map]
    rfl
  have hG1 : ∀ n, absVal (Gz.coeff n) ≤ 1 := fun n => by
    rw [Polynomial.coeff_map]
    exact hC.model.absVal_le_one (IsRegularLocalChart.adjoin_coord_le hC (hpoly _))
  have hGN : ∀ n, Gz.coeff n ∈ henselizationIn N := fun n => by
    rw [Polynomial.coeff_map]
    exact hNH (hSN (hpoly _))
  -- the estimates at `θ_0`
  have hθ1 : absVal θ ≤ 1 := hC.model.absVal_le_one hθ
  have hθ₀1 : absVal θ₀ ≤ 1 := by
    rw [show θ₀ = (θ₀ - θ) + θ by ring]
    exact absVal.map_add_le hθθ.le hθ1
  have hx : ∀ o, absVal (etalePoint C θ o) ≤ 1 := fun o => hC.model.absVal_le_one (by
    rcases o with _ | j
    exacts [hθ, IsRegularLocalChart.coord_mem hC j])
  have hx₀ : ∀ o, absVal (etalePoint C θ₀ o) ≤ 1 := fun o => by
    rcases o with _ | j
    exacts [hθ₀1, hx (some j)]
  have hw1 : absVal w₀ ≤ 1 := by
    rw [show w₀ = (w₀ - C.coord i) + C.coord i by ring]
    exact absVal.map_add_le hw.le (hx (some i))
  have hxe : ∀ o, absVal (exchangePt i (etalePoint C θ) ![w₀, θ₀] o) ≤ 1 := fun o => by
    rcases o with _ | j
    · exact hθ₀1
    · by_cases hj : j = i
      · simpa [exchangePt, hj] using hw1
      · simpa [exchangePt, hj] using hx (some j)
  have hGθ₀ : absVal (Gz.eval θ₀) < 1 := by
    have h := absVal_aeval_sub_aeval_lt_one hx₀ hxe (fun o => by
      rcases o with _ | j
      · simp [exchangePt, etalePoint]
      · by_cases hj : j = i
        · subst hj
          simpa [exchangePt, etalePoint, Valuation.map_sub_swap] using hw
        · simp [exchangePt, etalePoint, hj]) G
    rwa [h0, sub_zero, ← hGz] at h
  have hGθ₀' : absVal (Gz.derivative.eval θ₀) = 1 := by
    rw [hGz']
    refine absVal_eq_one_of_absVal_sub_lt_one ?_ hGY
    exact absVal_aeval_sub_aeval_lt_one hx₀ hx (fun o => by
      rcases o with _ | j
      · simpa [etalePoint] using hθθ
      · simp [etalePoint]) _
  -- Hensel's lemma over `l'(U')`
  obtain ⟨θ', hθ'N, hGθ', hθ'θ₀⟩ := exists_root_henselizationIn N hgm hGN hG1
    (hNH (hl'N right_mem_exchangedFieldIn)) hθ₀1 hGθ₀ hGθ₀'
  have hθ'θ : θ' = θ := eq_of_eval_eq_zero_of_absVal_sub_lt_one hG1 hθ1
    (by rw [hGz]; exact hG) (by rw [hGz']; exact hGY) hGθ'
    (by
      rw [show θ' - θ = (θ' - θ₀) + (θ₀ - θ) by ring]
      exact absVal.map_add_lt hθ'θ₀ hθθ)
  rw [hθ'θ] at hθ'N
  have hB : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ (henselizationIn N).toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθ'N, by
      rintro _ ⟨j, rfl⟩
      exact hNH (hcoordN j)⟩)
  have hmodel : ∀ y ∈ C.model, y ∈ henselizationIn N := fun y hy => by
    have hy' : y ∈ C.ring := mem_localRing_of_mem hy
    rw [hring] at hy'
    obtain ⟨a, ha, s, hs, -, rfl⟩ := hy'
    exact div_mem (hB ha) (hB hs)
  have hLN : L ≤ henselizationIn N := fun x hx => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hC.model.2.2.1 x hx
    exact div_mem (hmodel a ha) (hmodel b hb)
  exact adjoinOne_le hLN (hNH hTN)

/-- **The henselizations agree**: `L(T)^h = l'(U')^h`. -/
theorem IsRegularLocalChart.henselizationIn_adjoinOne_exchangedFieldIn [DecidableEq C.Idx]
    (hC : IsRegularLocalChart L C) {θ : HahnSeries ℝ κ} (hθ : θ ∈ C.ring)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    {G : MvPolynomial (Option C.Idx) k} {g : Polynomial (MvPolynomial C.Idx k)}
    (hGg : G = polyOption g) (hgm : (g.map (aeval C.coord).toRingHom).Monic)
    (hG : aeval (etalePoint C θ) G = 0)
    (hGY : absVal (aeval (etalePoint C θ) (pderiv none G)) = 1)
    (h0 : aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0)
    (hw : absVal (w₀ - C.coord i) < 1) (hθθ : absVal (θ₀ - θ) < 1)
    (hle : exchangedFieldIn C T i w₀ θ₀ ≤ henselizationIn (adjoinOne L T))
    (hϖ : ϖ ∈ exchangedFieldIn C T i w₀ θ₀) (hϖ0 : ϖ ≠ 0) :
    henselizationIn (adjoinOne L T) =
      henselizationIn (adjoinOne (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ)) :=
  le_antisymm
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn _)
      (IsRegularLocalChart.adjoinOne_le_henselizationIn_exchangedFieldIn hC hθ hring hGg hgm hG hGY h0 hw hθθ hϖ
        hϖ0))
    (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn _)
      (adjoinOne_exchangedFieldIn_le hC hle hϖ))

end Henselization

section State

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  {T w₀ θ₀ ϖ : HahnSeries ℝ κ} {i : C.Idx}

/-- **The rational rank**: `rr(l') = rr(L)`. Above, `l' ⊆ L(T)^h` and `rr(L(T)) = rr(L)`; below, the orders of the monomial coordinates, with `w_0` in place of `z_i`, are independent. -/
theorem IsMonomialChart.ratRank_exchangedFieldIn (hC : IsMonomialChart L C)
    (hrr : ratRank (adjoinOne L T) = ratRank L)
    (hle : exchangedFieldIn C T i w₀ θ₀ ≤ henselizationIn (adjoinOne L T))
    (hwz : absVal (w₀ - C.coord i) < absVal (C.normalizer i)) :
    ratRank (exchangedFieldIn C T i w₀ θ₀) = ratRank L := by
  refine le_antisymm ?_ ?_
  · calc ratRank (exchangedFieldIn C T i w₀ θ₀) ≤ ratRank (henselizationIn (adjoinOne L T)) :=
          ratRank_mono hle
      _ = ratRank L := by rw [ratRank_henselizationIn, hrr]
  · rw [← hC.r_eq]
    choose e hel he0 heo using
      IsRegularLocalChart.exists_mem_exchangedFieldIn_order_eq hC.toIsRegularLocalChart (T := T) (θ₀ := θ₀) hwz
    have hv : LinearIndependent ℚ fun j => (e j).order := by
      rw [show (fun j => (e j).order) = fun j => (C.z j).order from funext heo]
      exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 hC.order_linearIndependent
    have hspan : Submodule.span ℚ (Set.range fun j => (e j).order) ≤
        Submodule.span ℚ {x : ℝ | ∃ f ∈ exchangedFieldIn C T i w₀ θ₀, f ≠ 0 ∧ f.order = x} :=
      Submodule.span_mono (by
        rintro _ ⟨j, rfl⟩
        exact ⟨e j, hel j, he0 j, rfl⟩)
    have hrank := Submodule.rank_mono hspan
    rw [rank_span hv, Cardinal.mk_range_eq _ hv.injective, Cardinal.mk_fin] at hrank
    exact hrank

/-- **The residue transcendence degree**: `s(l') = s(L)`. Above, `l' ⊆ L(T)^h` and
`s(L(T)) = s(L)`; below, the residues of the residue coordinates, with `w_0` in place of `z_i`, are algebraically independent. -/
theorem IsMonomialChart.residueTrdeg_exchangedFieldIn (hC : IsMonomialChart L C)
    (hrt : Charts.residueTrdeg (adjoinOne L T) = Charts.residueTrdeg L)
    (hle : exchangedFieldIn C T i w₀ θ₀ ≤ henselizationIn (adjoinOne L T))
    (hwz : absVal (w₀ - C.coord i) < absVal (C.normalizer i)) :
    Charts.residueTrdeg (exchangedFieldIn C T i w₀ θ₀) = Charts.residueTrdeg L := by
  set l' := exchangedFieldIn C T i w₀ θ₀ with hl'
  refine le_antisymm ?_ ?_
  · calc Charts.residueTrdeg l' ≤ Charts.residueTrdeg (henselizationIn (adjoinOne L T)) :=
          residueTrdeg_mono hle
      _ = Charts.residueTrdeg L := by rw [residueTrdeg_henselizationIn, hrt]
  · rw [← hC.s_eq]
    choose e hel he1 her using
      IsRegularLocalChart.exists_mem_exchangedFieldIn_residue_eq hC.toIsRegularLocalChart (T := T) (θ₀ := θ₀) hwz
    have hind : AlgebraicIndependent k fun j => residue (e j) := by
      rw [show (fun j => residue (e j)) = fun j => residue (C.w j) from funext her]
      exact hC.residue_algebraicIndependent
    have hW : AlgebraicIndependent k fun j =>
        (⟨residue (e j), IntermediateField.subset_adjoin k _ ⟨e j, ⟨hel j, he1 j⟩, rfl⟩⟩ :
          IntermediateField.adjoin k (residueSet l')) :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin k (residueSet l')).val hind
    have h : (C.s : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (residueSet l')) := by
      simpa using hW.lift_cardinalMk_le_trdeg
    exact h

/-- **The exchanged field is a function field in `Ω`**: it is generated by finitely many elements, and the first monomial coordinate, or `w_0` in its place, has a non-zero order. -/
theorem IsMonomialChart.isFunctionFieldIn_exchangedFieldIn (hC : IsMonomialChart L C)
    (hl : IsFunctionFieldIn L) (hwz : absVal (w₀ - C.coord i) < absVal (C.normalizer i)) :
    IsFunctionFieldIn (exchangedFieldIn C T i w₀ θ₀) := by
  have hr : 0 < C.r := by
    obtain ⟨f, hf, h0, h1⟩ := hl.2
    have hf0 : f ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have hord : f.order ≠ 0 := fun h => h1 (by rw [absVal_of_ne_zero hf0, h]; simp)
    have hpos : 0 < ratRank L := by
      rw [ratRank, rank_pos_iff_exists_ne_zero]
      exact ⟨⟨_, Submodule.subset_span ⟨f, hf, hf0, rfl⟩⟩,
        fun h => hord (congrArg Subtype.val h)⟩
    rw [← hC.r_eq] at hpos
    exact_mod_cast hpos
  obtain ⟨f, hf, hf0, hfo⟩ :=
    IsRegularLocalChart.exists_mem_exchangedFieldIn_order_eq hC.toIsRegularLocalChart (T := T) (θ₀ := θ₀) hwz ⟨0, hr⟩
  have hord := hC.order_linearIndependent.ne_zero ⟨0, hr⟩
  refine ⟨?_, f, hf, (Valuation.ne_zero_iff _).2 hf0, fun h => hord ?_⟩
  · rw [exchangedFieldIn_eq]
    exact IntermediateField.fg_adjoin_of_finite
      (Set.Finite.insert w₀ (Set.Finite.insert θ₀ (Set.Finite.insert T
        ((Set.toFinite _).image C.coord))))
  · rwa [absVal_of_ne_zero hf0, Real.toNNReal_eq_one, Real.exp_eq_one_iff, neg_eq_zero, hfo] at h

/-- **The new state**: `(l', U')` is a state with `|U'| < 1`, for `U' = (z_i - w_0)/ϖ` with `ϖ ∈ l'` and `|z_i - w_0| < |ϖ|`. -/
theorem IsMonomialChart.isState_exchangedFieldIn (hC : IsMonomialChart L C)
    (hLf : IsFunctionFieldIn L) (hLT : Transcendental L T)
    (hrr : ratRank (adjoinOne L T) = ratRank L)
    (hrt : Charts.residueTrdeg (adjoinOne L T) = Charts.residueTrdeg L)
    (h0 : IsIntegral (insideExchangedField C T i) w₀)
    (h1 : IsIntegral (insideExchangedField C T i) θ₀)
    (hle : exchangedFieldIn C T i w₀ θ₀ ≤ henselizationIn (adjoinOne L T))
    (hwz : absVal (w₀ - C.coord i) < absVal (C.normalizer i))
    (hϖ : ϖ ∈ exchangedFieldIn C T i w₀ θ₀) (hϖU : absVal (C.coord i - w₀) < absVal ϖ) :
    IsState (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ) ∧
      absVal ((C.coord i - w₀) / ϖ) < 1 := by
  have hϖpos : 0 < absVal ϖ := zero_le.trans_lt hϖU
  have hϖ0 : ϖ ≠ 0 := (Valuation.pos_iff _).1 hϖpos
  have hU1 : absVal ((C.coord i - w₀) / ϖ) < 1 := by
    rw [map_div₀, div_lt_one hϖpos]
    exact hϖU
  have hN := adjoinOne_exchangedFieldIn_le hC.toIsRegularLocalChart hle hϖ
  have hrr' := IsMonomialChart.ratRank_exchangedFieldIn hC hrr hle hwz
  have hrt' := IsMonomialChart.residueTrdeg_exchangedFieldIn hC hrt hle hwz
  refine ⟨⟨IsMonomialChart.isFunctionFieldIn_exchangedFieldIn hC hLf hwz,
    transcendental_exchangedFieldIn hC.toIsRegularLocalChart hLT h0 h1 hϖ hϖ0,
    le_antisymm ?_ (ratRank_mono (le_adjoinOne _ _)),
    le_antisymm ?_ (residueTrdeg_mono (le_adjoinOne _ _)), Or.inl hU1⟩, hU1⟩
  · calc _ ≤ ratRank (henselizationIn (adjoinOne L T)) := ratRank_mono hN
      _ = _ := by rw [ratRank_henselizationIn, hrr, hrr']
  · calc _ ≤ Charts.residueTrdeg (henselizationIn (adjoinOne L T)) := residueTrdeg_mono hN
      _ = _ := by rw [residueTrdeg_henselizationIn, hrt, hrt']

end State

section Claim

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  [IsAlgClosed (HahnSeries ℝ κ)] {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  {T : HahnSeries ℝ κ}

/-- **The fifth claim after Statement 16.6.4, without the truncation** (the exchanged field and the new state). Let `C` be a monomial chart of `L`, `L` a function field in `Ω` and `T` transcendental over `L` with `|T| ≤ 1` and with `L(T)` of the rational rank and residue transcendence degree of `L`, `a ∈ R`, `i` an index with `|d_i(a)| ≥ ω` and `σ = |T^q - a| < ω^2`. Take the exchange point `(w_0, θ_0)` and its primitive element `c' = q_0(w_0, θ_0)` over `F = k(z_j : j ≠ i)(T)` of `IsRegularLocalChart.exists_exchangeField`, and let `l' = F(w_0, θ_0)`. Then `c' ∈ l'`, `l' ⊆ L(T)^h`, `l'` is a function field in `Ω` with the transcendence degree, the rational rank and the residue transcendence degree of `L`, and for every `ϖ ∈ l'` with `|z_i - w_0| < |ϖ|` the pair `(l', U')`, `U' = (z_i - w_0)/ϖ`, is a state with `|U'| < 1`, and `L(T)^h = L(T)(c')^h = l'(U')^h`. -/
theorem IsMonomialChart.exists_exchangedState [DecidableEq C.Idx] (hC : IsMonomialChart L C)
    (hLf : IsFunctionFieldIn L) (hLT : Transcendental L T)
    (hrr : ratRank (adjoinOne L T) = ratRank L)
    (hrt : Charts.residueTrdeg (adjoinOne L T) = Charts.residueTrdeg L) {a : L} (ha : (a : HahnSeries ℝ κ) ∈ C.ring) (i : C.Idx) {ω : ℝ≥0}
    (hω : ω ≤ absVal (IsRegularLocalChart.logDual hC.toIsRegularLocalChart i a :
      HahnSeries ℝ κ))
    (hT : absVal T ≤ 1) (q : ℕ) (hσ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ω ^ 2) :
    ∃ θ ∈ C.ring, ∃ G P Q : MvPolynomial (Option C.Idx) k,
      aeval (etalePoint C θ) G = 0 ∧ absVal (aeval (etalePoint C θ) (pderiv none G)) = 1 ∧
      absVal (aeval (etalePoint C θ) Q) = 1 ∧
      aeval (etalePoint C θ) P = a * aeval (etalePoint C θ) Q ∧
      (∀ f : MvPolynomial (Option C.Idx) k, aeval (etalePoint C θ) f ∈ C.ring) ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      (∃ g : Polynomial (MvPolynomial C.Idx k), G = polyOption g ∧
        (g.map (aeval C.coord).toRingHom).Monic) ∧
      ∃ w₀ θ₀ : HahnSeries ℝ κ,
        aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0 ∧
        aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
          T ^ q * aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q ∧
        absVal (aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q) = 1 ∧
        ω * vecAbs (![w₀, θ₀] - ![C.coord i, θ]) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ)) ∧
        absVal (w₀ - C.coord i) < ω ∧ absVal (θ₀ - θ) < ω ∧
        IsSeparable (insideExchangedField C T i) w₀ ∧
        IsSeparable (insideExchangedField C T i) θ₀ ∧
        ∃ q₀ : MvPolynomial (Fin 2) k,
          IntermediateField.adjoin (insideExchangedField C T i) {aeval ![w₀, θ₀] q₀} =
            IntermediateField.adjoin (insideExchangedField C T i) {w₀, θ₀} ∧
          aeval ![w₀, θ₀] q₀ ∈ exchangedFieldIn C T i w₀ θ₀ ∧
          exchangedFieldIn C T i w₀ θ₀ ≤ henselizationIn (adjoinOne L T) ∧
          IsFunctionFieldIn (exchangedFieldIn C T i w₀ θ₀) ∧
          Algebra.trdeg k (exchangedFieldIn C T i w₀ θ₀) = Algebra.trdeg k L ∧
          ratRank (exchangedFieldIn C T i w₀ θ₀) = ratRank L ∧
          Charts.residueTrdeg (exchangedFieldIn C T i w₀ θ₀) = Charts.residueTrdeg L ∧
          ∀ ϖ ∈ exchangedFieldIn C T i w₀ θ₀, absVal (C.coord i - w₀) < absVal ϖ →
            IsState (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ) ∧
            absVal ((C.coord i - w₀) / ϖ) < 1 ∧
            henselizationIn (adjoinOne L T) = henselizationIn
              (adjoinOne (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ)) ∧
            henselizationIn (adjoinOne (adjoinOne L T) (aeval ![w₀, θ₀] q₀)) = henselizationIn
              (adjoinOne (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ)) := by
  have hR := hC.toIsRegularLocalChart
  obtain ⟨θ, hθ, G, P, Q, hG, hGY, hQ, hPQ, hmem, hring, ⟨g, hGg, hgm⟩, w₀, θ₀, h0, h1, hQ1, hb,
    hw, hθw, -, -, hs0, hs1, q₀, hq₀, -, -, -⟩ := IsRegularLocalChart.exists_exchangeField hR ha i hω hT q hσ
  have hω1 : ω ≤ 1 := hω.trans ((IsRegularLocalChart.absVal_logDual_le_partialCoord hR i a).trans
    (hR.model.absVal_le_one (IsRegularLocalChart.partialCoord_mem hR i ha)))
  have hwz : absVal (w₀ - C.coord i) < absVal (C.normalizer i) :=
    hw.trans_le (hω.trans (IsRegularLocalChart.absVal_logDual_le_normalizer hR i ha))
  have hle := IsRegularLocalChart.exchangedFieldIn_le_henselizationIn hR ha hω hT hσ hθ hG hGY hQ
    hPQ hmem h0 h1 hb
  have hc' : aeval ![w₀, θ₀] q₀ ∈ exchangedFieldIn C T i w₀ θ₀ := by
    have h : aeval ![w₀, θ₀] q₀ ∈
        IntermediateField.adjoin (insideExchangedField C T i) {aeval ![w₀, θ₀] q₀} :=
      IntermediateField.mem_adjoin_simple_self _ _
    rw [hq₀] at h
    exact h
  refine ⟨θ, hθ, G, P, Q, hG, hGY, hQ, hPQ, hmem, hring, ⟨g, hGg, hgm⟩, w₀, θ₀, h0, h1, hQ1, hb,
    hw, hθw, hs0, hs1, q₀, hq₀, hc', hle,
    IsMonomialChart.isFunctionFieldIn_exchangedFieldIn hC hLf hwz,
    trdeg_exchangedFieldIn hR hLT hs0.isIntegral hs1.isIntegral,
    IsMonomialChart.ratRank_exchangedFieldIn hC hrr hle hwz,
    IsMonomialChart.residueTrdeg_exchangedFieldIn hC hrt hle hwz,
    fun ϖ hϖ hϖU => ?_⟩
  have hϖ0 : ϖ ≠ 0 := (Valuation.pos_iff _).1 (zero_le.trans_lt hϖU)
  obtain ⟨hst, hU1⟩ :=
    IsMonomialChart.isState_exchangedFieldIn hC hLf hLT hrr hrt hs0.isIntegral hs1.isIntegral hle hwz
      hϖ hϖU
  have hh := IsRegularLocalChart.henselizationIn_adjoinOne_exchangedFieldIn hR hθ hring hGg hgm hG hGY h0
    (hw.trans_le hω1) (hθw.trans_le hω1) hle hϖ hϖ0
  refine ⟨hst, hU1, hh, ?_⟩
  rw [← hh]
  refine le_antisymm (henselizationIn_le (adjoinOne_le (le_henselizationIn _) (hle hc')))
    (henselizationIn_le ((le_adjoinOne _ _).trans (le_henselizationIn _)))

end Claim

end Singularity.Monomialization
