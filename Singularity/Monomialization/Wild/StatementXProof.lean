/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.ChartUpDownIn
import Singularity.Monomialization.Wild.DualDerivation
import Singularity.Monomialization.Wild.ExchangedState
import Singularity.Monomialization.Wild.InsideCentre
import Singularity.Monomialization.Wild.InsideExchange
import Singularity.Monomialization.Wild.InsideLiftedCoord
import Singularity.Monomialization.Wild.InsideRemainder
import Singularity.Monomialization.Wild.PacketCount
import Singularity.Monomialization.Wild.StatementXNormalized

/-!
# The proof of Statement X

Item W12-in of Statement M: the inside step `NormalizedInsideStep` below the normalization
`T = (U - c)/b`, and with it Statement X (Statement 16.6.4 of Volume 10 of the handbook) over a
perfect field.

## Main results

* `exists_finset_packetPoly_coeff`: the non-zero coefficients `n_{k,i}` of the packets of `ψ`
  form a finite subset of `F^×`.
* `exists_le_absVal_logDual`: if `|a - g^p| ≥ ω` for every `g ∈ F`, some log-dual derivation of
  a regular local chart has `|d_i(a)| ≥ ω`.
* `normalizedInsideStep_of_inside`: **the inside step**, `NormalizedInsideStep k κ p d`.
* `statementX_of_perfect`: **Statement X** over a perfect field of characteristic `p`.

## Proof of the inside step

Let `q = p^j` and `σ = |T^q - a'|`, positive since `T` is transcendental over `F`. Local
monomialization of `F` gives a monomial chart `S` of `F` with monomial denominators over `A`, in
which every element of `Ψ` and every non-zero coefficient of the packets of `ψ` is an adapted
monomial. By the `p`-th power criterion through log-dual derivations
(`pPowerDistance_le_sup_logDual`), `ω ≤ |d_i(a')|` for some direction `i`. The exchange in
direction `i` (`IsMonomialChart.exists_exchangedState`) gives the étale generator `θ`, the
exchange point `(w_0, θ_0)` and the exchanged field `l'`; the remainder (`exists_isInsideRemainder`)
gives the scale `ϖ` with `|ϖ| |z_i - w_0| = σ`, the new variable `U' = (z_i - w_0)/ϖ`, the
truncation `ψ'` with `pot(l', U', ψ') ≤ m` for the packet degree `m`, and the remainders. The
state `(l', U')` comes from the exchange with this `ϖ`, and the root count from the packet count
(`card_roots_filter_pow_le`): `p pot ≤ q m`.

The data at `(l', U', ψ')` are `h' = Y`, the normalization `A''` in `l'` of
`A_0 = k[T, w_0, θ_0, ϖ, z_j : j ≠ i]` and `Ψ' = {-ϖ^2} ∪ P`, with `P` from the lifted
coordinates and the generators of the centre of `A''`. A resolving chart for them gives the
descent datum (`isInsideDescentDatum_of_exchange`) and then the chart for `(F, T, ψ; A, Ψ)`
(`exists_resolvingChart_of_exchanged`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The non-zero coefficients of the packets `packetPoly a q n ψ` of `ψ`, over all `n`, lie in a
finite subset of `F^×`. -/
theorem exists_finset_packetPoly_coeff {F : IntermediateField k (HahnSeries ℝ κ)} (a : F)
    {q : ℕ} (hq : 0 < q) (ψ : Polynomial F) :
    ∃ Φ : Finset (HahnSeries ℝ κ), (∀ f ∈ Φ, f ∈ F ∧ f ≠ 0) ∧
      ∀ n l, (packetPoly a q n ψ).coeff l ≠ 0 →
        ((packetPoly a q n ψ).coeff l : HahnSeries ℝ κ) ∈ Φ := by
  classical
  refine ⟨(Finset.range (ψ.natDegree + 1)).biUnion fun n => (packetPoly a q n ψ).support.image
    fun l => ((packetPoly a q n ψ).coeff l : HahnSeries ℝ κ), fun f hf => ?_, fun n l hl => ?_⟩
  · obtain ⟨n, -, hf⟩ := Finset.mem_biUnion.1 hf
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hf
    exact ⟨SetLike.coe_mem _, fun h0 => mem_support_iff.1 hl (Subtype.ext h0)⟩
  · have hn : n < ψ.natDegree + 1 := by
      by_contra hn
      apply hl
      rw [packetPoly, qAdicCoeff_eq_zero hq ψ (by omega)]
      simp [powCoeffs]
    exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 hn,
      Finset.mem_image.2 ⟨l, mem_support_iff.2 hl, rfl⟩⟩

/-- If `a ∈ F` is at distance at least `ω > 0` from the `p`-th powers of `F`, some log-dual
derivation `d_i` of a regular local chart of `F` has `|d_i(a)| ≥ ω`
(`pPowerDistance_le_sup_logDual`). -/
theorem exists_le_absVal_logDual [IsAlgClosed (HahnSeries ℝ κ)] {p : ℕ} [Fact p.Prime]
    [PerfectField k] [CharP k p] {F : IntermediateField k (HahnSeries ℝ κ)} {S : Chart k κ}
    [DecidableEq S.Idx] (hS : IsRegularLocalChart F S) (a : F) {ω : ℝ≥0} (hω0 : 0 < ω)
    (hgap : ∀ g : F, ω ≤ absVal ((a : HahnSeries ℝ κ) - (g : HahnSeries ℝ κ) ^ p)) :
    ∃ i, ω ≤ absVal (IsRegularLocalChart.logDual hS i a : HahnSeries ℝ κ) := by
  classical
  have h1 : ω ≤ pPowerDistance F p a := by
    unfold pPowerDistance
    exact le_ciInf fun g => by
      have h := hgap g
      push_cast
      exact h
  obtain ⟨i, -, hi⟩ := (Finset.le_sup_iff (bot_le.trans_lt hω0)).1
    (h1.trans (pPowerDistance_le_sup_logDual hS a))
  exact ⟨i, by convert hi⟩

set_option maxHeartbeats 1000000 in
/-- **The inside step** (item W12-in of Statement M, the proof of Statement 16.6.4 below the
normalization): `NormalizedInsideStep k κ p d` holds for `Ω` algebraically closed and `k` perfect
of characteristic `p`. -/
theorem normalizedInsideStep_of_inside [IsAlgClosed (HahnSeries ℝ κ)] {p : ℕ} [Fact p.Prime]
    [PerfectField k] [CharP k p] {d : ℕ} : NormalizedInsideStep k κ p d := by
  classical
  intro F T hFf hdF hLM hTF hrr hrt hT1 a' j ω hj ha'F ha'1 hω0 hω1 hσω hgap hsep ψ hψ A hA
    ha'A hψA Ψ hΨ
  obtain ⟨aF, rfl⟩ : ∃ aF : F, (aF : HahnSeries ℝ κ) = a' := ⟨⟨a', ha'F⟩, rfl⟩
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  -- Step 1: `σ = |T^q - a'| > 0`.
  have hσ0 : 0 < absVal (T ^ p ^ j - (aF : HahnSeries ℝ κ)) := by
    refine (Valuation.pos_iff _).2 fun h0 => hTF ⟨X ^ p ^ j - C aF, X_pow_sub_C_ne_zero hq _, ?_⟩
    simpa [IntermediateField.algebraMap_apply] using h0
  -- Step 2: the monomial chart `S` of `F`.
  obtain ⟨Φ, hΦ, hΦmem⟩ := exists_finset_packetPoly_coeff aF hq ψ
  obtain ⟨S, hS, hSA, hSΨ⟩ := hLM F hFf hdF A hA (Ψ ∪ Φ) fun f hf =>
    (Finset.mem_union.1 hf).elim (hΨ f) (hΦ f)
  have hR := hS.toIsRegularLocalChart
  have haR : (aF : HahnSeries ℝ κ) ∈ S.ring := hSA.1 ha'A
  have hψR : ∀ n, ((ψ.coeff n : F) : HahnSeries ℝ κ) ∈ S.ring := fun n => hSA.1 (hψA n)
  have hmono : ∀ n l, (packetPoly aF (p ^ j) n ψ).coeff l ≠ 0 →
      Charts.IsMonomial S ((packetPoly aF (p ^ j) n ψ).coeff l : HahnSeries ℝ κ) := fun n l hl =>
    (hSΨ _ (Finset.mem_union_right _ (hΦmem n l hl))).1
  have hSΨ' : ∀ f ∈ Ψ, Charts.IsMonomial S f := fun f hf => (hSΨ f (Finset.mem_union_left _ hf)).1
  have hz1 : ∀ j', absVal (S.coord j') ≤ 1 := fun j' =>
    hR.model.absVal_le_one (IsRegularLocalChart.coord_mem hR j')
  -- Step 3: the direction `i` of the exchange.
  obtain ⟨i, hω⟩ := exists_le_absVal_logDual (p := p) hR aF hω0 fun g => hgap g g.2
  -- Step 4: the exchange point and the exchanged field.
  obtain ⟨θ, hθ, G, Pe, Qe, hG, hGY, hQ, hPQ, hmem, hring, hg, w₀, θ₀, h0, h1, hQ1, hb, hw, hθw,
    hs0, hs1, q₀, -, -, -, -, hl'd, -, -, hstate⟩ :=
    IsMonomialChart.exists_exchangedState hS hFf hTF hrr hrt haR i hω hT1.le (p ^ j) hσω
  have hwz : absVal (w₀ - S.coord i) < absVal (S.normalizer i) :=
    hw.trans_le (hω.trans (IsRegularLocalChart.absVal_logDual_le_normalizer hR i haR))
  have hθ₀ : absVal (θ₀ - θ) < 1 := hθw.trans_le hω1
  -- Step 5: the remainder.
  have hb' : ω * absVal (S.coord i - w₀) ≤ absVal (T ^ p ^ j - (aF : HahnSeries ℝ κ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) hb
    rw [Valuation.map_sub_swap]
    exact (absVal_le_vecAbs _ 0).trans_eq' (by simp)
  have hx : Transcendental (exchangedFieldIn S T i w₀ θ₀) (S.coord i - w₀) := by
    have h := transcendental_exchangedFieldIn hR hTF hs0.isIntegral hs1.isIntegral
      (one_mem (exchangedFieldIn S T i w₀ θ₀)) one_ne_zero
    rwa [div_one] at h
  obtain ⟨ϖ, hϖR, -, hxϖ, hJq, ψ', N, s, s₁, hψ'0, -, hψT, -, hNψ', -, hpot, hremA⟩ :=
    exists_isInsideRemainder (p := p) (j := j) hR hTF haR hω hT1.le hring hG hGY hg hPQ h0 h1
      hQ1 hθ₀ hσω hσ0 hb' hx hsep hψ hψR hmono
  -- Step 6: the new state `(l', U')`, with `l' = exchangedFieldIn S T i w₀ θ₀`.
  have hTl : T ∈ exchangedFieldIn S T i w₀ θ₀ :=
    insideExchangedField_le_exchangedFieldIn (mem_insideExchangedField_self i)
  have hwl : w₀ ∈ exchangedFieldIn S T i w₀ θ₀ := left_mem_exchangedFieldIn
  have hθl : θ₀ ∈ exchangedFieldIn S T i w₀ θ₀ := right_mem_exchangedFieldIn
  have hzl : ∀ j', j' ≠ i → S.coord j' ∈ exchangedFieldIn S T i w₀ θ₀ := fun j' hj' =>
    insideExchangedField_le_exchangedFieldIn (coord_mem_insideExchangedField hj')
  have hϖl : ϖ ∈ exchangedFieldIn S T i w₀ θ₀ := by
    refine localRing_subset_intermediateField (adjoin_subset_intermediateField ?_) hϖR
    rintro x ((rfl | rfl | rfl) | ⟨j', hj', rfl⟩)
    · exact hTl
    · exact hwl
    · exact hθl
    · exact hzl j' hj'
  have hϖ0 : ϖ ≠ 0 := (Valuation.pos_iff _).1 (zero_le.trans_lt hxϖ)
  obtain ⟨hst, hU1, -, -⟩ := hstate ϖ hϖl hxϖ
  have hU'l := transcendental_exchangedFieldIn hR hTF hs0.isIntegral hs1.isIntegral hϖl hϖ0
  set U' := (S.coord i - w₀) / ϖ with hU'def
  have hzi : S.coord i = w₀ + ϖ * U' := by rw [hU'def, mul_div_cancel₀ _ hϖ0, add_sub_cancel]
  -- the absolute values of the generators of `A_0`
  have hw1 : absVal w₀ ≤ 1 := by
    have h := Valuation.map_add_le absVal (hw.le.trans hω1) (hz1 i)
    rwa [sub_add_cancel] at h
  have hθ1 : absVal θ₀ ≤ 1 := by
    have h := Valuation.map_add_le absVal (hθw.le.trans hω1) (hR.model.absVal_le_one hθ)
    rwa [sub_add_cancel] at h
  have hϖ1 : absVal ϖ ≤ 1 := by
    refine absVal_le_one_of_mem_localRing (fun y hy => absVal_le_one_of_mem_adjoin ?_ hy) hϖR
    rintro x ((rfl | rfl | rfl) | ⟨j', -, rfl⟩)
    · exact hT1.le
    · exact hw1
    · exact hθ1
    · exact hz1 j'
  -- Step 7: the affine model `A_0 = k[T, w_0, θ_0, ϖ, z_j : j ≠ i]` and its normalization.
  set s0 : Set (HahnSeries ℝ κ) :=
    insert T (insert w₀ (insert θ₀ (insert ϖ (S.coord '' {j' | j' ≠ i})))) with hs0def
  set A0 := Algebra.adjoin k s0 with hA0def
  have hs0l : s0 ⊆ exchangedFieldIn S T i w₀ θ₀ := by
    rintro x (rfl | rfl | rfl | rfl | ⟨j', hj', rfl⟩)
    · exact hTl
    · exact hwl
    · exact hθl
    · exact hϖl
    · exact hzl j' hj'
  have hs01 : ∀ x ∈ s0, absVal x ≤ 1 := by
    rintro x (rfl | rfl | rfl | rfl | ⟨j', -, rfl⟩)
    · exact hT1.le
    · exact hw1
    · exact hθ1
    · exact hϖ1
    · exact hz1 j'
  have hA0 : IsAffineModelIn (exchangedFieldIn S T i w₀ θ₀) A0 := by
    refine ⟨Subalgebra.fg_def.2 ⟨s0, Set.toFinite _, rfl⟩, adjoin_subset_intermediateField hs0l,
      fun f hf => ?_, fun x hx => absVal_le_one_of_mem_adjoin hs01 hx⟩
    rw [exchangedFieldIn_eq] at hf
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_of_mem_adjoin hf
    have hsub : insert w₀ (insert θ₀ (insert T (S.coord '' {i}ᶜ))) ⊆ s0 := by
      rintro x (rfl | rfl | rfl | ⟨j', hj', rfl⟩)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ ⟨j', hj', rfl⟩)))
    exact ⟨a, Algebra.adjoin_mono hsub ha, b, Algebra.adjoin_mono hsub hb, hb0, rfl⟩
  have hTA0 : T ∈ A0 := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hwA0 : w₀ ∈ A0 := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hθA0 : θ₀ ∈ A0 := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hϖA0 : ϖ ∈ A0 := Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hzA0 : ∀ j', j' ≠ i → S.coord j' ∈ A0 := fun j' hj' => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ ⟨j', hj', rfl⟩))))
  set A'' := normalModel (exchangedFieldIn S T i w₀ θ₀) A0 with hA''def
  have hA'' : IsAffineModelIn (exchangedFieldIn S T i w₀ θ₀) A'' :=
    isAffineModelIn_normalModel hA0
  have hA0A'' : A0 ≤ A'' := le_normalModel hA0.2.1
  obtain ⟨P₀, hP₀, hcentre⟩ := exists_centre_generators (fg_normalModel hA0) hA''.2.2.2
  obtain ⟨P, Q, hϖP, hP₀P, hP, hQ, hcoord⟩ := exists_isLiftedMonomial_coord hR
    (insideLiftRing A'' U' θ) hzi hwz hwl hϖl hϖ0 hzl P₀
    fun p hp => ⟨hA''.2.1 (hP₀ p hp).1, (hP₀ p hp).2.1⟩
  have hrem := hremA A'' (hA0A'' hTA0) (hA0A'' hwA0) (hA0A'' hθA0)
    (fun j' hj' => hA0A'' (hzA0 j' hj')) (hA0A'' hϖA0)
  -- Step 8: the conclusion.
  refine ⟨exchangedFieldIn S T i w₀ θ₀, U', ψ', hst, hl'd.trans hdF, hU1, hψ'0, ?_, X, A'',
    insert (-ϖ ^ 2) P,
    ⟨fun n => ?_, by rw [aeval_X]; exact hU1⟩, hA'', fun f hf => ?_, ?_⟩
  · -- the root count, through the packet count
    rw [card_roots_filter_pow_le hσ0 hsep hψ]
    exact Nat.mul_le_mul ((pow_one p).symm.le.trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj)) hpot
  · rw [coeff_X]
    split_ifs <;> simp
  · rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨neg_mem (pow_mem hϖl 2), neg_ne_zero.2 (pow_ne_zero 2 hϖ0)⟩
    · exact hP f hf
  · rintro ⟨C', hC', -⟩
    -- the étale polynomial `G = g(z; Y)` over `k[z] ⊆ A''[U']`
    obtain ⟨g, hGg, hgm⟩ := hg
    set B := Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))) with hBdef
    have hcoordB : ∀ j', S.coord j' ∈ B := by
      intro j'
      by_cases hj' : j' = i
      · rw [hj', hzi]
        exact add_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hA0A'' hwA0)))
          (mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hA0A'' hϖA0)))
            (Algebra.subset_adjoin (Set.mem_insert _ _)))
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hA0A'' (hzA0 j' hj')))
    have hGt : ∀ n, (g.map (MvPolynomial.aeval S.coord).toRingHom).coeff n ∈ B := fun n => by
      rw [coeff_map]
      exact aeval_mem_of_forall_mem (fun r => Subalgebra.algebraMap_mem _ r) hcoordB _
    have hGθ : (g.map (MvPolynomial.aeval S.coord).toRingHom).eval θ = 0 := by
      rw [hGg, aeval_polyOption] at hG
      exact hG
    have hG' : absVal ((g.map (MvPolynomial.aeval S.coord).toRingHom).derivative.eval θ) = 1 := by
      rw [hGg, pderiv_none_polyOption, aeval_polyOption] at hGY
      rw [derivative_map]
      exact hGY
    have hθθ₀ : absVal (θ - θ₀) < 1 := by rw [Valuation.map_sub_swap]; exact hθ₀
    obtain ⟨B', H, Z, hdes⟩ := isInsideDescentDatum_of_exchange hR hTF hT1.le i (p ^ j) hθ hG
      hGY hPQ hmem hring ⟨g, hGg, hgm⟩ h0 h1 hQ1 hθ₀ hU1 hU'l rfl hA0 hzi hrem hJq hϖP
      hP₀P (fun p hp => (hP₀ p hp).2.2) hcentre hP hQ hcoord
    exact exists_resolvingChart_of_exchanged hS hSA (fun f hf => (hΨ f hf).1) hSΨ' hT1 hU1 hA''
      hGt hGθ hG' (hA0A'' hθA0) hθθ₀ hψT hNψ' hrem hdes hC'

/-- **Statement X over perfect fields** (Statement 16.6.4 of Volume 10, item W12 of Statement M):
for `k` perfect of characteristic `p`, `StatementX k p d`. -/
theorem statementX_of_perfect {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [PerfectField k]
    [CharP k p] (d : ℕ) : StatementX k p d :=
  statementX_of_perfect_of_normalized k d fun _ _ _ hκ =>
    haveI := hκ.isAlgClosed
    normalizedInsideStep_of_inside

end Singularity.Monomialization
