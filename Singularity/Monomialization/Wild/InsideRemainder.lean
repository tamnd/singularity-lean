/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.ChartUpDownIn
import Singularity.Monomialization.Wild.Truncation

/-!
# The remainder of the inside case in a chart ring

Item W10c of the plan on issue #1433: the remainder `s` of the truncation
`ψ(T) = ψ'(U') + U'^N s` and the factor `s₁` of the linear term `T^q - a = μ U' (1 + U' s₁)` lie
in the ring `R₀` of the lifted chart, the local ring of `A''[U', θ]`, which is
`IsInsideRemainder`.

In the setting of `exists_truncation`, let `a_1 ∈ B` be the linear coefficient of the Taylor
map of `a`, so that `|a_1| |x| = σ` with `x = z_i - w_0`. The choice is `ϖ = a_1`, so that
`U' = x / a_1`, `μ = -a_1^2` and `s₁ = r_2`, where `T^q - a = -a_1 x - x^2 r_2`
(`exists_sub_eq_linear`). The branch inequality `ω |x| ≤ σ < ω^2` gives `|x| < ω ≤ |a_1|`, as
`exists_truncation` needs. The ring `A''` is any subalgebra containing `T`, `w_0`, `θ_0`, `a_1`
and `z_j` for `j ≠ i`: then `z_i = w_0 + a_1 U'` lies in `R₀`, so `R₀` contains the ring `R''` of
`exists_sub_truncEval_eq_mul`, and with it `s = ϖ^N x^n r` and `s₁`.

## Main results

* `taylorRing_le_insideLiftRing`: `R'' ⊆ R₀`.
* `exists_isInsideRemainder`: the truncation with `ϖ = a_1`, and `IsInsideRemainder` for every
  such `A''`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

open scoped Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section InsideRemainder

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {C : Chart k κ}
  {i : C.Idx} {θ w₀ θ₀ T : HahnSeries ℝ κ}

/-- The ring `R''` lies in the ring `R₀` of the lifted chart, when `A''` contains `T`, `w_0`,
`θ_0`, `ϖ` and `z_j` for `j ≠ i`, and `U' = (z_i - w_0)/ϖ` with `ϖ ≠ 0`. -/
theorem taylorRing_le_insideLiftRing {A'' : Subalgebra k (HahnSeries ℝ κ)} (hTA : T ∈ A'')
    (hwA : w₀ ∈ A'') (hθ₀A : θ₀ ∈ A'') (hzA : ∀ j, j ≠ i → C.coord j ∈ A'')
    {ϖ : HahnSeries ℝ κ} (hϖA : ϖ ∈ A'') (hϖ0 : ϖ ≠ 0) :
    taylorRing C θ T w₀ θ₀ ≤ insideLiftRing A'' ((C.coord i - w₀) / ϖ) θ := by
  have hA : ∀ y ∈ A'', y ∈ insideLiftRing A'' ((C.coord i - w₀) / ϖ) θ := fun y hy =>
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ hy)))
  have hU : (C.coord i - w₀) / ϖ ∈ insideLiftRing A'' ((C.coord i - w₀) / ϖ) θ :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  refine localRing_le_localRing (Algebra.adjoin_le ?_)
  rintro y ((rfl | rfl | rfl | rfl) | ⟨j, rfl⟩)
  · exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  · exact hA _ hTA
  · exact hA _ hwA
  · exact hA _ hθ₀A
  · by_cases hj : j = i
    · subst hj
      have e := add_mem (hA _ hwA) (mul_mem (hA _ hϖA) hU)
      rwa [mul_div_cancel₀ _ hϖ0, add_sub_cancel] at e
    · exact hA _ (hzA j hj)

/-- **The remainder of the inside case (W10c).** In the setting of `exists_truncation`, with
`σ = |T^q - a|` and `x = z_i - w_0`, there is `ϖ ∈ B` (the linear coefficient of the Taylor map
of `a`) with `|ϖ| |x| = σ` and `|x| < |ϖ|`, such that the Jacobian determinant of
`(G, P - T^q Q)` at the exchange point `x_q` is `-ϖ Q(x_q) G_Y(x_q)`, and for `U' = x/ϖ` the truncation
`ψ(T) = ψ'(U') + U'^N s` of `exists_truncation` together with `s₁` such that, for every
subalgebra `A''` containing `T`, `w_0`, `θ_0`, `ϖ` and `z_j` for `j ≠ i`,
`IsInsideRemainder l' R₀ T U' a (-ϖ^2) s s₁ q` holds, where `R₀` is the local ring of
`A''[U', θ]`. -/
theorem exists_isInsideRemainder [IsAlgClosed (HahnSeries ℝ κ)]
    {p j : ℕ} [Fact p.Prime] [CharP k p]
    {L : IntermediateField k (HahnSeries ℝ κ)} (hC : IsRegularLocalChart L C)
    (hL : Transcendental L T) {a : L} (ha : (a : HahnSeries ℝ κ) ∈ C.ring) {ω : ℝ≥0}
    (hω : ω ≤ absVal (IsRegularLocalChart.logDual hC i a : HahnSeries ℝ κ))
    (hT : absVal T ≤ 1)
    (hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    {G P Q : MvPolynomial (Option C.Idx) k}
    (hG : MvPolynomial.aeval (etalePoint C θ) G = 0)
    (hGY : absVal (MvPolynomial.aeval (etalePoint C θ) (MvPolynomial.pderiv none G)) = 1)
    (hg : ∃ g : Polynomial (MvPolynomial C.Idx k), G = polyOption g ∧
      (g.map (MvPolynomial.aeval C.coord).toRingHom).Monic)
    (hPQ : MvPolynomial.aeval (etalePoint C θ) P =
      (a : HahnSeries ℝ κ) * MvPolynomial.aeval (etalePoint C θ) Q)
    (hG₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0)
    (hPQ₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
      T ^ p ^ j * MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q)
    (hQ₀ : absVal (MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q) = 1)
    (hθ₀ : absVal (θ₀ - θ) < 1)
    (hσ : absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < ω ^ 2)
    (hσ0 : 0 < absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hb : ω * absVal (C.coord i - w₀) ≤ absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hx : Transcendental (exchangedFieldIn C T i w₀ θ₀) (C.coord i - w₀))
    (hsep : ∀ P : Polynomial L, P ≠ 0 → P.natDegree < p ^ j →
      ∀ τ ∈ (P.map (algebraMap L (HahnSeries ℝ κ))).roots,
        absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < absVal (T - τ) ^ p ^ j)
    {ψ : Polynomial L} (hψ : ψ ≠ 0) (hψR : ∀ n, (ψ.coeff n : HahnSeries ℝ κ) ∈ C.ring)
    (hmono : ∀ n l, (packetPoly a (p ^ j) n ψ).coeff l ≠ 0 →
      Charts.IsMonomial C ((packetPoly a (p ^ j) n ψ).coeff l : HahnSeries ℝ κ)) :
    ∃ ϖ ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)),
      absVal ϖ * absVal (C.coord i - w₀) = absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) ∧
      absVal (C.coord i - w₀) < absVal ϖ ∧
      exchangeJac i (exchangePt i (etalePoint C θ) ![w₀, θ₀]) (T ^ p ^ j) G P Q =
        -(ϖ * MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q *
          MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀])
            (MvPolynomial.pderiv none G)) ∧
      ∃ (ψ' : Polynomial (exchangedFieldIn C T i w₀ θ₀)) (N : ℕ) (s s₁ : HahnSeries ℝ κ),
        ψ' ≠ 0 ∧ packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ < N ∧
        Polynomial.aeval T ψ = Polynomial.aeval ((C.coord i - w₀) / ϖ) ψ' +
          ((C.coord i - w₀) / ϖ) ^ N * s ∧
        absVal s ≤ 1 ∧
        absVal ((C.coord i - w₀) / ϖ) ^ N <
          absVal (Polynomial.aeval ((C.coord i - w₀) / ϖ) ψ') ∧
        Multiset.card ((ψ'.map (algebraMap (exchangedFieldIn C T i w₀ θ₀)
          (HahnSeries ℝ κ))).roots.filter fun τ => absVal τ ≤ absVal ((C.coord i - w₀) / ϖ)) =
          packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ ∧
        pot (exchangedFieldIn C T i w₀ θ₀) ((C.coord i - w₀) / ϖ) ψ' ≤
          packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ ∧
        ∀ A'' : Subalgebra k (HahnSeries ℝ κ), T ∈ A'' → w₀ ∈ A'' → θ₀ ∈ A'' →
          (∀ j', j' ≠ i → C.coord j' ∈ A'') → ϖ ∈ A'' →
          IsInsideRemainder (exchangedFieldIn C T i w₀ θ₀)
            (insideLiftRing A'' ((C.coord i - w₀) / ϖ) θ) T ((C.coord i - w₀) / ϖ) a
            (-ϖ ^ 2) s s₁ (p ^ j) := by
  -- the bounds of the setting, as in `exists_truncation`
  have hR1 : ∀ y ∈ C.ring, absVal y ≤ 1 := fun y hy => hC.model.absVal_le_one hy
  have hz : ∀ j, absVal (C.coord j) ≤ 1 := fun j =>
    hR1 _ (IsRegularLocalChart.coord_mem hC j)
  have hθR : θ ∈ C.ring := hring ▸ mem_localRing_of_mem (Algebra.subset_adjoin
    (Set.mem_insert _ _))
  have hθ1 := hR1 θ hθR
  have hrω : absVal (C.coord i - w₀) < ω :=
    lt_of_mul_lt_mul_left (hb.trans_lt (hσ.trans_eq (sq ω))) zero_le
  have hω1 : ω ≤ 1 := hω.trans ((IsRegularLocalChart.absVal_logDual_le_partialCoord hC i a).trans
    (hC.model.absVal_le_one (IsRegularLocalChart.partialCoord_mem hC i ha)))
  have hr1 : absVal (C.coord i - w₀) < 1 := hrω.trans_le hω1
  have hw : absVal (w₀ - C.coord i) < 1 := by
    rw [Valuation.map_sub_swap]
    exact hr1
  have hx0 : C.coord i - w₀ ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hr0 : 0 < absVal (C.coord i - w₀) := (Valuation.pos_iff _).2 hx0
  -- the linear term of `T^q - a`
  obtain ⟨Θ, hΘj, hΘi, hΘθ, hΘ⟩ := exists_taylorMap hz hθ1 hT hG hGY hg hG₀ hw hθ₀ hx
  obtain ⟨g, rfl, hgm⟩ := hg
  obtain ⟨ϖ, hϖB, hϖσ, hJq, r₂, hr₂, hlin⟩ := exists_sub_eq_linear hz hθ1 hT hw hθ₀ hG hGY Θ hΘj hΘi
    hΘθ hΘ ⟨a, hring ▸ ha⟩ hPQ hPQ₀ hQ₀ hσ hσ0 hb
  have hωϖ : ω ≤ absVal ϖ := le_of_mul_le_mul_right (hb.trans hϖσ.ge) hr0
  have hϖx : absVal (C.coord i - w₀) < absVal ϖ := hrω.trans_le hωϖ
  have hϖ0 : ϖ ≠ 0 := fun h => by
    rw [h, map_zero] at hϖx
    exact not_lt_zero hϖx
  -- the truncation with `ϖ = a_1`
  obtain ⟨ψ', N, s, hψ'0, hmN, hψT, hs1, hUN, hcount, hpot, n, r, hr, hs⟩ :=
    exists_truncation hC hL ha hω hT hring hG hGY ⟨g, rfl, hgm⟩ hPQ hG₀ hPQ₀ hQ₀ hθ₀
      hσ hσ0 hb hx hsep hψ hψR hmono (localRing_taylorBase_le_exchangedFieldIn hϖB) hϖx
  refine ⟨ϖ, hϖB, hϖσ, hϖx, hJq, ψ', N, s, r₂, hψ'0, hmN, hψT, hs1, hUN, hcount, hpot,
    fun A'' hTA hwA hθ₀A hzA hϖA => ?_⟩
  have hle := taylorRing_le_insideLiftRing hTA hwA hθ₀A hzA hϖA hϖ0 (θ := θ)
  have hϖR : ϖ ∈ insideLiftRing A'' ((C.coord i - w₀) / ϖ) θ :=
    mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ hϖA)))
  have hxR : C.coord i - w₀ ∈ taylorRing C θ T w₀ θ₀ :=
    sub_mem (mem_localRing_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
      (mem_localRing_of_mem (Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
  refine ⟨?_, hle hr₂, ?_, neg_ne_zero.2 (pow_ne_zero 2 hϖ0), ?_⟩
  · rw [hs]
    exact mul_mem (mul_mem (pow_mem hϖR N) (pow_mem (hle hxR) n)) (hle hr)
  · exact neg_mem (pow_mem (localRing_taylorBase_le_exchangedFieldIn hϖB) 2)
  · have hU : ϖ * ((C.coord i - w₀) / ϖ) = C.coord i - w₀ := mul_div_cancel₀ _ hϖ0
    refine hlin.trans ?_
    linear_combination (ϖ + r₂ * (ϖ * ((C.coord i - w₀) / ϖ) + (C.coord i - w₀))) * hU

end InsideRemainder

end Singularity.Monomialization
