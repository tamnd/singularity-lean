/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.BaseChange
import Singularity.Monomialization.OneVariable.TameStep
import Singularity.Monomialization.Statements.StatementX
import Singularity.Monomialization.Wild.Normalize
import Singularity.Monomialization.Wild.NormalizedTransfer

/-!
# Statement X in the normalized form

Item W12 of Statement M splits the proof of Statement X (Statement 16.6.4 of Volume 10 of the
handbook) at the normalization `T = (U - c) / b` of the first claim after Statement 16.6.4
(`Wild/Normalize.lean`). The inside part, from `(F, T)` down to a new state `(l', U')`, is the
proposition `NormalizedInsideStep`. The outside part derives Statement X from it, with Lemma
15.5.2 for the passage from `F = l(a)` to `l` and Lemma 15.5.1 for smallness.

## Main definitions

* `NormalizedInsideStep k κ p d`: the inside step for a normalized state. Let `F` be a function
  field in `Ω` of transcendence degree `d` with `LM_d(Ω)`, and `T` transcendental over `F` with
  `|T| = 1`, such that `F(T)` has the rational rank and the residue transcendence degree of `F`.
  Let `a' ∈ F` with `|a'| ≤ 1`, `j ≥ 1`, `q = p^j` and `0 < ω ≤ 1`, with `|T^q - a'| < ω^2`,
  `|a' - g^p| ≥ ω` for every `g ∈ F`, and the root separation of the normalized state. Then for
  every non-zero `ψ ∈ F[Y]`, every affine model `A` of `F` containing `a'` and the coefficients of
  `ψ`, and every finite `Ψ ⊆ F^×`, there is a state `(l', U')` of transcendence degree `d` with
  `|U'| < 1` and a non-zero `ψ' ∈ l'[Y]` with `p pot(l', U', ψ')` at most the number of zeros
  `τ` of `ψ` with `|τ - T|^q ≤ |T^q - a'|`, and data `h'`, `A'` and `Ψ'` at `(l', U', ψ')` such
  that a resolving chart small for them gives a resolving chart for `(F, T, ψ; A, Ψ)` in which
  `T^q - a'` is a monomial.

## Main results

* `statementXIn_of_normalized`: `NormalizedInsideStep k κ p d` gives `StatementXIn k κ p d`.
* `statementX_of_perfect_of_normalized`: Statement X over a perfect field `k` of characteristic
  `p`, with `NormalizedInsideStep` in every big field as the hypothesis.

## Choices

The hypotheses are the conclusions of `IsKrasnerPair.exists_normalized` for `F = l(a)`,
together with the facts on `F` and `F(T)` that come from the state `(l, U)`. The constant `ω` is
`(δ / |b|)^q` there, with `δ = dist(U, l)`. The model `A` is asked to contain `a'` and the
coefficients of `ψ`, which the outside part arranges. Smallness is not asked at `(F, T)`: the
outside part gets it at `(l, U)` from Lemma 15.5.1.

## Proof of the outside part

Let `(a, j)` be a Krasner pair for `(l, U)` in case W-in, `F = l(a)` and `q = p^j`. Given `h`,
`A` and `Ψ` at `(l, U)`, Lemmas 15.5.1(b) and 15.5.2 in pointwise form
(`IsKrasnerPair.exists_data_resolvingChart`) give `A_1` and `Ψ_1` at `(F, U)` such that a
resolving chart for them with a monomial `β`, `|β| < δ^q` and `(U^q - a)/β ∈ R_C` gives a
resolving chart for `(l, U, ψ; A, Ψ)` small for `h`. The normalization
(`IsKrasnerPair.exists_normalized`) gives `T = (U - c)/b`. Let `ψ' = m⁻¹ ψ(bY + c)`, with `m` a
coefficient of `ψ(bY + c)` of largest absolute value, so that the coefficients of `ψ'` have
absolute value at most `1`. The transfer along `U = bT + c`
(`exists_data_resolvingChart_of_normalizedVar`), for `A_1` and `Ψ_1 ∪ {b}`, gives a model `A_2`
containing `a'` and the coefficients of `ψ'`, and a set `Ψ_2`; the inside step runs at
`(F, T, ψ'; A_2, Ψ_2)`. Its root count is at most `pot(F, U, ψ) ≤ pot(l, U, ψ)`. For a chart `C`
from the inside step, `β = U^q - a = b^q (T^q - a')` is a monomial of `C`, and `|β| < δ^q` by
(K3).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

/-- **The inside step for a normalized state** (item W12 of Statement M, the part of Statement
16.6.4 below the normalization). For `F` a function field in `Ω` of transcendence degree `d`
with `LM_d(Ω)`, `T` transcendental over `F` with `|T| = 1` and with `F(T)` of the rational rank
and residue transcendence degree of `F`, and `a' ∈ F`, `j ≥ 1` and `0 < ω ≤ 1` with
`|a'| ≤ 1`, `|T^q - a'| < ω^2`, `|a' - g^p| ≥ ω` for `g ∈ F` and the root separation, where
`q = p^j`: for every non-zero `ψ ∈ F[Y]`, every affine model `A` of `F` containing `a'` and the
coefficients of `ψ` and every finite `Ψ ⊆ F^×` there are a state `(l', U')` of transcendence
degree `d` with `|U'| < 1`, a non-zero `ψ' ∈ l'[Y]` whose potential times `p` is at most the
number of zeros `τ` of `ψ` with `|τ - T|^q ≤ |T^q - a'|`, and data `h'`, `A'`, `Ψ'` at
`(l', U', ψ')` such that a resolving chart small for them gives a resolving chart for
`(F, T, ψ; A, Ψ)` in which `T^q - a'` is a monomial. -/
def NormalizedInsideStep (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]
    (p d : ℕ) : Prop :=
  ∀ (F : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ),
    IsFunctionFieldIn F → Algebra.trdeg k F = d → LMInDim k κ d →
    Transcendental F T → ratRank (adjoinOne F T) = ratRank F →
    residueTrdeg (adjoinOne F T) = residueTrdeg F → absVal T = 1 →
    ∀ (a' : HahnSeries ℝ κ) (j : ℕ) (ω : ℝ≥0), 1 ≤ j → a' ∈ F → absVal a' ≤ 1 → 0 < ω →
      ω ≤ 1 → absVal (T ^ p ^ j - a') < ω ^ 2 →
      (∀ g ∈ F, ω ≤ absVal (a' - g ^ p)) →
      (∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
        ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
          absVal (T ^ p ^ j - a') < absVal (T - τ) ^ p ^ j) →
      ∀ ψ : Polynomial F, ψ ≠ 0 →
      ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn F A → a' ∈ A →
        (∀ n, ((ψ.coeff n : F) : HahnSeries ℝ κ) ∈ A) →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ F ∧ f ≠ 0) →
        ∃ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ)
            (ψ' : Polynomial l'),
          IsState l' U' ∧ Algebra.trdeg k l' = d ∧ absVal U' < 1 ∧ ψ' ≠ 0 ∧
          p * pot l' U' ψ' ≤ Multiset.card (((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots).filter
            fun τ => absVal (τ - T) ^ p ^ j ≤ absVal (T ^ p ^ j - a')) ∧
          ∃ (h' : Polynomial l') (A' : Subalgebra k (HahnSeries ℝ κ))
              (Ψ' : Finset (HahnSeries ℝ κ)),
            IsSmallIntegral l' U' h' ∧ IsAffineModelIn l' A' ∧ (∀ f ∈ Ψ', f ∈ l' ∧ f ≠ 0) ∧
            ((∃ C' : Chart k κ, IsResolvingChart l' U' ψ' A' Ψ' C' ∧
                IsSmallFor C' (aeval U' h')) →
              ∃ C : Chart k κ, IsResolvingChart F T ψ A Ψ C ∧ IsMonomial C (T ^ p ^ j - a'))

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Statement X from the inside step** (item W12-out): `NormalizedInsideStep k κ p d` gives
`StatementXIn k κ p d`, for `Ω` algebraically closed and `k` of characteristic `p`. -/
theorem statementXIn_of_normalized [IsAlgClosed (HahnSeries ℝ κ)] {p : ℕ} [Fact p.Prime]
    [CharP k p] {d : ℕ} (hN : NormalizedInsideStep k κ p d) : StatementXIn k κ p d := by
  classical
  have : ExpChar k p := ExpChar.prime Fact.out
  intro l U hs hd ψ hψ a j hK hW hLM h hh A hA Ψ hΨ
  have hj : 1 ≤ j := hW.1
  have ha : IsAlgebraic l a := hK.isSeparable.isIntegral.isAlgebraic
  have hle : l ≤ adjoinOne l a := le_adjoinOne l a
  set F := adjoinOne l a with hFdef
  have hFf : IsFunctionFieldIn F := isFunctionFieldIn_adjoinOne hs.isFunctionFieldIn a
  have hdF : Algebra.trdeg k F = d := (trdeg_adjoinOne_of_isAlgebraic ha).trans hd
  have hUF : Transcendental F U := transcendental_adjoinOne hs.transcendental ha
  have hpq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  set ψF : Polynomial F := ψ.map (IntermediateField.inclusion hle) with hψF
  have hψF0 : ψF ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hψ
  -- Step 1: the data of Lemmas 15.5.1(b) and 15.5.2 at `(l, U, ψ; h, A, Ψ)`.
  obtain ⟨A₁, Ψ₁, hA₁, hΨ₁, hdesc⟩ :=
    hK.exists_data_resolvingChart (hLM l hs.isFunctionFieldIn hd) ψ hh A hA Ψ hΨ
  -- Step 2: the normalization `T = (U - c)/b`.
  obtain ⟨c, b, hb0, hbU, hcU, hδb, -, hT1, ha'1, ha'F, hFT, -, hgap, hsep, hroot, hcount⟩ :=
    hK.exists_normalized hW ψF
  set T := normalizedVar U (c : HahnSeries ℝ κ) b with hTdef
  set a' := normalizedApprox p j a (c : HahnSeries ℝ κ) b with ha'def
  have hb0' : (b : HahnSeries ℝ κ) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
  have hbpos : 0 < absVal (b : HahnSeries ℝ κ) := absVal_pos_of_ne_zero hb0'
  have hUbT : (b : HahnSeries ℝ κ) * T + c = U := by
    rw [hTdef, normalizedVar, mul_div_cancel₀ _ hb0', sub_add_cancel]
  -- Step 3: `ψ' = m⁻¹ ψ(bY + c)`, with coefficients of absolute value at most `1`.
  set ψ₀ : Polynomial F := ψF.comp (C b * X + C c) with hψ₀def
  have hψ₀T : aeval T ψ₀ = aeval U ψF := by
    rw [hψ₀def, aeval_comp]
    congr 1
    simp [IntermediateField.algebraMap_apply, hUbT]
  have hψ₀0 : ψ₀ ≠ 0 := by
    intro h0
    have h1 := hψ₀T
    rw [h0, map_zero] at h1
    exact hUF ⟨ψF, hψF0, h1.symm⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image ψ₀.support
    (fun i => absVal (ψ₀.coeff i : HahnSeries ℝ κ)) (support_nonempty.2 hψ₀0)
  set m : F := ψ₀.coeff i₀ with hmdef
  have hm0 : m ≠ 0 := mem_support_iff.1 hi₀
  have hm0' : (m : HahnSeries ℝ κ) ≠ 0 := fun h0 => hm0 (Subtype.ext h0)
  set ψ' : Polynomial F := C m⁻¹ * ψ₀ with hψ'def
  have hψ'0 : ψ' ≠ 0 := mul_ne_zero (C_ne_zero.2 (inv_ne_zero hm0)) hψ₀0
  have hψ'1 : ∀ i, absVal (ψ'.coeff i : HahnSeries ℝ κ) ≤ 1 := by
    intro i
    rw [hψ'def, coeff_C_mul, IntermediateField.coe_mul, IntermediateField.coe_inv, map_mul,
      map_inv₀, inv_mul_le_iff₀ (absVal_pos_of_ne_zero hm0'), mul_one]
    by_cases hi : ψ₀.coeff i = 0
    · rw [hi, ZeroMemClass.coe_zero, map_zero]
      exact zero_le
    · exact hmax i (mem_support_iff.2 hi)
  have hψ'T : aeval T ψ' = (m : HahnSeries ℝ κ)⁻¹ * aeval U ψF := by
    rw [hψ'def, map_mul, aeval_C, hψ₀T, IntermediateField.algebraMap_apply,
      IntermediateField.coe_inv]
  -- Step 4: the passage back from `(F, T)` to `(F, U)`.
  set E : Finset (HahnSeries ℝ κ) :=
    insert a' (ψ'.support.image fun i => (ψ'.coeff i : HahnSeries ℝ κ)) with hEdef
  have hE : ∀ x ∈ E, x ∈ F ∧ absVal x ≤ 1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨ha'F, ha'1⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(ψ'.coeff i).2, hψ'1 i⟩
  have hbΨ : ∀ f ∈ insert (b : HahnSeries ℝ κ) Ψ₁, f ∈ F ∧ f ≠ 0 := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨b.2, hb0'⟩
    · exact hΨ₁ f hf
  obtain ⟨A₂, Ψ₂, hA₂, hEA₂, hΨ₂, htr⟩ := exists_data_resolvingChart_of_normalizedVar
    (hLM F hFf hdF) b.2 hb0' c.2 hs.absVal_le_one hbU (hcU.imp_left fun h0 => by simp [h0])
    (inv_mem m.2) (inv_ne_zero hm0') hψ'T E hE A₁ hA₁ _ hbΨ
  -- Step 5: the inside step at `(F, T, ψ'; A₂, Ψ₂)`.
  have hω0 : 0 < (distance l U / absVal (b : HahnSeries ℝ κ)) ^ p ^ j :=
    pow_pos (div_pos hK.distance_pos hbpos) _
  have hω1 : (distance l U / absVal (b : HahnSeries ℝ κ)) ^ p ^ j ≤ 1 :=
    pow_le_one₀ zero_le ((div_le_one₀ hbpos).2 hδb)
  have hTF : Transcendental F T := fun hT =>
    hUF (isAlgebraic_of_mem_adjoinOne hT (by rw [hFT]; exact mem_adjoinOne_self))
  obtain ⟨l', U', ψ₂, hs', hd', hU', hψ₂, hpot', h', A', Ψ', hh', hA', hΨ', himp⟩ :=
    hN F T hFf hdF hLM hTF
      (by rw [hFT]; exact hs.ratRank_adjoinOne_adjoinOne ha)
      (by rw [hFT]; exact hs.residueTrdeg_adjoinOne_adjoinOne ha) hT1 a' j _ hj ha'F ha'1
      hω0 hω1 hgap hsep (fun P hP hPq τ hτ => hroot P hP hPq τ hτ) ψ' hψ'0 A₂ hA₂
      (hEA₂ (Finset.mem_insert_self _ _))
      (fun n => by
        by_cases hn : ψ'.coeff n = 0
        · simp [hn]
        · exact hEA₂
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_support_iff.2 hn))))
      Ψ₂ hΨ₂
  refine ⟨l', U', ψ₂, hs', hd', hU', hψ₂, ?_, h', A', Ψ', hh', hA', hΨ', fun hC' => ?_⟩
  · -- Step 6: the potential, through the root count of the normalization.
    have hroots : (ψ'.map (algebraMap F (HahnSeries ℝ κ))).roots =
        (ψ₀.map (algebraMap F (HahnSeries ℝ κ))).roots := by
      rw [hψ'def, Polynomial.map_mul, map_C,
        roots_C_mul _ ((map_ne_zero_iff _ (algebraMap F _).injective).2 (inv_ne_zero hm0))]
    refine (hpot'.trans (le_of_eq_of_le ?_ hcount)).trans (pot_map_inclusion_le hle ψ)
    rw [hroots]
    rfl
  · -- Step 7: the chart, back to `(F, U)` and down to `(l, U)`.
    obtain ⟨C, hC, hmon⟩ := himp hC'
    have hCU := htr C hC
    have hz := hCU.isMonomialChart.z_ne_zero
    have hbm : IsMonomial C (b : HahnSeries ℝ κ) :=
      (hCU.isAdapted _ (Finset.mem_insert_self _ _)).1
    have hβ : U ^ p ^ j - a = (b : HahnSeries ℝ κ) ^ p ^ j * (T ^ p ^ j - a') :=
      pow_sub_eq_mul_normalizedGap (k := k) hb0'
    have hβ0 : U ^ p ^ j - a ≠ 0 := fun h0 =>
      hUF ⟨X ^ p ^ j - Polynomial.C (⟨a, mem_adjoinOne_self⟩ : F), X_pow_sub_C_ne_zero hpq _, by
        simpa [IntermediateField.algebraMap_apply] using h0⟩
    refine hdesc C (U ^ p ^ j - a) (hCU.mono (Finset.subset_insert _ _)) ?_
      hK.isMinimalPowerApproximation.2.1.2 (by rw [div_self hβ0]; exact one_mem _)
    rw [hβ]
    exact isMonomial_mul hz (isMonomial_pow hz hbm _) hmon

/-- **Statement X over perfect fields from the inside step** (item W12-out): if
`NormalizedInsideStep k κ p d` holds for every big field `κ` of Proposition 14.1.1, then
`StatementX k p d`. -/
theorem statementX_of_perfect_of_normalized {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (d : ℕ)
    (hN : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      NormalizedInsideStep k κ p d) :
    StatementX k p d := fun κ _ _ hκ =>
  haveI := hκ.isAlgClosed
  statementXIn_of_normalized (hN κ hκ)

end Singularity.Monomialization
