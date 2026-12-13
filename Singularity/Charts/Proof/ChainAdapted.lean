/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChainDom
import Singularity.Charts.Proof.LevelRemainder
import Singularity.Charts.ToricRefinement

/-!
# Adapted values of chain dominated polynomials

Item LC4c-a (LC-lim-3) of the proof of Statement C. If a polynomial `F` is dominated along a key chain from level `i` down, the chain constants of `F` and the key values `Q_0(x), …, Q_i(x)` are monomials of a monomial chart `C'`, and `F(x) ≠ 0`, then one toric refinement of `C'` makes `F(x)` an adapted monomial. The same refinement serves finitely many such `F` at once.

The proof goes one level at a time. Along `Q_i` the value is `F(x) = Σ_t d_t(x) Q_i(x)^t`, and dominance says that no term exceeds `|F(x)|`. After a refinement for the digits `d_t` (the level below), every nonzero term is a monomial. A term of largest value divides all the others with quotients of value at most `1`, and one more refinement makes these quotients adapted, so they lie in the ring. Their sum then has value `1`, so it is a unit, and `F(x)` is a unit times an adapted monomial.

## Main results

* `Charts.exists_isAdapted_sum`: finitely many sums of monomials in which no term exceeds the sum become adapted after one toric refinement.
* `Charts.ChainDom.exists_isAdapted`: chain dominated polynomials become adapted after one toric refinement.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A unit times an adapted monomial is an adapted monomial. -/
theorem isAdapted_mul_of_isUnitIn {C : Chart k κ} (hA : ∀ a ∈ C.model, absVal a ≤ 1)
    {u g : HahnSeries ℝ κ} (hu : IsUnitIn C.ring u) (hg : IsAdapted C g) :
    IsAdapted C (u * g) := by
  have hu1 : absVal u = 1 := ((isUnitIn_localRing_iff hA).1 hu).2
  obtain ⟨e, he, m, hm⟩ := hg.1
  refine ⟨⟨u * e, isUnitIn_mul hu he, m, by rw [hm, mul_assoc]⟩, fun h => ?_, fun h => ?_⟩
  · rw [map_mul, hu1, one_mul] at h
    exact mul_mem hu.1 (hg.2.1 h)
  · rw [map_mul, hu1, one_mul] at h
    rw [mul_div_assoc]
    exact mul_mem hu.1 (hg.2.2 h)

/-- **Sums of monomials.** Let `σ_s = Σ_{t ∈ T_s} a_{s,t}` for finitely many `s`, where every nonzero term is a monomial of `C'` and no term exceeds `|σ_s|`. Then one toric refinement makes every nonzero `σ_s` an adapted monomial: a largest term divides the others with quotients in the new ring, and the sum of the quotients has value `1`. -/
theorem exists_isAdapted_sum {L' : IntermediateField k (HahnSeries ℝ κ)} {C' : Chart k κ}
    (hC' : IsMonomialChart L' C') {ι : Type*} (S : Finset ι) (T : ι → Finset ℕ)
    (a : ι → ℕ → HahnSeries ℝ κ) (ha : ∀ s ∈ S, ∀ t ∈ T s, a s t ≠ 0 → IsMonomial C' (a s t))
    (hle : ∀ s ∈ S, ∀ t ∈ T s, absVal (a s t) ≤ absVal (∑ t ∈ T s, a s t)) :
    ∃ (z' : Fin C'.r → HahnSeries ℝ κ) (w' : Fin C'.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C'.r) (Fin C'.r) ℕ), IsToricRefinement L' C' z' w' M ∧
      ∀ s ∈ S, ∑ t ∈ T s, a s t ≠ 0 → IsAdapted (C'.refine z' w') (∑ t ∈ T s, a s t) := by
  classical
  set Φ : Finset (HahnSeries ℝ κ) :=
    S.biUnion fun s => ((T s).filter fun t => a s t ≠ 0).image (a s) with hΦdef
  have hmem : ∀ s ∈ S, ∀ t ∈ T s, a s t ≠ 0 → a s t ∈ Φ := fun s hs t ht h0 =>
    Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨ht, h0⟩, rfl⟩⟩
  have hΦ : ∀ ψ ∈ Φ, IsMonomial C' ψ := fun ψ hψ => by
    obtain ⟨s, hs, hψ⟩ := Finset.mem_biUnion.1 hψ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hψ
    exact ha s hs t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
  obtain ⟨b, hT, -, hx, hα, -, -, had, hrat⟩ := exists_toricRefinement hC' Φ hΦ
  refine ⟨_, _, _, isToricRefinement_toricChart b hT hx hα, fun s hs hσ => ?_⟩
  show IsAdapted (toricChart C' b) _
  have hB := hT.model.2.2.2
  set σ := ∑ t ∈ T s, a s t with hσdef
  have hσ0 : absVal σ ≠ 0 := (Valuation.ne_zero_iff _).2 hσ
  obtain ⟨t₀, ht₀, h₀⟩ : ∃ t₀ ∈ T s, absVal (a s t₀) = absVal σ := by
    by_contra hne
    push_neg at hne
    exact lt_irrefl _ (absVal.map_sum_lt hσ0 fun t ht =>
      lt_of_le_of_ne (hle s hs t ht) (hne t ht))
  have ha₀ : a s t₀ ≠ 0 := (Valuation.ne_zero_iff _).1 (h₀ ▸ hσ0)
  have hq : ∀ t ∈ T s, a s t / a s t₀ ∈ (toricChart C' b).ring := fun t ht => by
    by_cases h0 : a s t = 0
    · rw [h0, zero_div]
      exact zero_mem _
    have h1 : absVal (a s t / a s t₀) ≤ 1 := by
      rw [map_div₀, h₀]
      exact div_le_one_of_le₀ (hle s hs t ht) zero_le
    exact (hrat _ (hmem s hs t ht h0) _ (hmem s hs t₀ ht₀ ha₀) h1).2.1 h1
  have hu : IsUnitIn (toricChart C' b).ring (σ / a s t₀) := by
    refine (isUnitIn_localRing_iff hB).2 ⟨?_, ?_⟩
    · rw [hσdef, Finset.sum_div]
      exact sum_mem hq
    · rw [map_div₀, h₀, div_self hσ0]
  rw [← div_mul_cancel₀ σ ha₀]
  exact isAdapted_mul_of_isUnitIn hB hu (had _ (hmem s hs t₀ ht₀ ha₀))

/-- **One level of expansion.** If `|F(x)|` is the truncated value of `F` along a monic `q` of positive degree for every `F ∈ Ψ`, `q(x)` is a monomial of `C'`, and the nonzero digit values are monomials of `C'`, then one toric refinement makes every nonzero `F(x)` adapted. -/
theorem exists_isAdapted_of_qAdicAbs {L' : IntermediateField k (HahnSeries ℝ κ)}
    {C' : Chart k κ} (hC' : IsMonomialChart L' C') {x : HahnSeries ℝ κ}
    {q : Polynomial (HahnSeries ℝ κ)} (hq : q.Monic) (hq1 : 0 < q.natDegree)
    (hqx : IsMonomial C' (q.eval x)) (Ψ : Finset (Polynomial (HahnSeries ℝ κ)))
    (hdom : ∀ F ∈ Ψ, absVal (F.eval x) = qAdicAbs x q F)
    (hdig : ∀ F ∈ Ψ, ∀ t ∈ Finset.range (F.natDegree + 1), (qAdicDigit q F t).eval x ≠ 0 →
      IsMonomial C' ((qAdicDigit q F t).eval x)) :
    ∃ (z' : Fin C'.r → HahnSeries ℝ κ) (w' : Fin C'.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C'.r) (Fin C'.r) ℕ), IsToricRefinement L' C' z' w' M ∧
      ∀ F ∈ Ψ, F.eval x ≠ 0 → IsAdapted (C'.refine z' w') (F.eval x) := by
  have hsum : ∀ F : Polynomial (HahnSeries ℝ κ), F.eval x = ∑ t ∈ Finset.range (F.natDegree + 1),
      (qAdicDigit q F t).eval x * q.eval x ^ t := fun F => by
    conv_lhs => rw [sum_qAdicDigit hq hq1 F]
    simp only [eval_finset_sum, eval_mul, eval_pow]
  obtain ⟨z', w', M, hT, had⟩ := exists_isAdapted_sum hC' Ψ (fun F => Finset.range (F.natDegree + 1))
    (fun F t => (qAdicDigit q F t).eval x * q.eval x ^ t)
    (fun F hF t ht h0 => isMonomial_mul hC'.z_ne_zero (hdig F hF t ht (left_ne_zero_of_mul h0))
      (isMonomial_pow hC'.z_ne_zero hqx t))
    (fun F hF t _ => by
      show absVal _ ≤ absVal (∑ t ∈ Finset.range (F.natDegree + 1),
        (qAdicDigit q F t).eval x * q.eval x ^ t)
      rw [← hsum F, hdom F hF, map_mul, map_pow]
      exact absVal_digit_mul_le_qAdicAbs hq hq1 F t)
  refine ⟨z', w', M, hT, fun F hF h0 => ?_⟩
  rw [hsum F] at h0 ⊢
  exact had F hF h0

/-- Adaptedness in a refinement of a toric refinement is adaptedness in the single refinement: both charts have the same ring and the same monomial coordinates. -/
theorem isAdapted_refine_refine {L' : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    {z' z'' : Fin C.r → HahnSeries ℝ κ} {w' w'' : Fin C.s → HahnSeries ℝ κ}
    {M' : Matrix (Fin C.r) (Fin C.r) ℕ} (hT' : IsToricRefinement L' (C.refine z' w') z'' w'' M')
    {f : HahnSeries ℝ κ} (hf : IsAdapted ((C.refine z' w').refine z'' w'') f) :
    IsAdapted (C.refine z'' w'') f := by
  have hR : ((C.refine z' w').refine z'' w'').ring = (C.refine z'' w'').ring := by
    show localRing _ = localRing _
    rw [hT'.refine_model_eq]
  unfold IsAdapted IsMonomial IsUnitIn at hf ⊢
  rw [hR] at hf
  exact hf

variable {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ} {n : ℕ}
  {Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)}

/-- **Item LC4c-a.** Finitely many polynomials dominated along a key chain from level `i` down become adapted monomials after one toric refinement, once their chain constants and the key values `Q_j(x)` for `j ≤ i` are monomials. By induction on `i`: a refinement for all the digits along `Q_i` (the level below), then `exists_isAdapted_of_qAdicAbs`, and `IsToricRefinement.trans`. At level `0` the digits are the constants. -/
theorem ChainDom.exists_isAdapted {C' : Chart k κ}
    (hC' : IsMonomialChart (adjoinTuple L ![x]) C') (hQ : IsKeyChain L x n Q) (i : ℕ)
    (Ψ : Finset (Polynomial (HahnSeries ℝ κ))) (hΨ : ∀ F ∈ Ψ, ChainDom x Q i F)
    (hconst : ∀ F ∈ Ψ, ∀ c ∈ chainConstants Q i F, c ≠ 0 → IsMonomial C' c)
    (hmono : ∀ j : Fin (n + 1), (j : ℕ) ≤ i → IsMonomial C' ((Q j).eval x)) :
    ∃ (z' : Fin C'.r → HahnSeries ℝ κ) (w' : Fin C'.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C'.r) (Fin C'.r) ℕ),
      IsToricRefinement (adjoinTuple L ![x]) C' z' w' M ∧
      ∀ F ∈ Ψ, F.eval x ≠ 0 → IsAdapted (C'.refine z' w') (F.eval x) := by
  classical
  induction i generalizing C' Ψ with
  | zero =>
    refine exists_isAdapted_of_qAdicAbs hC' (hQ.monic 0) (hQ.natDegree_pos 0)
      (hmono 0 (by simp)) Ψ (fun F hF => by have h := hΨ F hF; rw [ChainDom] at h; exact h)
      fun F hF t ht h0 => ?_
    have hd : (qAdicDigit (Q 0) F t).natDegree = 0 := by
      have := natDegree_qAdicDigit_lt (hQ.monic 0) (hQ.natDegree_pos 0) F t
      rw [hQ.natDegree_zero] at this
      omega
    rw [eq_C_of_natDegree_eq_zero hd, eval_C] at h0 ⊢
    refine hconst F hF _ ?_ h0
    rw [chainConstants]
    exact Finset.mem_image.2 ⟨t, ht, rfl⟩
  | succ i ih =>
    set m : Fin (n + 1) := ⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hm
    have hΨ' : ∀ F ∈ Ψ, absVal (F.eval x) = qAdicAbs x (Q m) F ∧
        ∀ t, ChainDom x Q i (qAdicDigit (Q m) F t) := fun F hF => by
      have h := hΨ F hF
      rw [ChainDom] at h
      exact h
    set D : Finset (Polynomial (HahnSeries ℝ κ)) := Ψ.biUnion fun F =>
      (Finset.range (F.natDegree + 1)).image fun t => qAdicDigit (Q m) F t with hD
    have hDmem : ∀ F ∈ Ψ, ∀ t ∈ Finset.range (F.natDegree + 1), qAdicDigit (Q m) F t ∈ D :=
      fun F hF t ht => Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_image.2 ⟨t, ht, rfl⟩⟩
    obtain ⟨z₁, w₁, M₁, hT₁, had₁⟩ := ih (C' := C') hC' D
      (fun d hd => by
        obtain ⟨F, hF, hd⟩ := Finset.mem_biUnion.1 hd
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hd
        exact (hΨ' F hF).2 t)
      (fun d hd c hc h0 => by
        obtain ⟨F, hF, hd⟩ := Finset.mem_biUnion.1 hd
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hd
        refine hconst F hF c ?_ h0
        rw [chainConstants]
        exact Finset.mem_biUnion.2 ⟨t, ht, hc⟩)
      fun j hj => hmono j (Nat.le_succ_of_le hj)
    have hC₁ := hT₁.isMonomialChart hC'
    obtain ⟨z₂, w₂, M₂, hT₂, had₂⟩ := exists_isAdapted_of_qAdicAbs hC₁ (hQ.monic m)
      (hQ.natDegree_pos m) (hT₁.isMonomial hC' (hmono m (min_le_left _ _))) Ψ
      (fun F hF => (hΨ' F hF).1)
      fun F hF t ht h0 => (had₁ _ (hDmem F hF t ht) h0).1
    exact ⟨z₂, w₂, M₁ * M₂, hT₁.trans hT₂, fun F hF h0 =>
      isAdapted_refine_refine hT₂ (had₂ F hF h0)⟩

end Singularity.Charts
