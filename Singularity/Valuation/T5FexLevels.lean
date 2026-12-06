/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailureParts

/-!
# The levels of the field `F_ex`, for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It builds the levels of the field `F_ex` of Setting 9.71.6 of the handbook, for `m = 2`, from Step 8 of the proof of Theorem 9.71.8. The level `n` has the elements `rₙ` and `bₙ = Pₙ(rₙ)`, the polynomial `Rₙ` with `Rₙ(rₙ) = t₂`, the additive polynomial `Dₙ = Rₙ - Rₙ(0)`, the group `Wₙ` of the roots of `Dₙ`, the field `Vₙ = K₀(rₙ)` and the field `Gₙ = F(rₙ)`. Here `K₀ = k(x₁, x₂)`.

## Main definitions

* `K0`: the field `K₀ = k(x₁, x₂)` inside `HahnSeries ℝ k`.
* `FexSetting.levelPoly`: the polynomial `Rₙ = ∑_{j<n} mⱼ Pₙ₋₁₋ⱼ` over `K₀`.
* `FexSetting.addMap`: the additive map `w ↦ ∑_{j<n} mⱼ Bₙ,ₙ₋₁₋ⱼ(w)`, so that `Rₙ(y + w) = Rₙ(y) + Dₙ(w)`.
* `FexSetting.addPoly`: the polynomial `Dₙ = Rₙ - Rₙ(0)` over `K₀`. Its value at `w` is the value of the additive map at `w`.
* `FexSetting.levelRoot`: the element `rₙ = sₙ + vₙ` of Step 8.
* `FexSetting.levelPoint`: the element `bₙ = Pₙ(rₙ)`.
* `FexSetting.levelField`: the field `Vₙ = K₀(rₙ)`.
* `FexSetting.levelExt`: the field `Gₙ = F(rₙ)` inside `Ω`.
* `FexSetting.levelRoots`: the set `Wₙ` of the roots of `Dₙ`.

## Main results

* `FexSetting.aeval_levelPoly_levelRoot`: `Rₙ(rₙ) = t₂` for `n ≥ 1`.
* `FexSetting.orderTop_levelRoot_sub`: `ν(rₙ - sₙ) = θₙ + σₙ₊₁`.
* `FexSetting.orderTop_t₁_sub_levelPoint`: `ν(t₁ - bₙ) = n + θₙ + σₙ₊₁` (Theorem 9.71.8, part 6).
* `FexSetting.U_le_levelField` and `FexSetting.levelPoint_mem_levelField`: `U = K₀(t₂) ⊆ Vₙ` and `bₙ ∈ Vₙ`.
* `FexSetting.isAlgebraic_levelRoot` and `FexSetting.levelRoot_mem_Om`: `rₙ` is algebraic over `U`, so it lies in `Ω`.
* `FexSetting.mem_levelRoots`: `w ∈ Wₙ` if and only if `Dₙ(w) = 0`.
* `FexSetting.aeval_levelPoly_add_root` and `FexSetting.aeval_SP_add_root`: for `w ∈ Wₙ`, `Rₙ(rₙ + w) = t₂` and `Pₙ(rₙ + w) = bₙ + Bₙ,ₙ(w)`. So `bₙ + Bₙ,ₙ(w)` are the conjugates of `bₙ` of Proposition 9.86.9, and `P(w) = Bₙ,ₙ(w)`.
* `FexSetting.t₂_sub_eq_addMap`: `t₂ - (Rₙ(0) + Dₙ(c)) = Dₙ(rₙ - c)`. This is the identity of Lemma 9.92.2.

## References

* The handbook, Volume 9, Section 9.71 (Setting 9.71.6 and Step 8 of the proof of Theorem 9.71.8), Section 9.86 (Proposition 9.86.9) and Section 9.92 (the Setting and Lemma 9.92.2).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5RegimeANonempty T5CoefficientCriterion

universe u

/-! ### The field `K₀ = k(x₁, x₂)` -/

section Base

variable (k : Type u) [Field k]

/-- The field `K₀ = k(x₁, x₂)` inside `HahnSeries ℝ k`. -/
noncomputable def K0 : IntermediateField k (HahnSeries ℝ k) :=
  adjoin k (Set.range (xM k))

theorem xM_mem_K0 (i : Fin 2) : xM k i ∈ K0 k := subset_adjoin k _ ⟨i, rfl⟩

theorem single_mem_K0 {g : ℝ} (hg : g ∈ gam) : single g (1 : k) ∈ K0 k :=
  single_mem_of_mem_gam _ (xM_mem_K0 k 0) (xM_mem_K0 k 1) hg

variable {k}

/-- The value of a polynomial over `K₀` at an element of an intermediate field `E ⊇ K₀` lies in `E`. -/
theorem aeval_mem_of_le {E : IntermediateField k (HahnSeries ℝ k)} (h : K0 k ≤ E)
    {y : HahnSeries ℝ k} (hy : y ∈ E) (P : (K0 k)[X]) : aeval y P ∈ E := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, IntermediateField.algebraMap_apply]
    exact mul_mem (h a.2) (pow_mem hy n)

end Base

namespace FexData

variable {p : ℕ} {k : Type u} [Field k] (D : FexData p k)

theorem cn_mem_K0 (i : ℕ) : cn k D.q₁ D.ε i ∈ K0 k := single_mem_K0 k (D.ε_div_mem (i - 1))

theorem mn_mem_K0 (j : ℕ) : mn k D.θ j ∈ K0 k :=
  single_mem_K0 k (AddSubgroup.sum_mem _ fun i _ => D.θ_mem (i + 1) (by omega))

end FexData

/-! ### The polynomial `Rₙ` and its additive part `Dₙ` -/

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

theorem K0_le_U : K0 k ≤ S.U :=
  adjoin_le_iff.2 ((Set.subset_insert _ _).trans (subset_adjoin k _))

/-- `ν(t₂ - aₙ) = ρₙ` is finite, so `t₂ ≠ aₙ`. -/
theorem t₂_ne_an [CharP k p] (n : ℕ) : S.t₂ ≠ an k S.θ S.s n := by
  intro h
  have hT := S.t₂_lim n
  rw [h, sub_self, orderTop_zero, S.toFexData.orderTop_an_succ_sub n] at hT
  exact WithTop.top_ne_coe hT

variable [CharP k p]

/-- The polynomial `Rₙ = ∑_{j<n} mⱼ Pₙ₋₁₋ⱼ` over `K₀` of Step 8 of the proof of Theorem 9.71.8. -/
noncomputable def levelPoly (n : ℕ) : (K0 k)[X] :=
  ∑ j ∈ Finset.range n, Polynomial.C (⟨mn k S.θ j, S.mn_mem_K0 j⟩ : K0 k) *
    S.toFexData.SP (K0 k) (xM_mem_K0 k 0) S.cn_mem_K0 n (n - 1 - j)

/-- The additive map `w ↦ ∑_{j<n} mⱼ Bₙ,ₙ₋₁₋ⱼ(w)`. It is the map `w ↦ Dₙ(w)`. -/
noncomputable def addMap (n : ℕ) : HahnSeries ℝ k →+ HahnSeries ℝ k :=
  ∑ j ∈ Finset.range n, (AddMonoidHom.mulLeft (mn k S.θ j)).comp (S.toFexData.Bop n (n - 1 - j))

theorem addMap_apply (n : ℕ) (w : HahnSeries ℝ k) :
    S.addMap n w = ∑ j ∈ Finset.range n, mn k S.θ j * S.toFexData.Bop n (n - 1 - j) w := by
  simp [addMap]

/-- `Rₙ(y + w) = Rₙ(y) + Dₙ(w)`. -/
theorem aeval_levelPoly_add (n : ℕ) (y w : HahnSeries ℝ k) :
    aeval (y + w) (S.levelPoly n) = aeval y (S.levelPoly n) + S.addMap n w := by
  simp only [levelPoly, map_sum, map_mul, aeval_C, IntermediateField.algebraMap_apply,
    FexData.aeval_SP_add, addMap_apply, mul_add, Finset.sum_add_distrib]

omit [CharP k p] in
/-- `Rₙ(sₙ) = aₙ`. -/
theorem aeval_levelPoly_s (n : ℕ) : aeval (S.s n) (S.levelPoly n) = an k S.θ S.s n := by
  simp only [levelPoly, map_sum, map_mul, aeval_C, IntermediateField.algebraMap_apply]
  rw [an]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [FexData.aeval_SP_s _ _ _ _ _ _ (by omega), show n - (n - 1 - j) = j + 1 by omega]

/-- The additive polynomial `Dₙ = Rₙ - Rₙ(0)` over `K₀`. -/
noncomputable def addPoly (n : ℕ) : (K0 k)[X] :=
  S.levelPoly n - Polynomial.C ((S.levelPoly n).coeff 0)

/-- `Rₙ(w) = Rₙ(0) + Dₙ(w)`. -/
theorem aeval_levelPoly_eq (n : ℕ) (w : HahnSeries ℝ k) :
    aeval w (S.levelPoly n) = aeval 0 (S.levelPoly n) + S.addMap n w := by
  rw [← S.aeval_levelPoly_add, zero_add]

/-- The value of `Dₙ` at `w` is the value of the additive map at `w`. -/
theorem aeval_addPoly (n : ℕ) (w : HahnSeries ℝ k) : aeval w (S.addPoly n) = S.addMap n w := by
  rw [addPoly, map_sub, aeval_C, coeff_zero_eq_aeval_zero', S.aeval_levelPoly_eq n w,
    add_sub_cancel_left]

/-! ### The root `rₙ` and the point `bₙ` -/

omit [CharP k p] in
/-- The value `β = θₙ + σₙ₊₁` satisfies `β > κₙ`, that is, `(qₙ - 1)β > 1`. -/
theorem one_lt_mul_level (n : ℕ) (hn : 1 ≤ n) :
    1 < ((qn S.q₁ n : ℝ) - 1) * (S.θ n + sig S.q₁ S.ε (n + 1)) := by
  have hq16 := S.sixteen_le_qn n
  have hκ := S.kap_lt_θ n hn
  have hσ := S.sig_pos (n + 1)
  have hne : (qn S.q₁ n : ℝ) - 1 ≠ 0 := by linarith
  have h1 : ((qn S.q₁ n : ℝ) - 1) * kap S.q₁ n = 1 := by
    rw [kap]
    field_simp
  have h2 := mul_lt_mul_of_pos_left (show kap S.q₁ n < S.θ n + sig S.q₁ S.ε (n + 1) by linarith)
    (show (0 : ℝ) < (qn S.q₁ n : ℝ) - 1 by linarith)
  linarith

omit [CharP k p] in
theorem level_pos (n : ℕ) (hn : 1 ≤ n) : 0 < S.θ n + sig S.q₁ S.ε (n + 1) := by
  linarith [S.kap_pos n, S.kap_lt_θ n hn, S.sig_pos (n + 1)]

/-- **Step 8 of the proof of Theorem 9.71.8.** For `n ≥ 1` there is `v` with `ν(v) = θₙ + σₙ₊₁` and `Dₙ(v) = t₂ - aₙ`. -/
theorem exists_levelShift (n : ℕ) (hn : 1 ≤ n) :
    ∃ v : HahnSeries ℝ k, v.orderTop = ((S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ) ∧
      S.addMap n v = S.t₂ - an k S.θ S.s n := by
  obtain ⟨μ, hμ⟩ : ∃ μ, ∑ i ∈ Finset.range (n - 1), S.θ (i + 1) = μ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, S.θ n + sig S.q₁ S.ε (n + 1) = β := ⟨_, rfl⟩
  have hβκ : 1 < ((qn S.q₁ n : ℝ) - 1) * β := hβ ▸ S.one_lt_mul_level n hn
  have hβ0 : 0 < β := hβ ▸ S.level_pos n hn
  have hsplit := Finset.sum_range_succ (fun i => S.θ (i + 1)) (n - 1)
  rw [Nat.sub_add_cancel hn, hμ] at hsplit
  have hT : (S.t₂ - an k S.θ S.s n).orderTop = ((μ + β : ℝ) : WithTop ℝ) := by
    rw [S.t₂_lim, S.toFexData.orderTop_an_succ_sub n, hsplit, ← hβ]
    congr 1
    ring
  have hm : mn k S.θ (n - 1) = single μ (1 : k) := by
    rw [mn, hμ]
  have hmm : mn k S.θ (n - 1) * single (-μ) (1 : k) = 1 := by
    rw [hm, single_mul_single, add_neg_cancel, mul_one, single_zero_one]
  let L : HahnSeries ℝ k →+ HahnSeries ℝ k :=
    (AddMonoidHom.mulLeft (single (-μ) (1 : k))).comp (S.toFexData.Nop n)
  have hL : ∀ (w : HahnSeries ℝ k) (c : ℝ), β ≤ c → (c : WithTop ℝ) ≤ w.orderTop →
      ((c + 1 / 2 : ℝ) : WithTop ℝ) ≤ (L w).orderTop := by
    intro w c hc hw
    have hc1 : 1 < ((qn S.q₁ n : ℝ) - 1) * c := by
      have hq16 := S.sixteen_le_qn n
      nlinarith
    have h := S.toFexData.le_orderTop_Nop n hc1 (by linarith) hw
    rw [hμ] at h
    change _ ≤ (single (-μ) (1 : k) * S.toFexData.Nop n w).orderTop
    rw [orderTop_mul, orderTop_single_one]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl h)
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]
    ring
  have hy₀ : (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop = (β : WithTop ℝ) := by
    rw [orderTop_mul, orderTop_single_one, hT, ← WithTop.coe_add, WithTop.coe_eq_coe]
    ring
  obtain ⟨v, hv, hvy⟩ := exists_add_map_eq L (by norm_num : (0 : ℝ) < 1 / 2) hL _ hy₀.ge
  have hvval : v.orderTop = (β : WithTop ℝ) := by
    have hlt : (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop <
        (v - single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)).orderTop := by
      rw [hy₀]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) hvy
    rw [← add_sub_cancel (single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n)) v,
      orderTop_add_eq_left hlt, hy₀]
  refine ⟨v, hβ ▸ hvval, ?_⟩
  have h1 : S.addMap n v = S.toFexData.Nop n v + mn k S.θ (n - 1) * v := by
    rw [addMap_apply, FexData.Nop_apply]
    have h := Finset.sum_range_succ (fun j => mn k S.θ j * S.toFexData.Bop n (n - 1 - j) v)
      (n - 1)
    rw [Nat.sub_add_cancel hn] at h
    rw [h, Nat.sub_self, FexData.Bop_zero]
  have h2 : v + single (-μ) (1 : k) * S.toFexData.Nop n v =
      single (-μ) (1 : k) * (S.t₂ - an k S.θ S.s n) := hv
  rw [h1]
  calc S.toFexData.Nop n v + mn k S.θ (n - 1) * v
      = mn k S.θ (n - 1) * (v + single (-μ) (1 : k) * S.toFexData.Nop n v) := by
        rw [mul_add, ← mul_assoc, hmm, one_mul, add_comm]
    _ = S.t₂ - an k S.θ S.s n := by rw [h2, ← mul_assoc, hmm, one_mul]

open Classical in
/-- The shift `vₙ = rₙ - sₙ` of Step 8, chosen by `exists_levelShift`. It is `0` for `n = 0`. -/
noncomputable def levelShift (n : ℕ) : HahnSeries ℝ k :=
  if h : 1 ≤ n then (S.exists_levelShift n h).choose else 0

theorem orderTop_levelShift {n : ℕ} (hn : 1 ≤ n) :
    (S.levelShift n).orderTop = ((S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ) := by
  simp only [levelShift, hn, ↓reduceDIte]
  exact (S.exists_levelShift n hn).choose_spec.1

theorem addMap_levelShift {n : ℕ} (hn : 1 ≤ n) :
    S.addMap n (S.levelShift n) = S.t₂ - an k S.θ S.s n := by
  simp only [levelShift, hn, ↓reduceDIte]
  exact (S.exists_levelShift n hn).choose_spec.2

/-- The element `rₙ = sₙ + vₙ` of Step 8 of the proof of Theorem 9.71.8. -/
noncomputable def levelRoot (n : ℕ) : HahnSeries ℝ k := S.s n + S.levelShift n

theorem orderTop_levelRoot_sub {n : ℕ} (hn : 1 ≤ n) :
    (S.levelRoot n - S.s n).orderTop = ((S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ) := by
  rw [levelRoot, add_sub_cancel_left, S.orderTop_levelShift hn]

/-- `Rₙ(rₙ) = t₂`. -/
theorem aeval_levelPoly_levelRoot {n : ℕ} (hn : 1 ≤ n) :
    aeval (S.levelRoot n) (S.levelPoly n) = S.t₂ := by
  rw [levelRoot, aeval_levelPoly_add, aeval_levelPoly_s, S.addMap_levelShift hn, add_sub_cancel]

/-- The element `bₙ = Pₙ(rₙ)`. -/
noncomputable def levelPoint (n : ℕ) : HahnSeries ℝ k :=
  aeval (S.levelRoot n) (S.toFexData.SP (K0 k) (xM_mem_K0 k 0) S.cn_mem_K0 n n)

theorem levelPoint_eq (n : ℕ) :
    S.levelPoint n = S.t₁ + S.toFexData.Bop n n (S.levelShift n) := by
  rw [levelPoint, levelRoot, FexData.aeval_SP_add, FexData.aeval_SP_s _ _ _ _ _ _ le_rfl,
    Nat.sub_self, S.s_zero]
  rfl

/-- **Theorem 9.71.8, part 6.** `ν(t₁ - bₙ) = n + θₙ + σₙ₊₁` for `n ≥ 1`. -/
theorem orderTop_t₁_sub_levelPoint {n : ℕ} (hn : 1 ≤ n) :
    (S.t₁ - S.levelPoint n).orderTop =
      ((n + S.θ n + sig S.q₁ S.ε (n + 1) : ℝ) : WithTop ℝ) := by
  rw [levelPoint_eq, sub_add_cancel_left, orderTop_neg,
    S.toFexData.orderTop_Bop n (S.one_lt_mul_level n hn) (S.level_pos n hn)
      (S.orderTop_levelShift hn) n, WithTop.coe_eq_coe]
  ring

/-! ### The fields `Vₙ = K₀(rₙ)` and `Gₙ = F(rₙ)` -/

/-- The field `Vₙ = K₀(rₙ)`. -/
noncomputable def levelField (n : ℕ) : IntermediateField k (HahnSeries ℝ k) :=
  adjoin k (insert (S.levelRoot n) (Set.range (xM k)))

theorem K0_le_levelField (n : ℕ) : K0 k ≤ S.levelField n :=
  adjoin_le_iff.2 ((Set.subset_insert _ _).trans (subset_adjoin k _))

theorem levelRoot_mem_levelField (n : ℕ) : S.levelRoot n ∈ S.levelField n :=
  subset_adjoin k _ (Set.mem_insert _ _)

theorem levelPoint_mem_levelField (n : ℕ) : S.levelPoint n ∈ S.levelField n :=
  aeval_mem_of_le (S.K0_le_levelField n) (S.levelRoot_mem_levelField n) _

/-- `U = K₀(t₂) ⊆ Vₙ` for `n ≥ 1`, since `t₂ = Rₙ(rₙ)`. -/
theorem U_le_levelField {n : ℕ} (hn : 1 ≤ n) : S.U ≤ S.levelField n := by
  refine adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨?_, ?_⟩)
  · rw [← S.aeval_levelPoly_levelRoot hn]
    exact aeval_mem_of_le (S.K0_le_levelField n) (S.levelRoot_mem_levelField n) _
  · rintro _ ⟨i, rfl⟩
    exact S.K0_le_levelField n (xM_mem_K0 k i)

/-- `rₙ` is a root of `Rₙ - t₂`, a non-zero polynomial over `U`. -/
theorem isAlgebraic_levelRoot {n : ℕ} (hn : 1 ≤ n) : IsAlgebraic S.U (S.levelRoot n) := by
  let f : K0 k →+* S.U := (IntermediateField.inclusion S.K0_le_U).toRingHom
  have hev : ∀ y : HahnSeries ℝ k, aeval y ((S.levelPoly n).map f) = aeval y (S.levelPoly n) :=
    fun y => by
      rw [aeval_def, eval₂_map]
      rfl
  refine ⟨(S.levelPoly n).map f - Polynomial.C ⟨S.t₂, S.t₂_mem_U⟩, fun h => ?_, ?_⟩
  · have h0 := congrArg (aeval (S.s n)) h
    rw [map_sub, hev, aeval_C, aeval_levelPoly_s, map_zero, IntermediateField.algebraMap_apply,
      sub_eq_zero] at h0
    exact S.t₂_ne_an n h0.symm
  · rw [map_sub, hev, aeval_C, S.aeval_levelPoly_levelRoot hn, IntermediateField.algebraMap_apply,
      sub_self]

theorem levelRoot_mem_Om {n : ℕ} (hn : 1 ≤ n) : S.levelRoot n ∈ S.Om :=
  mem_algebraicClosure_iff.2 (T1Perturbation.isAlgebraic_of_le S.U_le_F (S.isAlgebraic_levelRoot hn))

/-- The field `Gₙ = F(rₙ)` inside `Ω`. It is generated over `F` by the elements of `Ω` that are equal to `rₙ` in `HahnSeries ℝ k`. For `n ≥ 1` there is exactly one such element (`levelRoot_mem_Om`). -/
noncomputable def levelExt (n : ℕ) : IntermediateField S.F S.Om :=
  adjoin S.F {z : S.Om | (z : HahnSeries ℝ k) = S.levelRoot n}

theorem levelRoot_mem_levelExt {n : ℕ} (hn : 1 ≤ n) :
    (⟨S.levelRoot n, S.levelRoot_mem_Om hn⟩ : S.Om) ∈ S.levelExt n :=
  subset_adjoin S.F _ rfl

/-! ### The group `Wₙ` of the roots of `Dₙ` -/

/-- `Dₙ ≠ 0` for `n ≥ 1`, since `Dₙ(vₙ) = t₂ - aₙ ≠ 0`. -/
theorem map_addPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (S.addPoly n).map (algebraMap (K0 k) (HahnSeries ℝ k)) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (S.levelShift n)) h
  rw [eval_map_algebraMap, aeval_addPoly, S.addMap_levelShift hn, eval_zero, sub_eq_zero] at h0
  exact S.t₂_ne_an n h0

open Classical in
/-- The set `Wₙ` of the roots of `Dₙ` in `HahnSeries ℝ k`. -/
noncomputable def levelRoots (n : ℕ) : Finset (HahnSeries ℝ k) :=
  ((S.addPoly n).map (algebraMap (K0 k) (HahnSeries ℝ k))).roots.toFinset

open Classical in
theorem mem_levelRoots {n : ℕ} (hn : 1 ≤ n) {w : HahnSeries ℝ k} :
    w ∈ S.levelRoots n ↔ S.addMap n w = 0 := by
  rw [levelRoots, Multiset.mem_toFinset, mem_roots (S.map_addPoly_ne_zero hn), IsRoot.def,
    eval_map_algebraMap, aeval_addPoly]

/-- `Rₙ(rₙ + w) = t₂` for `w ∈ Wₙ`. -/
theorem aeval_levelPoly_add_root {n : ℕ} (hn : 1 ≤ n) {w : HahnSeries ℝ k}
    (hw : w ∈ S.levelRoots n) : aeval (S.levelRoot n + w) (S.levelPoly n) = S.t₂ := by
  rw [aeval_levelPoly_add, (S.mem_levelRoots hn).1 hw, add_zero, S.aeval_levelPoly_levelRoot hn]

/-- `Pₙ(rₙ + w) = bₙ + Bₙ,ₙ(w)`, so `P(w) = Bₙ,ₙ(w)` is the difference of two conjugates of `bₙ`. -/
theorem aeval_SP_add_root (n : ℕ) (w : HahnSeries ℝ k) :
    aeval (S.levelRoot n + w) (S.toFexData.SP (K0 k) (xM_mem_K0 k 0) S.cn_mem_K0 n n) =
      S.levelPoint n + S.toFexData.Bop n n w := by
  rw [FexData.aeval_SP_add]
  rfl

/-- `Dₙ(c) ∈ K₀` for `c ∈ K₀`. -/
theorem addMap_mem_K0 (n : ℕ) {c : HahnSeries ℝ k} (hc : c ∈ K0 k) : S.addMap n c ∈ K0 k := by
  rw [← aeval_addPoly]
  exact aeval_mem_of_le le_rfl hc _

omit [CharP k p] in
/-- `Rₙ(0) ∈ K₀`. -/
theorem aeval_zero_levelPoly_mem_K0 (n : ℕ) : aeval (0 : HahnSeries ℝ k) (S.levelPoly n) ∈ K0 k :=
  aeval_mem_of_le le_rfl (zero_mem _) _

/-- **The identity of Lemma 9.92.2.** `t₂ - (Rₙ(0) + Dₙ(c)) = Dₙ(rₙ - c)` for `n ≥ 1`. -/
theorem t₂_sub_eq_addMap {n : ℕ} (hn : 1 ≤ n) (c : HahnSeries ℝ k) :
    S.t₂ - (aeval 0 (S.levelPoly n) + S.addMap n c) = S.addMap n (S.levelRoot n - c) := by
  rw [← S.aeval_levelPoly_levelRoot hn, S.aeval_levelPoly_eq n (S.levelRoot n), map_sub]
  abel

end FexSetting

end T5ExchangeFailureHahn

end Singularity
