/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailureParts
import Singularity.Valuation.T5OneStep
import Singularity.Valuation.T1HenselExtension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Krasner lemma for the tower of `F_ex`, for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It proves Step 4 of the proof of Theorem 9.71.8 of Volume 9 of the handbook (the Krasner lemma for the tower) for the field `F_ex` of `Singularity.Valuation.T5ExchangeFailureHahn`. From it and from one smaller named statement, the degrees of the tower (Theorem 9.71.8, part 1), it proves the named statements `NoAlgebraicPointNear` (part 3) and `TowerInHenselization` (part 5).

## Main results

* `FexSetting.isAlgebraic_s` and `FexSetting.sO`: each root `sₙ` is algebraic over `k(x, t₁)`, so it lies in `Ω`.
* `FexSetting.s_mem_henselization`: **Step 4 of the proof of Theorem 9.71.8.** Let `N ⊇ E = k(x, t₁)` be a field in `Ω`, and let `α ∈ N` have `ν(α - aₙ) ≥ ρₙ = ν(aₙ₊₁ - aₙ)` for each `n`. Then `sₙ ∈ h(N)` for each `n`. The step from `n` to `n + 1` is Krasner's lemma for the polynomial `Aₙ₊₁(X) - (sₙ - cₙ₊₁)` over `h(N)`, with the root `sₙ₊₁` and the approximation `y = (α - aₙ)/mₙ`. The other roots are `sₙ₊₁ + w` with `w^{qₙ₊₁} = zw`, so `ν(w) = κₙ₊₁`, and `ν(y - sₙ₊₁) = ν(α - aₙ₊₁) - ν(mₙ) ≥ θₙ₊₁ + σₙ₊₂ > κₙ₊₁`.
* `FexSetting.rho_lt_three`: the radii `ρₙ` are less than `3`.
* `FexSetting.exists_not_mem_henselization`: if `[h(E)(sₙ) : h(E)] = Qₙ` for each `n`, then for each `a` algebraic over `E` some `sₙ` is not in `h(E(a))`. The field `h(E)(a)` is henselian and finite over `h(E)`, so it contains `h(E(a))`.
* `FexSetting.noAlgebraicPointNear_of` and `noAlgebraicPointNear_of_towerDegree`: **Theorem 9.71.8, part 3** (Step 5 of its proof), from the degrees. If `ν(t₂ - α) ≥ 3` for some `α` algebraic over `E`, then `ν(α - aₙ) ≥ ρₙ` for each `n`, so Step 4 puts each `sₙ` into `h(E(α))`.
* `FexSetting.towerInHenselization_of` and `towerInHenselization_of_towerDegree`: **Theorem 9.71.8, part 5** (Step 7 of its proof), from the degrees. Step 4 with `α = t₂` puts each `sₙ` into `F^h`.
* `exchangeFailureFieldExists_of_towerDegree`: `ExchangeFailureFieldExists` from `HahnAlgClosed`, `TowerDegree`, `SecondLevelImmediate` and `ClosureFormFails`.

## The named statement

* `TowerDegree p`: **Theorem 9.71.8, part 1, the degrees.** For each `n`, `[K⁽⁰⁾(sₙ) : K⁽⁰⁾] = Qₙ`, with `K⁽⁰⁾ = h(E)`. In the handbook `K⁽ⁿ⁾ = K⁽ⁿ⁻¹⁾(sₙ)`, so `K⁽ⁿ⁾ = K⁽⁰⁾(sₙ)`, and the statement is `[K⁽ⁿ⁾ : K⁽⁰⁾] = Qₙ`. Its proof in the handbook is Lemma 9.5.45 for each step of the tower. That lemma uses Lemma 9.5.44 (the transcendental approximation type) and the uniqueness of the extension of a valued embedding to the henselization. It is a definition of a proposition, not an axiom. It is not one of the refuted statements `SecondLevelExchange`, `AlgebraicTypeTermination` or `AlgebraicTypeTerminationCellFour`.

## What is not proved

* `TowerDegree` itself. `Singularity.Valuation.T5ExchangeFailureDegree` proves it from the smaller named statement `FirstLevelAlgebraicDistance` (`towerDegree_of_firstLevelAlgebraicDistance`).
* `SecondLevelImmediate` (Theorem 9.71.8, part 4) and `ClosureFormFails` (Theorem 9.71.9, part 4). `HahnAlgClosed` ([Kap42]) stays a hypothesis of the final theorem. It is proved in `Singularity.T5HahnAlgClosed.hahnAlgClosed`.

## References

* The handbook, Volume 9, Section 9.71 (Setting 9.71.6, Theorem 9.71.8, Steps 4, 5 and 7 of its proof) and Lemmas 9.5.27 and 9.5.45.
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure

universe u

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-! ### The tower in `Ω` -/

/-- The roots `sₙ` are algebraic over each field `B` that contains `x₁`, `x₂` and `t₁`. -/
theorem isAlgebraic_s (B : IntermediateField k (HahnSeries ℝ k)) (h0 : xM k 0 ∈ B)
    (h1 : xM k 1 ∈ B) (ht : S.t₁ ∈ B) (n : ℕ) : IsAlgebraic B (S.s n) := by
  induction n with
  | zero =>
    rw [S.s_zero]
    exact isAlgebraic_algebraMap (⟨S.t₁, ht⟩ : B)
  | succ n ih =>
    let K := algebraicClosure B (HahnSeries ℝ k)
    have hsK : S.s n ∈ K := mem_algebraicClosure_iff.2 ih
    have hzK : xM k 0 ∈ K := mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, h0⟩ : B))
    have hcK : cn k S.q₁ S.ε (n + 1) ∈ K := mem_algebraicClosure_iff.2
      (isAlgebraic_algebraMap (⟨_, single_mem_of_mem_gam B h0 h1 (S.ε_div_mem _)⟩ : B))
    have hq : 2 ≤ qn S.q₁ (n + 1) := le_trans (by norm_num) (S.le_q₁.trans (le_qn _ _))
    let g : K[X] := X ^ qn S.q₁ (n + 1) -
      (Polynomial.C ⟨xM k 0, hzK⟩ * X + Polynomial.C ⟨S.s n - cn k S.q₁ S.ε (n + 1), sub_mem hsK hcK⟩)
    have hmon : g.Monic := by
      have hq1 : 1 < qn S.q₁ (n + 1) := by omega
      exact monic_X_pow_sub (lt_of_le_of_lt degree_linear_le (by exact_mod_cast hq1))
    have hK : IsAlgebraic K (S.s (n + 1)) := by
      refine ⟨g, hmon.ne_zero, ?_⟩
      have h := S.s_root (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      have he : aeval (S.s (n + 1)) g = S.s (n + 1) ^ qn S.q₁ (n + 1) -
          (xM k 0 * S.s (n + 1) + (S.s n - cn k S.q₁ S.ε (n + 1))) := by
        simp only [g, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
        rfl
      rw [he]
      linear_combination h
    exact hK.restrictScalars B

theorem isAlgebraic_s_F (n : ℕ) : IsAlgebraic S.F (S.s n) :=
  S.isAlgebraic_s S.F (S.U_le_F (S.xM_mem_U 0)) (S.U_le_F (S.xM_mem_U 1)) S.u₁.2 n

/-- The root `sₙ` as an element of `Ω`. -/
noncomputable def sO (n : ℕ) : S.Om := ⟨S.s n, mem_algebraicClosure_iff.2 (S.isAlgebraic_s_F n)⟩

/-- The embedding of `Ω` into `𝕄` over `k`. -/
noncomputable abbrev ψ : S.Om →ₐ[k] HahnSeries ℝ k := (S.Om.val).restrictScalars k

theorem mem_map_ψ {N : IntermediateField k S.Om} {a : S.Om} :
    (a : HahnSeries ℝ k) ∈ N.map S.ψ ↔ a ∈ N := by
  refine ⟨fun h => ?_, fun h => (mem_map _).2 ⟨a, h, rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := (mem_map _).1 h
  have : b = a := Subtype.ext hba
  rwa [← this]

theorem t₁_mem_map : S.t₁ ∈ (baseIn k S.Om S.x S.u₁).map S.ψ :=
  (mem_map _).2 ⟨_, S.mem_baseIn S.u₁ (subset_adjoin k _ (Set.mem_insert _ _)), rfl⟩

theorem xM_mem_map (i : Fin 2) : xM k i ∈ (baseIn k S.Om S.x S.u₁).map S.ψ :=
  (mem_map _).2 ⟨_, S.mem_baseIn S.u₁ (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)), rfl⟩

/-- Each `sₙ` is algebraic over `E = k(x, t₁)`. -/
theorem isAlgebraic_sO (n : ℕ) : IsAlgebraic (baseIn k S.Om S.x S.u₁) (S.sO n) := by
  have h2 : IsAlgebraic ((baseIn k S.Om S.x S.u₁).map S.ψ)
      (algebraMap S.Om (HahnSeries ℝ k) (S.sO n)) :=
    S.isAlgebraic_s _ (S.xM_mem_map 0) (S.xM_mem_map 1) S.t₁_mem_map n
  exact h2.of_ringHom_of_comp_eq ((baseIn k S.Om S.x S.u₁).equivMap S.ψ).toRingHom
    (algebraMap S.Om (HahnSeries ℝ k)) (AlgEquiv.surjective _)
    (algebraMap S.Om (HahnSeries ℝ k)).injective (RingHom.ext fun _ => rfl)

theorem W_lt_iff (a b : S.Om) :
    S.W.valuation a < S.W.valuation b ↔
      (b : HahnSeries ℝ k).orderTop < (a : HahnSeries ℝ k).orderTop :=
  vsAlong_lt_iff _ a b

/-! ### Step 4: the Krasner lemma for the tower -/

variable [CharP k p]

set_option synthInstance.maxHeartbeats 80000 in
/-- **Step 4 of the proof of Theorem 9.71.8: the Krasner lemma for the tower** (Volume 9 of the handbook). Let `N` be a field in `Ω` that contains `E = k(x, t₁)`, and let `α ∈ N` have `ν(α - aₙ) ≥ ρₙ = ν(aₙ₊₁ - aₙ)` for each `n`. Then `sₙ ∈ h(N)` for each `n`. -/
theorem s_mem_henselization [IsAlgClosed (HahnSeries ℝ k)] {N : IntermediateField k S.Om}
    (hEN : baseIn k S.Om S.x S.u₁ ≤ N) {α : S.Om} (hα : α ∈ N)
    (hρ : ∀ n, (an k S.θ S.s (n + 1) - an k S.θ S.s n).orderTop ≤
      ((α : HahnSeries ℝ k) - an k S.θ S.s n).orderTop) (n : ℕ) :
    S.sO n ∈ henselization S.W.valuation N := by
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  set H := henselization S.W.valuation N with hHdef
  have hH : IsHenselianIn S.W.valuation H := (isHenselizationIn_henselization _ _).isHenselianIn
  have hNH : N ≤ H := (isHenselizationIn_henselization _ _).le
  set Hm := H.map S.ψ with hHm
  have hEH : ∀ {v : HahnSeries ℝ k}, v ∈ (baseIn k S.Om S.x S.u₁).map S.ψ → v ∈ Hm := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := (mem_map _).1 hv
    exact (mem_map _).2 ⟨b, hNH (hEN hb), rfl⟩
  have hx0 : xM k 0 ∈ Hm := hEH (S.xM_mem_map 0)
  have hx1 : xM k 1 ∈ Hm := hEH (S.xM_mem_map 1)
  have hsingle : ∀ {g : ℝ}, g ∈ gam → single g (1 : k) ∈ Hm := fun hg =>
    single_mem_of_mem_gam Hm hx0 hx1 hg
  have hmn : ∀ j, mn k S.θ j ∈ Hm := fun j =>
    hsingle (AddSubgroup.sum_mem _ fun i _ => S.θ_mem (i + 1) (by omega))
  have hαm : (α : HahnSeries ℝ k) ∈ Hm := S.mem_map_ψ.2 (hNH hα)
  suffices key : ∀ n, ∀ j ≤ n, S.s j ∈ Hm from S.mem_map_ψ.1 (key n n le_rfl)
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [Nat.le_zero.1 hj, S.s_zero]
    exact hEH S.t₁_mem_map
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · exact ih j (by omega)
    obtain rfl : j = n + 1 := le_antisymm hj hjn
    -- The data of the Krasner step.
    set μ := ∑ i ∈ Finset.range n, S.θ (i + 1) with hμ
    have hq2 : 2 ≤ qn S.q₁ (n + 1) := le_trans (by norm_num) (S.le_q₁.trans (le_qn _ _))
    have hmμ : mn k S.θ n = single μ (1 : k) := rfl
    have hmm : mn k S.θ n * single (-μ) (1 : k) = 1 := by
      rw [hmμ, single_mul_single, add_neg_cancel, mul_one, single_zero_one]
    have han : an k S.θ S.s n ∈ Hm :=
      sum_mem fun j hj => mul_mem (hmn j) (ih (j + 1) (by rw [Finset.mem_range] at hj; omega))
    have hcn : cn k S.q₁ S.ε (n + 1) ∈ Hm := hsingle (S.ε_div_mem _)
    have hsn : S.s n ∈ Hm := ih n le_rfl
    have hym : ((α : HahnSeries ℝ k) - an k S.θ S.s n) * single (-μ) (1 : k) ∈ Hm :=
      mul_mem (sub_mem hαm han) (hsingle (neg_mem (AddSubgroup.sum_mem _ fun i _ =>
        S.θ_mem (i + 1) (by omega))))
    obtain ⟨zO, hzO, hzOv⟩ := (mem_map _).1 hx0
    obtain ⟨bO, hbO, hbOv⟩ := (mem_map _).1 (sub_mem hsn hcn)
    obtain ⟨yO, hyO, hyOv⟩ := (mem_map _).1 hym
    change (zO : HahnSeries ℝ k) = _ at hzOv
    change (bO : HahnSeries ℝ k) = _ at hbOv
    change (yO : HahnSeries ℝ k) = _ at hyOv
    let g : H[X] := X ^ qn S.q₁ (n + 1) - (Polynomial.C ⟨zO, hzO⟩ * X + Polynomial.C ⟨bO, hbO⟩)
    have hcoe : ∀ η : S.Om, ((aeval η g : S.Om) : HahnSeries ℝ k) =
        (η : HahnSeries ℝ k) ^ qn S.q₁ (n + 1) - (xM k 0 * η + (S.s n - cn k S.q₁ S.ε (n + 1))) := by
      intro η
      have e : aeval η g = η ^ qn S.q₁ (n + 1) - (zO * η + bO) := by
        rw [aeval_def]
        simp only [g, eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
        rfl
      rw [e, ← hzOv, ← hbOv]
      norm_cast
    have hroot : ∀ η : S.Om, aeval η g = 0 ↔
        (η : HahnSeries ℝ k) ^ qn S.q₁ (n + 1) - (xM k 0 * η + (S.s n - cn k S.q₁ S.ε (n + 1))) = 0 := by
      intro η
      rw [← hcoe, ← ZeroMemClass.coe_zero S.Om, Subtype.ext_iff]
    have hη : aeval (S.sO (n + 1)) g = 0 := by
      rw [hroot]
      have h := S.s_root (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      change S.s (n + 1) ^ qn S.q₁ (n + 1) - (xM k 0 * S.s (n + 1) + (S.s n - cn k S.q₁ S.ε (n + 1))) = 0
      linear_combination h
    -- The polynomial is separable: its derivative is `-z`.
    have hsep : g.Separable := by
      have : CharP H p := charP_of_injective_algebraMap (algebraMap k H).injective p
      have hr : S.r ≠ 0 := by
        intro h
        have h16 := S.le_q₁
        rw [S.q₁_eq, h, pow_zero] at h16
        omega
      have hq0 : ((qn S.q₁ (n + 1) : ℕ) : H) = 0 := by
        rw [S.qn_succ_eq n]
        exact (CharP.cast_eq_zero_iff H p _).2 (dvd_pow_self p (by positivity))
      have hz0 : (⟨zO, hzO⟩ : H) ≠ 0 := by
        intro h
        have h' : (zO : HahnSeries ℝ k) = 0 := by
          have := congrArg (fun c : H => ((c : S.Om) : HahnSeries ℝ k)) h
          simpa using this
        rw [hzOv] at h'
        exact single_ne_zero one_ne_zero h'
      have hder : derivative g = -Polynomial.C ⟨zO, hzO⟩ := by
        simp only [g, derivative_sub, derivative_add, derivative_X_pow, derivative_mul, derivative_X,
          derivative_C, hq0, map_zero, zero_mul, add_zero, zero_sub, zero_add, mul_one]
      rw [separable_def, hder]
      exact isCoprime_one_right.of_isCoprime_of_dvd_right
        ((Polynomial.isUnit_C.2 (Ne.isUnit hz0)).neg.dvd)
    -- The Krasner condition.
    have hρn := hρ (n + 1)
    rw [S.toFexData.orderTop_an_succ_sub (n + 1), Finset.sum_range_succ, ← hμ] at hρn
    have hθ := S.kap_lt_θ (n + 1) (by omega)
    have hσ := S.sig_pos (n + 1 + 1)
    have hK : ∀ η' : S.Om, aeval η' g = 0 → η' ≠ S.sO (n + 1) →
        S.W.valuation (yO - S.sO (n + 1)) < S.W.valuation (η' - S.sO (n + 1)) := by
      intro η' hη' hne
      rw [W_lt_iff]
      have hη2 := (hroot η').1 hη'
      obtain ⟨w, hw⟩ : ∃ w : HahnSeries ℝ k, w = (η' : HahnSeries ℝ k) - S.s (n + 1) := ⟨_, rfl⟩
      have hcoeη : ((η' - S.sO (n + 1) : S.Om) : HahnSeries ℝ k) = w := by rw [hw]; rfl
      have hw0 : w ≠ 0 := by
        rw [hw]
        intro h
        exact hne (Subtype.ext (sub_eq_zero.1 h))
      have hη3 : (η' : HahnSeries ℝ k) = S.s (n + 1) + w := by rw [hw]; ring
      rw [hη3] at hη2
      have hs := S.s_root (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at hs
      have hwq : w ^ qn S.q₁ (n + 1) = xM k 0 * w := by
        have hfa := S.frob_add (n + 1) (S.s (n + 1)) w
        rw [hfa] at hη2
        linear_combination hη2 - hs
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hw0)
      have h1 := orderTop_pow_of_eq hc.symm (qn S.q₁ (n + 1))
      rw [hwq, orderTop_mul, FexData.orderTop_xM_zero, ← hc, ← WithTop.coe_add,
        WithTop.coe_eq_coe] at h1
      have hq16 : (2 : ℝ) ≤ qn S.q₁ (n + 1) := by exact_mod_cast hq2
      have hcκ : c = kap S.q₁ (n + 1) := by
        rw [kap, eq_div_iff (by linarith : (0 : ℝ) < (qn S.q₁ (n + 1) : ℝ) - 1).ne']
        linear_combination -h1
      rw [hcoeη, ← hc, hcκ]
      have hys : ((yO - S.sO (n + 1) : S.Om) : HahnSeries ℝ k) =
          ((α : HahnSeries ℝ k) - an k S.θ S.s (n + 1)) * single (-μ) (1 : k) := by
        have han1 : an k S.θ S.s (n + 1) = an k S.θ S.s n + mn k S.θ n * S.s (n + 1) :=
          Finset.sum_range_succ _ _
        change (yO : HahnSeries ℝ k) - S.s (n + 1) = _
        rw [hyOv, han1]
        linear_combination (S.s (n + 1)) * hmm
      rw [hys, orderTop_mul, orderTop_single_one]
      cases hv : ((α : HahnSeries ℝ k) - an k S.θ S.s (n + 1)).orderTop with
      | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe r =>
        rw [hv, WithTop.coe_le_coe] at hρn
        rw [← WithTop.coe_add, WithTop.coe_lt_coe]
        linarith
    have hmem := T5OneStep.mem_of_krasner_of_isHenselianIn S.W.valuation hH le_rfl hsep hη hyO hK
    exact S.mem_map_ψ.2 hmem


/-! ### The radii are bounded -/

omit [CharP k p] in
/-- `θₙ₊₁ < 2⁻ⁿ`, since `qₙ₊₁ ≥ 4 · 2ⁿ`. -/
theorem θ_lt_pow (i : ℕ) : S.θ (i + 1) < (1 / 2 : ℝ) ^ i := by
  have h := S.θ_lt (i + 1) (by omega)
  have hqN : 4 * 2 ^ i ≤ qn S.q₁ (i + 1) := by
    have h1 : 16 ^ (i + 1) ≤ qn S.q₁ (i + 1) := by
      rw [qn, Nat.add_sub_cancel]
      calc 16 ^ (i + 1) ≤ 16 ^ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self)
        _ ≤ S.q₁ ^ 2 ^ i := Nat.pow_le_pow_left S.le_q₁ _
    have h2 : 4 * 2 ^ i ≤ 16 ^ (i + 1) := by
      calc 4 * 2 ^ i ≤ 16 * 16 ^ i :=
            Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) i)
        _ = 16 ^ (i + 1) := by ring
    omega
  have hq : (4 * 2 ^ i : ℝ) ≤ qn S.q₁ (i + 1) := by exact_mod_cast hqN
  have h2i : (0 : ℝ) < 2 ^ i := by positivity
  have h1i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  rw [kap] at h
  have e1 : 1 / ((qn S.q₁ (i + 1) : ℝ) - 1) ≤ 1 / (3 * 2 ^ i) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have e2 : 1 / (qn S.q₁ (i + 1) : ℝ) ≤ 1 / (4 * 2 ^ i) :=
    one_div_le_one_div_of_le (by positivity) hq
  have e3 : 1 / (3 * 2 ^ i : ℝ) + 1 / (4 * 2 ^ i) < 1 / 2 ^ i := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) h2i]
    nlinarith
  rw [one_div_pow]
  linarith

/-- **The radii are bounded**: `ρₙ < 3` (Theorem 9.71.8, part 2, gives `ρ < 1/4`). -/
theorem rho_lt_three (n : ℕ) :
    (an k S.θ S.s (n + 1) - an k S.θ S.s n).orderTop < ((3 : ℝ) : WithTop ℝ) := by
  rw [S.toFexData.orderTop_an_succ_sub n, WithTop.coe_lt_coe]
  have h1 : ∑ i ∈ Finset.range n, S.θ (i + 1) ≤ 2 :=
    le_trans (Finset.sum_le_sum fun i _ => (S.θ_lt_pow i).le) (sum_geometric_two_le n)
  have h2 : sig S.q₁ S.ε (n + 1) < 1 := by
    rw [sig]
    exact lt_of_le_of_lt (div_le_self (S.ε_pos _).le (S.one_le_Qn _)) (S.ε_lt_one _)
  linarith

/-! ### Steps 5 and 7: the degrees of the tower -/

omit [CharP k p] in
/-- `n < Qₙ`, since each `qᵢ ≥ 2`. -/
theorem lt_Qn (n : ℕ) : n < Qn S.q₁ n := by
  induction n with
  | zero => simp [Qn]
  | succ n ih =>
    have hq : 2 ≤ qn S.q₁ (n + 1) := le_trans (by norm_num) (S.le_q₁.trans (le_qn _ _))
    rw [Qn, Finset.prod_range_succ, ← Qn]
    nlinarith

omit [CharP k p] in
/-- **The degrees give an element outside `h(E(a))`.** Assume `[h(E)(sₙ) : h(E)] = Qₙ` for each `n`. Let `a ∈ Ω` be algebraic over `E`. Then some `sₙ` is not in `h(E(a))`. The field `h(E)(a)` is henselian, since it is algebraic over the henselian field `h(E)`, and it contains `E(a)`. So it contains `h(E(a))`, and it is finite over `h(E)`. -/
theorem exists_not_mem_henselization [IsAlgClosed (HahnSeries ℝ k)]
    (hT : ∀ n, Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₁))
      (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₁)) {S.sO n}) = Qn S.q₁ n)
    {a : S.Om} (ha : IsAlgebraic (baseIn k S.Om S.x S.u₁) a) :
    ∃ n, S.sO n ∉ henselization S.W.valuation (baseIn k S.Om S.x S.u₁ ⊔ adjoin k {a}) := by
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  set E := baseIn k S.Om S.x S.u₁ with hEdef
  set hE := henselization S.W.valuation E with hhE
  have hEhE : E ≤ hE := (isHenselizationIn_henselization _ _).le
  have hint : IsIntegral hE a := (T1Perturbation.isAlgebraic_of_le hEhE ha).isIntegral
  have : FiniteDimensional hE (adjoin hE {a}) := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic hE (adjoin hE {a}) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank hE (adjoin hE {a}) < Qn S.q₁ n :=
    ⟨_, S.lt_Qn (Module.finrank hE (adjoin hE {a}))⟩
  refine ⟨n, fun hmem => ?_⟩
  have hL : IsHenselianIn S.W.valuation ((adjoin hE {a}).restrictScalars k) :=
    isHenselianIn_restrictScalars_of_isAlgebraic S.W.valuation
      (isHenselizationIn_henselization _ _).isHenselianIn _
  have hle : E ⊔ adjoin k {a} ≤ (adjoin hE {a}).restrictScalars k := by
    refine sup_le (fun c hc => ?_) ?_
    · exact (adjoin hE {a}).algebraMap_mem ⟨c, hEhE hc⟩
    · rw [adjoin_le_iff, Set.singleton_subset_iff]
      exact mem_adjoin_simple_self hE a
  have hmem' : S.sO n ∈ adjoin hE {a} :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hL hle hmem
  have hsub : adjoin hE {S.sO n} ≤ adjoin hE {a} := adjoin_simple_le_iff.2 hmem'
  have h1 := finrank_le_of_le_right hsub
  rw [hT n] at h1
  omega

/-- **Theorem 9.71.8, part 3** (Step 5 of its proof), from the degrees of the tower. `t₂ ∉ cl(t₁)`: each `α` algebraic over `E` has `ν(t₂ - α) < 3`. -/
theorem noAlgebraicPointNear_of [IsAlgClosed (HahnSeries ℝ k)]
    (hT : ∀ n, Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₁))
      (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₁)) {S.sO n}) = Qn S.q₁ n) :
    ¬ MemClosure S.W (baseIn k S.Om S.x S.u₁) (algebraMap S.F S.Om S.u₂) := by
  refine not_not.2 ⟨algebraMap S.F S.Om (S.x 0 ^ 3),
    (_root_.map_ne_zero _).2 (pow_ne_zero _ (S.x_ne_zero 0)), fun a ha => ?_⟩
  rw [W_le_iff]
  have hx : ((algebraMap S.F S.Om (S.x 0 ^ 3) : S.Om) : HahnSeries ℝ k).orderTop =
      ((3 : ℝ) : WithTop ℝ) := by
    rw [coe_algebraMap_Om, SubmonoidClass.coe_pow, coe_x]
    have h := orderTop_pow_of_eq (x := xM k 0) FexData.orderTop_xM_zero 3
    rw [Nat.cast_ofNat, mul_one] at h
    exact h
  rw [hx]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, hn⟩ := S.exists_not_mem_henselization hT ha
  refine hn (S.s_mem_henselization le_sup_left
    ((le_sup_right : adjoin k {a} ≤ _) (mem_adjoin_simple_self k a)) (fun m => ?_) n)
  have h1 : ((algebraMap S.F S.Om S.u₂ - a : S.Om) : HahnSeries ℝ k) =
      S.t₂ - (a : HahnSeries ℝ k) := rfl
  rw [h1] at hlt
  have h2 : (an k S.θ S.s (m + 1) - an k S.θ S.s m).orderTop ≤
      ((a : HahnSeries ℝ k) - S.t₂).orderTop := by
    rw [show ((a : HahnSeries ℝ k) - S.t₂).orderTop = (S.t₂ - (a : HahnSeries ℝ k)).orderTop by
      rw [← orderTop_neg, neg_sub]]
    exact ((S.rho_lt_three m).trans hlt).le
  exact le_orderTop_of_sub (y := S.t₂ - an k S.θ S.s m) (by rw [sub_sub_sub_cancel_right]; exact h2)
    (S.t₂_lim m).ge

/-- **Theorem 9.71.8, part 5** (Step 7 of its proof), from the degrees of the tower. Step 4 with `α = t₂` puts each `sₙ` into `F^h`, and for each `a` algebraic over `E` some `sₙ` is not in `h(E(a))`. -/
theorem towerInHenselization_of [IsAlgClosed (HahnSeries ℝ k)]
    (hT : ∀ n, Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₁))
      (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₁)) {S.sO n}) = Qn S.q₁ n) :
    IsAlgebraicPartInfinite k S.F S.W (baseIn k S.Om S.x S.u₁) := by
  intro a _ ha
  obtain ⟨n, hn⟩ := S.exists_not_mem_henselization hT ha
  have hle : baseIn k S.Om S.x S.u₁ ≤ (IsScalarTower.toAlgHom k S.F S.Om).fieldRange := by
    rintro _ hc
    obtain ⟨c, -, rfl⟩ := (mem_map _).1 hc
    exact ⟨c, rfl⟩
  exact ⟨S.sO n, S.s_mem_henselization hle ⟨S.u₂, rfl⟩ (fun m => (S.t₂_lim m).ge) n,
    S.isAlgebraic_sO n, hn⟩

end FexSetting

/-! ### The named statement and the reduction -/

/-- **Theorem 9.71.8, part 1, the degrees of the tower** (Volume 9 of the handbook). For each `n`, `[K⁽⁰⁾(sₙ) : K⁽⁰⁾] = Qₙ`, with `K⁽⁰⁾ = h(E)` and `E = k(x, t₁)`. Since `K⁽ⁿ⁾ = K⁽ⁿ⁻¹⁾(sₙ)`, this is `[K⁽ⁿ⁾ : K⁽⁰⁾] = Qₙ`. The handbook proves it with Lemma 9.5.45 for each step. This is a definition of a proposition, not an axiom. -/
def TowerDegree (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k) (n : ℕ),
    Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₁))
      (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₁)) {S.sO n}) = Qn S.q₁ n

/-- **Theorem 9.71.8, part 3, from the degrees of the tower.** -/
theorem noAlgebraicPointNear_of_towerDegree {p : ℕ} (hT : TowerDegree.{u} p) :
    NoAlgebraicPointNear.{u} p := by
  intro k _ _ _ _ S
  exact S.noAlgebraicPointNear_of (hT k S)

/-- **Theorem 9.71.8, part 5, from the degrees of the tower.** -/
theorem towerInHenselization_of_towerDegree {p : ℕ} (hT : TowerDegree.{u} p) :
    TowerInHenselization.{u} p := by
  intro k _ _ _ _ S
  exact S.towerInHenselization_of (hT k S)

/-- **The field `F_ex` exists**, from `HahnAlgClosed` ([Kap42]) and three named statements: `TowerDegree` (Theorem 9.71.8, part 1), `SecondLevelImmediate` (Theorem 9.71.8, part 4) and `ClosureFormFails` (Theorem 9.71.9, part 4). -/
theorem exchangeFailureFieldExists_of_towerDegree {p : ℕ} (hp : p.Prime) (hH : T5CoefficientCriterion.HahnAlgClosed.{u})
    (hT : TowerDegree.{u} p) (h4 : SecondLevelImmediate.{u} p) (hC : ClosureFormFails.{u} p) :
    ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists hp hH (noAlgebraicPointNear_of_towerDegree hT) h4
    (towerInHenselization_of_towerDegree hT) hC

end T5ExchangeFailureHahn

end Singularity
