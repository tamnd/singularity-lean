/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClosureFormFails

/-!
# The second level of `F_ex` is immediate, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Volume 9, Section 9.71 of the handbook. It proves the named statement `SecondLevelImmediate` of `Singularity.T5ExchangeFailureHahn` (Theorem 9.71.8, part 4): for each setting, the field `F = k(x, t₁, t₂)` is immediate over `E = k(x, t₁)`.

## Main results

* `orderTop_aeval_eq_of_lt_roots`: Kaplansky's lemma in `𝕄 = k((t^ℝ))`. If `ν(y - d) > ν(y - γ)` for each root `γ` of `P`, then `ν(P(d)) = ν(P(y))`.
* `exists_gam_of_mem_adjoin_simple`: if each non-zero `P(y)` has its value in `Γ`, then each non-zero element of `K(y)` has its value in `Γ`.
* `FexSetting.exists_gam_aeval_s`: each non-zero element of `K₀(sₙ)` has its value in `Γ`. This is Step 2 of the proof of Theorem 9.71.8.
* `FexSetting.exists_lt_rho`: each `γ` algebraic over `E` has `ν(t₂ - γ) < ρₙ` for some `n`. This is Step 5 of the proof of Theorem 9.71.8.
* `FexSetting.isImmediateOver_second` and `secondLevelImmediate_holds`: the named statement `SecondLevelImmediate` (Theorem 9.71.8, part 4).
* `exchangeFailureFieldExists_of_closureFormFails`: `ExchangeFailureFieldExists p` for a prime `p`, from `HahnAlgClosed` and the named statement `ClosureFormFails` (Theorem 9.71.9, part 4) only.
* `exchangeFailureFieldExists_of_threeClosureParts`: `ExchangeFailureFieldExists p` for a prime `p`, from `HahnAlgClosed` and the three named statements of `Singularity.Valuation.T5ClosureFormFails`: `FirstGeneratorInPowerField` (Theorem 9.71.9, part 7), `CriterionPartThree` (Theorem 9.11.3, part 3) and `FirstGeneratorTranscendental` (Theorem 9.71.9, part 4, first claim).

## The proof

This is Step 6 of the proof of Theorem 9.71.8. Let `Γ = ℤ + ℤ√2`, and let `ρₙ = ν(aₙ₊₁ - aₙ)`.

1. The residue part is free: the residue field of `𝕄` is `k`, and `k ⊆ E`.
2. Each value of `E` is the value of a monomial `t^g` with `g ∈ Γ`, and `t^g ∈ K₀ ⊆ E`. So it is sufficient to show that each non-zero `w ∈ F` has `ν(w) ∈ Γ`.
3. Let `P` be a polynomial over `K₀` with `P(sₙ) ≠ 0`. Each root `β` of `P` in `𝕄` is algebraic over `K₀`, so `ν(sₙ - β) < 1/Qₙ ≤ ν(sₙ - gₙ)` (`FexSetting.orderTop_s_sub_lt` and `FexData.le_orderTop_s_sub_gs`). Kaplansky's lemma gives `ν(P(sₙ)) = ν(P(gₙ))`, and `P(gₙ)` is a Hahn series with support in `Γ`. So each non-zero element of `K₀(sₙ)` has its value in `Γ`.
4. Let `γ` be algebraic over `E`. If `ν(t₂ - γ) ≥ ρₙ` for each `n`, then Step 4 (`FexSetting.s_mem_henselization`) puts each `sₙ` into `h(E(γ))`. This is false by the degrees of the tower (`FexSetting.exists_not_mem_henselization` and `towerDegree_holds`). So `ν(t₂ - γ) < ρₙ` for some `n`.
5. Let `P` be a polynomial over `E` with `P(t₂) ≠ 0`. Take `n` so large that `ν(t₂ - γ) < ρₙ = ν(t₂ - aₙ)` for each root `γ` of `P`. Kaplansky's lemma gives `ν(P(t₂)) = ν(P(aₙ))`. Since `E ⊆ K₀(sₙ)` and `aₙ ∈ K₀(sₙ)`, step 3 gives `ν(P(t₂)) ∈ Γ`. Since `F ⊆ E(t₂)`, each non-zero element of `F` has its value in `Γ`.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file alone.
* The named statement `ClosureFormFails` (Theorem 9.71.9, part 4) is not proved in this file. `Singularity.T5ExchangeFailureHahn.closureFormFails_of` reduces it to `FirstGeneratorInPowerField`, `CriterionPartThree` and `FirstGeneratorTranscendental`, and these three are not proved.
* `HahnAlgClosed` ([Kap42]) stays a hypothesis of `exchangeFailureFieldExists_of_closureFormFails` and `exchangeFailureFieldExists_of_threeClosureParts`. It is proved in `Singularity.T5HahnAlgClosed.hahnAlgClosed`.

## References

* The handbook, Volume 9, Section 9.71 (Setting 9.71.6 and Theorem 9.71.8).
* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5CoefficientCriterion T5RegimeANonempty

universe u

/-! ### Polynomials over a subfield of the Hahn field -/

section Polynomials

variable {k : Type*} [Field k]

/-- A root in `𝕄` of a polynomial over `K` is algebraic over `K`. -/
theorem isAlgebraic_of_mem_roots_hahn {K : Type*} [Field K] [Algebra K (HahnSeries ℝ k)]
    {P : K[X]} {γ : HahnSeries ℝ k} (h : γ ∈ (P.map (algebraMap K (HahnSeries ℝ k))).roots) :
    IsAlgebraic K γ := by
  obtain ⟨h0, hr⟩ := mem_roots'.1 h
  refine ⟨P, fun hP => h0 (by rw [hP, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  exact hr

/-- **Kaplansky's lemma in `𝕄`.** Let `P` be a polynomial over `K`. If `ν(y - γ) < ν(y - d)` for each root `γ` of `P` in `𝕄`, then `ν(P(d)) = ν(P(y))`. -/
theorem orderTop_aeval_eq_of_lt_roots [IsAlgClosed (HahnSeries ℝ k)] {K : Type*} [Field K]
    [Algebra K (HahnSeries ℝ k)] (P : K[X]) {y d : HahnSeries ℝ k}
    (h : ∀ γ ∈ (P.map (algebraMap K (HahnSeries ℝ k))).roots,
      (y - γ).orderTop < (y - d).orderTop) :
    (aeval d P).orderTop = (aeval y P).orderTop := by
  have hv := valuation_eval_eq_of_lt_roots (vsAlong k (RingHom.id (HahnSeries ℝ k))).valuation
    (P.map (algebraMap K (HahnSeries ℝ k))) (y := y) (z := d)
    fun γ hγ => (vsAlong_lt_iff (RingHom.id _) _ _).2 (h γ hγ)
  rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map]
  refine le_antisymm ?_ ?_
  · exact (vsAlong_le_iff (RingHom.id _) _ _).1 hv.ge
  · exact (vsAlong_le_iff (RingHom.id _) _ _).1 hv.le

/-- If `K ≤ M` and `y ∈ M`, then `P(y) ∈ M` for each polynomial `P` over `K`. -/
theorem aeval_mem_of_le_field {K M : IntermediateField k (HahnSeries ℝ k)} (hKM : K ≤ M)
    (P : K[X]) {y : HahnSeries ℝ k} (hy : y ∈ M) : aeval y P ∈ M := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hKM (P.coeff i).2) (pow_mem hy i)

/-- `P(y) ∈ K(y)` for each polynomial `P` over `K`. -/
theorem aeval_mem_adjoin_self {K : Type*} [Field K] [Algebra K (HahnSeries ℝ k)] (P : K[X])
    (y : HahnSeries ℝ k) : aeval y P ∈ K⟮y⟯ := by
  have h := SetLike.coe_mem (aeval (⟨y, mem_adjoin_simple_self K y⟩ : K⟮y⟯) P)
  rw [FexSetting.coe_aeval_mem] at h
  exact h

/-- **The values of `K(y)`.** If `ν(P(y)) ∈ Γ` for each polynomial `P` over `K` with `P(y) ≠ 0`, then `ν(w) ∈ Γ` for each non-zero `w ∈ K(y)`, since `w = r(y)/s(y)`. -/
theorem exists_gam_of_mem_adjoin_simple {K : Type*} [Field K] [Algebra K (HahnSeries ℝ k)]
    {y : HahnSeries ℝ k}
    (h : ∀ P : K[X], aeval y P ≠ 0 → ∃ g ∈ gam, (aeval y P).orderTop = (g : WithTop ℝ))
    {w : HahnSeries ℝ k} (hw : w ∈ K⟮y⟯) (hw0 : w ≠ 0) :
    ∃ g ∈ gam, w.orderTop = (g : WithTop ℝ) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K w).1 hw
  have hs : aeval y s ≠ 0 := fun h0 => hw0 (by rw [h0, div_zero])
  have hr : aeval y r ≠ 0 := fun h0 => hw0 (by rw [h0, zero_div])
  obtain ⟨g₁, hg₁, h₁⟩ := h r hr
  obtain ⟨g₂, hg₂, h₂⟩ := h s hs
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hw0)
  refine ⟨g₁ - g₂, sub_mem hg₁ hg₂, ?_⟩
  have hm : (aeval y r / aeval y s * aeval y s).orderTop =
      (aeval y r / aeval y s).orderTop + (aeval y s).orderTop := orderTop_mul _ _
  rw [div_mul_cancel₀ _ hs, h₁, h₂, ← hc, ← WithTop.coe_add, WithTop.coe_inj] at hm
  rw [← hc, WithTop.coe_inj]
  linarith

end Polynomials

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-! ### The fields `K₀(sₙ)` -/

/-- The series `gₙ = ∑ⱼ t^{εⱼ₊ₙ/Qₙ}` has support in `Γ`, since `Qₙ` divides `Qⱼ₊ₙ` and `εⱼ₊ₙ/Qⱼ₊ₙ ∈ Γ`. -/
theorem gs_mem_gamField (n : ℕ) : S.gs n ∈ gamField (k := k) := by
  refine mem_gamField fun g hg => ?_
  obtain ⟨j, rfl⟩ := support_seqSeries_subset (S.gs_mono n) _ hg
  show S.ε (j + n) / (Qn S.q₁ n : ℝ) ∈ gam
  obtain ⟨M, hM⟩ : ∃ M : ℕ, Qn S.q₁ (j + n) = Qn S.q₁ n * M := by
    refine ⟨∏ x ∈ Finset.range j, qn S.q₁ (n + x + 1), ?_⟩
    unfold Qn
    rw [add_comm j n]
    exact Finset.prod_range_add (fun i => qn S.q₁ (i + 1)) n j
  have hQ := (S.Qpos n).ne'
  have hM0 : (M : ℝ) ≠ 0 := by
    intro h
    have h' := S.Qpos (j + n)
    rw [hM, Nat.cast_mul, h, mul_zero] at h'
    exact lt_irrefl _ h'
  have h : S.ε (j + n) / (Qn S.q₁ n : ℝ) = M • (S.ε (j + n) / Qn S.q₁ (j + n)) := by
    rw [nsmul_eq_mul, hM, Nat.cast_mul]
    field_simp
  rw [h]
  exact AddSubgroup.nsmul_mem _ (S.ε_div_mem _) _

theorem kx_le_gamField : kx k ≤ gamField (k := k) :=
  adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact xM_mem_gamField i)

/-- `sₘ ∈ K₀(sₙ)` for `m ≤ n`, since `sₘ = Pₙ₋ₘ(sₙ)`. -/
theorem s_mem_adjoin {m n : ℕ} (h : m ≤ n) : S.s m ∈ (kx k)⟮S.s n⟯ := by
  have e := S.toFexData.aeval_SP_s (kx k) (xM_mem_kx 0) S.cn_mem_kx n (n - m) (Nat.sub_le n m)
  rw [Nat.sub_sub_self h] at e
  rw [← e]
  exact aeval_mem_adjoin_self _ _

theorem t₁_mem_adjoin (n : ℕ) : S.t₁ ∈ (kx k)⟮S.s n⟯ := by
  rw [← S.s_zero_eq]
  exact S.s_mem_adjoin (Nat.zero_le n)

theorem mn_mem_kx (j : ℕ) : mn k S.θ j ∈ kx k :=
  single_mem_of_mem_gam _ (xM_mem_kx 0) (xM_mem_kx 1)
    (AddSubgroup.sum_mem _ fun i _ => S.θ_mem (i + 1) (by omega))

/-- `aₙ = ∑_{j=1}^n mⱼ₋₁sⱼ ∈ K₀(sₙ)`. -/
theorem an_mem_adjoin (n : ℕ) : an k S.θ S.s n ∈ (kx k)⟮S.s n⟯ := by
  rw [an]
  refine sum_mem fun j hj => mul_mem ?_ (S.s_mem_adjoin (Finset.mem_range.1 hj))
  exact ((kx k)⟮S.s n⟯).algebraMap_mem ⟨_, S.mn_mem_kx j⟩

/-- The field `E = k(x, t₁)` as an intermediate field of `𝕄/k`. -/
noncomputable abbrev BM : IntermediateField k (HahnSeries ℝ k) :=
  (baseIn k S.Om S.x S.u₁).map S.ψ

/-- `E = K₀(t₁) ⊆ K₀(sₙ)`. -/
theorem BM_le_adjoin (n : ℕ) : S.BM ≤ ((kx k)⟮S.s n⟯).restrictScalars k := by
  rintro _ hb
  obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hb
  have h1 := S.coe_mem_of_mem_baseIn ha
  rw [mem_restrictScalars]
  exact adjoin_simple_le_iff.2 (S.t₁_mem_adjoin n) h1

theorem BM_le_F : S.BM ≤ S.F := by
  rintro _ hb
  obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hb
  obtain ⟨c, -, rfl⟩ := (mem_map _).1 ha
  exact c.2

/-- `F = k(x, t₁, t₂) ⊆ E(t₂)`. -/
theorem F_le_adjoin : S.F ≤ (adjoin S.BM {S.t₂}).restrictScalars k := by
  show adjoin k S.gens ≤ _
  refine adjoin_le_iff.2 fun y hy => ?_
  simp only [gens, Set.mem_insert_iff, Set.mem_range] at hy
  rw [SetLike.mem_coe, mem_restrictScalars]
  rcases hy with rfl | rfl | ⟨i, rfl⟩
  · exact mem_adjoin_simple_self _ _
  · exact (adjoin S.BM {S.t₂}).algebraMap_mem ⟨S.t₁, S.t₁_mem_map⟩
  · exact (adjoin S.BM {S.t₂}).algebraMap_mem ⟨xM k i, S.xM_mem_map i⟩

variable [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]

/-- **Step 2 of the proof of Theorem 9.71.8**: the values of `K₀(sₙ)` lie in `Γ`. Each root `β` of `P` is algebraic over `K₀`, so `ν(sₙ - β) < 1/Qₙ ≤ ν(sₙ - gₙ)`. Kaplansky's lemma gives `ν(P(sₙ)) = ν(P(gₙ))`, and `P(gₙ)` has support in `Γ`. -/
theorem exists_gam_aeval_s (n : ℕ) (P : (kx k)[X]) (hP : aeval (S.s n) P ≠ 0) :
    ∃ g ∈ gam, (aeval (S.s n) P).orderTop = (g : WithTop ℝ) := by
  have hK := orderTop_aeval_eq_of_lt_roots P (y := S.s n) (d := S.gs n) fun γ hγ =>
    (S.orderTop_s_sub_lt S.isFar n γ (isAlgebraic_of_mem_roots_hahn hγ)).trans_le
      (S.le_orderTop_s_sub_gs n)
  have hmem : aeval (S.gs n) P ∈ gamField (k := k) :=
    aeval_mem_of_le_field kx_le_gamField P (S.gs_mem_gamField n)
  have h0 : aeval (S.gs n) P ≠ 0 := fun h =>
    hP (by rw [← orderTop_eq_top, ← hK, h, orderTop_zero])
  rw [← hK]
  exact exists_orderTop_eq_of_mem_gamField hmem h0

theorem exists_gam_of_mem_adjoin_s (n : ℕ) {w : HahnSeries ℝ k} (hw : w ∈ (kx k)⟮S.s n⟯)
    (hw0 : w ≠ 0) : ∃ g ∈ gam, w.orderTop = (g : WithTop ℝ) :=
  exists_gam_of_mem_adjoin_simple (S.exists_gam_aeval_s n) hw hw0

omit [IsAlgClosed k] [IsAlgClosed (HahnSeries ℝ k)] in
theorem rho_mono {m n : ℕ} (h : m ≤ n) :
    (an k S.θ S.s (m + 1) - an k S.θ S.s m).orderTop ≤
      (an k S.θ S.s (n + 1) - an k S.θ S.s n).orderTop :=
  S.toFexData.strictMono_rho.monotone h

set_option synthInstance.maxHeartbeats 80000 in
/-- **Step 5 of the proof of Theorem 9.71.8.** Each `γ ∈ 𝕄` algebraic over `E = k(x, t₁)` has `ν(t₂ - γ) < ρₙ` for some `n`. Otherwise Step 4 puts each `sₙ` into `h(E(γ))`, against the degrees `[h(E)(sₙ) : h(E)] = Qₙ` of Theorem 9.71.8, part 1. -/
theorem exists_lt_rho (γ : HahnSeries ℝ k) (hγ : IsAlgebraic S.BM γ) :
    ∃ n, (S.t₂ - γ).orderTop < (an k S.θ S.s (n + 1) - an k S.θ S.s n).orderTop := by
  have hF : IsAlgebraic S.F γ := T1Perturbation.isAlgebraic_of_le S.BM_le_F hγ
  obtain ⟨a, rfl⟩ : ∃ a : S.Om, (a : HahnSeries ℝ k) = γ :=
    ⟨⟨γ, mem_algebraicClosure_iff.2 hF⟩, rfl⟩
  have ha : IsAlgebraic (baseIn k S.Om S.x S.u₁) a :=
    (show IsAlgebraic S.BM (algebraMap S.Om (HahnSeries ℝ k) a) from hγ).of_ringHom_of_comp_eq
      ((baseIn k S.Om S.x S.u₁).equivMap S.ψ).toRingHom (algebraMap S.Om (HahnSeries ℝ k))
      (AlgEquiv.surjective _) (algebraMap S.Om (HahnSeries ℝ k)).injective
      (RingHom.ext fun _ => rfl)
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  obtain ⟨n, hn⟩ := S.exists_not_mem_henselization (towerDegree_holds p k S) ha
  refine hn (S.s_mem_henselization le_sup_left
    ((le_sup_right : adjoin k {a} ≤ _) (mem_adjoin_simple_self k a)) (fun m => ?_) n)
  have h2 : (an k S.θ S.s (m + 1) - an k S.θ S.s m).orderTop ≤
      ((a : HahnSeries ℝ k) - S.t₂).orderTop := by
    rw [show ((a : HahnSeries ℝ k) - S.t₂).orderTop = (S.t₂ - (a : HahnSeries ℝ k)).orderTop by
      rw [← orderTop_neg, neg_sub]]
    exact hcon m
  exact le_orderTop_of_sub (y := S.t₂ - an k S.θ S.s m) (by rw [sub_sub_sub_cancel_right]; exact h2)
    (S.t₂_lim m).ge

/-- Step 5 for a finite set of elements algebraic over `E`, with one `n` for all of them. -/
theorem exists_lt_rho_finset (s : Finset (HahnSeries ℝ k)) (hs : ∀ γ ∈ s, IsAlgebraic S.BM γ) :
    ∃ n, ∀ γ ∈ s,
      (S.t₂ - γ).orderTop < (an k S.θ S.s (n + 1) - an k S.θ S.s n).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert γ s _ ih =>
    obtain ⟨n₁, h₁⟩ := S.exists_lt_rho γ (hs γ (Finset.mem_insert_self γ s))
    obtain ⟨n₂, h₂⟩ := ih fun β hβ => hs β (Finset.mem_insert_of_mem hβ)
    refine ⟨max n₁ n₂, fun β hβ => ?_⟩
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · exact h₁.trans_le (S.rho_mono (le_max_left _ _))
    · exact (h₂ β hβ).trans_le (S.rho_mono (le_max_right _ _))

/-- **Step 6 of the proof of Theorem 9.71.8, for a polynomial.** Let `P` be a polynomial over `E` with `P(t₂) ≠ 0`. Take `n` with `ν(t₂ - γ) < ρₙ = ν(t₂ - aₙ)` for each root `γ` of `P`. Kaplansky's lemma gives `ν(P(t₂)) = ν(P(aₙ))`, and `P(aₙ) ∈ K₀(sₙ)` has its value in `Γ`. -/
theorem exists_gam_aeval_t₂ (P : (S.BM)[X]) (hP : aeval S.t₂ P ≠ 0) :
    ∃ g ∈ gam, (aeval S.t₂ P).orderTop = (g : WithTop ℝ) := by
  classical
  obtain ⟨n, hn⟩ := S.exists_lt_rho_finset (P.map (algebraMap S.BM (HahnSeries ℝ k))).roots.toFinset
    fun γ hγ => isAlgebraic_of_mem_roots_hahn (Multiset.mem_toFinset.1 hγ)
  have hK := orderTop_aeval_eq_of_lt_roots P (y := S.t₂) (d := an k S.θ S.s n) fun γ hγ => by
    rw [S.t₂_lim n]
    exact hn γ (Multiset.mem_toFinset.2 hγ)
  have hmem : aeval (an k S.θ S.s n) P ∈ ((kx k)⟮S.s n⟯).restrictScalars k :=
    aeval_mem_of_le_field (S.BM_le_adjoin n) P ((mem_restrictScalars k).2 (S.an_mem_adjoin n))
  have h0 : aeval (an k S.θ S.s n) P ≠ 0 := fun h =>
    hP (by rw [← orderTop_eq_top, ← hK, h, orderTop_zero])
  rw [← hK]
  exact S.exists_gam_of_mem_adjoin_s n ((mem_restrictScalars k).1 hmem) h0

/-- **Step 6 of the proof of Theorem 9.71.8.** Each non-zero element of `F` has its value in `Γ`. -/
theorem exists_gam_of_mem_F {w : HahnSeries ℝ k} (hw : w ∈ S.F) (hw0 : w ≠ 0) :
    ∃ g ∈ gam, w.orderTop = (g : WithTop ℝ) :=
  exists_gam_of_mem_adjoin_simple S.exists_gam_aeval_t₂
    ((mem_restrictScalars k).1 (S.F_le_adjoin hw)) hw0

/-- **Theorem 9.71.8, part 4.** `F/E` is immediate, for `E = k(x, t₁)`. Each value of `F` lies in `Γ`, and it is the value of a monomial `t^g ∈ K₀ ⊆ E`. The residue field of `𝕄` is `k`. -/
theorem isImmediateOver_second :
    IsImmediateOver S.V (adjoin k (insert S.u₁ (Set.range S.x))) ⊤ := by
  constructor
  · intro z _
    by_cases h0 : z = 0
    · exact ⟨0, zero_mem _, by rw [h0]⟩
    have hz0 : (z : HahnSeries ℝ k) ≠ 0 := fun h => h0 (Subtype.ext h)
    obtain ⟨g, hg, hzg⟩ := S.exists_gam_of_mem_F z.2 hz0
    obtain ⟨c, hc, hcv⟩ := S.exists_single_mem hg
    have hle : adjoin k (Set.range S.x) ≤ adjoin k (insert S.u₁ (Set.range S.x)) :=
      adjoin_le_iff.2 fun _ hy => subset_adjoin k _ (Set.mem_insert_of_mem _ hy)
    refine ⟨c, hle hc, le_antisymm ?_ ?_⟩
    · rw [V_le_iff, hcv, hzg, orderTop_single_one]
    · rw [V_le_iff, hcv, hzg, orderTop_single_one]
  · intro z _ hz1
    refine ⟨algebraMap k S.F ((z : HahnSeries ℝ k).coeff 0), IntermediateField.algebraMap_mem _ _, ?_⟩
    rw [V, vsAlong_eq_one_iff] at hz1
    change (z : HahnSeries ℝ k).orderTop = 0 at hz1
    rw [V, ← map_one (vsAlong k (algebraMap S.F (HahnSeries ℝ k))).valuation, vsAlong_lt_iff,
      map_one, orderTop_one]
    change (0 : WithTop ℝ) < ((z : HahnSeries ℝ k) -
      algebraMap k (HahnSeries ℝ k) ((z : HahnSeries ℝ k).coeff 0)).orderTop
    rw [HahnSeries.algebraMap_apply]
    set w := (z : HahnSeries ℝ k)
    have hle : (0 : WithTop ℝ) ≤ (w - HahnSeries.C (algebraMap k k (w.coeff 0))).orderTop := by
      refine le_trans (le_min hz1.ge orderTop_single_le) min_orderTop_le_orderTop_sub
    refine lt_of_le_of_ne hle fun h => ?_
    have h2 := coeff_orderTop_ne h.symm
    rw [HahnSeries.coeff_sub] at h2
    exact h2 (by simp)

end FexSetting

/-- **Theorem 9.71.8, part 4.** The named statement `SecondLevelImmediate` holds. -/
theorem secondLevelImmediate_holds (p : ℕ) : SecondLevelImmediate.{u} p := by
  intro k _ _ _ _ S
  exact S.isImmediateOver_second

/-- **The field `F_ex` exists**, from `HahnAlgClosed` ([Kap42]) and one named statement: `ClosureFormFails` (Theorem 9.71.9, part 4). -/
theorem exchangeFailureFieldExists_of_closureFormFails {p : ℕ} (hp : p.Prime)
    (hH : HahnAlgClosed.{u}) (hC : ClosureFormFails.{u} p) : ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_secondLevelImmediate hp hH (secondLevelImmediate_holds p) hC

/-- **The field `F_ex` exists**, from `HahnAlgClosed` ([Kap42]) and three named statements: `FirstGeneratorInPowerField` (Theorem 9.71.9, part 7), `CriterionPartThree` (Theorem 9.11.3, part 3) and `FirstGeneratorTranscendental` (Theorem 9.71.9, part 4, first claim). Neither `SecondLevelImmediate` nor `ClosureFormFails` is a hypothesis. -/
theorem exchangeFailureFieldExists_of_threeClosureParts {p : ℕ} (hp : p.Prime)
    (hH : HahnAlgClosed.{u}) (h7 : FirstGeneratorInPowerField.{u} p)
    (h3 : CriterionPartThree.{u} p) (hT : FirstGeneratorTranscendental.{u} p) :
    ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_closureFormParts hp hH (secondLevelImmediate_holds p) h7 h3 hT

end T5ExchangeFailureHahn

end Singularity
