/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CaseBField

/-!
# Target T5: the proof of Case B for every prime (Theorem 9.41.4)

This module is part of Target T5 (issue #678), Part T5-R. It proves Theorem 9.41.4 of the handbook: under (H0) and (H2), for every prime `p` and every admissible group `Δ`, the field `L_Δ` has Case B. This is `CaseBEveryPrimeStatement p` of `Singularity.T5CaseBEveryPrime`.

We work in `M = HahnSeries ℝ k` with the valuation `ν = HahnSeries.orderTop`.

## The route

The handbook gets the strict chain of the values `κ_i = ν(F^{[i]}(Z))` from Lemma 9.41.2, which needs the defect formula. Here we get the chain by induction on the degree. The main step (Steps 2 to 5 of the proof of Theorem 9.41.4) shows: if the chain holds for the Hasse derivatives `G^{[i]}` with `i ≥ 1`, then `ν(G(Z)) < ν(G^{[1]}(Z))`, and some `d ∈ L_Δ` has `ν(G(Z) - d) ∉ Δ`. The first claim is the missing link of the chain for `G`. So Lemma 9.41.2 is not used.

## Main definitions

* `comp Δ s y`: the component `∑_{g ∈ Δ} y_{g+s} u^g` of `y` at the shift `s`.
* `shGroup b p hΓ`: the group `Δ' = Δ + (1/p)Γ₀`, the union of the cosets `g_τ/p + Δ`.
* `tail p hδ a M`: the tail `w_M = Z - Z_M` of `Z`.

## Main results

* `sum_comp`: **Lemma 9.41.1, part 2, the decomposition.** Every `y ∈ H'_Δ` is `∑_τ u^{g_τ/p} y_τ` with the components `y_τ = comp Δ (g_τ/p) y ∈ H_Δ`.
* `distGE_of_finite`: if `f ∈ H_Δ` has only finitely many support points below each `r < D`, then `D(f) ≥ D`.
* `distNA_comp_tail`: **Lemma 9.41.1, part 7, for the series `T_ρ` of Step 1.** The component of a tail of `Z` at a recurring class `σ ≠ 0` has the distance `-g_σ/p`, and it is not attained.
* `comp_tail_eq_zero`: the component of a late tail at a class that does not recur is `0`.
* `comp_zero_mem_HD` and `distGE_comp_zero`: **Lemma 9.41.1, part 8.** The component `W_0` of `Z` at the class `0` lies in `H`, and `D(W_0) ≥ 0`.
* `main_step`: **Steps 2 to 5 of the proof of Theorem 9.41.4.**
* `chain`: the induction on the degree.
* `caseBAt_LD` and `caseBEveryPrimeStatement`: **Theorem 9.41.4.**
* `mem_of_pow_mem_LD` and `exists_orderTop_not_mem_LD`: **Corollary 9.41.5, parts 2 and 1**, with no named hypothesis.

## What is not proved

* Lemma 9.41.2 (`FarFromLowDegreeStatement`) is not proved. The proof of Theorem 9.41.4 here does not use it.
* Target T5 is not proved.

## References

* The handbook, Section 9.41 (Lemma 9.41.1 and Theorem 9.41.4) and Section 9.33.
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5CaseBProof

open Set Filter Topology HahnSeries
open scoped Polynomial
open Polynomial (hasseDeriv hasseDeriv_coeff hasseDeriv_comp natDegree_hasseDeriv_le
  le_natDegree_of_ne_zero leadingCoeff_ne_zero)
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn Singularity.T5RegimeANonempty
  Singularity.T5HenselInClosure Singularity.T5CaseBDistances Singularity.T5CaseBEveryPrime
  Singularity.T5CaseBField Singularity.T5FrobeniusTranscendence

variable {k : Type*} [Field k]

/-! ### Components -/

section Comp

open scoped Classical in
/-- The component of `y` at the shift `s`: the series `∑_{g ∈ Δ} y_{g+s} u^g`. -/
noncomputable def comp (Δ : AddSubgroup ℝ) (s : ℝ) (y : HahnSeries ℝ k) : HahnSeries ℝ k where
  coeff g := if g ∈ Δ then y.coeff (g + s) else 0
  isPWO_support' := by
    refine (y.isPWO_support.image_of_monotone (f := fun g => g - s)
      fun _ _ h => sub_le_sub_right h s).mono ?_
    intro g hg
    rw [Function.mem_support] at hg
    split_ifs at hg with h
    · exact ⟨g + s, hg, add_sub_cancel_right g s⟩
    · exact absurd rfl hg

open scoped Classical in
theorem coeff_comp (Δ : AddSubgroup ℝ) (s : ℝ) (y : HahnSeries ℝ k) (g : ℝ) :
    (comp Δ s y).coeff g = if g ∈ Δ then y.coeff (g + s) else 0 :=
  rfl

theorem comp_mem_HD (Δ : AddSubgroup ℝ) (s : ℝ) (y : HahnSeries ℝ k) : comp Δ s y ∈ HD k Δ := by
  intro g hg
  rw [mem_support, coeff_comp] at hg
  split_ifs at hg with h
  · exact h
  · exact absurd rfl hg

/-- **Lemma 9.41.1, part 2, the values of the components.** If `ν(y) ≥ c`, then the component at the shift `s` has a value at least `c - s`. -/
theorem coe_le_orderTop_comp {Δ : AddSubgroup ℝ} {s c : ℝ} {y : HahnSeries ℝ k}
    (h : (c : WithTop ℝ) ≤ y.orderTop) : ((c - s : ℝ) : WithTop ℝ) ≤ (comp Δ s y).orderTop :=
  coe_le_orderTop_of_coeff fun g hg => by
    rw [coeff_comp]
    split_ifs
    · exact coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) h)
    · rfl

theorem HD_mono {Δ Δ' : AddSubgroup ℝ} (h : Δ ≤ Δ') : HD k Δ ≤ HD k Δ' :=
  fun _ hx => mem_HD.2 fun _ hg => h (mem_HD.1 hx hg)

variable {Γ₀ : AddSubgroup ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ Γ₀)
  (p : ℕ) [NeZero p]

/-- The group `Δ' = Δ + (1/p)Γ₀`: the union of the cosets `g_τ/p + Δ`. -/
def shGroup {Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) : AddSubgroup ℝ where
  carrier := {g | ∃ τ : ι → ZMod p, g - sh b p τ ∈ Δ}
  zero_mem' := ⟨0, by rw [sh_zero, sub_zero]; exact zero_mem Δ⟩
  add_mem' := by
    intro g h hg hh
    obtain ⟨τ, hτ⟩ := hg
    obtain ⟨σ, hσ⟩ := hh
    refine ⟨τ + σ, ?_⟩
    have := add_mem (add_mem hτ hσ) (hΓ (sh_add_sub_mem b p τ σ))
    convert this using 1
    ring
  neg_mem' := by
    intro g hg
    obtain ⟨τ, hτ⟩ := hg
    refine ⟨-τ, ?_⟩
    have h := hΓ (sh_add_sub_mem b p τ (-τ))
    rw [add_neg_cancel, sh_zero, sub_zero] at h
    have := sub_mem (neg_mem hτ) h
    convert this using 1
    ring

omit [DecidableEq ι] in
theorem le_shGroup {Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) : Δ ≤ shGroup b p hΓ :=
  fun g hg => ⟨0, by rw [sh_zero, sub_zero]; exact hg⟩

omit [DecidableEq ι] in
theorem div_mem_shGroup {Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) {g : ℝ} (hg : g ∈ Γ₀) :
    g / p ∈ shGroup b p hΓ := by
  obtain ⟨τ, hτ⟩ := exists_sh b p g hg
  exact ⟨τ, hΓ hτ⟩

/-- **Lemma 9.41.1, part 2, the decomposition.** Every `y ∈ H'_Δ` is `∑_τ u^{g_τ/p} y_τ`, with the components `y_τ ∈ H_Δ` at the shifts `g_τ/p`. -/
theorem sum_comp {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {y : HahnSeries ℝ k}
    (hy : y ∈ HD k (shGroup b p hΔ.1)) :
    y = ∑ τ, single (sh b p τ) (1 : k) * comp Δ (sh b p τ) y := by
  classical
  ext g
  rw [coeff_sum]
  simp only [coeff_single_mul, one_mul, coeff_comp, sub_add_cancel]
  by_cases hg : y.coeff g = 0
  · rw [hg]
    simp
  obtain ⟨τ0, hτ0⟩ := hy ((mem_support y g).2 hg)
  rw [Finset.sum_eq_single τ0 (fun τ _ hτ => ?_) (fun h => absurd (Finset.mem_univ τ0) h),
    ite_eq_left hτ0]
  rw [ite_eq_right]
  intro hmem
  apply sh_sub_not_mem b p hΔ (Ne.symm hτ)
  have := sub_mem hmem hτ0
  rwa [sub_sub_sub_cancel_left] at this

end Comp

/-! ### Distances of components -/

section Dist

variable {F : Subfield (HahnSeries ℝ k)} {Δ : AddSubgroup ℝ}

/-- **Lemma 9.41.1, part 8, the general form.** If `f ∈ H_Δ` has only finitely many support points below each `r < D`, then `D(f) ≥ D`: the finite truncations of `f` lie in `K_Δ`. -/
theorem distGE_of_finite (hK : KD k Δ ≤ F) {f : HahnSeries ℝ k} (hf : f ∈ HD k Δ) {D : ℝ}
    (hfin : ∀ r < D, {g | g ∈ f.support ∧ g ≤ r}.Finite) : DistGE F f D := by
  classical
  intro r hr
  have hfin' := hfin ((r + D) / 2) (by linarith)
  refine ⟨∑ g ∈ hfin'.toFinset, single g (f.coeff g),
    sum_mem fun g hg => hK (single_mem_KD (hf ((hfin'.mem_toFinset).1 hg).1) _), ?_⟩
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith : r < (r + D) / 2))
    (coe_le_orderTop_of_coeff fun g hg => ?_)
  rw [coeff_sub, coeff_sum]
  simp only [coeff_single]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · exact sub_self _
  · rw [sub_zero]
    by_contra hc
    exact h ((hfin'.mem_toFinset).2 ⟨(mem_support f g).2 hc, hg.le⟩)

/-- **Lemma 9.41.1, part 7, the general form.** Let `f ∈ H_Δ` have only finitely many support points below each `r < α`, and let a strictly increasing sequence of support points tend to `α ∉ Δ`. If `K_Δ ⊆ F` and every element of `F` has a good support, then `D(f) = α`, and it is not attained. -/
theorem distNA_of_seq (hK : KD k Δ ≤ F) (hG : F ≤ goodSub k Δ) {f : HahnSeries ℝ k}
    (hf : f ∈ HD k Δ) {α : ℝ} (hαΔ : α ∉ Δ)
    (hfin : ∀ r < α, {g | g ∈ f.support ∧ g ≤ r}.Finite) {e : ℕ → ℝ} (he : StrictMono e)
    (hsupp : ∀ j, f.coeff (e j) ≠ 0) (hlim : Tendsto e atTop (𝓝 α)) : DistNA F f α := by
  refine ⟨fun d hd => ?_, distGE_of_finite hK hf hfin⟩
  rw [← not_le]
  intro hle
  have hsupp' : ∀ j, e j ∈ d.support := by
    intro j
    have hlt : e j < α :=
      lt_of_lt_of_le (he (Nat.lt_succ_self j)) (he.monotone.ge_of_tendsto hlim (j + 1))
    have h0 : (f - d).coeff (e j) = 0 :=
      coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hlt) hle)
    rw [coeff_sub, sub_eq_zero] at h0
    rw [mem_support, ← h0]
    exact hsupp j
  exact hαΔ (mem_of_good_of_monotone ((isSupportClass_good Δ).mem_subfield.1 (hG hd))
    he.monotone hsupp' hlim)

/-- A finite sum of terms with distances greater than `D` has a distance greater than `D`. -/
theorem exists_distGE_sum {κ : Type*} (s : Finset κ) (f : κ → HahnSeries ℝ k) {D : ℝ}
    (h : ∀ i ∈ s, ∃ D', D < D' ∧ DistGE F (f i) D') :
    ∃ D', D < D' ∧ DistGE F (∑ i ∈ s, f i) D' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D + 1, by linarith, by rw [Finset.sum_empty]; exact distGE_of_mem (zero_mem F) _⟩
  | insert a s ha ih =>
    obtain ⟨D1, h1, hd1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨D2, h2, hd2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min D1 D2, lt_min h1 h2, ?_⟩
    rw [Finset.sum_insert ha]
    exact (hd1.mono (min_le_left _ _)).add (hd2.mono (min_le_right _ _))

theorem mem_goodSub_mono {Γ : AddSubgroup ℝ} (h : Γ ≤ Δ) {x : HahnSeries ℝ k}
    (hx : x ∈ goodSub k Γ) : x ∈ goodSub k Δ := by
  have hg := (isSupportClass_good Γ).mem_subfield.1 hx
  exact (isSupportClass_good Δ).mem_subfield.2 ⟨fun g hg' => h (hg.1 hg'), fun α hα => h (hg.2 α hα)⟩

end Dist

/-! ### Tails of `Z` (the series `T_ρ` of Step 1) -/

section Tail

variable {p : ℕ} [Fact p.Prime] {Γ₀ : AddSubgroup ℝ} {δ : ℕ → ℝ}

variable (p) in
/-- The tail `w_M = Z - Z_M = ∑_{n ≥ M} aₙ u^{-δₙ/p}` of `Z`. -/
noncomputable def tail (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (M : ℕ) : HahnSeries ℝ k :=
  rootSeries hδ (Fact.out : p.Prime).pos a - headSum (fun n => -(δ n / p)) a M

theorem coeff_tail (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (M n : ℕ) :
    (tail p hδ a M).coeff (-(δ n / p)) = if M ≤ n then a n else 0 := by
  rw [tail, coeff_sub, coeff_rootSeries, coeff_headSum (strictMono_neg_div hδ (Fact.out : p.Prime).pos)]
  by_cases h : M ≤ n
  · rw [ite_eq_right (not_lt.2 h), ite_eq_left h, sub_zero]
  · rw [ite_eq_left (not_le.1 h), ite_eq_right h, sub_self]

theorem coeff_tail_of_not_mem (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (M : ℕ) {g : ℝ}
    (hg : g ∉ range fun n => -(δ n / p)) : (tail p hδ a M).coeff g = 0 := by
  rw [tail, coeff_sub, rootSeries, coeff_seqSeries_of_not_mem _ a hg,
    coeff_headSum_of_not_mem a M hg, sub_zero]

theorem coe_le_orderTop_tail (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (M : ℕ) :
    ((-(δ M / p) : ℝ) : WithTop ℝ) ≤ (tail p hδ a M).orderTop :=
  coe_le_orderTop_of_coeff fun _ hg =>
    coeff_sub_headSum (strictMono_neg_div hδ (Fact.out : p.Prime).pos) a M hg

omit [Fact p.Prime] in
/-- The partial sum `Z_M` lies in `L'_Δ`. -/
theorem headSum_mem_LPD {Δ : AddSubgroup ℝ} (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (M : ℕ)
    (Y : HahnSeries ℝ k) : headSum (fun n => -(δ n / p)) a M ∈ LPD k Γ₀ Δ p Y := by
  simp only [headSum]
  refine sum_mem fun n _ => ?_
  have h : single (-(δ n / p)) (a n) = HahnSeries.C (a n) * single (-δ n / p) (1 : k) := by
    rw [neg_div, C_apply, single_mul_single, zero_add, mul_one]
  rw [h]
  exact mul_mem (LD_le_LPD _ _ _ _ (KD_le_henselization (C_mem_KD _)))
    (Subfield.subset_closure (Or.inr ⟨-δ n, neg_mem (hδ.mem n), rfl⟩))

/-- The component of a tail at the shift `s` is `0` when no late term of `Z` lies in the coset `s + Δ`. -/
theorem comp_tail_eq_zero (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (Δ : AddSubgroup ℝ) (s : ℝ)
    (M : ℕ) (hM : ∀ n, M ≤ n → -(δ n / p) - s ∉ Δ) : comp Δ s (tail p hδ a M) = 0 := by
  ext g
  rw [coeff_comp, coeff_zero]
  split_ifs with hg
  · by_cases hr : g + s ∈ range fun n => -(δ n / p)
    · obtain ⟨n, hn⟩ := hr
      simp only at hn
      rw [← hn, coeff_tail, ite_eq_right]
      intro hMn
      exact hM n hMn (by rw [hn, add_sub_cancel_right]; exact hg)
    · exact coeff_tail_of_not_mem hδ a M hr
  · rfl

/-- The component of a tail of `Z` at the shift `s` has only finitely many support points below each `r < -s`, because `δₙ → 0`. -/
theorem finite_support_comp_tail (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (Δ : AddSubgroup ℝ)
    (s : ℝ) (M : ℕ) {r : ℝ} (hr : r < -s) :
    {g | g ∈ (comp Δ s (tail p hδ a M)).support ∧ g ≤ r}.Finite := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : 0 < -(p : ℝ) * (r + s) := by nlinarith
  refine ((hδ.finite_le hc).image fun n => -(δ n / p) - s).subset ?_
  rintro g ⟨hg, hgr⟩
  rw [mem_support, coeff_comp] at hg
  split_ifs at hg with hgΔ
  · by_cases hr' : g + s ∈ range fun n => -(δ n / p)
    · obtain ⟨n, hn⟩ := hr'
      simp only at hn
      refine ⟨n, ?_, show -(δ n / p) - s = g by linarith⟩
      show -(p : ℝ) * (r + s) ≤ δ n
      have h1 : -(r + s) ≤ δ n / p := by linarith
      have h2 := (le_div_iff₀ hp0).1 h1
      linarith
    · exact absurd (coeff_tail_of_not_mem hδ a M hr') hg
  · exact absurd rfl hg

/-- The component of a tail of `Z` at the shift `s` has a distance at least `-s`. -/
theorem distGE_comp_tail {F : Subfield (HahnSeries ℝ k)} {Δ : AddSubgroup ℝ} (hK : KD k Δ ≤ F)
    (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) (s : ℝ) (M : ℕ) :
    DistGE F (comp Δ s (tail p hδ a M)) (-s) :=
  distGE_of_finite hK (comp_mem_HD _ _ _) fun _ hr => finite_support_comp_tail hδ a Δ s M hr

theorem tail_zero (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) :
    tail p hδ a 0 = rootSeries hδ (Fact.out : p.Prime).pos a := by
  rw [tail, headSum, Finset.range_zero, Finset.sum_empty, sub_zero]

/-- **Lemma 9.41.1, part 7, for the series `T_ρ` of Step 1.** Let the coset `s + Δ` contain `-δₙ/p` for infinitely many `n`, and let `-s ∉ Δ`. Then the component of every tail of `Z` at the shift `s` has the distance `-s`, and it is not attained. -/
theorem distNA_comp_tail {F : Subfield (HahnSeries ℝ k)} {Δ : AddSubgroup ℝ} (hK : KD k Δ ≤ F)
    (hG : F ≤ goodSub k Δ) (hδ : IsExponentSeq Γ₀ δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) {s : ℝ}
    (hs : -s ∉ Δ) (hrec : {n | -(δ n / p) - s ∈ Δ}.Infinite) (M : ℕ) :
    DistNA F (comp Δ s (tail p hδ a M)) (-s) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hinf : {n | M ≤ n ∧ -(δ n / p) - s ∈ Δ}.Infinite := by
    intro hfin
    apply hrec
    refine (hfin.union (Set.finite_Iio M)).subset fun n hn => ?_
    by_cases h : M ≤ n
    · exact Or.inl ⟨h, hn⟩
    · exact Or.inr (not_le.1 h)
  choose f hfs hfgt using fun n => hinf.exists_gt n
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ j, g j = f^[j + 1] 0 := ⟨_, fun _ => rfl⟩
  have hmono : StrictMono g := strictMono_nat_of_lt_succ fun j => by
    rw [hg, hg, Function.iterate_succ_apply' f (j + 1)]
    exact hfgt _
  have hmem : ∀ j, M ≤ g j ∧ -(δ (g j) / p) - s ∈ Δ := fun j => by
    rw [hg, Function.iterate_succ_apply']
    exact hfs _
  refine distNA_of_seq (e := fun j => -(δ (g j) / p) - s) hK hG (comp_mem_HD _ _ _) hs ?_
    (fun i j hij => sub_lt_sub_right ((strictMono_neg_div hδ (Fact.out : p.Prime).pos)
      (hmono hij)) s) (fun j => ?_) ?_
  · exact fun r hr => finite_support_comp_tail hδ a Δ s M hr
  · rw [coeff_comp, ite_eq_left (hmem j).2, sub_add_cancel, coeff_tail, ite_eq_left (hmem j).1]
    exact ha _
  · have h1 : Tendsto (fun j => δ (g j)) atTop (𝓝 0) := hδ.tendsto.comp hmono.tendsto_atTop
    have h2 := ((h1.div_const (p : ℝ)).neg).sub_const s
    rw [zero_div, neg_zero, zero_sub] at h2
    exact h2

end Tail

/-! ### Polynomials -/

section Poly

theorem eval_mem_of_coeff {S : Subfield (HahnSeries ℝ k)} {F : (HahnSeries ℝ k)[X]}
    (hF : ∀ n, F.coeff n ∈ S) {z : HahnSeries ℝ k} (hz : z ∈ S) : F.eval z ∈ S := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hF i) (pow_mem hz i)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- `F^{[i]}` has the degree `deg F - i` when `i ≤ deg F < p`. -/
theorem natDegree_hasseDeriv_eq {F : (HahnSeries ℝ k)[X]} (hF0 : F ≠ 0) (hl : F.natDegree < p)
    {i : ℕ} (hi : i ≤ F.natDegree) : (hasseDeriv i F).natDegree = F.natDegree - i := by
  have := charP_hahn (k := k) p
  refine le_antisymm (natDegree_hasseDeriv_le F i) (le_natDegree_of_ne_zero ?_)
  rw [hasseDeriv_coeff, Nat.sub_add_cancel hi]
  refine mul_ne_zero (fun h => ?_) (leadingCoeff_ne_zero.2 hF0)
  exact not_dvd_choose Fact.out hl hi ((CharP.cast_eq_zero_iff (HahnSeries ℝ k) p _).1 h)

theorem eval_hasseDeriv_natDegree (F : (HahnSeries ℝ k)[X]) (z : HahnSeries ℝ k) :
    (hasseDeriv F.natDegree F).eval z = F.leadingCoeff := by
  rw [Polynomial.eq_C_of_natDegree_le_zero
    ((natDegree_hasseDeriv_le F _).trans (Nat.sub_self _).le), Polynomial.eval_C,
    hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  rfl

omit [Fact p.Prime] in
/-- `ν((F^{[1]})^{[j]}(z)) = ν(F^{[j+1]}(z))` when `j + 1 < p`. -/
theorem orderTop_eval_hasseDeriv_one {F : (HahnSeries ℝ k)[X]} {j : ℕ} (hj : j + 1 < p)
    (z : HahnSeries ℝ k) :
    ((hasseDeriv j (hasseDeriv 1 F)).eval z).orderTop =
      ((hasseDeriv (j + 1) F).eval z).orderTop := by
  rw [← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply, Polynomial.eval_smul,
    nsmul_eq_mul, Nat.choose_succ_self_right,
    orderTop_natCast_mul (not_dvd_of_pos_of_lt (Nat.succ_pos j) hj)]

omit [Fact p.Prime] in
/-- `ν((F^{[i]})^{[1]}(z)) = ν(F^{[i+1]}(z))` when `i + 1 < p`. -/
theorem orderTop_eval_one_hasseDeriv {F : (HahnSeries ℝ k)[X]} {i : ℕ} (hi : i + 1 < p)
    (z : HahnSeries ℝ k) :
    ((hasseDeriv 1 (hasseDeriv i F)).eval z).orderTop =
      ((hasseDeriv (i + 1) F).eval z).orderTop := by
  rw [← LinearMap.comp_apply, hasseDeriv_comp, Nat.choose_one_right, add_comm 1 i,
    LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul,
    orderTop_natCast_mul (not_dvd_of_pos_of_lt (Nat.succ_pos i) hi)]

end Poly

/-! ### The main step (Steps 2 to 5 of Theorem 9.41.4) -/

section Main

variable {Γ₀ : AddSubgroup ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ Γ₀)
  {p : ℕ} [Fact p.Prime] [NeZero p] [CharP k p]

/-- **Steps 2 to 5 of the proof of Theorem 9.41.4.** Let `L ⊆ H_Δ` contain `K_Δ`, let every element of `L'` have components in `L`, and let `L' ⊆ H'_Δ` and `Z ∈ H'_Δ`. Let `Z` have tails `w` with `Z - w ∈ L'` and `ν(w)` close to `0`, whose components are `0` or have the distance `-g_σ/p`, not attained, and this for two classes `σ_a ≠ σ_b`. Let `G` over `L'` have degree `l` with `1 ≤ l < p`, and let `ν(G^{[i]}(Z))` be finite and strictly increasing for `1 ≤ i ≤ l`. Then `ν(G(Z)) < ν(G^{[1]}(Z))`, and some `d ∈ L` has `ν(G(Z) - d) ∉ Δ`. -/
theorem main_step {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {L L' : Subfield (HahnSeries ℝ k)}
    (hLH : L ≤ HD k Δ) (hK : KD k Δ ≤ L)
    (hdec : ∀ x ∈ L', ∃ c : (ι → ZMod p) → HahnSeries ℝ k, (∀ τ, c τ ∈ L) ∧
      x = ∑ τ, single (sh b p τ) (1 : k) * c τ)
    (hL'H : L' ≤ HD k (shGroup b p hΔ.1)) {Z : HahnSeries ℝ k}
    (hZH : Z ∈ HD k (shGroup b p hΔ.1)) {σa σb : ι → ZMod p} (hab : σa ≠ σb)
    (htail : ∀ η : ℝ, 0 < η → ∃ w : HahnSeries ℝ k, Z - w ∈ L' ∧
      ((-η : ℝ) : WithTop ℝ) < w.orderTop ∧
      (∀ σ, comp Δ (sh b p σ) w = 0 ∨ DistNA L (comp Δ (sh b p σ) w) (-sh b p σ)) ∧
      DistNA L (comp Δ (sh b p σa) w) (-sh b p σa) ∧
      DistNA L (comp Δ (sh b p σb) w) (-sh b p σb))
    {G : (HahnSeries ℝ k)[X]} (hG : ∀ n, G.coeff n ∈ L') (hlp : G.natDegree < p)
    (hl1 : 1 ≤ G.natDegree)
    (hne : ∀ i, 1 ≤ i → i ≤ G.natDegree → (hasseDeriv i G).eval Z ≠ 0)
    (hlt : ∀ i, 1 ≤ i → i < G.natDegree →
      ((hasseDeriv i G).eval Z).orderTop < ((hasseDeriv (i + 1) G).eval Z).orderTop) :
    (G.eval Z).orderTop < ((hasseDeriv 1 G).eval Z).orderTop ∧
      ∃ d ∈ L, ∃ m : ℝ, m ∉ Δ ∧ (G.eval Z - d).orderTop = m := by
  classical
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hl1
    omega
  obtain ⟨l', hl'⟩ : ∃ l', G.natDegree = l' + 1 := ⟨G.natDegree - 1, by omega⟩
  -- the values `κ_j = ν(G^{[j+1]}(Z))`
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℕ → ℝ, ∀ j, κ j = ((hasseDeriv (j + 1) G).eval Z).order :=
    ⟨_, fun _ => rfl⟩
  have hκ : ∀ j, j ≤ l' → ((hasseDeriv (j + 1) G).eval Z).orderTop = κ j := fun j hj => by
    rw [hκdef]
    exact orderTop_eq_order (hne (j + 1) (by omega) (by omega))
  have hκlt : ∀ j < l', κ j < κ (j + 1) := by
    intro j hj
    have h := hlt (j + 1) (by omega) (by omega)
    rw [hκ j hj.le, hκ (j + 1) hj] at h
    exact_mod_cast h
  obtain ⟨ε, hε, hgap⟩ := exists_gap κ l' hκlt
  have hmono : ∀ j ≤ l', κ 0 + j * ε ≤ κ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hgap j (by omega)
      push_cast
      linarith
  -- Step 1: a tail `w` with `ν(w) > -ε/4`
  obtain ⟨w, hZw, hw, hWσ, hWa, hWb⟩ := htail (ε / 4) (by positivity)
  have hwH : w ∈ HD k (shGroup b p hΔ.1) := by
    have h := sub_mem hZH (hL'H hZw)
    rwa [sub_sub_cancel] at h
  have hB' : ∀ i, (hasseDeriv i G).eval (Z - w) ∈ L' :=
    fun i => eval_mem_of_coeff (coeff_hasseDeriv_mem hG i) hZw
  -- Step 2: `ν(b_{j+1}) = κ_j`
  have hHl : (hasseDeriv 1 G).natDegree = l' := by
    rw [natDegree_hasseDeriv_eq hG0 hlp hl1]
    omega
  have hHκ : ∀ j ≤ l', ((hasseDeriv j (hasseDeriv 1 G)).eval Z).orderTop = κ j := by
    intro j hj
    rw [orderTop_eval_hasseDeriv_one (by omega), hκ j hj]
  have hwneg : ((-ε : ℝ) : WithTop ℝ) < (-w).orderTop := by
    rw [orderTop_neg]
    exact lt_trans (WithTop.coe_lt_coe.2 (by linarith)) hw
  have hB : ∀ j ≤ l', ((hasseDeriv (j + 1) G).eval (Z - w)).orderTop = κ j := by
    intro j hj
    have h := orderTop_hasseDeriv_eval_add hHl hHκ hgap hwneg hj
    rwa [← sub_eq_add_neg, orderTop_eval_hasseDeriv_one (by omega)] at h
  have hB1 : ((hasseDeriv 1 G).eval (Z - w)).orderTop = κ 0 := hB 0 (Nat.zero_le _)
  -- the Taylor expansion `x = b_0 + b_1 w + Rem`
  obtain ⟨Rem, hRem⟩ : ∃ Rem, Rem = ∑ i ∈ Finset.range l',
      (hasseDeriv (i + 1 + 1) G).eval (Z - w) * w ^ (i + 1 + 1) := ⟨_, rfl⟩
  have hx : G.eval Z = (hasseDeriv 0 G).eval (Z - w) + (hasseDeriv 1 G).eval (Z - w) * w + Rem := by
    have h := eval_add_eq_sum_hasseDeriv G (Z - w) w
    rw [sub_add_cancel, hl', Finset.sum_range_succ', Finset.sum_range_succ'] at h
    rw [h, hRem]
    simp only [zero_add, pow_one, pow_zero, mul_one]
    ring
  have hRem_val : ((κ 0 + ε / 4 : ℝ) : WithTop ℝ) < Rem.orderTop := by
    rw [hRem]
    refine lt_orderTop_sum _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hw0 : w = 0
    · rw [hw0, zero_pow (by omega), mul_zero, orderTop_zero]
      exact WithTop.coe_lt_top _
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hw0)
    have hc' : -(ε / 4) < c := by
      rw [← hc] at hw
      exact_mod_cast hw
    rw [orderTop_mul, hB (i + 1) (by omega), orderTop_pow hc.symm, ← WithTop.coe_add,
      WithTop.coe_lt_coe]
    have h1 := hmono (i + 1) (by omega)
    have h2 : ((i + 1 + 1 : ℕ) : ℝ) * (-(ε / 4)) < ((i + 1 + 1 : ℕ) : ℝ) * c :=
      mul_lt_mul_of_pos_left hc' (by positivity)
    have h3 : (0 : ℝ) ≤ (i : ℝ) * ε := by positivity
    push_cast at h1 h2 ⊢
    linarith
  -- Step 3: components
  obtain ⟨c0, hc0, hb0⟩ := hdec _ (hB' 0)
  obtain ⟨c1, hc1, hb1⟩ := hdec _ (hB' 1)
  obtain ⟨W, hW⟩ : ∃ W : (ι → ZMod p) → HahnSeries ℝ k, ∀ σ, W σ = comp Δ (sh b p σ) w :=
    ⟨_, fun _ => rfl⟩
  have hwsum : w = ∑ σ, single (sh b p σ) (1 : k) * W σ := by
    simp only [hW]
    exact sum_comp b p hΔ hwH
  obtain ⟨X, hX⟩ : ∃ X : (ι → ZMod p) → HahnSeries ℝ k, ∀ μ, X μ = ∑ σ,
      single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) * (c1 (μ - σ) * W σ) :=
    ⟨_, fun _ => rfl⟩
  have hb1w : (hasseDeriv 1 G).eval (Z - w) * w = ∑ μ, single (sh b p μ) (1 : k) * X μ := by
    simp only [hX]
    rw [hb1]
    conv_lhs => rw [hwsum]
    exact sum_mul_sum_sh b p c1 W
  have hRemH : Rem ∈ HD k (shGroup b p hΔ.1) := by
    rw [hRem]
    exact sum_mem fun i _ => mul_mem (hL'H (hB' _)) (pow_mem hwH _)
  obtain ⟨R, hR⟩ : ∃ R : (ι → ZMod p) → HahnSeries ℝ k, ∀ μ, R μ = comp Δ (sh b p μ) Rem :=
    ⟨_, fun _ => rfl⟩
  have hRsum : Rem = ∑ μ, single (sh b p μ) (1 : k) * R μ := by
    simp only [hR]
    exact sum_comp b p hΔ hRemH
  obtain ⟨xc, hxc⟩ : ∃ xc : (ι → ZMod p) → HahnSeries ℝ k, ∀ μ, xc μ = c0 μ + X μ + R μ :=
    ⟨_, fun _ => rfl⟩
  have hxsum : G.eval Z = ∑ μ, single (sh b p μ) (1 : k) * xc μ := by
    rw [hx, hb1w, hb0, hRsum]
    simp only [hxc, mul_add, Finset.sum_add_distrib]
  have hsingle : ∀ μ σ, single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) ∈ L :=
    fun μ σ => hK (single_one_mem_KD (hΔ.1 (sh_sub_add_sub_mem b p μ σ)))
  have hWH : ∀ σ, W σ ∈ HD k Δ := fun σ => by
    rw [hW]
    exact comp_mem_HD _ _ _
  have hxcH : ∀ μ ∈ (Finset.univ : Finset (ι → ZMod p)), xc μ ∈ HD k Δ := by
    intro μ _
    rw [hxc, hX, hR]
    exact add_mem (add_mem (hLH (hc0 μ)) (sum_mem fun σ _ =>
      mul_mem (hLH (hsingle μ σ)) (mul_mem (hLH (hc1 _)) (hWH σ)))) (comp_mem_HD _ _ _)
  have hsh : ∀ i ∈ (Finset.univ : Finset (ι → ZMod p)), ∀ j ∈ (Finset.univ : Finset (ι → ZMod p)),
      i ≠ j → sh b p i - sh b p j ∉ Δ := fun i _ j _ h => sh_sub_not_mem b p hΔ h
  -- the least term `τ*` of `b_1`
  have hb1ne : (hasseDeriv 1 G).eval (Z - w) ≠ 0 := by
    intro h
    rw [h, orderTop_zero] at hB1
    exact WithTop.top_ne_coe hB1
  have hc1H : ∀ τ ∈ (Finset.univ : Finset (ι → ZMod p)), c1 τ ∈ HD k Δ := fun τ _ => hLH (hc1 τ)
  obtain ⟨τs, -, hcτs, hτs⟩ := exists_orderTop_sum_shift Finset.univ (sh b p) c1 hsh hc1H
    (by rw [← hb1]; exact hb1ne)
  have hκ0 : sh b p τs + (c1 τs).order = κ 0 := by
    rw [← hb1, hB1] at hτs
    exact_mod_cast hτs.symm
  have hNge : ∀ τ, c1 τ ≠ 0 → κ 0 ≤ sh b p τ + (c1 τ).order := by
    intro τ hc
    have hle := orderTop_sum_shift_le Finset.univ (sh b p) c1 hsh hc1H (Finset.mem_univ τ)
    rw [← hb1, hB1, orderTop_single_mul hc] at hle
    exact_mod_cast hle
  have hNgt : ∀ τ, τ ≠ τs → c1 τ ≠ 0 → κ 0 < sh b p τ + (c1 τ).order := by
    intro τ hτ hc
    refine lt_of_le_of_ne (hNge τ hc) fun heq => sh_sub_not_mem b p hΔ hτ ?_
    have : sh b p τ - sh b p τs = (c1 τs).order - (c1 τ).order := by linarith
    rw [this]
    exact sub_mem (order_mem_of_mem_HD (hLH (hc1 τs)) hcτs)
      (order_mem_of_mem_HD (hLH (hc1 τ)) hc)
  -- the distances of the terms of `X μ`
  have htermNA : ∀ μ σ, c1 (μ - σ) ≠ 0 → DistNA L (W σ) (-sh b p σ) →
      DistNA L (single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) * (c1 (μ - σ) * W σ))
        (sh b p (μ - σ) + (c1 (μ - σ)).order - sh b p μ) := by
    intro μ σ hc hd
    have ht0 : single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) * c1 (μ - σ) ≠ 0 :=
      mul_ne_zero (single_ne_zero one_ne_zero) hc
    have h := hd.mul (mul_mem (hsingle μ σ) (hc1 _)) ht0
    rw [← mul_assoc]
    convert h using 1
    rw [order_mul (single_ne_zero one_ne_zero) hc, order_single one_ne_zero]
    ring
  have hterm : ∀ μ σ,
      single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) * (c1 (μ - σ) * W σ) = 0 ∨
      (c1 (μ - σ) ≠ 0 ∧
        DistNA L (single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) * (c1 (μ - σ) * W σ))
          (sh b p (μ - σ) + (c1 (μ - σ)).order - sh b p μ)) := by
    intro μ σ
    by_cases hc : c1 (μ - σ) = 0
    · left
      rw [hc, zero_mul, mul_zero]
    rcases hWσ σ with h0 | hd
    · left
      rw [hW σ, h0, mul_zero, mul_zero]
    · exact Or.inr ⟨hc, htermNA μ σ hc (by rw [hW]; exact hd)⟩
  -- Step 5: the component `0`
  have hX0 : DistGE L (X 0) (κ 0) := by
    rw [hX]
    refine distGE_sum _ _ fun σ _ => ?_
    rcases hterm 0 σ with h | ⟨hc, hd⟩
    · rw [h]
      exact distGE_of_mem (zero_mem L) _
    · refine hd.distGE.mono ?_
      have := hNge _ hc
      rw [sh_zero]
      linarith
  -- Step 4: a component with a small distance
  obtain ⟨σ1, hμ1', hW1⟩ : ∃ σ1, τs + σ1 ≠ 0 ∧ DistNA L (W σ1) (-sh b p σ1) := by
    by_cases h : τs + σa = 0
    · exact ⟨σb, fun h' => hab (add_left_cancel (h.trans h'.symm)), by rw [hW]; exact hWb⟩
    · exact ⟨σa, h, by rw [hW]; exact hWa⟩
  obtain ⟨μ1, hμ1eq⟩ : ∃ μ1, μ1 = τs + σ1 := ⟨_, rfl⟩
  have hμ1 : μ1 ≠ 0 := hμ1eq ▸ hμ1'
  have hμσ : μ1 - σ1 = τs := by rw [hμ1eq, add_sub_cancel_right]
  have hXμ1 : DistNA L (X μ1) (κ 0 - sh b p μ1) := by
    rw [hX, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ1)]
    have h1 : DistNA L (single (sh b p (μ1 - σ1) + sh b p σ1 - sh b p μ1) (1 : k) *
        (c1 (μ1 - σ1) * W σ1)) (κ 0 - sh b p μ1) := by
      have := htermNA μ1 σ1 (by rw [hμσ]; exact hcτs) hW1
      convert this using 1
      rw [hμσ, hκ0]
    obtain ⟨D', hD', hrest⟩ := exists_distGE_sum (F := L) (Finset.univ.erase σ1)
      (fun σ => single (sh b p (μ1 - σ) + sh b p σ - sh b p μ1) (1 : k) * (c1 (μ1 - σ) * W σ))
      (D := κ 0 - sh b p μ1) fun σ hσ => by
        rcases hterm μ1 σ with h | ⟨hc, hd⟩
        · exact ⟨κ 0 - sh b p μ1 + 1, by linarith, by rw [h]; exact distGE_of_mem (zero_mem L) _⟩
        · refine ⟨_, ?_, hd.distGE⟩
          have hne' : μ1 - σ ≠ τs := by
            intro h
            apply Finset.ne_of_mem_erase hσ
            rw [← hμσ] at h
            exact sub_right_injective h
          have := hNgt _ hne' hc
          linarith
    exact h1.add_distGE hrest hD'
  have hR1 : DistGE L (R μ1) (κ 0 + ε / 4 - sh b p μ1) := by
    rw [hR]
    exact distGE_of_le_orderTop (coe_le_orderTop_comp hRem_val.le)
  have hxμ1 : DistNA L (xc μ1) (κ 0 - sh b p μ1) := by
    rw [hxc]
    exact distNA_component (hc0 μ1) hXμ1 hR1 (by linarith)
  have hx0 : DistGE L (xc 0) (κ 0) := by
    rw [hxc]
    refine distGE_component (hc0 0) hX0 ?_
    rw [hR]
    refine distGE_of_le_orderTop (le_trans ?_ (coe_le_orderTop_comp hRem_val.le))
    rw [sh_zero, sub_zero]
    exact WithTop.coe_le_coe.2 (by linarith)
  have hκZ : ((hasseDeriv 1 G).eval Z).orderTop = κ 0 := hκ 0 (Nat.zero_le _)
  refine ⟨?_, ?_⟩
  · rw [hκZ, hxsum]
    refine lt_of_le_of_lt
      (orderTop_sum_shift_le Finset.univ (sh b p) xc hsh hxcH (Finset.mem_univ μ1)) ?_
    rw [orderTop_mul, orderTop_single one_ne_zero]
    have h := coe_add_lt_coe_add (g := sh b p μ1) hxμ1.orderTop_lt
    have e : sh b p μ1 + (κ 0 - sh b p μ1) = κ 0 := by ring
    rwa [← WithTop.coe_add, e] at h
  · obtain ⟨d, hd, m, hm, -, hdm⟩ := exists_sub_orderTop_not_mem hLH Finset.univ (sh b p) xc
      hsh hxcH (Finset.mem_univ 0) (Finset.mem_univ μ1) hμ1 (sh_zero b p) hxμ1
      (by linarith : sh b p μ1 + (κ 0 - sh b p μ1) ≤ κ 0) hx0
    exact ⟨d, hd, m, hm, by rw [hxsum]; exact hdm⟩

/-- **The chain of Lemma 9.41.3, by induction on the degree.** Under the hypotheses of `main_step` on `L`, `L'` and `Z`, every polynomial `G` over `L'` of degree `l` with `1 ≤ l < p` has `ν(G(Z)) < ν(G^{[1]}(Z))`, and some `d ∈ L` has `ν(G(Z) - d) ∉ Δ`. -/
theorem chain {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {L L' : Subfield (HahnSeries ℝ k)}
    (hLH : L ≤ HD k Δ) (hK : KD k Δ ≤ L)
    (hdec : ∀ x ∈ L', ∃ c : (ι → ZMod p) → HahnSeries ℝ k, (∀ τ, c τ ∈ L) ∧
      x = ∑ τ, single (sh b p τ) (1 : k) * c τ)
    (hL'H : L' ≤ HD k (shGroup b p hΔ.1)) {Z : HahnSeries ℝ k}
    (hZH : Z ∈ HD k (shGroup b p hΔ.1)) {σa σb : ι → ZMod p} (hab : σa ≠ σb)
    (htail : ∀ η : ℝ, 0 < η → ∃ w : HahnSeries ℝ k, Z - w ∈ L' ∧
      ((-η : ℝ) : WithTop ℝ) < w.orderTop ∧
      (∀ σ, comp Δ (sh b p σ) w = 0 ∨ DistNA L (comp Δ (sh b p σ) w) (-sh b p σ)) ∧
      DistNA L (comp Δ (sh b p σa) w) (-sh b p σa) ∧
      DistNA L (comp Δ (sh b p σb) w) (-sh b p σb)) (l : ℕ) :
    ∀ G : (HahnSeries ℝ k)[X], (∀ n, G.coeff n ∈ L') → G.natDegree = l → 1 ≤ l → l < p →
      (G.eval Z).orderTop < ((hasseDeriv 1 G).eval Z).orderTop ∧
        ∃ d ∈ L, ∃ m : ℝ, m ∉ Δ ∧ (G.eval Z - d).orderTop = m := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro G hG hGl hl1 hlp
  subst hGl
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hl1
    omega
  refine main_step b hΔ hLH hK hdec hL'H hZH hab htail hG hlp hl1 (fun i hi1 hil => ?_)
    (fun i hi1 hil => ?_)
  · rcases Nat.lt_or_ge i G.natDegree with h | h
    · have hd := natDegree_hasseDeriv_eq hG0 hlp hil
      have := (ih (G.natDegree - i) (by omega) (hasseDeriv i G) (coeff_hasseDeriv_mem hG i) hd
        (by omega) (by omega)).1
      intro h0
      rw [h0, orderTop_zero] at this
      exact not_top_lt this
    · rw [le_antisymm hil h, eval_hasseDeriv_natDegree]
      exact leadingCoeff_ne_zero.2 hG0
  · have hd := natDegree_hasseDeriv_eq hG0 hlp hil.le
    have := (ih (G.natDegree - i) (by omega) (hasseDeriv i G) (coeff_hasseDeriv_mem hG i) hd
      (by omega) (by omega)).1
    rwa [orderTop_eval_one_hasseDeriv (by omega)] at this

end Main

/-! ### Theorem 9.41.4 -/

section Theorem

variable {Γ₀ : AddSubgroup ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ Γ₀)
  {p : ℕ} [Fact p.Prime] [NeZero p]

omit [DecidableEq ι] in
theorem neg_sh_not_mem {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {σ : ι → ZMod p}
    (h : σ ≠ 0) : -sh b p σ ∉ Δ := fun hm => by
  have := sh_sub_not_mem b p hΔ h
  rw [sh_zero, sub_zero] at this
  exact this (neg_mem_iff.1 hm)

omit [DecidableEq ι] [NeZero p] in
/-- **(H0) in terms of components.** Under (H0) the coset `Δ` contains `-δₙ/p` for only finitely many `n`. -/
theorem not_infinite_zero {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) (hH0 : H0 Γ₀ p δ) :
    ¬{n | -(δ n / p) - sh b p 0 ∈ Δ}.Infinite := by
  intro hinf
  apply hH0
  show {n | δ n - 0 ∈ pPow p 1 Γ₀}.Infinite
  refine Set.Infinite.mono (fun n hn => ?_) hinf
  rw [Set.mem_ofPred_eq, sh_zero, sub_zero] at hn
  have hmul : (p : ℝ) * (-(δ n / p)) ∈ Γ₀ := by
    rw [mul_neg, natCast_mul_div_cancel]
    exact neg_mem (hδ.mem n)
  have h1 := hΔ.mem_of_mul_mem hn hmul
  show δ n - 0 ∈ pPow p 1 Γ₀
  rw [sub_zero]
  exact mem_pPow.2 ⟨δ n / p, neg_mem_iff.1 h1, by rw [pow_one, natCast_mul_div_cancel]⟩

omit [DecidableEq ι] in
/-- **(H2) in terms of components.** Under (H2) there are two classes `σ_a ≠ σ_b` whose cosets `g_σ/p + Δ` contain `-δₙ/p` for infinitely many `n`. -/
theorem exists_two_infinite {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {δ : ℕ → ℝ}
    (hH2 : H2 Γ₀ p δ) : ∃ σa σb : ι → ZMod p, σa ≠ σb ∧
      {n | -(δ n / p) - sh b p σa ∈ Δ}.Infinite ∧ {n | -(δ n / p) - sh b p σb ∈ Δ}.Infinite := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨g, hg, g', hg', hr, hr', hne⟩ := hH2
  obtain ⟨σa, hσa⟩ := exists_sh b p (-g) (neg_mem hg)
  obtain ⟨σb, hσb⟩ := exists_sh b p (-g') (neg_mem hg')
  have key : ∀ {g : ℝ} {σ : ι → ZMod p}, -g / p - sh b p σ ∈ Γ₀ → IsRecurring Γ₀ p δ g →
      {n | -(δ n / p) - sh b p σ ∈ Δ}.Infinite := by
    intro g σ hσ hr
    refine Set.Infinite.mono (s := {n | δ n - g ∈ pPow p 1 Γ₀}) (fun n hn => ?_) hr
    obtain ⟨y, hy, hyeq⟩ := mem_pPow.1 hn
    rw [pow_one] at hyeq
    have h1 : -(δ n / p) - sh b p σ = (-g / p - sh b p σ) - y := by
      have : δ n = p * y + g := by linarith
      rw [this, add_div, mul_div_cancel_left₀ y hp0, neg_div]
      ring
    show -(δ n / p) - sh b p σ ∈ Δ
    rw [h1]
    exact hΔ.1 (sub_mem hσ hy)
  refine ⟨σa, σb, fun h => hne ?_, key hσa hr, key hσb hr'⟩
  subst h
  have h2 := sub_mem hσa hσb
  have h3 : (-g / p - sh b p σa) - (-g' / p - sh b p σa) = -((g - g') / p) := by ring
  rw [h3] at h2
  exact mem_pPow.2 ⟨(g - g') / p, neg_mem_iff.1 h2, by rw [pow_one, natCast_mul_div_cancel]⟩

omit [NeZero p] in
/-- **Lemma 9.41.1, part 8.** The component `W_0` of `Z` at the class `0` lies in `H = k((u^{Γ₀}))`, and its distance to `F ⊇ K_Δ` is at least `0`. -/
theorem comp_zero_mem_HD {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) :
    comp Δ 0 (rootSeries hδ (Fact.out : p.Prime).pos a) ∈ HD k Γ₀ := by
  intro g hg
  rw [mem_support, coeff_comp] at hg
  split_ifs at hg with hgΔ
  · rw [add_zero, rootSeries] at hg
    by_cases hr : g ∈ range fun n => -(δ n / p)
    · obtain ⟨n, rfl⟩ := hr
      refine hΔ.mem_of_mul_mem hgΔ ?_
      rw [mul_neg, natCast_mul_div_cancel]
      exact neg_mem (hδ.mem n)
    · exact absurd (coeff_seqSeries_of_not_mem _ a hr) hg
  · exact absurd rfl hg

omit [NeZero p] in
/-- **Lemma 9.41.1, part 8, the distance.** `D(W_0) ≥ 0`. -/
theorem distGE_comp_zero {F : Subfield (HahnSeries ℝ k)} {Δ : AddSubgroup ℝ} (hK : KD k Δ ≤ F)
    {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) :
    DistGE F (comp Δ 0 (rootSeries hδ (Fact.out : p.Prime).pos a)) 0 := by
  have h := distGE_comp_tail (p := p) hK hδ a 0 0
  rwa [tail_zero, neg_zero] at h

variable [CharP k p]

omit [DecidableEq ι] [Fact p.Prime] [CharP k p] in
theorem LPD_le_HD_shGroup {Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) {Y : HahnSeries ℝ k}
    (hLH : LD Δ Y ≤ HD k Δ) : LPD k Γ₀ Δ p Y ≤ HD k (shGroup b p hΓ) := by
  refine Subfield.closure_le.2 (Set.union_subset (fun x hx => HD_mono (le_shGroup b p hΓ) (hLH hx))
    ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact mem_HD.2 (support_single_subset.trans
    (Set.singleton_subset_iff.2 (div_mem_shGroup b p hΓ hg)))

omit [DecidableEq ι] [CharP k p] in
theorem rootSeries_mem_shGroup {Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) :
    rootSeries hδ (Fact.out : p.Prime).pos a ∈ HD k (shGroup b p hΓ) := fun g hg => by
  obtain ⟨n, rfl⟩ := support_seqSeries_subset _ _ hg
  show -(δ n / p) ∈ shGroup b p hΓ
  rw [← neg_div]
  exact div_mem_shGroup b p hΓ (neg_mem (hδ.mem n))

include b in
/-- **Theorem 9.41.4.** Assume (H0) and (H2), and let `Δ` be admissible. Then `L_Δ` has Case B: for every `x` with `x^p ∈ L_Δ` and `x^p ∉ L_Δ^p` some `d ∈ L_Δ` has `ν(x - d) ∉ Δ`.

Proof. Step 1 writes `x = G(Z)` with `G` over `L'_Δ` of degree less than `p` (`exists_poly_of_pow_mem`). For degree `0`, `x ∈ L'_Δ \ L_Δ`, and `d = x_0` works by Lemma 9.41.1, part 2. For degree `l ≥ 1`, `chain` applies: the tails of `Z` have components `0` (classes that do not recur, by (H0) the class `0` among them) or with the distance `-g_σ/p`, not attained (Lemma 9.41.1, part 7), and (H2) gives two such classes. -/
theorem caseBAt_LD [IsAlgClosed k] {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ) {a : ℕ → k}
    (ha : ∀ n, a n ≠ 0) (hH0 : H0 Γ₀ p δ) (hH2 : H2 Γ₀ p δ) {Δ : AddSubgroup ℝ}
    (hΔ : IsAdmissible Γ₀ p Δ) : CaseBAt p (LD Δ (ySeries p hδ a)) Δ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hLH : LD Δ (ySeries p hδ a) ≤ HD k Δ :=
    T5RegimeAMembers.henselization_le_HD (ySeries_support_subset hΔ.1 hδ a)
  have hK : KD k Δ ≤ LD Δ (ySeries p hδ a) := KD_le_henselization
  have hLG : LD Δ (ySeries p hδ a) ≤ goodSub k Δ :=
    henselization_le_goodSub (mem_goodSub_mono hΔ.1 (ySeries_mem_goodSub hδ a))
  have hL'H := LPD_le_HD_shGroup (p := p) b hΔ.1 hLH
  have hZH := rootSeries_mem_shGroup (p := p) b hΔ.1 hδ a
  have hdec : ∀ x ∈ LPD k Γ₀ Δ p (ySeries p hδ a), ∃ c : (ι → ZMod p) → HahnSeries ℝ k,
      (∀ τ, c τ ∈ LD Δ (ySeries p hδ a)) ∧ x = ∑ τ, single (sh b p τ) (1 : k) * c τ :=
    fun x hx => exists_decomp_of_mem_LPD b hΔ.1 hx
  obtain ⟨σa, σb, hab, hra, hrb⟩ := exists_two_infinite b hΔ hH2
  have h0 := not_infinite_zero b hΔ hδ hH0
  have hσne : ∀ σ : ι → ZMod p, {n | -(δ n / p) - sh b p σ ∈ Δ}.Infinite → σ ≠ 0 := by
    rintro σ hr rfl
    exact h0 hr
  have htail : ∀ η : ℝ, 0 < η → ∃ w : HahnSeries ℝ k,
      rootSeries hδ (Fact.out : p.Prime).pos a - w ∈ LPD k Γ₀ Δ p (ySeries p hδ a) ∧
      ((-η : ℝ) : WithTop ℝ) < w.orderTop ∧
      (∀ σ, comp Δ (sh b p σ) w = 0 ∨
        DistNA (LD Δ (ySeries p hδ a)) (comp Δ (sh b p σ) w) (-sh b p σ)) ∧
      DistNA (LD Δ (ySeries p hδ a)) (comp Δ (sh b p σa) w) (-sh b p σa) ∧
      DistNA (LD Δ (ySeries p hδ a)) (comp Δ (sh b p σb) w) (-sh b p σb) := by
    intro η hη
    obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ σ : ι → ZMod p, ¬{n | -(δ n / p) - sh b p σ ∈ Δ}.Infinite →
        ∀ n, N0 ≤ n → -(δ n / p) - sh b p σ ∉ Δ := by
      have hU : (⋃ σ ∈ {σ : ι → ZMod p | ¬{n | -(δ n / p) - sh b p σ ∈ Δ}.Infinite},
          {n | -(δ n / p) - sh b p σ ∈ Δ}).Finite :=
        Set.Finite.biUnion (Set.toFinite _) fun σ hσ => Set.not_infinite.1 hσ
      obtain ⟨N, hN⟩ := hU.bddAbove
      refine ⟨N + 1, fun σ hσ n hn hmem => ?_⟩
      have := hN (Set.mem_biUnion hσ hmem)
      omega
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hδ.tendsto.eventually (gt_mem_nhds (mul_pos hη hp0)))
    refine ⟨tail p hδ a (max N0 N1), ?_, ?_, fun σ => ?_,
      distNA_comp_tail hK hLG hδ ha (neg_sh_not_mem b hΔ (hσne σa hra)) hra _,
      distNA_comp_tail hK hLG hδ ha (neg_sh_not_mem b hΔ (hσne σb hrb)) hrb _⟩
    · rw [tail, sub_sub_cancel]
      exact headSum_mem_LPD hδ a _ _
    · refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) (coe_le_orderTop_tail hδ a _)
      have h1 := hN1 (max N0 N1) (le_max_right _ _)
      have h2 : δ (max N0 N1) / p < η := by
        rw [div_lt_iff₀ hp0]
        exact h1
      linarith
    · by_cases hr : {n | -(δ n / p) - sh b p σ ∈ Δ}.Infinite
      · exact Or.inr (distNA_comp_tail hK hLG hδ ha (neg_sh_not_mem b hΔ (hσne σ hr)) hr _)
      · exact Or.inl (comp_tail_eq_zero hδ a Δ _ _ fun n hn =>
          hN0 σ hr n (le_trans (le_max_left _ _) hn))
  intro x hxp hnot
  obtain ⟨G, hG, hGd, hGz⟩ := exists_poly_of_pow_mem hΔ (rootSeries_pow hδ a) hxp
  have hxL : x ∉ LD Δ (ySeries p hδ a) := fun h => hnot x h rfl
  by_cases hl : G.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hl, Polynomial.eval_C] at hGz
    have hxL' : x ∈ LPD k Γ₀ Δ p (ySeries p hδ a) := hGz ▸ hG 0
    obtain ⟨c, hc, hxc⟩ := exists_decomp_of_mem_LPD b hΔ.1 hxL'
    refine ⟨c 0, hc 0, ?_⟩
    have hsum : x - c 0 = ∑ τ ∈ Finset.univ.erase 0, single (sh b p τ) (1 : k) * c τ := by
      rw [hxc, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), sh_zero, single_zero_one, one_mul,
        add_sub_cancel_left]
    rw [hsum]
    refine orderTop_sum_shift_not_mem _ _ _ (fun i _ j _ h => sh_sub_not_mem b p hΔ h)
      (fun τ _ => hLH (hc τ)) (fun τ hτ => ?_) ?_
    · have := sh_sub_not_mem b p hΔ (Finset.ne_of_mem_erase hτ)
      rwa [sh_zero, sub_zero] at this
    · rw [← hsum]
      exact sub_ne_zero.2 fun h => hxL (h ▸ hc 0)
  · have := (chain b hΔ hLH hK hdec hL'H hZH hab htail G.natDegree G hG rfl (by omega) hGd).2
    rwa [hGz] at this

end Theorem

/-- **Theorem 9.41.4.** Assume (H0) and (H2). For every prime `p` and every admissible group `Δ`, the field `L_Δ` has Case B. -/
theorem caseBEveryPrimeStatement (p : ℕ) [Fact p.Prime] : CaseBEveryPrimeStatement p := by
  intro k _ _ _ ι _ Γ₀ bΓ δ hδ a ha hH0 hH2 Δ hΔ
  classical
  have := Fintype.ofFinite ι
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact caseBAt_LD bΓ hδ ha hH0 hH2 hΔ

/-- **Corollary 9.41.5, part 2.** Assume (H0) and (H2), and let `Δ` be admissible. If `x ∈ H_Δ` and `x^p ∈ L_Δ`, then `x ∈ L_Δ`. This is `T5CaseBEveryPrime.mem_of_pow_mem_of_statement` with Theorem 9.41.4 (`caseBEveryPrimeStatement`). -/
theorem mem_of_pow_mem_LD {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {ι : Type} [Finite ι] {Γ₀ : AddSubgroup ℝ} (bΓ : Module.Basis ι ℤ Γ₀) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) (hH0 : H0 Γ₀ p δ) (hH2 : H2 Γ₀ p δ)
    {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {x : HahnSeries ℝ k} (hx : x ∈ HD k Δ)
    (hxp : x ^ p ∈ LD Δ (ySeries p hδ a)) : x ∈ LD Δ (ySeries p hδ a) :=
  mem_of_pow_mem_of_statement (caseBEveryPrimeStatement p) bΓ hδ ha hH0 hH2 hΔ hx hxp

/-- **Corollary 9.41.5, part 1.** Assume (H0) and (H2), and let `Δ` be admissible. If `y ∉ L_Δ` and `y^{p^s} ∈ L_Δ`, then `L_Δ(y)` has an element of value outside `Δ`. So `L_Δ` has no proper immediate purely inseparable algebraic extension. This is `T5CaseBEveryPrime.exists_orderTop_not_mem_of_statement` with Theorem 9.41.4 (`caseBEveryPrimeStatement`). -/
theorem exists_orderTop_not_mem_LD {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [IsAlgClosed k] {ι : Type} [Finite ι] {Γ₀ : AddSubgroup ℝ} (bΓ : Module.Basis ι ℤ Γ₀)
    {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) (hH0 : H0 Γ₀ p δ)
    (hH2 : H2 Γ₀ p δ) {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {y : HahnSeries ℝ k}
    (hy : y ∉ LD Δ (ySeries p hδ a)) {s : ℕ} (hs : y ^ p ^ s ∈ LD Δ (ySeries p hδ a)) :
    ∃ z ∈ Subfield.closure (insert y (LD Δ (ySeries p hδ a) : Set (HahnSeries ℝ k))),
      ∃ m : ℝ, m ∉ Δ ∧ z.orderTop = m :=
  exists_orderTop_not_mem_of_statement (caseBEveryPrimeStatement p) bΓ hδ ha hH0 hH2 hΔ hy hs

end Singularity.T5CaseBProof
