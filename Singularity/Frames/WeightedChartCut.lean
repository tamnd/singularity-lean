/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WeightedChart

/-!
# The ideal of the weighted chart: Lemma 11.15(2) and (3)

This file holds the second half of Lemma 11.15 of the resolution of varieties (step c2 of the chart
lemma of item L11 of the plan for Statement P, issue #1432), with `b = 2e`. The setting is that of
`Singularity.Frames.WeightedChart`: `B` is the localization of the weighted chart
`C = O[J/j, x/j^(3e), I/j^(2e)]` at a prime, with `B ≤ O_ξ`, and `I(B) = B ∩ m_ξ`.

## Main results

* `Singularity.cutSubmodule_eq_weightedSpan`: `I(B) = (x/j^(3e), I/j^(2e))B`.
* `Singularity.exists_sub_div_mem_cutSubmodule`: Lemma 11.15(2). Every element of `B` is congruent
  modulo `I(B)` to `n/t` with `n, t ∈ O[J/j]` and `t` a unit of `B`.
* `Singularity.cutSubmodule_eq_span`: Lemma 11.15(3). If `y ∈ I` generate `I` modulo `N0` up to
  units of `B`, then `I(B) = (x/j^(3e), y/j^(2e))B`. This is Nakayama's lemma over `B`.

The constants of the lemma of Artin-Rees enter as the hypotheses `hs` and `hs'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

variable {K : Type*} [Field K] {O : Subring K} {ξ : LocalSubring K} {J I : Ideal O} {j : O}
  {r : ℕ} {x : Fin r → O} {e s : ℕ}
  {Pr : Ideal (weightedChart O ((↑) '' (J : Set O)) ((↑) '' (I : Set O)) (fun i => (x i : K)) j e)}
  [Pr.IsPrime] {B : LocalSubring K}

/-- The generators `x/j^(3e)` and `I/j^(2e)` lie in `I(B)`. -/
theorem weightedSpan_le_cutSubmodule (hOξ : O ≤ ξ.toSubring)
    (hI : ∀ f : O, f ∈ I ↔ (f : K) ∈ maxSet ξ) (hx : ∀ i, x i ∈ I) (hj : (j : K) ∉ maxSet ξ)
    (hCB : weightedChart O ((↑) '' (J : Set O)) ((↑) '' (I : Set O)) (fun i => (x i : K)) j e ≤
      B.toSubring) (hBξ : B.toSubring ≤ ξ.toSubring) :
    weightedSpan B.toSubring ((↑) '' (I : Set O)) (fun i => (x i : K)) j e ≤ cutSubmodule ξ hBξ := by
  have hjξ : (j : K) ∈ ξ.toSubring := hOξ j.2
  refine Submodule.span_le.2 ?_
  rintro _ (⟨i, rfl⟩ | ⟨_, ⟨f, hf, rfl⟩, rfl⟩)
  · exact ⟨hCB (Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))),
      div_mem_maxSet ((hI _).1 (hx i)) (pow_mem hjξ _) (pow_notMem_maxSet hjξ hj _)⟩
  · exact ⟨hCB (Subring.subset_closure (Or.inr ⟨f, ⟨f, hf, rfl⟩, rfl⟩)),
      div_mem_maxSet ((hI f).1 hf) (pow_mem hjξ _) (pow_notMem_maxSet hjξ hj _)⟩

/-- `I(B) = (x/j^(3e), I/j^(2e))B`. -/
theorem cutSubmodule_eq_weightedSpan (hOξ : O ≤ ξ.toSubring)
    (hI : ∀ f : O, f ∈ I ↔ (f : K) ∈ maxSet ξ) (hx : ∀ i, x i ∈ I) (hjJ : j ∈ J)
    (hj : (j : K) ∉ maxSet ξ) (hs : ∀ n ≥ s, J ^ n ⊓ I ≤ J ^ (n - s) * I) (he : s ≤ e)
    (hB : B = LocalSubring.ofPrime _ Pr) (hBξ : B.toSubring ≤ ξ.toSubring) :
    cutSubmodule ξ hBξ = weightedSpan B.toSubring ((↑) '' (I : Set O)) (fun i => (x i : K)) j e := by
  have hCB := le_toSubring_of_eq_ofPrime hB
  have hAB := (baseChart_le_weightedChart _ _ _ _ _ _).trans hCB
  have hj0 : (j : K) ≠ 0 := (inv_mem_of_notMem_maxSet (hOξ j.2) hj).1
  have hjB : (j : K) ∈ B.toSubring := hAB (Subring.subset_closure (Or.inl j.2))
  have hle := weightedSpan_le_cutSubmodule hOξ hI hx hj hCB hBξ
  refine le_antisymm (fun z hz => ?_) hle
  obtain ⟨hzB, hzm⟩ := mem_cutSubmodule.1 hz
  obtain ⟨c, hc, u, hzu, -⟩ := exists_mul_mem_of_eq_ofPrime hB ⟨z, hzB⟩
  have hzu' : z * ((u : B.toSubring) : K) = c := hzu
  obtain ⟨n, hn, hq⟩ := exists_sub_mem_weightedSpan hCB hc
  have hcm : c ∈ maxSet ξ := by
    rw [← hzu', mul_comm]
    exact mul_mem_maxSet (hBξ (u : B.toSubring).2) hzm
  have hnm : n ∈ maxSet ξ := by
    have h := sub_mem_maxSet hcm (mem_cutSubmodule.1 (hle hq)).2
    rwa [show c - (c - n) = n by ring] at h
  have hnP := mul_mem_submodule (pow_mem hjB e)
    (div_pow_mem_weightedSpan (x := x) hOξ hI hjJ hj hs he hAB hn hnm)
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hj0)] at hnP
  have hcP := add_mem hnP hq
  rw [show n + (c - n) = c by ring] at hcP
  obtain ⟨hu0, huinv⟩ := Submonoid.isUnit_iff_and.1 u.isUnit
  rw [show z = ((u : B.toSubring) : K)⁻¹ * c by rw [← hzu']; field_simp]
  exact mul_mem_submodule huinv hcP

/-- **Lemma 11.15(2)**, with `b = 2e`. Every element of `B` is congruent modulo `I(B)` to `n/t` with
`n, t ∈ O[J/j]` and `t` a unit of `B`. -/
theorem exists_sub_div_mem_cutSubmodule (hOξ : O ≤ ξ.toSubring)
    (hI : ∀ f : O, f ∈ I ↔ (f : K) ∈ maxSet ξ) (hx : ∀ i, x i ∈ I) (hjJ : j ∈ J)
    (hj : (j : K) ∉ maxSet ξ) (hs : ∀ n ≥ s, J ^ n ⊓ I ≤ J ^ (n - s) * I) (he : s ≤ e)
    (hB : B = LocalSubring.ofPrime _ Pr) (hBξ : B.toSubring ≤ ξ.toSubring) {z : K}
    (hz : z ∈ B.toSubring) :
    ∃ n ∈ baseChart O ((↑) '' (J : Set O)) j, ∃ t ∈ baseChart O ((↑) '' (J : Set O)) j,
      ∃ ht : t ∈ B.toSubring, IsUnit (⟨t, ht⟩ : B.toSubring) ∧
        z - n / t ∈ cutSubmodule ξ hBξ := by
  have hCB := le_toSubring_of_eq_ofPrime hB
  have hAB := (baseChart_le_weightedChart _ _ _ _ _ _).trans hCB
  have hcut := cutSubmodule_eq_weightedSpan hOξ hI hx hjJ hj hs he hB hBξ
  obtain ⟨c, hc, u, hzu, huC⟩ := exists_mul_mem_of_eq_ofPrime hB ⟨z, hz⟩
  have hzu' : z * ((u : B.toSubring) : K) = c := hzu
  obtain ⟨n, hn, hq⟩ := exists_sub_mem_weightedSpan hCB hc
  obtain ⟨t, ht, hq'⟩ := exists_sub_mem_weightedSpan hCB huC
  rw [← hcut] at hq hq'
  obtain ⟨hq'B, hq'm⟩ := mem_cutSubmodule.1 hq'
  have htB : t ∈ B.toSubring := hAB ht
  have htu : IsUnit (⟨t, htB⟩ : B.toSubring) := by
    have hsum : (⟨t, htB⟩ : B.toSubring) + ⟨_, hq'B⟩ = u := Subtype.ext (by simp)
    have hu : IsUnit ((⟨t, htB⟩ : B.toSubring) + ⟨_, hq'B⟩) := by rw [hsum]; exact u.isUnit
    refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).resolve_right fun h => ?_
    exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1
      (mem_maximalIdeal_of_mem_maxSet hBξ hq'B hq'm)) h
  refine ⟨n, hn, t, ht, htB, htu, ?_⟩
  obtain ⟨hu0, huinv⟩ := Submonoid.isUnit_iff_and.1 u.isUnit
  obtain ⟨ht0, htinv⟩ := Submonoid.isUnit_iff_and.1 htu
  have key : z - n / t = ((u : B.toSubring) : K)⁻¹ * t⁻¹ *
      (t * (c - n) - n * (((u : B.toSubring) : K) - t)) := by
    rw [← hzu']
    field_simp
    ring
  rw [key]
  exact mul_mem_submodule (mul_mem huinv htinv)
    (sub_mem (mul_mem_submodule htB hq) (mul_mem_submodule (hAB hn) hq'))

/-- The elements `g` of `O` with `g / d ∈ N`, for a `B`-submodule `N` of `K` with `O ≤ B`. -/
def divIdeal {B : Subring K} (hOB : O ≤ B) (N : Submodule B K) (d : K) : Ideal O where
  carrier := {g | (g : K) / d ∈ N}
  add_mem' {a b} ha hb := by
    simpa only [Set.mem_ofPred_eq, Subring.coe_add, add_div] using add_mem ha hb
  zero_mem' := by simp
  smul_mem' c g hg := by
    simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, mul_div_assoc] using
      mul_mem_submodule (hOB c.2) hg

theorem mem_divIdeal {B : Subring K} {hOB : O ≤ B} {N : Submodule B K} {d : K} {g : O} :
    g ∈ divIdeal hOB N d ↔ (g : K) / d ∈ N :=
  Iff.rfl

/-- For `O` noetherian, `(x/j^(3e), I/j^(2e))B` is finitely generated. -/
theorem weightedSpan_fg [IsNoetherianRing O] {B : Subring K} (hOB : O ≤ B) (j : K) (e : ℕ) :
    (weightedSpan B ((↑) '' (I : Set O)) (fun i => (x i : K)) j e).FG := by
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  refine Submodule.fg_def.2 ⟨Set.range (fun i => (x i : K) / j ^ (3 * e)) ∪
    (fun g : O => (g : K) / j ^ (2 * e)) '' G, (Set.finite_range _).union
      (G.finite_toSet.image _), le_antisymm ?_ ?_⟩
  · refine Submodule.span_mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, ⟨g, hG ▸ Submodule.subset_span hg, rfl⟩, rfl⟩
  · refine Submodule.span_le.2 (Set.union_subset (Set.subset_union_left.trans
      Submodule.subset_span) ?_)
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf' : f ∈ Submodule.span O (G : Set O) := by rw [hG]; exact hf
    clear hf
    induction hf' using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (Or.inr ⟨g, hg, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb =>
      simpa only [SetLike.mem_coe, Subring.coe_add, add_div] using add_mem ha hb
    | smul a b _ hb =>
      simpa only [SetLike.mem_coe, smul_eq_mul, Subring.coe_mul, mul_div_assoc] using
        mul_mem_submodule (hOB a.2) hb

/-- **Lemma 11.15(3)**, with `b = 2e`. Let `s'` be a constant of Artin-Rees for `J` and `N0`, with
`J^(e1) N0 ≤ I^2 + (x)` and `s' + e1 ≤ e`. If `y ∈ I` generate `I` modulo `N0` up to the units
`σ/j^M` of `B`, then `I(B) = (x/j^(3e), y/j^(2e))B`. -/
theorem cutSubmodule_eq_span [IsNoetherianRing O] {N0 : Ideal O} {s' e1 : ℕ}
    (hOξ : O ≤ ξ.toSubring) (hI : ∀ f : O, f ∈ I ↔ (f : K) ∈ maxSet ξ) (hx : ∀ i, x i ∈ I)
    (hjJ : j ∈ J) (hj : (j : K) ∉ maxSet ξ) (hs : ∀ n ≥ s, J ^ n ⊓ I ≤ J ^ (n - s) * I)
    (hs' : ∀ n, J ^ n * I ⊓ N0 ≤ J ^ (n - s') * N0)
    (hN0 : J ^ e1 * N0 ≤ I ^ 2 ⊔ Ideal.span (Set.range x)) (he : s ≤ e) (he' : s' + e1 ≤ e)
    (hB : B = LocalSubring.ofPrime _ Pr) (hBξ : B.toSubring ≤ ξ.toSubring) {c : ℕ}
    (y : Fin c → O) (hy : ∀ l, y l ∈ I)
    (hyI : ∀ f ∈ I, ∃ M, ∃ σ ∈ J ^ M, ∃ α : Fin c → O, (∀ l, α l ∈ J ^ M) ∧
      (∃ hσ : (σ : K) / (j : K) ^ M ∈ B.toSubring, IsUnit (⟨_, hσ⟩ : B.toSubring)) ∧
        σ * f - ∑ l, α l * y l ∈ N0) :
    cutSubmodule ξ hBξ = Submodule.span B.toSubring
      (Set.range (fun i => (x i : K) / (j : K) ^ (3 * e)) ∪
        Set.range (fun l => (y l : K) / (j : K) ^ (2 * e))) := by
  have hCB := le_toSubring_of_eq_ofPrime hB
  have hAB := (baseChart_le_weightedChart _ _ _ _ _ _).trans hCB
  have hOB : O ≤ B.toSubring := fun z hz => hAB (Subring.subset_closure (Or.inl hz))
  have hjξ : (j : K) ∈ ξ.toSubring := hOξ j.2
  have hjB : (j : K) ∈ B.toSubring := hOB j.2
  have hj0 : (j : K) ≠ 0 := (inv_mem_of_notMem_maxSet hjξ hj).1
  have hle := weightedSpan_le_cutSubmodule hOξ hI hx hj hCB hBξ
  rw [cutSubmodule_eq_weightedSpan hOξ hI hx hjJ hj hs he hB hBξ]
  set P := weightedSpan B.toSubring ((↑) '' (I : Set O)) (fun i => (x i : K)) j e with hP
  set Q := Submodule.span B.toSubring (Set.range (fun i => (x i : K) / (j : K) ^ (3 * e)) ∪
    Set.range (fun l => (y l : K) / (j : K) ^ (2 * e))) with hQ
  have hQP : Q ≤ P := Submodule.span_le.2 (Set.union_subset
    (Set.subset_union_left.trans Submodule.subset_span) (by
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span (Or.inr ⟨y l, ⟨y l, hy l, rfl⟩, rfl⟩)))
  -- `(f/j^(2e)) j^k` lies in the maximal ideal of `B` for `f ∈ I`.
  have hm : ∀ f ∈ I, ∀ k, ∃ hfk : (f : K) / (j : K) ^ (2 * e) * (j : K) ^ k ∈ B.toSubring,
      (⟨_, hfk⟩ : B.toSubring) ∈ IsLocalRing.maximalIdeal B.toSubring := fun f hf k => by
    obtain ⟨hfB, hfm⟩ := mem_cutSubmodule.1
      (hle (Submodule.subset_span (Or.inr ⟨f, ⟨f, hf, rfl⟩, rfl⟩)))
    refine ⟨mul_mem hfB (pow_mem hjB k), mem_maximalIdeal_of_mem_maxSet hBξ _ ?_⟩
    rw [mul_comm]
    exact mul_mem_maxSet (pow_mem hjξ k) hfm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he'
  have key : P ≤ Q ⊔ IsLocalRing.maximalIdeal B.toSubring • P := by
    refine Submodule.span_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨M, σ, hσ, α, hα, ⟨hσB, hσu⟩, hw⟩ := hyI f hf
    set T := divIdeal hOB (Q ⊔ IsLocalRing.maximalIdeal B.toSubring • P)
      ((j : K) ^ (M + s' + e1 + 2 * (s' + e1 + t))) with hT
    have hP2 : J ^ M * I ≤ divIdeal hOB P ((j : K) ^ (M + 2 * (s' + e1 + t))) :=
      Ideal.mul_le.2 fun a ha g hg => by
        have h := mul_mem_submodule (hAB (div_pow_mem_baseChart ha))
          (Submodule.subset_span (Or.inr ⟨g, ⟨g, hg, rfl⟩, rfl⟩) :
            (g : K) / (j : K) ^ (2 * (s' + e1 + t)) ∈ P)
        rw [div_mul_div_comm, ← pow_add] at h
        rw [mem_divIdeal, Subring.coe_mul]
        exact h
    have hI2 : J ^ M * I * I ≤ T := Ideal.mul_le.2 fun g hg f' hf' => by
      rw [mem_divIdeal]
      obtain ⟨hfk, hfm⟩ := hm f' hf' (s' + e1 + 2 * t)
      convert Submodule.mem_sup_right (S := Q)
        (Submodule.smul_mem_smul hfm (mem_divIdeal.1 (hP2 hg))) using 1
      rw [smul_eq_coe_mul]
      push_cast
      field_simp
      ring
    have hX : J ^ M * Ideal.span (Set.range x) ≤ T := Ideal.mul_le.2 fun a ha g hg => by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        rw [mem_divIdeal]
        convert Submodule.mem_sup_left (T := IsLocalRing.maximalIdeal B.toSubring • P)
          (mul_mem_submodule (mul_mem (hAB (div_pow_mem_baseChart ha)) (pow_mem hjB t))
            (Submodule.subset_span (Or.inl ⟨i, rfl⟩) :
              (x i : K) / (j : K) ^ (3 * (s' + e1 + t)) ∈ Q)) using 1
        push_cast
        field_simp
        ring
      | zero => simp [hT]
      | add g g' _ _ hg hg' =>
        rw [mul_add]
        exact add_mem hg hg'
      | smul b g _ hg =>
        rw [smul_eq_mul, mul_left_comm]
        exact T.mul_mem_left b hg
    -- `w = σ f - ∑ α_l y_l` lies in `J^M I ∩ N0`, and `j^(e1 + s') w ∈ J^M (I^2 + (x))`.
    have hwJ : σ * f - ∑ l, α l * y l ∈ J ^ M * I :=
      sub_mem (Ideal.mul_mem_mul hσ hf) (sum_mem fun l _ => Ideal.mul_mem_mul (hα l) (hy l))
    have hw2 : j ^ s' * (σ * f - ∑ l, α l * y l) ∈ J ^ M * N0 := by
      have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow hjJ s') (hs' M ⟨hwJ, hw⟩)
      rw [← mul_assoc, ← pow_add] at h
      exact Ideal.mul_mono_left (Ideal.pow_le_pow_right (by omega)) h
    have hw3 : j ^ e1 * (j ^ s' * (σ * f - ∑ l, α l * y l)) ∈ T := by
      have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow hjJ e1) hw2
      rw [mul_left_comm (J ^ e1)] at h
      have h' := Ideal.mul_mono_right hN0 h
      rw [Ideal.mul_sup, pow_two I, ← mul_assoc (J ^ M)] at h'
      exact sup_le hI2 hX h'
    have hsum : ∑ l, (α l : K) / (j : K) ^ M * ((y l : K) / (j : K) ^ (2 * (s' + e1 + t))) ∈
        Q ⊔ IsLocalRing.maximalIdeal B.toSubring • P :=
      Submodule.mem_sup_left (sum_mem fun l _ => mul_mem_submodule
        (hAB (div_pow_mem_baseChart (hα l))) (Submodule.subset_span (Or.inr ⟨l, rfl⟩)))
    have hw4 : (σ : K) / (j : K) ^ M * ((f : K) / (j : K) ^ (2 * (s' + e1 + t))) ∈
        Q ⊔ IsLocalRing.maximalIdeal B.toSubring • P := by
      convert add_mem (mem_divIdeal.1 hw3) hsum using 1
      push_cast
      simp only [div_mul_div_comm, ← Finset.sum_div]
      field_simp
      ring
    obtain ⟨hσ0, hσinv⟩ := Submonoid.isUnit_iff_and.1 hσu
    have h := mul_mem_submodule hσinv hw4
    rwa [← mul_assoc, inv_mul_cancel₀ hσ0, one_mul] at h
  exact le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot (weightedSpan_fg hOB _ _)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) key) hQP

end Singularity
