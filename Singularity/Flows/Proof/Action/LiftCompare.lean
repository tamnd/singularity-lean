/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ApproxHomLift
import Singularity.Flows.Proof.Action.LiftPoint

/-!
# Two restricted series lifts of the same action are uniformly close

This file is part P7-1 of item F41 of the plan for Statement F (issue #1434). Let `A` be a ring
with an affinoid presentation `a` over a subfield `K'` of `(P, w)`, and `φ₀`, `φ₁ : A → P[[X]]`
two restricted series lifts of the same lift `D` of an action of the additive group. Then there
is `c < 1` with `|φ₀(y)_m - φ₁(y)_m| ≤ c |y|` for all `y ∈ A` and `m`.

## The argument

Closeness of the pair at a bound (`Singularity.Arc.LiftPairCloseAt`) is stable under sums and
products. It holds on `K'` and on the generators, so on a partial sum `z` of a presentation of
`y`, and the lifts are at most `|y - z|` at `y - z`.

## Main definitions

* `Singularity.Arc.LiftPairCloseAt`: two lifts are close at an element, with a bound.

## Main results

* `Singularity.Arc.IsAffinoidPresentation.sub_le_of_liftPairCloseAt`: closeness on constants
  and generators gives closeness everywhere.
* `Singularity.Arc.IsRestrictedSeriesLift.exists_sub_le`: two restricted series lifts of the
  same action are uniformly close.
* `Singularity.Arc.CurveSetting.liftNotUniformlySmall_congr`: being not uniformly small on
  `η(K)` does not depend on the restricted series lift of the action of a curve setting.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Arc

open Polydisc

section Compare

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' N : Subfield P} {A : Subring P}
  {D : ℕ → A → A} {φ₀ φ₁ : A →+* PowerSeries P}

variable (w φ₀ φ₁) in
/-- The pair of ring maps `φ₀`, `φ₁ : A → P[[X]]` is `C`-close at `x` with bound `b`: the
coefficients of `φ₀(x)` and `φ₁(x)` are at most `b`, and their differences are at most
`C b`. -/
def LiftPairCloseAt (C : ℝ≥0) (x : A) (b : ℝ≥0) : Prop :=
  ∀ m, w (coeff m (φ₀ x)) ≤ b ∧ w (coeff m (φ₁ x)) ≤ b ∧
    w (coeff m (φ₀ x) - coeff m (φ₁ x)) ≤ C * b

namespace LiftPairCloseAt

variable {C : ℝ≥0} {x y : A} {b b' : ℝ≥0}

theorem mono (h : LiftPairCloseAt w φ₀ φ₁ C x b) (hb : b ≤ b') :
    LiftPairCloseAt w φ₀ φ₁ C x b' := fun m =>
  ⟨(h m).1.trans hb, (h m).2.1.trans hb, (h m).2.2.trans (by gcongr)⟩

theorem zero : LiftPairCloseAt w φ₀ φ₁ C 0 b := fun m => by simp

theorem one : LiftPairCloseAt w φ₀ φ₁ C 1 1 := fun m => by
  have h : w (coeff m (1 : PowerSeries P)) ≤ 1 := by
    rw [coeff_one]
    split_ifs <;> simp
  rw [show φ₀ 1 = 1 from map_one φ₀, show φ₁ 1 = 1 from map_one φ₁, sub_self, map_zero]
  exact ⟨h, h, zero_le⟩

theorem add (h : LiftPairCloseAt w φ₀ φ₁ C x b) (h' : LiftPairCloseAt w φ₀ φ₁ C y b) :
    LiftPairCloseAt w φ₀ φ₁ C (x + y) b := fun m => by
  simp only [map_add]
  refine ⟨(w.map_add _ _).trans (max_le (h m).1 (h' m).1),
    (w.map_add _ _).trans (max_le (h m).2.1 (h' m).2.1), ?_⟩
  rw [add_sub_add_comm]
  exact (w.map_add _ _).trans (max_le (h m).2.2 (h' m).2.2)

theorem mul (h : LiftPairCloseAt w φ₀ φ₁ C x b) (h' : LiftPairCloseAt w φ₀ φ₁ C y b') :
    LiftPairCloseAt w φ₀ φ₁ C (x * y) (b * b') := fun m => by
  simp only [map_mul, PowerSeries.coeff_mul]
  refine ⟨w.map_sum_le fun q _ => ?_, w.map_sum_le fun q _ => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_mul' (h _).1 (h' _).1
  · rw [map_mul]
    exact mul_le_mul' (h _).2.1 (h' _).2.1
  · rw [← Finset.sum_sub_distrib]
    refine w.map_sum_le fun q _ => ?_
    have e : coeff q.1 (φ₀ x) * coeff q.2 (φ₀ y) - coeff q.1 (φ₁ x) * coeff q.2 (φ₁ y) =
        coeff q.1 (φ₀ x) * (coeff q.2 (φ₀ y) - coeff q.2 (φ₁ y)) +
          (coeff q.1 (φ₀ x) - coeff q.1 (φ₁ x)) * coeff q.2 (φ₁ y) := by
      ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · calc w (coeff q.1 (φ₀ x)) * w (coeff q.2 (φ₀ y) - coeff q.2 (φ₁ y)) ≤ b * (C * b') :=
            mul_le_mul' (h _).1 (h' _).2.2
        _ = C * (b * b') := by ring
    · calc w (coeff q.1 (φ₀ x) - coeff q.1 (φ₁ x)) * w (coeff q.2 (φ₁ y)) ≤ C * b * b' :=
            mul_le_mul' (h _).2.2 (h' _).2.1
        _ = C * (b * b') := by ring

theorem sum {ι : Type*} (s : Finset ι) {x : ι → A}
    (h : ∀ i ∈ s, LiftPairCloseAt w φ₀ φ₁ C (x i) b) :
    LiftPairCloseAt w φ₀ φ₁ C (∑ i ∈ s, x i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem prod_one {ι : Type*} (s : Finset ι) {x : ι → A}
    (h : ∀ i ∈ s, LiftPairCloseAt w φ₀ φ₁ C (x i) 1) :
    LiftPairCloseAt w φ₀ φ₁ C (∏ i ∈ s, x i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using (h i (Finset.mem_insert_self i s)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem pow (h : LiftPairCloseAt w φ₀ φ₁ C x 1) (n : ℕ) : LiftPairCloseAt w φ₀ φ₁ C (x ^ n) 1 := by
  simpa using prod_one (Finset.range n) fun _ _ => h

end LiftPairCloseAt

/-- **Closeness from constants and generators.** If the coefficients of `φ₀(y)`, `φ₁(y)` are at
most `|y|`, and the pair is `C`-close at every `x ∈ K'` with bound `|x|` and at every generator
with bound `1`, then every coefficient of `φ₀(y) - φ₁(y)` is at most `C |y|`. -/
theorem IsAffinoidPresentation.sub_le_of_liftPairCloseAt {r : ℕ} {a : Fin r → P} {C : ℝ≥0}
    (haff : IsAffinoidPresentation w K' A a) (hb₀ : ∀ y m, w (coeff m (φ₀ y)) ≤ w (y : P))
    (hb₁ : ∀ y m, w (coeff m (φ₁ y)) ≤ w (y : P))
    (hK : ∀ x : A, (x : P) ∈ K' → LiftPairCloseAt w φ₀ φ₁ C x (w (x : P)))
    (hG : ∀ ν, LiftPairCloseAt w φ₀ φ₁ C ⟨a ν, (haff.1 ν).1⟩ 1) (y : A) (m : ℕ) :
    w (coeff m (φ₀ y) - coeff m (φ₁ y)) ≤ C * w (y : P) := by
  classical
  let g : Fin r → A := fun ν => ⟨a ν, (haff.1 ν).1⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨c, -, hcK, hcv⟩ := haff.2.2.2 y y.2
  obtain ⟨S, hS⟩ := hcv _ (zero_le.trans_lt hlt)
  let cu : (Fin r →₀ ℕ) → A := fun u => ⟨MvPowerSeries.coeff u c, haff.2.2.1 (hcK u).1⟩
  -- A partial sum `z` of a presentation of `y`.
  let z : A := ∑ u ∈ S, cu u * ∏ i ∈ u.support, g i ^ u i
  have hz : (z : P) = ∑ u ∈ S, MvPowerSeries.coeff u c * u.prod fun i e => a i ^ e := by
    simp only [z, cu, g, Finsupp.prod]; push_cast; rfl
  have hzc : LiftPairCloseAt w φ₀ φ₁ C z (w (y : P)) := LiftPairCloseAt.sum S fun u _ =>
    ((hK (cu u) (hcK u).1).mul (LiftPairCloseAt.prod_one u.support fun i _ =>
      (hG i).pow (u i))).mono (by rw [mul_one]; exact (hcK u).2)
  have hyz : w ((y - z : A) : P) < w (coeff m (φ₀ y) - coeff m (φ₁ y)) := by
    rw [AddSubgroupClass.coe_sub, hz]
    exact hS S subset_rfl
  have e : coeff m (φ₀ y) - coeff m (φ₁ y) =
      (coeff m (φ₀ z) - coeff m (φ₁ z)) + (coeff m (φ₀ (y - z)) - coeff m (φ₁ (y - z))) := by
    simp only [map_sub]; ring
  have h₂ : w (coeff m (φ₀ (y - z)) - coeff m (φ₁ (y - z))) <
      w (coeff m (φ₀ y) - coeff m (φ₁ y)) :=
    (w.map_sub _ _).trans_lt (max_lt ((hb₀ _ m).trans_lt hyz) ((hb₁ _ m).trans_lt hyz))
  have h₃ := (w.map_add (coeff m (φ₀ z) - coeff m (φ₁ z))
    (coeff m (φ₀ (y - z)) - coeff m (φ₁ (y - z)))).trans_lt (max_lt ((hzc m).2.2.trans_lt hlt) h₂)
  rw [← e] at h₃
  exact lt_irrefl _ h₃

/-- **Lemma U.** Two restricted series lifts of the same action on a ring with an affinoid
presentation are uniformly close: `|φ₀(y)_m - φ₁(y)_m| ≤ c |y|` for some `c < 1`. -/
theorem IsRestrictedSeriesLift.exists_sub_le {r : ℕ} {a : Fin r → P}
    (haff : IsAffinoidPresentation w K' A a) (h₀ : IsRestrictedSeriesLift w K' N A D φ₀)
    (h₁ : IsRestrictedSeriesLift w K' N A D φ₁) :
    ∃ c : ℝ≥0, c < 1 ∧ ∀ (y : A) (m : ℕ), w (coeff m (φ₀ y) - coeff m (φ₁ y)) ≤ c * w y := by
  classical
  obtain ⟨c₀, hc₀1, hc₀⟩ := h₀.2.2
  obtain ⟨c₁, hc₁1, hc₁⟩ := h₁.2.2
  let g : Fin r → A := fun ν => ⟨a ν, (haff.1 ν).1⟩
  have hg1 : ∀ ν, w (g ν : P) ≤ 1 := fun ν => (haff.1 ν).2
  -- A common bound below `1` on the generators.
  obtain ⟨ε, -, hε1, hε⟩ := exists_lt_one_bound Finset.univ
    (fun ν => Set.range fun m => w (coeff m (φ₀ (g ν) - φ₁ (g ν))))
    (fun ν _ => ((((h₀.1 (g ν)).1.sub (h₁.1 (g ν)).1).finite (δ := 1 / 2) (by norm_num)).image
      fun m => w (coeff m (φ₀ (g ν) - φ₁ (g ν)))).subset
        (by rintro v ⟨⟨m, rfl⟩, hv⟩; exact ⟨m, hv, rfl⟩))
    (by
      rintro ν - v ⟨m, rfl⟩
      show w (coeff m (φ₀ (g ν) - φ₁ (g ν))) < 1
      rw [map_sub, show coeff m (φ₀ (g ν)) - coeff m (φ₁ (g ν)) =
        (coeff m (φ₀ (g ν)) - D m (g ν)) - (coeff m (φ₁ (g ν)) - D m (g ν)) by ring]
      exact (w.map_sub _ _).trans_lt (max_lt (h₀.2.1 _ (hg1 ν) m) (h₁.2.1 _ (hg1 ν) m)))
  refine ⟨max (max c₀ c₁) ε, max_lt (max_lt hc₀1 hc₁1) hε1,
    haff.sub_le_of_liftPairCloseAt h₀.valuation_coeff_le h₁.valuation_coeff_le
      (fun x hx m' => ⟨h₀.valuation_coeff_le x m', h₁.valuation_coeff_le x m', ?_⟩)
      fun ν m' => ⟨(h₀.valuation_coeff_le _ m').trans (hg1 ν),
        (h₁.valuation_coeff_le _ m').trans (hg1 ν), ?_⟩⟩
  · rcases Nat.eq_zero_or_pos m' with rfl | hm
    · rw [(h₀.1 x).2, (h₁.1 x).2, sub_self, map_zero]
      exact zero_le
    · refine (w.map_sub _ _).trans (max_le ((hc₀ x hx m' hm).trans ?_) ((hc₁ x hx m' hm).trans ?_))
      · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) zero_le
      · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) zero_le
  · rw [mul_one, ← map_sub]
    exact (hε ν (Finset.mem_univ _) _ ⟨m', rfl⟩).trans (le_max_right _ _)

end Compare

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} {φ₀ φ₁ : S.A →+* PowerSeries S.P}

/-- If one restricted series lift of the action of a curve setting is not uniformly small on
`η(K)`, then neither is any other. -/
theorem LiftNotUniformlySmall.of_lift (h₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀)
    (h₁ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₁) (h : S.LiftNotUniformlySmall φ₀) :
    S.LiftNotUniformlySmall φ₁ := by
  obtain ⟨C, hC1, hC⟩ := h₀.exists_sub_le S.aff h₁
  intro c hc
  obtain ⟨g, m, hm, hlt⟩ := h (max c C) (max_lt hc hC1)
  refine ⟨g, m, hm, ?_⟩
  have h₂ : S.w (coeff m (φ₁ ⟨S.η g, S.mem_A g⟩) - coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) <
      S.w (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) := by
    rw [Valuation.map_sub_swap]
    exact (hC _ m).trans_lt
      ((mul_le_mul_of_nonneg_right (le_max_right c C) zero_le).trans_lt hlt)
  rw [Valuation.map_eq_of_sub_lt S.w h₂]
  exact (mul_le_mul_of_nonneg_right (le_max_left c C) zero_le).trans_lt hlt

/-- **Lift independence.** For two restricted series lifts of the action of a curve setting, one
is not uniformly small on `η(K)` if and only if the other is not. -/
theorem liftNotUniformlySmall_congr (h₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀)
    (h₁ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₁) :
    S.LiftNotUniformlySmall φ₀ ↔ S.LiftNotUniformlySmall φ₁ :=
  ⟨LiftNotUniformlySmall.of_lift h₀ h₁, LiftNotUniformlySmall.of_lift h₁ h₀⟩

end CurveSetting

end Arc

end Singularity
