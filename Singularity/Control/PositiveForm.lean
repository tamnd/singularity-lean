/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.SupportingFace
import Singularity.Statements.Control

/-!
# A positive linear form on the monoid of a log chart

Step 1 of the proof of Theorem 9.1.4 of Volume 10 of the handbook chooses a homomorphism `ℓ : Q^gp → ℤ` that is positive on `Q ∖ {0}`. This file proves that such a form exists for a finitely generated submonoid `Q` of `ℤ^r` with no units other than `0`, and that the monoid of a log chart has no such units.

## The proof

Let `T` be the nonzero generators of `Q`. For each `g ∈ T`, the vector `-g` is not a nonnegative rational combination of the vectors of `T`: clearing denominators would give `D g + ∑ n_h h = 0` with `D > 0` and `n_h ≥ 0`, so `-g ∈ Q` and `g = 0`. Farkas' lemma (`Toric.farkas_finset`) gives a rational form `m_g` that is nonnegative on `T` and positive at `g`. The sum of the `m_g`, with its denominators cleared, is positive on `T` and so on every nonzero element of `Q`.

## Main results

* `exists_pos_dotProduct_of_fg`: a finitely generated submonoid of `ℤ^r` with no units other than `0` has an integral form that is positive on its nonzero elements.
* `LogChart.eq_zero_of_neg_mem`: the monoid of a log chart has no units other than `0`.
* `LogChart.exists_pos_dotProduct`: the form `ℓ` of Step 1 of Theorem 9.1.4.
-/

open scoped Matrix

namespace Singularity

/-- Clearing denominators: for finitely many rationals `c_i` there is `D > 0` with every `D c_i` an integer. -/
theorem exists_nat_mul_eq_intCast {ι : Type*} (s : Finset ι) (c : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ n : ι → ℤ, ∀ i ∈ s, (D : ℚ) * c i = n i := by
  classical
  refine ⟨∏ i ∈ s, (c i).den, Finset.prod_pos fun i _ => (c i).den_pos,
    fun i => (c i).num * ∏ j ∈ s.erase i, ((c j).den : ℤ), fun i hi => ?_⟩
  rw [← Finset.mul_prod_erase s _ hi]
  push_cast
  rw [← Rat.mul_den_eq_num (c i)]
  ring

variable {r : ℕ}

/-- A form that is positive on the nonzero elements of a finite set `s` is positive on the nonzero elements of the monoid that `s` generates. -/
theorem pos_dotProduct_of_mem_closure {s : Finset (Fin r → ℤ)} {ℓ : Fin r → ℤ}
    (hs : ∀ g ∈ s, g ≠ 0 → 0 < ℓ ⬝ᵥ g) {a : Fin r → ℤ}
    (ha : a ∈ AddSubmonoid.closure (s : Set (Fin r → ℤ))) (ha0 : a ≠ 0) : 0 < ℓ ⬝ᵥ a := by
  suffices hP : 0 ≤ ℓ ⬝ᵥ a ∧ (a ≠ 0 → 0 < ℓ ⬝ᵥ a) from hP.2 ha0
  clear ha0
  induction ha using AddSubmonoid.closure_induction with
  | mem g hg =>
    by_cases h0 : g = 0
    · subst h0
      simp
    · have := hs g hg h0
      exact ⟨this.le, fun _ => this⟩
  | zero => simp
  | add a b _ _ ha hb =>
    refine ⟨by rw [dotProduct_add]; exact add_nonneg ha.1 hb.1, fun hab => ?_⟩
    rw [dotProduct_add]
    by_cases ha0 : a = 0
    · subst ha0
      exact add_pos_of_nonneg_of_pos ha.1 (hb.2 fun hb0 => hab (by simp [hb0]))
    · exact add_pos_of_pos_of_nonneg (ha.2 ha0) hb.1

/-- **A positive form** (Step 1 of Theorem 9.1.4 of Volume 10). Let `Q ⊆ ℤ^r` be a finitely generated submonoid whose only element with its negative in `Q` is `0`. Then some integral form `ℓ` is positive on every nonzero element of `Q`. -/
theorem exists_pos_dotProduct_of_fg {Q : AddSubmonoid (Fin r → ℤ)} (hfg : Q.FG)
    (hpt : ∀ a ∈ Q, -a ∈ Q → a = 0) :
    ∃ ℓ : Fin r → ℤ, ∀ a ∈ Q, a ≠ 0 → 0 < ℓ ⬝ᵥ a := by
  classical
  obtain ⟨s, hs⟩ := hfg.exists_minimal_closure_eq
  obtain rfl := hs.prop
  set T := s.filter (· ≠ 0) with hT
  have hTs : ∀ h ∈ T, h ∈ AddSubmonoid.closure (s : Set (Fin r → ℤ)) := fun h hh =>
    AddSubmonoid.subset_closure (Finset.mem_filter.mp hh).1
  -- for each `g ∈ T` a rational form, nonnegative on `T` and positive at `g`
  have key : ∀ g ∈ T, ∃ m : Fin r → ℚ,
      (∀ h ∈ T, 0 ≤ m ⬝ᵥ fun i => (h i : ℚ)) ∧ 0 < m ⬝ᵥ fun i => (g i : ℚ) := by
    intro g hg
    suffices hnot : ∀ c : (Fin r → ℤ) → ℚ, (∀ h ∈ T, 0 ≤ c h) →
        (-fun i => (g i : ℚ)) ≠ ∑ h ∈ T, c h • fun i => (h i : ℚ) by
      obtain ⟨m, hm, hy⟩ :=
        Toric.farkas_finset T (fun h i => (h i : ℚ)) (-fun i => (g i : ℚ)) hnot
      refine ⟨m, hm, ?_⟩
      rw [dotProduct_neg] at hy
      linarith
    intro c hc heq
    obtain ⟨D, hD, n, hn⟩ := exists_nat_mul_eq_intCast T c
    have hn0 : ∀ h ∈ T, 0 ≤ n h := fun h hh => by
      have : (0 : ℚ) ≤ n h := hn h hh ▸ mul_nonneg (Nat.cast_nonneg D) (hc h hh)
      exact_mod_cast this
    have hz : (D : ℤ) • g + ∑ h ∈ T, n h • h = 0 := by
      funext i
      have hi := congrFun heq i
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have h2 : (((D : ℤ) * g i + ∑ h ∈ T, n h * h i : ℤ) : ℚ) = 0 := by
        push_cast
        rw [Finset.sum_congr rfl fun h hh => by rw [← hn h hh], ← neg_neg ((g i : ℚ)), hi,
          mul_neg, Finset.mul_sum, neg_add_eq_zero]
        exact Finset.sum_congr rfl fun h _ => by ring
      have h3 : (D : ℤ) * g i + ∑ h ∈ T, n h * h i = 0 := by exact_mod_cast h2
      simpa [Finset.sum_apply] using h3
    have hneg : -g = (D - 1 : ℕ) • g + ∑ h ∈ T, (n h).toNat • h := by
      have e : ∀ h ∈ T, (n h).toNat • h = n h • h := fun h hh => by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (hn0 h hh)]
      rw [Finset.sum_congr rfl e, ← natCast_zsmul, Nat.cast_sub hD, Nat.cast_one]
      linear_combination (norm := module) -hz
    have hgQ : -g ∈ AddSubmonoid.closure (s : Set (Fin r → ℤ)) := by
      rw [hneg]
      exact add_mem (nsmul_mem (hTs g hg) _) (sum_mem fun h hh => nsmul_mem (hTs h hh) _)
    exact (Finset.mem_filter.mp hg).2 (hpt g (hTs g hg) hgQ)
  choose! M hM0 hMpos using key
  obtain ⟨D, hD, ℓ, hℓ⟩ := exists_nat_mul_eq_intCast Finset.univ (∑ g ∈ T, M g)
  -- `ℓ` is positive on `T`
  have hpos : ∀ h ∈ T, 0 < ℓ ⬝ᵥ h := fun h hh => by
    have hle : M h ⬝ᵥ (fun i => (h i : ℚ)) ≤ (∑ g ∈ T, M g) ⬝ᵥ fun i => (h i : ℚ) := by
      rw [sum_dotProduct]
      exact Finset.single_le_sum (f := fun g => M g ⬝ᵥ fun i => (h i : ℚ))
        (fun g hg => hM0 g hg h hh) hh
    have hq : ((ℓ ⬝ᵥ h : ℤ) : ℚ) = D * ((∑ g ∈ T, M g) ⬝ᵥ fun i => (h i : ℚ)) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hℓ i (Finset.mem_univ i)]
      ring
    have : (0 : ℚ) < ((ℓ ⬝ᵥ h : ℤ) : ℚ) := by
      rw [hq]
      exact mul_pos (Nat.cast_pos.mpr hD) (lt_of_lt_of_le (hMpos h hh) hle)
    exact_mod_cast this
  exact ⟨ℓ, fun a ha => pos_dotProduct_of_mem_closure
    (fun g hg h0 => hpos g (Finset.mem_filter.mpr ⟨hg, h0⟩)) ha⟩

namespace LogChart

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)

/-- The monoid of a log chart has no units other than `0`: if `a` and `-a` lie in `Q`, then `e^a e^(-a) = e^0 = 1`, so `e^a` is a unit and `a = 0`. -/
theorem eq_zero_of_neg_mem {a : Fin C.rank → ℤ} (ha : a ∈ C.monoid) (hna : -a ∈ C.monoid) :
    a = 0 := by
  by_contra h
  refine C.not_isUnit ⟨a, ha⟩ (fun h' => h (congrArg Subtype.val h')) ?_
  refine IsUnit.of_mul_eq_one (C.mono ⟨-a, hna⟩) ?_
  rw [← C.mono_add, ← C.mono_zero]
  congr 1
  ext1
  simp

/-- **The form `ℓ` of Step 1 of Theorem 9.1.4** (Volume 10): an integral form on `ℤ^r` that is positive on every nonzero element of the monoid `Q` of a log chart. -/
theorem exists_pos_dotProduct :
    ∃ ℓ : Fin C.rank → ℤ, ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a :=
  exists_pos_dotProduct_of_fg C.isToric.fg fun _ ha hna => C.eq_zero_of_neg_mem ha hna

end LogChart

end Singularity
