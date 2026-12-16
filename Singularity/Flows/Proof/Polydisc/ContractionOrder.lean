/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckOrderP

/-!
# Finite groups of contracting polydisc automorphisms are `p`-groups

This file is part of the quotient tail M1 of item F25 of the plan for Statement F (issue #1434).
Let `Γ` be a finite group acting through a map `ρ` by automorphisms of the closed unit polydisc
over a spherically complete field of characteristic `p`, with `ρ 1 = X` and `ρ (a * b)` the
substitution of `ρ a` into `ρ b`. If every `ρ a` moves points by less than `1` and only `1` acts as
the identity, then `Γ` is a `p`-group. The statements ask only for the group law and the
automorphisms, not for a deck set of a model.

## Main results

* `Singularity.Polydisc.eq_X_of_displacementNorm_eq_zero`: an integral family with displacement
  `0` is the identity family.
* `Singularity.Polydisc.pow_eq_iterate`: `ρ (a ^ n)` is the `n`-th iterate of composition with
  `ρ a`.
* `Singularity.Polydisc.displacementNorm_pow_le`: the displacement of `ρ (a ^ (p ^ e))` is at most
  the `p ^ e`-th power of that of `ρ a`.
* `Singularity.Polydisc.isPGroup_of_displacementNorm_lt_one`: the group is a `p`-group.

## Proof

The powers of `a` act through iterates, and in characteristic `p` the `p ^ e`-th iterate of a map
with displacement `r` has displacement at most `r ^ (p ^ e)`
(`valuation_coeff_comp_iterate_sub_le`). The group is finite, so the positive displacements have
a least element `ε`. Once `r ^ e < ε`, the displacement of `ρ (a ^ (p ^ e))` is below `ε`, so it
is `0`, and `ρ (a ^ (p ^ e)) = X` gives `a ^ (p ^ e) = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- An integral family with displacement `0` is the identity family. -/
theorem eq_X_of_displacementNorm_eq_zero {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (h : displacementNorm w δ = 0) :
    δ = fun m => X m := by
  funext m
  ext e
  have h0 := valuation_coeff_sub_X_le_of_displacementNorm_le hδ (c := 0) (by simp [h]) m e
  rw [← sub_eq_zero, ← map_sub]
  exact (Valuation.zero_iff w).1 (nonpos_iff_eq_zero.1 h0)

variable {Γ : Type*} {ρ : Γ → Fin j → MvPowerSeries (Fin j) P}

/-- The powers of `a` act through the iterates of composition with `ρ a`. -/
theorem pow_eq_iterate [Monoid Γ] (hone : ρ 1 = fun m => X m)
    (hmul : ∀ a b, ρ (a * b) = compFamily w (ρ b) (ρ a)) (a : Γ) :
    ∀ n : ℕ, ρ (a ^ n) = (compFamily w (ρ a))^[n] fun m => X m
  | 0 => by rw [pow_zero, hone]; rfl
  | n + 1 => by
    rw [pow_succ, hmul, Function.iterate_succ_apply', pow_eq_iterate hone hmul a n]

variable {p : ℕ} [Fact p.Prime] [CharP P p] (hsc : IsSphericallyComplete w)
include hsc

/-- **Contraction under `p`-th powers.** In characteristic `p`, the displacement of
`ρ (a ^ (p ^ e))` is at most the `p ^ e`-th power of the displacement of `ρ a`. -/
theorem displacementNorm_pow_le [Monoid Γ] (hone : ρ 1 = fun m => X m)
    (hmul : ∀ a b, ρ (a * b) = compFamily w (ρ b) (ρ a))
    (haut : ∀ a, IsUnitPolydiscAutomorphism w (ρ a)) (a : Γ) (e : ℕ) :
    displacementNorm w (ρ (a ^ p ^ e)) ≤ displacementNorm w (ρ a) ^ p ^ e := by
  have hr := displacementNorm_nonneg (w := w) (ρ a)
  have hc := valuation_coeff_sub_X_le_of_displacementNorm_le (c := ⟨_, hr⟩) (haut a).1 le_rfl
  rw [pow_eq_iterate hone hmul]
  refine Real.iSup_le (fun m => ?_) (pow_nonneg hr _)
  refine unitNorm_le_of_forall_le (pow_nonneg hr _) fun u => ?_
  have h := valuation_coeff_comp_iterate_sub_le (B := 1) hsc (haut a).1 (haut a).2.1 hc
    (hasIntegralCoeffs_X w m) e u
  rw [compFamily_iterate_apply]
  rw [one_mul] at h
  exact_mod_cast h

/-- **Finite contracting actions are `p`-groups.** Let a finite group `Γ` act through `ρ` by unit
polydisc automorphisms in characteristic `p`, with only `1` acting as the identity. If every
`ρ a` has displacement `< 1`, then `Γ` is a `p`-group. -/
theorem isPGroup_of_displacementNorm_lt_one [Group Γ] [Finite Γ] (hone : ρ 1 = fun m => X m)
    (hmul : ∀ a b, ρ (a * b) = compFamily w (ρ b) (ρ a))
    (haut : ∀ a, IsUnitPolydiscAutomorphism w (ρ a)) (hinj : ∀ a, (ρ a = fun m => X m) → a = 1)
    (hlt : ∀ a, displacementNorm w (ρ a) < 1) : IsPGroup p Γ := by
  -- `ε` is the least positive displacement, or `1` if there is none.
  set D : Finset ℝ := insert 1
    ((Set.finite_range fun a => displacementNorm w (ρ a)).toFinset.filter (0 < ·))
  have hD : D.Nonempty := Finset.insert_nonempty _ _
  have hε : 0 < D.min' hD := (Finset.lt_min'_iff _ _).2 fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [one_pos, (Finset.mem_filter.1 hx).2]
  intro a
  have hr := displacementNorm_nonneg (w := w) (ρ a)
  obtain ⟨e, he⟩ := _root_.exists_pow_lt_of_lt_one hε (hlt a)
  refine ⟨e, hinj _ (eq_X_of_displacementNorm_eq_zero (haut _).1 ?_)⟩
  by_contra hne
  have hpos := lt_of_le_of_ne (displacementNorm_nonneg (w := w) (ρ (a ^ p ^ e))) (Ne.symm hne)
  have hle := D.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.2
    ⟨(Set.Finite.mem_toFinset _).2 ⟨a ^ p ^ e, rfl⟩, hpos⟩))
  have hpe : e ≤ p ^ e := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact hle.not_gt ((displacementNorm_pow_le hsc hone hmul haut a e).trans_lt
    ((pow_le_pow_of_le_one hr (hlt a).le hpe).trans_lt he))

end Singularity.Polydisc
