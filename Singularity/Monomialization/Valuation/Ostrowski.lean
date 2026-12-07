/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.PGroup
import Singularity.Monomialization.Valuation.Fundamental

/-!
# Ostrowski's lemma

Theorem 4.4.4 of Volume 10 of the handbook. Let `(K, v)` be a henselian valued field with residue characteristic exponent `p`. For every finite extension `L / K`, `[L : K] = d e f` with `d = d(L / K) = p^ν`.

The book proves it in Section 4.5 as Corollary 4.5.5. Step 1 treats purely inseparable extensions directly. Steps 2 to 4 use the main theorem of ramification theory, Theorem 4.5.3, which the book cites as Appendix A.4.12 [EP, Theorems 5.2.7, 5.2.9 and 5.3.3]. Mathlib does not have it. This file proves Step 1 and keeps the general statement as a named input.

## Main results

* `Singularity.Monomialization.exists_defect_eq_pow_of_isPurelyInseparable`: Step 1 of the proof of Corollary 4.5.5. If `L / K` is finite and purely inseparable and `p` is the characteristic exponent of `K`, then `d(w / v)` is a power of `p` for every valuation `w` of `L`.
* `Singularity.Monomialization.isDefectless_of_charZero`: if `v` is henselian and `κ_v` has characteristic `0`, every finite extension of `K` is defectless, given the named input.

## Named inputs

* `Singularity.Monomialization.OstrowskiLemma`: Theorem 4.4.4, Corollary 4.5.5 of the book, deduced there from the theorem of ramification theory of Appendix A.4.12.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section PurelyInseparable

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- If `[L : K] = p^m`, `e = p^a` and `f = p^b`, then the defect `d = [L : K] / (e f)` is a power of `p`. -/
theorem exists_defect_eq_pow [FiniteDimensional K L] (W : ValuationSubring L) {p m a b : ℕ} (hp : 0 < p)
    (hn : Module.finrank K L = p ^ m) (he : ramificationIndex K W = p ^ a)
    (hf : inertiaDegree K W = p ^ b) : ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν := by
  rcases Nat.lt_or_ge 1 p with h1 | h1
  · have hle := ramificationIndex_mul_inertiaDegree_le_finrank K W
    rw [hn, he, hf, ← pow_add, Nat.pow_le_pow_iff_right h1] at hle
    obtain ⟨c, rfl⟩ : ∃ c, m = a + b + c := ⟨m - (a + b), by omega⟩
    refine ⟨c, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [defect, hn, he, hf]
    push_cast
    field_simp
    ring
  · obtain rfl : p = 1 := by omega
    refine ⟨0, ?_⟩
    rw [defect, hn, he, hf]
    simp

/-- The value group `Γ_w / Γ_v` is a `p`-group when every element of `L` has a `p^n`-th power in `K`. -/
theorem isPGroup_quotient_valueGroup (p : ℕ) [ExpChar K p] [IsPurelyInseparable K L]
    (W : ValuationSubring L) : IsPGroup p (W.ValueGroupˣ ⧸ valueGroupImage K W) := by
  intro g
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x, rfl⟩ := unitsValuation_surjective W u
  obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K p (x : L)
  refine ⟨n, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine mem_valueGroupImage W c _ ?_
  rw [hc, map_pow, Units.val_pow_eq_pow_val]
  rfl

/-- The residue field `κ_w` is purely inseparable over the image of `κ_v`, when `L / K` is purely inseparable of characteristic exponent `p`. -/
theorem isPurelyInseparable_residueImage (p : ℕ) [ExpChar K p] [IsPurelyInseparable K L]
    (W : ValuationSubring L) [ExpChar (residueImage K W) p] :
    IsPurelyInseparable (residueImage K W) (ResidueField W) := by
  refine (isPurelyInseparable_iff_pow_mem _ p).mpr fun r => ?_
  obtain ⟨y, rfl⟩ := residue_surjective r
  obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K p (y : L)
  have hcW : algebraMap K L c ∈ W := by
    rw [hc]
    exact W.pow_mem y.2 _
  obtain ⟨f, hf⟩ := exists_algebraMap_residueImage_eq W c hcW
  refine ⟨n, f, ?_⟩
  rw [hf, ← map_pow]
  exact congrArg (residue W) (Subtype.ext hc)

/-- **Corollary 4.5.5, Step 1: purely inseparable extensions.** Let `L / K` be finite and purely inseparable, `p` the characteristic exponent of `K`, and `w` a valuation of `L`. Then the defect `d(w / v)` is a power of `p`. Indeed `[L : K] = p^m`, `Γ_w / Γ_v` is a finite `p`-group, and `κ_w / κ_v` is purely inseparable. -/
theorem exists_defect_eq_pow_of_isPurelyInseparable [FiniteDimensional K L] (p : ℕ)
    [hp : ExpChar K p] [IsPurelyInseparable K L] (W : ValuationSubring L) : ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν := by
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow K L p
  cases hp with
  | zero =>
    have hle := ramificationIndex_mul_inertiaDegree_le_finrank K W
    rw [hm, one_pow] at hle
    have h1 := le_antisymm hle (Nat.mul_pos (ramificationIndex_pos K W) (inertiaDegree_pos K W))
    exact exists_defect_eq_pow W one_pos (a := 0) (b := 0) hm
      (by rw [pow_zero]; exact Nat.eq_one_of_mul_eq_one_right h1)
      (by rw [pow_zero]; exact Nat.eq_one_of_mul_eq_one_left h1)
  | prime hprime =>
    have : Fact p.Prime := ⟨hprime⟩
    have : Finite (W.ValueGroupˣ ⧸ valueGroupImage K W) :=
      finite_quotient_valueGroup_of_finiteDimensional (K := K) W (valueGroupImage K W)
        (mem_valueGroupImage W)
    have : FiniteDimensional (residueImage K W) (ResidueField W) :=
      finiteDimensional_residueField_of_finiteDimensional (K := K) W
        (exists_algebraMap_residueImage_eq W)
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hpW : (p : W) = 0 := Subtype.ext (by simp)
    have : CharP (ResidueField W) p :=
      (CharP.charP_iff_prime_eq_zero hprime).mpr (by rw [← map_natCast (residue W), hpW, map_zero])
    have := isPurelyInseparable_residueImage (K := K) p W
    obtain ⟨a, ha⟩ := (IsPGroup.iff_card.mp (isPGroup_quotient_valueGroup (K := K) p W))
    obtain ⟨b, hb⟩ := IsPurelyInseparable.finrank_eq_pow (residueImage K W) (ResidueField W) p
    exact exists_defect_eq_pow W hprime.pos hm (by rw [ramificationIndex_eq_card, ha]) hb

end PurelyInseparable

section Henselian

/-- **Theorem 4.4.4, Ostrowski's lemma**, Corollary 4.5.5 of the book. Let `(K, v)` be a henselian valued field with residue characteristic exponent `p`, and `L / K` a finite extension, with the unique extension `w` of `v` to `L`. Then the defect `d(L / K)` is a power `p^ν` of `p`. The book deduces it from the main theorem of ramification theory, Theorem 4.5.3, cited as Appendix A.4.12 [EP, Theorems 5.2.7, 5.2.9 and 5.3.3]. Mathlib does not have the ramification groups of a henselian field. This is a definition of a proposition. -/
def OstrowskiLemma : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (V : ValuationSubring K), IsHenselian V → ∀ (p : ℕ) [ExpChar (ResidueField V) p]
    (W : ValuationSubring L), IsExtension V W → ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν

variable {K : Type u} [Field K]

/-- **Theorem 4.4.4, residue characteristic zero.** Let `(K, v)` be henselian with residue field of characteristic `0`. Given the named input `OstrowskiLemma`, every finite extension of `K` is defectless. -/
theorem isDefectless_of_charZero (h : OstrowskiLemma.{u}) (V : ValuationSubring K)
    (hV : IsHenselian V) [CharZero (ResidueField V)] : IsDefectless V := by
  intro L _ _ _ W hW
  obtain ⟨ν, hν⟩ := h K L V hV 1 W hW
  rw [IsDefectlessExtension, hν, Nat.cast_one, one_pow]

end Henselian

end Singularity.Monomialization
