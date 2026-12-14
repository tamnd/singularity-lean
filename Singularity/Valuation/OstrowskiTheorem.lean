/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Ostrowski
import Singularity.Valuation.RatFuncPlaces

/-!
# The theorem of Ostrowski

This file proves Volume 3, Theorem 3.1.4 of the handbook, the theorem of Ostrowski, for each henselian valued field, and its Corollary 3.2.2. Let `(K, v)` be a henselian valued field whose residue field has characteristic exponent `p`, and let `L / K` be a finite extension of degree `n`, with the unique extension `w` of `v` to `L`. Let `e` be the ramification index and `f` the inertia degree of `w` over `v`. Then `n = p ^ ν e f` for some `ν`. So if `p = 1`, or if `p` does not divide `n`, then `n = e f`, and `L / K` has no defect.

The proof is Theorem 4.4.4 of Volume 10 of the handbook, the same statement in the form `d = p ^ ν` for the defect `d = n / (e f)`, which is `Singularity.Monomialization.exists_defect_eq_pow_of_isHenselian`. A henselian field is one with a unique extension of `v` to each algebraic extension (`Singularity.Monomialization.IsHenselian`). Since `e` and `f` are positive for a finite extension, `d = p ^ ν` gives `n = p ^ ν e f`. Corollary 3.2.2 then follows from `Singularity.mul_eq_of_eq_pow_mul`.

## Main results

* `Singularity.finrank_eq_pow_mul_ramificationIndex_mul_inertiaDegree`: Volume 3, Theorem 3.1.4 of the handbook.
* `Singularity.ramificationIndex_mul_inertiaDegree_eq_finrank_of_not_dvd`: Volume 3, Corollary 3.2.2 of the handbook, the case with no defect.
-/

open IsLocalRing

universe u

namespace Singularity

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Volume 3, Theorem 3.1.4 of the handbook, the theorem of Ostrowski. Let `(K, v)` be a henselian valued field whose residue field has characteristic exponent `p`, and let `L / K` be a finite extension with the extension `w` of `v` to `L`. Then `[L : K] = p ^ ν e f` for some `ν`, where `e` is the ramification index and `f` the inertia degree of `w` over `v`. -/
theorem finrank_eq_pow_mul_ramificationIndex_mul_inertiaDegree (V : ValuationSubring K)
    (hV : Monomialization.IsHenselian V) (p : ℕ) [ExpChar (ResidueField V) p]
    (W : ValuationSubring L) (hW : Monomialization.IsExtension V W) :
    ∃ ν : ℕ, Module.finrank K L =
      p ^ ν * (Monomialization.ramificationIndex K W * Monomialization.inertiaDegree K W) := by
  obtain ⟨ν, hν⟩ := Monomialization.exists_defect_eq_pow_of_isHenselian V hV p W hW
  have hef := Nat.mul_pos (Monomialization.ramificationIndex_pos K W)
    (Monomialization.inertiaDegree_pos K W)
  refine ⟨ν, ?_⟩
  rw [Monomialization.defect, div_eq_iff (by exact_mod_cast hef.ne')] at hν
  exact_mod_cast hν

/-- Volume 3, Corollary 3.2.2 of the handbook, the case with no defect. Let `(K, v)` be a henselian valued field whose residue field has characteristic exponent `p`, and let `L / K` be a finite extension of degree `n` with the extension `w` of `v` to `L`. If `p = 1`, that is, the residue field has characteristic `0`, or if `p` does not divide `n`, then `e f = n`. -/
theorem ramificationIndex_mul_inertiaDegree_eq_finrank_of_not_dvd (V : ValuationSubring K)
    (hV : Monomialization.IsHenselian V) (p : ℕ) [ExpChar (ResidueField V) p]
    (W : ValuationSubring L) (hW : Monomialization.IsExtension V W)
    (hp : p = 1 ∨ ¬ p ∣ Module.finrank K L) :
    Monomialization.ramificationIndex K W * Monomialization.inertiaDegree K W =
      Module.finrank K L := by
  obtain ⟨ν, hν⟩ := finrank_eq_pow_mul_ramificationIndex_mul_inertiaDegree V hV p W hW
  refine mul_eq_of_eq_pow_mul ?_ hν
  rcases hp with hp | hp
  · exact Or.inl hp
  · rcases expChar_is_prime_or_one (ResidueField V) p with h | h
    · exact Or.inr ⟨h, hp⟩
    · exact Or.inl h

end Singularity
