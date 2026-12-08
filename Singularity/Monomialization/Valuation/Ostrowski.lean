/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Singularity.Monomialization.Valuation.Multiplicativity
import Singularity.Monomialization.Valuation.Ramification

/-!
# Ostrowski's lemma

Theorem 4.4.4 of Volume 10 of the handbook. Let `(K, v)` be a henselian valued field with residue characteristic exponent `p`. For every finite extension `L / K`, `[L : K] = d e f` with `d = d(L / K) = p^ν`.

The book proves it in Section 4.5 as Corollary 4.5.5, in four steps. Step 1 treats purely inseparable extensions directly. Step 2 treats Galois extensions with the main theorem of ramification theory, Theorem 4.5.3, which the book cites as Appendix A.4.12 [EP, Theorems 5.2.7, 5.2.9 and 5.3.3]. Mathlib does not have it, and it is the named input `RamificationTheory` of `Singularity/Monomialization/Valuation/Ramification.lean`. Step 3 treats separable extensions with a Galois closure, and Step 4 the general case with the separable closure. Each step uses Proposition 4.4.5, `defect_mul`.

## Main results

* `Singularity.Monomialization.exists_defect_eq_pow_of_isPurelyInseparable`: Step 1. If `L / K` is finite and purely inseparable and `p` is the characteristic exponent of `K`, then `d(w / v)` is a power of `p` for every valuation `w` of `L`.
* `Singularity.Monomialization.exists_defect_eq_pow_of_isGalois`: Step 2, for `L / K` finite Galois.
* `Singularity.Monomialization.exists_defect_eq_pow_of_isSeparable`: Step 3, for `L / K` finite separable.
* `Singularity.Monomialization.exists_defect_eq_pow_of_isHenselian`: Theorem 4.4.4, for every finite extension.
* `Singularity.Monomialization.isDefectless_of_charZero`: if `v` is henselian and `κ_v` has characteristic `0`, every finite extension of `K` is defectless.

All of them except Step 1 take `RamificationTheory` as a hypothesis.

## Choices

Step 3 of the book compares the ramification fields of `N / K` and `N / L` for a Galois closure `N` of `L / K`. Here Step 3 applies Step 2 to `N / K` and to `N / L` directly. Then `d(N / K) = p^a`, `d(N / L) = p^b`, and `d(N / K) = d(N / L) d(L / K)`, so `d(L / K) = p^(a - b)`, since `d(L / K) ≥ 1`. The Galois closure is the normal closure of `L / K` in an algebraic closure of `L`.

In Step 4 the field `K` may have characteristic `0` and a residue field of characteristic `p`. Then the separable closure of `K` in `L` is `L`, and Step 1 gives `d = 1`.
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

/-- A trivial extension has defect `1`. -/
theorem defect_eq_one_of_finrank_eq_one [FiniteDimensional K L] (W : ValuationSubring L)
    (h : Module.finrank K L = 1) : defect K W = 1 := by
  have hle := ramificationIndex_mul_inertiaDegree_le_finrank K W
  rw [h] at hle
  have h1 := le_antisymm hle (Nat.mul_pos (ramificationIndex_pos K W) (inertiaDegree_pos K W))
  rw [defect, h, ← Nat.cast_mul, h1]
  norm_num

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

/-- Let `L / K` be finite with `[L : K] = p^m`, `Γ_w / Γ_v` a `p`-group and `κ_w / κ_v` purely inseparable, where `p` is the characteristic exponent of `κ_w`. Then `e` and `f` are powers of `p`, and so is the defect `d(w / v)`. -/
theorem exists_defect_eq_pow_of_isPGroup [FiniteDimensional K L] (W : ValuationSubring L) (p : ℕ)
    [hp : ExpChar (ResidueField W) p] {m : ℕ} (hn : Module.finrank K L = p ^ m)
    (hΓ : IsPGroup p (W.ValueGroupˣ ⧸ valueGroupImage K W))
    (hκ : IsPurelyInseparable (residueImage K W) (ResidueField W)) :
    ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν := by
  cases hp with
  | zero =>
    rw [one_pow] at hn
    exact ⟨0, by rw [pow_zero]; exact defect_eq_one_of_finrank_eq_one W hn⟩
  | prime hprime =>
    have : Fact p.Prime := ⟨hprime⟩
    have : Finite (W.ValueGroupˣ ⧸ valueGroupImage K W) :=
      finite_quotient_valueGroup_of_finiteDimensional (K := K) W (valueGroupImage K W)
        (mem_valueGroupImage W)
    have : FiniteDimensional (residueImage K W) (ResidueField W) :=
      finiteDimensional_residueField_of_finiteDimensional (K := K) W
        (exists_algebraMap_residueImage_eq W)
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hΓ
    obtain ⟨b, hb⟩ := IsPurelyInseparable.finrank_eq_pow (residueImage K W) (ResidueField W) p
    exact exists_defect_eq_pow W hprime.pos hn (by rw [ramificationIndex_eq_card, ha]) hb

/-- **Corollary 4.5.5, Step 1: purely inseparable extensions.** Let `L / K` be finite and purely inseparable, `p` the characteristic exponent of `K`, and `w` a valuation of `L`. Then the defect `d(w / v)` is a power of `p`. Indeed `[L : K] = p^m`, `Γ_w / Γ_v` is a finite `p`-group, and `κ_w / κ_v` is purely inseparable. -/
theorem exists_defect_eq_pow_of_isPurelyInseparable [FiniteDimensional K L] (p : ℕ)
    [hp : ExpChar K p] [IsPurelyInseparable K L] (W : ValuationSubring L) : ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν := by
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow K L p
  cases hp with
  | zero =>
    rw [one_pow] at hm
    exact ⟨0, by rw [pow_zero]; exact defect_eq_one_of_finrank_eq_one W hm⟩
  | prime hprime =>
    have : Fact p.Prime := ⟨hprime⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hpW : (p : W) = 0 := Subtype.ext (by simp)
    have : CharP (ResidueField W) p :=
      (CharP.charP_iff_prime_eq_zero hprime).mpr (by rw [← map_natCast (residue W), hpW, map_zero])
    exact exists_defect_eq_pow_of_isPGroup W p hm (isPGroup_quotient_valueGroup p W)
      (isPurelyInseparable_residueImage p W)

end PurelyInseparable

/-- If `p^a = p^b d` with `d ≥ 1`, then `d` is a power of `p`. -/
theorem exists_eq_pow_of_pow_eq_pow_mul {p a b : ℕ} {d : ℚ} (hp : 0 < p) (hd : 1 ≤ d)
    (h : (p : ℚ) ^ a = p ^ b * d) : ∃ ν : ℕ, d = (p : ℚ) ^ ν := by
  rcases Nat.lt_or_ge 1 p with h1 | h1
  · have hp1 : (1 : ℚ) < p := by exact_mod_cast h1
    have hpb : (0 : ℚ) < (p : ℚ) ^ b := by positivity
    have hb : b ≤ a := by
      by_contra hlt
      have h2 := mul_le_mul_of_nonneg_left hd hpb.le
      rw [mul_one, ← h] at h2
      exact absurd h2 (not_le.mpr (pow_lt_pow_right₀ hp1 (not_le.mp hlt)))
    refine ⟨a - b, mul_left_cancel₀ hpb.ne' ?_⟩
    rw [← h, ← pow_add, Nat.add_sub_cancel' hb]
  · obtain rfl : p = 1 := by omega
    refine ⟨0, ?_⟩
    simp only [Nat.cast_one, one_pow, one_mul] at h ⊢
    exact h.symm

/-- If `κ_v` has characteristic exponent `p` and `K` has characteristic exponent `q`, then `q = 1` or `q = p`. -/
theorem eq_one_or_eq_of_expChar_residueField {K : Type u} [Field K] (V : ValuationSubring K) (q p : ℕ)
    [hq : ExpChar K q] [ExpChar (ResidueField V) p] : q = 1 ∨ q = p := by
  cases hq with
  | zero => exact Or.inl rfl
  | prime hprime =>
    have hqV : (q : V) = 0 := Subtype.ext (by simp)
    have : CharP (ResidueField V) q :=
      (CharP.charP_iff_prime_eq_zero hprime).mpr (by rw [← map_natCast (residue V), hqV, map_zero])
    exact Or.inr (ExpChar.eq (ExpChar.prime hprime) ‹ExpChar (ResidueField V) p›)

section Henselian

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Corollary 4.5.5, Step 2: Galois extensions.** Let `(K, v)` be henselian with residue characteristic exponent `p`, and `L / K` finite Galois with the extension `w` of `v`. Given the named input `RamificationTheory`, the defect `d(L / K)` is a power of `p`. By Theorem 4.5.3 and Proposition 4.4.5, `d(L / K) = d(L / K^V)` for the ramification field `K^V`, and `[L : K^V]`, `e(L / K^V)` and `f(L / K^V)` are powers of `p`. -/
theorem exists_defect_eq_pow_of_isGalois (hR : RamificationTheory.{u}) [FiniteDimensional K L]
    [IsGalois K L] (V : ValuationSubring K) (hV : IsHenselian V) (p : ℕ)
    [ExpChar (ResidueField V) p] (W : ValuationSubring L) (hW : IsExtension V W) :
    ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν := by
  obtain ⟨hd, ⟨a, ha⟩, hΓ, hκ, -, -⟩ := hR K L V hV p W hW
  have : ExpChar (ResidueField W) p := hW.expChar_residueField p
  obtain ⟨ν, hν⟩ := exists_defect_eq_pow_of_isPGroup W p ha hΓ hκ
  have hd' : defect K (W.comap (algebraMap (ramificationField K W) L)) = 1 := hd
  refine ⟨ν, ?_⟩
  rw [defect_mul (L := ramificationField K W) K W, hν, hd', mul_one]

/-- **Corollary 4.5.5, Step 3: separable extensions.** Let `(K, v)` be henselian with residue characteristic exponent `p`, and `L / K` finite separable with the extension `w` of `v`. Given the named input `RamificationTheory`, the defect `d(L / K)` is a power of `p`. Let `N` be a Galois closure of `L / K` and `u` the extension of `w` to `N`. By Step 2 for `N / K` and for `N / L`, and Proposition 4.4.5, `p^a = d(N / K) = d(N / L) d(L / K) = p^b d(L / K)`. -/
theorem exists_defect_eq_pow_of_isSeparable (hR : RamificationTheory.{u}) [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (V : ValuationSubring K) (hV : IsHenselian V) (p : ℕ)
    [ExpChar (ResidueField V) p] (W : ValuationSubring L) (hW : IsExtension V W) :
    ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν := by
  let N := IntermediateField.normalClosure K L (AlgebraicClosure L)
  have : FiniteDimensional L N := Module.Finite.of_restrictScalars_finite K L N
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  have hW' : IsHenselian W := hV.of_isAlgebraic hW
  obtain ⟨U, hU, -⟩ := hW' N inferInstance
  have : ExpChar (ResidueField W) p := hW.expChar_residueField p
  obtain ⟨a, ha⟩ := exists_defect_eq_pow_of_isGalois hR V hV p U (hW.trans hU)
  obtain ⟨b, hb⟩ := exists_defect_eq_pow_of_isGalois hR W hW' p U hU
  have h := defect_mul (L := L) K U
  rw [hU, ha, hb] at h
  exact exists_eq_pow_of_pow_eq_pow_mul (expChar_pos (ResidueField V) p) (one_le_defect K W) h

/-- **Theorem 4.4.4, Ostrowski's lemma**, Corollary 4.5.5 of the book. Let `(K, v)` be a henselian valued field with residue characteristic exponent `p`, and `L / K` a finite extension, with the unique extension `w` of `v` to `L`. Given the named input `RamificationTheory`, the defect `d(L / K)` is a power `p^ν` of `p`. This is Step 4 of the book: with the separable closure `L_s` of `K` in `L`, `d(L / K) = d(L / L_s) d(L_s / K)`, and Steps 1 and 3 apply to the two factors. -/
theorem exists_defect_eq_pow_of_isHenselian (hR : RamificationTheory.{u}) [FiniteDimensional K L]
    (V : ValuationSubring K) (hV : IsHenselian V) (p : ℕ) [ExpChar (ResidueField V) p]
    (W : ValuationSubring L) (hW : IsExtension V W) : ∃ ν : ℕ, defect K W = (p : ℚ) ^ ν := by
  obtain ⟨a, ha⟩ := exists_defect_eq_pow_of_isSeparable hR V hV p _
    (hW.comap (L := separableClosure K L))
  obtain ⟨b, hb⟩ := exists_defect_eq_pow_of_isPurelyInseparable (K := separableClosure K L)
    (ringExpChar K) W
  rw [defect_mul (L := separableClosure K L) K W, hb, ha]
  rcases eq_one_or_eq_of_expChar_residueField V (ringExpChar K) p with h | h <;> rw [h]
  · exact ⟨a, by rw [Nat.cast_one, one_pow, one_mul]⟩
  · exact ⟨b + a, by rw [pow_add]⟩

/-- **Theorem 4.4.4, residue characteristic zero.** Let `(K, v)` be henselian with residue field of characteristic `0`. Given the named input `RamificationTheory`, every finite extension of `K` is defectless. -/
theorem isDefectless_of_charZero (hR : RamificationTheory.{u}) (V : ValuationSubring K)
    (hV : IsHenselian V) [CharZero (ResidueField V)] : IsDefectless V := by
  intro L _ _ _ W hW
  obtain ⟨ν, hν⟩ := exists_defect_eq_pow_of_isHenselian hR V hV 1 W hW
  rw [IsDefectlessExtension, hν, Nat.cast_one, one_pow]

end Henselian

end Singularity.Monomialization
