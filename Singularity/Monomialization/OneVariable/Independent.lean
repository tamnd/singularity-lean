/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.InertiaField
import Singularity.Monomialization.OneVariable.Defect
import Singularity.Monomialization.OneVariable.Henselian
import Singularity.Monomialization.OneVariable.LevelZero
import Singularity.Monomialization.Valuation.Kaplansky
import Singularity.Valuation.ArtinSchreier

/-!
# Independent defect is tame

Proposition 16.1.3 of Volume 10 of the handbook. Let `(E, U)` be a state with `δ = dist(U, E)`, and let `ϑ ∈ Ω` with `℘(ϑ) = ϑ^p - ϑ = β ∈ E` generate an independent Artin-Schreier defect extension of `E^h` (Definition 16.1.1). If some `g ∈ E^×` has `|U - gϑ| < |g|`, then the state is handled by the tame step: `δ = |g|` is not attained, there is no power approximant at any level, and every Krasner pair is in case T.

## Main results

* `IsIndependentDefect.one_lt_absVal_sub`: `|ϑ - c| > 1` for every `c ∈ F` when `F(ϑ) / F` is independent.
* `pow_pow_sub_mem`: `ϑ^(p^j) - ϑ ∈ F` when `ϑ^p - ϑ ∈ F`.
* `distance_eq_absVal_of_isIndependentDefect`: `δ = |g|`.
* `isIndependentDefect_disc`: Proposition 16.1.3(a).
* `isIndependentDefect_roots`: Proposition 16.1.3(b), the roots of `ψ = Y^p - g^(p-1) Y - g^p β` and `pot(E, U, ψ) = p`.
* `lt_absVal_pow_sub_of_isIndependentDefect`, `not_isPowerApproximant_of_isIndependentDefect` and `not_exists_isOpenDiscWitness_of_isIndependentDefect`: Proposition 16.1.3(c).
* `IsKrasnerPair.of_isIndependentDefect` and `exists_isKrasnerPair_of_isIndependentDefect`: Proposition 16.1.3(d).

## Choices

The element `β` and the factor `g` are elements of `E`, and `℘(ϑ) = β` is the hypothesis `ϑ^p - ϑ = β`. The characteristic is a prime `p` with `CharP k p`. The disc `B_E(U)` of part (a) is the closed disc `{z : |U - z| ≤ δ}`. In part (b) the roots `g(ϑ + i)`, `i ∈ 𝔽_p`, are written `g(ϑ + n)` for natural numbers `n < p`; that they are simple follows from `pot(E, U, ψ) = p` and the description of the roots, and is not stated separately. Examples 16.1.2 and 16.1.5 are not formalized: they depend on Example 14.27.3 of Volume 9.

## Proof

Since `F(ϑ) / F` is immediate, the distance `dist(ϑ, F) = 1` is not attained (Theorem 4.6.4(a)), so `|ϑ - c| > 1` for `c ∈ F = E^h`. Then `|gϑ - c| = |g| |ϑ - c/g| > |g| > |U - gϑ|`, so `|U - c| > |g|` for every `c ∈ F`. For (c) the same argument runs with `U^q`, `g^q` and `ϑ^q = ϑ + c_j`, `c_j ∈ F`. For (d), condition (K4) gives `a ∈ F(gϑ) = F(ϑ)`, (c) gives `a ∉ F`, and `[F(ϑ) : F] = p` is prime, so `F(a) = F(ϑ)`. Then `E(a)^h = F(a)` contains `gϑ`, which gives a level `0` approximant over `E(a)`, so `j = 0` by (K3).

## What is not proved

Everything stated is proved. The absence of an open disc witness and the existence of a Krasner pair assume `Ω` algebraically closed and use Theorem 15.3.5 (`exists_frobeniusBarycentre`).
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  {E F : IntermediateField k (HahnSeries ℝ κ)} {U ϑ : HahnSeries ℝ κ}

/-- Proof of Proposition 16.1.3 of Volume 10: if `F(ϑ) / F` is an independent Artin-Schreier defect extension, then `|ϑ - c| > 1` for every `c ∈ F`. The distance `dist(ϑ, F) = 1` is not attained because `F(ϑ) / F` is immediate (Theorem 4.6.4(a)). -/
theorem IsIndependentDefect.one_lt_absVal_sub (h : IsIndependentDefect p F ϑ)
    {c : HahnSeries ℝ κ} (hc : c ∈ F) : 1 < absVal (ϑ - c) := by
  refine (h.2.symm.trans_le (distance_le hc)).lt_of_ne fun h1 => ?_
  set L := IntermediateField.adjoin F {ϑ}
  have hϑL : ϑ ∈ L := IntermediateField.subset_adjoin F {ϑ} rfl
  have hx : (⟨ϑ, hϑL⟩ : L) ∉ Set.range (algebraMap F L) := fun ⟨d, hd⟩ =>
    h.1.not_mem (by
      have hd' : (d : HahnSeries ℝ κ) = ϑ := congrArg Subtype.val hd
      exact hd' ▸ d.2)
  obtain ⟨c', hc'⟩ := exists_valuation_sub_lt h.1.isImmediate hx ⟨c, hc⟩
  set b : L := ⟨ϑ, hϑL⟩ - algebraMap F L ⟨c, hc⟩
  have hb0 : b ≠ 0 := fun h0 => one_ne_zero (h1.trans (by
    rw [show ϑ - c = (b : HahnSeries ℝ κ) from rfl, h0, ZeroMemClass.coe_zero, map_zero]))
  have hlt := ((Singularity.valuation_comap_lt_one_iff absVal.valuationSubring L.val.toRingHom
    ((⟨ϑ, hϑL⟩ - algebraMap F L c') / b)).trans
      (Valuation.isEquiv_valuation_valuationSubring absVal).lt_one_iff_lt_one.symm).1 (by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb0))]
      exact hc')
  rw [show L.val.toRingHom ((⟨ϑ, hϑL⟩ - algebraMap F L c') / b) = (ϑ - c') / (ϑ - c) from rfl,
    map_div₀, div_lt_one₀ (zero_lt_one.trans_eq h1)] at hlt
  have hd := distance_le (U := ϑ) c'.2
  rw [h.2] at hd
  exact hd.not_gt (hlt.trans_eq h1.symm)

/-- Proof of Proposition 16.1.3 of Volume 10: let `|ϑ - c| > 1` for every `c ∈ F`, let `g ∈ F` be nonzero and `|V - gϑ| < |g|`. Then `|V - c| > |g|` for every `c ∈ F`, since `|gϑ - c| = |g| |ϑ - c/g| > |g|`. -/
theorem absVal_lt_absVal_sub_of_forall (hϑ : ∀ c ∈ F, 1 < absVal (ϑ - c))
    {g V : HahnSeries ℝ κ} (hg : g ∈ F) (hg0 : g ≠ 0) (hV : absVal (V - g * ϑ) < absVal g)
    {c : HahnSeries ℝ κ} (hc : c ∈ F) : absVal g < absVal (V - c) := by
  have hgc : absVal g < absVal (g * ϑ - c) := by
    rw [show g * ϑ - c = g * (ϑ - c / g) by field_simp, map_mul]
    exact lt_mul_of_one_lt_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0))
      (hϑ _ (div_mem hc hg))
  rw [show V - c = (V - g * ϑ) + (g * ϑ - c) by ring,
    Valuation.map_add_eq_of_lt_right _ (hV.trans hgc)]
  exact hgc

/-- Proof of Proposition 16.1.3(c) of Volume 10: if `ϑ^p - ϑ ∈ F`, then `ϑ^(p^j) - ϑ ∈ F` for every `j`, since `ϑ^(p^(j+1)) - ϑ = (ϑ^p - ϑ) + (ϑ^(p^j) - ϑ)^p` in characteristic `p`. -/
theorem pow_pow_sub_mem [Fact p.Prime] [CharP k p] (hF : ϑ ^ p - ϑ ∈ F) (j : ℕ) :
    ϑ ^ p ^ j - ϑ ∈ F := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  induction j with
  | zero => rw [pow_zero, pow_one, sub_self]; exact zero_mem F
  | succ j ih =>
    rw [show ϑ ^ p ^ (j + 1) - ϑ = (ϑ ^ p - ϑ) + (ϑ ^ p ^ j - ϑ) ^ p by
      rw [sub_pow_char, ← pow_mul, ← pow_succ]; ring]
    exact add_mem hF (pow_mem ih p)

/-- An element `ϑ` with `ϑ^p - ϑ = β ∈ E` is algebraic over `E`: it is a root of `Y^p - Y - β`. -/
theorem isAlgebraic_of_sub_eq [Fact p.Prime] [CharP k p] {β : E} (hβ : ϑ ^ p - ϑ = β) :
    IsAlgebraic E ϑ := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  refine ⟨artinSchreierPoly p β, (artinSchreierPoly_monic p β).ne_zero, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, map_artinSchreierPoly, eval_artinSchreierPoly]
  exact sub_eq_zero.2 hβ

section IsAlgClosed

variable [IsAlgClosed (HahnSeries ℝ κ)] {g β : E}

/-- Proposition 16.1.3(a) of Volume 10, the distance: if `E^h(ϑ) / E^h` is an independent Artin-Schreier defect extension and `g ∈ E^×` has `|U - gϑ| < |g|`, then `δ = dist(U, E) = |g|`, and `|U - c| > δ` for every `c ∈ E^h`. -/
theorem distance_eq_absVal_of_isIndependentDefect
    (hϑ : IsIndependentDefect p (henselizationIn E) ϑ) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ)) :
    distance E U = absVal (g : HahnSeries ℝ κ) ∧
      ∀ c ∈ henselizationIn E, absVal (g : HahnSeries ℝ κ) < absVal (U - c) := by
  have hg : (g : HahnSeries ℝ κ) ≠ 0 := fun h => hg0 (Subtype.ext h)
  have hgF : (g : HahnSeries ℝ κ) ∈ henselizationIn E := le_henselizationIn E g.2
  have key : ∀ c ∈ henselizationIn E, absVal (g : HahnSeries ℝ κ) < absVal (U - c) :=
    fun _ hc => absVal_lt_absVal_sub_of_forall (fun _ hc => hϑ.one_lt_absVal_sub hc) hgF hg hU hc
  refine ⟨le_antisymm (not_lt.1 fun hlt => ?_)
    (le_distance_iff.2 fun c hc => (key c (le_henselizationIn E hc)).le), key⟩
  have hgpos : 0 < absVal (g : HahnSeries ℝ κ) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg)
  obtain ⟨c, hc, hϑc⟩ := exists_lt_of_distance_lt (F := henselizationIn E) (U := ϑ)
    (r := distance E U / absVal (g : HahnSeries ℝ κ)) (by rw [hϑ.2]; exact (one_lt_div hgpos).2 hlt)
  have h1 : absVal (U - (g : HahnSeries ℝ κ) * c) < distance E U := by
    rw [show U - (g : HahnSeries ℝ κ) * c =
        (U - (g : HahnSeries ℝ κ) * ϑ) + (g : HahnSeries ℝ κ) * (ϑ - c) by ring]
    refine Valuation.map_add_lt _ (hU.trans hlt) ?_
    rw [map_mul]
    exact (lt_div_iff₀' hgpos).1 hϑc
  have h2 := distance_le (U := U) (mul_mem hgF hc)
  rw [distance_henselizationIn] at h2
  exact h2.not_gt h1

/-- **Proposition 16.1.3(a)** of Volume 10. Let `(E, U)` be a state, let `E^h(ϑ) / E^h` be an independent Artin-Schreier defect extension and let `g ∈ E^×` have `|U - gϑ| < |g|`. Then `δ = dist(U, E) = |g|`, the distance is not attained, `|U| < 1`, and `B_E(U)` is the closed disc `D(U, δ)`. -/
theorem isIndependentDefect_disc (hϑ : IsIndependentDefect p (henselizationIn E) ϑ)
    (hg0 : g ≠ 0) (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ))
    (hE : IsState E U) :
    distance E U = absVal (g : HahnSeries ℝ κ) ∧ (∀ c ∈ E, absVal (U - c) ≠ distance E U) ∧
      absVal U < 1 ∧ disc E U = {z | absVal (U - z) ≤ distance E U} := by
  obtain ⟨hd, key⟩ := distance_eq_absVal_of_isIndependentDefect hϑ hg0 hU
  have hna : ∀ c ∈ E, absVal (U - c) ≠ distance E U := fun c hc => by
    rw [hd]
    exact (key c (le_henselizationIn E hc)).ne'
  refine ⟨hd, hna, hE.absVal_le_one.lt_of_ne fun h1 => ?_, disc_eq_of_not_attained hna⟩
  have h0 := key 0 (zero_mem _)
  rw [sub_zero, h1, ← hd, hE.distance_eq_one h1] at h0
  exact lt_irrefl _ h0

/-- **Proposition 16.1.3(b)** of Volume 10. Let `(E, U)` be a state, let `ϑ^p - ϑ = β ∈ E` with `E^h(ϑ) / E^h` an independent Artin-Schreier defect extension, and let `g ∈ E^×` have `|U - gϑ| < |g|`. Put `ψ = Y^p - g^(p-1) Y - g^p β`. Then the roots of `ψ` are the `g(ϑ + n)` for `n < p`, the root `gϑ` lies in `D^-(U, δ)` by hypothesis, the other roots have `|U - g(ϑ + n)| = δ = |g|`, and `pot(E, U, ψ) = p`. -/
theorem isIndependentDefect_roots [Fact p.Prime] [CharP k p]
    (hϑ : IsIndependentDefect p (henselizationIn E) ϑ) (hβ : ϑ ^ p - ϑ = β) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ)) (hE : IsState E U) :
    (∀ z, ((X ^ p - (C (g ^ (p - 1)) * X + C (g ^ p * β))).map
        (algebraMap E (HahnSeries ℝ κ))).IsRoot z ↔ ∃ n < p, z = (g : HahnSeries ℝ κ) * (ϑ + n)) ∧
      (∀ n : ℕ, 0 < n → n < p →
        absVal (U - (g : HahnSeries ℝ κ) * (ϑ + (n : HahnSeries ℝ κ))) =
          absVal (g : HahnSeries ℝ κ)) ∧
      pot E U (X ^ p - (C (g ^ (p - 1)) * X + C (g ^ p * β))) = p := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have hp : p.Prime := Fact.out
  have hg : (g : HahnSeries ℝ κ) ≠ 0 := fun h => hg0 (Subtype.ext h)
  set ψ : Polynomial E := X ^ p - (C (g ^ (p - 1)) * X + C (g ^ p * β)) with hψ
  have heval : ∀ y, (ψ.map (algebraMap E (HahnSeries ℝ κ))).eval ((g : HahnSeries ℝ κ) * y) =
      (g : HahnSeries ℝ κ) ^ p * (y ^ p - y - β) := fun y => by
    have hpg : (g : HahnSeries ℝ κ) ^ p = (g : HahnSeries ℝ κ) ^ (p - 1) * g := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    simp only [ψ, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_add,
      Polynomial.map_mul, map_C, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C, map_pow,
      map_mul, IntermediateField.algebraMap_apply]
    linear_combination y * hpg
  have hroot : ∀ z, (ψ.map (algebraMap E (HahnSeries ℝ κ))).IsRoot z ↔
      ∃ n < p, z = (g : HahnSeries ℝ κ) * (ϑ + n) := fun z => by
    classical
    obtain ⟨y, rfl⟩ : ∃ y, z = (g : HahnSeries ℝ κ) * y := ⟨z / g, by field_simp⟩
    rw [IsRoot, heval, mul_eq_zero, or_iff_right (pow_ne_zero p hg)]
    have h := Finset.ext_iff.1 (artinSchreierPoly_roots_toFinset p (a := (β : HahnSeries ℝ κ))
      (θ := ϑ) (by rw [hβ, sub_self])) y
    rw [Multiset.mem_toFinset, mem_roots (artinSchreierPoly_monic p _).ne_zero, IsRoot.def,
      eval_artinSchreierPoly, Finset.mem_image] at h
    rw [h]
    exact ⟨fun ⟨n, hn, h'⟩ => ⟨n, Finset.mem_range.1 hn, by rw [h']⟩,
      fun ⟨n, hn, h'⟩ => ⟨n, Finset.mem_range.2 hn, (mul_right_injective₀ hg h').symm⟩⟩
  have hn1 : ∀ n : ℕ, 0 < n → n < p → absVal (n : HahnSeries ℝ κ) = 1 := fun n hn0 hnp => by
    have h0 : (n : HahnSeries ℝ κ) ≠ 0 := fun h => by
      rw [CharP.cast_eq_zero_iff _ p] at h
      exact (Nat.le_of_dvd hn0 h).not_gt hnp
    have h1 : (n : HahnSeries ℝ κ) ^ (p - 1) = 1 := (mul_eq_right₀ h0).1 (by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      exact natCast_pow_char p n)
    refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, h1, map_one]
  have hdist : ∀ n : ℕ, 0 < n → n < p →
      absVal (U - (g : HahnSeries ℝ κ) * (ϑ + (n : HahnSeries ℝ κ))) =
        absVal (g : HahnSeries ℝ κ) :=
      fun n hn0 hnp => by
    rw [show U - (g : HahnSeries ℝ κ) * (ϑ + n) =
        (U - (g : HahnSeries ℝ κ) * ϑ) - (g : HahnSeries ℝ κ) * n by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rwa [map_mul, hn1 n hn0 hnp, mul_one]), map_mul,
      hn1 n hn0 hnp, mul_one]
  obtain ⟨hd, -, -, hdisc⟩ := isIndependentDefect_disc hϑ hg0 hU hE
  refine ⟨hroot, hdist, ?_⟩
  have hdeg : ψ.natDegree = p := by
    rw [hψ, natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    exact natDegree_linear_le.trans_lt hp.one_lt
  classical
  unfold pot
  rw [Multiset.filter_eq_self.2, IsAlgClosed.card_roots_map_eq_natDegree_of_injective _
    (algebraMap E (HahnSeries ℝ κ)).injective, hdeg]
  intro z hz
  obtain ⟨n, hnp, rfl⟩ := (hroot z).1 (isRoot_of_mem_roots hz)
  rw [hdisc, Set.mem_ofPred_eq, hd]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero, add_zero]
    exact hU.le
  · exact (hdist n hn0 hnp).le

omit [IsAlgClosed (HahnSeries ℝ κ)] in
/-- **Proposition 16.1.3(c)** of Volume 10, the estimate: if `E^h(ϑ) / E^h` is an independent Artin-Schreier defect extension and `g ∈ E^×` has `|U - gϑ| < |g|`, then `|U^q - b| > |g|^q = δ^q` for every `q = p^j` and every `b ∈ E^h`. -/
theorem lt_absVal_pow_sub_of_isIndependentDefect [Fact p.Prime] [CharP k p]
    (hϑ : IsIndependentDefect p (henselizationIn E) ϑ) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ)) (j : ℕ)
    {b : HahnSeries ℝ κ} (hb : b ∈ henselizationIn E) :
    absVal (g : HahnSeries ℝ κ) ^ p ^ j < absVal (U ^ p ^ j - b) := by
  have hp : p.Prime := Fact.out
  have hg : (g : HahnSeries ℝ κ) ≠ 0 := fun h => hg0 (Subtype.ext h)
  have hθj := pow_pow_sub_mem hϑ.1.sub_mem j
  have hϑq : ∀ c ∈ henselizationIn E, 1 < absVal (ϑ ^ p ^ j - c) := fun c hc => by
    rw [show ϑ ^ p ^ j - c = ϑ - (c - (ϑ ^ p ^ j - ϑ)) by ring]
    exact hϑ.one_lt_absVal_sub (sub_mem hc hθj)
  rw [← map_pow]
  refine absVal_lt_absVal_sub_of_forall hϑq (pow_mem (le_henselizationIn E g.2) _)
    (pow_ne_zero _ hg) ?_ hb
  rw [← mul_pow, absVal_pow_sub_pow (k := k) p, map_pow]
  exact pow_lt_pow_left₀ hU zero_le (pow_pos hp.pos j).ne'

/-- **Proposition 16.1.3(c)** of Volume 10, approximants: under the hypotheses of `lt_absVal_pow_sub_of_isIndependentDefect`, neither `E` nor `E^h` has a power approximant of `U` at radius `δ` at any level. -/
theorem not_isPowerApproximant_of_isIndependentDefect [Fact p.Prime] [CharP k p]
    (hϑ : IsIndependentDefect p (henselizationIn E) ϑ) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ)) (j : ℕ)
    (b : HahnSeries ℝ κ) :
    ¬ IsPowerApproximant p E U (distance E U) j b ∧
      ¬ IsPowerApproximant p (henselizationIn E) U (distance (henselizationIn E) U) j b := by
  rw [distance_henselizationIn, (distance_eq_absVal_of_isIndependentDefect hϑ hg0 hU).1]
  exact ⟨fun ⟨hb, hlt⟩ => (lt_absVal_pow_sub_of_isIndependentDefect hϑ hg0 hU j
    (le_henselizationIn E hb)).not_gt hlt,
    fun ⟨hb, hlt⟩ => (lt_absVal_pow_sub_of_isIndependentDefect hϑ hg0 hU j hb).not_gt hlt⟩

/-- **Proposition 16.1.3(c)** of Volume 10, witnesses, for `Ω` algebraically closed. Under the hypotheses of `lt_absVal_pow_sub_of_isIndependentDefect`, `E` has no open disc witness for `U` of any degree. -/
theorem not_exists_isOpenDiscWitness_of_isIndependentDefect [Fact p.Prime] [CharP k p]
    (hϑ : IsIndependentDefect p (henselizationIn E) ϑ) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ)) :
    ¬ ∃ ψ, IsOpenDiscWitness E U ψ := by
  rw [exists_isOpenDiscWitness_iff (Fact.out : p.Prime).two_le]
  rintro ⟨j, b, hb⟩
  exact (not_isPowerApproximant_of_isIndependentDefect hϑ hg0 hU j b).1 hb

/-- **Proposition 16.1.3(d)** of Volume 10. Let `ϑ^p - ϑ = β ∈ E` with `E^h(ϑ) / E^h` an independent Artin-Schreier defect extension, and let `g ∈ E^×` have `|U - gϑ| < |g|`. Then every Krasner pair `(a, j)` of `(E, U)` is in case T, `j = 0`, and `E^h(a) = E^h(ϑ)`. -/
theorem IsKrasnerPair.of_isIndependentDefect [Fact p.Prime] [CharP k p]
    (hϑ : IsIndependentDefect p (henselizationIn E) ϑ) (hβ : ϑ ^ p - ϑ = β) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ))
    {a : HahnSeries ℝ κ} {j : ℕ}
    (hK : IsKrasnerPair p E U a j) :
    IsCaseT j ∧ adjoinOne (henselizationIn E) a = adjoinOne (henselizationIn E) ϑ := by
  set F := henselizationIn E
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hp : p.Prime := Fact.out
  have hd := (distance_eq_absVal_of_isIndependentDefect hϑ hg0 hU).1
  have hUgϑ : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < distance E U := hd ▸ hU
  have hgϑ : (g : HahnSeries ℝ κ) * ϑ ∈ adjoinOne F ϑ :=
    mul_mem (le_adjoinOne F ϑ (le_henselizationIn E g.2)) mem_adjoinOne_self
  have haF : a ∈ adjoinOne F ϑ := adjoinOne_le (le_adjoinOne F ϑ) hgϑ
    (hK.mem_adjoin _ (isAlgebraic_of_mem_adjoinOne (isAlgebraic_of_sub_eq hβ)
      (mul_mem (le_adjoinOne E ϑ g.2) mem_adjoinOne_self)) hUgϑ)
  have haF' : a ∉ F := fun ha => by
    have h1 := hK.isMinimalPowerApproximation.2.1.2
    rw [hd] at h1
    exact (lt_absVal_pow_sub_of_isIndependentDefect hϑ hg0 hU j ha).not_gt h1
  set γ : F := ⟨ϑ ^ p - ϑ, hϑ.1.sub_mem⟩
  have hroot : aeval ϑ (artinSchreierPoly p γ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_artinSchreierPoly, eval_artinSchreierPoly]
    exact sub_self _
  have hirr : Irreducible (artinSchreierPoly p γ) :=
    (artinSchreierPoly_irreducible_or_splits p γ).resolve_right fun hs => hϑ.1.not_mem (by
      obtain ⟨x, hx⟩ := hs.mem_range_of_isRoot (artinSchreierPoly_monic p γ).ne_zero
        (i := algebraMap F (HahnSeries ℝ κ)) (x := ϑ) (by rwa [IsRoot.def, eval_map, ← aeval_def])
      rw [← hx]
      exact x.2)
  have hdeg : F.relfinrank (adjoinOne F ϑ) = p := by
    rw [relfinrank_adjoinOne (IsAlgebraic.isIntegral
        (⟨_, (artinSchreierPoly_monic p γ).ne_zero, hroot⟩ : IsAlgebraic F ϑ)),
      ← minpoly.eq_of_irreducible_of_monic hirr hroot (artinSchreierPoly_monic p γ),
      artinSchreierPoly_natDegree]
  have hle : adjoinOne F a ≤ adjoinOne F ϑ := adjoinOne_le (le_adjoinOne F ϑ) haF
  have hmul := IntermediateField.relfinrank_mul_relfinrank (le_adjoinOne F a) hle
  rw [hdeg] at hmul
  rcases Nat.prime_mul_iff.1 (by rw [hmul]; exact hp) with ⟨-, h1⟩ | ⟨-, h1⟩
  · have heq := le_antisymm hle (IntermediateField.relfinrank_eq_one_iff.1 h1)
    refine ⟨Nat.eq_zero_of_not_pos fun hj => ?_, heq⟩
    have h2 : distance (adjoinOne E a) U < distance E U := by
      rw [← distance_henselizationIn (l := adjoinOne E a),
        henselizationIn_adjoinOne hK.isSeparable.isIntegral.isAlgebraic, heq]
      exact (distance_le hgϑ).trans_lt hUgϑ
    obtain ⟨c, hc, hcU⟩ := exists_lt_of_distance_lt h2
    exact hK.isMinimalPowerApproximation.2.2 0 hj c ⟨hc, by rwa [pow_zero, pow_one, pow_one]⟩
  · exact absurd (IntermediateField.relfinrank_eq_one_iff.1 h1 mem_adjoinOne_self) haF'

/-- **Proposition 16.1.3(d)** of Volume 10, existence, for `Ω` algebraically closed. Let `(E, U)` be a state, let `ϑ^p - ϑ = β ∈ E` with `E^h(ϑ) / E^h` an independent Artin-Schreier defect extension, and let `g ∈ E^×` have `|U - gϑ| < |g|`. Then `(E, U)` has a Krasner pair, and it is in case T. -/
theorem exists_isKrasnerPair_of_isIndependentDefect [Fact p.Prime] [CharP k p]
    (hϑ : IsIndependentDefect p (henselizationIn E) ϑ) (hβ : ϑ ^ p - ϑ = β) (hg0 : g ≠ 0)
    (hU : absVal (U - (g : HahnSeries ℝ κ) * ϑ) < absVal (g : HahnSeries ℝ κ))
    (hE : IsState E U) : ∃ a, IsKrasnerPair p E U a 0 := by
  have hd := (distance_eq_absVal_of_isIndependentDefect hϑ hg0 hU).1
  have hg : (g : HahnSeries ℝ κ) ≠ 0 := fun h => hg0 (Subtype.ext h)
  obtain ⟨a, j, hK⟩ := exists_krasnerPair (Fact.out : p.Prime).two_le hE
    (hd ▸ zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))
    (isAlgebraic_of_mem_adjoinOne (isAlgebraic_of_sub_eq hβ)
      (mul_mem (le_adjoinOne E ϑ g.2) mem_adjoinOne_self)) (hd ▸ hU)
  obtain ⟨hj, -⟩ := hK.of_isIndependentDefect hϑ hβ hg0 hU
  rw [show j = 0 from hj] at hK
  exact ⟨a, hK⟩

end IsAlgClosed

end Singularity.Monomialization
