/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ConditionNR
import Singularity.Valuation.T5TestTwoHahn
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Regime (A) is not empty over every base with `R = {0}`

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Part T5-R. It formalizes Corollary 9.37.17 of Volume 9 of the handbook: over every base of Hahn type whose only recurring class is `0`, the element `Z = Y^{1/p}` is not in the completion of `L = h(K₀(Y))`, so regime (A) for the base is not empty. It also formalizes the parts of Lemma 9.33.6 (part 3) and Proposition 9.33.30 that this proof uses, and the comparison in Example 9.37.18 with the criterion of Theorem 9.34.19, part 3.

As in `Singularity.Valuation.T5ConditionNR`, the value group is a subgroup `Γ₀` of `ℝ`, the exponent sequence is a map `δ : ℕ → ℝ`, and the Lean index `n` is the handbook index `n + 1`. The valuation `ν` is `HahnSeries.orderTop`, and the field `K₀ = k(u^g : g ∈ Γ₀)` is `KD k Γ₀` of `Singularity.Valuation.T5TestTwoHahn`. The completion of a subfield `F` of `HahnSeries ℝ k` is its closure, and `IsInClosure F e` says that `e` lies in it.

## Main definitions

* `baseField Γ₀ Y` is the base `B = K₀(Y)`, and `polyRing Γ₀ Y` is the ring `K₀[Y]`.
* `IsHenselian L`: Hensel's lemma for simple roots holds in the subfield `L` of `HahnSeries ℝ k`.
* `henselization B` is the least henselian subfield of `HahnSeries ℝ k` that contains `B`. This is the henselization `h(B)` inside the big field.
* `HenselizationInClosure k` is Lemma 3.57.1, part 1, for the subfields of `HahnSeries ℝ k`: the henselization of a subfield lies in its completion. It is proved in `Singularity.T5HenselInClosure` (`henselizationInClosure`).
* `seqSeries e he a = ∑ₙ aₙ u^{eₙ}` for a strictly increasing sequence `e`, and `headSum e a N = ∑_{n < N} aₙ u^{eₙ}`.
* `rootSeries hδ hp a = ∑ₙ aₙ u^{-δₙ/p}` is the element `Z`, and `ySeries hδ a = ∑ₙ aₙ^p u^{-δₙ}` is the element `Y` with `cₙ = aₙ^p`.

## Main results

* **Lemma 9.33.6, part 3 (density of `K₀[Y]`).** `exists_polyRing_approx`: if `Y` has its support in `Γ₀`, then for each `c ∈ K₀(Y)` and each real `R` there is `P ∈ K₀[Y]` with `ν(c - P) > R`. `exists_sum_of_mem_polyRing` writes `P` as `∑_{j ≤ d} aⱼYʲ` with `aⱼ ∈ K₀`.
* **Corollary 9.37.17, the completion step.** `not_orderTop_sub_pos_of_isInClosure`: let `L` be a subfield whose elements lie in the completion of `B`. If `δₙ/p` is not a finite sum of terms for infinitely many `n`, then no `c` in the completion of `L` has `ν(Z - c) > 0`. `not_orderTop_sub_pos_closure_of_recurringEqZero` and `not_isInClosure_of_recurringEqZero` give this under the hypotheses of Theorem 9.37.16. `not_isInClosure_baseField` is the statement for `L = B`, with no open hypothesis.
* **Corollary 9.37.17.** `corollary_9_37_17`: from Lemma 3.57.1 (`HenselizationInClosure k`), `Z` is not in the completion of `h(B)`, and `Z ∉ h(B)`. `corollary_9_37_17_series` is the statement for `Z = ∑ₙ aₙ u^{-δₙ/p}` and `Y = Z^p`. It adds that `X^p - Y` is irreducible over `h(B)` and that `[h(B)(Z) : h(B)] = p`.
* **Proposition 9.33.30 for `ρ₀ = 0`.** `seqSeries_pow`: in characteristic `p`, `(∑ₙ aₙ u^{eₙ})^p = ∑ₙ aₙ^p u^{peₙ}` if `eₙ < 0` increases to `0`. So `rootSeries_pow`: `Z^p = Y`. `irreducible_and_finrank_of_pow_mem`: if `z ∉ L` and `z^p ∈ L` in characteristic `p`, then `X^p - z^p` is irreducible over `L` and `[L(z) : L] = p`.
* **The members of regime (A).** `orderTop_mul_sub_lt`: for `μ ∈ L` with `μ ≠ 0`, every `c ∈ L` has `ν(μZ - c) < ν(μ)`, so the distance `dist(μZ, L)` is not attained. `exists_lt_orderTop_mul_rootSeries_sub`: the partial sums `μ ∑_{n < N} aₙ u^{-δₙ/p} ∈ K₀` approach `μZ` up to every value below `ν(μ)`, if every `δₙ` lies in `pΓ₀`. So `dist(μZ, L) = ν(μ)`. `regimeA_members` gives the same two statements for `z = μZ + x` with `ν(x) > ν(μ)`, and `ν(z) > 0` if `ν(μZ) > 0` and `ν(x) > 0`.
* **Theorem 9.34.19, part 3 (the criterion of Section 9.34).** `not_isSumOfTerms_of_conj`: let `δₙ = κβⁿ` with `κ, β ∈ ℤ[√d]`, `κ ≠ 0`, and let the conjugate of `β` be at least `1`. Then `δₙ/p` is never a sum of terms of the sequence.
* **Example 9.37.18, the comparison.** `exSeq_conj_neg`: for `δₙ = (2√2 - 2)ⁿ`, every presentation `δₙ = κβⁿ` in `ℤ[√2]` has `β = 2√2 - 2`, with the conjugate `-2√2 - 2 < 0`. So the criterion does not apply, and only Theorem 9.37.16 covers this sequence. For `δₙ = (6 - 3√3)ⁿ` with `p = 3` in `Γ₀ = ℤ + ℤ√3` (`seq3`): `seq3_isExponentSeq`, `seq3_mem_pPow` and `seq3_not_mem_pPow` (the `3`-depth of `δₙ` is exactly `n`, since `2 - √3` is a unit), `seq3_recurringEqZero` (`R = {0}`), `seq3_eventually_mem_pPow` (the depth is infinite), and `seq3_not_isSumOfTerms` (the criterion of Section 9.34 applies, since the conjugate `6 + 3√3` is greater than `1`). `seq3_conditionNR` is (NR).

## What is not proved

* Target T5 is not proved, and this file closes no field of (O2).
* `HenselizationInClosure k` (Lemma 3.57.1, part 1, inside `HahnSeries ℝ k`) is not proved in this file. The results on `h(B)` take it as a hypothesis. It is proved in `Singularity.T5HenselInClosure`, which also gives the forms of Corollary 9.37.17 with no hypothesis (`corollary_9_37_17'`, `corollary_9_37_17_series'`). The results on `B` and on every subfield `L` inside the completion of `B` do not need it.
* Proposition 9.33.30 is proved in the parts that Corollary 9.37.17 uses: `Z^p = Y`, and `X^p - Y` is irreducible over every subfield that contains `Y` and not `Z`. The handbook proves `Z ∉ L_Δ` for every admissible `Δ` with a `p`-basis of `L_Δ` (Lemma 9.33.6, part 1). That argument is not in Lean. Here `Z ∉ h(B)` comes from the stronger fact that `Z` is not in the completion. The extension `L(Z)/L` is immediate because `L(Z)` lies in `H` (value group `Γ₀`, residue field `k`). This is not stated in Lean, since Mathlib has no immediate extensions of valued fields.
* The members of regime (A): the distance statements are proved, but not that `z = μZ + x` is of algebraic type over `B` (Definition 3.58.2 and Lemma 3.58.4 of Kaplansky's theory), and not the existence of an `x ∈ u^{Ng₁}k[[u^{g₁}]]` that is transcendental over `B(Z)`. Mathlib has no pseudo Cauchy sequences.
* The coefficients `cₙ` of `Y` are written as `aₙ^p`. For `k` perfect, for instance algebraically closed, every family `(cₙ)` has this form.

## References

* The handbook, Volume 9, Section 9.37 (Corollary 9.37.17 and Example 9.37.18), Section 9.34 (Theorem 9.34.19) and Section 9.33 (Lemma 9.33.6, Proposition 9.33.30, Corollary 9.33.41 and Proposition 9.33.42). Volume 3, Lemma 3.57.1.
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5RegimeANonempty

open Set Filter Topology HahnSeries Module
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn

variable {k : Type*} [Field k]

/-! ### Lemma 9.33.6, part 3: `K₀[Y]` is dense in `K₀(Y)` -/

section Density

variable (Γ₀ : AddSubgroup ℝ) (Y : HahnSeries ℝ k)

/-- The base `B = K₀(Y)` of Section 9.33. -/
noncomputable def baseField : Subfield (HahnSeries ℝ k) :=
  Subfield.closure (insert Y (KD k Γ₀ : Set (HahnSeries ℝ k)))

/-- The ring `K₀[Y]`. -/
noncomputable def polyRing : Subring (HahnSeries ℝ k) :=
  Subring.closure (insert Y (KD k Γ₀ : Set (HahnSeries ℝ k)))

variable {Γ₀ Y}

theorem Y_mem_baseField : Y ∈ baseField Γ₀ Y :=
  Subfield.subset_closure (Set.mem_insert _ _)

theorem KD_le_baseField : KD k Γ₀ ≤ baseField Γ₀ Y :=
  fun _ hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx)

theorem Y_mem_polyRing : Y ∈ polyRing Γ₀ Y :=
  Subring.subset_closure (Set.mem_insert _ _)

theorem mem_polyRing_of_mem_KD {x : HahnSeries ℝ k} (hx : x ∈ KD k Γ₀) : x ∈ polyRing Γ₀ Y :=
  Subring.subset_closure (Set.mem_insert_of_mem _ hx)

theorem mem_baseField_of_mem_polyRing {x : HahnSeries ℝ k} (hx : x ∈ polyRing Γ₀ Y) :
    x ∈ baseField Γ₀ Y :=
  Subfield.subring_closure_le _ hx

/-- If `Y` has its support in `Γ₀`, then `B = K₀(Y)` lies in the Hahn field `H = k((u^Γ₀))`. -/
theorem baseField_le_HD (hY : Y.support ⊆ Γ₀) : baseField Γ₀ Y ≤ HD k Γ₀ := by
  rw [baseField, Subfield.closure_le]
  exact Set.insert_subset (mem_HD.2 hY) (KD_le_HD Γ₀)

/-- **Lemma 9.33.6, part 3 (the polynomials are dense in `B`).** If `Y` has its support in `Γ₀`, then for each `c ∈ K₀(Y)` and each real `R` there is `P ∈ K₀[Y]` with `ν(c - P) > R`. The proof is that of Lemma 9.31.5: the leading monomial of the denominator lies in `K₀`, and the geometric series of the rest is cut off. -/
theorem exists_polyRing_approx (hY : Y.support ⊆ Γ₀) {c : HahnSeries ℝ k}
    (hc : c ∈ baseField Γ₀ Y) (R : ℝ) :
    ∃ P ∈ polyRing Γ₀ Y, (R : WithTop ℝ) < (c - P).orderTop := by
  obtain ⟨f, hf, g, hg, rfl⟩ := Subfield.mem_closure_iff.1 hc
  have hf' : f ∈ polyRing Γ₀ Y := hf
  have hg' : g ∈ polyRing Γ₀ Y := hg
  by_cases hg0 : g = 0
  · exact ⟨0, zero_mem _, by simp [hg0]⟩
  have hgo : g.order ∈ Γ₀ :=
    baseField_le_HD hY (mem_baseField_of_mem_polyRing hg') (order_mem_support hg0)
  have hpos : 0 < (1 - single (-g.order) (g.leadingCoeff)⁻¹ * g).orderTop :=
    unit_aux g (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0)) _ (neg_add_cancel g.order)
  have hρ : 0 < (-(single (-g.order) (g.leadingCoeff)⁻¹ * g - 1)).orderTop := by
    rwa [neg_sub]
  have ha : single (-g.order) (g.leadingCoeff)⁻¹ ∈ polyRing Γ₀ Y :=
    mem_polyRing_of_mem_KD (single_mem_KD (Γ₀.neg_mem hgo) _)
  obtain ⟨N, hN⟩ := exists_lt_orderTop_mul_pow (f / g) hρ R
  refine ⟨f * single (-g.order) (g.leadingCoeff)⁻¹ *
    ∑ j ∈ Finset.range N, (-(single (-g.order) (g.leadingCoeff)⁻¹ * g - 1)) ^ j, ?_, ?_⟩
  · exact mul_mem (mul_mem hf' ha) (sum_mem fun j _ =>
      pow_mem (neg_mem (sub_mem (mul_mem ha hg') (one_mem _))) _)
  · rwa [sub_poly_eq hg0 rfl N]

/-- An element of `K₀[Y]` is `∑_{j ≤ d} aⱼYʲ` with `aⱼ ∈ K₀`. -/
theorem exists_sum_of_mem_polyRing {P : HahnSeries ℝ k} (hP : P ∈ polyRing Γ₀ Y) :
    ∃ (a : ℕ → HahnSeries ℝ k) (d : ℕ), (∀ j, a j ∈ KD k Γ₀) ∧
      P = ∑ j ∈ Finset.range (d + 1), a j * Y ^ j := by
  have hle : polyRing Γ₀ Y ≤ (Polynomial.eval₂RingHom (KD k Γ₀).subtype Y).range := by
    rw [polyRing, Subring.closure_le]
    rintro x (rfl | hx)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
  obtain ⟨q, rfl⟩ := RingHom.mem_range.1 (hle hP)
  refine ⟨fun j => (q.coeff j : HahnSeries ℝ k), q.natDegree, fun j => (q.coeff j).2, ?_⟩
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  rfl

end Density

/-! ### Henselization and Lemma 3.57.1 -/

section Henselization

/-- Hensel's lemma for simple roots in a subfield `L` of `HahnSeries ℝ k`: let `f` be a monic polynomial with integral coefficients in `L`, and let `a ∈ L` be integral with `ν(f(a)) > 0` and `ν(f'(a)) = 0`. Then `f` has a root `b ∈ L` with `ν(b - a) > 0`. -/
def IsHenselian (L : Subfield (HahnSeries ℝ k)) : Prop :=
  ∀ f : Polynomial (HahnSeries ℝ k), f.Monic → (∀ i, f.coeff i ∈ L ∧ 0 ≤ (f.coeff i).orderTop) →
    ∀ a ∈ L, 0 ≤ a.orderTop → 0 < (f.eval a).orderTop → (f.derivative.eval a).orderTop = 0 →
      ∃ b ∈ L, f.eval b = 0 ∧ 0 < (b - a).orderTop

/-- The henselization `h(B)` of a subfield `B` inside `HahnSeries ℝ k`: the least henselian subfield that contains `B`. -/
noncomputable def henselization (B : Subfield (HahnSeries ℝ k)) : Subfield (HahnSeries ℝ k) :=
  sInf {L | B ≤ L ∧ IsHenselian L}

theorem le_henselization (B : Subfield (HahnSeries ℝ k)) : B ≤ henselization B :=
  le_sInf fun _ hL => hL.1

variable (k) in
/-- **Lemma 3.57.1, part 1, inside `HahnSeries ℝ k`.** The henselization of a subfield `B` lies in the completion of `B`. The valuation has rank one, since its values lie in `ℝ`. This is proved as `Singularity.T5HenselInClosure.henselizationInClosure`. -/
def HenselizationInClosure : Prop :=
  ∀ B : Subfield (HahnSeries ℝ k), ∀ x ∈ henselization B, IsInClosure B x

end Henselization

/-! ### Corollary 9.37.17: `Z` is not in the completion of `L` -/

section Corollary17

variable {Γ₀ : AddSubgroup ℝ} {p : ℕ} {δ : ℕ → ℝ}

theorem support_subset_of_subset_range (hδ : IsExponentSeq Γ₀ δ) {Y : HahnSeries ℝ k}
    (hY : Y.support ⊆ range fun m => -δ m) : Y.support ⊆ Γ₀ := by
  intro g hg
  obtain ⟨m, rfl⟩ := hY hg
  exact Γ₀.neg_mem (hδ.mem m)

theorem orderTop_add_pos {x y : HahnSeries ℝ k} (hx : 0 < x.orderTop) (hy : 0 < y.orderTop) :
    0 < (x + y).orderTop :=
  (lt_min hx hy).trans_le min_orderTop_le_orderTop_add

/-- **The completion step of Corollary 9.37.17.** Let `L` be a subfield whose elements lie in the completion of `B = K₀(Y)`, for instance `L = h(B)` (Lemma 3.57.1). Assume that `δₙ/p` is not a finite sum of terms for infinitely many `n` (Theorem 9.37.16), that `Y` has its support in `{-δₘ}`, and that `Z` has a nonzero coefficient at `-δₙ/p` for every `n`. Then no `c` in the completion of `L` has `ν(Z - c) > 0`. -/
theorem not_orderTop_sub_pos_of_isInClosure (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p)
    (hN : (notSumSet p δ).Infinite) {Y Z : HahnSeries ℝ k} (hY : Y.support ⊆ range fun m => -δ m)
    (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0) {L : Subfield (HahnSeries ℝ k)}
    (hL : ∀ x ∈ L, IsInClosure (baseField Γ₀ Y) x) {c : HahnSeries ℝ k} (hc : IsInClosure L c) :
    ¬0 < (Z - c).orderTop := by
  intro hZc
  obtain ⟨b, hb, hcb⟩ := hc 0
  obtain ⟨b', hb', hbb'⟩ := hL b hb 0
  obtain ⟨P, hP, hbP⟩ := exists_polyRing_approx (support_subset_of_subset_range hδ hY) hb' 0
  have hZP : 0 < (Z - P).orderTop := by
    have h : Z - P = (Z - c) + ((c - b) + ((b - b') + (b' - P))) := by abel
    rw [h]
    exact orderTop_add_pos hZc (orderTop_add_pos (by exact_mod_cast hcb)
      (orderTop_add_pos (by exact_mod_cast hbb') (by exact_mod_cast hbP)))
  obtain ⟨a, d, ha, rfl⟩ := exists_sum_of_mem_polyRing hP
  exact not_orderTop_sub_pos hδ hp hN hY hZ
    (fun j r => (isLocFin_support_of_mem_KD (ha j) r).subset fun _ hg => hg) d hZP

/-- The completion step of Corollary 9.37.17 under the hypotheses of Theorem 9.37.16: `Γ₀` has a finite basis, `p` is prime and `R = {0}`. -/
theorem not_orderTop_sub_pos_closure_of_recurringEqZero {ι : Type*} [Finite ι] (bΓ : Basis ι ℤ Γ₀)
    (hp : p.Prime) (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) {Y Z : HahnSeries ℝ k}
    (hY : Y.support ⊆ range fun m => -δ m) (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0)
    {L : Subfield (HahnSeries ℝ k)} (hL : ∀ x ∈ L, IsInClosure (baseField Γ₀ Y) x)
    {c : HahnSeries ℝ k} (hc : IsInClosure L c) : ¬0 < (Z - c).orderTop :=
  not_orderTop_sub_pos_of_isInClosure hδ hp.pos (theorem_9_37_16 bΓ hp hδ hR).2.1 hY hZ hL hc

/-- Under the hypotheses of Theorem 9.37.16, `Z` is not in the completion of any subfield `L` whose elements lie in the completion of `B`. -/
theorem not_isInClosure_of_recurringEqZero {ι : Type*} [Finite ι] (bΓ : Basis ι ℤ Γ₀)
    (hp : p.Prime) (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) {Y Z : HahnSeries ℝ k}
    (hY : Y.support ⊆ range fun m => -δ m) (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0)
    {L : Subfield (HahnSeries ℝ k)} (hL : ∀ x ∈ L, IsInClosure (baseField Γ₀ Y) x) :
    ¬IsInClosure L Z := fun h =>
  not_orderTop_sub_pos_closure_of_recurringEqZero bΓ hp hδ hR hY hZ hL h (by simp)

/-- Corollary 9.37.17 for the base `B = K₀(Y)` itself: `Z` is not in the completion of `B`. This needs no open hypothesis. -/
theorem not_isInClosure_baseField {ι : Type*} [Finite ι] (bΓ : Basis ι ℤ Γ₀)
    (hp : p.Prime) (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) {Y Z : HahnSeries ℝ k}
    (hY : Y.support ⊆ range fun m => -δ m) (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0) :
    ¬IsInClosure (baseField Γ₀ Y) Z :=
  not_isInClosure_of_recurringEqZero bΓ hp hδ hR hY hZ fun _ hx => isInClosure_of_mem hx

/-- **Corollary 9.37.17 (`Z` is not in the completion of `L`).** Let `Γ₀` have a finite basis, let `p` be a prime, let `(δₙ)` be an exponent sequence in `Γ₀` with `R = {0}`, let `Y` have its support in `{-δₘ}`, and let `Z` have a nonzero coefficient at `-δₙ/p` for every `n`, as `Z = Y^{1/p}`. Assume Lemma 3.57.1. Then no `c` in the completion of `L = h(K₀(Y))` has `ν(Z - c) > 0`. So `Z` is not in the completion of `L`, and `Z ∉ L`. -/
theorem corollary_9_37_17 (hH : HenselizationInClosure k) {ι : Type*} [Finite ι]
    (bΓ : Basis ι ℤ Γ₀) (hp : p.Prime) (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ)
    {Y Z : HahnSeries ℝ k} (hY : Y.support ⊆ range fun m => -δ m)
    (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0) :
    (∀ c, IsInClosure (henselization (baseField Γ₀ Y)) c → ¬0 < (Z - c).orderTop) ∧
      ¬IsInClosure (henselization (baseField Γ₀ Y)) Z ∧ Z ∉ henselization (baseField Γ₀ Y) := by
  have hL : ∀ x ∈ henselization (baseField Γ₀ Y), IsInClosure (baseField Γ₀ Y) x :=
    hH (baseField Γ₀ Y)
  have h2 := not_isInClosure_of_recurringEqZero bΓ hp hδ hR hY hZ hL
  exact ⟨fun c hc => not_orderTop_sub_pos_closure_of_recurringEqZero bΓ hp hδ hR hY hZ hL hc, h2,
    fun hZL => h2 (isInClosure_of_mem hZL)⟩

end Corollary17

/-! ### Series along a sequence of exponents -/

section Series

variable {e e' : ℕ → ℝ}

/-- The Hahn series `∑ₙ aₙ u^{eₙ}` for a strictly increasing sequence `(eₙ)`. -/
noncomputable def seqSeries (e : ℕ → ℝ) (he : StrictMono e) (a : ℕ → k) : HahnSeries ℝ k :=
  embDomain (OrderEmbedding.ofStrictMono e he) ⟨a, Set.IsPWO.of_linearOrder _⟩

theorem coeff_seqSeries (he : StrictMono e) (a : ℕ → k) (n : ℕ) :
    (seqSeries e he a).coeff (e n) = a n :=
  embDomain_coeff (f := OrderEmbedding.ofStrictMono e he) (a := n)

theorem coeff_seqSeries_of_not_mem (he : StrictMono e) (a : ℕ → k) {g : ℝ} (hg : g ∉ range e) :
    (seqSeries e he a).coeff g = 0 :=
  embDomain_of_notMem_range hg

theorem support_seqSeries_subset (he : StrictMono e) (a : ℕ → k) :
    (seqSeries e he a).support ⊆ range e := fun g hg => by
  by_contra h
  exact hg (coeff_seqSeries_of_not_mem he a h)

/-- The partial sum `∑_{n < N} aₙ u^{eₙ}`. -/
noncomputable def headSum (e : ℕ → ℝ) (a : ℕ → k) (N : ℕ) : HahnSeries ℝ k :=
  ∑ n ∈ Finset.range N, single (e n) (a n)

theorem coeff_headSum (he : StrictMono e) (a : ℕ → k) (N m : ℕ) :
    (headSum e a N).coeff (e m) = if m < N then a m else 0 := by
  rw [headSum, coeff_sum]
  simp only [coeff_single, he.injective.eq_iff]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem coeff_headSum_of_not_mem (a : ℕ → k) (N : ℕ) {g : ℝ} (hg : g ∉ range e) :
    (headSum e a N).coeff g = 0 := by
  rw [headSum, coeff_sum]
  exact Finset.sum_eq_zero fun n _ => by
    rw [coeff_single, ite_eq_right fun h => hg ⟨n, h.symm⟩]

/-- The tail `∑_{n ≥ N} aₙ u^{eₙ}` has no coefficient below `e_N`. -/
theorem coeff_sub_headSum (he : StrictMono e) (a : ℕ → k) (N : ℕ) {g : ℝ} (hg : g < e N) :
    (seqSeries e he a - headSum e a N).coeff g = 0 := by
  rw [coeff_sub]
  by_cases h : g ∈ range e
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_seqSeries, coeff_headSum he, ite_eq_left (he.lt_iff_lt.1 hg), sub_self]
  · rw [coeff_seqSeries_of_not_mem he a h, coeff_headSum_of_not_mem a N h, sub_self]

theorem support_sub_headSum_subset (he : StrictMono e) (a : ℕ → k) (N : ℕ) :
    (seqSeries e he a - headSum e a N).support ⊆ Ici (e N) := fun g hg => by
  by_contra h
  exact hg (coeff_sub_headSum he a N (not_le.1 h))

theorem headSum_mem_KD {Γ₀ : AddSubgroup ℝ} (he : ∀ n, e n ∈ Γ₀) (a : ℕ → k) (N : ℕ) :
    headSum e a N ∈ KD k Γ₀ :=
  sum_mem fun n _ => single_mem_KD (he n) _

theorem sumPow_subset_Iic {S : Set ℝ} (hS : S ⊆ Iic 0) : ∀ m : ℕ, sumPow S m ⊆ Iic 0
  | 0 => by
    intro x hx
    rw [show x = 0 from hx]
    simp
  | m + 1 => by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 := sumPow_subset_Iic hS m hx
    have h2 := hS hy
    simp only [mem_Iic] at h1 h2 ⊢
    linarith

theorem sumPow_succ_subset_Iio {S : Set ℝ} (hS : S ⊆ Iio 0) (m : ℕ) :
    sumPow S (m + 1) ⊆ Iio 0 := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h1 := sumPow_subset_Iic (hS.trans Iio_subset_Iic_self) m hx
  have h2 := hS hy
  simp only [mem_Iic, mem_Iio] at h1 h2 ⊢
  linarith

/-- In characteristic `p` the Hahn field has characteristic `p`. -/
theorem charP_hahn (p : ℕ) [CharP k p] : CharP (HahnSeries ℝ k) p :=
  charP_of_injective_ringHom (f := (C : k →+* HahnSeries ℝ k)) C_injective p

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem headSum_pow (he' : ∀ n, e' n = p * e n) (a : ℕ → k) (N : ℕ) :
    headSum e a N ^ p = headSum e' (fun n => a n ^ p) N := by
  have := charP_hahn (k := k) p
  rw [headSum, sum_pow_char, headSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [single_pow, he' n, nsmul_eq_mul]

/-- **The Frobenius on a series along a sequence.** In characteristic `p`, let `eₙ < 0` increase strictly to `0`, and let `e'ₙ = peₙ`. Then `(∑ₙ aₙ u^{eₙ})^p = ∑ₙ aₙ^p u^{e'ₙ}`. -/
theorem seqSeries_pow (he : StrictMono e) (hneg : ∀ n, e n < 0) (hlim : Tendsto e atTop (𝓝 0))
    (he'm : StrictMono e') (he' : ∀ n, e' n = p * e n) (a : ℕ → k) :
    seqSeries e he a ^ p = seqSeries e' he'm (fun n => a n ^ p) := by
  have := charP_hahn (k := k) p
  have hpr : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  set S := seqSeries e he a with hSdef
  set S' := seqSeries e' he'm (fun n => a n ^ p) with hS'def
  have hdec : ∀ N, S ^ p - S' =
      (S - headSum e a N) ^ p - (S' - headSum e' (fun n => a n ^ p) N) := by
    intro N
    rw [sub_pow_char, headSum_pow he' a N]
    ring
  -- below `p e_N` both tails vanish
  have hlow : ∀ N, ∀ g : ℝ, g < p * e N → (S ^ p - S').coeff g = 0 := by
    intro N g hg
    rw [hdec N, coeff_sub]
    have h1 : ((S - headSum e a N) ^ p).coeff g = 0 := by
      by_contra h
      have hmem := support_pow_subset _ p ((mem_support _ _).2 h)
      have := sumPow_subset_Ici (support_sub_headSum_subset he a N) p hmem
      simp only [mem_Ici] at this
      linarith
    have h2 : (S' - headSum e' (fun n => a n ^ p) N).coeff g = 0 :=
      coeff_sub_headSum he'm _ N (by rw [he' N]; exact hg)
    rw [h1, h2, sub_zero]
  rw [← sub_eq_zero]
  ext g
  rw [coeff_zero]
  rcases lt_or_ge g 0 with hg | hg
  · have hlim' : Tendsto (fun n => (p : ℝ) * e n) atTop (𝓝 0) := by
      simpa using hlim.const_mul (p : ℝ)
    obtain ⟨N, hN⟩ := (hlim'.eventually (lt_mem_nhds hg)).exists
    exact hlow N g hN
  · rw [coeff_sub]
    have hS : S.support ⊆ Iio 0 := (support_seqSeries_subset he a).trans (by
      rintro _ ⟨n, rfl⟩
      exact hneg n)
    have h1 : (S ^ p).coeff g = 0 := by
      by_contra h
      have hmem := support_pow_subset S p ((mem_support _ _).2 h)
      have := sumPow_succ_subset_Iio hS (p - 1)
      rw [Nat.sub_add_cancel hpr.one_le] at this
      exact (not_lt.2 hg) (this hmem)
    have h2 : S'.coeff g = 0 := by
      refine coeff_seqSeries_of_not_mem he'm _ ?_
      rintro ⟨n, hn⟩
      have : e' n < 0 := by rw [he' n]; exact mul_neg_of_pos_of_neg hp0 (hneg n)
      linarith
    rw [h1, h2, sub_zero]

end Series

/-! ### Proposition 9.33.30 for `ρ₀ = 0`: the elements `Y` and `Z` -/

section Prop30

variable {Γ₀ : AddSubgroup ℝ} {p : ℕ} {δ : ℕ → ℝ}

theorem strictMono_neg_div (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) :
    StrictMono fun n => -(δ n / p) := fun _ _ h =>
  neg_lt_neg (div_lt_div_of_pos_right (hδ.strictAnti h) (by exact_mod_cast hp))

theorem strictMono_neg (hδ : IsExponentSeq Γ₀ δ) : StrictMono fun n => -δ n := fun _ _ h =>
  neg_lt_neg (hδ.strictAnti h)

/-- The element `Z = ∑ₙ aₙ u^{-δₙ/p}`. -/
noncomputable def rootSeries (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) (a : ℕ → k) :
    HahnSeries ℝ k :=
  seqSeries (fun n => -(δ n / p)) (strictMono_neg_div hδ hp) a

/-- The element `Y = ∑ₙ aₙ^p u^{-δₙ}` of the Setting of Section 9.33, with `cₙ = aₙ^p`. -/
noncomputable def ySeries (p : ℕ) (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) : HahnSeries ℝ k :=
  seqSeries (fun n => -δ n) (strictMono_neg hδ) fun n => a n ^ p

theorem coeff_rootSeries (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) (a : ℕ → k) (n : ℕ) :
    (rootSeries hδ hp a).coeff (-(δ n / p)) = a n :=
  coeff_seqSeries (strictMono_neg_div hδ hp) a n

theorem support_ySeries (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) :
    (ySeries p hδ a).support ⊆ range fun m => -δ m :=
  support_seqSeries_subset _ _

/-- **Proposition 9.33.30, `Z^p = Y`.** In characteristic `p`, `(∑ₙ aₙ u^{-δₙ/p})^p = ∑ₙ aₙ^p u^{-δₙ}`. -/
theorem rootSeries_pow [Fact p.Prime] [CharP k p] (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) :
    rootSeries hδ (Fact.out : p.Prime).pos a ^ p = ySeries p hδ a := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine seqSeries_pow _ (fun n => ?_) ?_ _ (fun n => ?_) a
  · have := div_pos (hδ.pos n) hp0
    linarith
  · simpa using (hδ.tendsto.div_const (p : ℝ)).neg
  · field_simp

/-- **Proposition 9.33.30, the degree.** In characteristic `p`, if `z ∉ L` and `z^p ∈ L`, then `X^p - z^p` is irreducible over `L`, and `[L(z) : L] = p`. So `L(z)/L` is purely inseparable of degree `p`. -/
theorem irreducible_and_finrank_of_pow_mem {F : Type*} [Field F] [Fact p.Prime] [CharP F p]
    (L : Subfield F) {z : F} (hz : z ∉ L) (hzp : z ^ p ∈ L) :
    Irreducible (Polynomial.X ^ p - Polynomial.C (⟨z ^ p, hzp⟩ : L)) ∧
      finrank L (IntermediateField.adjoin L {z}) = p := by
  have hp : p.Prime := Fact.out
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨z ^ p, hzp⟩ : L)) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hz ?_
    have h1 : (b : F) ^ p = z ^ p := by
      have := congrArg (fun x : L => (x : F)) hb
      simpa using this
    have h2 : ((b : F) - z) ^ p = 0 := by rw [sub_pow_char, h1, sub_self]
    have h3 : (b : F) = z := sub_eq_zero.1 ((pow_eq_zero_iff hp.ne_zero).1 h2)
    exact h3 ▸ b.2
  have hmon : (Polynomial.X ^ p - Polynomial.C (⟨z ^ p, hzp⟩ : L)).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have haev : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C (⟨z ^ p, hzp⟩ : L)) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self _
  have hmin := minpoly.eq_of_irreducible_of_monic hirr haev hmon
  have hint : IsIntegral L z := ⟨_, hmon, by rwa [Polynomial.aeval_def] at haev⟩
  refine ⟨hirr, ?_⟩
  rw [IntermediateField.adjoin.finrank hint, ← hmin, Polynomial.natDegree_X_pow_sub_C]

/-- **Corollary 9.37.17 for `Z = ∑ₙ aₙ u^{-δₙ/p}`.** Let `k` have characteristic `p`, let `Γ₀` have a finite basis, let `(δₙ)` be an exponent sequence in `Γ₀` with `R = {0}`, and let every `aₙ` be nonzero. Put `Y = ∑ₙ aₙ^p u^{-δₙ}` and `L = h(K₀(Y))`, and assume Lemma 3.57.1. Then `Z^p = Y`, `Z` is not in the completion of `L`, `Z ∉ L`, `X^p - Y` is irreducible over `L`, and `[L(Z) : L] = p`. -/
theorem corollary_9_37_17_series (hH : HenselizationInClosure k) [hpF : Fact p.Prime] [CharP k p]
    {ι : Type*} [Finite ι] (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ)
    (hR : RecurringEqZero Γ₀ p δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) :
    rootSeries hδ hpF.out.pos a ^ p = ySeries p hδ a ∧
      ¬IsInClosure (henselization (baseField Γ₀ (ySeries p hδ a))) (rootSeries hδ hpF.out.pos a) ∧
      rootSeries hδ hpF.out.pos a ∉ henselization (baseField Γ₀ (ySeries p hδ a)) ∧
      finrank (henselization (baseField Γ₀ (ySeries p hδ a)))
        (IntermediateField.adjoin (henselization (baseField Γ₀ (ySeries p hδ a)))
          {rootSeries hδ hpF.out.pos a}) = p := by
  have := charP_hahn (k := k) p
  have hpow := rootSeries_pow (p := p) hδ a
  have hc := corollary_9_37_17 (Z := rootSeries hδ hpF.out.pos a) hH bΓ hpF.out hδ hR
    (support_ySeries (p := p) hδ a)
    (fun n => by rw [coeff_rootSeries]; exact ha n)
  have hYL : rootSeries hδ hpF.out.pos a ^ p ∈ henselization (baseField Γ₀ (ySeries p hδ a)) := by
    rw [hpow]
    exact le_henselization _ (Y_mem_baseField (Γ₀ := Γ₀))
  exact ⟨hpow, hc.2.1, hc.2.2, (irreducible_and_finrank_of_pow_mem _ hc.2.2 hYL).2⟩

end Prop30

/-! ### The members of regime (A) -/

section Members

/-- **The distance of `μZ` to `L` is not attained.** Let `L` contain the constants, and let no `c ∈ L` have `ν(Z - c) > 0`. Then every `c ∈ L` has `ν(μZ - c) < ν(μ)`, for every `μ ∈ L` with `μ ≠ 0`. This is the last paragraph of the proof of Proposition 9.33.42: subtract the residue of `Z - c/μ`. -/
theorem orderTop_mul_sub_lt {L : Subfield (HahnSeries ℝ k)} (hC : ∀ r : k, C r ∈ L)
    {Z : HahnSeries ℝ k} (hZ : ∀ c ∈ L, ¬0 < (Z - c).orderTop) {μ : HahnSeries ℝ k}
    (hμ : μ ∈ L) (hμ0 : μ ≠ 0) {c : HahnSeries ℝ k} (hc : c ∈ L) :
    (μ * Z - c).orderTop < μ.orderTop := by
  by_contra hle
  push Not at hle
  have hcμ : c / μ ∈ L := div_mem hc hμ
  have hdec : μ * Z - c = μ * (Z - c / μ) := by
    rw [mul_sub, mul_div_cancel₀ _ hμ0]
  by_cases ho : Z - c / μ = 0
  · exact hZ _ hcμ (by rw [ho, orderTop_zero]; exact WithTop.coe_lt_top 0)
  have ho0 : 0 ≤ (Z - c / μ).orderTop := by
    rw [hdec, orderTop_mul, ← order_eq_orderTop_of_ne_zero hμ0,
      ← order_eq_orderTop_of_ne_zero ho] at hle
    rw [← order_eq_orderTop_of_ne_zero ho]
    have : μ.order ≤ μ.order + (Z - c / μ).order := by exact_mod_cast hle
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (Z - c / μ).order)
  apply hZ (c / μ + C ((Z - c / μ).coeff 0)) (add_mem hcμ (hC _))
  rw [show Z - (c / μ + C ((Z - c / μ).coeff 0)) = Z - c / μ - C ((Z - c / μ).coeff 0) by ring]
  exact orderTop_sub_C_pos ho0

variable {Γ₀ : AddSubgroup ℝ} {p : ℕ} {δ : ℕ → ℝ}

/-- **The distance of `μZ` to `K₀` is `ν(μ)`.** If every `δₙ` lies in `pΓ₀` (the normalization of Section 9.33), then the partial sums `μ ∑_{n < N} aₙ u^{-δₙ/p}` lie in `K₀`, and they approach `μZ` up to every value below `ν(μ)`. -/
theorem exists_lt_orderTop_mul_rootSeries_sub (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p)
    (hpΓ : ∀ n, δ n ∈ pPow p 1 Γ₀) (a : ℕ → k) {μ : HahnSeries ℝ k} (hμ : μ ∈ KD k Γ₀)
    (hμ0 : μ ≠ 0) {R : ℝ} (hR : (R : WithTop ℝ) < μ.orderTop) :
    ∃ c ∈ KD k Γ₀, (R : WithTop ℝ) < (μ * rootSeries hδ hp a - c).orderTop := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hmem : ∀ n, -(δ n / p) ∈ Γ₀ := fun n => by
    obtain ⟨y, hy, hyx⟩ := mem_pPow.1 (hpΓ n)
    rw [← hyx, pow_one, mul_div_cancel_left₀ _ hp0.ne']
    exact Γ₀.neg_mem hy
  rw [← order_eq_orderTop_of_ne_zero hμ0] at hR
  have hR' : R - μ.order < 0 := by
    have : R < μ.order := by exact_mod_cast hR
    linarith
  have hlim : Tendsto (fun n => -(δ n / p)) atTop (𝓝 0) := by
    simpa using (hδ.tendsto.div_const (p : ℝ)).neg
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hR')).exists
  refine ⟨μ * headSum (fun n => -(δ n / p)) a N, mul_mem hμ (headSum_mem_KD hmem a N), ?_⟩
  rw [← mul_sub, orderTop_mul, ← order_eq_orderTop_of_ne_zero hμ0]
  have htail : ((-(δ N / p) : ℝ) : WithTop ℝ) ≤
      (rootSeries hδ hp a - headSum (fun n => -(δ n / p)) a N).orderTop :=
    le_orderTop_iff_forall.2 fun g hg =>
      coeff_sub_headSum (strictMono_neg_div hδ hp) a N (by exact_mod_cast hg)
  calc (R : WithTop ℝ) < ((μ.order + -(δ N / p) : ℝ) : WithTop ℝ) := by
        exact_mod_cast (by linarith : R < μ.order + -(δ N / p))
    _ = (μ.order : WithTop ℝ) + ((-(δ N / p) : ℝ) : WithTop ℝ) := WithTop.coe_add _ _
    _ ≤ _ := add_le_add le_rfl htail

/-- **The members of regime (A), Corollary 9.33.41, part 2, with `Λ' = ν(μ)`.** Let `L ⊇ K₀` be a subfield such that no `c ∈ L` has `ν(Z - c) > 0`, where `Z = ∑ₙ aₙ u^{-δₙ/p}` and every `δₙ` lies in `pΓ₀`. Let `μ ∈ K₀` be nonzero, and let `ν(x) > ν(μ)`. Then `z = μZ + x` has `ν(z - c) < ν(μ)` for every `c ∈ L`, and for every `R < ν(μ)` some `c ∈ K₀` has `ν(z - c) > R`. So `dist(z, L) = ν(μ)`, and it is not attained. If `ν(μZ) > 0` and `ν(x) > 0`, then `ν(z) > 0`. -/
theorem regimeA_members (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) (hpΓ : ∀ n, δ n ∈ pPow p 1 Γ₀)
    (a : ℕ → k) {L : Subfield (HahnSeries ℝ k)} (hKL : KD k Γ₀ ≤ L)
    (hZ : ∀ c ∈ L, ¬0 < (rootSeries hδ hp a - c).orderTop) {μ : HahnSeries ℝ k}
    (hμ : μ ∈ KD k Γ₀) (hμ0 : μ ≠ 0) {x : HahnSeries ℝ k} (hx : μ.orderTop < x.orderTop) :
    (∀ c ∈ L, (μ * rootSeries hδ hp a + x - c).orderTop < μ.orderTop) ∧
      (∀ R : ℝ, (R : WithTop ℝ) < μ.orderTop →
        ∃ c ∈ KD k Γ₀, (R : WithTop ℝ) < (μ * rootSeries hδ hp a + x - c).orderTop) ∧
      (0 < (μ * rootSeries hδ hp a).orderTop → 0 < x.orderTop →
        0 < (μ * rootSeries hδ hp a + x).orderTop) := by
  set Z := rootSeries hδ hp a
  have hC : ∀ r : k, C r ∈ L := fun r => hKL (C_mem_KD r)
  refine ⟨fun c hc => ?_, fun R hR => ?_, fun h1 h2 => orderTop_add_pos h1 h2⟩
  · have hlt := orderTop_mul_sub_lt hC hZ (hKL hμ) hμ0 hc
    rw [show μ * Z + x - c = (μ * Z - c) - -x by ring,
      orderTop_sub (by rw [orderTop_neg]; exact hlt.trans hx)]
    exact hlt
  · obtain ⟨c, hc, hRc⟩ := exists_lt_orderTop_mul_rootSeries_sub hδ hp hpΓ a hμ hμ0 hR
    refine ⟨c, hc, ?_⟩
    rw [show μ * Z + x - c = (μ * Z - c) + x by ring]
    exact (lt_min hRc (hR.trans hx)).trans_le min_orderTop_le_orderTop_add

end Members

/-! ### Theorem 9.34.19, part 3: the criterion for geometric sequences -/

section Criterion

/-- **Theorem 9.34.19, part 3.** Let `δₙ = κβⁿ` (Lean index `n + 1`) with `κ, β ∈ ℤ[√d]`, `κ ≠ 0`, where `ℤ[√d] → ℝ` is injective, and let the conjugate `s(β)` be at least `1`. Then `δₙ/p` is never a sum of terms of the sequence. Apply `s` to a relation `δₙ/p = ∑ᵢ δ_{mᵢ}` and divide by `s(κ)`: `s(β)ⁿ/p = ∑ᵢ s(β)^{mᵢ} ≥ s(β)ⁿ`, which is false. -/
theorem not_isSumOfTerms_of_conj {d : ℤ} (hd : 0 ≤ d)
    (hinj : Function.Injective (Zsqrtd.toReal hd)) {Γ₀ : AddSubgroup ℝ} {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) {κ β : ℤ√d} (hδκ : ∀ m, δ m = Zsqrtd.toReal hd (κ * β ^ (m + 1)))
    (hκ : κ ≠ 0) (hβ : 1 ≤ Zsqrtd.toReal hd (star β)) {p : ℕ} (hp : 1 < p) (n : ℕ) :
    ¬IsSumOfTerms δ (δ n / p) := by
  rintro ⟨s, hs0, hs⟩
  set f := Zsqrtd.toReal hd
  have hp0 : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hrel : (p : ℤ√d) * (s.map fun m => κ * β ^ (m + 1)).sum = κ * β ^ (n + 1) := by
    apply hinj
    rw [map_mul, map_natCast, map_multiset_sum, Multiset.map_map]
    have : s.map (f ∘ fun m => κ * β ^ (m + 1)) = s.map δ :=
      Multiset.map_congr rfl fun m _ => (hδκ m).symm
    rw [this, hs, ← hδκ n]
    field_simp
  set g : ℤ√d →+* ℝ := f.comp (starRingEnd (ℤ√d))
  have hg : ∀ x, g x = f (star x) := fun _ => rfl
  have hrel' := congrArg g hrel
  simp only [map_mul, map_natCast, map_multiset_sum, Multiset.map_map, map_pow,
    Function.comp_def] at hrel'
  rw [Multiset.sum_map_mul_left] at hrel'
  have hgκ : g κ ≠ 0 := by
    rw [hg]
    intro h
    apply hκ
    have : star κ = 0 := hinj (by rw [h, map_zero])
    simpa using this
  set b := g β with hb
  have hb1 : 1 ≤ b := by rw [hb, hg]; exact hβ
  have hsum : (p : ℝ) * (s.map fun m => b ^ (m + 1)).sum = b ^ (n + 1) := by
    apply mul_left_cancel₀ hgκ
    rw [← hrel']
    ring
  obtain ⟨m₀, hm₀⟩ := Multiset.exists_mem_of_ne_zero hs0
  have hnm : n < m₀ := hδ.lt_of_mem_of_sum_eq hp1 hs hm₀
  have hle1 : b ^ (n + 1) ≤ b ^ (m₀ + 1) := pow_le_pow_right₀ hb1 (by omega)
  have hle2 : b ^ (m₀ + 1) ≤ (s.map fun m => b ^ (m + 1)).sum :=
    Multiset.single_le_sum (fun x hx => by
      obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hx
      positivity) _ (Multiset.mem_map_of_mem _ hm₀)
  have hpos : 0 < b ^ (n + 1) := by positivity
  nlinarith

end Criterion

/-! ### Example 9.37.18: the comparison with Section 9.34 -/

section Example18

open T5TestTwoExponents

/-- Example 9.37.18: if `δₙ = (2√2 - 2)ⁿ = κβⁿ` with `κ, β ∈ ℤ[√2]`, then `β = 2√2 - 2`, and its conjugate `-2√2 - 2` is negative. So the criterion of Theorem 9.34.19, part 3, does not apply to this sequence. Theorem 9.37.16 covers it (`exSeq_conditionNR`). -/
theorem exSeq_conj_neg {κ β : ℤ√2} (h : ∀ m, exSeq m = toR (κ * β ^ (m + 1))) :
    toR (star β) < 0 := by
  have hβ : toR β = 2 * √2 - 2 := by
    have e1 : exSeq 1 = exSeq 0 * toR β := by
      rw [h 1, h 0, ← map_mul]
      congr 1
      ring
    have e2 : exSeq 1 = exSeq 0 * (2 * √2 - 2) := by
      simp only [exSeq]
      ring
    exact mul_left_cancel₀ (exSeq_isExponentSeq.pos 0).ne' (e1.symm.trans e2)
  have hβ' : β = ⟨-2, 2⟩ := toR_injective (by rw [hβ, toR_mk]; push_cast; ring)
  rw [hβ', Zsqrtd.star_mk, toR_mk]
  push_cast
  have := Real.sqrt_nonneg 2
  linarith

/-- The embedding `ℤ√3 → ℝ`. -/
noncomputable def toR3 : ℤ√3 →+* ℝ := Zsqrtd.toReal (by norm_num)

theorem toR3_mk (a b : ℤ) : toR3 ⟨a, b⟩ = a + b * √3 := by
  simp [toR3]

theorem toR3_injective : Function.Injective toR3 := by
  refine Zsqrtd.toReal_injective _ fun n h => ?_
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- The group `Γ₀ = ℤ + ℤ√3`. -/
noncomputable def Gamma3 : AddSubgroup ℝ := toR3.toAddMonoidHom.range

theorem toR3_mem (z : ℤ√3) : toR3 z ∈ Gamma3 := ⟨z, rfl⟩

/-- The unit `ε = 2 - √3` of `ℤ√3`. -/
def eps3 : ℤ√3 := ⟨2, -1⟩

theorem norm_pow' {d : ℤ} (z : ℤ√d) : ∀ n : ℕ, (z ^ n).norm = z.norm ^ n
  | 0 => by simp [Zsqrtd.norm_one]
  | n + 1 => by rw [pow_succ, Zsqrtd.norm_mul, norm_pow' z n, pow_succ]

theorem norm_eps3 : eps3.norm = 1 := by
  simp [Zsqrtd.norm_def, eps3]

theorem sqrt3_bounds : 5 / 3 < √3 ∧ √3 < 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- The sequence `δₙ = (6 - 3√3)ⁿ` of Example 9.37.18, with the Lean index shifted by one. -/
noncomputable def seq3 (n : ℕ) : ℝ := (6 - 3 * √3) ^ (n + 1)

theorem seq3_eq (n : ℕ) : seq3 n = 3 ^ (n + 1) * toR3 (eps3 ^ (n + 1)) := by
  rw [seq3, map_pow, eps3, toR3_mk, ← mul_pow]
  push_cast
  ring_nf

theorem ratio3_pos : 0 < 6 - 3 * √3 := by
  have := sqrt3_bounds; linarith

theorem ratio3_lt_one : 6 - 3 * √3 < 1 := by
  have := sqrt3_bounds; linarith

/-- Example 9.37.18: `0 < 6 - 3√3 < 1`, so `(δₙ)` is an exponent sequence in `Γ₀ = ℤ + ℤ√3`. -/
theorem seq3_isExponentSeq : IsExponentSeq Gamma3 seq3 where
  mem n := by
    rw [seq3_eq]
    have : (3 : ℝ) ^ (n + 1) * toR3 (eps3 ^ (n + 1)) = toR3 (3 ^ (n + 1) * eps3 ^ (n + 1)) := by
      rw [map_mul, map_pow, map_pow, map_ofNat]
    rw [this]
    exact toR3_mem _
  strictAnti m n hmn := pow_lt_pow_right_of_lt_one₀ ratio3_pos ratio3_lt_one (by omega)
  tendsto := (tendsto_pow_atTop_nhds_zero_of_lt_one ratio3_pos.le ratio3_lt_one).comp
    (tendsto_add_atTop_nat 1)

/-- Example 9.37.18: `δₙ ∈ 3ⁿΓ₀` (handbook index `n`, Lean index `n - 1`). -/
theorem seq3_mem_pPow (n : ℕ) : seq3 n ∈ pPow 3 (n + 1) Gamma3 :=
  mem_pPow.2 ⟨toR3 (eps3 ^ (n + 1)), toR3_mem _, by rw [seq3_eq]; push_cast; ring⟩

/-- Example 9.37.18: `δₙ ∉ 3ⁿ⁺¹Γ₀`, since `εⁿ ∉ 3Γ₀` for the unit `ε = 2 - √3`. So the `3`-depth of `δₙ` is exactly `n`. -/
theorem seq3_not_mem_pPow (n : ℕ) : seq3 n ∉ pPow 3 (n + 2) Gamma3 := by
  intro h
  obtain ⟨y, ⟨w, rfl⟩, hxy⟩ := mem_pPow.1 h
  have h1 : (3 : ℝ) ^ (n + 1) * toR3 (⟨3, 0⟩ * w) = 3 ^ (n + 1) * toR3 (eps3 ^ (n + 1)) := by
    rw [← seq3_eq, ← hxy, map_mul, toR3_mk]
    push_cast
    ring_nf
    rfl
  have h2 := toR3_injective (mul_left_cancel₀ (by positivity) h1)
  have h3 := congrArg Zsqrtd.norm h2
  rw [Zsqrtd.norm_mul, norm_pow', norm_eps3, one_pow] at h3
  have h4 : (⟨3, 0⟩ : ℤ√3).norm = 9 := by simp [Zsqrtd.norm_def]
  rw [h4] at h3
  omega

theorem seq3_mem_pPow_of_le {a n : ℕ} (h : a ≤ n + 1) : seq3 n ∈ pPow 3 a Gamma3 :=
  pPow_anti 3 Gamma3 h (seq3_mem_pPow n)

/-- Example 9.37.18: for every `a`, all but finitely many `δₙ` lie in `3ᵃΓ₀`. So the depth of Proposition 9.33.42 is infinite. -/
theorem seq3_eventually_mem_pPow (a : ℕ) : ∀ᶠ n in atTop, seq3 n ∈ pPow 3 a Gamma3 :=
  eventually_atTop.2 ⟨a, fun _ hn => seq3_mem_pPow_of_le (by omega)⟩

/-- Example 9.37.18: every `δₙ` lies in `3Γ₀`, and `R = {0}`. -/
theorem seq3_recurringEqZero : RecurringEqZero Gamma3 3 seq3 := by
  intro g _
  constructor
  · intro hrec
    obtain ⟨n, hn⟩ := hrec.nonempty
    have := (pPow 3 1 Gamma3).sub_mem (seq3_mem_pPow_of_le (a := 1) (n := n) (by omega)) hn
    simpa using this
  · intro hg3
    refine Set.infinite_univ.mono fun n _ => ?_
    exact (pPow 3 1 Gamma3).sub_mem (seq3_mem_pPow_of_le (by omega)) hg3

/-- Example 9.37.18: the criterion of Section 9.34 applies to `(6 - 3√3)ⁿ`, since the conjugate `6 + 3√3` of the ratio is greater than `1`. So `δₙ/3` is never a sum of terms of the sequence. -/
theorem seq3_not_isSumOfTerms (n : ℕ) : ¬IsSumOfTerms seq3 (seq3 n / 3) := by
  have h := not_isSumOfTerms_of_conj (d := 3) (by norm_num) toR3_injective seq3_isExponentSeq
    (κ := 1) (β := ⟨6, -3⟩) (fun m => by
      show seq3 m = toR3 _
      rw [one_mul, map_pow, toR3_mk, seq3]
      push_cast
      ring_nf)
    one_ne_zero (by
      show 1 ≤ toR3 _
      rw [Zsqrtd.star_mk, toR3_mk]
      push_cast
      have := Real.sqrt_nonneg 3
      linarith) (p := 3) (by norm_num) n
  exact_mod_cast h

theorem seq3_notSumSet : notSumSet 3 seq3 = univ := by
  ext n
  simp only [notSumSet, mem_ofPred_eq, mem_univ, iff_true]
  exact_mod_cast seq3_not_isSumOfTerms n

/-- Example 9.37.18: (NR) holds for `(6 - 3√3)ⁿ`. Both Theorem 9.34.19, part 3, and Theorem 9.37.16 give it. -/
theorem seq3_conditionNR : ConditionNR 3 seq3 :=
  conditionNR_of_infinite (by rw [seq3_notSumSet]; exact Set.infinite_univ)

end Example18

end Singularity.T5RegimeANonempty
