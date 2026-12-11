/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Charts.Proof.HenselWindow
import Singularity.Charts.RadiusPos

/-!
# Bounds for the twists of a formal action

In the proof of Statement C (Section 21.3 of Volume 10), an isometric flow `g` twists the Taylor
cover `Θ` of `L`: `gΘg⁻¹ = Θ ∘ φ` for a tuple `φ` of power series. This file proves bounds on the
coefficients `D_e(f)` of `Θ(f) = Σ_e D_e(f) Y^e` that the plan uses.

The first bound (item SC-sep, Lemma A) moves norm-nonincreasing behaviour of `Θ' = Θ ∘ φ` at radii
`ρ` to `Θ` at radii `R`, on the elements `f` for which `Θ(f)` is a polynomial. The hypothesis is
that the substitution of `φ` is faithful for the Gauss norms: every coefficient `p_d R^d` of a
polynomial `p` is bounded by some coefficient `q_e ρ^e` of `q = p ∘ φ`. In the plan this holds when
the top parts of `φ` are algebraically independent, with `R_j = ‖φ_j‖_ρ`, and the conclusion gives
condition (L). Deriving the faithfulness from the independence is not done here.

The second bound (item SC-isom-tight, Lemma B) shows that the mixed terms through a non-tight axis
are strict. If the coefficients of `Θ` compose along disjoint multi-indices, as for the Taylor cover
`Θ(f)(Y) = f(x + Y)`, if `Θ` is norm-nonincreasing at `ρ`, if axis `a` is strict
(`|D_{nε_a}(f)| ρ_a^n < |f|` for `f ≠ 0` and `n ≥ 1`) and if the pure terms of `Θ(h)` are bounded
by `B > 0`, then every term `D_e(h) ρ^e` with `e_a ≥ 1` and `e ≠ e_a ε_a` is strictly below `B`.
The same holds for a pure term `D_{nε_a}(h)` when `n ≥ 1` is a unit of `κ` and
`D_{ε_a} D_{(n-1)ε_a} = n D_{nε_a}`.

## Main results

* `Charts.FormalAction.isNormNonincreasingOn_of_subst`: Lemma A.
* `Charts.FormalAction.coeff_lt_of_strictAxis`: Lemma B, the mixed terms.
* `Charts.FormalAction.coeff_single_lt_of_strictAxis`: Lemma B, the pure terms of unit degree.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace FormalAction

variable {L : IntermediateField k (HahnSeries ℝ κ)} {m : ℕ}

/-- **Lemma A.** Let `Θ' = Θ ∘ φ` be norm-nonincreasing at the radii `ρ`. If the substitution of
`φ` is faithful for the Gauss norms at `R` and `ρ`, so that every term `p_d R^d` of a polynomial `p`
is at most some term `q_e ρ^e` of `q = p ∘ φ`, then `Θ` is norm-nonincreasing at `R` on the
elements `f` for which `Θ(f)` is a polynomial. -/
theorem isNormNonincreasingOn_of_subst (Θ Θ' : FormalAction L m)
    (φ : Fin m → MvPowerSeries (Fin m) L)
    (hΘ' : ∀ f : L, Θ'.toAlgHom f = MvPowerSeries.subst φ (Θ.toAlgHom f))
    {ρ R : Fin m → ℝ≥0} (hNNI : Θ'.IsNormNonincreasingOn Set.univ ρ)
    (hfaith : ∀ (p : MvPolynomial (Fin m) L) (d : Fin m →₀ ℕ), ∃ e : Fin m →₀ ℕ,
      absVal ((p.coeff d : L) : HahnSeries ℝ κ) * d.prod (fun i n => R i ^ n) ≤
        absVal ((MvPowerSeries.coeff e
          (MvPowerSeries.subst φ (p : MvPowerSeries (Fin m) L)) : L) : HahnSeries ℝ κ) *
          e.prod (fun i n => ρ i ^ n)) :
    Θ.IsNormNonincreasingOn {f | ∃ p : MvPolynomial (Fin m) L, Θ.toAlgHom f = p} R := by
  rintro f ⟨p, hp⟩ d
  obtain ⟨e, he⟩ := hfaith p d
  rw [hp, MvPolynomial.coeff_coe]
  refine he.trans ?_
  rw [← hp, ← hΘ']
  exact hNNI f (Set.mem_univ f) e

/-- The weight `ρ^e` of a sum of multi-indices is the product of the weights. -/
theorem prod_pow_add (ρ : Fin m → ℝ≥0) (a b : Fin m →₀ ℕ) :
    (a + b).prod (fun i n => ρ i ^ n) =
      a.prod (fun i n => ρ i ^ n) * b.prod (fun i n => ρ i ^ n) :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

/-- The weight `ρ^e` of `e = n ε_j` is `ρ_j^n`. -/
theorem prod_pow_single (ρ : Fin m → ℝ≥0) (j : Fin m) (n : ℕ) :
    (Finsupp.single j n).prod (fun i n => ρ i ^ n) = ρ j ^ n :=
  Finsupp.prod_single_index (pow_zero _)

variable (Θ : FormalAction L m)

/-- `Θ(0) = 0` has every coefficient `0`. -/
theorem absVal_coeff_zero (e : Fin m →₀ ℕ) :
    absVal ((MvPowerSeries.coeff e (Θ.toAlgHom 0) : L) : HahnSeries ℝ κ) = 0 := by
  simp

/-- **Lemma B, the mixed terms.** Suppose that the coefficients of `Θ` compose along disjoint
multi-indices, that `Θ` is norm-nonincreasing at `ρ`, that axis `a` is strict at `ρ` and that the
pure terms of `Θ(h)` are at most `B > 0`. Then every term `D_e(h) ρ^e` with `e_a ≥ 1` and
`e ≠ e_a ε_a` is strictly below `B`. -/
theorem coeff_lt_of_strictAxis {ρ : Fin m → ℝ≥0}
    (hNNI : Θ.IsNormNonincreasingOn Set.univ ρ)
    (hcomp : ∀ (f : L) (a b : Fin m →₀ ℕ), Disjoint a.support b.support →
      MvPowerSeries.coeff (a + b) (Θ.toAlgHom f) =
        MvPowerSeries.coeff a (Θ.toAlgHom (MvPowerSeries.coeff b (Θ.toAlgHom f))))
    {a : Fin m} (hstrict : ∀ f : L, f ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f) : L) : HahnSeries ℝ κ) *
        ρ a ^ n < absVal (f : HahnSeries ℝ κ))
    {h : L} {B : ℝ≥0} (hB : 0 < B)
    (hpure : ∀ (j : Fin m) (n : ℕ),
      absVal ((MvPowerSeries.coeff (Finsupp.single j n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
        ρ j ^ n ≤ B)
    {e : Fin m →₀ ℕ} (ha : 1 ≤ e a) (he : e ≠ Finsupp.single a (e a)) :
    absVal ((MvPowerSeries.coeff e (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
      e.prod (fun i n => ρ i ^ n) < B := by
  classical
  -- an axis `j ≠ a` with `e_j ≥ 1`
  obtain ⟨j, hja, hj⟩ : ∃ j, j ≠ a ∧ e j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    refine he (Finsupp.ext fun i => ?_)
    by_cases hi : i = a
    · subst hi
      simp
    · simp [Ne.symm hi, hcon i hi]
  set r : Fin m →₀ ℕ := (e.erase j).erase a with hr
  have hsplit : e = (Finsupp.single a (e a) + r) + Finsupp.single j (e j) := by
    ext i
    simp only [hr, Finsupp.add_apply, Finsupp.erase_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp [hja, Ne.symm hja]
    · by_cases hia : i = a
      · subst hia
        simp [Ne.symm hij]
      · simp [hij, hia, Ne.symm hij, Ne.symm hia]
  have hdisj1 :
      Disjoint (Finsupp.single a (e a) + r).support (Finsupp.single j (e j)).support := by
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    rw [Finsupp.mem_support_iff] at hi hi'
    have hij : i = j := by
      by_contra hne
      simp [Ne.symm hne] at hi'
    subst hij
    simp [hr, hja] at hi
  have hdisj2 : Disjoint (Finsupp.single a (e a)).support r.support := by
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    rw [Finsupp.mem_support_iff] at hi hi'
    have hia : i = a := by
      by_contra hne
      simp [Ne.symm hne] at hi
    subst hia
    simp [hr] at hi'
  set g : L := MvPowerSeries.coeff (Finsupp.single j (e j)) (Θ.toAlgHom h) with hg
  set u : L := MvPowerSeries.coeff r (Θ.toAlgHom g) with hu
  have hcoeff : MvPowerSeries.coeff e (Θ.toAlgHom h) =
      MvPowerSeries.coeff (Finsupp.single a (e a)) (Θ.toAlgHom u) := by
    conv_lhs => rw [hsplit]
    rw [hcomp h _ _ hdisj1, ← hg, hcomp g _ _ hdisj2]
  have hw : e.prod (fun i n => ρ i ^ n) =
      ρ a ^ e a * (r.prod (fun i n => ρ i ^ n) * ρ j ^ e j) := by
    conv_lhs => rw [hsplit]
    rw [prod_pow_add, prod_pow_add, prod_pow_single, prod_pow_single, mul_assoc]
  rw [hcoeff, hw, ← mul_assoc]
  set X : ℝ≥0 := r.prod (fun i n => ρ i ^ n) * ρ j ^ e j with hX
  by_cases hu0 : u = 0
  · rw [hu0, absVal_coeff_zero, zero_mul, zero_mul]
    exact hB
  by_cases hX0 : X = 0
  · rw [hX0, mul_zero]
    exact hB
  calc absVal ((MvPowerSeries.coeff (Finsupp.single a (e a)) (Θ.toAlgHom u) : L) :
          HahnSeries ℝ κ) * ρ a ^ e a * X
      < absVal (u : HahnSeries ℝ κ) * X :=
        mul_lt_mul_of_pos_right (hstrict u hu0 (e a) ha) (pos_iff_ne_zero.2 hX0)
    _ = absVal (u : HahnSeries ℝ κ) * r.prod (fun i n => ρ i ^ n) * ρ j ^ e j := by
        rw [hX, mul_assoc]
    _ ≤ absVal (g : HahnSeries ℝ κ) * ρ j ^ e j :=
        mul_le_mul_of_nonneg_right (hNNI g (Set.mem_univ g) r) (by positivity)
    _ ≤ B := hpure j (e j)

/-- **Lemma B, the pure terms of unit degree.** Suppose that axis `a` is strict at `ρ`, that
`D_{ε_a} D_{(n-1)ε_a} = n D_{nε_a}` for `n ≥ 1`, as for the Taylor cover, and that the pure terms
of `Θ(h)` along `a` are at most `B > 0`. Then `D_{nε_a}(h) ρ_a^n < B` for every `n ≥ 1` that is
a unit of `κ`. -/
theorem coeff_single_lt_of_strictAxis {ρ : Fin m → ℝ≥0} {a : Fin m}
    (hstrict : ∀ f : L, f ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f) : L) : HahnSeries ℝ κ) *
        ρ a ^ n < absVal (f : HahnSeries ℝ κ))
    (hiter : ∀ (f : L) (n : ℕ), 1 ≤ n →
      MvPowerSeries.coeff (Finsupp.single a 1)
          (Θ.toAlgHom (MvPowerSeries.coeff (Finsupp.single a (n - 1)) (Θ.toAlgHom f))) =
        n • MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom f))
    {h : L} {B : ℝ≥0} (hB : 0 < B)
    (hpure : ∀ n : ℕ,
      absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
        ρ a ^ n ≤ B)
    {n : ℕ} (hn : 1 ≤ n) (hnκ : (n : κ) ≠ 0) :
    absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) : HahnSeries ℝ κ) *
      ρ a ^ n < B := by
  set u : L := MvPowerSeries.coeff (Finsupp.single a (n - 1)) (Θ.toAlgHom h) with hu
  have habs : absVal ((MvPowerSeries.coeff (Finsupp.single a n) (Θ.toAlgHom h) : L) :
      HahnSeries ℝ κ) =
      absVal ((MvPowerSeries.coeff (Finsupp.single a 1) (Θ.toAlgHom u) : L) :
        HahnSeries ℝ κ) := by
    rw [hu, hiter h n hn, nsmul_eq_mul]
    push_cast
    rw [map_mul, ← map_natCast (HahnSeries.C (Γ := ℝ) (R := κ)) n, absVal_C hnκ, one_mul]
  have hpow : ρ a ^ n = ρ a ^ 1 * ρ a ^ (n - 1) := by
    rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [habs, hpow, ← mul_assoc]
  by_cases hu0 : u = 0
  · rw [hu0, absVal_coeff_zero, zero_mul, zero_mul]
    exact hB
  by_cases hρ : ρ a ^ (n - 1) = 0
  · rw [hρ, mul_zero]
    exact hB
  calc absVal ((MvPowerSeries.coeff (Finsupp.single a 1) (Θ.toAlgHom u) : L) :
          HahnSeries ℝ κ) * ρ a ^ 1 * ρ a ^ (n - 1)
      < absVal (u : HahnSeries ℝ κ) * ρ a ^ (n - 1) :=
        mul_lt_mul_of_pos_right (hstrict u hu0 1 le_rfl) (pos_iff_ne_zero.2 hρ)
    _ ≤ B := hpure (n - 1)

end FormalAction

end Singularity.Charts
