/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CoordinateBall

/-!
# Products of pushes along a ball

The push of a base `π : R → Ω` along a ball `q` at a tuple `X` (item PC.9 of #1432) sums the terms `π(h^|e| coeff_e q(f)) (X / π h)^e`. This file shows that these sums are multiplicative in `f`, and extends them to the fractions `c` of `L` with `h^(|e|+n) coeff_e q(c) ∈ R` for all `e`: the push of `c` is then the sum of the terms `π(h^(|e|+n) coeff_e q(c)) / π(h)^n · (X / π h)^e`. The coefficients of a ball are such fractions, and the push of a push (`Charts.IsCoordinateBall.push_push`) evaluates the push at them.

The product of two sums is the sum of the family of products (`HahnSeries.SummableFamily.hsum_mul`), and summing that family along the antidiagonals gives the terms of the product, since `q` is multiplicative (`Charts.hsum_eq_of_antidiagonal`). The terms are small when `|π| ≤ 1` on `R` and `|X_i| ≤ m < |π h|`.

## Main definitions and results

* `Charts.IsBallFraction`: `h^n` clears the denominators of `c` along `q`.
* `Charts.fracPushTerm`: the terms of the push of a fraction; they are small (`Charts.isSmall_fracPushTerm`) and do not depend on the power of `h` chosen (`Charts.fracPushTerm_add`).
* `Charts.hsum_fracPushTerm_mul`, `Charts.hsum_ballPushTerm_mul`: the sums are multiplicative.
* `Charts.IsBallPushOf.map_pow_mul`: if `Q` is the push of `π` and `h^n c ∈ R`, then `Q(h^n c) = Q(h)^n` times the push of the fraction `c`.
-/

open NNReal MvPowerSeries

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ} {R : Subalgebra k (HahnSeries ℝ κ)}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L} {h : R}

variable (R q h) in
/-- `h^n` clears the denominators of `c` along `q`: `h^(|e|+n) coeff_e q(c) ∈ R` for every `e`. -/
def IsBallFraction (c : L) (n : ℕ) : Prop :=
  ∀ e : Fin d →₀ ℕ,
    (h : HahnSeries ℝ κ) ^ (e.degree + n) * ((coeff e (q c) : L) : HahnSeries ℝ κ) ∈ R

theorem IsBallDenominator.isBallFraction {hRL : R ≤ L.toSubalgebra}
    (hh : IsBallDenominator R hRL q h) (f : R) : IsBallFraction R q h ⟨f, hRL f.2⟩ 0 :=
  fun e => by rw [add_zero]; exact hh f e

theorem IsBallFraction.mul {c c' : L} {n n' : ℕ} (hc : IsBallFraction R q h c n)
    (hc' : IsBallFraction R q h c' n') : IsBallFraction R q h (c * c') (n + n') := by
  intro e
  rw [map_mul, coeff_mul, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : (h : HahnSeries ℝ κ) ^ (e.degree + (n + n')) * ((coeff p.1 (q c) * coeff p.2 (q c') : L) :
      HahnSeries ℝ κ) = ((h : HahnSeries ℝ κ) ^ (p.1.degree + n) * ((coeff p.1 (q c) : L) :
      HahnSeries ℝ κ)) * ((h : HahnSeries ℝ κ) ^ (p.2.degree + n') * ((coeff p.2 (q c') : L) :
      HahnSeries ℝ κ)) := by
    rw [MulMemClass.coe_mul, ← hp, map_add Finsupp.degree p.1 p.2]
    ring
  rw [this]
  exact Subalgebra.mul_mem _ (hc p.1) (hc' p.2)

theorem IsBallFraction.add_right {c : L} {n : ℕ} (hc : IsBallFraction R q h c n) (j : ℕ) :
    IsBallFraction R q h c (n + j) := fun e => by
  rw [← add_assoc, pow_add, mul_right_comm]
  exact Subalgebra.mul_mem _ (hc e) (Subalgebra.pow_mem _ h.2 j)

variable (π : R →ₐ[k] HahnSeries ℝ κ) (X : Fin d → HahnSeries ℝ κ)

/-- The terms `π(h^(|e|+n) coeff_e q(c)) / π(h)^n · (X / π h)^e` of the push of a fraction `c`. -/
noncomputable def fracPushTerm {c : L} {n : ℕ} (hc : IsBallFraction R q h c n)
    (e : Fin d →₀ ℕ) : HahnSeries ℝ κ :=
  π ⟨_, hc e⟩ / π h ^ n * e.prod fun i j => (X i / π h) ^ j

variable {π X}

theorem fracPushTerm_congr {c c' : L} {n n' : ℕ} (hc : IsBallFraction R q h c n)
    (hc' : IsBallFraction R q h c' n') (hcc : c = c') (hn : n = n') :
    fracPushTerm π X hc = fracPushTerm π X hc' := by
  subst hcc hn
  rfl

/-- The terms of the push of a fraction do not depend on the power of `h` chosen. -/
theorem fracPushTerm_add (hπh : π h ≠ 0) {c : L} {n : ℕ} (hc : IsBallFraction R q h c n) (j : ℕ) :
    fracPushTerm π X (hc.add_right j) = fracPushTerm π X hc := by
  funext e
  have key : (⟨_, hc.add_right j e⟩ : R) = h ^ j * ⟨_, hc e⟩ :=
    Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rw [← add_assoc, pow_add]
      ring)
  simp only [fracPushTerm]
  rw [key, map_mul, map_pow, pow_add (π h) n j]
  field_simp

/-- The terms of the push of `f ∈ R` are the terms of the push of the fraction `f` with `n = 0`. -/
theorem ballPushTerm_eq_fracPushTerm {hRL : R ≤ L.toSubalgebra}
    (hh : IsBallDenominator R hRL q h) (f : R) :
    ballPushTerm hh π X f = fracPushTerm π X (hh.isBallFraction f) := by
  funext e
  simp only [ballPushTerm, fracPushTerm, pow_zero, div_one, add_zero]

theorem absVal_fracPushTerm_le (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0}
    (hX : ∀ i, absVal (X i) ≤ m) {c : L} {n : ℕ} (hc : IsBallFraction R q h c n)
    (e : Fin d →₀ ℕ) :
    absVal (fracPushTerm π X hc e) ≤ (absVal (π h))⁻¹ ^ n * (m / absVal (π h)) ^ e.degree := by
  rw [fracPushTerm, map_mul, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow, Finsupp.prod,
    map_prod]
  conv_rhs => rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul' (mul_le_of_le_one_left' (hπ _)) (Finset.prod_le_prod fun i _ => ?_)
  rw [map_pow, map_div₀]
  exact pow_le_pow_left' (div_le_div_of_nonneg_right (hX i) zero_le) _

theorem isSmall_fracPushTerm (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0} (hm : m < absVal (π h))
    (hX : ∀ i, absVal (X i) ≤ m) {c : L} {n : ℕ} (hc : IsBallFraction R q h c n) :
    IsSmall (fracPushTerm π X hc) :=
  isSmall_of_le_mul_pow ((div_lt_one (zero_le.trans_lt hm)).2 hm)
    (absVal_fracPushTerm_le hπ hX hc)

theorem isSmall_ballPushTerm {hRL : R ≤ L.toSubalgebra} {hh : IsBallDenominator R hRL q h}
    (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0} (hm : m < absVal (π h))
    (hX : ∀ i, absVal (X i) ≤ m) (f : R) : IsSmall (ballPushTerm hh π X f) := by
  rw [ballPushTerm_eq_fracPushTerm]
  exact isSmall_fracPushTerm hπ hm hX _

/-- The terms of the push of a product are the sums of the products of terms along the antidiagonals. -/
theorem fracPushTerm_mul {c c' : L} {n n' : ℕ} (hc : IsBallFraction R q h c n)
    (hc' : IsBallFraction R q h c' n') (e : Fin d →₀ ℕ) :
    fracPushTerm π X (hc.mul hc') e =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, fracPushTerm π X hc p.1 * fracPushTerm π X hc' p.2 := by
  have key : (⟨_, (hc.mul hc') e⟩ : R) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (⟨_, hc p.1⟩ : R) * ⟨_, hc' p.2⟩ := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    rw [map_mul, coeff_mul, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [MulMemClass.coe_mul, ← hp, map_add Finsupp.degree p.1 p.2]
    ring
  simp only [fracPushTerm]
  rw [key, map_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [map_mul, ← hp, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    pow_add (π h) n n']
  ring

/-- **The push is multiplicative** on fractions. -/
theorem hsum_fracPushTerm_mul (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0} (hm : m < absVal (π h))
    (hX : ∀ i, absVal (X i) ≤ m) {c c' : L} {n n' : ℕ} (hc : IsBallFraction R q h c n)
    (hc' : IsBallFraction R q h c' n') :
    (isSmall_fracPushTerm hπ hm hX (hc.mul hc')).family.hsum =
      (isSmall_fracPushTerm hπ hm hX hc).family.hsum *
        (isSmall_fracPushTerm hπ hm hX hc').family.hsum := by
  rw [← HahnSeries.SummableFamily.hsum_mul]
  refine hsum_eq_of_antidiagonal _ _ fun e => ?_
  rw [IsSmall.family_apply, fracPushTerm_mul]
  rfl

/-- **The push is multiplicative** on `R`: the sum of the terms of the push of `f g` is the product of the sums. -/
theorem hsum_ballPushTerm_mul {hRL : R ≤ L.toSubalgebra} {hh : IsBallDenominator R hRL q h}
    (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0} (hm : m < absVal (π h))
    (hX : ∀ i, absVal (X i) ≤ m) (f g : R) :
    (isSmall_ballPushTerm (hh := hh) hπ hm hX (f * g)).family.hsum =
      (isSmall_ballPushTerm (hh := hh) hπ hm hX f).family.hsum *
        (isSmall_ballPushTerm (hh := hh) hπ hm hX g).family.hsum := by
  have e : ∀ f : R, (isSmall_ballPushTerm (hh := hh) hπ hm hX f).family.hsum =
      (isSmall_fracPushTerm hπ hm hX (hh.isBallFraction f)).family.hsum := fun f =>
    (isSmall_fracPushTerm hπ hm hX _).hsum_congr fun e => by
      rw [IsSmall.family_apply, ballPushTerm_eq_fracPushTerm]
  rw [e, e, e, ← hsum_fracPushTerm_mul]
  exact (isSmall_fracPushTerm hπ hm hX _).hsum_congr fun e => by
    rw [IsSmall.family_apply]

/-- **The push of a fraction.** If `Q` is the push of `π` and `h^n c ∈ R`, then `Q(h^n c)` is `Q(h)^n` times the sum of the terms of the push of the fraction `c`. -/
theorem IsBallPushOf.map_pow_mul {hRL : R ≤ L.toSubalgebra} {hh : IsBallDenominator R hRL q h}
    {Q : R →ₐ[k] HahnSeries ℝ κ} (hQ : IsBallPushOf hh π X Q) (hπ : ∀ f, absVal (π f) ≤ 1)
    {m : ℝ≥0} (hm : m < absVal (π h)) (hX : ∀ i, absVal (X i) ≤ m) {c : L} {n : ℕ}
    (hc : IsBallFraction R q h c n) (hR : (h : HahnSeries ℝ κ) ^ n * (c : HahnSeries ℝ κ) ∈ R) :
    Q ⟨_, hR⟩ = Q h ^ n * (isSmall_fracPushTerm hπ hm hX hc).family.hsum := by
  have hπh : π h ≠ 0 := absVal.ne_zero_iff.1 (zero_le.trans_lt hm).ne'
  have hQ' := (isBallPushOf_iff_of_isSmall (isSmall_ballPushTerm (hh := hh) hπ hm hX)).1 hQ
  have hs : ∀ f : R, Q f = (isSmall_fracPushTerm hπ hm hX (hh.isBallFraction f)).family.hsum :=
    fun f => by
      rw [← hQ' f]
      exact (isSmall_fracPushTerm hπ hm hX (hh.isBallFraction f)).hsum_congr fun e => by
        rw [IsSmall.family_apply, ballPushTerm_eq_fracPushTerm]
  have hcR : (⟨_, hRL hR⟩ : L) = ⟨_, hRL (h ^ n).2⟩ * c :=
    Subtype.ext (by simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow])
  rw [hs, ← map_pow, hs, ← hsum_fracPushTerm_mul]
  refine (isSmall_fracPushTerm hπ hm hX _).hsum_congr ?_
  intro e
  rw [IsSmall.family_apply, ← fracPushTerm_add hπh (hh.isBallFraction _) n]
  exact congrFun (fracPushTerm_congr _ _ hcR rfl) e

end Singularity.Charts
