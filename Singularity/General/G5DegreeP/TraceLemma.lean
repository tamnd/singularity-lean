/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The trace lemma for flag adapted fields of type (4)

This file proves the trace lemma of note 48 (Lemmas 2.1 (a), (c) and 2.2, Corollary 2.3). The referee report 48a confirms these results. Lemmas 2.1 and 2.2 need neither saturation nor `p`-closedness, and the file uses neither.

The setting is formal. The ring `k[[z₁, z₂, z₃, z₄]]` is `MvPowerSeries (Fin 4) k`, and the parameter `z_i` of the note is `X (i - 1)` here (the index starts at `0`). A derivation `D` is given by its values `F i = D(z_{i+1})`. The field is flag adapted of type (4) (note 48, Section 1.3) if `F i = ∑_{j ≥ i} a i j * X j` with `a i (i + 1)` a unit and `a i i (0) = 0` (`IsFlagAdapted`). Then `ψ_i (u₁) = a i i (u₁, 0, 0, 0)` (`flagPsi`), `K = min_i ord ψ_i` (`flagOrder`) and `c_i = [u₁ ^ K] ψ_i` (`flagCoeff`). The trace of the Jacobian matrix `(∂ D(z_i) / ∂ z_j)` is `jacobianTrace F = ∑ i, ∂ F i / ∂ z_{i+1}`.

A curve germ `C` through the point with `O_C ≅ k[[s]]` is a surjective `k`-algebra map `φ : k[[z]] → k[[s]]`, and `C ⊆ Sing D` is `φ (F i) = 0` for all `i`. Then `φ (X i)` is `z_{i+1}|_C`. The note puts `s = z₁|_C`. Here `φ (X 0)` takes the place of `s`, so no change of parameter of `C` is necessary. Only Lemma 2.1 (a), `ord_C z₁ = 1`, uses that `φ` is surjective.

The exceptional patterns of note 37, Theorem 4.2 (b), are stated with the congruences `K ≡ -1/2` and `K ≡ -1/3` multiplied out (`IsExceptionalPattern`). This is the same condition for `p ≥ 5`, the case of that theorem.

* Target: G5.2 (sub-target of G5).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 5 (The degree p step).
* Status: proved, except Lemma 2.1 (b) and the last sentence of Corollary 2.3 (see below). The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 48, Section 1.3, Lemmas 2.1 and 2.2, Corollary 2.3 and Section 3; referee report 48a; note 37, Theorem 4.2; tracking issue #1236.

## Main definitions

* `IsFlagAdapted F a`: the field with components `F` is flag adapted of type (4) with the coefficients `a`, at a nilpotent point.
* `flagPsi`, `flagOrder`, `flagCoeff`: `ψ_i`, `K` and `c_i` of note 48, Section 1.3.
* `traceLeading a`: `(K + 1) c₁ + c₂ + c₃ + c₄`.
* `jacobianTrace F`: the trace of the Jacobian matrix of the field.
* `IsExceptionalPattern K c`: the patterns (i), (ii), (iii) of note 37, Theorem 4.2 (b).

## Main results

* `order_map_X_chain`, `order_map_X_zero_eq_one`, `flagOrder_add_one_le_order_map_X_one`: Lemma 2.1 (a). Along `C`, `o₁ < o₂ < o₃ < o₄`, `o₁ = 1` and `o₂ ≥ K + 1`, with `o_i = ord_C z_i`.
* `X_pow_dvd_map_jacobianTrace_sub`, `coeff_map_jacobianTrace`, `map_jacobianTrace_eq_zero_of_flagOrder_eq_top`: Lemma 2.1 (c). For `K < ∞`, `tr J|_C = ((K + 1) c₁ + c₂ + c₃ + c₄) s ^ K + O(s ^ (K + 1))` with `s = z₁|_C`. For `K = ∞`, `tr J|_C = 0`.
* `sum_eq_zero_of_isExceptionalPattern`, `traceLeading_eq_zero_of_isExceptionalPattern`: Lemma 2.2.
* `flagOrder_le_order_map_jacobianTrace`, `not_isExceptionalPattern_of_flagOrder_eq`: Corollary 2.3 without its last sentence. `K ≤ ord_C tr`, and a flag with `K = ord_C tr < ∞` is not exceptional.
* `not_isExceptionalPattern_one`: `K = 1` is not exceptional if `2 ≠ 0` and `3 ≠ 0` in `k`.
* `classB_flagOrder`, `classB_flagCoeff`, `classB_traceLeading`, `classB_not_isExceptionalPattern`: the worked example of note 48, Section 3 (the class `(2, 1, 4, 0, 2)` over `𝔽₅`). The flag has `K = 1`, `c = (2, 2, 2, 0)` and `2 c₁ + c₂ + c₃ + c₄ = 3 ≠ 0`. `classB_Y_flag` checks that the field `Y` of the note, written in the flag `u = (x, V, x - w + V, Q)`, has the coefficients `classB_a`.

## Open parts

* Lemma 2.1 (b): the trace along `C` does not depend on the parameters. Here the trace is the trace in the parameters of the flag. So "every flag has `K ≤ t`" in Corollary 2.3 is proved for `t` computed in the parameters of that flag.
* The last sentence of Corollary 2.3: for a saturated `p`-closed field with `p ≥ 5`, note 37, Theorem 4.2 (b) ends the point. Note 37, Theorem 4.2 is not formalized.

## References

* Note 48, Sections 1.3, 2 and 3; referee report 48a; note 37, Theorem 4.2.
-/

namespace Singularity.General.G5DegreeP

open MvPowerSeries

variable {k : Type*} [Field k]

/-! ### Power series with given coefficients on the `z₁` axis -/

/-- The power series with the coefficient function `c`. -/
private def mvOfCoeff (c : (Fin 4 →₀ ℕ) → k) : MvPowerSeries (Fin 4) k := c

private theorem coeff_mvOfCoeff (c : (Fin 4 →₀ ℕ) → k) (d : Fin 4 →₀ ℕ) :
    coeff d (mvOfCoeff c) = c d := rfl

/-- If the coefficients of `g` at `z₁ ^ m` are zero for `m < n`, then `g = z₁ ^ n r + z₂ b₂ + z₃ b₃ + z₄ b₄`. -/
theorem exists_eq_axis_decomp (g : MvPowerSeries (Fin 4) k) (n : ℕ)
    (hg : ∀ m < n, coeff (Finsupp.single 0 m) g = 0) :
    ∃ r b₁ b₂ b₃ : MvPowerSeries (Fin 4) k,
      g = X 0 ^ n * r + X 1 * b₁ + X 2 * b₂ + X 3 * b₃ := by
  set g₀ := mvOfCoeff fun d => if d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 then coeff d g else 0 with hg₀
  set g₁ := mvOfCoeff fun d => if d 1 ≠ 0 then coeff d g else 0 with hg₁
  set g₂ := mvOfCoeff fun d => if d 1 = 0 ∧ d 2 ≠ 0 then coeff d g else 0 with hg₂
  set g₃ := mvOfCoeff fun d => if d 1 = 0 ∧ d 2 = 0 ∧ d 3 ≠ 0 then coeff d g else 0 with hg₃
  have h₀ : X 0 ^ n ∣ g₀ := by
    refine X_pow_dvd_iff.mpr fun d hd => ?_
    rw [hg₀, coeff_mvOfCoeff]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      have hd' : d = Finsupp.single 0 (d 0) := by
        ext i
        fin_cases i <;> simp [h1, h2, h3]
      rw [hd']
      exact hg _ hd
    · rfl
  have h₁ : X 1 ∣ g₁ := X_dvd_iff.mpr fun d hd => by simp [hg₁, coeff_mvOfCoeff, hd]
  have h₂ : X 2 ∣ g₂ := X_dvd_iff.mpr fun d hd => by simp [hg₂, coeff_mvOfCoeff, hd]
  have h₃ : X 3 ∣ g₃ := X_dvd_iff.mpr fun d hd => by simp [hg₃, coeff_mvOfCoeff, hd]
  obtain ⟨r, hr⟩ := h₀
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₂, hb₂⟩ := h₂
  obtain ⟨b₃, hb₃⟩ := h₃
  refine ⟨r, b₁, b₂, b₃, ?_⟩
  rw [← hr, ← hb₁, ← hb₂, ← hb₃]
  ext d
  simp only [map_add, hg₀, hg₁, hg₂, hg₃, coeff_mvOfCoeff]
  by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0 <;> by_cases h3 : d 3 = 0 <;> simp [h1, h2, h3]

/-- `g` lies in the ideal `(z₁ ^ (n + 1), z₂, z₃, z₄)`, written with explicit cofactors. -/
def InAxisIdeal (n : ℕ) (g : MvPowerSeries (Fin 4) k) : Prop :=
  ∃ r b₁ b₂ b₃ : MvPowerSeries (Fin 4) k,
    g = X 0 ^ (n + 1) * r + X 1 * b₁ + X 2 * b₂ + X 3 * b₃

theorem InAxisIdeal.add {n : ℕ} {f g : MvPowerSeries (Fin 4) k} (hf : InAxisIdeal n f)
    (hg : InAxisIdeal n g) : InAxisIdeal n (f + g) := by
  obtain ⟨r, b₁, b₂, b₃, rfl⟩ := hf
  obtain ⟨r', b₁', b₂', b₃', rfl⟩ := hg
  exact ⟨r + r', b₁ + b₁', b₂ + b₂', b₃ + b₃', by ring⟩

/-- The part of `g` without its term in `z₁ ^ n` lies in `(z₁ ^ (n + 1), z₂, z₃, z₄)`, if the coefficients of `g` at `z₁ ^ m` are zero for `m < n`. -/
theorem inAxisIdeal_sub_leading (g : MvPowerSeries (Fin 4) k) (n : ℕ)
    (hg : ∀ m < n, coeff (Finsupp.single 0 m) g = 0) :
    InAxisIdeal n (g - coeff (Finsupp.single 0 n) g • X 0 ^ n) := by
  refine exists_eq_axis_decomp _ (n + 1) fun m hm => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
  · simp [coeff_X_pow, hg m hm, (Finsupp.single_injective _).eq_iff, hm.ne]
  · simp [coeff_X_pow]

private theorem X_mul_pderiv_X_pow (n : ℕ) :
    (X 0 : MvPowerSeries (Fin 4) k) * pderiv 0 (X 0 ^ n) =
      (n : MvPowerSeries (Fin 4) k) * X 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination X 0 * ih

private theorem pderiv_X_one_zero : pderiv 0 (X 1 : MvPowerSeries (Fin 4) k) = 0 :=
  pderiv_X_of_ne (by decide)

private theorem pderiv_X_two_zero : pderiv 0 (X 2 : MvPowerSeries (Fin 4) k) = 0 :=
  pderiv_X_of_ne (by decide)

private theorem pderiv_X_three_zero : pderiv 0 (X 3 : MvPowerSeries (Fin 4) k) = 0 :=
  pderiv_X_of_ne (by decide)

/-- `z₁ ∂₁` keeps the leading form: `z₁ ∂₁ g - n g_n z₁ ^ n ∈ (z₁ ^ (n + 1), z₂, z₃, z₄)` with `g_n` the coefficient of `g` at `z₁ ^ n`. -/
theorem inAxisIdeal_X_mul_pderiv_sub (g : MvPowerSeries (Fin 4) k) (n : ℕ)
    (hg : ∀ m < n, coeff (Finsupp.single 0 m) g = 0) :
    InAxisIdeal n (X 0 * pderiv 0 g - ((n : k) * coeff (Finsupp.single 0 n) g) • X 0 ^ n) := by
  set c := coeff (Finsupp.single 0 n) g
  obtain ⟨r, b₁, b₂, b₃, h⟩ := inAxisIdeal_sub_leading g n hg
  have hg' : g = c • X 0 ^ n + (X 0 ^ (n + 1) * r + X 1 * b₁ + X 2 * b₂ + X 3 * b₃) :=
    (sub_eq_iff_eq_add'.mp h)
  have hp := X_mul_pderiv_X_pow (k := k) n
  have hp' := X_mul_pderiv_X_pow (k := k) (n + 1)
  push_cast at hp'
  refine ⟨X 0 * pderiv 0 r + ((n : MvPowerSeries (Fin 4) k) + 1) * r, X 0 * pderiv 0 b₁,
    X 0 * pderiv 0 b₂, X 0 * pderiv 0 b₃, ?_⟩
  rw [hg']
  simp only [smul_eq_C_mul, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_one_zero,
    pderiv_X_two_zero, pderiv_X_three_zero, mul_zero, add_zero, map_mul, map_natCast]
  linear_combination C c * hp + r * hp'

/-! ### Flag adapted fields of type (4) -/

/-- The field `D` with `D(z_{i+1}) = F i` is flag adapted of type (4) with the coefficients `a` at a nilpotent point (note 48, Section 1.3; note 37, Definition 2.1): `D(z_i) = ∑_{k ≥ i} a_{ik} z_k`, `a_{i,i+1}(0) ≠ 0` and `a_{ii}(0) = 0`. The index starts at `0`. -/
structure IsFlagAdapted (F : Fin 4 → MvPowerSeries (Fin 4) k)
    (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) : Prop where
  eq_zero : F 0 = a 0 0 * X 0 + a 0 1 * X 1 + a 0 2 * X 2 + a 0 3 * X 3
  eq_one : F 1 = a 1 1 * X 1 + a 1 2 * X 2 + a 1 3 * X 3
  eq_two : F 2 = a 2 2 * X 2 + a 2 3 * X 3
  eq_three : F 3 = a 3 3 * X 3
  unit_zero_one : constantCoeff (a 0 1) ≠ 0
  unit_one_two : constantCoeff (a 1 2) ≠ 0
  unit_two_three : constantCoeff (a 2 3) ≠ 0
  nilpotent : ∀ i, constantCoeff (a i i) = 0

/-- The restriction `f(u₁, 0, 0, 0)` of `f` to the `z₁` axis. -/
noncomputable def restrictAxis (f : MvPowerSeries (Fin 4) k) : PowerSeries k :=
  PowerSeries.mk fun n => coeff (Finsupp.single 0 n) f

/-- `ψ_i (u₁) = a_{ii}(u₁, 0, 0, 0)` (note 48, Section 1.3). -/
noncomputable def flagPsi (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) (i : Fin 4) :
    PowerSeries k :=
  restrictAxis (a i i)

/-- `K = min_i ord ψ_i`, in `ℕ∞` (note 48, Section 1.3). -/
noncomputable def flagOrder (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) : ℕ∞ :=
  ⨅ i, (flagPsi a i).order

/-- `c_i = [u₁ ^ K] ψ_i` (note 48, Section 1.3). For `K = ∞` the value is not used. -/
noncomputable def flagCoeff (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) (i : Fin 4) : k :=
  PowerSeries.coeff (flagOrder a).toNat (flagPsi a i)

/-- The leading coefficient `(K + 1) c₁ + c₂ + c₃ + c₄` of note 48, Lemma 2.1 (c). -/
noncomputable def traceLeading (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) : k :=
  ((flagOrder a).toNat + 1 : k) * flagCoeff a 0 + flagCoeff a 1 + flagCoeff a 2 + flagCoeff a 3

/-- The same expression for the coefficients of `u₁ ^ n`, for any `n`. -/
private noncomputable def traceLeadingAt (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k)
    (n : ℕ) : k :=
  ((n : k) + 1) * PowerSeries.coeff n (flagPsi a 0) + PowerSeries.coeff n (flagPsi a 1) +
    PowerSeries.coeff n (flagPsi a 2) + PowerSeries.coeff n (flagPsi a 3)

/-- The trace `∑ i, ∂ D(z_i) / ∂ z_i` of the Jacobian matrix of the field with `D(z_{i+1}) = F i`. -/
noncomputable def jacobianTrace (F : Fin 4 → MvPowerSeries (Fin 4) k) : MvPowerSeries (Fin 4) k :=
  ∑ i, pderiv i (F i)

theorem flagOrder_le (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) (i : Fin 4) :
    flagOrder a ≤ (flagPsi a i).order :=
  iInf_le _ i

theorem coeff_flagPsi (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) (i : Fin 4) (n : ℕ) :
    PowerSeries.coeff n (flagPsi a i) = coeff (Finsupp.single 0 n) (a i i) := by
  rw [flagPsi, restrictAxis, PowerSeries.coeff_mk]

/-- At a nilpotent point `K ≥ 1` (note 48, Section 1.3). -/
theorem one_le_flagOrder {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagAdapted F a) : 1 ≤ flagOrder a :=
  le_iInf fun i => PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_flagPsi, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply]
    exact hF.nilpotent i)

/-- `∂ D(z_i) / ∂ z_i = a_{ii} + ∑_{k ≥ i} z_k ∂_i a_{ik}`, summed over `i` (note 48, proof of Lemma 2.1 (c)). -/
theorem jacobianTrace_eq {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagAdapted F a) :
    jacobianTrace F = a 0 0 + a 1 1 + a 2 2 + a 3 3 + X 0 * pderiv 0 (a 0 0) +
      X 1 * (pderiv 0 (a 0 1) + pderiv 1 (a 1 1)) +
      X 2 * (pderiv 0 (a 0 2) + pderiv 1 (a 1 2) + pderiv 2 (a 2 2)) +
      X 3 * (pderiv 0 (a 0 3) + pderiv 1 (a 1 3) + pderiv 2 (a 2 3) + pderiv 3 (a 3 3)) := by
  have h21 : pderiv 1 (X 2 : MvPowerSeries (Fin 4) k) = 0 := pderiv_X_of_ne (by decide)
  have h31 : pderiv 1 (X 3 : MvPowerSeries (Fin 4) k) = 0 := pderiv_X_of_ne (by decide)
  have h32 : pderiv 2 (X 3 : MvPowerSeries (Fin 4) k) = 0 := pderiv_X_of_ne (by decide)
  simp only [jacobianTrace, Fin.sum_univ_four, hF.eq_zero, hF.eq_one, hF.eq_two, hF.eq_three,
    map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self, pderiv_X_one_zero,
    pderiv_X_two_zero, pderiv_X_three_zero, h21, h31, h32, mul_zero, mul_one]
  ring

/-- The trace minus its leading term lies in `(z₁ ^ (n + 1), z₂, z₃, z₄)` if `n ≤ ord ψ_i` for all `i`. -/
private theorem inAxisIdeal_jacobianTrace_sub {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagAdapted F a) (n : ℕ)
    (hn : (n : ℕ∞) ≤ flagOrder a) :
    InAxisIdeal n (jacobianTrace F - traceLeadingAt a n • X 0 ^ n) := by
  have hc : ∀ i, ∀ m < n, coeff (Finsupp.single 0 m) (a i i) = 0 := fun i m hm => by
    rw [← coeff_flagPsi]
    exact PowerSeries.coeff_of_lt_order m
      ((Nat.cast_lt.mpr hm).trans_le (hn.trans (flagOrder_le a i)))
  have key : jacobianTrace F - traceLeadingAt a n • X 0 ^ n =
      (a 0 0 - coeff (Finsupp.single 0 n) (a 0 0) • X 0 ^ n) +
      (a 1 1 - coeff (Finsupp.single 0 n) (a 1 1) • X 0 ^ n) +
      (a 2 2 - coeff (Finsupp.single 0 n) (a 2 2) • X 0 ^ n) +
      (a 3 3 - coeff (Finsupp.single 0 n) (a 3 3) • X 0 ^ n) +
      (X 0 * pderiv 0 (a 0 0) - ((n : k) * coeff (Finsupp.single 0 n) (a 0 0)) • X 0 ^ n) +
      X 1 * (pderiv 0 (a 0 1) + pderiv 1 (a 1 1)) +
      X 2 * (pderiv 0 (a 0 2) + pderiv 1 (a 1 2) + pderiv 2 (a 2 2)) +
      X 3 * (pderiv 0 (a 0 3) + pderiv 1 (a 1 3) + pderiv 2 (a 2 3) + pderiv 3 (a 3 3)) := by
    rw [jacobianTrace_eq hF]
    simp only [traceLeadingAt, coeff_flagPsi, smul_eq_C_mul, map_add, map_mul, map_natCast,
      map_one]
    ring
  rw [key]
  refine (((((((inAxisIdeal_sub_leading _ n (hc 0)).add (inAxisIdeal_sub_leading _ n (hc 1))).add
    (inAxisIdeal_sub_leading _ n (hc 2))).add (inAxisIdeal_sub_leading _ n (hc 3))).add
    (inAxisIdeal_X_mul_pderiv_sub _ n (hc 0))).add ?_).add ?_).add ?_
  · exact ⟨0, pderiv 0 (a 0 1) + pderiv 1 (a 1 1), 0, 0, by ring⟩
  · exact ⟨0, 0, pderiv 0 (a 0 2) + pderiv 1 (a 1 2) + pderiv 2 (a 2 2), 0, by ring⟩
  · exact ⟨0, 0, 0, pderiv 0 (a 0 3) + pderiv 1 (a 1 3) + pderiv 2 (a 2 3) + pderiv 3 (a 3 3),
      by ring⟩

/-! ### The curve `C` -/

/-- A `k`-algebra map `k[[z]] → k[[s]]` keeps the constant term. -/
theorem constantCoeff_algHom (φ : MvPowerSeries (Fin 4) k →ₐ[k] PowerSeries k)
    (g : MvPowerSeries (Fin 4) k) : PowerSeries.constantCoeff (φ g) = constantCoeff g := by
  by_contra h
  set μ := PowerSeries.constantCoeff (φ g)
  have hu : IsUnit (g - algebraMap k _ μ) := by
    rw [isUnit_iff_constantCoeff, map_sub, ← c_eq_algebraMap, constantCoeff_C, isUnit_iff_ne_zero,
      sub_ne_zero]
    exact Ne.symm h
  have hu' := hu.map φ
  rw [map_sub, AlgHom.commutes, PowerSeries.isUnit_iff_constantCoeff, map_sub,
    PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C, sub_self] at hu'
  exact not_isUnit_zero hu'

private theorem order_mul_of_constantCoeff_ne_zero {u f : PowerSeries k}
    (hu : PowerSeries.constantCoeff u ≠ 0) : (u * f).order = f.order := by
  have : u.order = 0 := by
    by_contra h
    exact hu (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
  rw [PowerSeries.order_mul, this, zero_add]

private theorem order_add_one_le_order_mul {v f : PowerSeries k}
    (hv : PowerSeries.constantCoeff v = 0) : f.order + 1 ≤ (v * f).order := by
  rw [PowerSeries.order_mul, add_comm]
  exact add_le_add (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hv) le_rfl

private theorem order_le_order_mul_left (u f : PowerSeries k) : f.order ≤ (u * f).order := by
  rw [PowerSeries.order_mul]
  exact le_add_self

private theorem order_le_order_mul_right (f u : PowerSeries k) : f.order ≤ (f * u).order := by
  rw [PowerSeries.order_mul]
  exact le_self_add

private theorem le_order_add₃ {m : ℕ∞} {f₁ f₂ f₃ : PowerSeries k} (h₁ : m ≤ f₁.order)
    (h₂ : m ≤ f₂.order) (h₃ : m ≤ f₃.order) : m ≤ (f₁ + f₂ + f₃).order :=
  (le_min ((le_min h₁ h₂).trans (PowerSeries.min_order_le_order_add _ _)) h₃).trans
    (PowerSeries.min_order_le_order_add _ _)

private theorem le_order_add₄ {m : ℕ∞} {f₁ f₂ f₃ f₄ : PowerSeries k} (h₁ : m ≤ f₁.order)
    (h₂ : m ≤ f₂.order) (h₃ : m ≤ f₃.order) (h₄ : m ≤ f₄.order) :
    m ≤ (f₁ + f₂ + f₃ + f₄).order :=
  (le_min (le_order_add₃ h₁ h₂ h₃) h₄).trans (PowerSeries.min_order_le_order_add _ _)

/-- If `min x y ≤ z` and `z + 1 ≤ y`, then `x ≤ z`. -/
private theorem enat_le_of_min_le {x y z : ℕ∞} (h₁ : min x y ≤ z) (h₂ : z + 1 ≤ y) : x ≤ z := by
  rcases eq_or_ne z ⊤ with rfl | hz
  · exact le_top
  rcases min_le_iff.mp h₁ with h | h
  · exact h
  · exact absurd (h.trans_lt (((ENat.lt_add_one_iff hz).mpr le_rfl).trans_le h₂)) (lt_irrefl _)

private theorem X_pow_dvd_of_le_order {f : PowerSeries k} {m : ℕ} (h : (m : ℕ∞) ≤ f.order) :
    PowerSeries.X ^ m ∣ f :=
  PowerSeries.X_pow_dvd_iff.mpr fun i hi =>
    PowerSeries.coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h)

section Curve

variable {F : Fin 4 → MvPowerSeries (Fin 4) k} {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k}
  {φ : MvPowerSeries (Fin 4) k →ₐ[k] PowerSeries k}

private theorem constantCoeff_map_X (i : Fin 4) : PowerSeries.constantCoeff (φ (X i)) = 0 := by
  rw [constantCoeff_algHom, constantCoeff_X]

private theorem X_dvd_map_X (i : Fin 4) : PowerSeries.X ∣ φ (X i) :=
  PowerSeries.X_dvd_iff.mpr (constantCoeff_map_X i)

/-- Lemma 2.1 (a), first part (note 48): along a curve `C ⊆ Sing D`, `o₁ < o₂ < o₃ < o₄` with `o_i = ord_C z_i` (and `∞ < ∞` allowed). The curve is given by `φ`, and `C ⊆ Sing D` is `hC`. -/
theorem order_map_X_chain (hF : IsFlagAdapted F a) (hC : ∀ i, φ (F i) = 0) :
    (φ (X 0)).order + 1 ≤ (φ (X 1)).order ∧ (φ (X 1)).order + 1 ≤ (φ (X 2)).order ∧
      (φ (X 2)).order + 1 ≤ (φ (X 3)).order := by
  have unit : ∀ i j, constantCoeff (a i j) ≠ 0 →
      PowerSeries.constantCoeff (φ (a i j)) ≠ 0 := fun i j h => by
    rwa [constantCoeff_algHom]
  have nil : ∀ i, PowerSeries.constantCoeff (φ (a i i)) = 0 := fun i => by
    rw [constantCoeff_algHom]
    exact hF.nilpotent i
  have e2 : φ (a 2 3) * φ (X 3) = -(φ (a 2 2) * φ (X 2)) := by
    have := hC 2
    rw [hF.eq_two, map_add, map_mul, map_mul] at this
    linear_combination this
  have e1 : φ (a 1 2) * φ (X 2) = -(φ (a 1 1) * φ (X 1) + φ (a 1 3) * φ (X 3)) := by
    have := hC 1
    rw [hF.eq_one, map_add, map_add, map_mul, map_mul, map_mul] at this
    linear_combination this
  have e0 : φ (a 0 1) * φ (X 1) =
      -(φ (a 0 0) * φ (X 0) + φ (a 0 2) * φ (X 2) + φ (a 0 3) * φ (X 3)) := by
    have := hC 0
    rw [hF.eq_zero, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul] at this
    linear_combination this
  have h23 : (φ (X 2)).order + 1 ≤ (φ (X 3)).order := by
    rw [← order_mul_of_constantCoeff_ne_zero (f := φ (X 3)) (unit 2 3 hF.unit_two_three), e2,
      PowerSeries.order_neg]
    exact order_add_one_le_order_mul (nil 2)
  have h12 : (φ (X 1)).order + 1 ≤ (φ (X 2)).order := by
    refine enat_le_of_min_le (y := (φ (X 3)).order) ?_ h23
    rw [← order_mul_of_constantCoeff_ne_zero (f := φ (X 2)) (unit 1 2 hF.unit_one_two), e1,
      PowerSeries.order_neg]
    exact (min_le_min (order_add_one_le_order_mul (nil 1)) (order_le_order_mul_left _ _)).trans
      (PowerSeries.min_order_le_order_add _ _)
  have h01 : (φ (X 0)).order + 1 ≤ (φ (X 1)).order := by
    refine enat_le_of_min_le (y := min (φ (X 2)).order (φ (X 3)).order) ?_
      (le_min h12 (h12.trans (le_self_add.trans h23)))
    rw [← order_mul_of_constantCoeff_ne_zero (f := φ (X 1)) (unit 0 1 hF.unit_zero_one), e0,
      PowerSeries.order_neg]
    refine le_order_add₃ ?_ ?_ ?_
    · exact (min_le_left _ _).trans (order_add_one_le_order_mul (nil 0))
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (order_le_order_mul_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (order_le_order_mul_left _ _)
  exact ⟨h01, h12, h23⟩

/-- If `n ≤ ord ψ₁`, then `ord_C z₂ ≥ n + 1` (note 48, proof of Lemma 2.1 (a)). -/
private theorem nat_add_one_le_order_map_X_one (hF : IsFlagAdapted F a) (hC : ∀ i, φ (F i) = 0)
    (n : ℕ) (hn : (n : ℕ∞) ≤ (flagPsi a 0).order) : (n : ℕ∞) + 1 ≤ (φ (X 1)).order := by
  obtain ⟨-, h12, h23⟩ := order_map_X_chain hF hC
  have h13 : (φ (X 1)).order ≤ (φ (X 3)).order :=
    (le_self_add.trans h12).trans (le_self_add.trans h23)
  have hc : ∀ m < n, coeff (Finsupp.single 0 m) (a 0 0) = 0 := fun m hm => by
    rw [← coeff_flagPsi]
    exact PowerSeries.coeff_of_lt_order m ((Nat.cast_lt.mpr hm).trans_le hn)
  obtain ⟨r, b₁, b₂, b₃, h⟩ := exists_eq_axis_decomp (a 0 0) n hc
  have ha : min (n : ℕ∞) (φ (X 1)).order ≤ (φ (a 0 0)).order := by
    rw [h]
    simp only [map_add, map_mul, map_pow]
    refine le_order_add₄ ?_ ?_ ?_ ?_
    · exact (min_le_left _ _).trans ((PowerSeries.le_order_pow_of_constantCoeff_eq_zero n
        (constantCoeff_map_X 0)).trans (order_le_order_mul_right _ _))
    · exact (min_le_right _ _).trans (order_le_order_mul_right _ _)
    · exact ((min_le_right _ _).trans (le_self_add.trans h12)).trans
        (order_le_order_mul_right _ _)
    · exact ((min_le_right _ _).trans h13).trans (order_le_order_mul_right _ _)
  have e0 : φ (a 0 1) * φ (X 1) =
      -(φ (a 0 0) * φ (X 0) + φ (a 0 2) * φ (X 2) + φ (a 0 3) * φ (X 3)) := by
    have := hC 0
    rw [hF.eq_zero, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul] at this
    linear_combination this
  have hu : PowerSeries.constantCoeff (φ (a 0 1)) ≠ 0 := by
    rw [constantCoeff_algHom]
    exact hF.unit_zero_one
  have hEq : (φ (X 1)).order =
      (φ (a 0 0) * φ (X 0) + φ (a 0 2) * φ (X 2) + φ (a 0 3) * φ (X 3)).order := by
    rw [← order_mul_of_constantCoeff_ne_zero (f := φ (X 1)) hu, e0, PowerSeries.order_neg]
  refine enat_le_of_min_le (y := (φ (X 1)).order + 1) (le_trans ?_ hEq.symm.le) le_rfl
  refine le_order_add₃ ?_ ?_ ?_
  · calc min ((n : ℕ∞) + 1) ((φ (X 1)).order + 1) = min (n : ℕ∞) (φ (X 1)).order + 1 :=
          min_add_add_right _ _ _
      _ ≤ (φ (a 0 0)).order + (φ (X 0)).order :=
          add_le_add ha (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
            (constantCoeff_map_X 0))
      _ = (φ (a 0 0) * φ (X 0)).order := (PowerSeries.order_mul _ _).symm
  · exact ((min_le_right _ _).trans h12).trans (order_le_order_mul_left _ _)
  · exact ((min_le_right _ _).trans (h12.trans (le_self_add.trans h23))).trans
      (order_le_order_mul_left _ _)

/-- Lemma 2.1 (a), second part (note 48): `ord_C z₂ ≥ K + 1`. In particular `C = V(z₂, z₃, z₄)` if `K = ∞`. -/
theorem flagOrder_add_one_le_order_map_X_one (hF : IsFlagAdapted F a) (hC : ∀ i, φ (F i) = 0) :
    flagOrder a + 1 ≤ (φ (X 1)).order := by
  rcases eq_or_ne (flagOrder a) ⊤ with h | h
  · rw [h, top_add]
    refine ENat.forall_natCast_le_iff_le.mp fun n _ => (le_self_add : (n : ℕ∞) ≤ n + 1).trans ?_
    exact nat_add_one_le_order_map_X_one hF hC n ((by rw [h]; exact le_top : (n : ℕ∞) ≤ flagOrder a).trans
      (flagOrder_le a 0))
  · rw [← ENat.natCast_toNat h]
    exact nat_add_one_le_order_map_X_one hF hC _ ((ENat.natCast_toNat h).le.trans
      (flagOrder_le a 0))

/-- Lemma 2.1 (a), third part (note 48): `ord_C z₁ = 1`. Here `C` is smooth and the `z_i` are regular parameters, which is the surjectivity of `φ`. -/
theorem order_map_X_zero_eq_one (hF : IsFlagAdapted F a) (hC : ∀ i, φ (F i) = 0)
    (hφ : Function.Surjective φ) : (φ (X 0)).order = 1 := by
  obtain ⟨g, hg⟩ := hφ PowerSeries.X
  have hg0 : constantCoeff g = 0 := by
    rw [← constantCoeff_algHom φ, hg, PowerSeries.constantCoeff_X]
  obtain ⟨r, b₁, b₂, b₃, h⟩ := exists_eq_axis_decomp g 1 fun m hm => by
    rw [Nat.lt_one_iff.mp hm, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hg0]
  obtain ⟨h01, h12, h23⟩ := order_map_X_chain hF hC
  have h02 : (φ (X 0)).order ≤ (φ (X 2)).order :=
    (le_self_add.trans h01).trans (le_self_add.trans h12)
  have hle : (φ (X 0)).order ≤ (φ g).order := by
    rw [h]
    simp only [map_add, map_mul, pow_one]
    refine le_order_add₄ ?_ ?_ ?_ ?_
    · exact order_le_order_mul_right _ _
    · exact (le_self_add.trans h01).trans (order_le_order_mul_right _ _)
    · exact h02.trans (order_le_order_mul_right _ _)
    · exact (h02.trans (le_self_add.trans h23)).trans (order_le_order_mul_right _ _)
  rw [hg, PowerSeries.order_X] at hle
  exact le_antisymm hle
    (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_map_X 0))

/-- Lemma 2.1 (c), for each `n ≤ K`: `tr J|_C` is congruent to the coefficient form of `u₁ ^ n` times `s ^ n` modulo `s ^ (n + 1)`, with `s = z₁|_C`. -/
private theorem X_pow_dvd_map_jacobianTrace_sub_at (hF : IsFlagAdapted F a)
    (hC : ∀ i, φ (F i) = 0) (n : ℕ) (hn : (n : ℕ∞) ≤ flagOrder a) :
    PowerSeries.X ^ (n + 1) ∣ φ (jacobianTrace F) - traceLeadingAt a n • φ (X 0) ^ n := by
  obtain ⟨-, h12, h23⟩ := order_map_X_chain hF hC
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (φ (X 1)).order := by
    push_cast
    exact nat_add_one_le_order_map_X_one hF hC n (hn.trans (flagOrder_le a 0))
  have h2 := h1.trans (le_self_add.trans h12)
  have h3 := h2.trans (le_self_add.trans h23)
  obtain ⟨r, b₁, b₂, b₃, h⟩ := inAxisIdeal_jacobianTrace_sub hF n hn
  have hφ := congrArg φ h
  rw [map_sub, map_smul, map_pow] at hφ
  rw [hφ]
  simp only [map_add, map_mul, map_pow]
  exact dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_map_X 0) _) _)
    (dvd_mul_of_dvd_left (X_pow_dvd_of_le_order h1) _))
    (dvd_mul_of_dvd_left (X_pow_dvd_of_le_order h2) _))
    (dvd_mul_of_dvd_left (X_pow_dvd_of_le_order h3) _)

/-- Lemma 2.1 (c) (note 48): for `K < ∞`, `tr J|_C = ((K + 1) c₁ + c₂ + c₃ + c₄) s ^ K + O(s ^ (K + 1))` with `s = z₁|_C = φ (X 0)`. -/
theorem X_pow_dvd_map_jacobianTrace_sub (hF : IsFlagAdapted F a) (hC : ∀ i, φ (F i) = 0)
    {K : ℕ} (hK : flagOrder a = K) :
    PowerSeries.X ^ (K + 1) ∣ φ (jacobianTrace F) - traceLeading a • φ (X 0) ^ K := by
  have : traceLeading a = traceLeadingAt a K := by
    simp [traceLeading, traceLeadingAt, flagCoeff, hK]
  rw [this]
  exact X_pow_dvd_map_jacobianTrace_sub_at hF hC K hK.ge

/-- Lemma 2.1 (c) (note 48), for `K = ∞`: then `tr J|_C = 0`. -/
theorem map_jacobianTrace_eq_zero_of_flagOrder_eq_top (hF : IsFlagAdapted F a)
    (hC : ∀ i, φ (F i) = 0) (hK : flagOrder a = ⊤) : φ (jacobianTrace F) = 0 := by
  have hψ : ∀ i, flagPsi a i = 0 := fun i =>
    PowerSeries.order_eq_top.mp (top_le_iff.mp (hK ▸ flagOrder_le a i))
  ext m
  have hd := X_pow_dvd_map_jacobianTrace_sub_at hF hC m (by rw [hK]; exact le_top)
  have hL : traceLeadingAt a m = 0 := by simp [traceLeadingAt, hψ]
  rw [hL, zero_smul, sub_zero] at hd
  simpa using PowerSeries.X_pow_dvd_iff.mp hd m (Nat.lt_succ_self m)

private theorem coeff_pow_of_X_dvd {σ : PowerSeries k} (h : PowerSeries.X ∣ σ) (K : ℕ) :
    PowerSeries.coeff K (σ ^ K) = PowerSeries.coeff 1 σ ^ K := by
  obtain ⟨τ, rfl⟩ := h
  have h1 : PowerSeries.coeff 1 (PowerSeries.X * τ) = PowerSeries.constantCoeff τ := by
    simp
  have h2 := PowerSeries.coeff_X_pow_mul (τ ^ K) K 0
  rw [zero_add] at h2
  rw [mul_pow, h2, h1, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]

/-- Lemma 2.1 (c) (note 48), coefficient form: for `K < ∞` the coefficient of `s ^ K` in `tr J|_C` is `((K + 1) c₁ + c₂ + c₃ + c₄) μ ^ K` with `μ` the coefficient of `s` in `z₁|_C`. -/
theorem coeff_map_jacobianTrace (hF : IsFlagAdapted F a) (hC : ∀ i, φ (F i) = 0) {K : ℕ}
    (hK : flagOrder a = K) :
    PowerSeries.coeff K (φ (jacobianTrace F)) =
      traceLeading a * PowerSeries.coeff 1 (φ (X 0)) ^ K := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_map_jacobianTrace_sub hF hC hK) K
    (Nat.lt_succ_self K)
  rw [map_sub, PowerSeries.coeff_smul, sub_eq_zero, smul_eq_mul,
    coeff_pow_of_X_dvd (X_dvd_map_X 0) K] at h0
  exact h0

/-- Corollary 2.3, first part (note 48): `K ≤ ord_C tr J|_C`. -/
theorem flagOrder_le_order_map_jacobianTrace (hF : IsFlagAdapted F a) (hC : ∀ i, φ (F i) = 0) :
    flagOrder a ≤ (φ (jacobianTrace F)).order := by
  rcases eq_or_ne (flagOrder a) ⊤ with h | h
  · rw [map_jacobianTrace_eq_zero_of_flagOrder_eq_top hF hC h, PowerSeries.order_zero]
    exact le_top
  · rw [← ENat.natCast_toNat h]
    refine PowerSeries.nat_le_order _ _ fun i hi => ?_
    have h1 := PowerSeries.X_pow_dvd_iff.mp
      (X_pow_dvd_map_jacobianTrace_sub hF hC (ENat.natCast_toNat h).symm) i (by omega)
    have h2 : PowerSeries.coeff i (φ (X 0) ^ (flagOrder a).toNat) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_map_X 0) _) i hi
    rwa [map_sub, PowerSeries.coeff_smul, h2, smul_zero, sub_zero] at h1

end Curve

/-! ### The exceptional patterns -/

/-- The exceptional patterns (i), (ii), (iii) of note 37, Theorem 4.2 (b), for `(K mod p, c)` with `c = (c₁, c₂, c₃, c₄)` (index from `0`): `c₄ = 0` and one of (i) `K ≡ -1`, `c₂ = c₃ = 0`; (ii) `K ≡ -1/2`, `c₂ = -c₁/2`, `c₃ = 0`; (iii) `K ≡ -1/3`, `c₁ c₂ c₃ ≠ 0`, `c₃ = -(1 + K) c₁ - c₂` and `4 c₁ ^ 2 + 9 c₁ c₂ + 9 c₂ ^ 2 = 0`. The congruences of (ii) and (iii) are multiplied by `2` and `3`, which gives the same condition for `p ≥ 5`. -/
def IsExceptionalPattern (K : ℕ) (c : Fin 4 → k) : Prop :=
  c 3 = 0 ∧
    (((K : k) + 1 = 0 ∧ c 1 = 0 ∧ c 2 = 0) ∨
      (2 * (K : k) + 1 = 0 ∧ 2 * c 1 + c 0 = 0 ∧ c 2 = 0) ∨
      (3 * (K : k) + 1 = 0 ∧ c 0 * c 1 * c 2 ≠ 0 ∧ c 2 = -(1 + (K : k)) * c 0 - c 1 ∧
        4 * c 0 ^ 2 + 9 * c 0 * c 1 + 9 * c 1 ^ 2 = 0))

/-- Lemma 2.2 (note 48): in each exceptional pattern, `(K + 1) c₁ + c₂ + c₃ + c₄ = 0`. -/
theorem sum_eq_zero_of_isExceptionalPattern {K : ℕ} {c : Fin 4 → k}
    (h : IsExceptionalPattern K c) : ((K : k) + 1) * c 0 + c 1 + c 2 + c 3 = 0 := by
  obtain ⟨h3, ⟨hK, h1, h2⟩ | ⟨hK, h1, h2⟩ | ⟨-, -, h2, -⟩⟩ := h
  · linear_combination c 0 * hK + h1 + h2 + h3
  · have h2ne : (2 : k) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hK
      exact one_ne_zero hK
    have : (2 : k) * (((K : k) + 1) * c 0 + c 1 + c 2 + c 3) = 0 := by
      linear_combination c 0 * hK + h1 + 2 * h2 + 2 * h3
    exact (mul_eq_zero.mp this).resolve_left h2ne
  · linear_combination h2 + h3

/-- Lemma 2.2 (note 48) for a flag: if `(K, c)` is exceptional, then the leading coefficient of the trace is zero. -/
theorem traceLeading_eq_zero_of_isExceptionalPattern
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k}
    (h : IsExceptionalPattern (flagOrder a).toNat (flagCoeff a)) : traceLeading a = 0 :=
  sum_eq_zero_of_isExceptionalPattern h

/-- Corollary 2.3, second part (note 48): if `K = ord_C tr J|_C < ∞`, then `(K, c)` is none of the exceptional patterns. -/
theorem not_isExceptionalPattern_of_flagOrder_eq {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k}
    {φ : MvPowerSeries (Fin 4) k →ₐ[k] PowerSeries k} (hF : IsFlagAdapted F a)
    (hC : ∀ i, φ (F i) = 0) {K : ℕ} (hK : flagOrder a = K)
    (ht : (φ (jacobianTrace F)).order = K) : ¬ IsExceptionalPattern K (flagCoeff a) := by
  intro h
  have hK' : (flagOrder a).toNat = K := by simp [hK]
  rw [← hK'] at h
  have hc := coeff_map_jacobianTrace hF hC hK
  rw [traceLeading_eq_zero_of_isExceptionalPattern h, zero_mul] at hc
  exact (PowerSeries.order_eq_nat.mp ht).1 hc

/-- `K = 1` is not exceptional if `2 ≠ 0` and `3 ≠ 0` in `k` (note 37, Theorem 4.2: for `p ≥ 5` none of `1 ≡ -1, -1/2, -1/3` holds). -/
theorem not_isExceptionalPattern_one (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (c : Fin 4 → k) :
    ¬ IsExceptionalPattern 1 c := by
  rintro ⟨-, ⟨hK, -⟩ | ⟨hK, -⟩ | ⟨hK, -⟩⟩
  · apply h2
    push_cast at hK
    linear_combination hK
  · apply h3
    push_cast at hK
    linear_combination hK
  · push_cast at hK
    have : (2 : k) * 2 = 0 := by linear_combination hK
    exact h2 (mul_self_eq_zero.mp this)

/-! ### The worked example of note 48, Section 3 -/

section ClassB

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `w = u₁ + u₂ - u₃` in the flag parameters of the class `(2, 1, 4, 0, 2)` over `𝔽₅` (note 48, Section 3). -/
noncomputable def classB_w : MvPowerSeries (Fin 4) (ZMod 5) := X 0 + X 1 - X 2

/-- The coefficients `a_{ij}` of the worked example (note 48, Section 3): `a₁₁ = a₂₂ = a₃₃ = 2 w`, `a₄₄ = 0`, `a₁₂ = a₂₃ = 1`, `a₁₃ = -1`, `a₂₄ = a₃₄ = 1 + 2 u₁`. -/
noncomputable def classB_a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) (ZMod 5) :=
  ![![(2 : ZMod 5) • classB_w, 1, -1, 0],
    ![0, (2 : ZMod 5) • classB_w, 1, 1 + (2 : ZMod 5) • X 0],
    ![0, 0, (2 : ZMod 5) • classB_w, 1 + (2 : ZMod 5) • X 0],
    ![0, 0, 0, 0]]

/-- The field of the worked example in the flag parameters (note 48, Section 3): `Y(u₁) = 2 w u₁ + u₂ - u₃`, `Y(u₂) = 2 w u₂ + u₃ + (1 + 2 u₁) u₄`, `Y(u₃) = 2 w u₃ + (1 + 2 u₁) u₄`, `Y(u₄) = 0`. -/
noncomputable def classB_F : Fin 4 → MvPowerSeries (Fin 4) (ZMod 5) :=
  ![(2 : ZMod 5) • classB_w * X 0 + X 1 - X 2,
    (2 : ZMod 5) • classB_w * X 1 + X 2 + (1 + (2 : ZMod 5) • X 0) * X 3,
    (2 : ZMod 5) • classB_w * X 2 + (1 + (2 : ZMod 5) • X 0) * X 3,
    0]

theorem classB_isFlagAdapted : IsFlagAdapted classB_F classB_a where
  eq_zero := by simp [classB_F, classB_a]; ring
  eq_one := by simp [classB_F, classB_a]
  eq_two := by simp [classB_F, classB_a]
  eq_three := by simp [classB_F, classB_a]
  unit_zero_one := by simp [classB_a]
  unit_one_two := by simp [classB_a]
  unit_two_three := by simp [classB_a]
  nilpotent i := by fin_cases i <;> simp [classB_a, classB_w]

private theorem classB_restrict_w :
    restrictAxis ((2 : ZMod 5) • classB_w) = (2 : ZMod 5) • PowerSeries.X := by
  ext m
  simp [restrictAxis, classB_w, coeff_X, PowerSeries.coeff_X, Finsupp.single_eq_single_iff]

private theorem classB_order_psi : ((2 : ZMod 5) • PowerSeries.X : PowerSeries (ZMod 5)).order = 1 :=
  PowerSeries.order_eq_nat.mpr ⟨by simp [PowerSeries.coeff_X]; decide, fun i hi => by
    simp [PowerSeries.coeff_X, Nat.lt_one_iff.mp hi]⟩

private theorem classB_flagPsi_three : flagPsi classB_a 3 = 0 := by
  ext m
  simp [flagPsi, restrictAxis, classB_a]

/-- The worked example has `K = 1` (note 48, Section 3). -/
theorem classB_flagOrder : flagOrder classB_a = 1 := by
  have h : ∀ i : Fin 3, flagPsi classB_a i.castSucc = (2 : ZMod 5) • PowerSeries.X := by
    intro i
    fin_cases i <;> simp [flagPsi, classB_a, classB_restrict_w]
  refine le_antisymm ((flagOrder_le classB_a 0).trans_eq ?_) (le_iInf fun i => ?_)
  · rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, h, classB_order_psi]
  · fin_cases i
    · rw [show ((⟨0, by decide⟩ : Fin 4)) = (0 : Fin 3).castSucc from rfl, h, classB_order_psi]
    · rw [show ((⟨1, by decide⟩ : Fin 4)) = (1 : Fin 3).castSucc from rfl, h, classB_order_psi]
    · rw [show ((⟨2, by decide⟩ : Fin 4)) = (2 : Fin 3).castSucc from rfl, h, classB_order_psi]
    · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, classB_flagPsi_three,
        PowerSeries.order_zero]
      exact le_top

/-- The worked example has `c = (2, 2, 2, 0)` (note 48, Section 3). -/
theorem classB_flagCoeff : flagCoeff classB_a = ![2, 2, 2, 0] := by
  have h : ∀ i, flagCoeff classB_a i = PowerSeries.coeff 1 (flagPsi classB_a i) := fun i => by
    rw [flagCoeff, classB_flagOrder, ENat.toNat_one]
  funext i
  rw [h]
  fin_cases i
  · simp [flagPsi, classB_a, classB_restrict_w, PowerSeries.coeff_X]
  · simp [flagPsi, classB_a, classB_restrict_w, PowerSeries.coeff_X]
  · simp [flagPsi, classB_a, classB_restrict_w, PowerSeries.coeff_X]
  · simp [classB_flagPsi_three]

/-- The leading coefficient of the trace in the worked example is `2 c₁ + c₂ + c₃ + c₄ = 8 = 3` in `𝔽₅`. -/
theorem classB_traceLeading : traceLeading classB_a = 3 := by
  rw [traceLeading, classB_flagCoeff, classB_flagOrder]
  decide

/-- The flag of the worked example is not exceptional. -/
theorem classB_not_isExceptionalPattern :
    ¬ IsExceptionalPattern (flagOrder classB_a).toNat (flagCoeff classB_a) := by
  rw [classB_flagOrder]
  exact not_isExceptionalPattern_one (by decide) (by decide) _

/-- The field `Y` of the worked example in the parameters `(x, w, V, Q) = (X 0, X 1, X 2, X 3)` of `𝔽₅[x, w, V, Q]` (note 48, Section 3): `Y(x) = w - x + 2 x w`, `Y(w) = 2 w ^ 2 + V`, `Y(V) = V - w + 2 w V + x + (1 + 2 x) Q`, `Y(Q) = 0`. -/
noncomputable def classB_Y :
    Derivation (ZMod 5) (MvPolynomial (Fin 4) (ZMod 5)) (MvPolynomial (Fin 4) (ZMod 5)) :=
  MvPolynomial.mkDerivation (ZMod 5)
    ![MvPolynomial.X 1 - MvPolynomial.X 0 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1,
      2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2,
      MvPolynomial.X 2 - MvPolynomial.X 1 + 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 + (1 + 2 * MvPolynomial.X 0) * MvPolynomial.X 3,
      0]

/-- In the flag `u = (x, V, x - w + V, Q)` the field `Y` has the form of `classB_F` (note 48, Section 3): `Y(u₁) = 2 w u₁ + u₂ - u₃`, `Y(u₂) = 2 w u₂ + u₃ + (1 + 2 u₁) u₄`, `Y(u₃) = 2 w u₃ + (1 + 2 u₁) u₄`, `Y(u₄) = 0`, with `w = u₁ + u₂ - u₃`. -/
theorem classB_Y_flag :
    classB_Y (MvPolynomial.X 0) = 2 * MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 2 -
        (MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2) ∧
      classB_Y (MvPolynomial.X 2) = 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        (MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2) +
        (1 + 2 * MvPolynomial.X 0) * MvPolynomial.X 3 ∧
      classB_Y (MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2) =
        2 * MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2) +
        (1 + 2 * MvPolynomial.X 0) * MvPolynomial.X 3 ∧
      classB_Y (MvPolynomial.X 3) = 0 ∧
      (MvPolynomial.X 1 : MvPolynomial (Fin 4) (ZMod 5)) =
        MvPolynomial.X 0 + MvPolynomial.X 2 - (MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2) := by
  refine ⟨?_, ?_, ?_, ?_, by ring⟩ <;>
    simp only [classB_Y, map_add, map_sub, MvPolynomial.mkDerivation_X] <;>
    simp <;> ring

end ClassB

end Singularity.General.G5DegreeP
