/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.QAdicCount

/-!
# The packet count

The count of zeros at the radius `σ^{1/q}` in the wild case of the one variable step of Statement M (item W6 of the plan on issue #1433). Let `F ⊆ Ω` be a subfield over a field `k` of characteristic `p`, `q = p^j`, `a ∈ F`, `T ∈ Ω` and `σ = |T^q - a| > 0`. Assume that every zero `τ ∈ Ω` of a non-zero polynomial over `F` of degree less than `q` has `σ < |T - τ|^q`. Let `ψ = ∑_k P_k G^k`, `G = X^q - a`, be the `q`-adic expansion of a non-zero `ψ ∈ F[X]` (Definition 16.3.1). Since Frobenius is additive, `P_k^q = P_k^{(q)}(X^q)`, where `P^{(q)}` raises the coefficients of `P` to the `q`-th power, and the Taylor expansion of `P_k^{(q)}` at `a` gives

  `P_k^q = ∑_i n_{k,i} G^i`,   `ψ^q = Φ(G)`,   `Φ(Y) = ∑_{k,i} n_{k,i} Y^{i + qk}`.

If `P_k ≠ 0`, then `n_{k,0} ≠ 0` and `|n_{k,i}| σ^i < |n_{k,0}|` for `i > 0`. Let `V_k = |n_{k,0}| σ^{qk}` and let `m` be the largest `k` with `V_k` maximal. Then `ψ` has exactly `q m` zeros in the closed disc `D(T, σ^{1/q})`, counted with multiplicity. The integer `m` is defined from `ψ`, `a` and `σ` alone.

## Main definitions

* `powCoeffs q P`: the polynomial `P^{(q)}`, the coefficients of `P` raised to the `q`-th power.
* `packetPoly a q k ψ`: the Taylor expansion `P_k^{(q)}(a + Y) = ∑_i n_{k,i} Y^i`, so that `n_{k,i}` is its coefficient of `Y^i`.
* `packetWeight a q σ ψ k`: the weight `V_k = |n_{k,0}| σ^{qk}`.
* `packetDegree a q σ ψ`: the largest `k` with `V_k` maximal.

## Main results

* `pow_eq_expand_powCoeffs`: `P^q = P^{(q)}(X^q)` in characteristic `p`.
* `qAdicCoeff_pow_eq_comp`: `P_k^q = ∑_i n_{k,i} G^i`.
* `pow_eq_sum_packetPoly_comp`: `ψ^q = Φ(G)`.
* `packetPoly_coeff_lt`: if `P_k ≠ 0`, then `n_{k,0} ≠ 0` and `|n_{k,i}| σ^i < |n_{k,0}|` for `i > 0`.
* `card_roots_filter_pow_le`: `ψ` has `q m` zeros `z` with `|z - T|^q ≤ σ`.
* `packetDegree_eq_macLaneDegree`: `m` is the MacLane degree `m(ψ, a, σ^{1/q})` of Definition 16.3.1.

## Choices

The disc `D(T, σ^{1/q})` is written `|z - T|^q ≤ σ`, so no `q`-th root of `σ` is taken. The weight `V_k` is `|n_{k,0}| σ^{qk}`, the `q`-th power of the Gauss norm `|P_k(b_0)| σ^k` of `P_k G^k` on the disc, where `b_0^q = a`. The radius `σ` is asked to be positive: for `σ = 0` all weights `V_k` with `k > 0` vanish and the largest maximal index is not the count. The bounds `|T| ≤ 1`, `|a| ≤ 1` and `|ψ_i| ≤ 1` of the setting of the wild case are not needed for the count and are not assumed.

## Proof

Let `b_0 ∈ Ω` with `b_0^q = a` and `r = |T - b_0|`, so `r^q = |T^q - a| = σ`. A zero `τ` of `P_k` has `|T - τ| > r`, so `|τ - b_0| = |T - τ| > r`, and the disc `D(T, r)` is `D(b_0, r)`. Write `π_k = P_k(b_0 + Z)`. Its zeros lie outside `D(0, r)`, so its index `ι_r` is `0` by Theorem 5.3.3(b), and the index of `π_k^q` is `0` since the index is additive (H10). In characteristic `p`, `(b_0 + Z)^q - a = Z^q`, so `π_k^q = ∑_i n_{k,i} Z^{qi}`. Index `0` says `|n_{k,i}| r^{qi} < |n_{k,0}|` for `i > 0`, that is `|n_{k,i}| σ^i < |n_{k,0}|`, and `n_{k,0} = P_k(b_0)^q ≠ 0`. So `V_k` is the `q`-th power of the weight `|P_k(b_0)| r^{qk}` of Definition 16.3.1, the two weights have the same largest maximal index, and Theorem 16.3.2 (`card_roots_filter_absVal_sub_le`) gives the count `q m`.

## What is not proved

Everything stated is proved. The degree statement for a ring map `H` from a subring of `F[X]` into power series, which reads off `d_r H(ψ) = e m` from the same dominance, is `isGaussDominant_map_packetDegree` in `Wild/PacketDegree.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section Frobenius

variable {K : Type*} [Field K] {p : ℕ}

/-- The polynomial `P^{(q)}`: the coefficients of `P` raised to the `q`-th power. -/
noncomputable def powCoeffs (q : ℕ) (P : K[X]) : K[X] :=
  P.sum fun n c => monomial n (c ^ q)

theorem coeff_powCoeffs {q : ℕ} (hq : 0 < q) (P : K[X]) (n : ℕ) :
    (powCoeffs q P).coeff n = P.coeff n ^ q := by
  rw [powCoeffs, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, zero_pow hq.ne']

/-- In characteristic `p`, `P^{(q)}` is the image of `P` under the `j`-th power of Frobenius, for `q = p^j`. -/
theorem powCoeffs_eq_map [ExpChar K p] (j : ℕ) (P : K[X]) :
    powCoeffs (p ^ j) P = P.map (iterateFrobenius K p j) := by
  ext n
  rw [coeff_powCoeffs (pow_pos (expChar_pos K p) j), coeff_map, iterateFrobenius_def]

/-- In characteristic `p`, `P^q = P^{(q)}(X^q)` for `q = p^j`. -/
theorem pow_eq_expand_powCoeffs [ExpChar K p] (j : ℕ) (P : K[X]) :
    P ^ p ^ j = expand K (p ^ j) (powCoeffs (p ^ j) P) := by
  rw [powCoeffs_eq_map, ← map_expand, map_iterateFrobenius_expand]

end Frobenius

section GaussIndex

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {r : ℝ≥0}

/-- (H10) for powers: `ι_r(P^n) = n ι_r(P)`. -/
theorem gaussIndex_pow (hr : 0 < r) {P : K[X]} (hP : P ≠ 0) (n : ℕ) :
    gaussIndex v r (P ^ n) = n * gaussIndex v r P := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, gaussIndex_C hr one_ne_zero]
  | succ n ih => rw [pow_succ, gaussIndex_mul hr (pow_ne_zero n hP) hP, ih, add_mul, one_mul]

end GaussIndex

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {a : F} {p j : ℕ} {b₀ : HahnSeries ℝ κ}

variable (a) in
/-- The Taylor expansion `P_k^{(q)}(a + Y) = ∑_i n_{k,i} Y^i` of `P_k^{(q)}` at `a`, where `P_k` is the `k`-th coefficient of the `q`-adic expansion of `ψ` at `a`. Its coefficient of `Y^i` is `n_{k,i}`. -/
noncomputable def packetPoly (q n : ℕ) (ψ : Polynomial F) : Polynomial F :=
  taylor a (powCoeffs q (qAdicCoeff a q n ψ))

/-- The weight `V_k = |n_{k,0}| σ^{qk}`. -/
noncomputable def packetWeight (a : F) (q : ℕ) (σ : ℝ≥0) (ψ : Polynomial F) (n : ℕ) : ℝ≥0 :=
  absVal ((packetPoly a q n ψ).coeff 0 : HahnSeries ℝ κ) * σ ^ (q * n)

open scoped Classical in
/-- The packet degree `m`: the largest `k` with `V_k = |n_{k,0}| σ^{qk}` maximal. -/
noncomputable def packetDegree (a : F) (q : ℕ) (σ : ℝ≥0) (ψ : Polynomial F) : ℕ :=
  ((Finset.range (ψ.natDegree + 1)).filter fun n =>
    ∀ i ∈ Finset.range (ψ.natDegree + 1), packetWeight a q σ ψ i ≤ packetWeight a q σ ψ n).sup id

/-- The identity `P_k^q = ∑_i n_{k,i} G^i` with `G = X^q - a`, in characteristic `p`. -/
theorem qAdicCoeff_pow_eq_comp [Fact p.Prime] [CharP k p] (n : ℕ) (ψ : Polynomial F) :
    qAdicCoeff a (p ^ j) n ψ ^ p ^ j = (packetPoly a (p ^ j) n ψ).comp (X ^ p ^ j - C a) := by
  have : ExpChar k p := ExpChar.prime Fact.out
  rw [pow_eq_expand_powCoeffs j, packetPoly, taylor_apply, comp_assoc, add_comp, X_comp, C_comp,
    sub_add_cancel, expand_eq_comp_X_pow]

/-- The identity `ψ^q = Φ(G)` with `Φ(Y) = ∑_{k,i} n_{k,i} Y^{i + qk}` and `G = X^q - a`, in characteristic `p`. -/
theorem pow_eq_sum_packetPoly_comp [Fact p.Prime] [CharP k p] (ψ : Polynomial F) :
    ψ ^ p ^ j = (∑ n ∈ Finset.range (ψ.natDegree + 1),
      packetPoly a (p ^ j) n ψ * X ^ (p ^ j * n)).comp (X ^ p ^ j - C a) := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have : ExpChar (Polynomial F) p :=
    expChar_of_injective_algebraMap (algebraMap F (Polynomial F)).injective p
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  conv_lhs => rw [eq_sum_qAdicCoeff (a := a) hq ψ]
  rw [sum_pow_char_pow, sum_comp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow, qAdicCoeff_pow_eq_comp, mul_comp, X_pow_comp, ← pow_mul, mul_comm n]

/-- In characteristic `p`, with `b_0^q = a`: `P_k(b_0 + Z)^q = ∑_i n_{k,i} Z^{qi}`, since `(b_0 + Z)^q - a = Z^q`. -/
theorem qAdicShift_pow [Fact p.Prime] [CharP k p] (hb : b₀ ^ p ^ j = a) (ψ : Polynomial F)
    (n : ℕ) : qAdicShift a (p ^ j) b₀ ψ n ^ p ^ j =
      expand _ (p ^ j) ((packetPoly a (p ^ j) n ψ).map (algebraMap F (HahnSeries ℝ κ))) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  have hX : ((X : Polynomial (HahnSeries ℝ κ)) ^ p ^ j -
      C (algebraMap F (HahnSeries ℝ κ) a)).comp (X + C b₀) = X ^ p ^ j := by
    rw [sub_comp, X_pow_comp, C_comp, add_pow_char_pow, ← C_pow, hb,
      IntermediateField.algebraMap_apply, add_sub_cancel_right]
  rw [qAdicShift, ← pow_comp, ← Polynomial.map_pow, qAdicCoeff_pow_eq_comp, Polynomial.map_comp,
    comp_assoc, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hX,
    expand_eq_comp_X_pow]

/-- The coefficient `n_{k,0}` is `P_k(b_0)^q`, read in `Ω`. -/
theorem coe_coeff_zero_packetPoly [Fact p.Prime] [CharP k p] (hb : b₀ ^ p ^ j = a)
    (ψ : Polynomial F) (n : ℕ) :
    ((packetPoly a (p ^ j) n ψ).coeff 0 : HahnSeries ℝ κ) =
      aeval b₀ (qAdicCoeff a (p ^ j) n ψ) ^ p ^ j := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  have h := congrArg (coeff · 0) (qAdicShift_pow hb ψ n)
  rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, coeff_zero_qAdicShift] at h
  have h0 := coeff_expand_mul' hq
    ((packetPoly a (p ^ j) n ψ).map (algebraMap F (HahnSeries ℝ κ))) 0
  rw [mul_zero] at h0
  rw [h, h0, coeff_map, IntermediateField.algebraMap_apply]

/-- The weight `V_k` at `σ = r^q` is the `q`-th power of the weight `|P_k(b_0)| r^{qk}` of Definition 16.3.1. -/
theorem packetWeight_eq_macLaneWeight_pow [Fact p.Prime] [CharP k p] (hb : b₀ ^ p ^ j = a)
    (r : ℝ≥0) (ψ : Polynomial F) (n : ℕ) :
    packetWeight a (p ^ j) (r ^ p ^ j) ψ n = macLaneWeight a (p ^ j) b₀ r ψ n ^ p ^ j := by
  rw [packetWeight, macLaneWeight, coe_coeff_zero_packetPoly hb, map_pow]
  ring

/-- The packet degree `m` at `σ = r^q` is the MacLane degree `m(ψ, a, r)` of Definition 16.3.1. -/
theorem packetDegree_eq_macLaneDegree [Fact p.Prime] [CharP k p] (hb : b₀ ^ p ^ j = a)
    (r : ℝ≥0) (ψ : Polynomial F) :
    packetDegree a (p ^ j) (r ^ p ^ j) ψ = macLaneDegree a (p ^ j) b₀ r ψ := by
  have hq : p ^ j ≠ 0 := (pow_pos (Fact.out : p.Prime).pos j).ne'
  unfold packetDegree macLaneDegree
  congr 1
  ext n
  simp only [Finset.mem_filter, packetWeight_eq_macLaneWeight_pow hb,
    pow_le_pow_iff_left₀ zero_le zero_le hq]

/-- The index `ι_r` of `P_k(b_0 + Z)` is `0` when the zeros `τ` of `P_k ≠ 0` have `|τ - b_0| > r`. -/
theorem gaussIndex_qAdicShift [IsAlgClosed (HahnSeries ℝ κ)] {q : ℕ} {ψ : Polynomial F} {n : ℕ}
    (hP : qAdicCoeff a q n ψ ≠ 0) {r : ℝ≥0} (hr : 0 < r)
    (hroot : ∀ τ ∈ ((qAdicCoeff a q n ψ).map (algebraMap F (HahnSeries ℝ κ))).roots,
      r < absVal (τ - b₀)) :
    gaussIndex absVal r (qAdicShift a q b₀ ψ n) = 0 := by
  have hP' := Polynomial.map_ne_zero (f := algebraMap F (HahnSeries ℝ κ)) hP
  have hπ : qAdicShift a q b₀ ψ n ≠ 0 := comp_X_add_C_ne_zero_iff.2 hP'
  rw [← card_roots_filter_le hπ (IsAlgClosed.splits _) hr, Multiset.card_eq_zero,
    Multiset.filter_eq_nil]
  intro z hz hzr
  have hz' : z + b₀ ∈ ((qAdicCoeff a q n ψ).map (algebraMap F (HahnSeries ℝ κ))).roots := by
    rw [mem_roots hP']
    have := (mem_roots hπ).1 hz
    rwa [IsRoot, qAdicShift, eval_comp, eval_add, eval_X, eval_C] at this
  have := hroot _ hz'
  rw [add_sub_cancel_right] at this
  exact not_le.2 this hzr

/-- The dominance of the constant term, at a `q`-th root `b_0` of `a`: if `P_k ≠ 0` and its zeros `τ` have `|τ - b_0| > r > 0`, then `n_{k,0} ≠ 0` and `|n_{k,i}| (r^q)^i < |n_{k,0}|` for `i > 0`. -/
theorem packetPoly_dominant [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
    (hb : b₀ ^ p ^ j = a) {ψ : Polynomial F} {n : ℕ} (hP : qAdicCoeff a (p ^ j) n ψ ≠ 0)
    {r : ℝ≥0} (hr : 0 < r)
    (hroot : ∀ τ ∈ ((qAdicCoeff a (p ^ j) n ψ).map (algebraMap F (HahnSeries ℝ κ))).roots,
      r < absVal (τ - b₀)) :
    (packetPoly a (p ^ j) n ψ).coeff 0 ≠ 0 ∧ ∀ i, 0 < i →
      absVal ((packetPoly a (p ^ j) n ψ).coeff i : HahnSeries ℝ κ) * (r ^ p ^ j) ^ i <
        absVal ((packetPoly a (p ^ j) n ψ).coeff 0 : HahnSeries ℝ κ) := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  set π := qAdicShift a (p ^ j) b₀ ψ n
  have hπ : π ≠ 0 := comp_X_add_C_ne_zero_iff.2 (Polynomial.map_ne_zero hP)
  have hπq : π ^ p ^ j ≠ 0 := pow_ne_zero _ hπ
  have hidx : gaussIndex absVal r (π ^ p ^ j) = 0 := by
    rw [gaussIndex_pow hr hπ, gaussIndex_qAdicShift hP hr hroot, mul_zero]
  obtain ⟨h1, h2⟩ := gaussIndex_spec (v := absVal) hr hπq
  have hc : ∀ i, (π ^ p ^ j).coeff (p ^ j * i) =
      ((packetPoly a (p ^ j) n ψ).coeff i : HahnSeries ℝ κ) := fun i => by
    rw [qAdicShift_pow hb, coeff_expand_mul' hq, coeff_map, IntermediateField.algebraMap_apply]
  have h0 := hc 0
  rw [mul_zero] at h0
  rw [hidx, pow_zero, mul_one, h0] at h1
  have hpos := gaussNorm_pos (v := absVal) hr hπq
  refine ⟨fun h => ?_, fun i hi => ?_⟩
  · rw [h, IntermediateField.coe_zero, map_zero] at h1
    exact hpos.ne h1
  · have := h2 (p ^ j * i) (by rw [hidx]; exact Nat.mul_pos hq hi)
    rwa [hc, pow_mul, ← h1] at this

/-- The setting of the count: a `q`-th root `b_0` of `a` with `r = |T - b_0|`, so that `r^q = σ`, `r > 0`, the disc `|z - T|^q ≤ σ` is `D(b_0, r)`, and every zero `τ` of a non-zero polynomial over `F` of degree less than `q` has `|τ - b_0| > r`. -/
theorem exists_root_of_lt_absVal_pow [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
    {T : HahnSeries ℝ κ} (hσ : 0 < absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hT : ∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
      ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
        absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < absVal (T - τ) ^ p ^ j) :
    ∃ b₀ : HahnSeries ℝ κ, b₀ ^ p ^ j = a ∧
      absVal (T - b₀) ^ p ^ j = absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) ∧
      0 < absVal (T - b₀) ∧
      (∀ z, absVal (z - T) ^ p ^ j ≤ absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) ↔
        absVal (z - b₀) ≤ absVal (T - b₀)) ∧
      ∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
        ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots, absVal (T - b₀) < absVal (τ - b₀) := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  obtain ⟨b₀, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : HahnSeries ℝ κ) hq
  have hrσ : absVal (T - b₀) ^ p ^ j = absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) := by
    rw [← hb, absVal_pow_sub_pow (k := k) p]
  set r := absVal (T - b₀) with hr_def
  have hr : 0 < r := pos_iff_ne_zero.2 fun h => by
    rw [h, zero_pow hq.ne'] at hrσ
    exact hσ.ne hrσ
  have hdisc : ∀ z, absVal (z - T) ≤ r ↔ absVal (z - b₀) ≤ r := fun z => by
    have h1 := Valuation.map_add absVal (z - T) (T - b₀)
    have h2 := Valuation.map_add absVal (z - b₀) (b₀ - T)
    rw [sub_add_sub_cancel] at h1 h2
    rw [Valuation.map_sub_swap absVal b₀ T] at h2
    exact ⟨fun hz => h1.trans (max_le hz le_rfl), fun hz => h2.trans (max_le hz le_rfl)⟩
  refine ⟨b₀, hb, hrσ, hr, fun z => ?_, fun P hP hdeg τ hτ => ?_⟩
  · rw [← hrσ, pow_le_pow_iff_left₀ zero_le zero_le hq.ne']
    exact hdisc z
  · have h := hT P hP hdeg τ hτ
    rw [← hrσ] at h
    have hlt : r < absVal (τ - T) := by
      rw [Valuation.map_sub_swap]
      exact lt_of_pow_lt_pow_left₀ _ zero_le h
    have hlt' : absVal (T - b₀) < absVal (τ - T) := hlt
    have : τ - b₀ = (τ - T) + (T - b₀) := (sub_add_sub_cancel _ _ _).symm
    rwa [this, Valuation.map_add_eq_of_lt_left absVal hlt']

/-- **The dominance of `n_{k,0}`**: let `σ = |T^q - a| > 0`, and let every zero `τ` of a non-zero polynomial over `F` of degree less than `q` have `σ < |T - τ|^q`. If `P_k ≠ 0`, then `n_{k,0} ≠ 0` and `|n_{k,i}| σ^i < |n_{k,0}|` for `i > 0`. -/
theorem packetPoly_coeff_lt [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
    {T : HahnSeries ℝ κ} (hσ : 0 < absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hT : ∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
      ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
        absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < absVal (T - τ) ^ p ^ j)
    {ψ : Polynomial F} {n : ℕ} (hP : qAdicCoeff a (p ^ j) n ψ ≠ 0) :
    (packetPoly a (p ^ j) n ψ).coeff 0 ≠ 0 ∧ ∀ i, 0 < i →
      absVal ((packetPoly a (p ^ j) n ψ).coeff i : HahnSeries ℝ κ) *
          absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) ^ i <
        absVal ((packetPoly a (p ^ j) n ψ).coeff 0 : HahnSeries ℝ κ) := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  obtain ⟨b₀, hb, hrσ, hr, -, hroot⟩ := exists_root_of_lt_absVal_pow hσ hT
  rw [← hrσ]
  exact packetPoly_dominant hb hP hr fun τ hτ => hroot _ hP
    ((natDegree_lt_iff_degree_lt hP).2 (qAdicCoeff_degree_lt hq n ψ)) τ hτ

/-- **The packet count**: let `σ = |T^q - a| > 0`, and let every zero `τ` of a non-zero polynomial over `F` of degree less than `q` have `σ < |T - τ|^q`. Then a non-zero `ψ ∈ F[X]` has `q m` zeros `z` with `|z - T|^q ≤ σ`, counted with multiplicity, where `m` is the packet degree. -/
theorem card_roots_filter_pow_le [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
    {T : HahnSeries ℝ κ} (hσ : 0 < absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hT : ∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
      ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
        absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < absVal (T - τ) ^ p ^ j)
    {ψ : Polynomial F} (hψ : ψ ≠ 0) :
    Multiset.card ((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots.filter
      fun z => absVal (z - T) ^ p ^ j ≤ absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) =
      p ^ j * packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) ψ := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  obtain ⟨b₀, hb, hrσ, hr, hdisc, hroot⟩ := exists_root_of_lt_absVal_pow hσ hT
  rw [Multiset.filter_congr fun z _ => hdisc z, ← hrσ, packetDegree_eq_macLaneDegree hb]
  refine card_roots_filter_absVal_sub_le hb hψ hr fun n τ hτ => ?_
  have hP : qAdicCoeff a (p ^ j) n ψ ≠ 0 := by
    rintro hP
    rw [hP, Polynomial.map_zero, roots_zero] at hτ
    exact Multiset.notMem_zero τ hτ
  exact hroot _ hP ((natDegree_lt_iff_degree_lt hP).2 (qAdicCoeff_degree_lt hq n ψ)) τ hτ

end Singularity.Monomialization
