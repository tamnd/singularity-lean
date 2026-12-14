/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DistanceFrobenius
import Singularity.Valuation.PthPowerNormalization
import Singularity.Valuation.ValueCosets

/-!
# The negative distance descent

This file is part of the Lean proof of Target T1 (milestone S10). It proves the negative distance case of the dominant index theorem (DI), kernel 11 of the Lean plan. The language of endpoint weights is in `Singularity.Valuation.T1DistanceFrobenius`.

## The setting

The Frobenius reduction works over the radical base `K_E = K(y)`, with `y_i = x_i ^ (1 / p ^ E)`. It gives a polynomial `F` over `K_E` with `M(F) = {1}`, and a polynomial `C` over `K_E` such that `f - ℘(C) = F`, where `℘(Z) = Z ^ p - Z`. The field `N K_E` is the direct sum of the spaces `y ^ a N` for the degrees `a ∈ (ℤ / p ^ E ℤ) ^ m`. So `C` is a sum of components `C_a` with coefficients in `y ^ a N`. Let `f₀ = f - ℘(C_0)`. Then `f₀` is a representative over the original base, and
`f₀ = F + ∑_{a ≠ 0} (C_a ^ p - C_a)`.
Let `μ'` be the distance of `F(t)` to `K_E`. In multiplicative notation it is the weight `m` of the index `1` of `F`. The negative distance case is `μ' < 0`, that is `1 < m`.

## The grading

`Singularity.IsValueGrading w V` is an abstract form of the decomposition `N K_E = ⊕_a y ^ a N`. Here `V a` is an additive submonoid of `L` for each degree `a`, `V 0` contains `1` and is closed under the multiplication, `V 0 * V a ⊆ V a`, and two nonzero elements of different degrees have different values. In Target T1 the last property holds because `w (y ^ a n)` lies in the class of `a / p ^ E` modulo the value group of `N`.

## Main results

* `Singularity.lt_of_pow_le_of_one_lt`: if `x ^ p ≤ m` and `1 < m`, then `x < m`. In additive notation, `μ' / p > μ'` for `μ' < 0`. This is the strict derivative separation.
* `Singularity.IsValueGrading.eval_hasseDeriv_mem`: the Hasse derivatives of a polynomial with coefficients of degree `a` have values of degree `a` at an element `t` of degree `0`.
* `Singularity.IsValueGrading.exists_valuation_sum_pow_eq`: a nonzero sum `∑_{a ∈ S} z_a ^ p` with `z_a` of degree `a` has the value `w (z_a) ^ p` of one of its terms.
* `Singularity.endpointWeight_le_of_descent`: the weights of `f₀` are at most `m` and the weight of the index `1` of `f₀` is `m`, if `1 ≤ m`.
* `Singularity.isLinearlyDominant_of_negativeDescent`: the negative distance descent (kernel 11). If `1 < m` and the tie theorem holds for `f₀`, then `M(f₀) = {1}`, and the weight of the index `1` of `f₀` is `m`.

## The proof

The derivative of a `p`-th power is zero, so `f₀' = F' - ∑_{a ≠ 0} C_a'`. The hypothesis `hCw` says that each weight `x` of `C_a` has `x ^ p ≤ m`. By the strict separation, `x < m`, so no term `C_a'(t)` cancels the leading term `F'(t)`, and the weight of the index `1` of `f₀` is `m`. For `j ≥ 2`, the Hasse derivative of order `j` of `f₀` at `t` is `E + P`, where `E = F^[j](t) - ∑ C_a^[j](t)` has a weight smaller than `m`, and `P = ∑ ((C_a ^ p)^[j])(t)`. If `p ∤ j`, then `P = 0`. If `j = p i`, then `P = ∑ (C_a^[i](t)) ^ p`. Assume that `j` has the weight `m`. Then `1` and `j` are in `M(f₀)`, and the tie theorem says that the value of `f₀^[j](t)` is the `p`-th power of the value of an element `y` of degree `0`. Also the value of `f₀^[j](t)` is the value of `P`, which is `w (z_a) ^ p` for a nonzero `z_a` of a degree `a ≠ 0`. So `w (z_a) = w (y)`, and the grading excludes this. This is Case 1 of the proof of Theorem 4.4.4 of the handbook.

The file does not use the theorem that the top dominant index is a power of `p`. If `p ∤ j`, there is no `p`-th power term, and the weight of `j` is smaller than `m`.

## Hypotheses that the file does not prove

* `hCw`: each weight `x` of each component `C_a` with `a ≠ 0` has `x ^ p ≤ m`. In the proof of DI this follows from three facts. The distance of `C_a(t)` to `K_E` is at least `μ' / p`: the component of `T = θ - C(t)` of degree `a` is `-C_a(t)`, and the distance of `T` is `μ' / p` (`Singularity.artinSchreier_cut_iff` for the cut form). The distance of an element is at most each of its weights: this is the distance formula, Level 1 of the Lean plan. And the projection to a degree does not decrease the distance.
* `htie`: the tie theorem (A9.10, handbook Theorem 4.4.2), Level 2a of the Lean plan. If the indices `1` and `J ≥ 2` are both in `M(f₀)`, then the value of `f₀^[J](t)` is a `p`-th power of a value of degree `0`.
* `hm`: `1 < m`. This is the case assumption `μ' < 0`.

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4, Theorem 4.4.4, Case 1.
-/

open Finset Polynomial

namespace Singularity

section Separation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The strict separation.** Let `2 ≤ p`, `1 < m` and `x ^ p ≤ m`. Then `x < m`. In additive notation, a value at least `μ' / p` is larger than `μ'` when `μ' < 0`. -/
theorem lt_of_pow_le_of_one_lt {p : ℕ} (hp : 2 ≤ p) {x m : Γ₀} (hm : 1 < m) (h : x ^ p ≤ m) :
    x < m := by
  by_contra hx
  push Not at hx
  have h1 : 1 < x := hm.trans_le hx
  have h2 : x < x ^ p := lt_self_pow₀ h1 (by omega)
  exact absurd (hx.trans_lt h2) (not_lt.2 h)

/-- If `x ^ p ≤ m` with `1 ≤ m` and `p ≠ 0`, then `x ≤ m`. -/
theorem le_of_pow_le_of_one_le {p : ℕ} (hp : p ≠ 0) {x m : Γ₀} (hm : 1 ≤ m) (h : x ^ p ≤ m) :
    x ≤ m := by
  by_contra hx
  push Not at hx
  have h1 : 1 < x := hm.trans_lt hx
  have h2 : x ≤ x ^ p := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ p := pow_le_pow_right₀ h1.le (Nat.one_le_iff_ne_zero.2 hp)
  exact absurd (hx.trans_le (h2.trans h)) (lt_irrefl m)

end Separation

section Grading

variable {L Γ₀ G : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] [Zero G]

/-- **A grading of a valued field by the values.** For each degree `a`, `V a` is an additive submonoid of `L`. The space `V 0` contains `1`, and `V 0 * V a ⊆ V a`. Two nonzero elements of different degrees have different values. In Target T1, `L = N K_E`, `V a = y ^ a N` for `a ∈ (ℤ / p ^ E ℤ) ^ m`, and `V 0 = N`. -/
structure IsValueGrading (w : Valuation L Γ₀) (V : G → AddSubmonoid L) : Prop where
  /-- The space of degree `0` contains `1`. -/
  one_mem : (1 : L) ∈ V 0
  /-- The product of an element of degree `0` and an element of degree `a` has the degree `a`. -/
  mul_mem : ∀ {a : G} {x y : L}, x ∈ V 0 → y ∈ V a → x * y ∈ V a
  /-- Two nonzero elements of different degrees have different values. -/
  valuation_ne : ∀ {a b : G} {x y : L}, a ≠ b → x ∈ V a → y ∈ V b → x ≠ 0 → y ≠ 0 → w x ≠ w y

variable {w : Valuation L Γ₀} {V : G → AddSubmonoid L}

/-- The powers of an element of degree `0` have the degree `0`. -/
theorem IsValueGrading.pow_mem (hV : IsValueGrading w V) {t : L} (ht : t ∈ V 0) (n : ℕ) :
    t ^ n ∈ V 0 := by
  induction n with
  | zero => rw [pow_zero]; exact hV.one_mem
  | succ n ih => rw [pow_succ']; exact hV.mul_mem ht ih

/-- **The Hasse derivatives keep the degree.** Let `P` have all its coefficients of degree `a`, and let `t` have the degree `0`. Then `P^[i](t)` has the degree `a` for each `i`. -/
theorem IsValueGrading.eval_hasseDeriv_mem (hV : IsValueGrading w V) {t : L} (ht : t ∈ V 0)
    {a : G} {P : L[X]} (hP : ∀ n, P.coeff n ∈ V a) (i : ℕ) :
    (hasseDeriv i P).eval t ∈ V a := by
  rw [eval_eq_sum_range]
  refine AddSubmonoid.sum_mem _ fun n _ => ?_
  rw [hasseDeriv_coeff, mul_comm, ← mul_assoc]
  refine hV.mul_mem ?_ (hP (n + i))
  rw [mul_comm, ← nsmul_eq_mul]
  exact AddSubmonoid.nsmul_mem _ (hV.pow_mem ht n) _

/-- **The value of a sum of `p`-th powers of different degrees.** Let `S` be a finite set of degrees, and let `z a` have the degree `a` for each `a ∈ S`. If `∑_{a ∈ S} z_a ^ p ≠ 0`, then there is `a ∈ S` with `z a ≠ 0` and `w (∑_{a ∈ S} z_a ^ p) = w (z a) ^ p`. -/
theorem IsValueGrading.exists_valuation_sum_pow_eq (hV : IsValueGrading w V) {p : ℕ} (hp : p ≠ 0)
    {S : Finset G} {z : G → L} (hz : ∀ a ∈ S, z a ∈ V a) (hne : ∑ a ∈ S, z a ^ p ≠ 0) :
    ∃ a ∈ S, z a ≠ 0 ∧ w (∑ a ∈ S, z a ^ p) = w (z a) ^ p := by
  classical
  have hS : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hne (by rw [h, sum_empty])
  have hsum := valuation_sum_eq_sup' w hS (f := fun a => z a ^ p) fun a ha b hb h h0 => by
    by_contra hab
    have hza : z a ≠ 0 := fun h' => h0 (by rw [h', zero_pow hp, map_zero])
    have hzb : z b ≠ 0 := by
      intro h'
      rw [h', zero_pow hp, map_zero] at h
      exact h0 h
    rw [map_pow, map_pow, pow_left_inj₀ zero_le zero_le hp] at h
    exact hV.valuation_ne hab (hz a ha) (hz b hb) hza hzb h
  obtain ⟨a, ha, hmax⟩ := exists_mem_eq_sup' hS fun a => w (z a ^ p)
  refine ⟨a, ha, fun h => hne ?_, ?_⟩
  · have h0 : w (∑ a ∈ S, z a ^ p) = 0 := by
      rw [hsum, hmax, h, zero_pow hp, map_zero]
    exact (Valuation.zero_iff w).1 h0
  · rw [hsum, hmax, map_pow]

end Grading

section Descent

variable {L Γ₀ G : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] [Zero G]
  (w : Valuation L Γ₀) {p : ℕ} [Fact p.Prime] [CharP L p]

omit [Zero G] [Fact p.Prime] [CharP L p] in
/-- The Hasse derivative of order `j` of `F + ∑_{a ∈ S} (C_a ^ p - C_a)` at `t` is `E + P`, with `E = F^[j](t) - ∑_{a ∈ S} C_a^[j](t)` and `P = ∑_{a ∈ S} ((C_a ^ p)^[j])(t)`. -/
theorem eval_hasseDeriv_descent (F : L[X]) (S : Finset G) (C : G → L[X]) (t : L) (j : ℕ) :
    (hasseDeriv j (F + ∑ a ∈ S, (C a ^ p - C a))).eval t =
      ((hasseDeriv j F).eval t - ∑ a ∈ S, (hasseDeriv j (C a)).eval t) +
        ∑ a ∈ S, (hasseDeriv j (C a ^ p)).eval t := by
  simp only [map_add, map_sum, map_sub, eval_add, eval_finsetSum, eval_sub, sum_sub_distrib]
  ring

omit [Zero G] in
/-- **The weights after the descent.** Let `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)`, let `m` be the weight of the index `1` of `F`, with `1 ≤ m`, and let `M(F) = {1}`. Assume that each weight `x` of each `C_a` has `x ^ p ≤ m`. Then each weight of `f₀` of an index `j ≥ 1` is at most `m`. For `j ≥ 2`, the weight of `E = F^[j](t) - ∑ C_a^[j](t)` is smaller than `m` if `1 < m`. -/
theorem endpointWeight_le_of_descent {t : L} {ℓ : Γ₀} (hℓ : ℓ ≠ 0) {F : L[X]} {S : Finset G}
    {C : G → L[X]} (hF : IsLinearlyDominant w t ℓ F)
    (hm : 1 ≤ endpointWeight w t ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight w t ℓ (C a) i ^ p ≤ endpointWeight w t ℓ F 1)
    {j : ℕ} (hj : 1 ≤ j) :
    endpointWeight w t ℓ (F + ∑ a ∈ S, (C a ^ p - C a)) j ≤ endpointWeight w t ℓ F 1 := by
  set m := endpointWeight w t ℓ F 1 with hmdef
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpos : 0 < ℓ ^ j := zero_lt_iff.2 (pow_ne_zero j hℓ)
  have hle : ∀ x : L, w x * ℓ ^ j ≤ m → w x ≤ m * (ℓ ^ j)⁻¹ := fun x h =>
    (le_mul_inv_iff₀ hpos).2 h
  rw [endpointWeight, eval_hasseDeriv_descent, ← le_mul_inv_iff₀ hpos]
  have hFj : w ((hasseDeriv j F).eval t) ≤ m * (ℓ ^ j)⁻¹ := by
    refine hle _ ?_
    rcases eq_or_lt_of_le hj with h | h
    · rw [← h]
      exact le_rfl
    · exact (hF j h).le
  have hCj : ∀ a ∈ S, w ((hasseDeriv j (C a)).eval t) ≤ m * (ℓ ^ j)⁻¹ := fun a ha =>
    hle _ (le_of_pow_le_of_one_le hp hm (hCw a ha j hj))
  have hPj : ∀ a ∈ S, w ((hasseDeriv j (C a ^ p)).eval t) ≤ m * (ℓ ^ j)⁻¹ := by
    intro a ha
    by_cases hpj : p ∣ j
    · obtain ⟨i, rfl⟩ := hpj
      have hi : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          omega
        · exact h
      refine hle _ ?_
      rw [hasseDeriv_mul_pow_char, eval_pow, map_pow, mul_comm p i, pow_mul, ← mul_pow]
      exact hCw a ha i hi
    · rw [hasseDeriv_pow_char_of_not_dvd _ hpj, eval_zero, map_zero]
      exact zero_le
  refine (Valuation.map_add w _ _).trans (max_le ?_ (Valuation.map_sum_le w hPj))
  exact (Valuation.map_sub w _ _).trans (max_le hFj (Valuation.map_sum_le w hCj))

/-- **The negative distance descent (kernel 11).** Let `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)`, where `S` does not contain the degree `0`, each `C_a` has its coefficients in the degree `a`, and `t` has the degree `0`. Let `M(F) = {1}`, and let `m`, the weight of the index `1` of `F`, satisfy `1 < m` (the case `μ' < 0`). Assume `hCw`, which bounds the weights of the components `C_a`, and `htie`, the tie theorem for `f₀`. Then `M(f₀) = {1}`, and the weight of the index `1` of `f₀` is `m`.

The hypothesis `hCw` comes from the exact Artin-Schreier distance and the distance formula (Level 1). The hypothesis `htie` is the tie theorem (Level 2a). -/
theorem isLinearlyDominant_of_negativeDescent {V : G → AddSubmonoid L} (hV : IsValueGrading w V)
    {t : L} (ht : t ∈ V 0) {ℓ : Γ₀} (hℓ : ℓ ≠ 0) {F f₀ : L[X]} {S : Finset G} (hS : (0 : G) ∉ S)
    {C : G → L[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀ = F + ∑ a ∈ S, (C a ^ p - C a)) (hF : IsLinearlyDominant w t ℓ F)
    (hm : 1 < endpointWeight w t ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight w t ℓ (C a) i ^ p ≤ endpointWeight w t ℓ F 1)
    (htie : ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight w t ℓ f₀ j ≤ endpointWeight w t ℓ f₀ 1) →
      endpointWeight w t ℓ f₀ J = endpointWeight w t ℓ f₀ 1 →
      ∃ y ∈ V 0, w ((hasseDeriv J f₀).eval t) = w y ^ p) :
    IsLinearlyDominant w t ℓ f₀ ∧ endpointWeight w t ℓ f₀ 1 = endpointWeight w t ℓ F 1 := by
  set m := endpointWeight w t ℓ F 1 with hmdef
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hm0 : m ≠ 0 := ne_of_gt (zero_lt_one.trans hm)
  have hCj : ∀ j, 1 ≤ j → ∀ a ∈ S, endpointWeight w t ℓ (C a) j < m := fun j hj a ha =>
    lt_of_pow_le_of_one_lt hp2 hm (hCw a ha j hj)
  -- The index `1`.
  have h1 : endpointWeight w t ℓ f₀ 1 = m := by
    have hpos : 0 < ℓ := zero_lt_iff.2 hℓ
    have hd : w ((hasseDeriv 1 F).eval t) ≠ 0 := by
      intro h
      rw [hmdef, endpointWeight, h, zero_mul] at hm0
      exact hm0 rfl
    have hlt : ∀ a ∈ S, w ((hasseDeriv 1 (C a)).eval t) < w ((hasseDeriv 1 F).eval t) := by
      intro a ha
      have h := hCj 1 le_rfl a ha
      rw [hmdef, endpointWeight, endpointWeight] at h
      exact lt_of_mul_lt_mul_right' h
    have hsum : w (∑ a ∈ S, (hasseDeriv 1 (C a)).eval t) < w ((hasseDeriv 1 F).eval t) :=
      Valuation.map_sum_lt w hd hlt
    have hP : ∑ a ∈ S, (hasseDeriv 1 (C a ^ p)).eval t = 0 := by
      refine sum_eq_zero fun a _ => ?_
      rw [hasseDeriv_pow_char_of_not_dvd _ (Nat.Prime.not_dvd_one Fact.out), eval_zero]
    rw [hf₀, endpointWeight, eval_hasseDeriv_descent, hP, add_zero,
      Valuation.map_sub_eq_of_lt_left w hsum, hmdef, endpointWeight]
  have hle : ∀ j, 1 ≤ j → endpointWeight w t ℓ f₀ j ≤ m := fun j hj => by
    rw [hf₀]
    exact endpointWeight_le_of_descent w hℓ hF hm.le hCw hj
  refine ⟨fun J hJ => ?_, h1⟩
  rw [h1]
  refine lt_of_le_of_ne (hle J (by omega)) fun hJm => ?_
  -- The indices `1` and `J` are both dominant.
  obtain ⟨y, hy, hwy⟩ := htie J hJ (fun j hj => h1 ▸ hle j hj) (hJm.trans h1.symm)
  have hpos : 0 < ℓ ^ J := zero_lt_iff.2 (pow_ne_zero J hℓ)
  set g := m * (ℓ ^ J)⁻¹ with hg
  have hg0 : g ≠ 0 := mul_ne_zero hm0 (inv_ne_zero (pow_ne_zero J hℓ))
  have hval : w ((hasseDeriv J f₀).eval t) = g := by
    rw [hg, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero J hℓ)]
    exact hJm
  -- The part `E` has a value smaller than `g`.
  set E := (hasseDeriv J F).eval t - ∑ a ∈ S, (hasseDeriv J (C a)).eval t with hE
  have hEg : w E < g := by
    have hFJ : w ((hasseDeriv J F).eval t) < g := (lt_mul_inv_iff₀ hpos).2 (hF J hJ)
    have hCJ : w (∑ a ∈ S, (hasseDeriv J (C a)).eval t) < g :=
      Valuation.map_sum_lt w hg0 fun a ha => (lt_mul_inv_iff₀ hpos).2 (hCj J (by omega) a ha)
    exact (Valuation.map_sub w _ _).trans_lt (max_lt hFJ hCJ)
  set P := ∑ a ∈ S, (hasseDeriv J (C a ^ p)).eval t with hPdef
  have hsplit : (hasseDeriv J f₀).eval t = E + P := by
    rw [hf₀, eval_hasseDeriv_descent]
  have hPval : w P = g := by
    have hPX : P = (hasseDeriv J f₀).eval t - E := by
      rw [hsplit]
      ring
    rw [hPX, Valuation.map_sub_eq_of_lt_left w (by rw [hval]; exact hEg), hval]
  by_cases hpJ : p ∣ J
  · obtain ⟨i, rfl⟩ := hpJ
    have hPi : P = ∑ a ∈ S, ((hasseDeriv i (C a)).eval t) ^ p := by
      rw [hPdef]
      refine sum_congr rfl fun a _ => ?_
      rw [hasseDeriv_mul_pow_char, eval_pow]
    have hP0 : P ≠ 0 := by
      intro h
      rw [h, map_zero] at hPval
      exact hg0 hPval.symm
    rw [hPi] at hP0 hPval
    obtain ⟨a, ha, hza, hwa⟩ := hV.exists_valuation_sum_pow_eq hp
      (fun a ha => hV.eval_hasseDeriv_mem ht (hC a ha) i) hP0
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, map_zero, zero_pow hp] at hwy
      exact hg0 (hval ▸ hwy)
    have heq : w ((hasseDeriv i (C a)).eval t) = w y := by
      rw [← pow_left_inj₀ zero_le zero_le hp, ← hwa, hPval, ← hval, hwy]
    exact hV.valuation_ne (fun h : a = 0 => hS (h ▸ ha)) (hV.eval_hasseDeriv_mem ht (hC a ha) i) hy
      hza hy0 heq
  · have hP : P = 0 := by
      rw [hPdef]
      refine sum_eq_zero fun a _ => ?_
      rw [hasseDeriv_pow_char_of_not_dvd _ hpJ, eval_zero]
    rw [hP, map_zero] at hPval
    exact hg0 hPval.symm

end Descent

end Singularity
