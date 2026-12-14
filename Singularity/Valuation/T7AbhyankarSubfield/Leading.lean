/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7GoodRings
import Singularity.Valuation.T7FreeRank
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.WellFoundedSet
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The leading vector over an Abhyankar subfield (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes the toric bookkeeping and the linear algebra of Theorem 11.54.3 and Corollary 11.54.4 of Volume 9 of the handbook, Section 11.54, "Abhyankar subfields and the tie line", and Exercise 4.

The chart of Theorem 11.54.3 has the parameters `Y = (u, y)` with values `e_i = ν(u_i)` and `δ = ν(y)`. An exponent `c ∈ ℤ ^ (m + 1)` is a function `Option (Fin m) → ℤ`: the coordinate `none` is the degree in `y`, and the coordinate `some i` belongs to `u_i`. The values `e` are a basis of `Γ_K`, so they are linearly independent over `ℤ`. The integer `d ≥ 1` is the least with `d δ ∈ Γ_K`, and `d δ = ∑ q_i e_i`.

## Main results

* `weight`, `r0`, `weight_r0`, `dvd_of_isLeast`, `weight_eq_zero_iff`, `weight_eq_iff`: Theorem 11.54.3, part 1. The kernel of `w` is `ℤ r₀` with `r₀ = (-q, d)`, and two exponents have the same value if and only if they differ by a multiple of `r₀`.
* `r0_primitive`, `castVec_r0_ne_zero`: `r₀` is primitive, so it is not `0` modulo `p`.
* `eq_of_weight_eq_of_last_eq`, `last_modEq_of_weight_eq`, `eq_add_smul_r0`: exponents of the same value have distinct last coordinates, these are congruent modulo `d`, and `g = c* + n_g r₀`.
* `weight_lt_of_lt`, `exists_min_weight`, `minimal_of_min_weight`, `exists_minimal_le`, `minimalSet_finite`, `theorem3_part1`: the least value on `N(f)` exists, `T ⊆ G`, and `G` is finite (the lemma of Dickson).
* `bracket_residue`, `span_mul_eq_of_isUnit`, `theorem3_part2_core`: the algebraic core of Theorem 11.54.3, part 2. The residue of the bracket is `Λ_K(f)`, and if `Λ_K(f) ≠ 0`, the components of `Y ^ (c*)` times the bracket generate the ideal `(Y ^ (c*))`.
* `eq_of_no_congruent`, `theorem3_part3`, `corollary4_shift`, `corollary4`: Theorem 11.54.3, part 3, and Corollary 11.54.4. If no two exponents have distinct congruent last coordinates, then `T = {c*}` and `Λ_K(f) = a_(c*) c* ≠ 0`.
* `theorem3_part4_formula`, `theorem3_part4_poly`, `linearIndependent_of_minor`, `theorem3_part4_indep`, `theorem3_part4_dep`, `theorem3_part4_pow`: Theorem 11.54.3, part 4. `Λ_K(f) = P(c_ζ) c* + c_ζ P'(c_ζ) r₀`, the two cases, and the `p`-th power case `Λ_K(f) = Q(c_ζ) ^ p c*`.
* `exercise4_example`: Exercise 4, a two-term example with `Λ = 0`.

## What is not proved

The geometry of Theorem 11.54.3 is not in Lean. This covers the regular local rings `R_K` of Lemma 11.54.1 and `R_0 = R_K[y]_(m, y)`, the expansion `f = ∑ a_c Y ^ c` in `k[[Y]]`, the fact that `N(f)` is not empty (from `df ≠ 0` and [Mat, Section 26]), the chart of Lemma 11.49.1, the faithful flatness of the completion, and Theorem 11.35.3. So this module does not prove that the step is unobstructed. It proves the toric bookkeeping of parts 1 and 3, the linear algebra of part 4, and the residue computation of part 2 in an arbitrary local ring. The coefficients `a_c` enter as a function on the exponents, and `N(f)` is the set of exponents with `a_c ≠ 0` and `c ∉ p ℕ ^ (m + 1)`.

The handbook gets the least value from "for each `M` only finitely many `c` have `w(c) ≤ M`". We use the lemma of Dickson instead. This is a change of proof, not a flaw.

## References

* Volume 9 of the handbook, Section 11.54, "Abhyankar subfields and the tie line".
-/

open Module Submodule Polynomial

namespace Singularity

namespace T7AbhyankarSubfield

/-! ### The weight and its kernel (Theorem 11.54.3, part 1) -/

section Weight

variable {m : ℕ} (e : Fin m → ℝ) (δ : ℝ)

/-- The weight `w(c) = c_y ν(y) + ∑_i c_i ν(u_i)` of an exponent `c ∈ ℤ ^ (m + 1)`. The coordinate `none` is the degree in `y`. -/
def weight (c : Option (Fin m) → ℤ) : ℝ :=
  (c none : ℝ) * δ + ∑ i, (c (some i) : ℝ) * e i

/-- The vector `r₀ = (-q, d)`: its coordinate at `y` is `d`, and at `u_i` it is `-q_i`. -/
def r0 (q : Fin m → ℤ) (d : ℕ) : Option (Fin m) → ℤ := fun o => o.elim (d : ℤ) (fun i => -q i)

@[simp] theorem r0_none (q : Fin m → ℤ) (d : ℕ) : r0 q d none = d := rfl

@[simp] theorem r0_some (q : Fin m → ℤ) (d : ℕ) (i : Fin m) : r0 q d (some i) = -q i := rfl

theorem weight_add (c c' : Option (Fin m) → ℤ) : weight e δ (c + c') = weight e δ c + weight e δ c' := by
  simp only [weight, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem weight_sub (c c' : Option (Fin m) → ℤ) : weight e δ (c - c') = weight e δ c - weight e δ c' := by
  simp only [weight, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem weight_smul (j : ℤ) (c : Option (Fin m) → ℤ) : weight e δ (j • c) = j * weight e δ c := by
  simp only [weight, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- The weight as one sum over the coordinates, with the weights `ω(none) = δ` and `ω(some i) = e_i`. -/
theorem weight_eq_sum (c : Option (Fin m) → ℤ) :
    weight e δ c = ∑ o, (c o : ℝ) * o.elim δ e := by
  rw [Fintype.sum_option]
  rfl

variable {e δ} {q : Fin m → ℤ} {d : ℕ}

/-- `w(r₀) = d δ - ∑ q_i e_i = 0`. -/
theorem weight_r0 (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i) : weight e δ (r0 q d) = 0 := by
  simp only [weight, r0_none, r0_some, Int.cast_natCast, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, hq]
  ring

/-- **The least multiple** (Volume 9 of the handbook, Section 11.54). Let `d ≥ 1` be the least integer with `d δ ∈ Γ`. Then each integer `j` with `j δ ∈ Γ` is a multiple of `d`. -/
theorem dvd_of_isLeast (Γ : AddSubgroup ℝ) (hd0 : 0 < d) (hdΓ : (d : ℝ) * δ ∈ Γ)
    (hleast : ∀ d' : ℕ, 0 < d' → (d' : ℝ) * δ ∈ Γ → d ≤ d') {j : ℤ} (hj : (j : ℝ) * δ ∈ Γ) :
    (d : ℤ) ∣ j := by
  have hd0' : (0 : ℤ) < d := by exact_mod_cast hd0
  set r := j % d with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hd0'.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ hd0'
  have hrΓ : (r : ℝ) * δ ∈ Γ := by
    have hjr : (r : ℝ) * δ = (j : ℝ) * δ - (j / d : ℤ) • ((d : ℝ) * δ) := by
      rw [zsmul_eq_mul]
      have := Int.emod_add_mul_ediv j d
      rw [← hr] at this
      have h' : (r : ℝ) = j - (d : ℤ) * (j / d : ℤ) := by
        rw [eq_sub_iff_add_eq]
        exact_mod_cast this
      rw [h']
      push_cast
      ring
    rw [hjr]
    exact Γ.sub_mem hj (Γ.zsmul_mem hdΓ _)
  by_cases hr' : r = 0
  · exact Int.dvd_of_emod_eq_zero hr'
  · exfalso
    have hpos : 0 < r.toNat := by omega
    have h := hleast r.toNat hpos (by
      have : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
        have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
        exact_mod_cast this
      rw [this]; exact hrΓ)
    omega

/-- **Theorem 11.54.3, part 1, the kernel of `w`** (Volume 9 of the handbook). Let `e` be linearly independent over `ℤ`, let `d δ = ∑ q_i e_i`, and let each integer `j` with `j δ ∈ Γ_K = ℤ e` be a multiple of `d`. Then `w(c) = 0` if and only if `c ∈ ℤ r₀`. -/
theorem weight_eq_zero_iff (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (c : Option (Fin m) → ℤ) :
    weight e δ c = 0 ↔ ∃ j : ℤ, c = j • r0 q d := by
  constructor
  · intro hw
    have hmem : (c none : ℝ) * δ ∈ span ℤ (Set.range e) := by
      have : (c none : ℝ) * δ = -∑ i, (c (some i) : ℝ) * e i := by
        unfold weight at hw; linarith
      rw [this]
      refine neg_mem (sum_mem fun i _ => ?_)
      rw [← zsmul_eq_mul]
      exact zsmul_mem (subset_span (Set.mem_range_self i)) _
    obtain ⟨j, hj⟩ := hmin _ hmem
    refine ⟨j, ?_⟩
    have hsum : ∑ i, ((j * q i + c (some i) : ℤ) : ℝ) * e i = 0 := by
      push_cast
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← hq]
      unfold weight at hw
      rw [hj] at hw
      push_cast at hw
      linear_combination hw
    have hind := Fintype.linearIndependent_iff.1 he (fun i => j * q i + c (some i))
      (by simpa [zsmul_eq_mul] using hsum)
    funext o
    cases o with
    | none => simp [hj, mul_comm]
    | some i =>
      have := hind i
      simp only [Pi.smul_apply, r0_some, smul_eq_mul]
      linarith
  · rintro ⟨j, rfl⟩
    rw [weight_smul, weight_r0 hq, mul_zero]

/-- **Theorem 11.54.3, part 1, the ties** (Volume 9 of the handbook). Two exponents have the same value if and only if they differ by a multiple of `r₀`. -/
theorem weight_eq_iff (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (c c' : Option (Fin m) → ℤ) :
    weight e δ c = weight e δ c' ↔ ∃ j : ℤ, c - c' = j • r0 q d := by
  rw [← weight_eq_zero_iff he hq hmin, weight_sub, sub_eq_zero]

/-- **Theorem 11.54.3, part 4, `r₀` is primitive** (Volume 9 of the handbook). No integer `n ≥ 2` divides all the coordinates of `r₀`. -/
theorem r0_primitive (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (hd : 0 < d) {n : ℕ}
    (hn : 2 ≤ n) : ¬ ((n : ℤ) ∣ d ∧ ∀ i, (n : ℤ) ∣ q i) := by
  rintro ⟨⟨d', hd'⟩, hq'⟩
  choose q' hq'' using hq'
  set s : Option (Fin m) → ℤ := fun o => o.elim d' (fun i => -q' i) with hs_def
  have hs : r0 q d = (n : ℤ) • s := by
    funext o
    cases o with
    | none => simp [s, hd']
    | some i => simp [s, hq'']
  have hws : weight e δ s = 0 := by
    have h := weight_r0 (e := e) hq
    rw [hs, weight_smul] at h
    have hn0 : ((n : ℤ) : ℝ) ≠ 0 := by norm_cast; omega
    exact (mul_eq_zero.1 h).resolve_left hn0
  obtain ⟨j, hj⟩ := (weight_eq_zero_iff he hq hmin s).1 hws
  have h := congrFun hs none
  rw [hj] at h
  simp only [r0_none, Pi.smul_apply, smul_eq_mul] at h
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : ((n : ℤ) * j - 1) * d = 0 := by linear_combination -h
  have h2 : (n : ℤ) * j = 1 := by
    have := (mul_eq_zero.1 h1).resolve_right hd0
    linarith
  have := Int.eq_one_of_mul_eq_one_right (by positivity) h2
  omega

/-- **Theorem 11.54.3, part 1, the same last coordinate** (Volume 9 of the handbook). Two exponents with the same value and the same last coordinate are equal. -/
theorem eq_of_weight_eq_of_last_eq (he : LinearIndependent ℤ e)
    (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (hd : 0 < d)
    {c c' : Option (Fin m) → ℤ} (hw : weight e δ c = weight e δ c') (h : c none = c' none) :
    c = c' := by
  obtain ⟨j, hj⟩ := (weight_eq_iff he hq hmin c c').1 hw
  have h1 : c none - c' none = j * d := by simpa using congrFun hj none
  rw [h, sub_self] at h1
  have hj0 : j = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exfalso; have : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
      exact this h
  rw [hj0, zero_smul, sub_eq_zero] at hj
  exact hj

/-- **Theorem 11.54.3, part 1, the congruence** (Volume 9 of the handbook). The last coordinates of two exponents with the same value are congruent modulo `d`. -/
theorem last_modEq_of_weight_eq (he : LinearIndependent ℤ e)
    (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j)
    {c c' : Option (Fin m) → ℤ} (hw : weight e δ c = weight e δ c') :
    c none ≡ c' none [ZMOD d] := by
  obtain ⟨j, hj⟩ := (weight_eq_iff he hq hmin c c').1 hw
  have h1 : c none - c' none = j * d := by simpa using congrFun hj none
  rw [Int.modEq_iff_dvd]
  exact ⟨-j, by linarith⟩

/-- **Theorem 11.54.3, part 1, the index `n_g`** (Volume 9 of the handbook). If `g` and `c*` have the same value, then `g = c* + n_g r₀` with `n_g = (g_y - c*_y) / d`. -/
theorem eq_add_smul_r0 (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (hd : 0 < d)
    {g c : Option (Fin m) → ℤ} (hw : weight e δ g = weight e δ c) :
    g = c + ((g none - c none) / d) • r0 q d := by
  obtain ⟨j, hj⟩ := (weight_eq_iff he hq hmin g c).1 hw
  have h1 : g none - c none = j * d := by simpa using congrFun hj none
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [h1, Int.mul_ediv_cancel _ hd0]
  exact sub_eq_iff_eq_add'.1 hj

/-- **Theorem 11.54.3, part 4, `r₀` modulo `p`** (Volume 9 of the handbook). In characteristic `p` the vector `r₀` is not `0`. -/
theorem castVec_r0_ne_zero (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (hd : 0 < d)
    {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    (fun o => ((r0 q d o : ℤ) : k)) ≠ 0 := by
  intro h
  apply r0_primitive he hq hmin hd hp.out.two_le
  refine ⟨?_, fun i => ?_⟩
  · have := congrFun h none
    simp only [r0_none, Pi.zero_apply] at this
    exact (CharP.intCast_eq_zero_iff k p _).1 this
  · have := congrFun h (some i)
    simp only [r0_some, Pi.zero_apply] at this
    exact dvd_neg.1 ((CharP.intCast_eq_zero_iff k p _).1 this)

end Weight

/-! ### Natural exponents and the least value (Theorem 11.54.3, part 1) -/

section Least

variable {m : ℕ} {e : Fin m → ℝ} {δ : ℝ}

/-- A natural exponent read as an integer exponent. -/
def toZ (c : Option (Fin m) → ℕ) : Option (Fin m) → ℤ := fun o => c o

theorem toZ_injective : Function.Injective (toZ (m := m)) := by
  intro c c' h
  funext o
  exact_mod_cast (show ((c o : ℕ) : ℤ) = c' o from congrFun h o)

/-- **Theorem 11.54.3, part 1, positive weights** (Volume 9 of the handbook). If all the values `ν(Y_j)` are positive, then `c < c'` for the order by components gives `w(c) < w(c')`. -/
theorem weight_lt_of_lt (hepos : ∀ i, 0 < e i) (hδ : 0 < δ) {c c' : Option (Fin m) → ℕ}
    (h : c < c') : weight e δ (toZ c) < weight e δ (toZ c') := by
  rw [weight_eq_sum, weight_eq_sum]
  have hω : ∀ o : Option (Fin m), 0 < o.elim δ e := by
    intro o; cases o with
    | none => exact hδ
    | some i => exact hepos i
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  apply Finset.sum_lt_sum
  · intro o _
    simp only [toZ, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle o) (hω o).le
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [toZ, Int.cast_natCast]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) (hω i)

theorem weight_le_of_le (hepos : ∀ i, 0 < e i) (hδ : 0 < δ) {c c' : Option (Fin m) → ℕ}
    (h : c ≤ c') : weight e δ (toZ c) ≤ weight e δ (toZ c') := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact (weight_lt_of_lt hepos hδ h).le

/-- **Theorem 11.54.3, part 1, the least value** (Volume 9 of the handbook). If all the values `ν(Y_j)` are positive, then each nonempty set `N ⊆ ℕ ^ (m + 1)` has an element of least value. We use the lemma of Dickson: `N` is partially well ordered, so its image under the monotone map `w` is well founded. -/
theorem exists_min_weight (hepos : ∀ i, 0 < e i) (hδ : 0 < δ) (N : Set (Option (Fin m) → ℕ))
    (hN : N.Nonempty) : ∃ c ∈ N, ∀ c' ∈ N, weight e δ (toZ c) ≤ weight e δ (toZ c') := by
  have hpwo : N.IsPWO := Set.isPWO_of_wellQuasiOrderedLE N
  have hmono : Monotone (fun c => weight e δ (toZ c)) := fun c c' h => weight_le_of_le hepos hδ h
  have hwf := (hpwo.image_of_monotone hmono).isWF
  have hne : ((fun c => weight e δ (toZ c)) '' N).Nonempty := hN.image _
  obtain ⟨c, hc, hcw⟩ := hwf.min_mem hne
  refine ⟨c, hc, fun c' hc' => ?_⟩
  calc weight e δ (toZ c) = hwf.min hne := hcw
    _ ≤ weight e δ (toZ c') := hwf.min_le hne ⟨c', hc', rfl⟩

/-- **Theorem 11.54.3, part 1, `T ⊆ G`** (Volume 9 of the handbook). An element of `N` of least value is a minimal element of `N` for the order by components. -/
theorem minimal_of_min_weight (hepos : ∀ i, 0 < e i) (hδ : 0 < δ) {N : Set (Option (Fin m) → ℕ)}
    {c : Option (Fin m) → ℕ} (hmin : ∀ c' ∈ N, weight e δ (toZ c) ≤ weight e δ (toZ c')) :
    ∀ c' ∈ N, c' ≤ c → c' = c := by
  intro c' hc' hle
  by_contra hne
  have := weight_lt_of_lt hepos hδ (lt_of_le_of_ne hle hne)
  linarith [hmin c' hc']

/-- The set `G` of the minimal elements of `N` for the order by components. -/
def minimalSet (N : Set (Option (Fin m) → ℕ)) : Set (Option (Fin m) → ℕ) :=
  {g | g ∈ N ∧ ∀ c ∈ N, c ≤ g → c = g}

/-- **Theorem 11.54.3, part 2, the choice `g(c)`** (Volume 9 of the handbook). Each element of `N` is at least some minimal element of `N`. -/
theorem exists_minimal_le (N : Set (Option (Fin m) → ℕ)) {c : Option (Fin m) → ℕ} (hc : c ∈ N) :
    ∃ g ∈ minimalSet N, g ≤ c := by
  have hS : ({x | x ∈ N ∧ x ≤ c} : Set (Option (Fin m) → ℕ)).IsWF :=
    (Set.isPWO_of_wellQuasiOrderedLE _).isWF
  have hn : ({x | x ∈ N ∧ x ≤ c} : Set (Option (Fin m) → ℕ)).Nonempty := ⟨c, hc, le_rfl⟩
  obtain ⟨hgN, hgc⟩ := hS.min_mem hn
  refine ⟨hS.min hn, ⟨hgN, fun c' hc' hle => ?_⟩, hgc⟩
  by_contra hne
  exact hS.not_lt_min hn ⟨hc', hle.trans hgc⟩ (lt_of_le_of_ne hle hne)

/-- **Theorem 11.54.3, part 1, `G` is finite** (Volume 9 of the handbook). The set of the minimal elements of `N ⊆ ℕ ^ (m + 1)` is finite, by the lemma of Dickson: it is an antichain in a partially well ordered set. -/
theorem minimalSet_finite (N : Set (Option (Fin m) → ℕ)) : (minimalSet N).Finite := by
  refine IsAntichain.finite_of_partiallyWellOrderedOn ?_
    (Set.isPWO_of_wellQuasiOrderedLE (minimalSet N))
  intro a ha b hb hab hle
  exact hab (hb.2 a ha.1 hle)

/-- The set `N(f)` of the exponents `c` with `a_c ≠ 0` and `c ∉ p ℕ ^ (m + 1)`. -/
def supportN {k : Type*} [Zero k] (a : (Option (Fin m) → ℕ) → k) (p : ℕ) :
    Set (Option (Fin m) → ℕ) :=
  {c | a c ≠ 0 ∧ ∃ o, ¬ p ∣ c o}

variable {q : Fin m → ℤ} {d : ℕ}

/-- **Theorem 11.54.3, part 1** (Volume 9 of the handbook). Let the values `ν(Y_j)` be positive, let `e` be linearly independent over `ℤ`, let `d δ = ∑ q_i e_i`, and let each integer `j` with `j δ ∈ ℤ e` be a multiple of `d`. Let `N(f)` be nonempty (this comes from `f ∉ E ^ p` and [Mat, Section 26], which are not in Lean). Then there is `c* ∈ N(f)` of least value, the set `T` of the elements of least value lies in the set `G` of the minimal elements, `G` is finite, and two elements of `T` with the same last coordinate are equal, and their last coordinates are congruent modulo `d`. -/
theorem theorem3_part1 (he : LinearIndependent ℤ e) (hepos : ∀ i, 0 < e i) (hδ : 0 < δ)
    (hd : 0 < d) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j)
    {k : Type*} [Zero k] (a : (Option (Fin m) → ℕ) → k) (p : ℕ) (hN : (supportN a p).Nonempty) :
    ∃ cs ∈ supportN a p, (∀ c ∈ supportN a p, weight e δ (toZ cs) ≤ weight e δ (toZ c)) ∧
      {c | c ∈ supportN a p ∧ weight e δ (toZ c) = weight e δ (toZ cs)} ⊆
        minimalSet (supportN a p) ∧
      (minimalSet (supportN a p)).Finite ∧
      ∀ g ∈ supportN a p, ∀ g' ∈ supportN a p, weight e δ (toZ g) = weight e δ (toZ g') →
        (g none = g' none → g = g') ∧ ((g none : ℤ) ≡ g' none [ZMOD d]) := by
  obtain ⟨cs, hcs, hmin'⟩ := exists_min_weight hepos hδ _ hN
  refine ⟨cs, hcs, hmin', ?_, minimalSet_finite _, ?_⟩
  · rintro c ⟨hc, hcw⟩
    refine ⟨hc, minimal_of_min_weight hepos hδ (fun c' hc' => ?_)⟩
    rw [hcw]; exact hmin' c' hc'
  · intro g _ g' _ hw
    refine ⟨fun h => toZ_injective (eq_of_weight_eq_of_last_eq he hq hmin hd hw ?_), ?_⟩
    · simp [toZ, h]
    · exact last_modEq_of_weight_eq he hq hmin hw

end Least

/-! ### The leading vector (Theorem 11.54.3, parts 3 and 4) -/

section LeadingVector

variable {m : ℕ} {e : Fin m → ℝ} {δ : ℝ} {q : Fin m → ℤ} {d : ℕ}

/-- An integer vector read in `k ^ (m + 1)`. -/
def castVec {k : Type*} [Ring k] (c : Option (Fin m) → ℤ) : Option (Fin m) → k := fun o => (c o : k)

theorem castVec_add_smul {k : Type*} [Ring k] (c r : Option (Fin m) → ℤ) (j : ℤ) :
    castVec (k := k) (c + j • r) = castVec c + (j : k) • castVec r := by
  funext o
  simp [castVec]

/-- **Theorem 11.54.3, part 4, the formula** (Volume 9 of the handbook). Let `g = c* + n_g r₀` for each `g ∈ T`. Then `Λ_K(f) = ∑_(g ∈ T) a_g c ^ (n_g) g = P(c) c* + c P'(c) r₀`, where `P(c) = ∑ a_g c ^ (n_g)` and `c P'(c) = ∑ a_g n_g c ^ (n_g)` for the Laurent polynomial `P`. This uses `T7GoodRings.leading_vector_formula`. -/
theorem theorem3_part4_formula {k : Type*} [Field k] (T : Finset (Option (Fin m) → ℕ))
    (a : (Option (Fin m) → ℕ) → k) (cs : Option (Fin m) → ℕ) (n : (Option (Fin m) → ℕ) → ℤ)
    (hT : ∀ g ∈ T, toZ g = toZ cs + n g • r0 q d) (c : k) :
    ∑ g ∈ T, (a g * c ^ n g) • castVec (k := k) (toZ g) =
      (∑ g ∈ T, a g * c ^ n g) • castVec (toZ cs) +
        (∑ g ∈ T, a g * (n g : k) * c ^ n g) • castVec (r0 q d) := by
  rw [Finset.sum_congr rfl fun g hg => by rw [hT g hg, castVec_add_smul]]
  exact T7GoodRings.leading_vector_formula T a n c _ _

/-- **Theorem 11.54.3, part 1, the indices** (Volume 9 of the handbook). If `g` and `c*` have the same value and `c*_y ≤ g_y`, then `g = c* + ν r₀` for a natural number `ν`. So for `c*` with the least last coordinate in `T`, the polynomial `P` lies in `k[X]`. -/
theorem exists_nat_index (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (hd : 0 < d)
    {g cs : Option (Fin m) → ℕ} (hw : weight e δ (toZ g) = weight e δ (toZ cs))
    (hle : cs none ≤ g none) : ∃ ν : ℕ, toZ g = toZ cs + (ν : ℤ) • r0 q d := by
  have h := eq_add_smul_r0 he hq hmin hd hw
  have hnn : 0 ≤ (toZ g none - toZ cs none) / (d : ℤ) := by
    apply Int.ediv_nonneg _ (by positivity)
    simp only [toZ]; omega
  refine ⟨((toZ g none - toZ cs none) / (d : ℤ)).toNat, ?_⟩
  rw [Int.toNat_of_nonneg hnn]
  exact h

/-- **Theorem 11.54.3, part 4, with a polynomial** (Volume 9 of the handbook). Let `g = c* + ν_g r₀` with `ν_g ∈ ℕ` for `g ∈ T`, and put `P = ∑_(g ∈ T) a_g X ^ (ν_g) ∈ k[X]`. Then `Λ_K(f) = P(c) c* + c P'(c) r₀`. -/
theorem theorem3_part4_poly {k : Type*} [Field k] (T : Finset (Option (Fin m) → ℕ))
    (a : (Option (Fin m) → ℕ) → k) (cs : Option (Fin m) → ℕ) (ν : (Option (Fin m) → ℕ) → ℕ)
    (hT : ∀ g ∈ T, toZ g = toZ cs + (ν g : ℤ) • r0 q d) (c : k) :
    ∑ g ∈ T, (a g * c ^ ν g) • castVec (k := k) (toZ g) =
      (∑ g ∈ T, C (a g) * X ^ ν g).eval c • castVec (toZ cs) +
        (c * (derivative (∑ g ∈ T, C (a g) * X ^ ν g)).eval c) • castVec (r0 q d) := by
  obtain ⟨h1, h2⟩ := T7GoodRings.eval_sum_monomial T a ν c
  rw [h1, h2]
  have := theorem3_part4_formula T a cs (fun g => (ν g : ℤ)) hT c
  simp only [zpow_natCast, Int.cast_natCast] at this
  exact this

/-- **Theorem 11.54.3, part 4, independence modulo `p`** (Volume 9 of the handbook). If a `2 × 2` minor of the integer vectors `v` and `r` is not divisible by `p`, then `v` and `r` stay linearly independent in `k ^ (m + 1)` for a field `k` of characteristic `p`. -/
theorem linearIndependent_of_minor {k : Type*} [Field k] (p : ℕ) [CharP k p]
    (v r : Option (Fin m) → ℤ) (o o' : Option (Fin m))
    (h : ¬ (p : ℤ) ∣ v o * r o' - v o' * r o) :
    LinearIndependent k ![castVec (k := k) v, castVec r] := by
  have hD : ((v o * r o' - v o' * r o : ℤ) : k) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff k p]
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h1 := congrFun hst o
  have h2 := congrFun hst o'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, castVec, Pi.zero_apply] at h1 h2
  push_cast at hD
  constructor
  · have : s * ((v o : k) * r o' - v o' * r o) = 0 := by
      linear_combination (r o' : k) * h1 - (r o : k) * h2
    exact (mul_eq_zero.1 this).resolve_right hD
  · have : t * ((v o : k) * r o' - v o' * r o) = 0 := by
      linear_combination (v o : k) * h2 - (v o' : k) * h1
    exact (mul_eq_zero.1 this).resolve_right hD

/-- `P ≠ 0`: its coefficient at `X ^ 0` is `a_(c*) ≠ 0`. -/
theorem poly_ne_zero {k : Type*} [Field k] (hd : 0 < d) (T : Finset (Option (Fin m) → ℕ))
    (a : (Option (Fin m) → ℕ) → k) (cs : Option (Fin m) → ℕ) (ν : (Option (Fin m) → ℕ) → ℕ)
    (hT : ∀ g ∈ T, toZ g = toZ cs + (ν g : ℤ) • r0 q d) (hcs : cs ∈ T) (ha : a cs ≠ 0) :
    (∑ g ∈ T, C (a g) * X ^ ν g) ≠ 0 := by
  have hν : ∀ g ∈ T, ν g = 0 → g = cs := by
    intro g hg h0
    apply toZ_injective
    rw [hT g hg, h0]
    simp
  have hνcs : ν cs = 0 := by
    have h := congrFun (hT cs hcs) none
    simp only [Pi.add_apply, Pi.smul_apply, r0_none, smul_eq_mul] at h
    have h' : (ν cs : ℤ) * d = 0 := by linarith
    rcases mul_eq_zero.1 h' with h | h
    · exact_mod_cast h
    · omega
  intro h0
  have hc := congrArg (fun P => coeff P 0) h0
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single cs] at hc
  · simp [hνcs] at hc
    exact ha hc
  · intro g hg hne
    rw [ite_eq_right_iff]
    intro h
    exact absurd (hν g hg h.symm) hne
  · intro h; exact absurd hcs h

/-- **Theorem 11.54.3, part 4, the independent case** (Volume 9 of the handbook). Let `g = c* + ν_g r₀` for `g ∈ T`, with `c* ∈ T` and `a_(c*) ≠ 0`, let `c ≠ 0`, and let `c*` and `r₀` be linearly independent in `k ^ (m + 1)`. Then `Λ_K(f) = 0` if and only if `c` is a root of `P` of multiplicity at least `2`. -/
theorem theorem3_part4_indep {k : Type*} [Field k] (hd : 0 < d) (T : Finset (Option (Fin m) → ℕ))
    (a : (Option (Fin m) → ℕ) → k) (cs : Option (Fin m) → ℕ) (ν : (Option (Fin m) → ℕ) → ℕ)
    (hT : ∀ g ∈ T, toZ g = toZ cs + (ν g : ℤ) • r0 q d) (hcs : cs ∈ T) (ha : a cs ≠ 0) {c : k}
    (hc : c ≠ 0) (hind : LinearIndependent k ![castVec (k := k) (toZ cs), castVec (r0 q d)]) :
    ∑ g ∈ T, (a g * c ^ ν g) • castVec (k := k) (toZ g) = 0 ↔
      1 < (∑ g ∈ T, C (a g) * X ^ ν g).rootMultiplicity c := by
  rw [theorem3_part4_poly T a cs ν hT c]
  exact T7GoodRings.leading_vector_eq_zero_iff_indep (poly_ne_zero hd T a cs ν hT hcs ha) hc hind

/-- **Theorem 11.54.3, part 4, the dependent case** (Volume 9 of the handbook). Let `g = c* + ν_g r₀` for `g ∈ T`, let `c ≠ 0`, let `r₀ ≠ 0` in `k ^ (m + 1)`, and let `c* = l r₀` in `k ^ (m + 1)`. Then `Λ_K(f) = 0` if and only if `(X ^ l P)'(c) = 0`. -/
theorem theorem3_part4_dep {k : Type*} [Field k] (T : Finset (Option (Fin m) → ℕ))
    (a : (Option (Fin m) → ℕ) → k) (cs : Option (Fin m) → ℕ) (ν : (Option (Fin m) → ℕ) → ℕ)
    (hT : ∀ g ∈ T, toZ g = toZ cs + (ν g : ℤ) • r0 q d) {c : k} (hc : c ≠ 0)
    (hr : castVec (k := k) (r0 q d) ≠ 0) (l : ℕ)
    (hdep : castVec (k := k) (toZ cs) = (l : k) • castVec (r0 q d)) :
    ∑ g ∈ T, (a g * c ^ ν g) • castVec (k := k) (toZ g) = 0 ↔
      (derivative (X ^ l * ∑ g ∈ T, C (a g) * X ^ ν g)).eval c = 0 := by
  rw [theorem3_part4_poly T a cs ν hT c, hdep]
  exact T7GoodRings.leading_vector_eq_zero_iff_dep _ hc hr l

/-- **Theorem 11.54.3, part 4, the `p`-th power case** (Volume 9 of the handbook). Let `k` be perfect of characteristic `p`, let `g = c* + n_g r₀` for `g ∈ T`, and let each `n_g` lie in `p ℤ`. Then `Λ_K(f) = Q(c) ^ p c*` with `Q(c) = ∑ a_g ^ (1 / p) c ^ (n_g / p)`, so `P = Q ^ p` and `Λ_K(f) = 0` if and only if `Q(c) = 0` (when `c* ≠ 0`). -/
theorem theorem3_part4_pow {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (T : Finset (Option (Fin m) → ℕ)) (a : (Option (Fin m) → ℕ) → k)
    (cs : Option (Fin m) → ℕ) (n : (Option (Fin m) → ℕ) → ℤ)
    (hT : ∀ g ∈ T, toZ g = toZ cs + n g • r0 q d) (hpn : ∀ g ∈ T, (p : ℤ) ∣ n g) (c : k) :
    ∑ g ∈ T, (a g * c ^ n g) • castVec (k := k) (toZ g) =
      (∑ g ∈ T, (frobeniusEquiv k p).symm (a g) * c ^ (n g / p)) ^ p • castVec (toZ cs) := by
  rw [theorem3_part4_formula T a cs n hT c]
  have h2 : ∑ g ∈ T, a g * (n g : k) * c ^ n g = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [(CharP.intCast_eq_zero_iff k p _).2 (hpn g hg), mul_zero, zero_mul]
  have h1 : ∑ g ∈ T, a g * c ^ n g = (∑ g ∈ T, (frobeniusEquiv k p).symm (a g) * c ^ (n g / p)) ^ p := by
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [mul_pow, frobeniusEquiv_symm_pow_p, ← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hpn g hg)]
  rw [h2, zero_smul, add_zero, h1]

/-- **Theorem 11.54.3, part 3, one exponent per value** (Volume 9 of the handbook). If no two elements of `N` have distinct last coordinates that are congruent modulo `d`, then two elements of `N` with the same value are equal. So `T = {c*}`. -/
theorem eq_of_no_congruent (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (hd : 0 < d)
    {N : Set (Option (Fin m) → ℕ)}
    (hN : ∀ c ∈ N, ∀ c' ∈ N, c none ≠ c' none → ¬ ((c none : ℤ) ≡ c' none [ZMOD d]))
    {g g' : Option (Fin m) → ℕ} (hg : g ∈ N) (hg' : g' ∈ N)
    (hw : weight e δ (toZ g) = weight e δ (toZ g')) : g = g' := by
  by_cases h : g none = g' none
  · exact toZ_injective (eq_of_weight_eq_of_last_eq he hq hmin hd hw (by simp [toZ, h]))
  · exact absurd (last_modEq_of_weight_eq he hq hmin hw) (hN g hg g' hg' h)

/-- **Theorem 11.54.3, part 3, `Λ_K(f) ≠ 0`** (Volume 9 of the handbook). Let `c* ∈ N(f)`, so `a_(c*) ≠ 0` and `c* ∉ p ℕ ^ (m + 1)`. In characteristic `p` the leading vector `a_(c*) c*` of `T = {c*}` is not `0`. -/
theorem theorem3_part3 {k : Type*} [Field k] (p : ℕ) [CharP k p] (a : (Option (Fin m) → ℕ) → k)
    {cs : Option (Fin m) → ℕ} (hcs : cs ∈ supportN a p) (c : k) :
    ∑ g ∈ ({cs} : Finset _), (a g * c ^ (0 : ℤ)) • castVec (k := k) (toZ g) ≠ 0 ∧
      ∑ g ∈ ({cs} : Finset _), (a g * c ^ (0 : ℤ)) • castVec (k := k) (toZ g) =
        a cs • castVec (toZ cs) := by
  have heq : ∑ g ∈ ({cs} : Finset _), (a g * c ^ (0 : ℤ)) • castVec (k := k) (toZ g) =
      a cs • castVec (toZ cs) := by
    simp
  refine ⟨?_, heq⟩
  rw [heq]
  obtain ⟨ha, o, ho⟩ := hcs
  intro h0
  have h := congrFun h0 o
  simp only [Pi.smul_apply, smul_eq_mul, castVec, toZ, Int.cast_natCast, Pi.zero_apply,
    mul_eq_zero] at h
  rcases h with h | h
  · exact ha h
  · exact ho ((CharP.cast_eq_zero_iff k p _).1 h)

/-- **Corollary 11.54.4, the shift** (Volume 9 of the handbook). For `j ∈ ℤ` and `p ≥ 1` there is `j' ∈ ℕ` with `j + p j' ≥ 0`. So `f = h ^ p y ^ (p j') g y ^ j` lies in `(𝒪_ν ∩ K)[y]` and has the single degree `j + p j'` in `y`. -/
theorem corollary4_shift (j : ℤ) {p : ℕ} (hp : 1 ≤ p) : ∃ j' : ℕ, 0 ≤ j + p * j' := by
  refine ⟨j.natAbs, ?_⟩
  have h1 : (j.natAbs : ℤ) ≤ p * j.natAbs := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp
    have h0 : (0 : ℤ) ≤ j.natAbs := by positivity
    nlinarith
  have h2 : -j ≤ (j.natAbs : ℤ) := by omega
  linarith

/-- **Corollary 11.54.4** (Volume 9 of the handbook). Let all the elements of `N(f)` have the same last coordinate `β`. This is the case of `f = y ^ β g` with `g ∈ R_K`. Then each `c ∈ N(f)` of least value is the only element of `T`, and the leading vector `a_c c` is not `0`. With Theorem 11.54.3, part 2, which is not in Lean, the step is unobstructed. -/
theorem corollary4 (he : LinearIndependent ℤ e) (hq : (d : ℝ) * δ = ∑ i, (q i : ℝ) * e i)
    (hmin : ∀ j : ℤ, (j : ℝ) * δ ∈ span ℤ (Set.range e) → (d : ℤ) ∣ j) (hd : 0 < d)
    {k : Type*} [Field k] (p : ℕ) [CharP k p] (a : (Option (Fin m) → ℕ) → k) (β : ℕ)
    (hβ : ∀ c ∈ supportN a p, c none = β) {cs : Option (Fin m) → ℕ} (hcs : cs ∈ supportN a p) :
    (∀ g ∈ supportN a p, weight e δ (toZ g) = weight e δ (toZ cs) → g = cs) ∧
      a cs • castVec (k := k) (toZ cs) ≠ 0 := by
  refine ⟨fun g hg hw => eq_of_no_congruent he hq hmin hd ?_ hg hcs hw, ?_⟩
  · intro c hc c' hc' hne
    exact absurd ((hβ c hc).trans (hβ c' hc').symm) hne
  · have := (theorem3_part3 p a hcs 1).1
    rwa [(theorem3_part3 p a hcs 1).2] at this

/-- **Exercise 4, a two-term example** (Volume 9 of the handbook). In characteristic `p` the two terms `a₁ = -c ^ p` with `n₁ = 0` and `a₂ = 1` with `n₂ = p` give `∑_j a_j c ^ (n_j) (c* + n_j r₀) = 0`, for all vectors `c*` and `r₀`. Here `P = X ^ p - c ^ p` (`T7GoodRings.exercise5_example`). -/
theorem exercise4_example {k N : Type*} [Field k] [AddCommGroup N] [Module k N] (p : ℕ)
    [CharP k p] (c : k) (v r : N) :
    (-c ^ p * c ^ 0) • (v + ((0 : ℕ) : k) • r) + (1 * c ^ p) • (v + (p : k) • r) = 0 := by
  rw [CharP.cast_eq_zero k p, Nat.cast_zero, zero_smul, add_zero, pow_zero, mul_one, one_mul,
    neg_smul, neg_add_cancel]

end LeadingVector

/-! ### The residue of the bracket (Theorem 11.54.3, part 2) -/

section Bracket

variable {R : Type*} [CommRing R] [IsLocalRing R] {ι : Type*} [DecidableEq ι]

/-- **Theorem 11.54.3, part 2, the residue** (Volume 9 of the handbook). In a local ring `R` (the completion `R̂'` of the chart), let `M_g` lie in the maximal ideal for `g ∈ G \ T` (these are the monomials `Y ^ (g - c*)` of positive value). Then the residue of the component `∑_(g ∈ T) ζ ^ (ν_g) ψ_g + ∑_(g ∈ G \ T) M_g ψ_g` is `∑_(g ∈ T) c_ζ ^ (ν_g) ψ̄_g`. -/
theorem bracket_residue (G T : Finset ι) (ψ : ι → R) (ζ : R) (ν : ι → ℕ) (M : ι → R)
    (hM : ∀ g ∈ G \ T, M g ∈ IsLocalRing.maximalIdeal R) :
    IsLocalRing.residue R (∑ g ∈ T, ζ ^ ν g * ψ g + ∑ g ∈ G \ T, M g * ψ g) =
      ∑ g ∈ T, IsLocalRing.residue R ζ ^ ν g * IsLocalRing.residue R (ψ g) := by
  rw [map_add, map_sum, map_sum]
  have h0 : ∑ g ∈ G \ T, IsLocalRing.residue R (M g * ψ g) = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [map_mul, (IsLocalRing.residue_eq_zero_iff _).2 (hM g hg), zero_mul]
  rw [h0, add_zero]
  simp only [map_mul, map_pow]

/-- If one of the elements `b_i` is a unit, then the elements `x b_i` generate the ideal `(x)`. -/
theorem span_mul_eq_of_isUnit {S : Type*} [CommRing S] {ι : Type*} (x : S) (b : ι → S) (j : ι)
    (hj : IsUnit (b j)) : Ideal.span (Set.range fun i => x * b i) = Ideal.span {x} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : x * b j * ↑hj.unit⁻¹ ∈ Ideal.span (Set.range fun i => x * b i) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
    rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at hmem

/-- **Theorem 11.54.3, part 2, the algebraic core** (Volume 9 of the handbook). Let `R` be a local ring (the completion `R̂'`), let `M_g` lie in the maximal ideal for `g ∈ G \ T`, and let the residues of the components of `ψ_g` be `a_g g` for `g ∈ T`. Let `B_j = ∑_(g ∈ T) ζ ^ (ν_g) ψ_(g j) + ∑_(g ∈ G \ T) M_g ψ_(g j)` be the bracket. Then the residue of `B_j` is the component `Λ_j = ∑_(g ∈ T) a_g c_ζ ^ (ν_g) g_j` of the leading vector, and if `Λ_j ≠ 0` for one `j`, the components `Y B_j` generate the ideal `(Y)`, that is, `J_D(f) R̂' = Y ^ (c*) R̂'`. The descent to `R'`, Lemma 11.49.1 and Theorem 11.35.3 are not in Lean. -/
theorem theorem3_part2_core {κ : Type*} (G T : Finset ι) (ψ : ι → κ → R) (ζ : R) (ν : ι → ℕ)
    (M : ι → R) (hM : ∀ g ∈ G \ T, M g ∈ IsLocalRing.maximalIdeal R)
    (a : ι → IsLocalRing.ResidueField R) (w : ι → κ → IsLocalRing.ResidueField R)
    (hψ : ∀ g ∈ T, ∀ j, IsLocalRing.residue R (ψ g j) = a g * w g j) (Y : R) (j₀ : κ)
    (hΛ : ∑ g ∈ T, a g * IsLocalRing.residue R ζ ^ ν g * w g j₀ ≠ 0) :
    (∀ j, IsLocalRing.residue R (∑ g ∈ T, ζ ^ ν g * ψ g j + ∑ g ∈ G \ T, M g * ψ g j) =
      ∑ g ∈ T, a g * IsLocalRing.residue R ζ ^ ν g * w g j) ∧
    Ideal.span (Set.range fun j => Y * (∑ g ∈ T, ζ ^ ν g * ψ g j + ∑ g ∈ G \ T, M g * ψ g j)) =
      Ideal.span {Y} := by
  have hres : ∀ j, IsLocalRing.residue R (∑ g ∈ T, ζ ^ ν g * ψ g j + ∑ g ∈ G \ T, M g * ψ g j) =
      ∑ g ∈ T, a g * IsLocalRing.residue R ζ ^ ν g * w g j := by
    intro j
    rw [bracket_residue G T (fun g => ψ g j) ζ ν M hM]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hψ g hg j]
    ring
  refine ⟨hres, span_mul_eq_of_isUnit Y _ j₀ ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hres j₀]
  exact hΛ

end Bracket

end T7AbhyankarSubfield

end Singularity
