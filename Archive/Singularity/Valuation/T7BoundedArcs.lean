/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7ToricStep
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Bounded arcs and the toric process (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic and combinatorial core of Section 11.45 of Volume 9 of the handbook, "Bounded arcs and the toric process". It uses the leading lines, the kinds and the degenerate lines of `Singularity.Valuation.T7LeadingLine` and `Singularity.Valuation.T7NewtonHeight`, and the chain charts of `Singularity.Valuation.T7ToricStep`.

## The model

An element of `k[x^{±1}, t]` is an element of the monoid algebra `k[(κ → ℤ) × ℕ]`, with `m = card κ`. The map `π` (`piPart`) removes the terms whose exponents lie in `p ℤ ^ (m + 1)`. The arc has the exponents `n_j` and the residues `c_j`, and `M_j = n_0 + ... + n_{j-1}` (`arcM`). The Taylor polynomial `Ψ_j = F₀(x, ψ_{<j} + x ^ {M_j} T)` is `taylorPoly`, and the formal toric process `F_{j+1} = (c_j + t_{j+1}) ^ {p N_j} F_j'(x, x ^ {n_j} (c_j + t_{j+1}))` is `toricSeq`. The weight `w_{1,j}` of the chart `j` is `rowWeight w (w n_j)`. To use the leading lines and the degenerate lines of the earlier modules, `lineData` and `lineCoeff` move the exponents to `Option κ → ℤ`, with the index `none` for `t`.

## Main results

* `piPart_toricSeq` (Lemma 11.45.1, part 1): the normal form `F_j' = U_j ^ p π(Ψ_j)`, with the unit factor `U_j` (`unitSeq`).
* `isUnitForm_unitSeq` (Lemma 11.45.1, part 2): `U_j` has the constant term `u_j = ∏_{i < j} c_i ^ {N_i}`, and its other terms have a positive value for `w_{1,j}`.
* `leadingLine_piPart_toricSeq`, `coeff_piPart_toricSeq`, `isDegenerate_toricSeq_iff` and `toricSeq_indep` (Lemma 11.45.1, part 3): `F_j'` and `π(Ψ_j)` have the same leading line, the coefficients on it differ by the factor `u_j ^ p`, and one is degenerate for a residue if and only if the other is. So the leading line, the kind, the height and the nondegeneracy do not depend on the `N_i`.
* `height_toricSeq_le` and `suppIn_toricSeq_iff` (Lemma 11.45.1, part 4): `h_j ≤ deg_t F₀`, and `F_j ∈ k[x^{±p}, t_j^p]` if and only if `π(Ψ_j) = 0`.
* `piPart_mul`, `suppIn_isLat_substT` and `piPart_substT_piPart` (Exercise 1).
* `coeff_taylorPoly_of_le`, `leadingLine_piPart_toricSeq_eq` and `not_isDegenerate_toricSeq` (Theorem 11.45.2): the terms of the row `0` of `Ψ_j` of a value less than `γ_j` do not change with `j`. If the initial exponent `Ê` of `π(f̂)` has `w(Ê) < γ_j`, then the leading line of `F_j'` is the one point `(Ê, 0)`, and the pair `j` stops.
* `eq_pow_of_isLeadingStepPoint`, `eq_chartB_of_isLeadingStepPoint` and `chartB_toVec` (Lemma 11.45.3, parts 1 and 2): if `h_{j+1} = h_j = h` on a line of the first kind, then `l₀ = 0`, `q = u (ζ - c) ^ h`, and `E_{j+1} = E_j + h n_{j+1}`.
* `not_dvd_of_second_kind` and `second_kind_height_one` (Lemma 11.45.3, the last claim, and part of Exercise 2): a line of the second kind has no point with `p ∣ l`, so no point in the row `0`, and if its height is `1`, it is one point and the pair stops.
* `hasseDeriv_derivative`, `hasseDeriv_eq_zero_of_derivative_eq_zero`, `hasseDeriv_derivative_ne_zero` and `not_dvd_choose_pow` (Exercise 3 and the algebra of Lemma 11.45.6, part 3).
* `prime_dvd_choose_of_dvd`, `X_sub_C_pow_mul`, `rootMultiplicity_le_one` and `rigid_line` (the algebra of Theorem 11.45.7, parts 1 and 2): `p ∣ C(h, l)` if `p ∣ h` and `p ∤ l`, `(ζ - c) ^ {p m} = (ζ ^ p - c ^ p) ^ m`, and a line with `q = u (ζ - c) ^ h`, `ord_c q ≥ 2` and no point in a row `l ≥ 2` with `p ∤ l` has `p ∣ h`, `p ≤ h` and `q = u (ζ ^ p - c ^ p) ^ {h / p}`.
* `exists_forall_eq`, `eq_add_mul_sub`, `eventually_lt_add_mul`, `tendsto_add_mul_sub` and `le_of_eventually_lt` (the limits of Theorem 11.45.7, parts 1, 3 and 4), and `eq_two_of_char_two` (Exercise 4).
* `finite_candidates`, `exists_child_extends` and `exists_bound_of_finite` (Lemma 11.45.9): each node has finitely many candidate exponents, and the lemma of König.
* `pellVec_val`, `hasSum_pellVec`, `pellM_list`, `pellM_not_mem_three`, `pellM_mod_two`, `example_D` and `exercise_five` (Example 11.45.10 and Exercise 5): the Pell arc, `Λ = 1 / √2`, the exponents `M_j`, the choice `D = (5, 1)` for `p = 3`, and `17 - 7 √2 > Λ`.

## What is not proved

* The Hahn field, the arc `ψ` as an infinite sum and the identity `f̂ = F₀(x, ψ)` are not in Lean. Theorem 11.45.2 is in Lean at the level of the coefficients: the hypotheses say that `Ê` is a term of the row `0` of `Ψ_j` and that no term of this row outside `p ℤ ^ m` has a smaller value. By `coeff_taylorPoly_of_le` these terms do not change after `j`, so these are the terms of `π(f̂)` of a value less than `γ_j`.
* Theorem 11.45.4 (it uses the rigidity Lemma 11.42.6 and the Hahn field) and Corollaries 11.45.5 and 11.45.8 are not in Lean.
* Lemma 11.45.6 and Theorem 11.45.7 use the claim of Lemma 11.42.11. Only their algebra and their limits are in Lean. The inequality of Lemma 11.45.6, part 3, and `ord_c q ≥ 2` (from Corollary 11.45.5) are hypotheses of `eventually_lt_add_mul` and `rigid_line`, and the docstrings say so.
* The polynomials `F_1`, `F_2` and `F_3` of Example 11.45.10 and Exercise 5 are not computed in Lean. Only the exponents and the values are.
* Problem 11.45.11 is open.

## References

* The handbook, Volume 9, Section 11.45 (Lemmas 11.45.1, 11.45.3, 11.45.6 and 11.45.9, Theorems 11.45.2 and 11.45.7, Example 11.45.10, Exercises 1 to 5), and Sections 11.40, 11.42 and 11.44.
-/

open Finset AddMonoidAlgebra

open scoped Pointwise

namespace Singularity

namespace T7BoundedArcs

open T7NewtonHeight T7ToricStep

/-! ### Supports -/

section Support

variable {k M : Type*} [Field k]

/-- All exponents of `P` have the property `S`. -/
def SuppIn (S : M → Prop) (P : k[M]) : Prop :=
  ∀ a ∈ P.coeff.support, S a

theorem suppIn_zero (S : M → Prop) : SuppIn S (0 : k[M]) := by
  intro a ha
  simp at ha

theorem SuppIn.mono {S S' : M → Prop} {P : k[M]} (h : SuppIn S P) (hS : ∀ a, S a → S' a) :
    SuppIn S' P :=
  fun a ha => hS a (h a ha)

theorem SuppIn.add {S : M → Prop} {P Q : k[M]} (hP : SuppIn S P) (hQ : SuppIn S Q) :
    SuppIn S (P + Q) := by
  classical
  intro a ha
  rw [coeff_add] at ha
  rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

theorem SuppIn.neg {S : M → Prop} {P : k[M]} (hP : SuppIn S P) : SuppIn S (-P) := by
  intro a ha
  rw [coeff_neg, Finsupp.support_neg] at ha
  exact hP a ha

theorem SuppIn.sub {S : M → Prop} {P Q : k[M]} (hP : SuppIn S P) (hQ : SuppIn S Q) :
    SuppIn S (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

theorem suppIn_single {S : M → Prop} {a : M} (ha : S a) (r : k) : SuppIn S (single a r) := by
  intro b hb
  rw [coeff_single] at hb
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb)]
  exact ha

section Monoid

variable [AddCommMonoid M]

theorem SuppIn.mul {S S' S'' : M → Prop} {P Q : k[M]} (hP : SuppIn S P) (hQ : SuppIn S' Q)
    (h : ∀ a b, S a → S' b → S'' (a + b)) : SuppIn S'' (P * Q) := by
  classical
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset P Q hc)
  exact h a b (hP a ha) (hQ b hb)

theorem suppIn_one {S : M → Prop} (h0 : S 0) : SuppIn S (1 : k[M]) := by
  rw [one_def]
  exact suppIn_single h0 1

theorem SuppIn.pow {S : M → Prop} (h0 : S 0) (hS : ∀ a b, S a → S b → S (a + b)) {P : k[M]}
    (hP : SuppIn S P) (n : ℕ) : SuppIn S (P ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact suppIn_one h0
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hP hS

end Monoid

theorem suppIn_sum {ι : Type*} (s : Finset ι) (f : ι → k[M]) {S : M → Prop}
    (h : ∀ i ∈ s, SuppIn S (f i)) : SuppIn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact suppIn_zero S
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem eq_sum_single (P : k[M]) : P = ∑ a ∈ P.coeff.support, single a (P.coeff a) :=
  (sum_coeff_single P).symm

theorem eq_zero_of_suppIn_false {P : k[M]} (h : SuppIn (fun _ => False) P) : P = 0 := by
  ext a
  by_contra hne
  exact h a (Finsupp.mem_support_iff.2 hne)

end Support

/-! ### The lattice `p ℤ ^ (m + 1)` and the map `π` -/

section Lattice

variable {κ : Type*}

/-- The exponent `(A, l)` of `x ^ A t ^ l` lies in `p ℤ ^ (m + 1)`. -/
def IsLat (p : ℕ) (a : (κ → ℤ) × ℕ) : Prop :=
  (∀ i, (p : ℤ) ∣ a.1 i) ∧ p ∣ a.2

theorem isLat_zero (p : ℕ) : IsLat p (0 : (κ → ℤ) × ℕ) :=
  ⟨fun _ => dvd_zero _, dvd_zero _⟩

theorem IsLat.add {p : ℕ} {a b : (κ → ℤ) × ℕ} (ha : IsLat p a) (hb : IsLat p b) :
    IsLat p (a + b) :=
  ⟨fun i => dvd_add (ha.1 i) (hb.1 i), dvd_add ha.2 hb.2⟩

theorem IsLat.add_iff {p : ℕ} {a b : (κ → ℤ) × ℕ} (ha : IsLat p a) :
    IsLat p (a + b) ↔ IsLat p b :=
  ⟨fun h => ⟨fun i => (dvd_add_right (ha.1 i)).1 (h.1 i), (Nat.dvd_add_right ha.2).1 h.2⟩,
    fun hb => ha.add hb⟩

theorem isLat_nsmul (p : ℕ) (a : (κ → ℤ) × ℕ) : IsLat p (p • a) :=
  ⟨fun i => Dvd.intro (a.1 i) (by simp), Dvd.intro a.2 (by simp)⟩

variable {k : Type*} [Field k]

open scoped Classical in
/-- **The map `π`** (Volume 9, Section 11.45, the setting, of the handbook). It removes the terms of `P ∈ k[x^{±1}, t]` whose exponents lie in `p ℤ ^ (m + 1)`. So `F' = π(F)`. -/
noncomputable def piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) : k[(κ → ℤ) × ℕ] :=
  ofCoeff (P.coeff.filter fun a => ¬ IsLat p a)

open scoped Classical in
theorem coeff_piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) (a : (κ → ℤ) × ℕ) :
    (piPart p P).coeff a = if IsLat p a then 0 else P.coeff a := by
  by_cases h : IsLat p a <;> simp [piPart, h]

theorem piPart_add (p : ℕ) (P Q : k[(κ → ℤ) × ℕ]) :
    piPart p (P + Q) = piPart p P + piPart p Q := by
  ext a
  simp only [coeff_add, Finsupp.add_apply, coeff_piPart]
  split_ifs <;> simp

theorem piPart_sub (p : ℕ) (P Q : k[(κ → ℤ) × ℕ]) :
    piPart p (P - Q) = piPart p P - piPart p Q := by
  ext a
  simp only [coeff_sub, Finsupp.sub_apply, coeff_piPart]
  split_ifs <;> simp

theorem suppIn_piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) :
    SuppIn (fun a => ¬ IsLat p a) (piPart p P) := by
  intro a ha h
  rw [Finsupp.mem_support_iff, coeff_piPart] at ha
  simp [h] at ha

theorem piPart_eq_self {p : ℕ} {P : k[(κ → ℤ) × ℕ]} (h : SuppIn (fun a => ¬ IsLat p a) P) :
    piPart p P = P := by
  ext a
  rw [coeff_piPart]
  split_ifs with ha
  · by_contra hne
    exact h a (Finsupp.mem_support_iff.2 (Ne.symm hne)) ha
  · rfl

/-- `π(P) = 0` if and only if `P ∈ k[x^{±p}, t^p]`. -/
theorem piPart_eq_zero_iff {p : ℕ} {P : k[(κ → ℤ) × ℕ]} :
    piPart p P = 0 ↔ SuppIn (IsLat p) P := by
  constructor
  · intro h a ha
    by_contra hl
    have h' := congrArg (fun Q : k[(κ → ℤ) × ℕ] => Q.coeff a) h
    simp only [coeff_piPart, hl, ↓reduceIte, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h'
    exact Finsupp.mem_support_iff.1 ha h'
  · intro h
    ext a
    rw [coeff_piPart]
    split_ifs with ha
    · simp
    · by_contra hne
      exact ha (h a (Finsupp.mem_support_iff.2 hne))

theorem suppIn_sub_piPart (p : ℕ) (P : k[(κ → ℤ) × ℕ]) : SuppIn (IsLat p) (P - piPart p P) := by
  rw [← piPart_eq_zero_iff, piPart_sub, piPart_eq_self (suppIn_piPart p P), sub_self]

/-- **Exercise 1, the first claim** (Volume 9, Section 11.45, of the handbook). The map `π` is linear over `k[x^{±p}, t^p]`: `π(R P) = R π(P)`. -/
theorem piPart_mul {p : ℕ} {R : k[(κ → ℤ) × ℕ]} (hR : SuppIn (IsLat p) R) (P : k[(κ → ℤ) × ℕ]) :
    piPart p (R * P) = R * piPart p P := by
  have h1 : SuppIn (fun a => ¬ IsLat p a) (R * piPart p P) :=
    hR.mul (suppIn_piPart p P) fun a b ha hb h => hb (ha.add_iff.1 h)
  have h2 : SuppIn (IsLat p) (R * (P - piPart p P)) :=
    hR.mul (suppIn_sub_piPart p P) fun a b ha hb => ha.add hb
  have : R * P = R * piPart p P + R * (P - piPart p P) := by ring
  rw [this, piPart_add, piPart_eq_self h1, piPart_eq_zero_iff.2 h2, add_zero]

/-- A `p`-th power lies in `k[x^{±p}, t^p]`. -/
theorem suppIn_pow_char {p : ℕ} [Fact p.Prime] [CharP k p] (P : k[(κ → ℤ) × ℕ]) :
    SuppIn (IsLat p) (P ^ p) := by
  have : CharP k[(κ → ℤ) × ℕ] p := charP_of_injective_algebraMap (algebraMap k _).injective p
  rw [eq_sum_single P, sum_pow_char]
  refine suppIn_sum _ _ fun a _ => ?_
  rw [single_pow]
  exact suppIn_single (isLat_nsmul p a) _

end Lattice

/-! ### The substitution of `t` -/

section Subst

variable {κ : Type*} {k : Type*} [Field k]

/-- The monomial map `x ^ A t ^ l ↦ x ^ A Y ^ l`. -/
noncomputable def substMon (Y : k[(κ → ℤ) × ℕ]) :
    Multiplicative ((κ → ℤ) × ℕ) →* k[(κ → ℤ) × ℕ] where
  toFun a := single ((Multiplicative.toAdd a).1, 0) 1 * Y ^ (Multiplicative.toAdd a).2
  map_one' := by
    simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one]
    rfl
  map_mul' a b := by
    have h : single ((Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1, 0) (1 : k) =
        single ((Multiplicative.toAdd a).1, 0) 1 * single ((Multiplicative.toAdd b).1, 0) 1 := by
      rw [single_mul_single, mul_one, Prod.mk_add_mk, add_zero]
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, h]
    ring

/-- **The substitution of `t`.** The algebra map of `k[x^{±1}, t]` that fixes `x` and sends `t` to `Y`. -/
noncomputable def substT (Y : k[(κ → ℤ) × ℕ]) : k[(κ → ℤ) × ℕ] →ₐ[k] k[(κ → ℤ) × ℕ] :=
  AddMonoidAlgebra.lift k k[(κ → ℤ) × ℕ] ((κ → ℤ) × ℕ) (substMon Y)

theorem substT_single (Y : k[(κ → ℤ) × ℕ]) (a : (κ → ℤ) × ℕ) (r : k) :
    substT Y (single a r) = single (a.1, 0) r * Y ^ a.2 := by
  rw [substT, lift_single]
  simp only [substMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← smul_mul_assoc, smul_single', mul_one]

theorem substT_eq_sum (Y P : k[(κ → ℤ) × ℕ]) :
    substT Y P = ∑ a ∈ P.coeff.support, single (a.1, 0) (P.coeff a) * Y ^ a.2 := by
  conv_lhs => rw [eq_sum_single P]
  rw [map_sum]
  exact sum_congr rfl fun a _ => substT_single Y a _

theorem substT_substT (Y Z P : k[(κ → ℤ) × ℕ]) :
    substT Y (substT Z P) = substT (substT Y Z) P := by
  rw [substT_eq_sum Z, substT_eq_sum (substT Y Z), map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, map_pow, substT_single, pow_zero, mul_one]

/-- The image `Y = x ^ n (c + t)` of `t` under the substitution `t = x ^ n (c + t')` of a toric step. -/
noncomputable def chainY (n : κ → ℤ) (c : k) : k[(κ → ℤ) × ℕ] :=
  single (n, 0) c + single (n, 1) 1

theorem suppIn_chainY_pow (n : κ → ℤ) (c : k) (l : ℕ) :
    SuppIn (fun b => b.1 = l • n ∧ b.2 ≤ l) (chainY n c ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero]
    exact suppIn_one (by simp)
  | succ l ih =>
    rw [pow_succ]
    refine ih.mul (S' := fun b => b.1 = n ∧ b.2 ≤ 1)
      ((suppIn_single (by simp) _).add (suppIn_single (by simp) _)) ?_
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, ha1, hb1, succ_nsmul]
    · rw [Prod.snd_add]
      omega

/-- **The exponents under a toric step** (Volume 9, the proof of Lemma 11.45.1, part 2, of the handbook). Each exponent of `σ(P)`, for `σ(t) = x ^ n (c + t')`, is `(A + l n, r)` with `r ≤ l` for an exponent `(A, l)` of `P`. -/
theorem suppIn_substT (n : κ → ℤ) (c : k) (P : k[(κ → ℤ) × ℕ]) :
    SuppIn (fun b => ∃ a ∈ P.coeff.support, b.1 = a.1 + a.2 • n ∧ b.2 ≤ a.2)
      (substT (chainY n c) P) := by
  rw [substT_eq_sum]
  refine suppIn_sum _ _ fun a ha => ?_
  refine ((suppIn_single (S := fun b => b = (a.1, 0)) rfl _).mul (suppIn_chainY_pow n c a.2)
    ?_)
  rintro b d rfl ⟨h1, h2⟩
  exact ⟨a, ha, by rw [Prod.fst_add, h1], by simpa using h2⟩

/-- **Exercise 1, the second and the third claims** (Volume 9, Section 11.45, of the handbook). The map `σ` sends `k[x^{±p}, t^p]` into `k[x^{±p}, t'^p]`, and `π(σ(π(P))) = π(σ(P))`. -/
theorem suppIn_isLat_substT {p : ℕ} [Fact p.Prime] [CharP k p] (Y : k[(κ → ℤ) × ℕ])
    {P : k[(κ → ℤ) × ℕ]} (hP : SuppIn (IsLat p) P) : SuppIn (IsLat p) (substT Y P) := by
  rw [substT_eq_sum]
  refine suppIn_sum _ _ fun a ha => ?_
  obtain ⟨h1, h2⟩ := hP a ha
  obtain ⟨l, hl⟩ := h2
  have hY : SuppIn (IsLat p) ((Y ^ p) ^ l) :=
    (suppIn_pow_char Y).pow (isLat_zero p) (fun _ _ h h' => IsLat.add h h') l
  have hA : SuppIn (IsLat p) (single (a.1, (0 : ℕ)) (P.coeff a)) :=
    suppIn_single (S := IsLat p) (a := (a.1, 0)) ⟨h1, dvd_zero p⟩ _
  have hpow : Y ^ a.2 = (Y ^ p) ^ l := by rw [hl, pow_mul]
  rw [hpow]
  exact hA.mul hY fun _ _ h h' => IsLat.add h h'

theorem piPart_substT_piPart {p : ℕ} [Fact p.Prime] [CharP k p] (Y P : k[(κ → ℤ) × ℕ]) :
    piPart p (substT Y (piPart p P)) = piPart p (substT Y P) := by
  have h := suppIn_isLat_substT Y (suppIn_sub_piPart p P)
  rw [map_sub, ← piPart_eq_zero_iff, piPart_sub, sub_eq_zero] at h
  exact h.symm

end Subst

/-! ### The normal form (Lemma 11.45.1, part 1) -/

section NormalForm

variable {κ : Type*} {k : Type*} [Field k]

variable (n : ℕ → κ → ℤ) (c : ℕ → k)

/-- The exponent `M_j = n_0 + ... + n_{j-1}` of an arc. -/
def arcM (j : ℕ) : κ → ℤ :=
  ∑ i ∈ range j, n i

/-- The partial sum `ψ_{<j} = ∑_{i < j} c_i x ^ {M_{i+1}}` of an arc. -/
noncomputable def arcPart (j : ℕ) : k[(κ → ℤ) × ℕ] :=
  ∑ i ∈ range j, single (arcM n (i + 1), 0) (c i)

/-- **The Taylor polynomial** `Ψ_j(T) = F₀(x, ψ_{<j} + x ^ {M_j} T)` (Volume 9, Lemma 11.45.1, of the handbook). -/
noncomputable def taylorPoly (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) : k[(κ → ℤ) × ℕ] :=
  substT (arcPart n c j + single (arcM n j, 1) 1) F₀

theorem arcM_succ (j : ℕ) : arcM n (j + 1) = arcM n j + n j := by
  rw [arcM, arcM, sum_range_succ]

theorem substT_single_X (P : k[(κ → ℤ) × ℕ]) : substT (single ((0 : κ → ℤ), 1) (1 : k)) P = P := by
  rw [substT_eq_sum]
  conv_rhs => rw [eq_sum_single P]
  refine sum_congr rfl fun a _ => ?_
  rw [single_pow, one_pow, single_mul_single, mul_one]
  congr 1
  ext <;> simp

theorem taylorPoly_zero (F₀ : k[(κ → ℤ) × ℕ]) : taylorPoly n c F₀ 0 = F₀ := by
  simp [taylorPoly, arcPart, arcM, substT_single_X]

/-- **The Taylor polynomials under a toric step** (Volume 9, the proof of Lemma 11.45.1, of the handbook): `Ψ_j ∘ σ_j = Ψ_{j+1}`. -/
theorem taylorPoly_succ (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    taylorPoly n c F₀ (j + 1) = substT (chainY (n j) (c j)) (taylorPoly n c F₀ j) := by
  rw [taylorPoly, taylorPoly, substT_substT]
  congr 1
  simp only [arcPart, map_add, map_sum, substT_single, chainY, pow_zero, mul_one, pow_one,
    mul_add, single_mul_single, one_mul, Prod.mk_add_mk, add_zero, zero_add, sum_range_succ,
    arcM_succ]
  abel_nf

variable (N : ℕ → ℕ)

/-- The factor `(c + t') ^ N` of a toric step, with `t'` the new variable. -/
noncomputable def chainC (c : k) : k[(κ → ℤ) × ℕ] :=
  single 0 c + single (0, 1) 1

/-- **The formal toric process** (Volume 9, Definition 11.42.1, part 3, of the handbook): `F_{j+1} = (c_j + t_{j+1}) ^ {p N_j} F_j'(x, x ^ {n_j} (c_j + t_{j+1}))`. Here the sequence does not stop, so that it is defined for each `j`, as in Lemma 11.45.1. -/
noncomputable def toricSeq (p : ℕ) (F₀ : k[(κ → ℤ) × ℕ]) : ℕ → k[(κ → ℤ) × ℕ]
  | 0 => F₀
  | j + 1 => chainC (c j) ^ (p * N j) * substT (chainY (n j) (c j)) (piPart p (toricSeq p F₀ j))

/-- **The unit factor** `U_j` of Lemma 11.45.1: `U_0 = 1` and `U_{j+1} = (c_j + t_{j+1}) ^ {N_j} U_j(x, x ^ {n_j} (c_j + t_{j+1}))`. -/
noncomputable def unitSeq : ℕ → k[(κ → ℤ) × ℕ]
  | 0 => 1
  | j + 1 => chainC (c j) ^ N j * substT (chainY (n j) (c j)) (unitSeq j)

/-- **Lemma 11.45.1, part 1** (Volume 9 of the handbook). Let `F_j` be the formal toric process of `F₀` with the choices `N_j`, and let `Ψ_j` be the Taylor polynomials. Then `F_j' = U_j ^ p π(Ψ_j)`. -/
theorem piPart_toricSeq {p : ℕ} [Fact p.Prime] [CharP k p] (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    piPart p (toricSeq n c N p F₀ j) = unitSeq n c N j ^ p * piPart p (taylorPoly n c F₀ j) := by
  induction j with
  | zero => rw [toricSeq, unitSeq, taylorPoly_zero, one_pow, one_mul]
  | succ j ih =>
    rw [toricSeq, ih, map_mul, map_pow, mul_comm p (N j), pow_mul, ← mul_assoc, ← mul_pow,
      piPart_mul (suppIn_pow_char _), piPart_substT_piPart, ← taylorPoly_succ, unitSeq]

end NormalForm

/-! ### The unit factor (Lemma 11.45.1, parts 2 to 4) -/

section Unit

variable {k M Γ : Type*} [Field k] [AddCommMonoid M] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

omit [AddCommMonoid M] in
theorem SuppIn.coeff_eq_zero {S : M → Prop} {P : k[M]} (h : SuppIn S P) {a : M} (ha : ¬ S a) :
    P.coeff a = 0 := by
  by_contra hne
  exact ha (h a (Finsupp.mem_support_iff.2 hne))

/-- **A unit form** for the weight `W`. The constant term of `U` is `u`, and each other term of `U` has a positive value. This is the shape of `U_j` in Lemma 11.45.1, part 2. -/
def IsUnitForm (W : M →+ Γ) (u : k) (U : k[M]) : Prop :=
  SuppIn (fun a => 0 < W a) (U - single 0 u)

omit [IsOrderedAddMonoid Γ] in
theorem isUnitForm_single (W : M →+ Γ) (u : k) : IsUnitForm W u (single 0 u) := by
  rw [IsUnitForm, sub_self]
  exact suppIn_zero _

omit [IsOrderedAddMonoid Γ] in
theorem isUnitForm_one (W : M →+ Γ) : IsUnitForm W (1 : k) 1 := by
  rw [one_def]
  exact isUnitForm_single W 1

theorem IsUnitForm.mul {W : M →+ Γ} {u v : k} {U V : k[M]} (hU : IsUnitForm W u U)
    (hV : IsUnitForm W v V) : IsUnitForm W (u * v) (U * V) := by
  have hs : single (0 : M) (u * v) = single 0 u * single 0 v := by
    rw [single_mul_single, zero_add]
  have h : U * V - single 0 (u * v) = single 0 u * (V - single 0 v) +
      (U - single 0 u) * single 0 v + (U - single 0 u) * (V - single 0 v) := by
    rw [hs]
    ring
  rw [IsUnitForm, h]
  refine (((suppIn_single (S := fun a : M => a = 0) rfl u).mul hV ?_).add
    (SuppIn.mul hU (suppIn_single (S := fun a : M => a = 0) rfl v) ?_)).add
    (SuppIn.mul hU hV ?_)
  · rintro a b rfl hb
    rwa [zero_add]
  · rintro a b ha rfl
    rwa [add_zero]
  · intro a b ha hb
    rw [map_add]
    exact add_pos ha hb

theorem IsUnitForm.pow {W : M →+ Γ} {u : k} {U : k[M]} (hU : IsUnitForm W u U) (n : ℕ) :
    IsUnitForm W (u ^ n) (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact isUnitForm_one W
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hU

/-- The product with a unit form keeps the lower bound `m` of the values. -/
theorem IsUnitForm.suppIn_mul {W : M →+ Γ} {u : k} {U P : k[M]} (hU : IsUnitForm W u U) {m : Γ}
    (hP : SuppIn (fun a => m ≤ W a) P) : SuppIn (fun a => m ≤ W a) (U * P) := by
  have h : U * P = single 0 u * P + (U - single 0 u) * P := by ring
  rw [h]
  refine ((suppIn_single (S := fun a : M => a = 0) rfl u).mul hP ?_).add (SuppIn.mul hU hP ?_)
  · rintro a b rfl hb
    rwa [zero_add]
  · intro a b ha hb
    rw [map_add]
    exact (lt_add_of_pos_of_le ha hb).le

/-- **The terms of smallest value** (Volume 9, the proof of Lemma 11.45.1, part 3, of the handbook). If each term of `P` has a value at least `m`, then the terms of `U P` of a value at most `m` are those of `u P`. -/
theorem IsUnitForm.coeff_mul {W : M →+ Γ} {u : k} {U P : k[M]} (hU : IsUnitForm W u U) {m : Γ}
    (hP : SuppIn (fun a => m ≤ W a) P) {a : M} (ha : W a ≤ m) :
    (U * P).coeff a = u * P.coeff a := by
  have h : U * P = single 0 u * P + (U - single 0 u) * P := by ring
  have h2 : ((U - single 0 u) * P).coeff a = 0 := by
    refine (SuppIn.mul hU hP (S'' := fun a => m < W a) fun b d hb hd => ?_).coeff_eq_zero
      (not_lt.2 ha)
    rw [map_add]
    exact lt_add_of_pos_of_le hb hd
  rw [h, coeff_add, Finsupp.add_apply, h2, add_zero, coeff_single_zero_mul]

theorem IsUnitForm.coeff_mul_of_mem {W : M →+ Γ} {u : k} {U P : k[M]} (hU : IsUnitForm W u U)
    {a : M} (ha : a ∈ leadingLine W P.coeff.support) : (U * P).coeff a = u * P.coeff a :=
  hU.coeff_mul (fun b hb => (mem_leadingLine.1 ha).2 b hb) le_rfl

/-- **Lemma 11.45.1, part 3, the leading line** (Volume 9 of the handbook). If `U` is a unit form with `u ≠ 0`, then `U P` and `P` have the same leading line. -/
theorem IsUnitForm.leadingLine_mul {W : M →+ Γ} {u : k} (hu : u ≠ 0) {U : k[M]}
    (hU : IsUnitForm W u U) (P : k[M]) :
    leadingLine W (U * P).coeff.support = leadingLine W P.coeff.support := by
  rcases P.coeff.support.eq_empty_or_nonempty with h0 | hne
  · have hP : P = 0 := by
      ext a
      simp [Finsupp.support_eq_empty.1 h0]
    rw [hP, mul_zero]
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image P.coeff.support W hne
  have hP : SuppIn (fun a => W a₀ ≤ W a) P := hmin
  have hUP := hU.suppIn_mul hP
  have key : ∀ Q : k[M], SuppIn (fun a => W a₀ ≤ W a) Q → a₀ ∈ Q.coeff.support →
      ∀ a, a ∈ leadingLine W Q.coeff.support ↔ a ∈ Q.coeff.support ∧ W a = W a₀ := by
    intro Q hQ h₀ a
    rw [mem_leadingLine]
    constructor
    · rintro ⟨ha, h⟩
      exact ⟨ha, le_antisymm (h a₀ h₀) (hQ a ha)⟩
    · rintro ⟨ha, hm⟩
      exact ⟨ha, fun b hb => hm ▸ hQ b hb⟩
  have h₀ : a₀ ∈ (U * P).coeff.support := by
    rw [Finsupp.mem_support_iff, hU.coeff_mul hP le_rfl]
    exact mul_ne_zero hu (Finsupp.mem_support_iff.1 ha₀)
  ext a
  rw [key _ hUP h₀, key P hP ha₀]
  refine and_congr_left fun hm => ?_
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hU.coeff_mul hP hm.le]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hu h⟩

/-- **Lemma 11.45.1, part 4, the second claim** (Volume 9 of the handbook). If `U` is a unit form with `u ≠ 0`, then `U P = 0` if and only if `P = 0`. -/
theorem IsUnitForm.mul_eq_zero_iff {W : M →+ Γ} {u : k} (hu : u ≠ 0) {U : k[M]}
    (hU : IsUnitForm W u U) (P : k[M]) : U * P = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  by_contra hP
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image P.coeff.support W
    (Finsupp.support_nonempty_iff.2 fun h' => hP (by ext a; simp [h']))
  have h1 := hU.coeff_mul (m := W a₀) hmin (a := a₀) le_rfl
  rw [h, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact mul_ne_zero hu (Finsupp.mem_support_iff.1 ha₀) h1.symm

end Unit

section Weight

variable {κ : Type*} {Γ : Type*} [AddCommGroup Γ]

/-- **The weight `w_{1,j}` of the chart `j`** (Volume 9, Section 11.42, of the handbook). The value of `x ^ A t ^ l` is `w(A) + l τ`, with `τ = w(n_j)` for the pair `j`. -/
def rowWeight (w : (κ → ℤ) →+ Γ) (τ : Γ) : (κ → ℤ) × ℕ →+ Γ :=
  AddMonoidHom.mk' (fun a => w a.1 + a.2 • τ) fun a b => by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_nsmul]
    abel

theorem rowWeight_apply (w : (κ → ℤ) →+ Γ) (τ : Γ) (a : (κ → ℤ) × ℕ) :
    rowWeight w τ a = w a.1 + a.2 • τ :=
  rfl

end Weight

section UnitSeq

variable {κ : Type*} {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- **Lemma 11.45.1, part 2, the step** (Volume 9 of the handbook). The substitution `t = x ^ n (c + t')` sends a unit form for `w_{1}` with `τ = w(n)` to a unit form for each `τ' ≥ 0`, with the same constant term. -/
theorem IsUnitForm.substT_chainY {w : (κ → ℤ) →+ Γ} {u : k} {U : k[(κ → ℤ) × ℕ]} (n : κ → ℤ) (c : k)
    (hU : IsUnitForm (rowWeight w (w n)) u U) {τ : Γ} (hτ : 0 ≤ τ) :
    IsUnitForm (rowWeight w τ) u (substT (chainY n c) U) := by
  have h : substT (chainY n c) U - single 0 u = substT (chainY n c) (U - single 0 u) := by
    simp only [map_sub, substT_single, Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one,
      Prod.mk_zero_zero]
  rw [IsUnitForm, h]
  refine (suppIn_substT n c _).mono ?_
  rintro b ⟨a, ha, h1, -⟩
  have h2 := hU a ha
  simp only [rowWeight_apply] at h2 ⊢
  rw [h1, map_add, map_nsmul]
  exact lt_add_of_lt_of_nonneg h2 (nsmul_nonneg hτ _)

omit [IsOrderedAddMonoid Γ] in
theorem isUnitForm_chainC {w : (κ → ℤ) →+ Γ} {τ : Γ} (hτ : 0 < τ) (c : k) :
    IsUnitForm (rowWeight w τ) c (chainC c) := by
  rw [IsUnitForm, chainC, add_sub_cancel_left]
  exact suppIn_single (by simpa [rowWeight_apply] using hτ) 1

variable (n : ℕ → κ → ℤ) (c : ℕ → k) (N : ℕ → ℕ)

/-- **Lemma 11.45.1, part 2** (Volume 9 of the handbook). If `w(n_i) > 0` for each `i`, then the constant term of `U_j` is `u_j = ∏_{i < j} c_i ^ {N_i}`, and each other term `x ^ A t_j ^ l` of `U_j` has `w(A) + l w(n_j) > 0`. -/
theorem isUnitForm_unitSeq {w : (κ → ℤ) →+ Γ} (hn : ∀ i, 0 < w (n i)) (j : ℕ) :
    IsUnitForm (rowWeight w (w (n j))) (∏ i ∈ range j, c i ^ N i) (unitSeq n c N j) := by
  induction j with
  | zero =>
    rw [unitSeq, prod_range_zero]
    exact isUnitForm_one _
  | succ j ih =>
    rw [unitSeq, prod_range_succ, mul_comm (∏ i ∈ range j, c i ^ N i)]
    exact ((isUnitForm_chainC (hn (j + 1)) (c j)).pow (N j)).mul
      (ih.substT_chainY (n j) (c j) (hn (j + 1)).le)

theorem prod_ne_zero_of_ne_zero (hc : ∀ i, c i ≠ 0) (j : ℕ) : ∏ i ∈ range j, c i ^ N i ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i)

/-- **Lemma 11.45.1, part 3, the leading line** (Volume 9 of the handbook). For the weight `w_{1,j}`, the polynomials `F_j'` and `π(Ψ_j)` have the same leading line. -/
theorem leadingLine_piPart_toricSeq {p : ℕ} [Fact p.Prime] [CharP k p] {w : (κ → ℤ) →+ Γ}
    (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    leadingLine (rowWeight w (w (n j))) (piPart p (toricSeq n c N p F₀ j)).coeff.support =
      leadingLine (rowWeight w (w (n j))) (piPart p (taylorPoly n c F₀ j)).coeff.support := by
  rw [piPart_toricSeq]
  exact ((isUnitForm_unitSeq n c N hn j).pow p).leadingLine_mul
    (pow_ne_zero _ (prod_ne_zero_of_ne_zero c N hc j)) _

/-- **Lemma 11.45.1, part 3, the coefficients** (Volume 9 of the handbook). On the leading line, the coefficients of `F_j'` are those of `π(Ψ_j)` times `u_j ^ p`. -/
theorem coeff_piPart_toricSeq {p : ℕ} [Fact p.Prime] [CharP k p] {w : (κ → ℤ) →+ Γ}
    (hn : ∀ i, 0 < w (n i)) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) {a : (κ → ℤ) × ℕ}
    (ha : a ∈ leadingLine (rowWeight w (w (n j))) (piPart p (taylorPoly n c F₀ j)).coeff.support) :
    (piPart p (toricSeq n c N p F₀ j)).coeff a =
      (∏ i ∈ range j, c i ^ N i) ^ p * (piPart p (taylorPoly n c F₀ j)).coeff a := by
  rw [piPart_toricSeq]
  exact ((isUnitForm_unitSeq n c N hn j).pow p).coeff_mul_of_mem ha

/-- **Lemma 11.45.1, part 4, the second claim** (Volume 9 of the handbook). `F_j ∈ k[x^{±p}, t_j^p]` if and only if `π(Ψ_j) = 0`. -/
theorem suppIn_toricSeq_iff {p : ℕ} [Fact p.Prime] [CharP k p] {w : (κ → ℤ) →+ Γ}
    (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    SuppIn (IsLat p) (toricSeq n c N p F₀ j) ↔ piPart p (taylorPoly n c F₀ j) = 0 := by
  rw [← piPart_eq_zero_iff, piPart_toricSeq]
  exact ((isUnitForm_unitSeq n c N hn j).pow p).mul_eq_zero_iff
    (pow_ne_zero _ (prod_ne_zero_of_ne_zero c N hc j)) _

end UnitSeq

/-! ### The leading line in `ℤ ^ (m + 1)` (Lemma 11.45.1, parts 3 and 4) -/

section Vec

variable {κ : Type*} {Γ : Type*} [AddCommGroup Γ]

/-- The exponent `(A, l)` of `x ^ A t ^ l` as a vector of `ℤ ^ (m + 1)`, with the index `none` for `t`. This is the form of the exponents in `Singularity.T7NewtonHeight`. -/
def toVec (a : (κ → ℤ) × ℕ) : Option κ → ℤ :=
  fun o => o.elim (a.2 : ℤ) a.1

theorem toVec_injective : Function.Injective (toVec (κ := κ)) := by
  intro a b h
  have h1 : a.1 = b.1 := funext fun i => congrFun h (some i)
  have h2 : (a.2 : ℤ) = b.2 := congrFun h none
  exact Prod.ext h1 (by exact_mod_cast h2)

/-- The embedding `toVec`. -/
def toVecEmb : (κ → ℤ) × ℕ ↪ (Option κ → ℤ) :=
  ⟨toVec, toVec_injective⟩

/-- **The weight on `ℤ ^ (m + 1)`** with the value `τ` at `t`. On the exponents of `Singularity.T7NewtonHeight` it is the weight `w_{1,j}` of the chart `j`. -/
def optWeight (w : (κ → ℤ) →+ Γ) (τ : Γ) : (Option κ → ℤ) →+ Γ :=
  AddMonoidHom.mk' (fun α => w (fun i => α (some i)) + α none • τ) fun α β => by
    have h : (fun i => (α + β) (some i)) = (fun i => α (some i)) + fun i => β (some i) := rfl
    show w (fun i => (α + β) (some i)) + (α + β) none • τ =
      (w (fun i => α (some i)) + α none • τ) + (w (fun i => β (some i)) + β none • τ)
    rw [h, map_add, Pi.add_apply, add_zsmul]
    abel

theorem optWeight_toVec (w : (κ → ℤ) →+ Γ) (τ : Γ) (a : (κ → ℤ) × ℕ) :
    optWeight w τ (toVec a) = rowWeight w τ a := by
  show w (fun i => a.1 i) + ((a.2 : ℤ)) • τ = w a.1 + a.2 • τ
  rw [natCast_zsmul]

end Vec

section Bridge

variable {κ : Type*} {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] {k : Type*} [Field k]

/-- The exponents of `P` as a finite set of `ℤ ^ (m + 1)`. -/
def lineData (P : k[(κ → ℤ) × ℕ]) : Finset (Option κ → ℤ) :=
  P.coeff.support.map toVecEmb

/-- The coefficients of `P` as a function on `ℤ ^ (m + 1)`. -/
noncomputable def lineCoeff (P : k[(κ → ℤ) × ℕ]) (α : Option κ → ℤ) : k :=
  P.coeff (fun i => α (some i), (α none).toNat)

theorem lineCoeff_toVec (P : k[(κ → ℤ) × ℕ]) (a : (κ → ℤ) × ℕ) :
    lineCoeff P (toVec a) = P.coeff a := by
  show P.coeff (fun i => a.1 i, ((a.2 : ℤ)).toNat) = P.coeff a
  simp

omit [AddCommGroup Γ] in
theorem leadingLine_map {A B : Type*} (W : B → Γ) (f : A ↪ B) (S : Finset A) :
    leadingLine W (S.map f) = (leadingLine (W ∘ f) S).map f := by
  ext b
  constructor
  · intro hb'
    obtain ⟨hb, h⟩ := mem_leadingLine.1 hb'
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
    exact mem_map.2
      ⟨a, mem_leadingLine.2 ⟨ha, fun a' ha' => h (f a') (mem_map_of_mem f ha')⟩, rfl⟩
  · intro hb'
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb'
    obtain ⟨ha, h⟩ := mem_leadingLine.1 ha
    refine mem_leadingLine.2 ⟨mem_map_of_mem f ha, fun b' hb' => ?_⟩
    obtain ⟨a', ha', rfl⟩ := mem_map.1 hb'
    exact h a' ha'

theorem leadingLine_lineData (w : (κ → ℤ) →+ Γ) (τ : Γ) (P : k[(κ → ℤ) × ℕ]) :
    leadingLine (optWeight w τ) (lineData P) =
      (leadingLine (rowWeight w τ) P.coeff.support).map toVecEmb := by
  have h : (⇑(optWeight w τ) ∘ ⇑toVecEmb) = ⇑(rowWeight w τ) :=
    funext fun a => optWeight_toVec w τ a
  rw [lineData, leadingLine_map, h]

/-- The height of the leading line is at most `d` if each exponent of `P` has `l ≤ d`. -/
theorem height_le_of_suppIn {P : k[(κ → ℤ) × ℕ]} {d : ℕ} (hP : SuppIn (fun a => a.2 ≤ d) P)
    (w : (κ → ℤ) →+ Γ) (τ : Γ) : height none (leadingLine (optWeight w τ) (lineData P)) ≤ d := by
  refine Finset.sup_le fun α hα => ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_leadingLine.1 hα).1
  show ((a.2 : ℤ)).toNat ≤ d
  simpa using hP a ha

variable {ι κ' : Type*} (bs : Module.Basis (Option κ') ℤ (ι → ℤ)) {w : (ι → ℤ) →+ Γ}
  {F F' : Finset (ι → ℤ)} {u u' : (ι → ℤ) → k} {α₀ : ι → ℤ} {a : k}

/-- If two finite sets have the same leading line, with coefficients that differ by the factor `a`, then their polynomials `q` differ by the factor `a`. -/
theorem linePoly_eq_C_mul (hF : leadingLine w F' = leadingLine w F)
    (hu : ∀ α ∈ leadingLine w F, u' α = a * u α) :
    linePoly bs w F' u' α₀ = Polynomial.C a * linePoly bs w F u α₀ := by
  rw [linePoly, linePoly, hF, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [hu α hα, Polynomial.C_mul, mul_assoc]

/-- The nondegeneracy depends only on the leading line and on its polynomial `q` up to a factor `a ≠ 0`. -/
theorem isDegenerate_congr {p : ℕ} {c : k} (ha : a ≠ 0) (hF : leadingLine w F' = leadingLine w F)
    (hu : ∀ α ∈ leadingLine w F, u' α = a * u α) :
    IsDegenerate bs p w F' u' α₀ c ↔ IsDegenerate bs p w F u α₀ c := by
  have h : ∀ x y : k, (chartC bs α₀ : k) * (a * x) + c * (a * y) =
      a * ((chartC bs α₀ : k) * x + c * y) := fun x y => by ring
  simp only [IsDegenerate, linePoly_eq_C_mul bs hF hu, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, h, mul_eq_zero, ha, false_or]

end Bridge

section Indep

variable {κ : Type*} {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (n : ℕ → κ → ℤ) (c : ℕ → k) (N : ℕ → ℕ) {p : ℕ} [Fact p.Prime]
  [CharP k p] {w : (κ → ℤ) →+ Γ}

theorem leadingLine_lineData_toricSeq (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0)
    (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    leadingLine (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j))) =
      leadingLine (optWeight w (w (n j))) (lineData (piPart p (taylorPoly n c F₀ j))) := by
  rw [leadingLine_lineData, leadingLine_lineData, leadingLine_piPart_toricSeq n c N hn hc]

theorem lineCoeff_toricSeq (hn : ∀ i, 0 < w (n i)) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ)
    {α : Option κ → ℤ}
    (hα : α ∈ leadingLine (optWeight w (w (n j))) (lineData (piPart p (taylorPoly n c F₀ j)))) :
    lineCoeff (piPart p (toricSeq n c N p F₀ j)) α =
      (∏ i ∈ range j, c i ^ N i) ^ p * lineCoeff (piPart p (taylorPoly n c F₀ j)) α := by
  rw [leadingLine_lineData] at hα
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hα
  exact (lineCoeff_toVec _ a).trans
    ((coeff_piPart_toricSeq n c N hn F₀ j ha).trans
      (congrArg (fun x => (∏ i ∈ range j, c i ^ N i) ^ p * x) (lineCoeff_toVec _ a).symm))

/-- **Lemma 11.45.1, part 3** (Volume 9 of the handbook). The pair `j` of the formal toric process is degenerate for the residue `c'` if and only if the leading line of `π(Ψ_j)` is degenerate for `c'`. Here `bs` is the basis of the chart, for example `chainBasis (n j)`. -/
theorem isDegenerate_toricSeq_iff [Fintype κ] (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ))
    (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ)
    {α₀ : Option κ → ℤ} {c' : k} :
    IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j)))
        (lineCoeff (piPart p (toricSeq n c N p F₀ j))) α₀ c' ↔
      IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (taylorPoly n c F₀ j)))
        (lineCoeff (piPart p (taylorPoly n c F₀ j))) α₀ c' :=
  isDegenerate_congr bs (pow_ne_zero _ (prod_ne_zero_of_ne_zero c N hc j))
    (leadingLine_lineData_toricSeq n c N hn hc F₀ j)
    fun _ hα => lineCoeff_toricSeq n c N hn F₀ j hα

/-- **Lemma 11.45.1, part 3, the last claim** (Volume 9 of the handbook). For two families of choices `N` and `N'`, the pairs `j` have the same leading line, so the same kind and the same height, and one is degenerate if and only if the other is. So these data do not depend on the choices `N_i`. -/
theorem toricSeq_indep [Fintype κ] (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ))
    (N' : ℕ → ℕ) (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) (F₀ : k[(κ → ℤ) × ℕ]) (j : ℕ)
    {α₀ : Option κ → ℤ} {c' : k} :
    leadingLine (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j))) =
        leadingLine (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N' p F₀ j))) ∧
      (IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N p F₀ j)))
          (lineCoeff (piPart p (toricSeq n c N p F₀ j))) α₀ c' ↔
        IsDegenerate bs p (optWeight w (w (n j))) (lineData (piPart p (toricSeq n c N' p F₀ j)))
          (lineCoeff (piPart p (toricSeq n c N' p F₀ j))) α₀ c') :=
  ⟨(leadingLine_lineData_toricSeq n c N hn hc F₀ j).trans
      (leadingLine_lineData_toricSeq n c N' hn hc F₀ j).symm,
    (isDegenerate_toricSeq_iff n c N bs hn hc F₀ j).trans
      (isDegenerate_toricSeq_iff n c N' bs hn hc F₀ j).symm⟩

omit [Fact p.Prime] [CharP k p] [IsOrderedAddMonoid Γ] [LinearOrder Γ] in
theorem suppIn_row_le_pow {Y : k[(κ → ℤ) × ℕ]} (hY : SuppIn (fun b => b.2 ≤ 1) Y) (l : ℕ) :
    SuppIn (fun b => b.2 ≤ l) (Y ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero]
    exact suppIn_one (by simp)
  | succ l ih =>
    rw [pow_succ]
    refine ih.mul hY fun a b ha hb => ?_
    rw [Prod.snd_add]
    omega

omit [Fact p.Prime] [CharP k p] [IsOrderedAddMonoid Γ] [LinearOrder Γ] in
/-- The degree of `Ψ_j` in `T` is at most the degree of `F₀` in `t`. -/
theorem suppIn_row_taylorPoly {F₀ : k[(κ → ℤ) × ℕ]} {d : ℕ} (hd : SuppIn (fun a => a.2 ≤ d) F₀)
    (j : ℕ) : SuppIn (fun a => a.2 ≤ d) (taylorPoly n c F₀ j) := by
  have hY : SuppIn (fun b => b.2 ≤ 1) (arcPart n c j + single (arcM n j, 1) (1 : k)) :=
    (suppIn_sum _ _ fun i _ => suppIn_single (by simp) _).add (suppIn_single (S := fun b : (κ → ℤ) × ℕ => b.2 ≤ 1) le_rfl _)
  rw [taylorPoly, substT_eq_sum]
  refine suppIn_sum _ _ fun a ha => ?_
  refine (suppIn_single (S := fun b => b.2 = 0) rfl _).mul (suppIn_row_le_pow hY a.2) ?_
  intro b e hb he
  rw [Prod.snd_add, hb, zero_add]
  exact he.trans (hd a ha)

omit [Fact p.Prime] [CharP k p] [IsOrderedAddMonoid Γ] [LinearOrder Γ] in
theorem suppIn_of_piPart {S : (κ → ℤ) × ℕ → Prop} {P : k[(κ → ℤ) × ℕ]} (h : SuppIn S P) :
    SuppIn S (piPart p P) := by
  intro a ha
  apply h a
  rw [Finsupp.mem_support_iff] at ha ⊢
  rw [coeff_piPart] at ha
  intro h0
  simp [h0] at ha

/-- **Lemma 11.45.1, part 4, the first claim** (Volume 9 of the handbook). If each exponent `(A, l)` of `F₀` has `l ≤ d`, then the height `h_j` of the leading line of `F_j'` is at most `d`. -/
theorem height_toricSeq_le (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0) {F₀ : k[(κ → ℤ) × ℕ]}
    {d : ℕ} (hd : SuppIn (fun a => a.2 ≤ d) F₀) (j : ℕ) :
    height none (leadingLine (optWeight w (w (n j)))
      (lineData (piPart p (toricSeq n c N p F₀ j)))) ≤ d := by
  rw [leadingLine_lineData_toricSeq n c N hn hc]
  exact height_le_of_suppIn (suppIn_of_piPart (suppIn_row_taylorPoly n c hd j)) _ _

end Indep

/-! ### Case A below the bound (Theorem 11.45.2) -/

section CaseA

variable {κ : Type*} {k : Type*} [Field k] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (n : ℕ → κ → ℤ) (c : ℕ → k) {w : (κ → ℤ) →+ Γ}

/-- The value `γ_j = w(M_{j+1})` is positive. -/
theorem arcValue_pos (hn : ∀ i, 0 < w (n i)) (j : ℕ) : 0 < w (arcM n (j + 1)) := by
  rw [arcM, map_sum]
  exact sum_pos (fun i _ => hn i) (nonempty_range_iff.2 (Nat.succ_ne_zero j))

/-- The values `γ_j = w(M_{j+1})` increase. -/
theorem arcValue_mono (hn : ∀ i, 0 < w (n i)) {j j' : ℕ} (h : j ≤ j') :
    w (arcM n (j + 1)) ≤ w (arcM n (j' + 1)) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [arcM_succ n (_ + 1), map_add]
    exact (lt_add_of_pos_right _ (hn _)).le

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem le_nsmul_self {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {γ : Γ} (hγ : 0 ≤ γ) {l : ℕ} (hl : l ≠ 0) : γ ≤ l • γ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  rw [succ_nsmul]
  exact le_add_of_nonneg_left (nsmul_nonneg hγ l)

/-- **The rows of `Ψ_j`** (Volume 9, the remark after Lemma 11.45.1, of the handbook). If each exponent `(A, l)` of `F₀` has `w(A) ≥ 0`, then each term `x ^ B T ^ l` of `Ψ_j` has the value at least `l γ_j` for the weight `w_{1,j}`. -/
theorem suppIn_rowValue_taylorPoly (hn : ∀ i, 0 < w (n i)) {F₀ : k[(κ → ℤ) × ℕ]}
    (hF : ∀ a ∈ F₀.coeff.support, 0 ≤ w a.1) (j : ℕ) :
    SuppIn (fun b => b.2 • w (arcM n (j + 1)) ≤ rowWeight w (w (n j)) b)
      (taylorPoly n c F₀ j) := by
  have hS : ∀ a b : (κ → ℤ) × ℕ, a.2 • w (arcM n (j + 1)) ≤ rowWeight w (w (n j)) a →
      b.2 • w (arcM n (j + 1)) ≤ rowWeight w (w (n j)) b →
      (a + b).2 • w (arcM n (j + 1)) ≤ rowWeight w (w (n j)) (a + b) := by
    intro a b ha hb
    rw [Prod.snd_add, add_nsmul, map_add]
    exact add_le_add ha hb
  have hY : SuppIn (fun b => b.2 • w (arcM n (j + 1)) ≤ rowWeight w (w (n j)) b)
      (arcPart n c j + single (arcM n j, 1) (1 : k)) := by
    refine (suppIn_sum _ _ fun i _ => suppIn_single ?_ _).add (suppIn_single ?_ _)
    · simp only [rowWeight_apply, zero_nsmul, add_zero]
      exact (arcValue_pos n hn i).le
    · simp only [rowWeight_apply, one_nsmul, arcM_succ, map_add, le_refl]
  rw [taylorPoly, substT_eq_sum]
  refine suppIn_sum _ _ fun a ha => ?_
  refine SuppIn.mul (suppIn_single ?_ _) (SuppIn.pow ?_ hS hY a.2) hS
  · simp only [rowWeight_apply, zero_nsmul, add_zero]
    exact hF a ha
  · simp

/-- **The Taylor polynomials stabilize** (Volume 9, the proof of Theorem 11.45.2, of the handbook). The terms `x ^ B` of the row `0` of `Ψ_j` with `w(B) < γ_j` are those of `Ψ_{j+1}`. So they are the terms of `f̂ = F₀(x, ψ)` with `w(B) < γ_j`. -/
theorem coeff_taylorPoly_succ (hn : ∀ i, 0 < w (n i)) {F₀ : k[(κ → ℤ) × ℕ]}
    (hF : ∀ a ∈ F₀.coeff.support, 0 ≤ w a.1) (j : ℕ) {B : κ → ℤ}
    (hB : w B < w (arcM n (j + 1))) :
    (taylorPoly n c F₀ (j + 1)).coeff (B, 0) = (taylorPoly n c F₀ j).coeff (B, 0) := by
  have hinv := suppIn_rowValue_taylorPoly n c hn hF j
  have hD : SuppIn (fun b => b.2 ≠ 0 ∨ w (arcM n (j + 1)) ≤ w b.1)
      (substT (chainY (n j) (c j)) (taylorPoly n c F₀ j) - taylorPoly n c F₀ j) := by
    rw [eq_sum_single (taylorPoly n c F₀ j), map_sum, ← sum_sub_distrib]
    refine suppIn_sum _ _ fun a ha => ?_
    by_cases h2 : a.2 = 0
    · have : substT (chainY (n j) (c j)) (single a ((taylorPoly n c F₀ j).coeff a)) =
          single a ((taylorPoly n c F₀ j).coeff a) := by
        rw [substT_single, h2, pow_zero, mul_one]
        congr 1
        exact Prod.ext rfl h2.symm
      rw [this, sub_self]
      exact suppIn_zero _
    refine SuppIn.sub ?_
      (suppIn_single (S := fun b : (κ → ℤ) × ℕ => b.2 ≠ 0 ∨ w (arcM n (j + 1)) ≤ w b.1)
        (Or.inl h2) _)
    rw [substT_single]
    refine (suppIn_single (S := fun b => b = (a.1, 0)) rfl _).mul
      (suppIn_chainY_pow (n j) (c j) a.2) ?_
    rintro b d rfl ⟨hd, -⟩
    right
    have h3 : a.2 • w (arcM n (j + 1)) ≤ rowWeight w (w (n j)) a := hinv a ha
    rw [rowWeight_apply] at h3
    rw [Prod.fst_add, hd, map_add, map_nsmul]
    exact (le_nsmul_self (arcValue_pos n hn j).le h2).trans h3
  have h := hD.coeff_eq_zero (a := (B, 0))
    fun h => h.elim (fun h' => h' rfl) fun h' => absurd hB (not_lt.2 h')
  rw [coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h
  rw [taylorPoly_succ]
  exact h

theorem coeff_taylorPoly_of_le (hn : ∀ i, 0 < w (n i)) {F₀ : k[(κ → ℤ) × ℕ]}
    (hF : ∀ a ∈ F₀.coeff.support, 0 ≤ w a.1) {j j' : ℕ} (hj : j ≤ j') {B : κ → ℤ}
    (hB : w B < w (arcM n (j + 1))) :
    (taylorPoly n c F₀ j').coeff (B, 0) = (taylorPoly n c F₀ j).coeff (B, 0) := by
  induction hj with
  | refl => rfl
  | step hle ih =>
    rw [coeff_taylorPoly_succ n c hn hF _ (hB.trans_le (arcValue_mono n hn hle)), ih]

/-- **Theorem 11.45.2, for `π(Ψ_j)`** (Volume 9 of the handbook). Let `w` be injective, let the exponents `(A, l)` of `F₀` have `w(A) ≥ 0`, and let `Ê ∉ p ℤ ^ m` with `w(Ê) < γ_j`. Assume that `x ^ Ê` is a term of the row `0` of `Ψ_j`, and that the row `0` of `Ψ_j` has no term `x ^ B` with `B ∉ p ℤ ^ m` and `w(B) < w(Ê)`. By `coeff_taylorPoly_of_le` these terms are those of `f̂ = F₀(x, ψ)`, so this says that `Ê` is the initial exponent of `π(f̂)` and `κ = w(Ê) < γ_j`. Then the leading line of `π(Ψ_j)` is the one point `(Ê, 0)`. -/
theorem leadingLine_piPart_taylorPoly_eq (hn : ∀ i, 0 < w (n i)) {F₀ : k[(κ → ℤ) × ℕ]}
    (hF : ∀ a ∈ F₀.coeff.support, 0 ≤ w a.1) (hw : Function.Injective w) {p : ℕ}
    {E : κ → ℤ} (hE : ¬ ∀ i, (p : ℤ) ∣ E i) (j : ℕ) (hEj : w E < w (arcM n (j + 1)))
    (hu : (taylorPoly n c F₀ j).coeff (E, 0) ≠ 0)
    (hmin : ∀ B, w B < w E → (¬ ∀ i, (p : ℤ) ∣ B i) → (taylorPoly n c F₀ j).coeff (B, 0) = 0) :
    leadingLine (rowWeight w (w (n j))) (piPart p (taylorPoly n c F₀ j)).coeff.support =
      {(E, 0)} := by
  classical
  have hinv := suppIn_rowValue_taylorPoly n c hn hF j
  have hcoef : ∀ b, b ∈ (piPart p (taylorPoly n c F₀ j)).coeff.support →
      ¬ IsLat p b ∧ b ∈ (taylorPoly n c F₀ j).coeff.support := by
    intro b hb
    rw [Finsupp.mem_support_iff, coeff_piPart] at hb
    by_cases hl : IsLat p b
    · simp [hl] at hb
    · simp only [hl, ↓reduceIte] at hb
      exact ⟨hl, Finsupp.mem_support_iff.2 hb⟩
  have hE0 : (E, 0) ∈ (piPart p (taylorPoly n c F₀ j)).coeff.support := by
    have hl : ¬ IsLat p (E, 0) := fun h => hE h.1
    rw [Finsupp.mem_support_iff, coeff_piPart]
    simpa [hl] using hu
  have hWE : rowWeight w (w (n j)) (E, 0) = w E := by simp [rowWeight_apply]
  have key : ∀ b ∈ (piPart p (taylorPoly n c F₀ j)).coeff.support,
      w E ≤ rowWeight w (w (n j)) b ∧ (rowWeight w (w (n j)) b ≤ w E → b = (E, 0)) := by
    intro b hb
    obtain ⟨hl, hb'⟩ := hcoef b hb
    by_cases h2 : b.2 = 0
    · have hb1 : rowWeight w (w (n j)) b = w b.1 := by simp [rowWeight_apply, h2]
      have hnot : ¬ ∀ i, (p : ℤ) ∣ b.1 i := fun h => hl ⟨h, by rw [h2]; exact dvd_zero p⟩
      have hge : w E ≤ w b.1 := by
        by_contra hlt
        have h0 := hmin b.1 (not_le.1 hlt) hnot
        have hbeq : b = (b.1, 0) := Prod.ext rfl h2
        rw [← hbeq] at h0
        exact Finsupp.mem_support_iff.1 hb' h0
      refine ⟨hb1 ▸ hge, fun hle => ?_⟩
      rw [hb1] at hle
      exact Prod.ext (hw (le_antisymm hle hge)) h2
    · have hlt : w E < rowWeight w (w (n j)) b :=
        hEj.trans_le ((le_nsmul_self (arcValue_pos n hn j).le h2).trans (hinv b hb'))
      exact ⟨hlt.le, fun hle => absurd hlt (not_lt.2 hle)⟩
  ext b
  rw [mem_leadingLine, mem_singleton]
  constructor
  · rintro ⟨hb, h⟩
    exact (key b hb).2 (hWE ▸ h _ hE0)
  · rintro rfl
    exact ⟨hE0, fun b hb => hWE ▸ (key b hb).1⟩

/-- **Theorem 11.45.2** (Volume 9 of the handbook). Under the hypotheses of `leadingLine_piPart_taylorPoly_eq`, with `w(n_i) > 0` and `c_i ≠ 0`, the leading line of `F_j'` for the weight `w_{1,j}` is the one point `(Ê, 0)`, for each choice of the `N_i`. -/
theorem leadingLine_piPart_toricSeq_eq (N : ℕ → ℕ) (hn : ∀ i, 0 < w (n i)) (hc : ∀ i, c i ≠ 0)
    {F₀ : k[(κ → ℤ) × ℕ]} (hF : ∀ a ∈ F₀.coeff.support, 0 ≤ w a.1) (hw : Function.Injective w)
    {p : ℕ} [Fact p.Prime] [CharP k p] {E : κ → ℤ} (hE : ¬ ∀ i, (p : ℤ) ∣ E i) (j : ℕ)
    (hEj : w E < w (arcM n (j + 1))) (hu : (taylorPoly n c F₀ j).coeff (E, 0) ≠ 0)
    (hmin : ∀ B, w B < w E → (¬ ∀ i, (p : ℤ) ∣ B i) → (taylorPoly n c F₀ j).coeff (B, 0) = 0) :
    leadingLine (rowWeight w (w (n j))) (piPart p (toricSeq n c N p F₀ j)).coeff.support =
      {(E, 0)} := by
  rw [leadingLine_piPart_toricSeq n c N hn hc]
  exact leadingLine_piPart_taylorPoly_eq n c hn hF hw hE j hEj hu hmin

/-- **Theorem 11.45.2, the nondegeneracy** (Volume 9 of the handbook). Under the hypotheses of `leadingLine_piPart_toricSeq_eq`, the pair `j` is nondegenerate in the chart `chainBasis (n_j)`, for each residue `c'`. So the pair `j` stops. -/
theorem not_isDegenerate_toricSeq [Fintype κ] (N : ℕ → ℕ) (hn : ∀ i, 0 < w (n i))
    (hc : ∀ i, c i ≠ 0) {F₀ : k[(κ → ℤ) × ℕ]} (hF : ∀ a ∈ F₀.coeff.support, 0 ≤ w a.1)
    (hw : Function.Injective w) {p : ℕ} [Fact p.Prime] [CharP k p] {E : κ → ℤ}
    (hE : ¬ ∀ i, (p : ℤ) ∣ E i) (j : ℕ) (hEj : w E < w (arcM n (j + 1)))
    (hu : (taylorPoly n c F₀ j).coeff (E, 0) ≠ 0)
    (hmin : ∀ B, w B < w E → (¬ ∀ i, (p : ℤ) ∣ B i) → (taylorPoly n c F₀ j).coeff (B, 0) = 0)
    (c' : k) :
    ¬ IsDegenerate (chainBasis (n j)) p (optWeight w (w (n j)))
      (lineData (piPart p (toricSeq n c N p F₀ j)))
      (lineCoeff (piPart p (toricSeq n c N p F₀ j))) (toVec (E, 0)) c' := by
  rw [isDegenerate_toricSeq_iff n c N _ hn hc]
  intro h
  have hL : leadingLine (optWeight w (w (n j))) (lineData (piPart p (taylorPoly n c F₀ j))) =
      {toVec (E, 0)} := by
    rw [leadingLine_lineData, leadingLine_piPart_taylorPoly_eq n c hn hF hw hE j hEj hu hmin,
      map_singleton]
    rfl
  have hkind : ¬ ∀ i, (p : ℤ) ∣ chartB (chainBasis (n j)) (toVec (E, 0)) i := by
    intro hd
    refine hE fun i => ?_
    have := hd i
    rw [chartB, chainBasis_repr_some] at this
    simpa [toVec] using this
  have h1 := h.1 hkind
  rw [linePoly, hL, sum_singleton, sub_self, Int.toNat_zero, pow_zero, mul_one,
    Polynomial.eval_C, lineCoeff_toVec, coeff_piPart] at h1
  have hl : ¬ IsLat p (E, 0) := fun h => hE h.1
  simp only [hl, ↓reduceIte] at h1
  exact hu h1

/-- The index `j₀` of Theorem 11.45.2 exists: if `γ_j → Λ` and `κ < Λ`, then `κ < γ_j` for some `j`. -/
theorem exists_lt_of_tendsto {R : Type*} [TopologicalSpace R] [LinearOrder R]
    [OrderTopology R] {γ : ℕ → R} {Λ κ' : R} (hγ : Filter.Tendsto γ Filter.atTop (nhds Λ))
    (hκ : κ' < Λ) : ∃ j, κ' < γ j :=
  (hγ.eventually (lt_mem_nhds hκ)).exists

end CaseA

/-! ### Constant height (Lemma 11.45.3) -/

section ConstantHeight

open Polynomial

variable {k : Type*} [Field k]

/-- **The polynomial of Lemma 11.45.3, part 1** (Volume 9 of the handbook). If `deg q ≤ h ≤ ord_c q` and `q ≠ 0`, then `deg q = h` and `q = u (ζ - c) ^ h`. -/
theorem eq_C_mul_pow_of_le_rootMultiplicity {q : k[X]} (hq : q ≠ 0) {c : k} {h : ℕ}
    (hdeg : q.natDegree ≤ h) (hμ : h ≤ q.rootMultiplicity c) :
    q.natDegree = h ∧ q = C q.leadingCoeff * (X - C c) ^ h := by
  have he : q.natDegree = h :=
    le_antisymm hdeg (hμ.trans (T7NewtonHeight.rootMultiplicity_le_natDegree' c q))
  obtain ⟨r, hr⟩ := (pow_dvd_pow (X - C c) hμ).trans (pow_rootMultiplicity_dvd q c)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hq hr
  have hdr : q.natDegree = h + r.natDegree := by
    rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  obtain ⟨r0, rfl⟩ : ∃ r0, r = C r0 := ⟨r.coeff 0, eq_C_of_natDegree_eq_zero (by omega)⟩
  refine ⟨he, ?_⟩
  rw [hr, Polynomial.leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X_sub_C, one_pow, one_mul,
    leadingCoeff_C, mul_comm]

variable {κ : Type*} [Fintype κ] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {n : κ → ℤ} {w : (Option κ → ℤ) →+ Γ} {F : Finset (Option κ → ℤ)}
  {u : (Option κ → ℤ) → k} {α₀ : Option κ → ℤ}

omit [IsOrderedAddMonoid Γ] in
theorem chartC_chainBasis (α : Option κ → ℤ) : chartC (chainBasis n) α = α none :=
  chainBasis_repr_none n α

omit [IsOrderedAddMonoid Γ] in
theorem chartB_chainBasis (α : Option κ → ℤ) (i : κ) :
    chartB (chainBasis n) α i = α (some i) + α none * n i :=
  chainBasis_repr_some n α i

omit [IsOrderedAddMonoid Γ] in
/-- The degree of `q` is at most `h - l₀`, where `l₀ = α₀_t` is the lowest point and `h` is the height of the line. -/
theorem natDegree_linePoly_le (h0 : 0 ≤ α₀ none) :
    (linePoly (chainBasis n) w F u α₀).natDegree ≤
      height none (leadingLine w F) - (α₀ none).toNat := by
  refine natDegree_sum_le_of_forall_le _ _ fun α hα => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have hh : (α none).toNat ≤ height none (leadingLine w F) :=
    le_sup (f := fun α : Option κ → ℤ => (α none).toNat) hα
  rw [chartC_chainBasis, chartC_chainBasis]
  omega

/-- **Lemma 11.45.3, part 1** (Volume 9 of the handbook). Let the leading line of `F` in the chart `chainBasis n` be of the first kind and degenerate for `c ≠ 0`, with lowest point `α₀`, and let the exponents of `F` have `α_t ≥ 0`. Let `(e, h)` be a point of the leading line of `f₁'` with `h` the height of the line of `F`, that is, `h_{j+1} = h_j = h`. Then `l₀ = α₀_t = 0`, `deg q = h` and `q = u (ζ - c) ^ h` with `u ≠ 0`. -/
theorem eq_pow_of_isLeadingStepPoint {p N : ℕ} {c : k} (hc : c ≠ 0) {τ : Γ} (hτ : 0 < τ)
    (h₀ : α₀ ∈ leadingLine w F) (hlow : ∀ α ∈ leadingLine w F, α₀ none ≤ α none)
    (hr : w (chainBasis n none) = 0) (hx : ∀ α : Option κ → ℤ, α none = 0 → w α = 0 → α = 0)
    (hu : u α₀ ≠ 0) (hF0 : ∀ α ∈ F, 0 ≤ α none) (hN : 0 ≤ (p : ℤ) * N + α₀ none)
    (hk : ¬ ∀ i, (p : ℤ) ∣ chartB (chainBasis n) α₀ i) {e : κ → ℤ}
    (hlead : IsLeadingStepPoint (chainBasis n) w F u p N c τ e (height none (leadingLine w F))) :
    α₀ none = 0 ∧
      (linePoly (chainBasis n) w F u α₀).natDegree = height none (leadingLine w F) ∧
      (linePoly (chainBasis n) w F u α₀).rootMultiplicity c = height none (leadingLine w F) ∧
      linePoly (chainBasis n) w F u α₀ =
        C (linePoly (chainBasis n) w F u α₀).leadingCoeff *
          (X - C c) ^ height none (leadingLine w F) := by
  have hlow' : ∀ α ∈ leadingLine w F, chartC (chainBasis n) α₀ ≤ chartC (chainBasis n) α := by
    intro α hα
    rw [chartC_chainBasis, chartC_chainBasis]
    exact hlow α hα
  have hN' : 0 ≤ (p : ℤ) * N + chartC (chainBasis n) α₀ := by
    rw [chartC_chainBasis]
    exact hN
  obtain ⟨hμK, hμ⟩ := exists_isStepPoint_of_not_dvd hc h₀ hlow' hr hx hu hN' hk
  have hj := le_of_isLeadingStepPoint hτ h₀ hr hμ hlead
  have h0 := hF0 α₀ (mem_leadingLine.1 h₀).1
  have hK := natDegree_linePoly_le (n := n) (w := w) (F := F) (u := u) h0
  have hq := linePoly_ne_zero (o := none) h₀ hlow' hr hx hu
  have hh0 : (α₀ none).toNat ≤ height none (leadingLine w F) :=
    le_sup (f := fun α : Option κ → ℤ => (α none).toNat) h₀
  have hl0 : α₀ none = 0 := by omega
  have hK' : (linePoly (chainBasis n) w F u α₀).natDegree ≤ height none (leadingLine w F) := by
    omega
  obtain ⟨hd, he⟩ := eq_C_mul_pow_of_le_rootMultiplicity hq hK' hj
  exact ⟨hl0, hd, by omega, he⟩

/-- **Lemma 11.45.3, part 2** (Volume 9 of the handbook). If `(e₀, μ)` with `e₀ = b(α₀)` is a point of `f₁'` and `(e, μ)` is a point of the leading line of `f₁'`, then `e = e₀`, and its value is `w(α₀) + μ τ`. With `μ = h`, the lowest point of the new line is `(E_j, h)`, so `E_{j+1} = E_j + h n_{j+1}` (`chartB_toVec`) and `g_{j+1} = g_j + h w(n_{j+1})`. -/
theorem eq_chartB_of_isLeadingStepPoint {ι : Type*} {bs : Module.Basis (Option κ) ℤ (ι → ℤ)}
    {w : (ι → ℤ) →+ Γ} {F : Finset (ι → ℤ)} {u : (ι → ℤ) → k} {α₀ : ι → ℤ} {o : ι}
    {p N : ℕ} {c : k} {τ : Γ} (h₀ : α₀ ∈ leadingLine w F) (hr : w (bs none) = 0)
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) {μ : ℕ}
    (hμ : IsStepPoint bs F u p N c (chartB bs α₀) μ) {e : κ → ℤ}
    (h : IsLeadingStepPoint bs w F u p N c τ e μ) :
    e = chartB bs α₀ ∧ stepWeight bs w τ e μ = w α₀ + μ • τ := by
  have hle := h.2 _ _ hμ
  obtain ⟨α, hα, rfl⟩ := exists_of_isStepPoint h.1
  rw [stepWeight, stepWeight, ← map_eq_map_sum_chartB bs w hr,
    ← map_eq_map_sum_chartB bs w hr] at hle
  have hwα : w α ≤ w α₀ := le_of_add_le_add_right hle
  have hmin := (mem_leadingLine.1 h₀).2 α hα
  have hαL : α ∈ leadingLine w F :=
    mem_leadingLine.2 ⟨hα, fun b hb => hwα.trans ((mem_leadingLine.1 h₀).2 b hb)⟩
  have hb := (mem_leadingLine_iff bs hr hx h₀ hα).1 hαL
  refine ⟨hb, ?_⟩
  rw [stepWeight, ← map_eq_map_sum_chartB bs w hr, le_antisymm hwα hmin]

omit [IsOrderedAddMonoid Γ] in
/-- The new exponent: in the chart `chainBasis n'` the point `x ^ e t ^ h` has `b = e + h n'`. So `E_{j+1} = E_j + h n_{j+1}`. -/
theorem chartB_toVec (n' : κ → ℤ) (e : κ → ℤ) (h : ℕ) :
    chartB (chainBasis n') (toVec (e, h)) = e + h • n' := by
  funext i
  rw [chartB_chainBasis, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  rfl

omit [IsOrderedAddMonoid Γ] in
/-- **Lemma 11.45.3, the last claim, first part** (Volume 9 of the handbook). Let the exponents of `F` lie outside `p ℤ ^ (m + 1)`, and let the leading line be of the second kind. Then no point `α` of the line has `p ∣ α_t`. -/
theorem not_dvd_of_second_kind {p : ℕ} (hr : w (chainBasis n none) = 0)
    (hx : ∀ α : Option κ → ℤ, α none = 0 → w α = 0 → α = 0)
    (hFp : ∀ α ∈ F, ¬ ∀ o, (p : ℤ) ∣ α o) (h₀ : α₀ ∈ leadingLine w F)
    (hk : ∀ i, (p : ℤ) ∣ chartB (chainBasis n) α₀ i) {α : Option κ → ℤ}
    (hα : α ∈ leadingLine w F) : ¬ (p : ℤ) ∣ α none := by
  intro hd
  have hαF := (mem_leadingLine.1 hα).1
  have hb := (mem_leadingLine_iff (chainBasis n) hr hx h₀ hαF).1 hα
  refine hFp α hαF fun o => ?_
  cases o with
  | none => exact hd
  | some i =>
    have h1 := hk i
    rw [← hb, chartB_chainBasis] at h1
    have h2 : (p : ℤ) ∣ α none * n i := dvd_mul_of_dvd_left hd _
    have h3 := dvd_sub h1 h2
    rwa [add_sub_cancel_right] at h3

omit [IsOrderedAddMonoid Γ] in
/-- **Lemma 11.45.3, the last claim** (Volume 9 of the handbook). A leading line of the second kind and of height `1` is the one point `α₀`, and it is nondegenerate for each `c`. So the pair stops. -/
theorem second_kind_height_one {p : ℕ} [Fact p.Prime] (hr : w (chainBasis n none) = 0)
    (hx : ∀ α : Option κ → ℤ, α none = 0 → w α = 0 → α = 0)
    (hFp : ∀ α ∈ F, ¬ ∀ o, (p : ℤ) ∣ α o) (hF0 : ∀ α ∈ F, 0 ≤ α none)
    (h₀ : α₀ ∈ leadingLine w F) (hk : ∀ i, (p : ℤ) ∣ chartB (chainBasis n) α₀ i)
    (hh : height none (leadingLine w F) = 1) (hu : u α₀ ≠ 0) (c : k) :
    leadingLine w F = {α₀} ∧ ¬ IsDegenerate (chainBasis n) p w F u α₀ c := by
  have hone : ∀ α ∈ leadingLine w F, α none = 1 := by
    intro α hα
    have h1 : (α none).toNat ≤ 1 :=
      hh ▸ le_sup (f := fun α : Option κ → ℤ => (α none).toNat) hα
    have h2 := hF0 α (mem_leadingLine.1 hα).1
    have h3 := not_dvd_of_second_kind hr hx hFp h₀ hk hα
    have h4 : α none ≠ 0 := fun h => h3 (h ▸ dvd_zero _)
    omega
  have hL : leadingLine w F = {α₀} := by
    ext α
    rw [mem_singleton]
    refine ⟨fun hα => ?_, fun h => h ▸ h₀⟩
    have hb := (mem_leadingLine_iff (chainBasis n) hr hx h₀ (mem_leadingLine.1 hα).1).1 hα
    funext o
    cases o with
    | none => rw [hone α hα, hone α₀ h₀]
    | some i =>
      have h1 := congrFun hb i
      rw [chartB_chainBasis, chartB_chainBasis, hone α hα, hone α₀ h₀] at h1
      omega
  refine ⟨hL, fun h => hu ?_⟩
  have h2 := h.2 hk
  rw [linePoly, hL, sum_singleton, sub_self, Int.toNat_zero, pow_zero, mul_one, derivative_C,
    eval_C, eval_zero, mul_zero, add_zero, chartC_chainBasis, hone α₀ h₀, Int.cast_one,
    one_mul] at h2
  exact h2

end ConstantHeight

/-! ### Hasse derivatives and the theorem of Lucas -/

section Hasse

open Polynomial

variable {R : Type*} [CommRing R]

/-- **Exercise 11.45.3, the first claim** (Volume 9 of the handbook). `(g^{[1]})^{[l]} = (l + 1) g^{[l+1]}`, that is, `(g^{[1]})^{[l-1]} = l g^{[l]}`. -/
theorem hasseDeriv_derivative (l : ℕ) (g : R[X]) :
    hasseDeriv l (derivative g) = (l + 1) • hasseDeriv (l + 1) g := by
  have h := congrArg (fun φ => φ g) (hasseDeriv_comp (R := R) l 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, hasseDeriv_one', LinearMap.smul_apply] at h
  rw [h, Nat.choose_succ_self_right]

/-- If `p ∤ l`, then `l` is a unit in a ring of characteristic `p`. -/
theorem isUnit_natCast_of_not_dvd {p : ℕ} [Fact p.Prime] [CharP R p] {l : ℕ} (hl : ¬ p ∣ l) :
    IsUnit (l : R) := by
  have h : (l : ZMod p) ≠ 0 := fun h => hl ((CharP.cast_eq_zero_iff (ZMod p) p l).1 h)
  have := (IsUnit.mk0 _ h).map (ZMod.castHom (dvd_refl p) R)
  rwa [map_natCast] at this

/-- **Exercise 11.45.3, the second claim** (Volume 9 of the handbook). If `∂g/∂t = 0`, then `g^{[l]} = 0` for each `l` with `p ∤ l`. So the rows `l` with `p ∤ l` of `F₀` are empty in Step 1 of the proof of Theorem 11.45.7. -/
theorem hasseDeriv_eq_zero_of_derivative_eq_zero {p : ℕ} [Fact p.Prime] [CharP R p] {g : R[X]}
    (hg : derivative g = 0) {l : ℕ} (hl : ¬ p ∣ l) : hasseDeriv l g = 0 := by
  rcases l with _ | l
  · exact absurd (dvd_zero p) hl
  · have h := hasseDeriv_derivative l g
    rw [hg, map_zero] at h
    have hu := isUnit_natCast_of_not_dvd (R := R) hl
    ext n
    have h2 := congrArg (fun P => P.coeff n) h
    simp only [Polynomial.coeff_zero, Polynomial.coeff_smul] at h2
    rw [nsmul_eq_mul] at h2
    rw [Polynomial.coeff_zero]
    exact hu.mul_right_eq_zero.1 h2.symm

/-- **The algebra of Lemma 11.45.6, part 3** (Volume 9 of the handbook). If `p ∤ l` and `g^{[l]} ≠ 0`, then `(g^{[1]})^{[l-1]} ≠ 0`, so `g^{[1]} ≠ 0`. -/
theorem hasseDeriv_derivative_ne_zero {p : ℕ} [Fact p.Prime] [CharP R p] {g : R[X]} {l : ℕ}
    (hl : ¬ p ∣ l) (hg : hasseDeriv l g ≠ 0) :
    hasseDeriv (l - 1) (derivative g) ≠ 0 ∧ derivative g ≠ 0 := by
  rcases l with _ | l
  · exact absurd (dvd_zero p) hl
  · have hu := isUnit_natCast_of_not_dvd (R := R) hl
    have h1 : hasseDeriv l (derivative g) ≠ 0 := by
      rw [hasseDeriv_derivative]
      intro h0
      apply hg
      ext n
      have h2 := congrArg (fun P => P.coeff n) h0
      simp only [Polynomial.coeff_zero, Polynomial.coeff_smul] at h2
      rw [nsmul_eq_mul] at h2
      rw [Polynomial.coeff_zero]
      exact hu.mul_right_eq_zero.1 h2
    refine ⟨h1, fun h0 => h1 ?_⟩
    rw [h0, map_zero]

/-- **The binomial coefficients of Theorem 11.45.7** (Volume 9 of the handbook). If `p ∣ h` and `p ∤ l`, then `p ∣ C(h, l)`. So in characteristic `p` the coefficient of `ζ ^ l` in `(ζ - c) ^ h` is `0`. -/
theorem prime_dvd_choose_of_dvd {p h l : ℕ} (hp : p.Prime) (hh : p ∣ h) (hl : ¬ p ∣ l) :
    p ∣ h.choose l := by
  rcases l with _ | l
  · exact absurd (dvd_zero p) hl
  rcases h with _ | h
  · simp
  have e := Nat.add_one_mul_choose_eq h l
  have : p ∣ (h + 1).choose (l + 1) * (l + 1) := e ▸ dvd_mul_of_dvd_left hh _
  exact (hp.dvd_mul.1 this).resolve_right hl

/-- **Exercise 11.45.3, the last claim** (Volume 9 of the handbook). If `p ^ e` is the exact power of `p` that divides `l`, then `p ∤ C(l, p ^ e)`. The proof uses the theorem of Lucas. -/
theorem not_dvd_choose_pow {p : ℕ} [hp : Fact p.Prime] {e l : ℕ} (he : p ^ e ∣ l)
    (he' : ¬ p ^ (e + 1) ∣ l) : ¬ p ∣ l.choose (p ^ e) := by
  induction e generalizing l with
  | zero => simpa using he'
  | succ e ih =>
    obtain ⟨l', rfl⟩ : p ∣ l := (dvd_pow_self p (Nat.succ_ne_zero e)).trans he
    have h1 : p ^ e ∣ l' := by
      rw [pow_succ'] at he
      exact Nat.dvd_of_mul_dvd_mul_left hp.out.pos he
    have h2 : ¬ p ^ (e + 1) ∣ l' := fun h => he' (by rw [pow_succ' p (e + 1)]; exact mul_dvd_mul_left p h)
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * l') (k := p ^ (e + 1))
      (p := p)
    rw [pow_succ', Nat.mul_mod_right, Nat.mul_mod_right, Nat.choose_self, one_mul,
      Nat.mul_div_cancel_left _ hp.out.pos, Nat.mul_div_cancel_left _ hp.out.pos] at hL
    intro hd
    exact ih h1 h2 (Nat.modEq_zero_iff_dvd.1 (hL.symm.trans (Nat.modEq_zero_iff_dvd.2 (by
      rwa [pow_succ'] at hd))))

/-- **Theorem 11.45.7, part 2, the last claim** (Volume 9 of the handbook). In characteristic `p`, `(ζ - c) ^ (p m) = (ζ ^ p - c ^ p) ^ m`. -/
theorem X_sub_C_pow_mul {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] (c : k)
    (m : ℕ) : (X - C c) ^ (p * m) = (X ^ p - C (c ^ p)) ^ m := by
  rw [pow_mul, sub_pow_char, ← C_pow]

end Hasse

section Rigid

open Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
/-- **Step 3 of the proof of Theorem 11.45.7** (Volume 9 of the handbook). If `q` has no term `ζ ^ l` with `l ≥ 2` and `p ∤ l`, and the coefficient of `ζ` is not `0`, then `q' = u_1` is a nonzero constant. So `ord_c q ≤ 1` for each `c`. -/
theorem rootMultiplicity_le_one {q : k[X]} (hrow : ∀ l, 2 ≤ l → ¬ p ∣ l → q.coeff l = 0)
    (h1 : q.coeff 1 ≠ 0) (c : k) : q.rootMultiplicity c ≤ 1 := by
  have hq : q ≠ 0 := fun h => h1 (by rw [h, Polynomial.coeff_zero])
  have hd : derivative q = C (q.coeff 1) := by
    ext n
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C]
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hp : p ∣ n + 2
      · have : ((n + 1 : ℕ) : k) + 1 = 0 := by
          exact_mod_cast (CharP.cast_eq_zero_iff k p _).2 hp
        rw [this, mul_zero]
      · rw [hrow (n + 2) (by omega) hp, zero_mul]
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff hq).1 hlt
  have : (derivative q).eval c = 0 := by
    rw [hr]
    simp [derivative_mul, derivative_pow]
  rw [hd, eval_C] at this
  exact h1 this

/-- **The rigid shape, Theorem 11.45.7, parts 1 and 2** (Volume 9 of the handbook). Let `q = u (ζ - c) ^ h` with `u ≠ 0` be the polynomial of a line of the first kind, as in Lemma 11.45.3. Assume Step 1 of the proof: `q` has no term `ζ ^ l` with `l ≥ 2` and `p ∤ l`. Assume `ord_c q ≥ 2`. In the handbook this holds because `h_{j+1} = h* ≥ 2` (Corollary 11.45.5 and Lemma 11.40.3, part 2). Then each term of `q` has its exponent in `p ℕ`, `p ∣ h`, `p ≤ h`, and `q = u (ζ ^ p - c ^ p) ^ (h / p)`. Step 1 and `ord_c q ≥ 2` are hypotheses here. In the handbook they come from Lemma 11.45.6 and Corollary 11.45.5, which use the claim of Lemma 11.42.11. -/
theorem rigid_line {q : k[X]} {u c : k} {h : ℕ} (hq : q = C u * (X - C c) ^ h) (hu : u ≠ 0)
    (hrow : ∀ l, 2 ≤ l → ¬ p ∣ l → q.coeff l = 0) (hμ : 2 ≤ q.rootMultiplicity c) :
    (∀ l, ¬ p ∣ l → q.coeff l = 0) ∧ p ∣ h ∧ p ≤ h ∧ q = C u * (X ^ p - C (c ^ p)) ^ (h / p) := by
  have hall : ∀ l, ¬ p ∣ l → q.coeff l = 0 := by
    intro l hl
    rcases l with _ | _ | l
    · exact absurd (dvd_zero p) hl
    · by_contra h1
      have := rootMultiplicity_le_one hrow h1 c
      omega
    · exact hrow _ (by omega) hl
  have hmon : ((X - C c) ^ h).Monic := (monic_X_sub_C c).pow h
  have hdeg : ((X - C c) ^ h).natDegree = h := by
    rw [(monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hcoeff : q.coeff h = u := by
    have h1 := hmon.coeff_natDegree
    rw [hdeg] at h1
    rw [hq, Polynomial.coeff_C_mul, h1, mul_one]
  have hdvd : p ∣ h := by
    by_contra hph
    exact hu (hcoeff ▸ hall h hph)
  have hh : h ≠ 0 := by
    rintro rfl
    rw [hq, pow_zero, mul_one, rootMultiplicity_C] at hμ
    omega
  refine ⟨hall, hdvd, Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hdvd, ?_⟩
  rw [hq, ← X_sub_C_pow_mul, Nat.mul_div_cancel' hdvd]

/-- **Exercise 11.45.4, the arithmetic** (Volume 9 of the handbook). If `p = 2`, `p ∣ h*`, `p ≤ h*` and `h* ≤ deg_t F₀ ≤ 3`, then `h* = 2`. -/
theorem eq_two_of_char_two {h : ℕ} (hp : p = 2) (hdvd : p ∣ h) (hle : p ≤ h) (h3 : h ≤ 3) :
    h = 2 := by
  subst hp
  omega

end Rigid

section Limits

open Filter Topology

/-- **The constant height** (Volume 9 of the handbook, Lemma 11.42.5, part 2, as used in Step 3 of the proof of Theorem 11.45.7). A decreasing sequence of natural numbers is constant from some index `J` on. -/
theorem exists_forall_eq {h : ℕ → ℕ} (hle : ∀ j, h (j + 1) ≤ h j) : ∃ J, ∀ j, J ≤ j → h j = h J := by
  classical
  have hanti : Antitone h := antitone_nat_of_succ_le hle
  have hex : ∃ v, ∃ J, h J = v := ⟨h 0, 0, rfl⟩
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  refine ⟨J, fun j hj => le_antisymm (hanti hj) ?_⟩
  rw [hJ]
  exact Nat.find_min' hex ⟨j, rfl⟩

/-- **Theorem 11.45.7, part 3, the sum** (Volume 9 of the handbook). If `g_{j+1} = g_j + h* (γ_{j+1} - γ_j)` for `j ≥ J`, then `g_j = g_J + h* (γ_j - γ_J)` for `j ≥ J`. -/
theorem eq_add_mul_sub {g γ : ℕ → ℝ} {H : ℝ} {J : ℕ}
    (hg : ∀ j, J ≤ j → g (j + 1) = g j + H * (γ (j + 1) - γ j)) :
    ∀ j, J ≤ j → g j = g J + H * (γ j - γ J) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => ring
  | succ j hj ih =>
    rw [hg j hj, ih]
    ring

/-- **Step 1 of the proof of Theorem 11.45.7** (Volume 9 of the handbook). If `γ_j → Λ` and `β₁ - β_l < (l - 1) Λ`, then `β₁ + γ_j < β_l + l γ_j` for all large `j`. The inequality `β₁ - β_l < (l - 1) Λ` is Lemma 11.45.6, part 3, a claim through Lemma 11.42.11, and it is a hypothesis here. -/
theorem eventually_lt_add_mul {γ : ℕ → ℝ} {Λ β₁ β : ℝ} {l : ℕ}
    (hγ : Tendsto γ atTop (𝓝 Λ)) (h : β₁ - β < (l - 1) * Λ) :
    ∀ᶠ j in atTop, β₁ + γ j < β + l * γ j := by
  have hT : Tendsto (fun j => ((l : ℝ) - 1) * γ j) atTop (𝓝 (((l : ℝ) - 1) * Λ)) :=
    hγ.const_mul _
  filter_upwards [hT.eventually (lt_mem_nhds h)] with j hj
  linarith

/-- **Theorem 11.45.7, part 4, the limit** (Volume 9 of the handbook). If `γ_j → Λ` and `g_J + h* (γ_j - γ_J) < β₁ + γ_j` for all large `j`, then `g_∞ = g_J + h* (Λ - γ_J) ≤ β₁ + Λ`. -/
theorem le_of_eventually_lt {γ : ℕ → ℝ} {Λ g β : ℝ} {H : ℝ} {J : ℕ}
    (hγ : Tendsto γ atTop (𝓝 Λ)) (h : ∀ᶠ j in atTop, g + H * (γ j - γ J) < β + γ j) :
    g + H * (Λ - γ J) ≤ β + Λ :=
  le_of_tendsto_of_tendsto (((hγ.sub_const (γ J)).const_mul H).const_add g) (hγ.const_add β)
    (h.mono fun _ hj => hj.le)

/-- **Theorem 11.45.7, part 3, the limit** (Volume 9 of the handbook). If `γ_j → Λ`, then `g_J + h* (γ_j - γ_J) → g_J + h* (Λ - γ_J) = g_∞`. -/
theorem tendsto_add_mul_sub {γ : ℕ → ℝ} {Λ g : ℝ} {H : ℝ} {J : ℕ}
    (hγ : Tendsto γ atTop (𝓝 Λ)) :
    Tendsto (fun j => g + H * (γ j - γ J)) atTop (𝓝 (g + H * (Λ - γ J))) :=
  ((hγ.sub_const (γ J)).const_mul H).const_add g

end Limits

/-! ### The tree of degenerate paths -/

section Tree

variable {α : Type*}

/-- A path of the tree: each entry `l[i]` is a child of the prefix `l.take i` for the relation `D`. In Lemma 11.45.9, `D l (n, c)` says that after the prefix `l` the polynomial `π(Ψ_i)` is not `0`, its leading line is degenerate for `c`, and `n` is the next exponent. -/
def IsPath (D : List α → α → Prop) (l : List α) : Prop :=
  ∀ i (hi : i < l.length), D (l.take i) (getElem l i hi)

/-- The node `l` has descendants of each depth. -/
def Extends (D : List α → α → Prop) (l : List α) : Prop :=
  ∀ d, ∃ r, IsPath D (l ++ r) ∧ d ≤ r.length

/-- If each node has finitely many children and `l` has descendants of each depth, then some child of `l` has descendants of each depth. This is the step of the lemma of König. -/
theorem exists_child_extends {D : List α → α → Prop} (hfin : ∀ l, Set.Finite {a | D l a})
    {l : List α} (hl : Extends D l) : ∃ a, D l a ∧ Extends D (l ++ [a]) := by
  by_contra H
  push Not at H
  have hb : ∀ a ∈ (hfin l).toFinset, ∃ d, ∀ r, IsPath D (l ++ [a] ++ r) → r.length < d := by
    intro a ha
    have h := H a ((hfin l).mem_toFinset.1 ha)
    simp only [Extends, not_forall, not_exists, not_and, not_le] at h
    exact h
  choose! d hd using hb
  obtain ⟨r, hr, hlen⟩ := hl ((hfin l).toFinset.sup d + 1)
  obtain ⟨a, r', rfl⟩ : ∃ a r', r = a :: r' := by
    rcases r with _ | ⟨a, r'⟩
    · simp at hlen
    · exact ⟨a, r', rfl⟩
  have hD : D l a := by
    have := hr l.length (by simp)
    simpa using this
  have ha : a ∈ (hfin l).toFinset := (hfin l).mem_toFinset.2 hD
  have h1 := hd a ha r' (by simpa using hr)
  have h2 := Finset.le_sup (f := d) ha
  simp only [List.length_cons] at hlen
  omega

/-- **Lemma 11.45.9, part 3** (Volume 9 of the handbook). Let each node of the tree have finitely many children. If the tree has no infinite branch, then there is a depth `d` such that each path has a length less than `d`. This is the lemma of König, in the form: an infinite tree with finite branching has an infinite branch. -/
theorem exists_bound_of_finite {D : List α → α → Prop} (hfin : ∀ l, Set.Finite {a | D l a})
    (hinf : ∀ f : ℕ → α, ∃ i, ¬ D ((List.range i).map f) (f i)) :
    ∃ d, ∀ l, IsPath D l → l.length < d := by
  by_contra H
  push Not at H
  have h0 : Extends D [] := fun d => by
    obtain ⟨l, hl, hd⟩ := H d
    exact ⟨l, by simpa using hl, hd⟩
  let next : {l // Extends D l} → {l // Extends D l} := fun l =>
    ⟨l.1 ++ [(exists_child_extends hfin l.2).choose], (exists_child_extends hfin l.2).choose_spec.2⟩
  let L : ℕ → {l // Extends D l} := fun n => next^[n] ⟨[], h0⟩
  let f : ℕ → α := fun n => (exists_child_extends hfin (L n).2).choose
  have hL : ∀ n, (L n).1 = (List.range n).map f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [L, Function.iterate_succ_apply'] at ih ⊢
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  obtain ⟨i, hi⟩ := hinf f
  apply hi
  rw [← hL i]
  exact (exists_child_extends hfin (L i).2).choose_spec.1

/-- **Lemma 11.45.9, part 1, the exponents** (Volume 9 of the handbook). Let `w` be injective. The exponents `n` such that two points `(A, l)` and `(A', l')` of a finite set with `l ≠ l'` have the same value `w(A) + l w(n)` form a finite set. With the finiteness of the roots of `q` or `Q'`, this gives that each node of the tree has finitely many children. -/
theorem finite_candidates {κ Γ : Type*} [AddCommGroup Γ] (S : Finset ((κ → ℤ) × ℕ))
    (w : (κ → ℤ) →+ Γ) (hw : Function.Injective w) :
    {n : κ → ℤ | ∃ a ∈ S, ∃ b ∈ S, a.2 ≠ b.2 ∧ w a.1 + a.2 • w n = w b.1 + b.2 • w n}.Finite := by
  have hsub : {n : κ → ℤ | ∃ a ∈ S, ∃ b ∈ S, a.2 ≠ b.2 ∧ w a.1 + a.2 • w n = w b.1 + b.2 • w n} ⊆
      ⋃ a ∈ S, ⋃ b ∈ S, {n | a.2 ≠ b.2 ∧ a.1 + a.2 • n = b.1 + b.2 • n} := by
    rintro n ⟨a, ha, b, hb, hne, h⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨a, ha, b, hb, hne, hw ?_⟩
    rw [map_add, map_add, map_nsmul, map_nsmul]
    exact h
  refine Set.Finite.subset (Set.Finite.biUnion S.finite_toSet fun a _ =>
    Set.Finite.biUnion S.finite_toSet fun b _ => Set.Subsingleton.finite ?_) hsub
  rintro n ⟨hne, hn⟩ n' ⟨-, hn'⟩
  funext i
  have h1 := congrFun hn i
  have h2 := congrFun hn' i
  simp only [Pi.add_apply, Pi.smul_apply] at h1 h2
  rw [nsmul_eq_mul, nsmul_eq_mul] at h1 h2
  have h3 : ((a.2 : ℤ) - b.2) * (n i - n' i) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (by omega) hne
  · linarith

end Tree

/-! ### Example 11.45.10 -/

section Example

/-- The exponents `n_j` of the Pell arc of Example 11.44.9. For `w(e_1) = 1` and `w(e_2) = √2` they have the value `(√2 - 1) ^ (j + 1)`. -/
def pellVec : ℕ → ℤ × ℤ
  | 0 => (-1, 1)
  | j + 1 => (2 * (pellVec j).2 - (pellVec j).1, (pellVec j).1 - (pellVec j).2)

/-- The value of `n_j` is `(√2 - 1) ^ (j + 1)`. -/
theorem pellVec_val (j : ℕ) :
    ((pellVec j).1 : ℝ) + (pellVec j).2 * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ (j + 1) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction j with
  | zero => simp [pellVec]; ring
  | succ j ih =>
    rw [pow_succ, ← ih]
    simp only [pellVec, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination (-(pellVec j).2 : ℝ) * hs

/-- The first exponents `n_0, ..., n_6` of the Pell arc. -/
theorem pellVec_list : (List.range 7).map pellVec =
    [(-1, 1), (3, -2), (-7, 5), (17, -12), (-41, 29), (99, -70), (-239, 169)] := by
  decide

/-- The partial sums `M_j = n_0 + ... + n_{j-1}` of the Pell arc. -/
def pellM (j : ℕ) : ℤ × ℤ := ∑ i ∈ range j, pellVec i

/-- **Example 11.45.10** (Volume 9 of the handbook). `M_1 = (-1, 1)`, `M_2 = (2, -1)`, `M_3 = (-5, 4)`, and so on up to `M_7`. -/
theorem pellM_list : (List.range 7).map (fun j => pellM (j + 1)) =
    [(-1, 1), (2, -1), (-5, 4), (12, -8), (-29, 21), (70, -49), (-169, 120)] := by
  decide

/-- **Example 11.45.10, the remark for `p = 3`** (Volume 9 of the handbook). None of `M_1, ..., M_7` lies in `3 ℤ ^ 2`. -/
theorem pellM_not_mem_three : ∀ j ∈ range 7, ¬ ((3 : ℤ) ∣ (pellM (j + 1)).1 ∧ (3 : ℤ) ∣ (pellM (j + 1)).2) := by
  decide

/-- **Example 11.45.10, the remark for `p = 2`** (Volume 9 of the handbook). The classes of `M_1, ..., M_4` modulo `2` are the four classes. -/
theorem pellM_mod_two : ((List.range 4).map fun j => ((pellM (j + 1)).1 % 2, (pellM (j + 1)).2 % 2)) =
    [(1, 1), (0, 1), (1, 0), (0, 0)] := by
  decide

/-- **Example 11.45.10 for `p = 3` and `J = 3`** (Volume 9 of the handbook). `D = (5, 1)` works: `D + M_{i+1} ∉ 3 ℤ ^ 2` and `D + M_{i+1} ∈ ℕ ^ 2` for each `i < 3`. -/
theorem example_D : ∀ j ∈ range 3, ¬ ((3 : ℤ) ∣ 5 + (pellM (j + 1)).1 ∧ (3 : ℤ) ∣ 1 + (pellM (j + 1)).2) ∧
    0 ≤ 5 + (pellM (j + 1)).1 ∧ 0 ≤ 1 + (pellM (j + 1)).2 := by
  decide

/-- **The bound of the Pell arc** (Volume 9 of the handbook, Example 11.44.9). `Λ = Σ_j w(n_j) = 1 / √2`. -/
theorem hasSum_pellVec :
    HasSum (fun j => ((pellVec j).1 : ℝ) + (pellVec j).2 * Real.sqrt 2) (1 / Real.sqrt 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (r := Real.sqrt 2 - 1) (by linarith) (by linarith)
  have hg' := hg.mul_left (Real.sqrt 2 - 1)
  have hne : Real.sqrt 2 - 1 ≠ 0 := by linarith
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have e : 1 - (Real.sqrt 2 - 1) = Real.sqrt 2 * (Real.sqrt 2 - 1) := by linear_combination -hs
  simp only [funext pellVec_val, pow_succ']
  convert hg' using 1
  rw [e]
  field_simp

/-- **Exercise 11.45.5, the last claim** (Volume 9 of the handbook). `17 - 7 √2 > Λ = 1 / √2`. -/
theorem exercise_five : 1 / Real.sqrt 2 < 17 - 7 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 3 / 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end Example

end T7BoundedArcs

end Singularity
