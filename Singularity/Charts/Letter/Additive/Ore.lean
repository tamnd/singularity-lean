/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Composition

/-!
# The Ore condition for p-polynomials

Statement C, issue #1435 (R1 block B3.3). Fix a subfield `E` of a field `κ` of characteristic `p`
in which every element has a `p`-th root. Coefficient lists with coefficients in `E` are closed
under sums and composition. A list `f` over `E` divides on the left by a nonzero list `b` over
`E`: `f` is the composite of `b` with a list `q` over `E`, plus a list over `E` of smaller degree
than `b`. Dividing repeatedly gives the Ore condition: for lists `a` and `b ≠ 0` over `E` there
is a nonzero list `u` over `E` with `a ∘ u = b ∘ Q` for some list `Q` over `E`, and one `u` serves
a finite family of pairs at once.

* `coeffsMem_zero`, `coeffsMem_one`, `coeffsMem_monomial`, `CoeffsMem.add`, `CoeffsMem.sub` and
  `CoeffsMem.additiveComp`: lists over a subfield.
* `exists_pow_eq_of_pow_mem` and `exists_pow_pow_eq_of_mem`: `p`-th roots in the subfield.
* `exists_eq_additiveComp_add_of_coeffsMem`: division on the left over the subfield.
* `exists_additiveComp_eq_additiveComp` and `exists_additiveComp_eq_additiveComp_finite`: the Ore
  condition, for one pair and for a finite family of pairs.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Polynomial

universe v w

section Subfield

variable (p : ℕ) {κ : Type v} [Field κ] (E : Subfield κ)

/-- The zero list is a list over `E`. -/
theorem coeffsMem_zero : CoeffsMem (E : Set κ) 0 := fun n => by
  show (0 : κ[X]).coeff n ∈ E
  rw [coeff_zero]
  exact zero_mem E

/-- The list `1` is a list over `E`. -/
theorem coeffsMem_one : CoeffsMem (E : Set κ) 1 := fun n => by
  show (1 : κ[X]).coeff n ∈ E
  rw [coeff_one]
  split_ifs
  exacts [one_mem E, zero_mem E]

/-- A monomial with coefficient in `E` is a list over `E`. -/
theorem coeffsMem_monomial (k : ℕ) {c : κ} (hc : c ∈ E) : CoeffsMem (E : Set κ) (monomial k c) :=
  fun n => by
    show (monomial k c).coeff n ∈ E
    rw [coeff_monomial]
    split_ifs
    exacts [hc, zero_mem E]

variable {E}

/-- The sum of two lists over `E` is a list over `E`. -/
theorem CoeffsMem.add {a b : κ[X]} (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a + b) := fun n => by
  show (a + b).coeff n ∈ E
  rw [coeff_add]
  exact add_mem (ha n) (hb n)

/-- The difference of two lists over `E` is a list over `E`. -/
theorem CoeffsMem.sub {a b : κ[X]} (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a - b) := fun n => by
  show (a - b).coeff n ∈ E
  rw [coeff_sub]
  exact sub_mem (ha n) (hb n)

/-- The composite of two lists over a subfield is a list over the subfield. -/
theorem CoeffsMem.additiveComp {a b : κ[X]} (ha : CoeffsMem (E : Set κ) a)
    (hb : CoeffsMem (E : Set κ) b) : CoeffsMem (E : Set κ) (Letter.additiveComp p a b) := fun n => by
  show (Letter.additiveComp p a b).coeff n ∈ E
  rw [Letter.additiveComp, Polynomial.sum, finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  rw [Polynomial.sum, finsetSum_coeff]
  refine sum_mem fun j _ => ?_
  rw [coeff_monomial]
  split_ifs
  exacts [mul_mem (ha i) (pow_mem (hb j) _), zero_mem E]

/-- In a perfect field, a subfield that holds every element whose `p`-th power it holds has all
`p`-th roots of its elements. -/
theorem exists_pow_eq_of_pow_mem [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (hE : ∀ x : κ, x ^ p ∈ E → x ∈ E) : ∀ x ∈ E, ∃ y ∈ E, y ^ p = x := fun x hx => by
  obtain ⟨y, hy⟩ := surjective_frobenius κ p x
  rw [frobenius_def] at hy
  exact ⟨y, hE y (hy ▸ hx), hy⟩

/-- A subfield with all `p`-th roots of its elements has all `p ^ n`-th roots. -/
theorem exists_pow_pow_eq_of_mem (hE : ∀ x ∈ E, ∃ y ∈ E, y ^ p = x) (n : ℕ) :
    ∀ x ∈ E, ∃ y ∈ E, y ^ p ^ n = x := by
  induction n with
  | zero => exact fun x hx => ⟨x, hx, by rw [pow_zero, pow_one]⟩
  | succ n ih =>
    intro x hx
    obtain ⟨z, hz, rfl⟩ := ih x hx
    obtain ⟨y, hy, rfl⟩ := hE z hz
    exact ⟨y, hy, by rw [pow_succ', pow_mul]⟩

variable [hp : Fact p.Prime] [CharP κ p]

/-- Division on the left over a subfield with all `p`-th roots: a list `f` over `E` is the
composite of a nonzero list `b` over `E` with a list over `E`, plus a list over `E` of smaller
degree than `b`. -/
theorem exists_eq_additiveComp_add_of_coeffsMem (hE : ∀ x ∈ E, ∃ y ∈ E, y ^ p = x) {b : κ[X]}
    (hb : CoeffsMem (E : Set κ) b) (hb0 : b ≠ 0) {f : κ[X]} (hf : CoeffsMem (E : Set κ) f) :
    ∃ q r : κ[X], CoeffsMem (E : Set κ) q ∧ CoeffsMem (E : Set κ) r ∧
      f = Letter.additiveComp p b q + r ∧ r.degree < b.degree := by
  have hb' : (⊥ : WithBot ℕ) < b.degree := bot_lt_iff_ne_bot.2 (mt degree_eq_bot.1 hb0)
  suffices key : ∀ N, ∀ f : κ[X], CoeffsMem (E : Set κ) f → f.natDegree = N →
      ∃ q r : κ[X], CoeffsMem (E : Set κ) q ∧ CoeffsMem (E : Set κ) r ∧
        f = Letter.additiveComp p b q + r ∧ r.degree < b.degree from key _ f hf rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f hf h
  by_cases hlt : f.degree < b.degree
  · exact ⟨0, f, coeffsMem_zero E, hf, by rw [additiveComp_zero_right, zero_add], hlt⟩
  have hf0 : f ≠ 0 := fun h0 => hlt (by rw [h0, degree_zero]; exact hb')
  have hle : b.natDegree ≤ N := h ▸ natDegree_le_natDegree (not_lt.1 hlt)
  obtain ⟨c, hcE, hc⟩ := exists_pow_pow_eq_of_mem p hE b.natDegree _
    (div_mem (hf f.natDegree) (hb b.natDegree) : f.leadingCoeff / b.leadingCoeff ∈ E)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero), eq_comm, div_eq_zero_iff] at hc
    exact hc.elim (leadingCoeff_ne_zero.2 hf0) (leadingCoeff_ne_zero.2 hb0)
  set q₀ : κ[X] := monomial (N - b.natDegree) c with hq₀def
  have hq₀ : q₀ ≠ 0 := fun h0 => hc0 (by simpa [q₀] using h0)
  have hd : (Letter.additiveComp p b q₀).natDegree = N := by
    rw [natDegree_additiveComp p hb0 hq₀, natDegree_monomial_eq _ hc0]
    omega
  have hlc : (Letter.additiveComp p b q₀).leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_additiveComp, leadingCoeff_monomial, hc]
    field_simp [leadingCoeff_ne_zero.2 hb0]
  have hdeg : (f - Letter.additiveComp p b q₀).degree < f.degree := by
    refine degree_sub_lt_left ?_ hf0 hlc.symm
    rw [degree_eq_natDegree hf0, degree_eq_natDegree (additiveComp_ne_zero p hb0 hq₀), hd, h]
  have hq₀E : CoeffsMem (E : Set κ) q₀ := coeffsMem_monomial E _ hcE
  by_cases h0 : f - Letter.additiveComp p b q₀ = 0
  · refine ⟨q₀, 0, hq₀E, coeffsMem_zero E, ?_, by rw [degree_zero]; exact hb'⟩
    rw [add_zero, ← sub_eq_zero, h0]
  obtain ⟨q, r, hq, hr, e, hrd⟩ := ih _ (h ▸ natDegree_lt_natDegree h0 hdeg) _
    (hf.sub (hb.additiveComp p hq₀E)) rfl
  refine ⟨q₀ + q, r, hq₀E.add hq, hr, ?_, hrd⟩
  rw [additiveComp_add_right]
  linear_combination e

/-- The Ore condition over a subfield with all `p`-th roots: for lists `a` and `b ≠ 0` over `E`
there is a nonzero list `u` over `E` with `a ∘ u = b ∘ Q` for some list `Q` over `E`. -/
theorem exists_additiveComp_eq_additiveComp (hE : ∀ x ∈ E, ∃ y ∈ E, y ^ p = x) {b : κ[X]}
    (hb : CoeffsMem (E : Set κ) b) (hb0 : b ≠ 0) {a : κ[X]} (ha : CoeffsMem (E : Set κ) a) :
    ∃ u Q : κ[X], CoeffsMem (E : Set κ) u ∧ CoeffsMem (E : Set κ) Q ∧ u ≠ 0 ∧
      Letter.additiveComp p a u = Letter.additiveComp p b Q := by
  suffices key : ∀ N, ∀ b : κ[X], CoeffsMem (E : Set κ) b → b ≠ 0 → b.natDegree = N →
      ∀ a : κ[X], CoeffsMem (E : Set κ) a → ∃ u Q : κ[X], CoeffsMem (E : Set κ) u ∧
        CoeffsMem (E : Set κ) Q ∧ u ≠ 0 ∧ Letter.additiveComp p a u = Letter.additiveComp p b Q from
    key _ b hb hb0 rfl a ha
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro b hb hb0 hN a ha
  obtain ⟨q, r, hq, hr, rfl, hrd⟩ := exists_eq_additiveComp_add_of_coeffsMem p hE hb hb0 ha
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨1, Letter.additiveComp p q 1, coeffsMem_one E, hq.additiveComp p (coeffsMem_one E),
      one_ne_zero, ?_⟩
    rw [add_zero, additiveComp_assoc]
  obtain ⟨u, Q, hu, hQ, hu0, e⟩ := ih _ (hN ▸ natDegree_lt_natDegree hr0 hrd) r hr hr0 rfl b hb
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact additiveComp_ne_zero p hb0 hu0 (by rw [e, additiveComp_zero_right])
  refine ⟨Q, Letter.additiveComp p q Q + u, hQ, (hq.additiveComp p hQ).add hu, hQ0, ?_⟩
  rw [additiveComp_add_left, additiveComp_add_right, additiveComp_assoc, e]

/-- The Ore condition for a finite family of pairs: for lists `a l` and `b l ≠ 0` over `E` there
is one nonzero list `u` over `E` with `a l ∘ u = b l ∘ Q l` for lists `Q l` over `E`. -/
theorem exists_additiveComp_eq_additiveComp_finite {ι : Type w} [Finite ι]
    (hE : ∀ x ∈ E, ∃ y ∈ E, y ^ p = x) {a b : ι → κ[X]} (ha : ∀ l, CoeffsMem (E : Set κ) (a l))
    (hb : ∀ l, CoeffsMem (E : Set κ) (b l)) (hb0 : ∀ l, b l ≠ 0) :
    ∃ (u : κ[X]) (Q : ι → κ[X]), CoeffsMem (E : Set κ) u ∧ (∀ l, CoeffsMem (E : Set κ) (Q l)) ∧
      u ≠ 0 ∧ ∀ l, Letter.additiveComp p (a l) u = Letter.additiveComp p (b l) (Q l) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ (u : κ[X]) (Q : ι → κ[X]), CoeffsMem (E : Set κ) u ∧
      (∀ l, CoeffsMem (E : Set κ) (Q l)) ∧ u ≠ 0 ∧
        ∀ l ∈ s, Letter.additiveComp p (a l) u = Letter.additiveComp p (b l) (Q l) by
    obtain ⟨u, Q, hu, hQ, hu0, e⟩ := key Finset.univ
    exact ⟨u, Q, hu, hQ, hu0, fun l => e l (Finset.mem_univ l)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, coeffsMem_one E, fun _ => coeffsMem_zero E, one_ne_zero, by simp⟩
  | @insert m s hm ih =>
    obtain ⟨u, Q, hu, hQ, hu0, e⟩ := ih
    obtain ⟨v, R, hv, hR, hv0, e'⟩ :=
      exists_additiveComp_eq_additiveComp p hE (hb m) (hb0 m) ((ha m).additiveComp p hu)
    refine ⟨Letter.additiveComp p u v,
      Function.update (fun l => Letter.additiveComp p (Q l) v) m R, hu.additiveComp p hv,
      fun l => ?_, additiveComp_ne_zero p hu0 hv0, fun l hl => ?_⟩
    · by_cases hl : l = m
      · subst hl
        rw [Function.update_self]
        exact hR
      · rw [Function.update_of_ne hl]
        exact (hQ l).additiveComp p hv
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [Function.update_self, ← additiveComp_assoc, e']
      · have hne : l ≠ m := fun h => hm (h ▸ hl)
        rw [Function.update_of_ne hne, ← additiveComp_assoc, e l hl, additiveComp_assoc]

end Subfield

end Singularity.Charts.Letter
