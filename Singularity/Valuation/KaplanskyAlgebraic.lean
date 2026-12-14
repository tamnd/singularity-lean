/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Singularity.Valuation.T1HahnRepresentative

/-!
# Algebraic maximality gives best approximations

This file proves step D2 of the route to the hypothesis H2 for the base field of Target T1 (milestone S10). It is the theorem of Kaplansky on pseudo Cauchy nets of algebraic type, in the form that the route needs. The file is general. It does not use the base field of Target T1.

## The setting

Let `K` be a field, let `Ω` be an algebraically closed field over `K`, and let `u` be a valuation of `Ω` with values in a linearly ordered commutative group with zero. The rank of `u` is arbitrary. The valuation of `K` is the restriction of `u`. We use multiplicative notation: a smaller value means that two elements are nearer.

An intermediate field `E` of `Ω | K` is immediate (`Singularity.IsImmediateIn u E`) if each nonzero `y ∈ E` has the value of an element of `K`, and each `y ∈ E` of value `1` has an element `c ∈ K` with `u (y - c) < 1`. So `E` has the value group and the residue field of `K`. The field `K` is algebraically maximal in `Ω` (`Singularity.IsAlgebraicallyMaximalIn K u`) if each immediate algebraic intermediate field is `K`.

## Main results

* `Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn`: let `K` be algebraically maximal in `Ω`. Then each `α ∈ Ω` that is algebraic over `K` has a best approximation in `K`: some `b ∈ K` has `u (α - b) ≤ u (α - a)` for each `a ∈ K`.
* `Singularity.exists_limit_root`: let `α` be algebraic over `K` with no best approximation. Then some nonzero `Q ∈ K[X]` has a root `β` with `u (β - α) < u (α - a)` for each `a ∈ K`, and for each `R` of smaller degree the value `u (R(a))` is constant for `a` near `α`.
* `Singularity.isImmediateIn_adjoin_of_limit_root`: for this root `β`, the field `K(β)` is an immediate extension of `K`, and `β ∉ K`.
* `Singularity.eventually_valuation_eval₂_eq_of_hasseDeriv`: the lemma of Kaplansky on the Taylor expansion. Let `s` have the distance `d a` from each `a ∈ K`, let no `a` have a smallest distance, and let the values of the Hasse derivatives of `P` be constant for `a` near `s`. Then for `a` near `s` the value of `P(s)` is the value of `P(a)`, and `P(s) - P(a)` has a smaller value.
* `Singularity.exists_eventually_valuation_eval_eq`: if no root `γ` of `P` in `Ω` has `u (γ - α) < u (α - a)` for each `a ∈ K`, then the value `u (P(a))` is constant for `a` near `α`.

## The proof

Write `d(a) = u (α - a)` for `a ∈ K`. "For `a` near `α`" means for each `a` with `d(a) < d(a₀)`, for some `a₀` (`Singularity.approxFilter`). Assume that `α` has no best approximation. Then each `a` has some `a'` with `d(a') < d(a)`, and these sets are a filter base.

The dichotomy. Let `γ ∈ Ω`. If `d(a₁) ≤ u (γ - α)` for some `a₁`, then `u (a - γ) = u (γ - α)` for each `a` with `d(a) < d(a₁)`. Otherwise `u (γ - α) < d(a)` for each `a`, and then `u (γ - a) = d(a)` for each `a`. We call such a `γ` a limit. A polynomial `P ≠ 0` splits over `Ω`. If no root of `P` is a limit, then `u (P(a))` is the product of `u` of the leading coefficient and the constant values `u (a - γ)`, so it is constant for `a` near `α`.

The root. The element `α` is a limit and a root of its minimal polynomial. Let `Q ≠ 0` have the smallest degree among the polynomials with a root that is a limit, and let `β` be such a root. For `R` of smaller degree no root of `R` is a limit, so `u (R(a))` is constant near `α`. A limit `b ∈ K` would give `u (b - α) < u (α - b)`. So `β ∉ K`.

The Taylor expansion. Let `deg R < deg Q`. Then `R(β) = ∑_j R_j(a) (β - a) ^ j` with the Hasse derivatives `R_j`, and `deg R_j ≤ deg R`. Near `α` the values `u (R_j(a)) = c_j` are constant and `u (β - a) = d(a)`. For `i < j` with `c_i ≠ 0`, the equation `c_i d ^ i = c_j d ^ j` holds for at most one `d`, so near `α` the nonzero terms have different values. Take `a₁` near `α`, and `a₂` with `d(a₂) < d(a₁)`. If a term of index `j ≥ 1` were the largest at `a₂`, then `u (R(β)) = c_j d(a₂) ^ j < c_j d(a₁) ^ j`, which is at most `u (R(β))`. So the term of index `0` is the largest, and `u (R(β)) = u (R(a₂))` and `u (R(β) - R(a₂)) < u (R(a₂))`.

Immediacy. The minimal polynomial of `β` divides `Q`. Each `y ∈ K(β)` is `R(β)` with `R` the remainder of a polynomial by the minimal polynomial, so `deg R < deg Q`. The Taylor step gives `u (y) = u (R(a))` with `R(a) ∈ K`, and if `u (y) = 1`, then `u (y - R(a)) < 1`. So `K(β)` is an immediate algebraic extension of `K` and `β ∉ K`. This contradicts algebraic maximality.

## What is not proved

* The algebraic maximality of the base field `t1Base k ε` of Target T1 is not proved here. It is the hypothesis `Singularity.T1AlgebraicallyMaximal k ε` in `Singularity.Valuation.T1TranscendentalType`.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Lemmas 5 to 8 and Theorem 3.
-/

open Finset Polynomial

open scoped IntermediateField

namespace Singularity

section Definition

variable {K Ω Γ₁ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₁]

/-- **An immediate intermediate field.** Each nonzero `y ∈ E` has the value of an element of `K`, and each `y ∈ E` with `u y = 1` has `c ∈ K` with `u (y - c) < 1`. So `E` has the value group and the residue field of `K`. -/
def IsImmediateIn (u : Valuation Ω Γ₁) (E : IntermediateField K Ω) : Prop :=
  (∀ y ∈ E, y ≠ 0 → ∃ c : K, u y = u (algebraMap K Ω c)) ∧
    ∀ y ∈ E, u y = 1 → ∃ c : K, u (y - algebraMap K Ω c) < 1

variable (K) in
/-- **Algebraic maximality inside `Ω`.** Each intermediate field of `Ω | K` that is algebraic and immediate over `K` is `K`. If `K` is henselian and `Ω` is algebraic over `K`, this is the usual algebraic maximality of `K`. -/
def IsAlgebraicallyMaximalIn (u : Valuation Ω Γ₁) : Prop :=
  ∀ E : IntermediateField K Ω, Algebra.IsAlgebraic K E → IsImmediateIn u E → E = ⊥

end Definition

section Taylor

variable {K M Γ₀ : Type*} [Field K] [Field M] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The value of a polynomial at a limit** (Kaplansky, Lemma 8). Let `ι : K → M` keep the values, and let `s ∈ M` have the distance `d a` from each `a ∈ K`. Assume that no `a` has a smallest distance, and that the value of each Hasse derivative of `P` is eventually constant. Then eventually the value of `P(s)` is the value of `P(a)`, and if this value is not `0`, then `P(s) - P(a)` has a smaller value. The term of index `0` of the Taylor expansion of `P` at `a` dominates. -/
theorem eventually_valuation_eval₂_eq_of_hasseDeriv {v : Valuation K Γ₀}
    (u : Valuation M Γ₀) (ι : K →+* M) (hι : ∀ a, u (ι a) = v a) {d : K → Γ₀} {s : M}
    (hs : ∀ a, u (s - ι a) = d a) (hnb : ∀ a, ∃ a', d a' < d a) (P : K[X])
    (hT : ∀ j, ∃ β : Γ₀, ∀ᶠ a in approxFilter d, v ((hasseDeriv j P).eval a) = β) :
    ∀ᶠ a in approxFilter d, u (P.eval₂ ι s) = v (P.eval a) ∧
      (v (P.eval a) ≠ 0 → u (P.eval₂ ι s - ι (P.eval a)) < v (P.eval a)) := by
  have hd0 : ∀ a, d a ≠ 0 := fun a => by
    obtain ⟨a', h⟩ := hnb a
    exact (zero_le.trans_lt h).ne'
  -- the distance between two approximations
  have hdist : ∀ a a', d a' < d a → v (a' - a) = d a := fun a a' h => by
    rw [← hι, map_sub, show ι a' - ι a = (s - ι a) - (s - ι a') by ring,
      Valuation.map_sub_eq_of_lt_left _ (by rw [hs, hs]; exact h), hs]
  set n := P.natDegree
  choose β hβ using hT
  have hev : ∀ᶠ a in approxFilter d,
      (∀ j ∈ range (n + 1), v ((hasseDeriv j P).eval a) = β j) ∧
      ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i < j → β i ≠ 0 → β i * d a ^ i ≠ β j * d a ^ j := by
    refine ((Filter.eventually_all_finset _).2 fun j _ => hβ j).and
      ((Filter.eventually_all_finset _).2 fun i _ =>
        (Filter.eventually_all_finset _).2 fun j _ => ?_)
    by_cases hij : i < j
    · by_cases hb : β i = 0
      · exact Filter.Eventually.of_forall fun _ _ h => absurd hb h
      · exact (eventually_mul_pow_ne hd0 hb hij).mono fun _ h _ _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hij
  obtain ⟨a₀, h₀⟩ := eventually_approxFilter_iff.1 hev
  obtain ⟨a₁, ha₁⟩ := hnb a₀
  have hβ0 : ∀ a, d a < d a₀ → v (P.eval a) = β 0 := fun a ha => by
    have := (h₀ a ha).1 0 (by simp)
    rwa [hasseDeriv_zero'] at this
  have hmem : ∀ j ∈ Icc 1 n, j ∈ range (n + 1) := fun j hj =>
    mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hj).2)
  -- at `a₁` each term of index `j ≥ 1` is at most `β 0`
  have hstep : ∀ j ∈ Icc 1 n, β j * d a₁ ^ j ≤ β 0 := by
    intro j hj
    obtain ⟨a', ha'⟩ := hnb a₁
    have hterm : ∀ k ∈ Icc 1 n,
        v ((hasseDeriv k P).eval a₁) * v (a' - a₁) ^ k = β k * d a₁ ^ k := fun k hk => by
      rw [hdist a₁ a' ha', (h₀ a₁ ha₁).1 k (hmem k hk)]
    obtain ⟨kstar, hks, hmax⟩ :=
      (Icc 1 n).exists_max_image (fun k => β k * d a₁ ^ k) ⟨j, hj⟩
    refine (hmax j hj).trans ?_
    rcases eq_or_ne (β kstar * d a₁ ^ kstar) 0 with h0 | h0
    · rw [h0]
      exact zero_le
    have hdom := valuation_eval_sub_eval_eq_of_dominant v P a₁ a' hks fun k hk hne => by
      rw [hterm k hk, hterm kstar hks]
      refine lt_of_le_of_ne (hmax k hk) fun heq => ?_
      have hbk : β k ≠ 0 := fun h => h0 (by rw [← heq, h, zero_mul])
      have hbks : β kstar ≠ 0 := fun h => h0 (by rw [h, zero_mul])
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (h₀ a₁ ha₁).2 k hk kstar hks hlt hbk heq
      · exact (h₀ a₁ ha₁).2 kstar hks k hk hlt hbks heq.symm
    rw [hterm kstar hks] at hdom
    rw [← hdom]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [hβ0 a' (ha'.trans ha₁)]
    · rw [hβ0 a₁ ha₁]
  -- the value at the limit `s`
  refine eventually_approxFilter_iff.2 ⟨a₁, fun a₂ ha₂ => ?_⟩
  have ha₂₀ : d a₂ < d a₀ := ha₂.trans ha₁
  have hdeg : (P.map ι).natDegree = n := natDegree_map ι
  have hval : ∀ j ∈ Icc 1 (P.map ι).natDegree,
      u ((hasseDeriv j (P.map ι)).eval (ι a₂)) * u (s - ι a₂) ^ j = β j * d a₂ ^ j := by
    intro j hj
    rw [hdeg] at hj
    rw [hasseDeriv_map_eq, eval_map, eval₂_at_apply, hι, hs, (h₀ a₂ ha₂₀).1 j (hmem j hj)]
  have hP : u ((P.map ι).eval (ι a₂)) = β 0 := by
    rw [eval_map, eval₂_at_apply, hι, hβ0 a₂ ha₂₀]
  have hι₂ : ι (P.eval a₂) = (P.map ι).eval (ι a₂) := by
    rw [eval_map, eval₂_at_apply]
  rw [← eval_map, hβ0 a₂ ha₂₀, hι₂]
  rcases eq_or_ne (β 0) 0 with hb0 | hb0
  · -- all the terms are `0`
    refine ⟨?_, fun h => absurd hb0 h⟩
    rw [← hP]
    have hle := valuation_eval_sub_eval_le u (P.map ι) (ι a₂) s (g := 0) fun j hj => by
      rw [hval j hj]
      rw [hdeg] at hj
      have hz : β j * d a₁ ^ j = 0 := le_antisymm ((hstep j hj).trans hb0.le) zero_le
      rw [(mul_eq_zero.1 hz).resolve_right (pow_ne_zero _ (hd0 a₁)), zero_mul]
    have h0 := (Valuation.zero_iff u).1 (le_antisymm hle zero_le)
    rw [sub_eq_zero.1 h0]
  · have hlt : ∀ j ∈ Icc 1 (P.map ι).natDegree,
        u ((hasseDeriv j (P.map ι)).eval (ι a₂)) * u (s - ι a₂) ^ j < β 0 := by
      intro j hj
      rw [hval j hj]
      rw [hdeg] at hj
      rcases eq_or_ne (β j) 0 with hbj | hbj
      · rw [hbj, zero_mul]
        exact zero_lt_iff.2 hb0
      · calc β j * d a₂ ^ j < β j * d a₁ ^ j :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha₂ zero_le
                (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hj).1)) (zero_lt_iff.2 hbj)
          _ ≤ β 0 := hstep j hj
    refine ⟨?_, fun _ => ?_⟩
    · rw [← hP]
      exact valuation_eval_eq_of_constant_dominant u (P.map ι) (ι a₂) s fun j hj => by
        rw [hP]
        exact hlt j hj
    · rw [eval_sub_eval_eq_sum_hasseDeriv (P.map ι) le_rfl (ι a₂) s]
      exact u.map_sum_lt hb0 fun j hj => by
        rw [map_mul, map_pow]
        exact hlt j hj

end Taylor

section Algebraic

variable {K Ω Γ₁ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₁]
  (u : Valuation Ω Γ₁) {α : Ω}

/-- **The dichotomy of Kaplansky for a limit in `Ω`.** Let `γ ∈ Ω`. Either the value `u (a - γ)` is `u (γ - α)` for each `a ∈ K` near `α`, or `u (γ - α) < u (α - a)` for each `a ∈ K`. -/
theorem eventually_valuation_sub_eq_or_lt (γ : Ω) :
    (∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
        u (algebraMap K Ω a - γ) = u (γ - α)) ∨
      ∀ a : K, u (γ - α) < u (α - algebraMap K Ω a) := by
  by_cases h : ∀ a : K, u (γ - α) < u (α - algebraMap K Ω a)
  · exact Or.inr h
  · left
    push Not at h
    obtain ⟨a₁, h₁⟩ := h
    refine eventually_approxFilter_iff.2 ⟨a₁, fun a ha => ?_⟩
    have hlt : u (α - algebraMap K Ω a) < u (α - γ) := by
      rw [← Valuation.map_sub_swap u γ α]
      exact ha.trans_le h₁
    rw [show algebraMap K Ω a - γ = (α - γ) - (α - algebraMap K Ω a) by ring,
      Valuation.map_sub_eq_of_lt_left _ hlt, Valuation.map_sub_swap]

/-- **A limit has the distances of `α`.** If `u (γ - α) < u (α - a)`, then `u (γ - a) = u (α - a)`. -/
theorem valuation_sub_eq_of_lt {γ : Ω} {a : K} (h : u (γ - α) < u (α - algebraMap K Ω a)) :
    u (γ - algebraMap K Ω a) = u (α - algebraMap K Ω a) := by
  rw [show γ - algebraMap K Ω a = (α - algebraMap K Ω a) - (α - γ) by ring,
    Valuation.map_sub_eq_of_lt_left _ (by rwa [Valuation.map_sub_swap])]

/-- **Polynomials without a limit root** (Kaplansky, Lemma 5). Let `Ω` be algebraically closed, and let no root `γ` of `P ≠ 0` in `Ω` have `u (γ - α) < u (α - a)` for each `a ∈ K`. Then the value `u (P(a))` is constant for `a ∈ K` near `α`. -/
theorem exists_eventually_valuation_eval_eq [IsAlgClosed Ω] (P : K[X])
    (hP : P ≠ 0 → ∀ γ : Ω, aeval γ P = 0 →
      ∃ a : K, u (α - algebraMap K Ω a) ≤ u (γ - α)) :
    ∃ c : Γ₁, ∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
      u (algebraMap K Ω (P.eval a)) = c := by
  classical
  by_cases hP0 : P = 0
  · exact ⟨0, Filter.Eventually.of_forall fun a => by simp [hP0]⟩
  set s := (P.map (algebraMap K Ω)).roots with hs
  have hroot : ∀ γ ∈ s, ∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
      u (algebraMap K Ω a - γ) = u (γ - α) := by
    intro γ hγ
    refine (eventually_valuation_sub_eq_or_lt u γ).resolve_right fun h => ?_
    rw [hs, mem_roots_map_of_injective (algebraMap K Ω).injective hP0] at hγ
    obtain ⟨a, ha⟩ := hP hP0 γ (by rwa [aeval_def])
    exact (not_lt.2 ha) (h a)
  have hall := (Filter.eventually_all_finset s.toFinset).2 fun γ hγ =>
    hroot γ (Multiset.mem_toFinset.1 hγ)
  refine ⟨u (P.map (algebraMap K Ω)).leadingCoeff * (s.map fun γ => u (γ - α)).prod,
    hall.mono fun a ha => ?_⟩
  rw [← eval₂_hom, ← eval_map,
    (IsAlgClosed.splits (P.map (algebraMap K Ω))).eval_eq_prod_roots, map_mul,
    map_multiset_prod, Multiset.map_map]
  congr 1
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun γ hγ => ha γ (Multiset.mem_toFinset.2 hγ))

/-- **A root that is a limit** (Kaplansky, Lemma 8). Let `Ω` be algebraically closed, and let `α ∈ Ω` be algebraic over `K` with no best approximation in `K`. Then some `Q ≠ 0` over `K` has a root `β` with `u (β - α) < u (α - a)` for each `a ∈ K`, and for each `R` with `deg R < deg Q` the value `u (R(a))` is constant for `a ∈ K` near `α`. -/
theorem exists_limit_root [IsAlgClosed Ω] (hα : IsAlgebraic K α)
    (hno : ∀ b : K, ∃ a : K, u (α - algebraMap K Ω a) < u (α - algebraMap K Ω b)) :
    ∃ Q : K[X], Q ≠ 0 ∧ ∃ β : Ω, aeval β Q = 0 ∧
      (∀ a : K, u (β - α) < u (α - algebraMap K Ω a)) ∧
      ∀ R : K[X], R.natDegree < Q.natDegree → ∃ c : Γ₁,
        ∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
          u (algebraMap K Ω (R.eval a)) = c := by
  classical
  have hd0 : ∀ a : K, u (α - algebraMap K Ω a) ≠ 0 := fun a h => by
    obtain ⟨a', ha'⟩ := hno a
    rw [h] at ha'
    exact not_lt.2 zero_le ha'
  have hex : ∃ n : ℕ, ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree = n ∧ ∃ β : Ω, aeval β Q = 0 ∧
      ∀ a : K, u (β - α) < u (α - algebraMap K Ω a) :=
    ⟨_, minpoly K α, minpoly.ne_zero hα.isIntegral, rfl, α, minpoly.aeval K α, fun a => by
      rw [sub_self, map_zero]
      exact zero_lt_iff.2 (hd0 a)⟩
  obtain ⟨Q, hQ0, hQn, β, hβ, hlim⟩ := Nat.find_spec hex
  refine ⟨Q, hQ0, β, hβ, hlim, fun R hR => exists_eventually_valuation_eval_eq u R ?_⟩
  intro hR0 γ hγ
  by_contra hcon
  push Not at hcon
  exact Nat.find_min hex (hQn ▸ hR) ⟨R, hR0, rfl, γ, hγ, hcon⟩

/-- **The extension by a limit root is immediate** (Kaplansky, Theorem 3). Let `β ∈ Ω` be a root of `Q ≠ 0` with `u (β - α) < u (α - a)` for each `a ∈ K`. Let no `a ∈ K` have a smallest distance `u (α - a)`, and let the value `u (R(a))` be constant for `a` near `α` for each `R` with `deg R < deg Q`. Then `K(β)` is an immediate algebraic extension of `K`, and `β ∉ K`. -/
theorem isImmediateIn_adjoin_of_limit_root
    (hno : ∀ b : K, ∃ a : K, u (α - algebraMap K Ω a) < u (α - algebraMap K Ω b))
    {Q : K[X]} (hQ0 : Q ≠ 0) {β : Ω} (hβ : aeval β Q = 0)
    (hlim : ∀ a : K, u (β - α) < u (α - algebraMap K Ω a))
    (hT : ∀ R : K[X], R.natDegree < Q.natDegree → ∃ c : Γ₁,
      ∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
        u (algebraMap K Ω (R.eval a)) = c) :
    Algebra.IsAlgebraic K K⟮β⟯ ∧ IsImmediateIn u K⟮β⟯ ∧ β ∉ (⊥ : IntermediateField K Ω) := by
  have := approxFilter_neBot hno
  have hβint : IsIntegral K β := IsAlgebraic.isIntegral ⟨Q, hQ0, hβ⟩
  -- the values of the polynomials of small degree at `β`
  have hkey : ∀ R : K[X], R.natDegree < Q.natDegree →
      ∀ᶠ a in approxFilter (fun a : K => u (α - algebraMap K Ω a)),
        u (aeval β R) = u (algebraMap K Ω (R.eval a)) ∧
          (u (algebraMap K Ω (R.eval a)) ≠ 0 →
            u (aeval β R - algebraMap K Ω (R.eval a)) < u (algebraMap K Ω (R.eval a))) := by
    intro R hR
    have h := eventually_valuation_eval₂_eq_of_hasseDeriv (v := u.comap (algebraMap K Ω)) u
      (algebraMap K Ω) (fun _ => rfl) (fun a => valuation_sub_eq_of_lt u (hlim a)) hno R
      fun j => hT _ ((natDegree_hasseDeriv_le R j).trans_lt ((Nat.sub_le _ _).trans_lt hR))
    simpa only [aeval_def, Valuation.comap_apply] using h
  -- each element of `K(β)` is `R(β)` with `deg R < deg Q`
  have hmin : (minpoly K β).natDegree ≤ Q.natDegree :=
    (minpoly.monic hβint).natDegree_le_of_dvd hQ0 (minpoly.dvd K β hβ)
  have hrep : ∀ y ∈ K⟮β⟯, ∃ R : K[X], R.natDegree < Q.natDegree ∧ aeval β R = y := by
    intro y hy
    have hy' : y ∈ (K⟮β⟯).toSubalgebra := hy
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hy'
    exact ⟨P %ₘ minpoly K β,
      (natDegree_modByMonic_lt P (minpoly.monic hβint) (minpoly.ne_one K β)).trans_le hmin,
      aeval_modByMonic_eq_self_of_root (minpoly.aeval K β)⟩
  refine ⟨IntermediateField.isAlgebraic_adjoin_simple hβint, ⟨fun y hy _ => ?_, fun y hy hy1 => ?_⟩,
    fun h => ?_⟩
  · obtain ⟨R, hR, rfl⟩ := hrep y hy
    obtain ⟨a, ha, -⟩ := (hkey R hR).exists
    exact ⟨R.eval a, ha⟩
  · obtain ⟨R, hR, rfl⟩ := hrep y hy
    obtain ⟨a, ha, ha'⟩ := (hkey R hR).exists
    have h1 : u (algebraMap K Ω (R.eval a)) = 1 := ha.symm.trans hy1
    rw [h1] at ha'
    exact ⟨R.eval a, ha' one_ne_zero⟩
  · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 h
    have hb' := hlim b
    rw [← hb, Valuation.map_sub_swap] at hb'
    exact lt_irrefl _ hb'

/-- **Algebraic maximality gives best approximations** (D2; Kaplansky, Theorem 3). Let `Ω` be algebraically closed, and let `K` be algebraically maximal in `Ω` for `u`. Then each `α ∈ Ω` that is algebraic over `K` has a best approximation `b ∈ K`: `u (α - b) ≤ u (α - a)` for each `a ∈ K`. -/
theorem exists_bestApprox_of_isAlgebraicallyMaximalIn [IsAlgClosed Ω]
    (hK : IsAlgebraicallyMaximalIn K u) (hα : IsAlgebraic K α) :
    ∃ b : K, ∀ a : K, u (α - algebraMap K Ω b) ≤ u (α - algebraMap K Ω a) := by
  by_contra hno
  push Not at hno
  obtain ⟨Q, hQ0, β, hβ, hlim, hT⟩ := exists_limit_root u hα hno
  obtain ⟨halg, himm, hβK⟩ := isImmediateIn_adjoin_of_limit_root u hno hQ0 hβ hlim hT
  exact hβK (IntermediateField.adjoin_simple_eq_bot_iff.1 (hK _ halg himm))

end Algebraic

end Singularity
