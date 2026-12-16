/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.TateDivision
import Singularity.Flows.Proof.Action.TeichmullerLift

/-!
# The approximate homomorphism lift

This file is part 3b of item F37L of the plan for Statement F (issue #1434): it proves
`Singularity.Arc.ExistsApproximateHomLift` of `Proof/Action/RestrictedLiftDefs.lean`. Let
`(P, w)` be a field with an absolute value, `A ⊆ N` a ring with an affinoid presentation `a` over
a closed subfield `K'`, and `D` a lift of an action of the additive group on `A`. There is a map
`φ₁ : P → P[[X]]` whose coefficients lift the `D_m` on the unit ball of `A`, which is additive and
multiplicative on the unit ball up to series bounded by some `ε < 1`, and within `ε` of the
constants on `K'`.

## The argument

* The generators. For each generator `a_ν`, only finitely many `D_m a_ν` lie outside the open
  unit ball; the polynomial `α_ν = ∑_(m ≤ M_ν) D_m(a_ν) X^m` is a restricted series with constant
  term `a_ν`.
* Truncations. For a finite set `T` of exponents, the truncation of a series `c` in the variables
  of the presentation is a polynomial (`Singularity.Arc.truncOn`), and `c(α)` is approximated by
  the values `truncOn T c (α)` for large `T` (`Singularity.Arc.IsTruncApprox`). A polynomial with
  coefficients at most `δ` has a value at `α` bounded by `δ`, so these approximations are stable
  under differences and products.
* Congruences. A pair `(y, F)` with `|y| ≤ 1` is a congruence lift
  (`Singularity.Arc.IsCongrLift`) when the coefficients of `F` are at most `1` and
  `|F_m - D_m y| < 1` for every `m`. These pairs are closed under sums and products, by the rules
  for `D` modulo the open unit ball, and contain `(k, k)` for `k ∈ K'` and `(a_ν, α_ν)`. So every
  polynomial `q` over `K'` with coefficients at most `1` gives the pair `(q(a), q(α))`.
* The map. For `y` in the unit ball of `A` take a presentation `y = c(a)`, a finite set `S` of
  exponents outside which the coefficients of `c` are at most `1/2` and with `|y - truncOn S c (a)|
  < 1/2`, and put `φ₁(y) = truncOn S c (α) + (y - truncOn S c (a))`.
* The defects. The series with coefficients in `K'` that are restricted and have the value `0` at
  `a` form a restricted ideal `I`. Each defect of `φ₁` is, up to `1/2`, the value at `α` of a member
  `d` of `I` with coefficients at most `1`. One round of division
  (`Singularity.Arc.IsRestrictedIdeal.exists_division`) writes `d` as `∑_β q_β g_β` up to a
  remainder bounded by `ε₀ < 1`. The values `g_β(α)` have constant terms in the open unit ball, so
  all their coefficients are less than `1`, and finitely many restricted series give a common bound
  below `1`.

## Main definitions

* `Singularity.Arc.truncOn`: the truncation of a series to a finite set of exponents.
* `Singularity.Arc.IsFinRestricted`: a series with finitely many coefficients above every bound.
* `Singularity.Arc.IsTruncApprox`: a series approximates the values of the truncations of `c`.
* `Singularity.Arc.IsCongrLift`: a series whose coefficients lift the `D_m y`.

## Main results

* `Singularity.Arc.hasValueAt_of_approx`: values at a point of the unit polydisc from polynomial
  approximations.
* `Singularity.Arc.HasValueAt.mul_of_le`: the value of a product of restricted series.
* `Singularity.Arc.IsTruncApprox.mul`: truncation approximations of products.
* `Singularity.Arc.existsApproximateHomLift`: the approximate homomorphism lift.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Filter Topology

universe u

noncomputable section

namespace Singularity

namespace Arc

open Polydisc

section Trunc

variable {P σ : Type*} [Field P] [DecidableEq σ] {w : Valuation P ℝ≥0}

/-- The truncation of a series `c` to a finite set `T` of exponents, as a polynomial. -/
def truncOn (T : Finset (σ →₀ ℕ)) (c : MvPowerSeries σ P) : MvPolynomial σ P :=
  ∑ J ∈ T, MvPolynomial.monomial J (MvPowerSeries.coeff J c)

theorem coeff_truncOn (T : Finset (σ →₀ ℕ)) (c : MvPowerSeries σ P) (μ : σ →₀ ℕ) :
    (truncOn T c).coeff μ = if μ ∈ T then MvPowerSeries.coeff μ c else 0 := by
  simp [truncOn, MvPolynomial.coeff_monomial]

theorem coeff_coe_truncOn (T : Finset (σ →₀ ℕ)) (c : MvPowerSeries σ P) (μ : σ →₀ ℕ) :
    MvPowerSeries.coeff μ (truncOn T c : MvPowerSeries σ P) =
      if μ ∈ T then MvPowerSeries.coeff μ c else 0 := by
  rw [MvPolynomial.coeff_coe, coeff_truncOn]

theorem truncOn_sub (T : Finset (σ →₀ ℕ)) (c c' : MvPowerSeries σ P) :
    truncOn T (c - c') = truncOn T c - truncOn T c' := by
  ext μ
  simp only [MvPolynomial.coeff_sub, coeff_truncOn, map_sub]
  split_ifs <;> simp

omit [DecidableEq σ] in
theorem eval_truncOn (a : σ → P) (T : Finset (σ →₀ ℕ)) (c : MvPowerSeries σ P) :
    MvPolynomial.eval a (truncOn T c) =
      ∑ u ∈ T, MvPowerSeries.coeff u c * u.prod fun i e => a i ^ e := by
  simp [truncOn, MvPolynomial.eval_monomial]

theorem coeff_truncOn_mem {K' : Subfield P} {T : Finset (σ →₀ ℕ)} {c : MvPowerSeries σ P}
    (h : ∀ μ, MvPowerSeries.coeff μ c ∈ K') (μ : σ →₀ ℕ) : (truncOn T c).coeff μ ∈ K' := by
  rw [coeff_truncOn]
  split_ifs
  · exact h μ
  · exact K'.zero_mem

theorem coeff_truncOn_le {T : Finset (σ →₀ ℕ)} {c : MvPowerSeries σ P} {δ : ℝ≥0}
    (h : ∀ μ, w (MvPowerSeries.coeff μ c) ≤ δ) (μ : σ →₀ ℕ) : w ((truncOn T c).coeff μ) ≤ δ := by
  rw [coeff_truncOn]
  split_ifs
  · exact h μ
  · simp

/-- Outside `T` the coefficients of `c` are those of `c` minus its truncation. -/
theorem coeff_sub_truncOn_le {T : Finset (σ →₀ ℕ)} {c : MvPowerSeries σ P} {δ : ℝ≥0}
    (h : ∀ μ ∉ T, w (MvPowerSeries.coeff μ c) ≤ δ) (μ : σ →₀ ℕ) :
    w (MvPowerSeries.coeff μ (c - (truncOn T c : MvPowerSeries σ P))) ≤ δ := by
  rw [map_sub, coeff_coe_truncOn]
  split_ifs with hμ
  · simp
  · simpa using h μ hμ

/-- A truncation of `c` to a set containing the support of `p` is as close to `p` as `c` is. -/
theorem coeff_truncOn_sub_le {T : Finset (σ →₀ ℕ)} {c : MvPowerSeries σ P}
    {p : MvPolynomial σ P} {δ : ℝ≥0} (hT : p.support ⊆ T)
    (h : ∀ μ, w (MvPowerSeries.coeff μ (c - (p : MvPowerSeries σ P))) ≤ δ) (μ : σ →₀ ℕ) :
    w ((truncOn T c - p).coeff μ) ≤ δ := by
  rw [MvPolynomial.coeff_sub, coeff_truncOn]
  split_ifs with hμ
  · simpa only [map_sub, MvPolynomial.coeff_coe] using h μ
  · rw [MvPolynomial.notMem_support_iff.1 fun h => hμ (hT h)]
    simp

/-- The coefficients of `c c' - c_T c'_T` are at most `δ` when those of `c` and `c'` are at most
`1`, and at most `δ` outside `T`. -/
theorem coeff_mul_sub_truncOn_le {T : Finset (σ →₀ ℕ)} {c c' : MvPowerSeries σ P} {δ : ℝ≥0}
    (h₁ : ∀ μ, w (MvPowerSeries.coeff μ c) ≤ 1) (h₁' : ∀ μ, w (MvPowerSeries.coeff μ c') ≤ 1)
    (hT : ∀ μ ∉ T, w (MvPowerSeries.coeff μ c) ≤ δ)
    (hT' : ∀ μ ∉ T, w (MvPowerSeries.coeff μ c') ≤ δ) (μ : σ →₀ ℕ) :
    w (MvPowerSeries.coeff μ
      (c * c' - ((truncOn T c * truncOn T c' : MvPolynomial σ P) : MvPowerSeries σ P))) ≤ δ := by
  have e : c * c' - ((truncOn T c * truncOn T c' : MvPolynomial σ P) : MvPowerSeries σ P) =
      c * (c' - truncOn T c') + (c - truncOn T c) * (truncOn T c' : MvPowerSeries σ P) := by
    rw [MvPolynomial.coe_mul]
    ring
  have h₂ : ∀ ρ, w (MvPowerSeries.coeff ρ (truncOn T c' : MvPowerSeries σ P)) ≤ 1 := fun ρ => by
    rw [MvPolynomial.coeff_coe]
    exact coeff_truncOn_le h₁' ρ
  rw [e, map_add]
  exact (w.map_add _ _).trans (max_le
    ((valuation_mvCoeff_mul_le h₁ (coeff_sub_truncOn_le hT') μ).trans_eq (one_mul δ))
    ((valuation_mvCoeff_mul_le (coeff_sub_truncOn_le hT) h₂ μ).trans_eq (mul_one δ)))

omit [DecidableEq σ] in
theorem valuation_finsuppProd_le {a : σ → P} (ha : ∀ ν, w (a ν) ≤ 1) (u : σ →₀ ℕ) :
    w (u.prod fun i e => a i ^ e) ≤ 1 := by
  rw [Finsupp.prod, map_prod]
  exact Finset.prod_le_one fun i _ => by
    rw [map_pow]
    exact pow_le_one₀ zero_le (ha i)

omit [DecidableEq σ] in
/-- A polynomial with coefficients at most `δ` has a value at most `δ` on the unit polydisc. -/
theorem valuation_eval_le {a : σ → P} (ha : ∀ ν, w (a ν) ≤ 1) {p : MvPolynomial σ P} {δ : ℝ≥0}
    (hp : ∀ μ, w (p.coeff μ) ≤ δ) : w (MvPolynomial.eval a p) ≤ δ := by
  rw [MvPolynomial.eval_eq]
  refine w.map_sum_le fun u _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right' ?_).trans (hp u)
  have := valuation_finsuppProd_le ha u
  rwa [Finsupp.prod] at this

omit [DecidableEq σ] in
/-- The value at `α` of a polynomial with coefficients in `N` bounded by `δ` is a restricted
series with coefficients in `N` bounded by `δ`, when the `α_ν` are bounded by `1`. -/
theorem isRestrictedSeriesLE_aeval {N : Subfield P} {α : σ → PowerSeries P}
    (hα : ∀ ν, IsRestrictedSeriesLE w N 1 (α ν)) {p : MvPolynomial σ P} {δ : ℝ≥0}
    (hN : ∀ μ, p.coeff μ ∈ N) (hp : ∀ μ, w (p.coeff μ) ≤ δ) :
    IsRestrictedSeriesLE w N δ (MvPolynomial.aeval α p) := by
  rw [p.as_sum, map_sum]
  refine IsRestrictedSeriesLE.sum _ fun u _ => ?_
  rw [MvPolynomial.aeval_monomial, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
  have := (IsRestrictedSeriesLE.C_mem (hN u) (hp u)).mul
    (IsRestrictedSeriesLE.prod u.support fun i _ => (hα i).pow_one_le (u i))
  rw [mul_one] at this
  exact this

omit [DecidableEq σ] in
theorem constantCoeff_aeval (α : σ → PowerSeries P) (p : MvPolynomial σ P) :
    constantCoeff (MvPolynomial.aeval α p) =
      MvPolynomial.eval (fun ν => constantCoeff (α ν)) p := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem IsRestrictedSeriesLE.top {N : Subfield P} {c : ℝ≥0} {f : PowerSeries P}
    (h : IsRestrictedSeriesLE w N c f) : IsRestrictedSeriesLE w ⊤ c f :=
  ⟨fun m => ⟨Subfield.mem_top _, (h.1 m).2⟩, h.2⟩

theorem IsRestrictedSeriesLE.of_top {N : Subfield P} {c : ℝ≥0} {f : PowerSeries P}
    (h : IsRestrictedSeriesLE w N 1 f) (h' : IsRestrictedSeriesLE w ⊤ c f) :
    IsRestrictedSeriesLE w N c f :=
  ⟨fun m => ⟨(h.1 m).1, (h'.1 m).2⟩, h.2⟩

theorem IsRestrictedSeriesLE.finite {N : Subfield P} {c δ : ℝ≥0} {f : PowerSeries P}
    (h : IsRestrictedSeriesLE w N c f) (hδ : 0 < δ) : {m | δ ≤ w (coeff m f)}.Finite := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.2.eventually (gt_mem_nhds hδ))
  exact (Set.finite_lt_nat M).subset fun m hm => not_le.1 fun h' => not_lt.2 hm (hM m h')

end Trunc

section Restricted

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

variable (w) in
/-- The series `f` is restricted: for every `δ > 0` only finitely many coefficients have absolute
value at least `δ`. -/
def IsFinRestricted (f : MvPowerSeries σ P) : Prop :=
  ∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (MvPowerSeries.coeff μ f)}.Finite

namespace IsFinRestricted

variable {f g : MvPowerSeries σ P}

theorem exists_finset (h : IsFinRestricted w f) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ F : Finset (σ →₀ ℕ), ∀ μ ∉ F, w (MvPowerSeries.coeff μ f) < δ :=
  ⟨(h δ hδ).toFinset, fun _ hμ => not_le.1 fun h' => hμ ((h δ hδ).mem_toFinset.2 h')⟩

theorem sub (hf : IsFinRestricted w f) (hg : IsFinRestricted w g) : IsFinRestricted w (f - g) :=
  fun δ hδ => ((hf δ hδ).union (hg δ hδ)).subset fun μ hμ => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h hμ
    rw [map_sub] at hμ
    exact not_lt.2 hμ ((w.map_sub _ _).trans_lt (max_lt h.1 h.2))

theorem mul [DecidableEq σ] (hf : IsFinRestricted w f) (hg : IsFinRestricted w g)
    (hf1 : ∀ μ, w (MvPowerSeries.coeff μ f) ≤ 1) (hg1 : ∀ μ, w (MvPowerSeries.coeff μ g) ≤ 1) :
    IsFinRestricted w (f * g) := fun δ hδ =>
  (Set.Finite.image2 (· + ·) (hf δ hδ) (hg δ hδ)).subset fun μ hμ => by
    simp only [Set.mem_ofPred_eq, MvPowerSeries.coeff_mul] at hμ
    by_contra h
    refine not_lt.2 hμ (w.map_sum_lt hδ.ne' fun q hq => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [map_mul]
    by_cases h1 : δ ≤ w (MvPowerSeries.coeff q.1 f)
    · have h2 : w (MvPowerSeries.coeff q.2 g) < δ := not_le.1 fun h2 => h ⟨q.1, h1, q.2, h2, hq⟩
      exact (mul_le_of_le_one_left' (hf1 _)).trans_lt h2
    · exact (mul_le_of_le_one_right' (hg1 _)).trans_lt (not_le.1 h1)

theorem monomial_mul [DecidableEq σ] (hf : IsFinRestricted w f) (ν : σ →₀ ℕ) (k : P) :
    IsFinRestricted w (MvPowerSeries.monomial ν k * f) := by
  by_cases hk : k = 0
  · intro δ hδ
    refine Set.finite_empty.subset fun μ hμ => ?_
    simp only [hk, map_zero, zero_mul, Set.mem_ofPred_eq] at hμ
    exact absurd hμ (not_le.2 hδ)
  have hkpos : 0 < w k := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hk)
  intro δ hδ
  refine ((hf (δ / w k) (div_pos hδ hkpos)).image (ν + ·)).subset fun μ hμ => ?_
  simp only [Set.mem_ofPred_eq, MvPowerSeries.coeff_monomial_mul] at hμ
  split_ifs at hμ with h
  · refine ⟨μ - ν, ?_, add_tsub_cancel_of_le h⟩
    rw [map_mul] at hμ
    rw [Set.mem_ofPred_eq, div_le_iff₀ hkpos, mul_comm]
    exact hμ
  · rw [map_zero] at hμ
    exact absurd hμ (not_le.2 hδ)

theorem C [DecidableEq σ] (k : P) : IsFinRestricted w (MvPowerSeries.C k : MvPowerSeries σ P) := fun δ hδ =>
  (Set.finite_singleton 0).subset fun μ hμ => by
    by_contra h
    rw [Set.mem_singleton_iff] at h
    simp only [Set.mem_ofPred_eq, MvPowerSeries.coeff_C, h, ↓reduceIte, map_zero] at hμ
    exact not_le.2 hδ hμ

end IsFinRestricted

theorem isFinRestricted_of_isUnitRestricted {f : MvPowerSeries σ P} (h : IsUnitRestricted w f) :
    IsFinRestricted w f := fun δ hδ => by
  refine (h δ (by exact_mod_cast hδ)).subset fun μ hμ => ?_
  simp only [Set.mem_ofPred_eq, gaussTerm, seminormOfValuation_apply, RingHom.id_apply,
    Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one] at hμ ⊢
  exact_mod_cast hμ

end Restricted

section Value

variable {P σ : Type*} [Field P] [DecidableEq σ] {w : Valuation P ℝ≥0} {a : σ → P}

/-- **Values from polynomial approximations.** If for every `δ > 0` a polynomial `p` is within `δ`
of `F` coefficientwise and `p(a)` is within `δ` of `x`, then `F` has the value `x` at `a`. -/
theorem hasValueAt_of_approx (ha : ∀ ν, w (a ν) ≤ 1) {F : MvPowerSeries σ P} {x : P}
    (h : ∀ δ : ℝ≥0, 0 < δ → ∃ p : MvPolynomial σ P,
      (∀ μ, w (MvPowerSeries.coeff μ (F - (p : MvPowerSeries σ P))) ≤ δ) ∧
        w (x - MvPolynomial.eval a p) ≤ δ) :
    HasValueAt w a F x := by
  intro ε hε
  obtain ⟨p, hp, hx⟩ := h (ε / 2) (half_pos hε)
  refine ⟨p.support, fun T hT => ?_⟩
  have e : x - ∑ u ∈ T, MvPowerSeries.coeff u F * u.prod (fun i e => a i ^ e) =
      (x - MvPolynomial.eval a p) - MvPolynomial.eval a (truncOn T F - p) := by
    rw [map_sub, eval_truncOn]
    ring
  rw [e]
  exact ((w.map_sub _ _).trans (max_le hx
    (valuation_eval_le ha (coeff_truncOn_sub_le hT hp)))).trans_lt (half_lt_self hε)

omit [DecidableEq σ] in
theorem HasValueAt.sub {F G : MvPowerSeries σ P} {x y : P} (hF : HasValueAt w a F x)
    (hG : HasValueAt w a G y) : HasValueAt w a (F - G) (x - y) := by
  simpa [sub_eq_add_neg] using hF.add (hG.C_mul (-1))

/-- The value of a product of restricted series with coefficients at most `1`. -/
theorem HasValueAt.mul_of_le (ha : ∀ ν, w (a ν) ≤ 1) {c c' : MvPowerSeries σ P} {y y' : P}
    (hc : HasValueAt w a c y) (hc' : HasValueAt w a c' y') (hr : IsFinRestricted w c)
    (hr' : IsFinRestricted w c') (h₁ : ∀ μ, w (MvPowerSeries.coeff μ c) ≤ 1)
    (h₁' : ∀ μ, w (MvPowerSeries.coeff μ c') ≤ 1) (hy : w y ≤ 1) :
    HasValueAt w a (c * c') (y * y') := by
  refine hasValueAt_of_approx ha fun δ hδ => ?_
  obtain ⟨S, hS⟩ := hc δ hδ
  obtain ⟨S', hS'⟩ := hc' δ hδ
  obtain ⟨E, hE⟩ := hr.exists_finset hδ
  obtain ⟨E', hE'⟩ := hr'.exists_finset hδ
  set T := S ∪ S' ∪ (E ∪ E')
  refine ⟨truncOn T c * truncOn T c', coeff_mul_sub_truncOn_le h₁ h₁'
    (fun μ hμ => (hE μ fun h => hμ (by simp [T, h])).le)
    (fun μ hμ => (hE' μ fun h => hμ (by simp [T, h])).le), ?_⟩
  have e₁ := hS T fun μ h => by simp [T, h]
  have e₂ := hS' T fun μ h => by simp [T, h]
  rw [← eval_truncOn] at e₁ e₂
  have e : y * y' - MvPolynomial.eval a (truncOn T c * truncOn T c') =
      y * (y' - MvPolynomial.eval a (truncOn T c')) +
        (y - MvPolynomial.eval a (truncOn T c)) * MvPolynomial.eval a (truncOn T c') := by
    rw [map_mul]
    ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hy).trans e₂.le
  · rw [map_mul]
    exact (mul_le_of_le_one_right' (valuation_eval_le ha (coeff_truncOn_le h₁'))).trans e₁.le

/-- A monomial times a series of value `0` has value `0`. -/
theorem HasValueAt.monomial_mul_zero (ha : ∀ ν, w (a ν) ≤ 1) {x : MvPowerSeries σ P}
    (hx : IsFinRestricted w x) (h0 : HasValueAt w a x 0) (ν : σ →₀ ℕ) (k : P) :
    HasValueAt w a (MvPowerSeries.monomial ν k * x) 0 := by
  refine hasValueAt_of_approx ha fun δ hδ => ?_
  have hδ' : 0 < δ / (w k + 1) := div_pos hδ (by positivity)
  obtain ⟨S, hS⟩ := h0 _ hδ'
  obtain ⟨E, hE⟩ := hx.exists_finset hδ'
  have hk : w k * (δ / (w k + 1)) ≤ δ := by
    rw [mul_comm]
    exact div_add_one_mul_le δ (w k)
  refine ⟨MvPolynomial.monomial ν k * truncOn (S ∪ E) x, fun μ => ?_, ?_⟩
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_monomial, ← mul_sub]
    refine (valuation_mvCoeff_mul_le (fun ρ => ?_)
      (coeff_sub_truncOn_le fun ρ hρ => (hE ρ fun h => hρ (Finset.mem_union_right _ h)).le)
      μ).trans hk
    rw [MvPowerSeries.coeff_monomial]
    split_ifs <;> simp
  · have h₁ := hS (S ∪ E) Finset.subset_union_left
    rw [zero_sub, Valuation.map_neg, ← eval_truncOn] at h₁
    rw [zero_sub, Valuation.map_neg, map_mul, MvPolynomial.eval_monomial, map_mul, map_mul]
    exact (mul_le_mul' (mul_le_of_le_one_right' (valuation_finsuppProd_le ha ν)) h₁.le).trans hk

end Value

section Approx

variable {P σ : Type*} [Field P] [DecidableEq σ] {w : Valuation P ℝ≥0} {α : σ → PowerSeries P}

variable (w α) in
/-- The series `F` is within `δ` of the values at `α` of the truncations of `c` to all large
enough finite sets of exponents. -/
def IsTruncApprox (c : MvPowerSeries σ P) (F : PowerSeries P) (δ : ℝ≥0) : Prop :=
  ∃ S : Finset (σ →₀ ℕ), ∀ T, S ⊆ T →
    IsRestrictedSeriesLE w ⊤ δ (F - MvPolynomial.aeval α (truncOn T c))

namespace IsTruncApprox

variable {c c' : MvPowerSeries σ P} {F F' G : PowerSeries P} {δ : ℝ≥0}

theorem of_poly (hα : ∀ ν, IsRestrictedSeriesLE w ⊤ 1 (α ν)) (p : MvPolynomial σ P)
    (hc : ∀ μ, w (MvPowerSeries.coeff μ (c - (p : MvPowerSeries σ P))) ≤ δ)
    (hF : IsRestrictedSeriesLE w ⊤ δ (F - MvPolynomial.aeval α p)) :
    IsTruncApprox w α c F δ := ⟨p.support, fun T hT => by
  have e : F - MvPolynomial.aeval α (truncOn T c) =
      (F - MvPolynomial.aeval α p) - MvPolynomial.aeval α (truncOn T c - p) := by
    rw [map_sub]
    ring
  rw [e]
  exact hF.sub (isRestrictedSeriesLE_aeval hα (fun _ => Subfield.mem_top _)
    (coeff_truncOn_sub_le hT hc))⟩

theorem sub (h : IsTruncApprox w α c F δ) (h' : IsTruncApprox w α c' F' δ) :
    IsTruncApprox w α (c - c') (F - F') δ := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  refine ⟨S ∪ S', fun T hT => ?_⟩
  have e : F - F' - MvPolynomial.aeval α (truncOn T (c - c')) =
      (F - MvPolynomial.aeval α (truncOn T c)) - (F' - MvPolynomial.aeval α (truncOn T c')) := by
    rw [truncOn_sub, map_sub]
    ring
  rw [e]
  exact (hS T (Finset.subset_union_left.trans hT)).sub (hS' T (Finset.subset_union_right.trans hT))

omit [DecidableEq σ] in
theorem mono (h : IsTruncApprox w α c F δ) {δ' : ℝ≥0} (hδ : δ ≤ δ') :
    IsTruncApprox w α c F δ' :=
  let ⟨S, hS⟩ := h
  ⟨S, fun T hT => (hS T hT).mono hδ⟩

theorem sub_le (h : IsTruncApprox w α c F δ) (h' : IsTruncApprox w α c G δ) :
    IsRestrictedSeriesLE w ⊤ δ (F - G) := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  have := (hS (S ∪ S') Finset.subset_union_left).sub (hS' (S ∪ S') Finset.subset_union_right)
  rwa [sub_sub_sub_cancel_right] at this

/-- **Products of approximations.** -/
theorem mul (hα : ∀ ν, IsRestrictedSeriesLE w ⊤ 1 (α ν)) (h : IsTruncApprox w α c F δ)
    (h' : IsTruncApprox w α c' F' δ) (hr : IsFinRestricted w c) (hr' : IsFinRestricted w c')
    (h₁ : ∀ μ, w (MvPowerSeries.coeff μ c) ≤ 1) (h₁' : ∀ μ, w (MvPowerSeries.coeff μ c') ≤ 1)
    (hF : IsRestrictedSeriesLE w ⊤ 1 F) (hδ : 0 < δ) : IsTruncApprox w α (c * c') (F * F') δ := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  obtain ⟨E, hE⟩ := hr.exists_finset hδ
  obtain ⟨E', hE'⟩ := hr'.exists_finset hδ
  set T := S ∪ S' ∪ (E ∪ E')
  refine of_poly hα (truncOn T c * truncOn T c') (coeff_mul_sub_truncOn_le h₁ h₁'
    (fun μ hμ => (hE μ fun h => hμ (by simp [T, h])).le)
    (fun μ hμ => (hE' μ fun h => hμ (by simp [T, h])).le)) ?_
  rw [map_mul]
  exact IsRestrictedSeriesLE.mul_sub_mul hF
    (isRestrictedSeriesLE_aeval hα (fun _ => Subfield.mem_top _) (coeff_truncOn_le h₁'))
    (hS T fun μ h => by simp [T, h]) (hS' T fun μ h => by simp [T, h])

end IsTruncApprox

end Approx

section Congr

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {A : Subring P}
  {D : ℕ → A → A}

variable (w A D) in
/-- The pair `(y, F)` is a congruence lift: `y` lies in the unit ball of `A`, the coefficients of
`F` are at most `1`, and `F_m` is congruent to `D_m y` modulo the open unit ball. -/
def IsCongrLift (y : P) (F : PowerSeries P) : Prop :=
  ∃ x : A, (x : P) = y ∧ w y ≤ 1 ∧ (∀ m, w (coeff m F) ≤ 1) ∧ ∀ m, w (coeff m F - D m x) < 1

theorem valuation_add_sub_lt_one {u v t : P} (hu : w u < 1) (hv : w v < 1) (ht : w t < 1) :
    w (u + v - t) < 1 :=
  (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hu hv)) ht)

namespace IsCongrLift

variable (hD : IsLiftOfGaAction w K' A D) {y y' : P} {F F' : PowerSeries P}
include hD

theorem add (h : IsCongrLift w A D y F) (h' : IsCongrLift w A D y' F') :
    IsCongrLift w A D (y + y') (F + F') := by
  obtain ⟨x, rfl, hx, hF, hm⟩ := h
  obtain ⟨x', rfl, hx', hF', hm'⟩ := h'
  refine ⟨x + x', rfl, (w.map_add _ _).trans (max_le hx hx'), fun m => ?_, fun m => ?_⟩
  · rw [map_add]
    exact (w.map_add _ _).trans (max_le (hF m) (hF' m))
  · have e : coeff m (F + F') - (D m (x + x') : P) = (coeff m F - D m x) +
        (coeff m F' - D m x') - ((D m (x + x') - D m x - D m x' : A) : P) := by
      push_cast
      rw [map_add]
      ring
    rw [e]
    exact valuation_add_sub_lt_one (hm m) (hm' m) (hD.add m x x' hx hx')

theorem mul (h : IsCongrLift w A D y F) (h' : IsCongrLift w A D y' F') :
    IsCongrLift w A D (y * y') (F * F') := by
  obtain ⟨x, rfl, hx, hF, hm⟩ := h
  obtain ⟨x', rfl, hx', hF', hm'⟩ := h'
  refine ⟨x * x', rfl, by rw [map_mul]; exact mul_le_one' hx hx', fun m => ?_, fun m => ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine w.map_sum_le fun q _ => ?_
    rw [map_mul]
    exact mul_le_one' (hF _) (hF' _)
  · have e : coeff m (F * F') - (D m (x * x') : P) =
        (∑ i ∈ Finset.range (m + 1),
          (coeff i F * coeff (m - i) F' - (D i x : P) * D (m - i) x')) -
        ((D m (x * x') - ∑ i ∈ Finset.range (m + 1), D i x * D (m - i) x' : A) : P) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i F * coeff j F') m, Finset.sum_sub_distrib]
      push_cast
      ring
    rw [e]
    refine (w.map_sub _ _).trans_lt (max_lt (w.map_sum_lt one_ne_zero fun i _ => ?_)
      (hD.mul m x x' hx hx'))
    have e₂ : coeff i F * coeff (m - i) F' - (D i x : P) * D (m - i) x' =
        coeff i F * (coeff (m - i) F' - D (m - i) x') + (coeff i F - D i x) * D (m - i) x' := by
      ring
    rw [e₂]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left' (hF i)).trans_lt (hm' _)
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (hD.le _ x' hx').1).trans_lt (hm i)

theorem C_of {x : P} (hxA : x ∈ A) (hx : w x ≤ 1) (h : ∀ m, 0 < m → w (D m ⟨x, hxA⟩) < 1) :
    IsCongrLift w A D x (C x) := by
  refine ⟨⟨x, hxA⟩, rfl, hx, fun m => ?_, fun m => ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact hx
    · simp
  · rw [coeff_C]
    split_ifs with hm
    · subst hm
      rw [hD.zero, sub_self, map_zero]
      exact one_pos
    · rw [zero_sub, Valuation.map_neg]
      exact h m (Nat.pos_of_ne_zero hm)

theorem const (hA : K'.toSubring ≤ A) {k : P} (hk : k ∈ K') (hk1 : w k ≤ 1) :
    IsCongrLift w A D k (C k) :=
  C_of hD (hA hk) hk1 fun m hm => hD.base m _ hm hk hk1

theorem small {x : P} (hxA : x ∈ A) (hx : w x < 1) : IsCongrLift w A D x (C x) :=
  C_of hD hxA hx.le fun m _ => (hD.le m ⟨x, hxA⟩ hx.le).2 hx

theorem zero : IsCongrLift w A D 0 0 := by
  simpa using small hD A.zero_mem (by simp)

theorem one : IsCongrLift w A D 1 1 := by
  simpa using C_of hD A.one_mem (by simp) fun m hm =>
    hD.base m _ hm (show ((1 : A) : P) ∈ K' from K'.one_mem) (by simp)

theorem sum {ι : Type*} (s : Finset ι) {y : ι → P} {F : ι → PowerSeries P}
    (h : ∀ i ∈ s, IsCongrLift w A D (y i) (F i)) :
    IsCongrLift w A D (∑ i ∈ s, y i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hD
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s)).add hD
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) {y : ι → P} {F : ι → PowerSeries P}
    (h : ∀ i ∈ s, IsCongrLift w A D (y i) (F i)) :
    IsCongrLift w A D (∏ i ∈ s, y i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one hD
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s)).mul hD
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow (h : IsCongrLift w A D y F) (n : ℕ) : IsCongrLift w A D (y ^ n) (F ^ n) := by
  simpa using prod hD (Finset.range n) fun _ _ => h

/-- A congruence lift of an element of the open unit ball has all coefficients in the open unit
ball. -/
theorem coeff_lt (h : IsCongrLift w A D y F) (hy : w y < 1) (m : ℕ) : w (coeff m F) < 1 := by
  obtain ⟨x, rfl, hx, -, hm⟩ := h
  rw [show coeff m F = (coeff m F - D m x) + D m x by ring]
  exact (w.map_add _ _).trans_lt (max_lt (hm m) ((hD.le m x hx).2 hy))

end IsCongrLift

end Congr

/-- **Step 3: the approximate homomorphism lift.** -/
theorem existsApproximateHomLift : ExistsApproximateHomLift.{u} := by
  intro P _ w _ K' N A r a D _ _ _ hAN hA hD
  have hKA : K'.toSubring ≤ A := hA.2.2.1
  have hAN' : ∀ x ∈ A, x ∈ N := fun x hx => hAN hx
  have ha1 : ∀ ν, w (a ν) ≤ 1 := fun ν => (hA.1 ν).2
  -- The generators.
  let xa : Fin r → A := fun ν => ⟨a ν, (hA.1 ν).1⟩
  choose M hM using fun ν => hD.fin (xa ν) (ha1 ν)
  let α : Fin r → PowerSeries P := fun ν => mk fun k => if k ≤ M ν then (D k (xa ν) : P) else 0
  have hαN : ∀ ν, IsRestrictedSeriesLE w N 1 (α ν) := fun ν => by
    refine ⟨fun m => ?_, tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M ν + 1, fun m hm => ?_⟩)⟩
    · simp only [α, coeff_mk]
      split_ifs
      · exact ⟨hAN' _ (D m (xa ν)).2, (hD.le m (xa ν) (ha1 ν)).1⟩
      · simp
    · simp only [α, coeff_mk, show ¬m ≤ M ν by omega, ↓reduceIte, map_zero]
  have hαT : ∀ ν, IsRestrictedSeriesLE w ⊤ 1 (α ν) := fun ν => (hαN ν).top
  have hα0 : (fun ν => constantCoeff (α ν)) = a := funext fun ν => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [α, coeff_mk, Nat.zero_le, ↓reduceIte, hD.zero, xa]
  have hαQ : ∀ ν, IsCongrLift w A D (a ν) (α ν) := fun ν => by
    refine ⟨xa ν, rfl, ha1 ν, fun m => ((hαN ν).1 m).2, fun m => ?_⟩
    simp only [α, coeff_mk]
    split_ifs with hm
    · rw [sub_self, map_zero]
      exact one_pos
    · rw [zero_sub, Valuation.map_neg]
      exact hM ν m (by omega)
  have hQP : ∀ p : MvPolynomial (Fin r) P, (∀ μ, p.coeff μ ∈ K' ∧ w (p.coeff μ) ≤ 1) →
      IsCongrLift w A D (MvPolynomial.eval a p) (MvPolynomial.aeval α p) := fun p hp => by
    rw [p.as_sum, map_sum, map_sum]
    refine IsCongrLift.sum hD _ fun u _ => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self_apply]
    exact (IsCongrLift.const hD hKA (hp u).1 (hp u).2).mul hD
      (IsCongrLift.prod hD u.support fun i _ => (hαQ i).pow hD (u i))
  -- The ideal of series with value `0` at `a`.
  let I : Set (MvPowerSeries (Fin r) P) :=
    {g | (∀ μ, MvPowerSeries.coeff μ g ∈ K') ∧ IsFinRestricted w g ∧ HasValueAt w a g 0}
  have hI : IsRestrictedIdeal w K' I := by
    refine ⟨fun x hx => hx.1, fun x hx => hx.2.1, fun x hx y hy => ⟨fun μ => ?_,
      hx.2.1.sub hy.2.1, by simpa using HasValueAt.sub hx.2.2 hy.2.2⟩, fun ν k hk x hx => ⟨fun μ => ?_,
      hx.2.1.monomial_mul ν k, HasValueAt.monomial_mul_zero ha1 hx.2.1 hx.2.2 ν k⟩⟩
    · rw [map_sub]
      exact K'.sub_mem (hx.1 μ) (hy.1 μ)
    · rw [MvPowerSeries.coeff_monomial_mul]
      split_ifs
      · exact K'.mul_mem hk (hx.1 _)
      · exact K'.zero_mem
  obtain ⟨B, g, ε₀, hε₀, hg, hdiv⟩ := hI.exists_division MonomialOrder.lex
  -- The values of the generators of the division.
  have hT0 : ∀ β, ∃ T0 : Finset (Fin r →₀ ℕ), β ∈ B →
      (∀ μ ∉ T0, w (MvPowerSeries.coeff μ (g β)) ≤ 1 / 2) ∧
        w (MvPolynomial.eval a (truncOn T0 (g β))) < 1 := fun β => by
    by_cases hβ : β ∈ B
    · obtain ⟨S, hS⟩ := (hg β hβ).1.2.2 1 one_pos
      obtain ⟨E, hE⟩ := (hg β hβ).1.2.1.exists_finset (δ := 1 / 2) (by norm_num)
      refine ⟨S ∪ E, fun _ => ⟨fun μ hμ => (hE μ fun h => hμ (Finset.mem_union_right _ h)).le, ?_⟩⟩
      have := hS (S ∪ E) Finset.subset_union_left
      rwa [zero_sub, Valuation.map_neg, ← eval_truncOn] at this
    · exact ⟨∅, fun h => absurd h hβ⟩
  choose T0 hT0 using hT0
  let G : (Fin r →₀ ℕ) → PowerSeries P := fun β => MvPolynomial.aeval α (truncOn (T0 β) (g β))
  have hG1 : ∀ β ∈ B, IsRestrictedSeriesLE w ⊤ 1 (G β) := fun β hβ =>
    isRestrictedSeriesLE_aeval hαT (fun _ => Subfield.mem_top _) (coeff_truncOn_le (hg β hβ).2)
  have hGlt : ∀ β ∈ B, ∀ m, w (coeff m (G β)) < 1 := fun β hβ =>
    (hQP _ fun μ => ⟨coeff_truncOn_mem (hg β hβ).1.1 μ, coeff_truncOn_le (hg β hβ).2 μ⟩).coeff_lt
      hD (hT0 β hβ).2
  obtain ⟨ε₁, hε₁h, hε₁1, hε₁⟩ := exists_lt_one_bound B
    (fun β => Set.range fun m => w (coeff m (G β)))
    (fun β hβ => (((hG1 β hβ).finite (δ := 1 / 2) (by norm_num)).image
      fun m => w (coeff m (G β))).subset (by rintro v ⟨⟨m, rfl⟩, hv⟩; exact ⟨m, hv, rfl⟩))
    (by rintro β hβ v ⟨m, rfl⟩; exact hGlt β hβ m)
  set ε := max ε₀ ε₁
  have hhalf : (1 / 2 : ℝ≥0) ≤ ε := hε₁h.trans (le_max_right _ _)
  have hGε : ∀ β ∈ B, IsRestrictedSeriesLE w ⊤ ε (G β) := fun β hβ =>
    ⟨fun m => ⟨Subfield.mem_top _, (hε₁ β hβ _ ⟨m, rfl⟩).trans (le_max_right _ _)⟩, (hG1 β hβ).2⟩
  -- A series approximated by the truncations of a member of `I` is bounded by `ε`.
  have hL : ∀ d ∈ I, (∀ μ, w (MvPowerSeries.coeff μ d) ≤ 1) → ∀ Δ,
      IsTruncApprox w α d Δ (1 / 2) → IsRestrictedSeriesLE w ⊤ ε Δ := by
    intro d hd hd1 Δ hΔ
    obtain ⟨q, hq, hrem⟩ := hdiv d hd hd1
    let Gs := ∑ β ∈ B, MvPolynomial.aeval α (q β) * G β
    have hcoe : ((∑ β ∈ B, q β * truncOn (T0 β) (g β) : MvPolynomial (Fin r) P) :
        MvPowerSeries (Fin r) P) = ∑ β ∈ B, (q β : MvPowerSeries (Fin r) P) * g β -
          ∑ β ∈ B, (q β : MvPowerSeries (Fin r) P) * (g β - truncOn (T0 β) (g β)) := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply]
      ring
    have h₁ : IsTruncApprox w α d Gs ε := by
      refine IsTruncApprox.of_poly hαT (∑ β ∈ B, q β * truncOn (T0 β) (g β)) (fun μ => ?_) ?_
      · rw [hcoe, sub_sub_eq_add_sub, add_sub_right_comm, map_add]
        refine (w.map_add _ _).trans (max_le ((hrem μ).trans (le_max_left _ _)) ?_)
        refine (valuation_mvCoeff_sum_le B (a := 1 / 2) (fun β hβ ρ => ?_) μ).trans hhalf
        refine (valuation_mvCoeff_mul_le (a := 1) (fun τ => ?_)
          (coeff_sub_truncOn_le (hT0 β hβ).1) ρ).trans_eq (one_mul _)
        rw [MvPolynomial.coeff_coe]
        exact (hq β τ).2
      · simp only [Gs, G, map_sum, map_mul, sub_self]
        exact IsRestrictedSeriesLE.zero
    have h₂ : IsRestrictedSeriesLE w ⊤ ε Gs := IsRestrictedSeriesLE.sum _ fun β hβ => by
      simpa using (isRestrictedSeriesLE_aeval hαT (fun _ => Subfield.mem_top _)
        fun μ => (hq β μ).2).mul (hGε β hβ)
    simpa using ((hΔ.mono hhalf).sub_le h₁).add h₂
  -- The choice of a presentation and a truncation for each element.
  have hsel : ∀ y : P, ∃ (c : MvPowerSeries (Fin r) P) (S : Finset (Fin r →₀ ℕ)), y ∈ A →
      w y ≤ 1 → (∀ μ, MvPowerSeries.coeff μ c ∈ K' ∧ w (MvPowerSeries.coeff μ c) ≤ 1) ∧
        IsFinRestricted w c ∧ HasValueAt w a c y ∧
        (∀ μ ∉ S, w (MvPowerSeries.coeff μ c) ≤ 1 / 2) ∧
        w (y - MvPolynomial.eval a (truncOn S c)) < 1 / 2 := fun y => by
    by_cases hy : y ∈ A ∧ w y ≤ 1
    · obtain ⟨c, hcr, hcK, hcv⟩ := hA.2.2.2 y hy.1
      obtain ⟨S, hS⟩ := hcv (1 / 2) (by norm_num)
      obtain ⟨E, hE⟩ := (isFinRestricted_of_isUnitRestricted hcr).exists_finset
        (δ := 1 / 2) (by norm_num)
      refine ⟨c, S ∪ E, fun _ _ => ⟨fun μ => ⟨(hcK μ).1, (hcK μ).2.trans hy.2⟩,
        isFinRestricted_of_isUnitRestricted hcr, hcv,
        fun μ hμ => (hE μ fun h => hμ (Finset.mem_union_right _ h)).le, ?_⟩⟩
      rw [eval_truncOn]
      exact hS _ Finset.subset_union_left
    · exact ⟨0, ∅, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hy⟩
  choose c S hcS using hsel
  let φ₁ : P → PowerSeries P := fun y => MvPolynomial.aeval α (truncOn (S y) (c y)) +
    C (y - MvPolynomial.eval a (truncOn (S y) (c y)))
  have hc1 : ∀ y ∈ A, w y ≤ 1 → ∀ μ, (truncOn (S y) (c y)).coeff μ ∈ K' ∧
      w ((truncOn (S y) (c y)).coeff μ) ≤ 1 := fun y hy hy1 μ =>
    ⟨coeff_truncOn_mem (fun ρ => ((hcS y hy hy1).1 ρ).1) μ,
      coeff_truncOn_le (fun ρ => ((hcS y hy hy1).1 ρ).2) μ⟩
  have hevA : ∀ y ∈ A, w y ≤ 1 → MvPolynomial.eval a (truncOn (S y) (c y)) ∈ A :=
    fun y hy hy1 => by
      obtain ⟨x, hx, -⟩ := hQP _ (hc1 y hy hy1)
      exact hx ▸ x.2
  have hφQ : ∀ y ∈ A, w y ≤ 1 → IsCongrLift w A D y (φ₁ y) := fun y hy hy1 => by
    have := (hQP _ (hc1 y hy hy1)).add hD (IsCongrLift.small hD (A.sub_mem hy (hevA y hy hy1))
      ((hcS y hy hy1).2.2.2.2.trans (by norm_num)))
    rwa [add_sub_cancel] at this
  have hφN : ∀ y ∈ A, w y ≤ 1 → IsRestrictedSeriesLE w N 1 (φ₁ y) := fun y hy hy1 =>
    (isRestrictedSeriesLE_aeval hαN (fun μ => hAN' _ (hKA (hc1 y hy hy1 μ).1))
      fun μ => (hc1 y hy hy1 μ).2).add (IsRestrictedSeriesLE.C_mem
        (hAN' _ (A.sub_mem hy (hevA y hy hy1)))
        ((hcS y hy hy1).2.2.2.2.le.trans (by norm_num)))
  have hφT : ∀ y ∈ A, w y ≤ 1 → IsTruncApprox w α (c y) (φ₁ y) (1 / 2) := fun y hy hy1 =>
    IsTruncApprox.of_poly hαT (truncOn (S y) (c y)) (coeff_sub_truncOn_le (hcS y hy hy1).2.2.2.1)
      (by
        simp only [φ₁, add_sub_cancel_left]
        exact IsRestrictedSeriesLE.C_mem (Subfield.mem_top _) (hcS y hy hy1).2.2.2.2.le)
  have hφ0 : ∀ y ∈ A, w y ≤ 1 → coeff 0 (φ₁ y) = y := fun y _ _ => by
    simp only [φ₁, map_add, coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval, hα0,
      constantCoeff_C]
    ring
  -- Members of `I` with coefficients at most `1`.
  have hcI : ∀ y ∈ A, w y ≤ 1 → (∀ μ, MvPowerSeries.coeff μ (c y) ∈ K') ∧
      IsFinRestricted w (c y) ∧ ∀ μ, w (MvPowerSeries.coeff μ (c y)) ≤ 1 := fun y hy hy1 =>
    ⟨fun μ => ((hcS y hy hy1).1 μ).1, (hcS y hy hy1).2.1, fun μ => ((hcS y hy hy1).1 μ).2⟩
  refine ⟨φ₁, ε, max_lt hε₀ hε₁1, fun y hy1 => ⟨hφN y y.2 hy1, hφ0 y y.2 hy1, fun m => ?_⟩,
    fun y hy y' hy' hy1 hy1' => ⟨?_, ?_⟩, fun k hk hk1 => ?_⟩
  · obtain ⟨x, hx, -, -, hm⟩ := hφQ y y.2 hy1
    obtain rfl : x = y := Subtype.ext hx
    exact hm m
  · have hs : y + y' ∈ A := A.add_mem hy hy'
    have hs1 : w (y + y') ≤ 1 := (w.map_add _ _).trans (max_le hy1 hy1')
    obtain ⟨h₁, h₂, h₃⟩ := hcI _ hs hs1
    obtain ⟨k₁, k₂, k₃⟩ := hcI y hy hy1
    obtain ⟨l₁, l₂, l₃⟩ := hcI y' hy' hy1'
    have hd : c (y + y') - c y - c y' ∈ I := by
      refine ⟨fun μ => ?_, (h₂.sub k₂).sub l₂, ?_⟩
      · simp only [map_sub]
        exact K'.sub_mem (K'.sub_mem (h₁ μ) (k₁ μ)) (l₁ μ)
      · have := HasValueAt.sub (HasValueAt.sub (hcS _ hs hs1).2.2.1 (hcS y hy hy1).2.2.1)
          (hcS y' hy' hy1').2.2.1
        rwa [show y + y' - y - y' = 0 by ring] at this
    have hd1 : ∀ μ, w (MvPowerSeries.coeff μ (c (y + y') - c y - c y')) ≤ 1 := fun μ =>
      (valuation_mvCoeff_sub_le (valuation_mvCoeff_sub_le h₃ k₃) l₃ μ).trans (by simp)
    exact ((hφN _ hs hs1).sub (hφN y hy hy1) |>.sub (hφN y' hy' hy1')).of_top
      (hL _ hd hd1 _ (((hφT _ hs hs1).sub (hφT y hy hy1)).sub (hφT y' hy' hy1')))
  · have hs : y * y' ∈ A := A.mul_mem hy hy'
    have hs1 : w (y * y') ≤ 1 := by rw [map_mul]; exact mul_le_one' hy1 hy1'
    obtain ⟨h₁, h₂, h₃⟩ := hcI _ hs hs1
    obtain ⟨k₁, k₂, k₃⟩ := hcI y hy hy1
    obtain ⟨l₁, l₂, l₃⟩ := hcI y' hy' hy1'
    have hd : c (y * y') - c y * c y' ∈ I := by
      refine ⟨fun μ => ?_, h₂.sub (k₂.mul l₂ k₃ l₃), ?_⟩
      · rw [map_sub, MvPowerSeries.coeff_mul]
        exact K'.sub_mem (h₁ μ) (K'.sum_mem fun q _ => K'.mul_mem (k₁ _) (l₁ _))
      · have := HasValueAt.sub (hcS _ hs hs1).2.2.1 (HasValueAt.mul_of_le ha1 (hcS y hy hy1).2.2.1
          (hcS y' hy' hy1').2.2.1 k₂ l₂ k₃ l₃ hy1)
        rwa [sub_self] at this
    have hd1 : ∀ μ, w (MvPowerSeries.coeff μ (c (y * y') - c y * c y')) ≤ 1 := fun μ =>
      (valuation_mvCoeff_sub_le h₃ (valuation_mvCoeff_mul_le k₃ l₃) μ).trans (by simp)
    exact ((hφN _ hs hs1).sub ((hφN y hy hy1).mul_one_le (hφN y' hy' hy1'))).of_top
      (hL _ hd hd1 _ ((hφT _ hs hs1).sub ((hφT y hy hy1).mul hαT (hφT y' hy' hy1') k₂ l₂ k₃ l₃
        (hφN y hy hy1).top (by norm_num))))
  · have hkA : k ∈ A := hKA hk
    obtain ⟨h₁, h₂, h₃⟩ := hcI k hkA hk1
    have hCk : ∀ μ, w (MvPowerSeries.coeff μ (MvPowerSeries.C k : MvPowerSeries (Fin r) P)) ≤ 1 :=
      fun μ => by
        rw [MvPowerSeries.coeff_C]
        split_ifs
        · exact hk1
        · simp
    have hd : c k - MvPowerSeries.C k ∈ I := by
      refine ⟨fun μ => ?_, h₂.sub (IsFinRestricted.C k), ?_⟩
      · rw [map_sub, MvPowerSeries.coeff_C]
        split_ifs
        · exact K'.sub_mem (h₁ μ) hk
        · simpa using h₁ μ
      · have := HasValueAt.sub (hcS k hkA hk1).2.2.1 (hasValueAt_C (w := w) a k)
        rwa [sub_self] at this
    have hd1 : ∀ μ, w (MvPowerSeries.coeff μ (c k - MvPowerSeries.C k)) ≤ 1 := fun μ =>
      (valuation_mvCoeff_sub_le h₃ hCk μ).trans (by simp)
    have hC : IsTruncApprox w α (MvPowerSeries.C k) (C k) (1 / 2) :=
      IsTruncApprox.of_poly hαT (MvPolynomial.C k) (fun μ => by simp [MvPolynomial.coe_C])
        (by simpa [PowerSeries.algebraMap_apply] using IsRestrictedSeriesLE.zero)
    exact ((hφN k hkA hk1).sub (IsRestrictedSeriesLE.C_mem (hAN' _ hkA) hk1)).of_top
      (hL _ hd hd1 _ ((hφT k hkA hk1).sub hC))

end Arc

end Singularity
