/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.FlowFamily
import Singularity.Flows.GroupLaw

/-!
# The group law of realized flows

Section 21.3, Part 1(d) of Volume 10: the realizations `Q_b(f) = Σ_e coeff_e α(f) b^e` of a formal flow `α` with law `s + t + c s t` compose by the law. For `b', b''` in the ball,
`Q_{b'}(Q_{b''}(f)) = Q_{b'' + b' + c b'' b'}(f)`.
Here `Q_{b'}` is applied to `Q_{b''}(f) = Σ_e coeff_e α(f) b''^e` coefficientwise, `Σ_e Q_{b'}(coeff_e α(f)) b''^e` (`Charts.FormalFlow.realizeComp`), or through any isometric automorphism of `Ω` that agrees with `Q_{b'}` on `L` and fixes `b''`.

## Main definitions and results

* `Charts.IsSmall`, `Charts.IsSmall.family`: a family of Hahn series, over any index type, with only finitely many terms of absolute value at least `ε` for each `ε > 0`, is a summable family.
* `Charts.IsSmall.hsum_fiberSum`: summing a small family first along the fibers of a map and then over the base gives its sum.
* `Charts.IsSmall.hsum_map`: an additive isometry of `Ω` commutes with sums of small families.
* `Charts.lawCoeff`, `Charts.coeff_subst_lawSeries`: the coefficients `m_n(e, d)` of `s^e t^d` in `(s + t + c s t)^n`, and the coefficients of a substitution of the law.
* `Charts.FormalFlow.realizeComp`: `Σ_e Q_{b'}(coeff_e α(f)) b''^e`.
* `Charts.FormalFlow.realizeComp_eq`: **Section 21.3, Part 1, (d)**, the group law `Σ_e Q_{b'}(coeff_e α(f)) b''^e = Q_{b'' + b' + c b'' b'}(f)` for `|b'|, |b''| ≤ ρ` on a ball of realization.
* `Charts.FormalFlow.map_realize`: the same for an isometric automorphism `g` of `Ω` with `g = Q_{b'}` on `L` and `g(b'') = b''`: `g(Q_{b''}(f)) = Q_{b'' + b' + c b'' b'}(f)`.

## The proof

Write `a_n = coeff_n α(f)`. The law of the flow, read at the coefficient of `s^e t^d`, says `coeff_d α(a_e) = Σ_{n ≤ e + d} a_n m_n(e, d)` (`Charts.FormalFlow.coeff_coeff_eq_sum`). The coefficients `m_n(e, d)` have absolute value at most `1` and vanish unless `e, d ≤ n ≤ e + d` (`Charts.lawCoeff_eq`, from the binomial theorem). So the triple family `T(n, e, d) = a_n m_n(e, d) b''^e b'^d` has terms of absolute value at most `|f| (ρ/t)^n`, with `t > ρ` a radius at which the flow is norm-nonincreasing, and only finitely many terms for each `n`. It is small.

Summing `T` over `(e, d)` for fixed `n` gives `a_n (b'' + b' + c b'' b')^n`, the terms of `Q_{b'' + b' + c b'' b'}(f)`. Summing it over `n` for fixed `(e, d)` gives `coeff_d α(a_e) b''^e b'^d`, and then over `d` for fixed `e` gives `Q_{b'}(a_e) b''^e`. Both iterated sums are the sum of `T` (`Charts.IsSmall.hsum_fiberSum`), which is checked coefficient by coefficient: at each exponent only finitely many terms of a small family have a nonzero coefficient.

For the isometric automorphism `g`, `g(Q_{b''}(f)) = Σ_e g(a_e) g(b'')^e = Σ_e Q_{b'}(a_e) b''^e`, since an additive isometry moves the sum of a small family by less than every `ε > 0` (`Charts.IsSmall.hsum_map`).

## The choices

The book takes `(b', b'')` a Gauss pair. The proof needs only `|b'|, |b''| ≤ ρ`. The book composes `Q_{b'}` with `Q_{b''}` on `L(b'')`; here the composite is stated coefficientwise, and for every isometric automorphism that extends `Q_{b'}` and fixes `b''`. Such an automorphism exists when `(b', b'')` is a Gauss pair over `L`, by Proposition 20.2.4(c) as in `Charts.FormalFlow.exists_flow_realize`, applied to `L(b'')`; that step is not made here.

Not in this file: the group law of Definition 20.2.7 (`Charts.HasGroupLaw`) for a generic flow, which is stated for one automorphism `g` over `(L, a)` and the moves of the inclusion of `L`. It needs the generic flow built from the family (item SC6 of the plan, parts (e) and after).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

section Small

variable {κ : Type*} [Field κ] {α β : Type*}

/-- The family `x` is small: for every `ε > 0` only finitely many of its terms have absolute value at least `ε`. -/
def IsSmall (x : α → HahnSeries ℝ κ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → {i | ε ≤ absVal (x i)}.Finite

variable {x y : α → HahnSeries ℝ κ}

/-- A family dominated by a small family is small. -/
theorem IsSmall.mono (h : IsSmall x) (hy : ∀ i, absVal (y i) ≤ absVal (x i)) : IsSmall y :=
  fun ε hε => (h ε hε).subset fun i (hi : ε ≤ absVal (y i)) => hi.trans (hy i)

/-- A sequence whose absolute values tend to `0` is small. -/
theorem AbsValTendsToZero.isSmall {a : ℕ → HahnSeries ℝ κ} (h : AbsValTendsToZero a) :
    IsSmall a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine (Set.finite_lt_nat N).subset fun e (he : ε ≤ absVal (a e)) => ?_
  by_contra hNe
  exact (hN e (not_lt.1 hNe)).not_ge he

/-- A sequence dominated by a sequence whose absolute values tend to `0` has the same property. -/
theorem AbsValTendsToZero.mono {a b : ℕ → HahnSeries ℝ κ} (h : AbsValTendsToZero a)
    (hb : ∀ e, absVal (b e) ≤ absVal (a e)) : AbsValTendsToZero b :=
  fun ε hε => (h ε hε).imp fun _ hN e he => (hb e).trans_lt (hN e he)

/-- Outside the finitely many terms of absolute value at least `|t^δ|`, the terms of a family have no coefficient at exponents `γ ≤ δ`. -/
theorem coeff_eq_zero_of_notMem {δ : ℝ} {i : α}
    (hi : i ∉ {i | absVal (HahnSeries.single δ (1 : κ)) ≤ absVal (x i)}) {γ : ℝ} (hγ : γ ≤ δ) :
    (x i).coeff γ = 0 := by
  have := coeff_eq_of_absVal_sub_lt (f := x i) (g := 0) (by rw [sub_zero]; exact not_le.1 hi) hγ
  simpa using this

/-- A small family of Hahn series is a summable family. -/
noncomputable def IsSmall.family (h : IsSmall x) : HahnSeries.SummableFamily ℝ κ α where
  toFun := x
  isPWO_iUnion_support' := by
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    by_cases hle : ∃ n, f 0 ≤ f (n + 1)
    · obtain ⟨n, hn⟩ := hle
      exact ⟨0, n + 1, n.succ_pos, hn⟩
    push Not at hle
    have hI := h _ (absVal_single_pos (κ := κ) (f 0))
    have hU : (⋃ i ∈ hI.toFinset, (x i).support).IsPWO :=
      (Finset.isPWO_bUnion _).2 fun i _ => (x i).isPWO_support
    have hmem : ∀ n, f (n + 1) ∈ ⋃ i ∈ hI.toFinset, (x i).support := by
      intro n
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hf (n + 1))
      refine Set.mem_biUnion ((Set.Finite.mem_toFinset _).2 ?_) hi
      by_contra hni
      exact hi (coeff_eq_zero_of_notMem hni (hle n).le)
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt] at hU
    obtain ⟨m, n, hmn, h'⟩ := hU _ hmem
    exact ⟨m + 1, n + 1, Nat.succ_lt_succ hmn, h'⟩
  finite_co_support' g := (h _ (absVal_single_pos (κ := κ) g)).subset fun i hi => by
    by_contra hni
    exact hi (coeff_eq_zero_of_notMem hni le_rfl)

@[simp]
theorem IsSmall.family_apply (h : IsSmall x) (i : α) : h.family i = x i :=
  rfl

/-- A summable family with the terms of a small family has the same sum. -/
theorem IsSmall.hsum_congr (h : IsSmall x) {s : HahnSeries.SummableFamily ℝ κ α}
    (hs : ∀ i, s i = x i) : s.hsum = h.family.hsum :=
  congrArg _ (HahnSeries.SummableFamily.ext hs)

/-- A nonzero sum of a summable family is at most one of its terms. -/
theorem exists_absVal_hsum_le (s : HahnSeries.SummableFamily ℝ κ α) (h0 : s.hsum ≠ 0) :
    ∃ i, absVal s.hsum ≤ absVal (s i) := by
  have hmem : s.hsum.order ∈ s.hsum.support := mt HahnSeries.coeff_order_eq_zero.1 h0
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (HahnSeries.SummableFamily.support_hsum_subset hmem)
  refine ⟨i, absVal_le_iff.2 ?_⟩
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
  exact HahnSeries.orderTop_le_of_coeff_ne_zero hi

/-- A small family that vanishes outside a finite set has the finite sum as its sum. -/
theorem IsSmall.hsum_eq_sum (h : IsSmall x) {s : Finset α} (hs : ∀ i ∉ s, x i = 0) :
    h.family.hsum = ∑ i ∈ s, x i := by
  ext γ
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := s), HahnSeries.coeff_sum]
  · rfl
  · intro i hi
    by_contra his
    exact hi (by rw [h.family_apply, hs i his, HahnSeries.coeff_zero])

/-- The sum of a small family differs from the sum of the terms in a finite set `I` by less than `ε`, when the terms outside `I` are smaller than `ε`. -/
theorem IsSmall.absVal_hsum_sub_sum_lt (h : IsSmall x) {ε : ℝ≥0} (hε : 0 < ε) {I : Finset α}
    (hI : ∀ i ∉ I, absVal (x i) < ε) : absVal (h.family.hsum - ∑ i ∈ I, x i) < ε := by
  classical
  have hy : IsSmall fun i => if i ∈ I then 0 else x i :=
    h.mono fun i => by split_ifs <;> simp
  have hz : IsSmall fun i => if i ∈ I then x i else 0 :=
    h.mono fun i => by split_ifs <;> simp
  have hsplit : h.family.hsum = hy.family.hsum + hz.family.hsum := by
    rw [← HahnSeries.SummableFamily.hsum_add]
    refine congrArg _ (HahnSeries.SummableFamily.ext fun i => ?_)
    rw [HahnSeries.SummableFamily.add_apply, h.family_apply, hy.family_apply, hz.family_apply]
    split_ifs <;> simp
  have hzI : hz.family.hsum = ∑ i ∈ I, x i := by
    rw [hz.hsum_eq_sum (s := I) fun i hi => ite_eq_right hi]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
  rw [hsplit, hzI, add_sub_cancel_right]
  by_cases h0 : hy.family.hsum = 0
  · rw [h0, map_zero]
    exact hε
  obtain ⟨i, hi⟩ := exists_absVal_hsum_le _ h0
  refine hi.trans_lt ?_
  rw [hy.family_apply]
  split_ifs with hiI
  · rw [map_zero]
    exact hε
  · exact hI i hiI

/-- The image of a small family under an isometry is small. -/
theorem IsSmall.map (h : IsSmall x) {G : Type*} [FunLike G (HahnSeries ℝ κ) (HahnSeries ℝ κ)]
    {g : G} (hg : ∀ y, absVal (g y) = absVal y) : IsSmall fun i => g (x i) :=
  h.mono fun _ => (hg _).le

/-- An additive isometry of `Ω` commutes with sums of small families. -/
theorem IsSmall.hsum_map (h : IsSmall x) {G : Type*} [FunLike G (HahnSeries ℝ κ) (HahnSeries ℝ κ)]
    [AddMonoidHomClass G (HahnSeries ℝ κ) (HahnSeries ℝ κ)] {g : G}
    (hg : ∀ y, absVal (g y) = absVal y) : (h.map hg).family.hsum = g h.family.hsum := by
  by_contra hne
  have hD : 0 < absVal (g h.family.hsum - (h.map hg).family.hsum) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (Ne.symm hne)))
  have hI := h _ hD
  have hlt : ∀ i ∉ hI.toFinset, absVal (x i) < absVal (g h.family.hsum - (h.map hg).family.hsum) :=
    fun i hi => not_le.1 fun h' => hi ((Set.Finite.mem_toFinset _).2 h')
  have h1 := h.absVal_hsum_sub_sum_lt hD hlt
  have h2 := (h.map hg).absVal_hsum_sub_sum_lt hD (I := hI.toFinset) fun i hi => by
    rw [hg]
    exact hlt i hi
  have heq : g h.family.hsum - (h.map hg).family.hsum =
      g (h.family.hsum - ∑ i ∈ hI.toFinset, x i) -
        ((h.map hg).family.hsum - ∑ i ∈ hI.toFinset, g (x i)) := by
    rw [map_sub, map_sum]
    abel
  refine lt_irrefl (absVal (g h.family.hsum - (h.map hg).family.hsum)) ?_
  calc _ = absVal (g (h.family.hsum - ∑ i ∈ hI.toFinset, x i) -
        ((h.map hg).family.hsum - ∑ i ∈ hI.toFinset, g (x i))) := by rw [← heq]
    _ ≤ max _ _ := Valuation.map_sub _ _ _
    _ < _ := max_lt (by rw [hg]; exact h1) h2

variable [DecidableEq β]

/-- The restriction of a small family to a fiber of `π`, extended by `0`, is small. -/
theorem IsSmall.restrict (h : IsSmall x) (π : α → β) (b : β) :
    IsSmall fun a => if π a = b then x a else 0 :=
  h.mono fun a => by split_ifs <;> simp

/-- The sum of a small family over the fiber of `π` above `b`. -/
noncomputable def IsSmall.fiberSum (h : IsSmall x) (π : α → β) (b : β) : HahnSeries ℝ κ :=
  (h.restrict π b).family.hsum

/-- The sums of a small family over the fibers of a map form a small family. -/
theorem IsSmall.isSmall_fiberSum (h : IsSmall x) (π : α → β) : IsSmall (h.fiberSum π) := by
  intro ε hε
  refine ((h ε hε).image π).subset fun b (hb : ε ≤ absVal (h.fiberSum π b)) => ?_
  have h0 : (h.restrict π b).family.hsum ≠ 0 := fun h0 => by
    rw [IsSmall.fiberSum, h0, map_zero] at hb
    exact hε.not_ge hb
  obtain ⟨a, ha⟩ := exists_absVal_hsum_le _ h0
  rw [IsSmall.family_apply] at ha
  split_ifs at ha with hab
  · exact ⟨a, hb.trans ha, hab⟩
  · rw [map_zero] at ha
    exact absurd (hb.trans ha) hε.not_ge

/-- **Fubini for small families.** Summing a small family along the fibers of a map, and then summing the fiber sums, gives the sum of the family. -/
theorem IsSmall.hsum_fiberSum (h : IsSmall x) (π : α → β) :
    (h.isSmall_fiberSum π).family.hsum = h.family.hsum := by
  ext γ
  have hS := h.family.finite_co_support γ
  have hfib : ∀ b, (h.fiberSum π b).coeff γ =
      ∑ a ∈ hS.toFinset, if π a = b then (x a).coeff γ else 0 := by
    intro b
    rw [IsSmall.fiberSum, HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := hS.toFinset)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [IsSmall.family_apply]
      split_ifs <;> simp
    · intro a ha
      refine (Set.Finite.mem_toFinset _).2 fun h0 => ha ?_
      have h0' : (x a).coeff γ = 0 := h0
      rw [IsSmall.family_apply]
      split_ifs
      · exact h0'
      · exact HahnSeries.coeff_zero
  have hT : {b | ((h.isSmall_fiberSum π).family b).coeff γ ≠ 0} ⊆ ↑(hS.toFinset.image π) := by
    intro b hb
    rw [Set.mem_ofPred_eq, IsSmall.family_apply, hfib] at hb
    obtain ⟨a, ha, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨a, ha, ?_⟩
    by_contra h'
    exact hab (ite_eq_right h')
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hT,
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := hS.toFinset)
      fun a ha => (Set.Finite.mem_toFinset _).2 ha]
  simp only [IsSmall.family_apply, hfib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem π ha)]

end Small

section LawCoeff

open MvPowerSeries

variable {R : Type*} [CommRing R]

/-- The exponent of `s^e t^d`, with `s = X (inl ())` and `t = X (inr ())`. -/
noncomputable def bidegree (e d : ℕ) : Unit ⊕ Unit →₀ ℕ :=
  Finsupp.single (Sum.inl ()) e + Finsupp.single (Sum.inr ()) d

@[simp]
theorem bidegree_inl (e d : ℕ) : bidegree e d (Sum.inl ()) = e := by
  simp [bidegree]

@[simp]
theorem bidegree_inr (e d : ℕ) : bidegree e d (Sum.inr ()) = d := by
  simp [bidegree]

theorem bidegree_inj {e d e' d' : ℕ} : bidegree e d = bidegree e' d' ↔ e = e' ∧ d = d' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa using DFunLike.congr_fun h (Sum.inl ())
  · simpa using DFunLike.congr_fun h (Sum.inr ())

/-- The law `s + t + c s t`. -/
noncomputable def lawSeries (c : R) : MvPowerSeries (Unit ⊕ Unit) R :=
  X (Sum.inl ()) + X (Sum.inr ()) + C c * X (Sum.inl ()) * X (Sum.inr ())

/-- The coefficient `m_n(e, d)` of `s^e t^d` in `(s + t + c s t)^n`. -/
noncomputable def lawCoeff (c : R) (n e d : ℕ) : R :=
  coeff (bidegree e d) (lawSeries c ^ n)

theorem monomial_bidegree (j l : ℕ) (a : R) :
    monomial (bidegree j l) a = C a * X (Sum.inl ()) ^ j * X (Sum.inr ()) ^ l := by
  rw [X_pow_eq, X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial,
    zero_add, mul_one, mul_one, bidegree]

/-- The binomial expansion `(s + t + c s t)^n = Σ_{i ≤ j ≤ n} C(n, j) C(j, i) c^i s^j t^{i + n - j}`. -/
theorem lawSeries_pow (c : R) (n : ℕ) :
    lawSeries c ^ n = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1),
      monomial (bidegree j (i + (n - j))) (c ^ i * (j.choose i : R) * (n.choose j : R)) := by
  rw [lawSeries, show (X (Sum.inl ()) + X (Sum.inr ()) + C c * X (Sum.inl ()) * X (Sum.inr ()) :
      MvPowerSeries (Unit ⊕ Unit) R) =
      X (Sum.inl ()) * (C c * X (Sum.inr ()) + 1) + X (Sum.inr ()) by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [monomial_bidegree, map_mul, map_mul, map_pow, map_natCast, map_natCast]
  ring

/-- `m_n(e, d)` as a double sum. -/
theorem lawCoeff_eq (c : R) (n e d : ℕ) :
    lawCoeff c n e d = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1),
      if e = j ∧ d = i + (n - j) then c ^ i * (j.choose i : R) * (n.choose j : R) else 0 := by
  rw [lawCoeff, lawSeries_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial]
  exact if_congr bidegree_inj rfl rfl

/-- `m_n(e, d)` vanishes unless `e ≤ n`, `d ≤ n` and `n ≤ e + d`. -/
theorem lawCoeff_eq_zero (c : R) {n e d : ℕ} (h : ¬(e ≤ n ∧ d ≤ n ∧ n ≤ e + d)) :
    lawCoeff c n e d = 0 := by
  rw [lawCoeff_eq]
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  rintro ⟨rfl, rfl⟩
  rw [Finset.mem_range] at hj hi
  exact h ⟨by omega, by omega, by omega⟩

theorem le_of_lawCoeff_ne_zero {c : R} {n e d : ℕ} (h : lawCoeff c n e d ≠ 0) :
    e ≤ n ∧ d ≤ n ∧ n ≤ e + d :=
  by_contra fun h' => h (lawCoeff_eq_zero c h')

/-- `|m_n(e, d)| ≤ 1` when `|c| ≤ 1`. -/
theorem absVal_map_lawCoeff_le {κ : Type*} [Field κ] (φ : R →+* HahnSeries ℝ κ) {c : R}
    (hc : absVal (φ c) ≤ 1) (n e d : ℕ) : absVal (φ (lawCoeff c n e d)) ≤ 1 := by
  have hnat : ∀ m : ℕ, absVal (m : HahnSeries ℝ κ) ≤ 1 := fun m =>
    natCast_mem (absVal (κ := κ)).integer m
  rw [lawCoeff_eq, map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [apply_ite φ, map_zero]
  split_ifs
  · simp only [map_mul, map_pow, map_natCast]
    exact mul_le_one' (mul_le_one' (pow_le_one₀ zero_le hc) (hnat _)) (hnat _)
  · rw [map_zero]
    exact zero_le

/-- Evaluating the expansion of `(s + t + c s t)^n` at `s = x`, `t = y`: `Σ_{e, d ≤ n} m_n(e, d) x^e y^d = (x + y + c x y)^n`. -/
theorem sum_map_lawCoeff_mul {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (x y : S) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
      φ (lawCoeff c n e d) * x ^ e * y ^ d = (x + y + φ c * x * y) ^ n := by
  let E : MvPowerSeries (Unit ⊕ Unit) R →+ S :=
    { toFun := fun Φ => ∑ e ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
        φ (coeff (bidegree e d) Φ) * x ^ e * y ^ d
      map_zero' := by simp
      map_add' := fun a b => by simp only [map_add, add_mul, Finset.sum_add_distrib] }
  have hmono : ∀ j l a, j ≤ n → l ≤ n → E (monomial (bidegree j l) a) = φ a * x ^ j * y ^ l := by
    intro j l a hj hl
    change ∑ e ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
      φ (coeff (bidegree e d) (monomial (bidegree j l) a)) * x ^ e * y ^ d = _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega)) fun e _ he =>
        Finset.sum_eq_zero fun d _ => by
          rw [coeff_monomial, ite_eq_right fun h => he (bidegree_inj.1 h).1, map_zero, zero_mul,
            zero_mul],
      Finset.sum_eq_single_of_mem l (Finset.mem_range.2 (by omega)) fun d _ hd => by
          rw [coeff_monomial, ite_eq_right fun h => hd (bidegree_inj.1 h).2, map_zero, zero_mul,
            zero_mul],
      coeff_monomial, ite_eq_left rfl]
  change E (lawSeries c ^ n) = _
  rw [lawSeries_pow, map_sum,
    show x + y + φ c * x * y = x * (φ c * y + 1) + y by ring, add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_sum, mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hj hi
  rw [hmono _ _ _ (by omega) (by omega), map_mul, map_mul, map_pow, map_natCast, map_natCast]
  ring

/-- The coefficient of `s^e t^d` in `g(s + t + c s t)` is `Σ_{n ≤ e + d} coeff_n g m_n(e, d)`. -/
theorem coeff_subst_lawSeries (c : R) (g : PowerSeries R) (e d : ℕ) :
    coeff (bidegree e d) (subst (fun _ : Unit => lawSeries c) g) =
      ∑ n ∈ Finset.range (e + d + 1), PowerSeries.coeff n g * lawCoeff c n e d := by
  have ha : HasSubst (fun _ : Unit => lawSeries c) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp [lawSeries]
  rw [coeff_subst ha, finsum_eq_sum_of_support_subset (s := (Finset.range (e + d + 1)).map
      ⟨fun n => Finsupp.single () n, Finsupp.single_injective ()⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Function.Embedding.coeFn_mk, Finsupp.prod_single_index (by simp), smul_eq_mul]
    rfl
  · intro D hD
    rw [Function.mem_support, Finsupp.unique_single D, Finsupp.prod_single_index (by simp),
      smul_eq_mul] at hD
    have hn := (le_of_lawCoeff_ne_zero (right_ne_zero_of_mul hD)).2.2
    rw [Finset.coe_map, Set.mem_image]
    exact ⟨D default, Finset.mem_range.2 (by omega), (Finsupp.unique_single D).symm⟩

end LawCoeff

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

namespace FormalFlow

variable (F : FormalFlow L)

/-- **The law, coefficientwise.** `coeff_d α(coeff_e α(f)) = Σ_{n ≤ e + d} coeff_n α(f) m_n(e, d)`, the coefficient of `s^e t^d` in the law `α^{(t)} ∘ α^{(s)} = α^{(s + t + c s t)}`. -/
theorem coeff_coeff_eq_sum (f : L) (e d : ℕ) :
    PowerSeries.coeff d (F.toAlgHom (PowerSeries.coeff e (F.toAlgHom f))) =
      ∑ n ∈ Finset.range (e + d + 1),
        PowerSeries.coeff n (F.toAlgHom f) * lawCoeff F.lawConst n e d := by
  have h := congrArg (MvPowerSeries.coeff (bidegree e d)) (F.hasLaw f)
  rw [HasseSchmidtMap.coeff_extendCoeffwise_eq, bidegree_inl, bidegree_inr] at h
  exact h.trans (coeff_subst_lawSeries _ _ e d)

/-- The terms `T(n, e, d) = coeff_n α(f) m_n(e, d) b''^e b'^d` of the double expansion. -/
noncomputable def lawTerm (b' b'' : HahnSeries ℝ κ) (f : L) (i : ℕ × ℕ × ℕ) : HahnSeries ℝ κ :=
  ((PowerSeries.coeff i.1 (F.toAlgHom f) * lawCoeff F.lawConst i.1 i.2.1 i.2.2 : L) :
    HahnSeries ℝ κ) * b'' ^ i.2.1 * b' ^ i.2.2

theorem lawTerm_apply (b' b'' : HahnSeries ℝ κ) (f : L) (n e d : ℕ) :
    F.lawTerm b' b'' f (n, e, d) =
      ((PowerSeries.coeff n (F.toAlgHom f) * lawCoeff F.lawConst n e d : L) : HahnSeries ℝ κ) *
        b'' ^ e * b' ^ d :=
  rfl

theorem lawTerm_eq_zero (b' b'' : HahnSeries ℝ κ) (f : L) {n e d : ℕ}
    (h : lawCoeff F.lawConst n e d = 0) : F.lawTerm b' b'' f (n, e, d) = 0 := by
  rw [lawTerm_apply, h, mul_zero, ZeroMemClass.coe_zero, zero_mul, zero_mul]

variable {F}

/-- `|T(n, e, d)| ≤ |f| (ρ/t)^n` for a flow norm-nonincreasing at `t > ρ`. -/
theorem absVal_lawTerm_le {b' b'' : HahnSeries ℝ κ} {ρ t : ℝ≥0} (hb' : absVal b' ≤ ρ)
    (hb'' : absVal b'' ≤ ρ) (hρ1 : ρ ≤ 1) (hρt : ρ < t)
    (ht : IsNormNonincreasingAt L F.toAlgHom t) (f : L) (n e d : ℕ) :
    absVal (F.lawTerm b' b'' f (n, e, d)) ≤ absVal (f : HahnSeries ℝ κ) * (ρ / t) ^ n := by
  by_cases hm : lawCoeff F.lawConst n e d = 0
  · rw [F.lawTerm_eq_zero b' b'' f hm, map_zero]
    exact zero_le
  have hn := (le_of_lawCoeff_ne_zero hm).2.2
  have hc := F.absVal_coeff_mul_le ht f n
  have hm1 : absVal ((lawCoeff F.lawConst n e d : L) : HahnSeries ℝ κ) ≤ 1 :=
    absVal_map_lawCoeff_le (algebraMap L (HahnSeries ℝ κ)) F.absVal_lawConst_le_one n e d
  have ht0 : t ≠ 0 := (zero_le.trans_lt hρt).ne'
  set a := ((PowerSeries.coeff n (F.toAlgHom f) : L) : HahnSeries ℝ κ)
  rw [lawTerm_apply, MulMemClass.coe_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ absVal a * 1 * ρ ^ e * ρ ^ d := by gcongr
    _ = absVal a * ρ ^ (e + d) := by ring
    _ ≤ absVal a * ρ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hρ1 hn) zero_le
    _ = absVal a * t ^ n * (ρ / t) ^ n := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ ht0]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc zero_le

/-- The triple family `T` is small. -/
theorem isSmall_lawTerm {b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb' : absVal b' ≤ ρ)
    (hb'' : absVal b'' ≤ ρ) (hρ : F.IsBallRadius ρ) (f : L) : IsSmall (F.lawTerm b' b'' f) := by
  obtain ⟨t, hρt, ht⟩ := hρ.exists_lt
  have hρ1 : ρ ≤ 1 := hρ.1.trans F.cap_lt_one.le
  have hq : ρ / t < 1 := (div_lt_one (zero_le.trans_lt hρt)).2 hρt
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, N ≤ n → absVal (f : HahnSeries ℝ κ) * (ρ / t) ^ n < ε := by
    rcases eq_or_ne (absVal (f : HahnSeries ℝ κ)) 0 with h0 | h0
    · exact ⟨0, fun n _ => by rw [h0, zero_mul]; exact hε⟩
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 h0)) hq
    refine ⟨N, fun n hn => ?_⟩
    calc _ ≤ absVal (f : HahnSeries ℝ κ) * (ρ / t) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le hn) zero_le
      _ < absVal (f : HahnSeries ℝ κ) * (ε / absVal (f : HahnSeries ℝ κ)) :=
          mul_lt_mul_of_pos_left hN (pos_iff_ne_zero.2 h0)
      _ = ε := mul_div_cancel₀ ε h0
  refine ((Set.finite_lt_nat N).prod ((Set.finite_lt_nat N).prod (Set.finite_lt_nat N))).subset ?_
  rintro ⟨n, e, d⟩ (hi : ε ≤ absVal (F.lawTerm b' b'' f (n, e, d)))
  have hm : lawCoeff F.lawConst n e d ≠ 0 := fun hm => by
    rw [F.lawTerm_eq_zero b' b'' f hm, map_zero] at hi
    exact hε.not_ge hi
  obtain ⟨he, hd, -⟩ := le_of_lawCoeff_ne_zero hm
  have hn : n < N := by
    by_contra hn
    exact (hi.trans (absVal_lawTerm_le hb' hb'' hρ1 hρt ht f n e d)).not_gt (hN n (not_lt.1 hn))
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  omega

/-- On a ball of realization, `|b'' + b' + c b'' b'| ≤ ρ`. -/
theorem absVal_law_le {b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb' : absVal b' ≤ ρ)
    (hb'' : absVal b'' ≤ ρ) (hρ : F.IsBallRadius ρ) :
    absVal (b'' + b' + (F.lawConst : HahnSeries ℝ κ) * b'' * b') ≤ ρ := by
  have hρ1 : ρ ≤ 1 := hρ.1.trans F.cap_lt_one.le
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le hb'' hb')) ?_)
  rw [map_mul, map_mul]
  calc _ ≤ 1 * ρ * ρ := by gcongr; exact F.absVal_lawConst_le_one
    _ ≤ 1 * ρ * 1 := by gcongr
    _ = ρ := by ring

/-- Summing `T` over `(e, d)` gives the terms of `Q_{b'' + b' + c b'' b'}(f)`. -/
theorem fiberSum_fst_lawTerm {b' b'' : HahnSeries ℝ κ} {f : L} (h : IsSmall (F.lawTerm b' b'' f))
    (n : ℕ) : h.fiberSum Prod.fst n =
      F.realizeTerm (b'' + b' + (F.lawConst : HahnSeries ℝ κ) * b'' * b') f n := by
  rw [IsSmall.fiberSum, IsSmall.hsum_eq_sum _
    (s := {n} ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))]
  · have hP : ∑ e ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
        ((lawCoeff F.lawConst n e d : L) : HahnSeries ℝ κ) * b'' ^ e * b' ^ d =
        (b'' + b' + (F.lawConst : HahnSeries ℝ κ) * b'' * b') ^ n :=
      sum_map_lawCoeff_mul (algebraMap L (HahnSeries ℝ κ)) F.lawConst b'' b' n
    rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_product, realizeTerm, ← hP,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ite_eq_left rfl, lawTerm_apply, MulMemClass.coe_mul]
    ring
  · rintro ⟨n', e, d⟩ hi
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hi
    dsimp only
    split_ifs with hn'
    · subst hn'
      exact F.lawTerm_eq_zero b' b'' f (lawCoeff_eq_zero _ fun h' => hi ⟨rfl, by omega, by omega⟩)
    · rfl

/-- Summing `T` over `n` gives `coeff_d α(coeff_e α(f)) b''^e b'^d`. -/
theorem fiberSum_snd_lawTerm {b' b'' : HahnSeries ℝ κ} {f : L} (h : IsSmall (F.lawTerm b' b'' f))
    (e d : ℕ) : h.fiberSum Prod.snd (e, d) =
      ((PowerSeries.coeff d (F.toAlgHom (PowerSeries.coeff e (F.toAlgHom f))) : L) :
        HahnSeries ℝ κ) * b'' ^ e * b' ^ d := by
  rw [IsSmall.fiberSum, IsSmall.hsum_eq_sum _ (s := Finset.range (e + d + 1) ×ˢ {(e, d)})]
  · rw [Finset.sum_product, F.coeff_coeff_eq_sum, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_singleton, ite_eq_left rfl, lawTerm_apply]
  · rintro ⟨n, e', d'⟩ hi
    dsimp only
    split_ifs with hed
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hed
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range, and_true,
        not_lt] at hi
      exact F.lawTerm_eq_zero b' b'' f (lawCoeff_eq_zero _ fun h' => by omega)
    · rfl

variable (F)

/-- The terms `Q_{b'}(coeff_e α(f)) b''^e`. -/
noncomputable def realizeCompTerm (b' b'' : HahnSeries ℝ κ) (f : L) (e : ℕ) : HahnSeries ℝ κ :=
  F.realize b' (PowerSeries.coeff e (F.toAlgHom f)) * b'' ^ e

open Classical in
/-- `Q_{b'}` applied coefficientwise to `Q_{b''}(f) = Σ_e coeff_e α(f) b''^e`: the sum `Σ_e Q_{b'}(coeff_e α(f)) b''^e` when its terms tend to `0`, and `0` otherwise. -/
noncomputable def realizeComp (b' b'' : HahnSeries ℝ κ) (f : L) : HahnSeries ℝ κ :=
  if h : AbsValTendsToZero (F.realizeCompTerm b' b'' f) then h.family.hsum else 0

variable {F}

theorem realizeComp_eq_hsum {b' b'' : HahnSeries ℝ κ} {f : L}
    (h : AbsValTendsToZero (F.realizeCompTerm b' b'' f)) :
    F.realizeComp b' b'' f = h.family.hsum :=
  dite_eq_left h

/-- On a ball of realization, the terms `Q_{b'}(coeff_e α(f)) b''^e` tend to `0`: they have the absolute values of the terms of `Q_{b''}(f)`. -/
theorem absValTendsToZero_realizeCompTerm {b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0}
    (hb' : absVal b' ≤ ρ) (hb'' : absVal b'' ≤ ρ) (hρ : F.IsBallRadius ρ) (f : L) :
    AbsValTendsToZero (F.realizeCompTerm b' b'' f) :=
  (F.absValTendsToZero_realizeTerm hb'' hρ f).mono fun e => by
    rw [realizeCompTerm, realizeTerm, map_mul, map_mul, F.absVal_realize hb' hρ]

/-- Summing the sums of `T` over `n` along `d` gives `Q_{b'}(coeff_e α(f)) b''^e`. -/
theorem realizeCompTerm_eq_fiberSum {b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb' : absVal b' ≤ ρ)
    (hρ : F.IsBallRadius ρ) {f : L} (h : IsSmall (F.lawTerm b' b'' f)) (e : ℕ) :
    F.realizeCompTerm b' b'' f e = (h.isSmall_fiberSum Prod.snd).fiberSum Prod.fst e := by
  have hr := F.absValTendsToZero_realizeTerm hb' hρ (PowerSeries.coeff e (F.toAlgHom f))
  let ι : ℕ ↪ ℕ × ℕ := ⟨fun d => (e, d), fun _ _ h => (Prod.mk.inj h).2⟩
  rw [realizeCompTerm, realize_eq hr, mul_comm _ (b'' ^ e),
    ← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_embDomain (f := ι),
    IsSmall.fiberSum]
  refine congrArg _ (HahnSeries.SummableFamily.ext fun p => ?_)
  obtain ⟨e', d⟩ := p
  rw [IsSmall.family_apply]
  dsimp only
  by_cases he : e' = e
  · subst he
    rw [ite_eq_left rfl, fiberSum_snd_lawTerm, show ((e', d) : ℕ × ℕ) = ι d from rfl,
      HahnSeries.SummableFamily.embDomain_image, HahnSeries.SummableFamily.smul_apply,
      AbsValTendsToZero.family_apply, realizeTerm, HahnSeries.of_symm_smul_of_eq_mul]
    ring
  · rw [HahnSeries.SummableFamily.embDomain_of_notMem_range, ite_eq_right he]
    rintro ⟨d', hd'⟩
    exact he (Prod.mk.inj hd').1.symm

/-- `Q_{b'' + b' + c b'' b'}(f)` is the sum of `T`. -/
theorem realize_law_eq_hsum {b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb' : absVal b' ≤ ρ)
    (hb'' : absVal b'' ≤ ρ) (hρ : F.IsBallRadius ρ) (f : L) :
    F.realize (b'' + b' + (F.lawConst : HahnSeries ℝ κ) * b'' * b') f =
      (F.isSmall_lawTerm hb' hb'' hρ f).family.hsum := by
  have h := F.isSmall_lawTerm hb' hb'' hρ f
  have hμ := F.absValTendsToZero_realizeTerm (absVal_law_le hb' hb'' hρ) hρ f
  rw [realize_eq hμ, ← h.hsum_fiberSum Prod.fst]
  exact (h.isSmall_fiberSum Prod.fst).hsum_congr fun n => (fiberSum_fst_lawTerm h n).symm

/-- **Section 21.3, Part 1, (d), the group law** (Volume 10). Let `α` be a formal flow of `L` with law `s + t + c s t`, `ρ` with `ρ ≤ cap` and `ρ < r`, and `|b'|, |b''| ≤ ρ`. Then applying `Q_{b'}` coefficientwise to `Q_{b''}(f)` gives `Q_{b'' + b' + c b'' b'}(f)`: `Σ_e Q_{b'}(coeff_e α(f)) b''^e = Q_{b'' + b' + c b'' b'}(f)`. The book takes `(b', b'')` a Gauss pair; the proof uses only the bounds. -/
theorem realizeComp_eq {b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb' : absVal b' ≤ ρ)
    (hb'' : absVal b'' ≤ ρ) (hρ : F.IsBallRadius ρ) (f : L) :
    F.realizeComp b' b'' f = F.realize (b'' + b' + (F.lawConst : HahnSeries ℝ κ) * b'' * b') f := by
  have h := F.isSmall_lawTerm hb' hb'' hρ f
  have hS := h.isSmall_fiberSum Prod.snd
  rw [realizeComp_eq_hsum (F.absValTendsToZero_realizeCompTerm hb' hb'' hρ f),
    F.realize_law_eq_hsum hb' hb'' hρ f, ← h.hsum_fiberSum Prod.snd, ← hS.hsum_fiberSum Prod.fst]
  exact (hS.isSmall_fiberSum Prod.fst).hsum_congr fun e =>
    realizeCompTerm_eq_fiberSum hb' hρ h e

/-- **Section 21.3, Part 1, (d), through an extension** (Volume 10). If `g` is an isometric automorphism of `Ω` that agrees with `Q_{b'}` on `L` and fixes `b''`, then `g(Q_{b''}(f)) = Q_{b'' + b' + c b'' b'}(f)`, for `|b'|, |b''| ≤ ρ` on a ball of realization. -/
theorem map_realize {b' b'' : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb' : absVal b' ≤ ρ)
    (hb'' : absVal b'' ≤ ρ) (hρ : F.IsBallRadius ρ) {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g) (hgL : ∀ a : L, g a = F.realize b' a) (hgb : g b'' = b'') (f : L) :
    g (F.realize b'' f) = F.realize (b'' + b' + (F.lawConst : HahnSeries ℝ κ) * b'' * b') f := by
  have hr := F.absValTendsToZero_realizeTerm hb'' hρ f
  have hc := F.absValTendsToZero_realizeCompTerm hb' hb'' hρ f
  rw [← F.realizeComp_eq hb' hb'' hρ f, realizeComp_eq_hsum hc, realize_eq hr,
    show hr.family.hsum = hr.isSmall.family.hsum from rfl, ← hr.isSmall.hsum_map hg,
    show hc.family.hsum = hc.isSmall.family.hsum from rfl]
  refine hc.isSmall.hsum_congr (s := (hr.isSmall.map hg).family) fun e => ?_
  simp only [IsSmall.family_apply, realizeTerm, realizeCompTerm, map_mul, map_pow, hgL, hgb]

end FormalFlow

end Singularity.Charts
