/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.HahnAlgClosed.NewtonStep

/-!
# The Hahn field over an algebraically closed field is algebraically closed

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It proves Lemma 9.9.1, part 1, of the handbook (Volume 9): for an algebraically closed field `K` of any characteristic, the Hahn field `H = HahnSeries ℝ K` is algebraically closed ([Kap42], MacLane). This is also Proposition 14.1.1(a) of Volume 10 (milestone M4, issue #1434), and the instance makes `HahnSeries ℝ κ` algebraically closed, so also separably closed, for each algebraically closed `κ`. The named statement `Singularity.T5CoefficientCriterion.HahnAlgClosed` follows in `Singularity.Valuation.HahnAlgClosed.Consequences`.

## The proof

Fix `P ∈ H[X]` with `deg P ≥ 1`, and let `F_a(γ) = gaussVal γ (P(X + a))` be the tropical polynomial of `P` at `a` (`tropVal`). MacLane builds a root by a transfinite sequence of Newton steps. Here Zorn's lemma replaces the transfinite recursion, and the Newton polygon at `a` replaces the roots of `P` in an algebraic closure.

* A series `a` is good (`IsGood P a`) if `F_a` increases strictly after each point of the support of `a`.
* `b` extends `a` (`Extends a b`) if `v(b - a) > e` for each `e` in the support of `a`. This relation is transitive.
* A chain of good series has an upper bound: the series `u` whose coefficients come from the members of the chain (`chainSeries`). The support of `u` is the union of the supports, and it is well founded. Each member extends to `u`, and `u` is good, because `F_u = F_a` on `(-∞, v(u - a)]` (`tropVal_eq_of_le`).
* Let `a` be a maximal good series. If `P(a) ≠ 0`, the Newton step (`exists_newton_step`) gives `g` and `z ≠ 0`. The function `F_a` is constant on `[g, ∞)`, so `g` is larger than each point of the support of `a`. Then `a + z t^g` is good and extends `a`, and it is not equal to `a`. This contradicts the maximality, so `P(a) = 0`.

## Main results

* `exists_isGood_root`: each `P ∈ H[X]` with `deg P ≥ 1` has a root in `H`.
* `isAlgClosed_hahnSeries`: Lemma 9.9.1, part 1, for `HahnSeries ℝ K`. It is also an instance.

## References

* The handbook, Volume 9, Lemma 9.9.1, and Volume 10, Proposition 14.1.1(a).
* S. MacLane, The universality of formal power series fields, Bull. Amer. Math. Soc. 45 (1939).
* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open Polynomial

namespace Singularity

namespace T5HahnAlgClosed

variable {K : Type*} [Field K]

/-! ### Extensions of series -/

/-- **An extension of a series.** `b` extends `a` if `v(b - a) > e` for each `e` in the support of `a`. -/
def Extends (a b : HahnSeries ℝ K) : Prop :=
  ∀ e ∈ a.support, (e : WithTop ℝ) < (b - a).orderTop

theorem coeff_eq_of_extends {a b : HahnSeries ℝ K} (h : Extends a b) {e₀ : ℝ}
    (he₀ : e₀ ∈ a.support) {e : ℝ} (he : e ≤ e₀) : b.coeff e = a.coeff e := by
  have h0 : (b - a).coeff e = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_le_of_lt (WithTop.coe_le_coe.2 he) (h e₀ he₀))
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at h0

theorem support_subset_of_extends {a b : HahnSeries ℝ K} (h : Extends a b) :
    a.support ⊆ b.support := fun e he => by
  rw [HahnSeries.mem_support, coeff_eq_of_extends h he le_rfl]
  exact he

theorem extends_trans {a b c : HahnSeries ℝ K} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := fun e he => by
  have hc : c - a = (c - b) + (b - a) := by abel
  rw [hc]
  exact lt_of_lt_of_le (lt_min (hbc e (support_subset_of_extends hab he)) (hab e he))
    HahnSeries.min_orderTop_le_orderTop_add

/-- If all coefficients at the points `≤ e` vanish, then `e < v(x)`. -/
theorem lt_orderTop_of_forall_le {x : HahnSeries ℝ K} {e : ℝ} (h : ∀ j ≤ e, x.coeff j = 0) :
    (e : WithTop ℝ) < x.orderTop := by
  by_contra hle
  rw [not_lt] at hle
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hle
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe] at hle
  exact (mt HahnSeries.coeff_order_eq_zero.1 hx) (h _ hle)

/-- A real number between `e` and `δ` if `e < δ`. -/
theorem exists_real_between {e : ℝ} {δ : WithTop ℝ} (h : (e : WithTop ℝ) < δ) :
    ∃ e' : ℝ, e < e' ∧ (e' : WithTop ℝ) ≤ δ := by
  induction δ using WithTop.recTopCoe with
  | top => exact ⟨e + 1, by linarith, le_top⟩
  | coe d => exact ⟨d, WithTop.coe_lt_coe.1 h, le_rfl⟩

/-! ### Good series -/

/-- **A good series.** The tropical polynomial `F_a` of `P` at `a` increases strictly after each point of the support of `a`. -/
def IsGood (P : (HahnSeries ℝ K)[X]) (a : HahnSeries ℝ K) : Prop :=
  ∀ e ∈ a.support, ∀ e' : ℝ, e < e' → tropVal P a e < tropVal P a e'

/-- If `b` extends the good series `a` and `e` lies in the support of `a`, then `F_b(e) < F_b(e')` for each `e' > e`. -/
theorem tropVal_lt_of_extends {P : (HahnSeries ℝ K)[X]} {a b : HahnSeries ℝ K} (ha : IsGood P a)
    (hab : Extends a b) {e : ℝ} (he : e ∈ a.support) {e' : ℝ} (hee' : e < e') :
    tropVal P b e < tropVal P b e' := by
  obtain ⟨e₄, he₄, he₄δ⟩ := exists_real_between (hab e he)
  have h3 : e < min e' e₄ := lt_min hee' he₄
  have hδe : (e : WithTop ℝ) ≤ (b - a).orderTop := (hab e he).le
  have hδ3 : ((min e' e₄ : ℝ) : WithTop ℝ) ≤ (b - a).orderTop :=
    le_trans (WithTop.coe_le_coe.2 (min_le_right _ _)) he₄δ
  rw [tropVal_eq_of_le P hδe]
  refine lt_of_lt_of_le ?_ (tropVal_mono P b (min_le_left e' e₄))
  rw [tropVal_eq_of_le P hδ3]
  exact ha e he _ h3

/-! ### Chains -/

section Chain

variable {P : (HahnSeries ℝ K)[X]}

/-- The relation `Extends` on good series. -/
def GoodExtends (P : (HahnSeries ℝ K)[X]) (x y : {a : HahnSeries ℝ K // IsGood P a}) : Prop :=
  Extends x.1 y.1

variable {c : Set {a : HahnSeries ℝ K // IsGood P a}}

/-- In a chain, a point `e` below a point of the support of `x` that lies in the support of `y` also lies in the support of `x`. -/
theorem mem_support_of_chain (hc : IsChain (GoodExtends P) c) {x y : {a // IsGood P a}}
    (hx : x ∈ c) (hy : y ∈ c) {e₀ e : ℝ} (he₀ : e₀ ∈ x.1.support) (he : e ≤ e₀)
    (hey : e ∈ y.1.support) : e ∈ x.1.support := by
  rcases eq_or_ne x y with rfl | hxy
  · exact hey
  rcases hc hx hy hxy with h | h
  · rw [HahnSeries.mem_support, ← coeff_eq_of_extends h he₀ he]
    exact hey
  · exact support_subset_of_extends h hey

/-- In a chain, the coefficients at a point below a point of the support of `x` agree with the coefficients of `x`. -/
theorem coeff_eq_of_chain (hc : IsChain (GoodExtends P) c) {x y : {a // IsGood P a}}
    (hx : x ∈ c) (hy : y ∈ c) {e₀ e : ℝ} (he₀ : e₀ ∈ x.1.support) (he : e ≤ e₀)
    (hey : e ∈ y.1.support) : y.1.coeff e = x.1.coeff e := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  rcases hc hx hy hxy with h | h
  · exact coeff_eq_of_extends h he₀ he
  · exact (coeff_eq_of_extends h hey le_rfl).symm

/-- The union of the supports of a chain. -/
def chainSupport (c : Set {a : HahnSeries ℝ K // IsGood P a}) : Set ℝ :=
  {e | ∃ x ∈ c, e ∈ x.1.support}

theorem isWF_chainSupport (hc : IsChain (GoodExtends P) c) : (chainSupport c).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  obtain ⟨x₀, hx₀, h0⟩ := hmem 0
  have hall : ∀ n, f n ∈ x₀.1.support := by
    intro n
    obtain ⟨y, hy, hn⟩ := hmem n
    exact mem_support_of_chain hc hx₀ hy h0 (hf.antitone (Nat.zero_le n)) hn
  exact (Set.isWF_iff_no_descending_seq.1 x₀.1.isWF_support) f hf hall

open Classical in
/-- The coefficients of the upper bound of a chain. -/
noncomputable def chainCoeff (c : Set {a : HahnSeries ℝ K // IsGood P a}) (e : ℝ) : K :=
  if h : ∃ x ∈ c, e ∈ x.1.support then (Classical.choose h).1.coeff e else 0

theorem chainCoeff_support_subset (c : Set {a : HahnSeries ℝ K // IsGood P a}) :
    Function.support (chainCoeff c) ⊆ chainSupport c := by
  intro e he
  by_contra h
  apply he
  unfold chainCoeff
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- **The upper bound of a chain.** The series whose coefficients come from the members of the chain. -/
noncomputable def chainSeries (hc : IsChain (GoodExtends P) c) : HahnSeries ℝ K where
  coeff := chainCoeff c
  isPWO_support' := ((isWF_chainSupport hc).mono (chainCoeff_support_subset c)).isPWO

theorem chainSeries_coeff_eq (hc : IsChain (GoodExtends P) c) {x : {a // IsGood P a}}
    (hx : x ∈ c) {e₀ e : ℝ} (he₀ : e₀ ∈ x.1.support) (he : e ≤ e₀) :
    (chainSeries hc).coeff e = x.1.coeff e := by
  show chainCoeff c e = _
  rw [chainCoeff]
  split_ifs with h
  · have hy := Classical.choose_spec h
    exact coeff_eq_of_chain hc hx hy.1 he₀ he hy.2
  · by_contra hne
    exact h ⟨x, hx, fun h0 => hne h0.symm⟩

theorem extends_chainSeries (hc : IsChain (GoodExtends P) c) {x : {a // IsGood P a}}
    (hx : x ∈ c) : Extends x.1 (chainSeries hc) := by
  intro e₀ he₀
  refine lt_orderTop_of_forall_le fun j hj => ?_
  rw [HahnSeries.coeff_sub, chainSeries_coeff_eq hc hx he₀ hj, sub_self]

theorem isGood_chainSeries (hc : IsChain (GoodExtends P) c) : IsGood P (chainSeries hc) := by
  intro e he e' hee'
  have he' : chainCoeff c e ≠ 0 := he
  obtain ⟨x, hx, hex⟩ : ∃ x ∈ c, e ∈ x.1.support := by
    by_contra h
    apply he'
    classical
    unfold chainCoeff
    rw [dite_eq_right_iff]
    exact fun h' => absurd h' h
  exact tropVal_lt_of_extends x.2 (extends_chainSeries hc hx) hex hee'

/-- Each chain of good series has an upper bound. -/
theorem exists_ub_of_isChain (hc : IsChain (GoodExtends P) c) :
    ∃ ub : {a // IsGood P a}, ∀ x ∈ c, GoodExtends P x ub :=
  ⟨⟨chainSeries hc, isGood_chainSeries hc⟩, fun _ hx => extends_chainSeries hc hx⟩

end Chain

/-! ### The root -/

/-- **A maximal good series is a root.** Let `K` be algebraically closed, let `deg P ≥ 1` and let `a` be a good series such that each good extension `b` of `a` has `a` as an extension. Then `P(a) = 0`. -/
theorem eval_eq_zero_of_maximal [IsAlgClosed K] {P : (HahnSeries ℝ K)[X]} (hP : 1 ≤ P.natDegree)
    {a : HahnSeries ℝ K} (ha : IsGood P a)
    (hmax : ∀ b, IsGood P b → Extends a b → Extends b a) : P.eval a = 0 := by
  by_contra hne
  set Q := taylor a P with hQ
  have hQ0 : Q.coeff 0 = P.eval a := by rw [hQ, taylor_coeff_zero]
  have hQd : 1 ≤ Q.natDegree := by rw [hQ, natDegree_taylor]; exact hP
  obtain ⟨g, z, hz, hA, hlt⟩ := exists_newton_step Q (hQ0 ▸ hne) hQd
  -- `F_a` is constant on `[g, ∞)`
  have hconst : ∀ γ : ℝ, g ≤ γ → tropVal P a γ = (Q.coeff 0).orderTop := by
    intro γ hγ
    refine le_antisymm (gaussVal_le_coeff_zero γ Q) (le_gaussVal_iff.2 fun i => ?_)
    refine (hA i).trans (add_le_add le_rfl (WithTop.coe_le_coe.2 ?_))
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg i)
  have hsupp : ∀ e ∈ a.support, e < g := by
    intro e he
    by_contra hge
    rw [not_lt] at hge
    have h := ha e he (e + 1) (by linarith)
    rw [hconst e hge, hconst (e + 1) (by linarith)] at h
    exact lt_irrefl _ h
  set b := a + HahnSeries.single g z with hb
  have hba : b - a = HahnSeries.single g z := by rw [hb]; abel
  have hvba : (b - a).orderTop = (g : WithTop ℝ) := by rw [hba, HahnSeries.orderTop_single hz]
  have hext : Extends a b := fun e he => by
    rw [hvba]
    exact WithTop.coe_lt_coe.2 (hsupp e he)
  have hag : a.coeff g = 0 := by
    by_contra h
    exact lt_irrefl g (hsupp g h)
  have hbg : g ∈ b.support := by
    rw [HahnSeries.mem_support, hb, HahnSeries.coeff_add, hag, zero_add,
      HahnSeries.coeff_single_same]
    exact hz
  have hgood : IsGood P b := by
    intro e he e' hee'
    have hsub := HahnSeries.support_add_subset a (HahnSeries.single g z) he
    rcases hsub with hea | heg
    · exact tropVal_lt_of_extends ha hext hea hee'
    · have heg' : e = g := by
        by_contra h
        exact heg (by rw [HahnSeries.coeff_single_of_ne h])
      subst heg'
      rw [tropVal_eq_of_le P (le_of_eq hvba.symm), hconst e le_rfl]
      have hQ0top : (Q.coeff 0).orderTop ≠ ⊤ := by
        rw [Ne, HahnSeries.orderTop_eq_top]
        rw [hQ0]
        exact hne
      rw [tropVal, gaussVal, Finset.lt_inf_iff (lt_top_iff_ne_top.2 hQ0top)]
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · have hb0 : (taylor b P).coeff 0 = Q.eval (HahnSeries.single e z) := by
          rw [taylor_coeff_zero, hQ, taylor_eval, hb, add_comm]
        rw [hb0]
        simpa using hlt
      · have hne' : (taylor b P).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
        have h1 : tropVal P b e ≤ ((taylor b P).coeff i).orderTop + ((i * e : ℝ) : WithTop ℝ) :=
          gaussVal_le e _ i
        rw [tropVal_eq_of_le P (le_of_eq hvba.symm), hconst e le_rfl] at h1
        refine lt_of_le_of_lt h1 ?_
        refine WithTop.add_lt_add_left ?_ (WithTop.coe_lt_coe.2 ?_)
        · rw [Ne, HahnSeries.orderTop_eq_top]
          exact hne'
        · exact mul_lt_mul_of_pos_left hee' (by exact_mod_cast hi1)
  have hback := hmax b hgood hext g hbg
  rw [← neg_sub, HahnSeries.orderTop_neg, hvba] at hback
  exact lt_irrefl _ hback

/-- **Each nonconstant polynomial has a root.** Let `K` be algebraically closed. Each `P ∈ H[X]` with `deg P ≥ 1` has a root in `H = HahnSeries ℝ K`. -/
theorem exists_isGood_root [IsAlgClosed K] (P : (HahnSeries ℝ K)[X]) (hP : 1 ≤ P.natDegree) :
    ∃ a, IsGood P a ∧ P.eval a = 0 := by
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := GoodExtends P)
    (fun c hc => exists_ub_of_isChain hc) (fun hab hbc => extends_trans hab hbc)
  refine ⟨m.1, m.2, eval_eq_zero_of_maximal hP m.2 fun b hb hext => ?_⟩
  exact hm ⟨b, hb⟩ hext

/-- **Lemma 9.9.1, part 1** (Volume 9 of the handbook; [Kap42], MacLane). For an algebraically closed field `K` of any characteristic, the Hahn field `HahnSeries ℝ K` is algebraically closed. -/
theorem isAlgClosed_hahnSeries (K : Type*) [Field K] [IsAlgClosed K] :
    IsAlgClosed (HahnSeries ℝ K) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hirr => ?_
  obtain ⟨a, -, ha⟩ := exists_isGood_root p (Irreducible.natDegree_pos hirr)
  exact ⟨a, ha⟩

/-- The instance form of `isAlgClosed_hahnSeries`. -/
instance instIsAlgClosedHahnSeries (K : Type*) [Field K] [IsAlgClosed K] :
    IsAlgClosed (HahnSeries ℝ K) :=
  isAlgClosed_hahnSeries K

end T5HahnAlgClosed

end Singularity
