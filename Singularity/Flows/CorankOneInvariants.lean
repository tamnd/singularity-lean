/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOne

/-!
# The invariants of the corank one point

This file proves the part of Example 19.2.8 of Volume 10 on the value group and the residue field of the corank one point of `Singularity.Flows.CorankOne`: `Γ_v = G` and `κ_v ⊆ k`.

Let `κ` be a field, `k` a subfield, `Ω = κ((x^ℝ))`, `ℓ_0 < ℓ_1 < ⋯` primes, `q_m = 1 - 1/ℓ_m` and `y = ∑_m x^{q_m}`. The field `K = k(x)(y)` embeds in `Ω`, and `v` is the valuation `-log|·|` restricted to `K`. Let
`G = ∑_m (1/ℓ_m)ℤ ⊆ ℝ`
(`Singularity.CorankOne.valueGroup`). The book argues that `K` lies in the Hahn field `k((x^G))`, whose value group is `G` and whose residue field is `k`. Here the series of `Ω` with exponents in `G` and coefficients in `k` form a subring `T` (`Singularity.CorankOne.hahnSubring`). It contains `k`, `x` and `y`, so its fraction field contains the image of `K`. A quotient `a/b` of nonzero elements of `T` has order `ord a - ord b ∈ G` and leading coefficient `lc a / lc b ∈ k`.

For `G ⊆ Γ_v`, with `κ` algebraically closed and `ℓ_m ≠ 0` in `k`, we show `q_N ∈ Γ_v` by induction on `N`; then `1/ℓ_N = v(x) - q_N ∈ Γ_v`. Let `P` be the minimal polynomial of the partial sum `c_N` over `k(x)`. In `Ω` it splits, and `P(y) = lc(P) (y - c_N) ∏_α (y - α)` over its other roots `α`. Here `v(y - c_N) = q_N`, and each `v(y - α)` is some `q_m` with `m < N` (`Singularity.CorankOne.exists_sharp_witness`), in `Γ_v` by induction. Since `v(P(y))` and `v(lc(P))` lie in `Γ_v`, so does `q_N`.

## Main definitions

* `Singularity.CorankOne.valueGroup`: the group `G = ∑_m (1/ℓ_m)ℤ`.
* `Singularity.CorankOne.hahnSubring`: the subring of series with exponents in a subgroup `G` and coefficients in `k`.
* `Singularity.CorankOne.values`: the value group `Γ_v`, as the group of orders of the nonzero elements of `K`.

## Main results

* `Singularity.CorankOne.map_mem_of_ratFunc`: a ring map out of `F(X)` lands in a subfield if the images of `F` and `X` do.
* `Singularity.CorankOne.order_mem_of_mem_closure`: an element of the fraction field of `T` has order in `G` and leading coefficient in `k`.
* `Singularity.CorankOne.order_ev_mem`: Example 19.2.8, `Γ_v ⊆ G`.
* `Singularity.CorankOne.leadingCoeff_ev_mem`: Example 19.2.8, the leading coefficient of every nonzero element of `K` lies in `k`, so `κ_v ⊆ k`.
* `Singularity.CorankOne.prod_ne_zero_and_order_mem`: a finite product of nonzero series with orders in a subgroup `H` has order in `H`.
* `Singularity.CorankOne.expo_mem_values`: Example 19.2.8, `q_N ∈ Γ_v`.
* `Singularity.CorankOne.values_eq`: Example 19.2.8, `Γ_v = G`.
-/

open Polynomial HahnSeries

namespace Singularity

namespace CorankOne

/-- A ring map `g` out of `F(X)` lands in a subfield `S` if `g` maps `F` and `X` into `S`. -/
theorem map_mem_of_ratFunc {F L : Type*} [Field F] [Field L] (g : RatFunc F →+* L)
    {S : Subfield L} (hC : ∀ a, g (algebraMap F (RatFunc F) a) ∈ S) (hX : g RatFunc.X ∈ S)
    (f : RatFunc F) : g f ∈ S := by
  have h : IntermediateField.adjoin F {RatFunc.X} ≤ (S.comap g).toIntermediateField hC :=
    IntermediateField.adjoin_simple_le_iff.2 hX
  rw [RatFunc.adjoin_X] at h
  exact h IntermediateField.mem_top

section Subring

variable (κ : Type*) [Field κ] (k : Type*) [Field k] [Algebra k κ]

/-- The series of `Ω = κ((x^ℝ))` with exponents in `G` and coefficients in `k`, a subring. -/
def hahnSubring (G : AddSubgroup ℝ) : Subring (HahnSeries ℝ κ) where
  carrier := {f | f.support ⊆ G ∧ ∀ r, f.coeff r ∈ (algebraMap k κ).fieldRange}
  mul_mem' {a b} ha hb := ⟨fun r hr => by
      obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_add.1 (HahnSeries.support_mul_subset hr)
      exact G.add_mem (ha.1 hs) (hb.1 ht),
    fun r => by
      rw [HahnSeries.coeff_mul]
      exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (ha.2 _) (hb.2 _)⟩
  one_mem' := ⟨fun r hr => by
      rw [HahnSeries.support_one, Set.mem_singleton_iff] at hr
      rw [hr]
      exact G.zero_mem,
    fun r => by
      rw [HahnSeries.coeff_one]
      split_ifs
      exacts [Subfield.one_mem _, Subfield.zero_mem _]⟩
  add_mem' {a b} ha hb := ⟨fun r hr => (HahnSeries.support_add_subset a b hr).elim
      (fun h => ha.1 h) fun h => hb.1 h,
    fun r => by
      rw [HahnSeries.coeff_add]
      exact Subfield.add_mem _ (ha.2 r) (hb.2 r)⟩
  zero_mem' := ⟨by simp, fun r => by simp⟩
  neg_mem' {a} ha := ⟨by rw [HahnSeries.support_neg]; exact ha.1,
    fun r => by
      rw [HahnSeries.coeff_neg]
      exact Subfield.neg_mem _ (ha.2 r)⟩

variable {κ k}

theorem single_mem_hahnSubring {G : AddSubgroup ℝ} {r : ℝ} (hr : r ∈ G) (a : k) :
    single r (algebraMap k κ a) ∈ hahnSubring κ k G := by
  refine ⟨fun s hs => ?_, fun s => ?_⟩
  · rw [Set.mem_singleton_iff.1 (HahnSeries.support_single_subset hs)]
    exact hr
  · rw [HahnSeries.coeff_single]
    split_ifs
    exacts [⟨a, rfl⟩, Subfield.zero_mem _]

/-- An element of the fraction field of `T = hahnSubring κ k G` has order in `G` and leading coefficient in `k`. -/
theorem order_mem_of_mem_closure {G : AddSubgroup ℝ} {z : HahnSeries ℝ κ}
    (hz : z ∈ Subfield.closure (hahnSubring κ k G : Set (HahnSeries ℝ κ))) (hz0 : z ≠ 0) :
    z.order ∈ G ∧ z.leadingCoeff ∈ (algebraMap k κ).fieldRange := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hz
  rw [Subring.closure_eq] at ha hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hz0 (div_zero a)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hz0 (zero_div b)
  have hab : a = a / b * b := (div_mul_cancel₀ a hb0).symm
  have hlc : (a / b).leadingCoeff * b.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.2 hz0) (leadingCoeff_ne_zero.2 hb0)
  have hord : ∀ {c : HahnSeries ℝ κ}, c ∈ hahnSubring κ k G → c ≠ 0 → c.order ∈ G :=
    fun hc hc0 => hc.1 fun h => hc0 (coeff_order_eq_zero.1 h)
  refine ⟨?_, ?_⟩
  · have h := order_mul_of_ne_zero hlc
    rw [← hab] at h
    rw [eq_sub_of_add_eq h.symm]
    exact G.sub_mem (hord ha ha0) (hord hb hb0)
  · have h := leadingCoeff_mul (a / b) b
    rw [← hab] at h
    rw [eq_div_of_mul_eq (leadingCoeff_ne_zero.2 hb0) h.symm, leadingCoeff_eq, leadingCoeff_eq]
    exact Subfield.div_mem _ (ha.2 _) (hb.2 _)

end Subring

section Point

variable {κ : Type*} [Field κ] {k : Type*} [Field k] [Algebra k κ]

open scoped RatFunc in
/-- The image of a constant `a ∈ k ⊆ k(x)` is the constant series `a`. -/
theorem embed_algebraMap (a : k) :
    embed κ (algebraMap k (RatFunc k) a) = single 0 (algebraMap k κ a) := by
  have h : ∀ hφ, RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k κ)) hφ
      (RatFunc.C a : RatFunc k) = RatFunc.C (algebraMap k κ a) := fun hφ => by
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply, RatFunc.num_C, RatFunc.denom_C]
    simp
  rw [RatFunc.algebraMap_eq_C]
  simp only [embed, RingHom.comp_apply]
  erw [h]
  rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply κ[X] (RatFunc κ) (LaurentSeries κ)]
  simp [embDomain_single]

variable (ℓ : ℕ → ℕ)

/-- The group `G = ∑_m (1/ℓ_m)ℤ` of Example 19.2.8. -/
def valueGroup : AddSubgroup ℝ :=
  AddSubgroup.closure (Set.range fun m => ((ℓ m : ℝ))⁻¹)

variable {ℓ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)
include hprime

theorem one_mem_valueGroup : (1 : ℝ) ∈ valueGroup ℓ := by
  have h := AddSubgroup.nsmul_mem (valueGroup ℓ) (AddSubgroup.subset_closure ⟨0, rfl⟩) (ℓ 0)
  rwa [nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hprime 0).ne_zero)] at h

theorem expo_mem_valueGroup (m : ℕ) : expo ℓ m ∈ valueGroup ℓ :=
  (valueGroup ℓ).sub_mem (one_mem_valueGroup hprime) (AddSubgroup.subset_closure ⟨m, rfl⟩)

include hℓ

/-- The point `y = ∑_m x^{q_m}` has exponents in `G` and coefficients in `k`. -/
theorem tail_mem_hahnSubring :
    tail κ (expo_strictMono hℓ hprime) 0 ∈ hahnSubring κ k (valueGroup ℓ) := by
  classical
  refine ⟨fun r hr => ?_, fun r => ?_⟩
  · obtain ⟨m, -, rfl⟩ := Set.support_indicator_subset hr
    exact expo_mem_valueGroup hprime m
  · rw [coeff_tail, Set.indicator_apply]
    split_ifs
    exacts [Subfield.one_mem _, Subfield.zero_mem _]

/-- The image of `K = k(x)(y)` in `Ω` lies in the fraction field of `T`. -/
theorem ev_mem_closure (g : RatFunc (RatFunc k)) :
    RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) g ∈
      Subfield.closure (hahnSubring κ k (valueGroup ℓ) : Set (HahnSeries ℝ κ)) := by
  refine map_mem_of_ratFunc _ (fun a => ?_) ?_ g
  · rw [RatFuncTranslation.ev_algebraMap_self]
    refine map_mem_of_ratFunc _ (fun b => Subfield.subset_closure ?_) ?_ a
    · rw [embed_algebraMap]
      exact single_mem_hahnSubring (valueGroup ℓ).zero_mem b
    · rw [embed_X]
      exact Subfield.subset_closure (by
        simpa using single_mem_hahnSubring (κ := κ) (k := k) (one_mem_valueGroup hprime) 1)
  · rw [← RatFunc.algebraMap_X, RatFuncTranslation.ev_algebraMap, eval₂_X]
    exact Subfield.subset_closure (tail_mem_hahnSubring hℓ hprime)

/-- Example 19.2.8, `Γ_v ⊆ G`: a nonzero `g ∈ K = k(x)(y)` has `v(g) ∈ G = ∑_m (1/ℓ_m)ℤ`. -/
theorem order_ev_mem {g : RatFunc (RatFunc k)} (hg : g ≠ 0) :
    (RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) g).order ∈ valueGroup ℓ :=
  (order_mem_of_mem_closure (ev_mem_closure hℓ hprime g) ((_root_.map_ne_zero _).2 hg)).1

/-- Example 19.2.8, `κ_v ⊆ k`: the leading coefficient of a nonzero `g ∈ K = k(x)(y)` lies in `k`. -/
theorem leadingCoeff_ev_mem {g : RatFunc (RatFunc k)} (hg : g ≠ 0) :
    (RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) g).leadingCoeff ∈ (algebraMap k κ).fieldRange :=
  (order_mem_of_mem_closure (ev_mem_closure hℓ hprime g) ((_root_.map_ne_zero _).2 hg)).2

end Point

section Values

variable {κ : Type*} [Field κ]

theorem order_mul_eq_add {a b : HahnSeries ℝ κ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).order = a.order + b.order :=
  order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 ha) (leadingCoeff_ne_zero.2 hb))

/-- A finite product of nonzero series with orders in a subgroup `H` is nonzero, with order in `H`. -/
theorem prod_ne_zero_and_order_mem {H : AddSubgroup ℝ} {s : Multiset (HahnSeries ℝ κ)}
    (hs : ∀ z ∈ s, z ≠ 0 ∧ z.order ∈ H) : s.prod ≠ 0 ∧ s.prod.order ∈ H := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, order_one]
    exact ⟨one_ne_zero, H.zero_mem⟩
  | cons a s ih =>
    obtain ⟨ha0, ha⟩ := hs a (Multiset.mem_cons_self a s)
    obtain ⟨hs0, hs'⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.prod_cons, order_mul_eq_add ha0 hs0]
    exact ⟨mul_ne_zero ha0 hs0, H.add_mem ha hs'⟩

variable {k : Type*} [Field k] [Algebra k κ] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ)
  (hprime : ∀ m, (ℓ m).Prime)

variable (κ k) in
/-- The value group `Γ_v` of the corank one point, as the group of orders `v(g)` of the nonzero `g ∈ K = k(x)(y)`. -/
def values : AddSubgroup ℝ where
  carrier := {r | ∃ g ≠ 0, (RatFuncTranslation.ev (embed (k := k) κ)
    (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP) g).order = r}
  zero_mem' := ⟨1, one_ne_zero, by rw [map_one, order_one]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, mul_ne_zero hg hh, by
      rw [map_mul, order_mul_eq_add ((_root_.map_ne_zero _).2 hg) ((_root_.map_ne_zero _).2 hh)]⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
    have h0 := (_root_.map_ne_zero (RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) fun _ hP => eval₂_ne_zero hℓ hprime hP)).2 hg
    have h := order_mul_eq_add (inv_ne_zero h0) h0
    rw [inv_mul_cancel₀ h0, order_one] at h
    rw [map_inv₀]
    linarith

variable [IsAlgClosed κ] (hchar : ∀ m, (ℓ m : k) ≠ 0)
include hchar

/-- Example 19.2.8, the induction step of `G ⊆ Γ_v`: `q_N ∈ Γ_v`. Let `P` be the minimal polynomial of `c_N` over `k(x)`. Then `P(y) = lc(P) (y - c_N) ∏_α (y - α)` over the other roots `α`, with `v(y - c_N) = q_N` and each `v(y - α)` some `q_m` with `m < N`, which lies in `Γ_v` by induction. -/
theorem expo_mem_values (N : ℕ) : expo ℓ N ∈ values κ k hℓ hprime := by
  classical
  refine Nat.strong_induction_on N fun N ih => ?_
  set hq := expo_strictMono hℓ hprime
  set e := RatFuncTranslation.ev (embed (k := k) κ) (tail κ hq 0) fun _ hP =>
    eval₂_ne_zero hℓ hprime hP
  obtain ⟨P, hP, hc, hfar⟩ := exists_sharp_witness (κ := κ) hℓ hprime hchar N
  have hroots : (P.map (embed κ)).roots =
      partialSum κ (expo ℓ) N ::ₘ (P.map (embed κ)).roots.erase (partialSum κ (expo ℓ) N) :=
    (Multiset.cons_erase hc).symm
  have hPy : e (algebraMap (RatFunc k)[X] _ P) = embed κ P.leadingCoeff * (tail κ hq N *
      (Multiset.map (fun α => tail κ hq 0 - α)
        ((P.map (embed κ)).roots.erase (partialSum κ (expo ℓ) N))).prod) := by
    rw [RatFuncTranslation.ev_algebraMap, ← eval_map]
    conv_lhs => rw [(IsAlgClosed.splits (P.map (embed κ))).eq_prod_roots, hroots]
    simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_map, Function.comp_def, eval_sub, eval_X,
      Polynomial.leadingCoeff_map, tail_zero_sub_partialSum]
  have hA0 : embed κ P.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP)
  have hA : (embed κ P.leadingCoeff).order ∈ values κ k hℓ hprime :=
    ⟨algebraMap (RatFunc k) _ P.leadingCoeff,
      (_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hP),
      by rw [RatFuncTranslation.ev_algebraMap_self]⟩
  obtain ⟨hC0, hC⟩ := prod_ne_zero_and_order_mem (H := values κ k hℓ hprime)
    (s := ((P.map (embed κ)).roots.erase (partialSum κ (expo ℓ) N)).map
      fun α => tail κ hq 0 - α) fun z hz => by
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨m, hm, hme⟩ := hfar α hα
    have hz0 : tail κ hq 0 - α ≠ 0 := fun h => by
      rw [h, orderTop_zero] at hme
      exact WithTop.top_ne_coe hme
    rw [← order_eq_orderTop_of_ne_zero hz0, WithTop.coe_inj] at hme
    exact ⟨hz0, hme ▸ ih m hm⟩
  have hB0 := tail_ne_zero (κ := κ) hq N
  have hPv : (e (algebraMap (RatFunc k)[X] _ P)).order ∈ values κ k hℓ hprime :=
    ⟨_, RatFunc.algebraMap_ne_zero hP, rfl⟩
  rw [hPy, order_mul_eq_add hA0 (mul_ne_zero hB0 hC0), order_mul_eq_add hB0 hC0, order_tail] at hPv
  have := (values κ k hℓ hprime).sub_mem ((values κ k hℓ hprime).sub_mem hPv hA) hC
  rwa [add_sub_cancel_left, add_sub_cancel_right] at this

/-- Example 19.2.8, `Γ_v = G`: the value group of the corank one point is `G = ∑_m (1/ℓ_m)ℤ`. The inclusion `G ⊆ Γ_v` follows from `v(x) = 1` and `q_m ∈ Γ_v`, since `1/ℓ_m = 1 - q_m`. -/
theorem values_eq : values κ k hℓ hprime = valueGroup ℓ := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨g, hg, rfl⟩
    exact order_ev_mem hℓ hprime hg
  · rintro _ ⟨m, rfl⟩
    have h1 : (1 : ℝ) ∈ values κ k hℓ hprime := ⟨algebraMap (RatFunc k) _ RatFunc.X,
      (_root_.map_ne_zero _).2 RatFunc.X_ne_zero, by
        rw [RatFuncTranslation.ev_algebraMap_self, embed_X, order_single one_ne_zero]⟩
    have h := (values κ k hℓ hprime).sub_mem h1 (expo_mem_values hℓ hprime hchar m)
    rwa [expo, sub_sub_cancel] at h

end Values

end CorankOne

end Singularity
