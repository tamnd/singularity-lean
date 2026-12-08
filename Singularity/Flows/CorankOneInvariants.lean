/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOne

/-!
# The invariants of the corank one point

This file proves the first half of Example 19.2.8 of Volume 10, the inclusions `Γ_v ⊆ G` and `κ_v ⊆ k` for the corank one point of `Singularity.Flows.CorankOne`.

Let `κ` be a field, `k` a subfield, `Ω = κ((x^ℝ))`, `ℓ_0 < ℓ_1 < ⋯` primes, `q_m = 1 - 1/ℓ_m` and `y = ∑_m x^{q_m}`. The field `K = k(x)(y)` embeds in `Ω`, and `v` is the valuation `-log|·|` restricted to `K`. Let
`G = ∑_m (1/ℓ_m)ℤ ⊆ ℝ`
(`Singularity.CorankOne.valueGroup`). The book argues that `K` lies in the Hahn field `k((x^G))`, whose value group is `G` and whose residue field is `k`. Here the series of `Ω` with exponents in `G` and coefficients in `k` form a subring `T` (`Singularity.CorankOne.hahnSubring`). It contains `k`, `x` and `y`, so its fraction field contains the image of `K`. A quotient `a/b` of nonzero elements of `T` has order `ord a - ord b ∈ G` and leading coefficient `lc a / lc b ∈ k`.

## Main definitions

* `Singularity.CorankOne.valueGroup`: the group `G = ∑_m (1/ℓ_m)ℤ`.
* `Singularity.CorankOne.hahnSubring`: the subring of series with exponents in a subgroup `G` and coefficients in `k`.

## Main results

* `Singularity.CorankOne.map_mem_of_ratFunc`: a ring map out of `F(X)` lands in a subfield if the images of `F` and `X` do.
* `Singularity.CorankOne.order_mem_of_mem_closure`: an element of the fraction field of `T` has order in `G` and leading coefficient in `k`.
* `Singularity.CorankOne.order_ev_mem`: Example 19.2.8, `Γ_v ⊆ G`.
* `Singularity.CorankOne.leadingCoeff_ev_mem`: Example 19.2.8, the leading coefficient of every nonzero element of `K` lies in `k`, so `κ_v ⊆ k`.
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
  · rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, RatFuncTranslation.ev_algebraMap, eval₂_C]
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

end CorankOne

end Singularity
