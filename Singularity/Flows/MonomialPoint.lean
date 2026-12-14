/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Real.Irrational
import Singularity.Flows.ArcPoint
import Singularity.Flows.CorankOneInvariants
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.PBasis.Degree

/-!
# The monomial valuation of E4 is thick

This file proves Example 18.4.7 of Volume 10. Let `k` be a perfect field of characteristic `p` and `v` the monomial valuation of `K = k(x, y)` with `v(x) = 1` and `v(y) = √2`, so `|x| = e^{-1}` and `|y| = e^{-√2}`. Then `v` is thick.

As in `Singularity/Flows/ArcPoint.lean`, `K` is `RatFunc (RatFunc k)` and the series live in the Hahn field `Ω = k((x^ℝ))` with `|f| = e^{-ord f}`. The field `k(x)` embeds through Laurent series (`Singularity.CorankOne.embed`), and `y` goes to `x^{√2}` (`Singularity.MonomialPoint.sqrtPoint`). The valuation of `K` is `|g| = |g(x, x^{√2})|` (`Singularity.MonomialPoint.monoValuation`).

## The proof

The element `x^{√2}` is transcendental over `k(x)`: after clearing denominators, the coefficient of `x^{j + i√2}` in `Q(x^{√2}) = ∑_i Q_i(x) x^{i√2}` is the coefficient of `x^j` in `Q_i`, because `√2` is irrational (`Singularity.MonomialPoint.eval₂_ne_zero`). The orders of the nonzero elements of `K` lie in `ℤ + ℤ√2`, since the image of `K` lies in the fraction field of the ring of series with exponents in `ℤ + ℤ√2`, which contains the constants, `x` and `x^{√2}` (`Singularity.MonomialPoint.exists_order_eq`, through `Singularity.CorankOne.order_mem_of_mem_closure`).

By Proposition 3.2.5 (`Singularity.isPBasis_empty_iff`) and Theorem 3.2.4(a) for `F(Y)` (`Singularity.RatFuncTranslation.isPBasis_image_union_X`), `{x, y}` is a `p`-basis of `K`. Write `g = ∑_I g_I^p x^{I_1} y^{I_2}` with `0 ≤ I_1, I_2 < p`. A nonzero term has order `p v(g_I) + I_1 + I_2√2 ∈ (I_1 + pℤ) + (I_2 + pℤ)√2`, so two terms with `I ≠ J` have different orders (`Singularity.MonomialPoint.eq_of_order_eq`). The term of least order dominates, `|g| = max_I |g_I^p x^{I_1} y^{I_2}|`, and form (i) of Proposition 17.6.2(a) holds with `C = 1` (`Singularity.Monomialization.exists_repr_le_iff`). So every additive derivation of `K` is bounded (`Singularity.Monomialization.isAbsolutelyThick_tfae`).

## Main definitions

* `Singularity.MonomialPoint.sqrtPoint`: the series `x^{√2}`.
* `Singularity.MonomialPoint.monoEv`: the embedding `g ↦ g(x, x^{√2})` of `K` in `Ω`.
* `Singularity.MonomialPoint.monoValuation`: the monomial valuation `|g| = |g(x, x^{√2})|` of `K`.

## Main results

* `Singularity.MonomialPoint.eval₂_ne_zero`: `x^{√2}` is transcendental over `k(x)`.
* `Singularity.MonomialPoint.monoValuation_x` and `Singularity.MonomialPoint.monoValuation_y`: `|x| = e^{-1}` and `|y| = e^{-√2}`.
* `Singularity.MonomialPoint.exists_order_eq`: the value group lies in `ℤ + ℤ√2`.
* `Singularity.MonomialPoint.le_monoValuation_sum`: Example 18.4.7, the term of least order dominates, `max_I |g_I^p x^{I_1} y^{I_2}| ≤ |g|`.
* `Singularity.MonomialPoint.isAbsolutelyThick`: Example 18.4.7, `v` is thick.
-/

open Polynomial HahnSeries NNReal Singularity.Algebra

namespace Singularity

namespace MonomialPoint

open CorankOne Charts ArcPoint RatFuncTranslation Monomialization

section Embedding

variable (k : Type*) [Field k]

/-- The point `x^{√2}` of `Ω = k((x^ℝ))`. -/
noncomputable def sqrtPoint : HahnSeries ℝ k :=
  single √2 1

variable {k}

/-- The image of a polynomial in `x` has no exponents outside `ℕ`. -/
theorem coeff_polyEmbed_eq_zero (P : k[X]) {r : ℝ} (hr : ∀ n : ℕ, r ≠ n) :
    (polyEmbed k P).coeff r = 0 := by
  rw [polyEmbed_eq_sum, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i _ => HahnSeries.coeff_single_of_ne (hr i)

variable (k) in
/-- Example 18.4.7: `x^{√2}` is transcendental over `k(x)`. -/
theorem eval₂_ne_zero (P : (RatFunc k)[X]) (hP : P ≠ 0) :
    eval₂ (embed (k := k) k) (sqrtPoint k) P ≠ 0 := by
  intro h0
  obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors k[X]) P
  have hQ : Q ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.1 hP
  have hQs : eval₂ (polyEmbed k) (sqrtPoint k) Q = 0 := by
    have h := congrArg (eval₂ (embed (k := k) k) (sqrtPoint k)) hb
    rw [eval₂_map, ← algebraMap_smul (RatFunc k) b P, eval₂_smul, h0, mul_zero] at h
    exact h
  set i₀ := Q.natDegree
  have hi₀ : Q.coeff i₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ
  set j₀ := (Q.coeff i₀).natDegree
  have hj₀ : (Q.coeff i₀).coeff j₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hi₀
  have hc := congrArg (fun f : HahnSeries ℝ k => f.coeff ((j₀ : ℝ) + i₀ * √2)) hQs
  simp only [eval₂_eq_sum_range, HahnSeries.coeff_sum, HahnSeries.coeff_zero, sqrtPoint,
    single_pow, one_pow, coeff_mul_single, mul_one, nsmul_eq_mul] at hc
  rw [Finset.sum_eq_single i₀ (fun i _ hi => coeff_polyEmbed_eq_zero _ fun n hn => ?_)
    (fun h => absurd (Finset.self_mem_range_succ _) h), add_sub_cancel_right,
    coeff_polyEmbed] at hc
  · exact hj₀ hc
  · have hirr := irrational_sqrt_two.intCast_mul (m := (i₀ : ℤ) - i) (by omega)
    exact hirr.ne_int ((n : ℤ) - j₀) (by push_cast; linear_combination hn)

variable (k) in
/-- The embedding `g ↦ g(x, x^{√2})` of `K = k(x)(y)` in `Ω`. -/
noncomputable def monoEv : RatFunc (RatFunc k) →+* HahnSeries ℝ k :=
  ev (embed (k := k) k) (sqrtPoint k) (MonomialPoint.eval₂_ne_zero k)

variable (k) in
/-- The monomial valuation `|g| = |g(x, x^{√2})|` of `K = k(x, y)`, with `v(x) = 1` and `v(y) = √2`. -/
noncomputable def monoValuation : Valuation (RatFunc (RatFunc k)) ℝ≥0 :=
  absVal.comap (monoEv k)

variable (k) in
/-- The element `x` of `K = k(x)(y)`. -/
noncomputable def xK : RatFunc (RatFunc k) :=
  algebraMap (RatFunc k) (RatFunc (RatFunc k)) RatFunc.X

variable (k) in
/-- The element `y` of `K = k(x)(y)`. -/
noncomputable def yK : RatFunc (RatFunc k) :=
  RatFunc.X

theorem monoEv_x : monoEv k (xK k) = single 1 1 := by
  rw [monoEv, xK, ev_algebraMap_self, embed_X]

theorem monoEv_y : monoEv k (yK k) = single √2 1 := by
  rw [monoEv, yK, ← RatFunc.algebraMap_X, ev_algebraMap, eval₂_X]
  rfl

/-- Example 18.4.7: `|x| = e^{-1}`. -/
theorem monoValuation_x : monoValuation k (xK k) = (Real.exp (-1)).toNNReal := by
  rw [monoValuation, Valuation.comap_apply, monoEv_x,
    absVal_of_ne_zero (single_ne_zero one_ne_zero), order_single one_ne_zero]

/-- Example 18.4.7: `|y| = e^{-√2}`. -/
theorem monoValuation_y : monoValuation k (yK k) = (Real.exp (-√2)).toNNReal := by
  rw [monoValuation, Valuation.comap_apply, monoEv_y,
    absVal_of_ne_zero (single_ne_zero one_ne_zero), order_single one_ne_zero]

theorem xK_ne_zero : xK k ≠ 0 := fun h => by
  have h' := monoEv_x (k := k)
  rw [h, map_zero] at h'
  exact single_ne_zero one_ne_zero h'.symm

theorem yK_ne_zero : yK k ≠ 0 := fun h => by
  have h' := monoEv_y (k := k)
  rw [h, map_zero] at h'
  exact single_ne_zero one_ne_zero h'.symm

theorem xK_ne_yK : xK k ≠ yK k := fun h => by
  have h' := congrArg (fun g => (monoEv k g).order) h
  simp only [monoEv_x, monoEv_y, order_single one_ne_zero] at h'
  exact irrational_sqrt_two.ne_one h'.symm

end Embedding

section Order

variable {k : Type*} [Field k]

/-- The image of `K` lies in the fraction field of the series with exponents in `ℤ + ℤ√2`. -/
theorem monoEv_mem_closure (g : RatFunc (RatFunc k)) :
    monoEv k g ∈ Subfield.closure
      (hahnSubring k k (AddSubgroup.closure {1, √2}) : Set (HahnSeries ℝ k)) := by
  refine map_mem_of_ratFunc _ (fun a => ?_) ?_ g
  · rw [monoEv, ev_algebraMap_self]
    refine map_mem_of_ratFunc _ (fun b => Subfield.subset_closure ?_) ?_ a
    · rw [embed_algebraMap]
      exact single_mem_hahnSubring (AddSubgroup.zero_mem _) b
    · rw [embed_X]
      exact Subfield.subset_closure (by
        simpa using single_mem_hahnSubring (κ := k) (k := k)
          (AddSubgroup.subset_closure (Set.mem_insert (1 : ℝ) {√2})) 1)
  · rw [show (RatFunc.X : RatFunc (RatFunc k)) = yK k from rfl, monoEv_y]
    exact Subfield.subset_closure (single_mem_hahnSubring (κ := k) (k := k)
      (AddSubgroup.subset_closure (Set.mem_insert_of_mem (1 : ℝ) (Set.mem_singleton √2))) 1)

theorem order_pow_of_ne {f : HahnSeries ℝ k} (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).order = n * f.order := by
  induction n with
  | zero => rw [pow_zero, HahnSeries.order_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, order_mul_eq_add (pow_ne_zero n hf) hf, ih]
    push_cast
    ring

theorem monoEv_ne_zero {g : RatFunc (RatFunc k)} (hg : g ≠ 0) : monoEv k g ≠ 0 :=
  (_root_.map_ne_zero (monoEv k)).2 hg

/-- Example 18.4.7: the orders of the nonzero elements of `K` lie in `ℤ + ℤ√2`. -/
theorem exists_order_eq {g : RatFunc (RatFunc k)} (hg : g ≠ 0) :
    ∃ m n : ℤ, (monoEv k g).order = m + n * √2 := by
  obtain ⟨m, n, h⟩ := AddSubgroup.mem_closure_pair.1
    (order_mem_of_mem_closure (monoEv_mem_closure g) (monoEv_ne_zero hg)).1
  exact ⟨m, n, by rw [← h, zsmul_eq_mul, zsmul_eq_mul, mul_one]⟩

/-- The order of `c^p x^a y^b` for `c ≠ 0`. -/
theorem order_monoEv_term {c : RatFunc (RatFunc k)} (hc : c ≠ 0) (p a b : ℕ) :
    (monoEv k (c ^ p * (xK k ^ a * yK k ^ b))).order =
      p * (monoEv k c).order + a + b * √2 := by
  have h1 : (single (1 : ℝ) (1 : k)) ≠ 0 := single_ne_zero one_ne_zero
  have h2 : (single √2 (1 : k)) ≠ 0 := single_ne_zero one_ne_zero
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, monoEv_x, monoEv_y,
    order_mul_eq_add (pow_ne_zero _ (monoEv_ne_zero hc)) (mul_ne_zero (pow_ne_zero _ h1)
      (pow_ne_zero _ h2)), order_mul_eq_add (pow_ne_zero _ h1) (pow_ne_zero _ h2),
    order_pow_of_ne (monoEv_ne_zero hc), order_pow_of_ne h1, order_pow_of_ne h2,
    order_single one_ne_zero, order_single one_ne_zero]
  ring

/-- Example 18.4.7, the distinct orders argument: if `p u + a + b√2 = p u' + a' + b'√2` with `u, u' ∈ ℤ + ℤ√2` and `0 ≤ a, b, a', b' < p`, then `a = a'` and `b = b'`, since `1` and `√2` are linearly independent over `ℚ`. -/
theorem eq_of_order_eq {p : ℕ} {m n m' n' : ℤ} {a b a' b' : ℕ} (ha : a < p) (hb : b < p)
    (ha' : a' < p) (hb' : b' < p)
    (h : p * (m + n * √2) + a + b * √2 = p * (m' + n' * √2) + a' + b' * √2) :
    a = a' ∧ b = b' := by
  have hMN : ((p : ℝ) * m + a - p * m' - a') + ((p : ℝ) * n + b - p * n' - b') * √2 = 0 := by
    linear_combination h
  have hN : (p : ℤ) * n + b - p * n' - b' = 0 := by
    by_contra hN
    apply (irrational_sqrt_two.intCast_mul hN).ne_int (-((p : ℤ) * m + a - p * m' - a'))
    push_cast
    linear_combination hMN
  have hM : (p : ℤ) * m + a - p * m' - a' = 0 := by
    have hN' : (p : ℝ) * n + b - p * n' - b' = 0 := by exact_mod_cast hN
    have hM' : (p : ℝ) * m + a - p * m' - a' = 0 := by linear_combination hMN - √2 * hN'
    exact_mod_cast hM'
  have key : ∀ {s t : ℕ} {u : ℤ}, s < p → t < p → (s : ℤ) - t = p * u → s = t := by
    intro s t u hs ht hu
    have h0 := Int.eq_zero_of_abs_lt_dvd ⟨u, hu⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  exact ⟨key ha ha' (u := m' - m) (by linear_combination hM),
    key hb hb' (u := n' - n) (by linear_combination hN)⟩

end Order

section Thick

variable {k : Type*} [Field k]

open Classical in
/-- The set `B = {x, y}`. -/
noncomputable def basisB : Finset (RatFunc (RatFunc k)) :=
  {xK k, yK k}

theorem mem_basisB {b : RatFunc (RatFunc k)} (hb : b ∈ basisB) : b = xK k ∨ b = yK k := by
  simpa [basisB] using hb

theorem xK_mem_basisB : xK k ∈ basisB := by
  simp [basisB]

theorem yK_mem_basisB : yK k ∈ basisB := by
  simp [basisB]

theorem pMonomial_basisB {p : ℕ} (α : ↥(basisB (k := k)) → Fin p) :
    pMonomial basisB α = xK k ^ (α ⟨xK k, xK_mem_basisB⟩ : ℕ) *
      yK k ^ (α ⟨yK k, yK_mem_basisB⟩ : ℕ) := by
  rw [pMonomial]
  exact Fintype.prod_eq_mul
    (f := fun b : ↥(basisB (k := k)) => (b : RatFunc (RatFunc k)) ^ (α b : ℕ))
    ⟨xK k, xK_mem_basisB⟩ ⟨yK k, yK_mem_basisB⟩
    (fun h => xK_ne_yK (congrArg Subtype.val h)) fun z hz => by
      rcases mem_basisB z.2 with h | h
      · exact absurd (Subtype.ext h) hz.1
      · exact absurd (Subtype.ext h) hz.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Example 18.4.7: distinct `p`-monomials with nonzero coefficients have distinct values. -/
theorem eq_of_monoValuation_eq {α β : ↥(basisB (k := k)) → Fin p}
    {c c' : RatFunc (RatFunc k)} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : monoValuation k (c ^ p * pMonomial basisB α) =
      monoValuation k (c' ^ p * pMonomial basisB β)) : α = β := by
  rw [monoValuation, Valuation.comap_apply, Valuation.comap_apply, absVal_eq_iff,
    pMonomial_basisB, pMonomial_basisB] at h
  have hne : ∀ {d : RatFunc (RatFunc k)} {a b : ℕ}, d ≠ 0 →
      monoEv k (d ^ p * (xK k ^ a * yK k ^ b)) ≠ 0 := fun hd =>
    monoEv_ne_zero (mul_ne_zero (pow_ne_zero _ hd)
      (mul_ne_zero (pow_ne_zero _ xK_ne_zero) (pow_ne_zero _ yK_ne_zero)))
  rw [← order_eq_orderTop_of_ne_zero (hne hc), ← order_eq_orderTop_of_ne_zero (hne hc'),
    WithTop.coe_inj, order_monoEv_term hc, order_monoEv_term hc'] at h
  obtain ⟨m, n, hmn⟩ := exists_order_eq hc
  obtain ⟨m', n', hmn'⟩ := exists_order_eq hc'
  rw [hmn, hmn'] at h
  obtain ⟨h1, h2⟩ := eq_of_order_eq (α _).2 (α _).2 (β _).2 (β _).2 h
  funext z
  rcases mem_basisB z.2 with hz | hz
  · rw [show z = ⟨xK k, xK_mem_basisB⟩ from Subtype.ext hz]
    exact Fin.ext h1
  · rw [show z = ⟨yK k, yK_mem_basisB⟩ from Subtype.ext hz]
    exact Fin.ext h2

/-- Example 18.4.7: the term of least order dominates, `max_I |g_I^p x^{I_1} y^{I_2}| ≤ |∑_I g_I^p x^{I_1} y^{I_2}|`. -/
theorem le_monoValuation_sum [Fintype (↥(basisB (k := k)) → Fin p)]
    (c : (↥(basisB (k := k)) → Fin p) → RatFunc (RatFunc k)) :
    Finset.univ.sup (fun α => monoValuation k (c α ^ p * pMonomial basisB α)) ≤
      monoValuation k (∑ α, c α ^ p * pMonomial basisB α) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_max_image Finset.univ
    (fun α => monoValuation k (c α ^ p * pMonomial basisB α)) Finset.univ_nonempty
  refine (Finset.sup_le fun α _ => hα₀ α (Finset.mem_univ _)).trans ?_
  by_cases h0 : monoValuation k (c α₀ ^ p * pMonomial basisB α₀) = 0
  · rw [h0]
    exact zero_le
  have hc₀ : c α₀ ≠ 0 := fun h => h0 (by rw [h, zero_pow hp0, zero_mul, map_zero])
  refine le_of_eq (Eq.symm ?_)
  refine Valuation.map_sum_eq_of_lt (monoValuation k) (Finset.mem_univ α₀) fun α hα => ?_
  have hne : α ≠ α₀ := by simpa using hα
  refine lt_of_le_of_ne (hα₀ α (Finset.mem_univ _)) fun heq => ?_
  by_cases hc : c α = 0
  · have h' : monoValuation k (c α ^ p * pMonomial basisB α) = 0 := by
      rw [hc, zero_pow hp0, zero_mul, map_zero]
    exact h0 (heq.symm.trans h')
  · exact hne (eq_of_monoValuation_eq hc hc₀ heq)

variable [CharP k p] [PerfectRing k p]

/-- `{x, y}` is a `p`-basis of `K = k(x, y)` over the prime field, for a perfect field `k` (Proposition 3.2.5 and Theorem 3.2.4(a)). -/
theorem isPBasis_basisB : IsPBasis (⊥ : Subfield (RatFunc (RatFunc k))) p (basisB (k := k)) := by
  classical
  have h0 : IsPBasis (⊥ : Subfield k) p (∅ : Finset k) := isPBasis_empty_iff.2 inferInstance
  have h1 := RatFuncTranslation.isPBasis_image_union_X h0
  rw [Finset.image_empty, Finset.empty_union] at h1
  have h2 := RatFuncTranslation.isPBasis_image_union_X h1
  rw [Finset.image_singleton, ← Finset.insert_eq] at h2
  exact h2

variable (p) in
include p in
/-- **Example 18.4.7.** Let `k` be a perfect field of characteristic `p`. The monomial valuation of `K = k(x, y)` with `v(x) = 1` and `v(y) = √2` is thick: every additive derivation of `K` is bounded. -/
theorem isAbsolutelyThick : IsAbsolutelyThick (monoValuation k) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : Algebra (ZMod p) (RatFunc (RatFunc k)) := ZMod.algebra _ p
  have hB : IsPBasis (ZMod p) p (basisB : Finset (RatFunc (RatFunc k))) :=
    (isPBasis_congr ((pSubring_eq_frobenius_range (k := ZMod p)).trans (pSubring_bot p).symm)
      _).2 isPBasis_basisB
  exact ((isAbsolutelyThick_tfae hB _).out 1 3).2 ((exists_repr_le_iff hB _).2
    ⟨1, one_pos, fun c => by rw [one_mul]; exact le_monoValuation_sum c⟩)

end Thick

end MonomialPoint

end Singularity
