/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CaseBEveryPrime

/-!
# Target T5: the field `L'_Δ` (Lemma 9.41.1, part 3, and Step 1 of Theorem 9.41.4)

This module is part of Target T5 (issue #678), Part T5-R. It formalizes part 3 of Lemma 9.41.1 of the handbook, which `Singularity.T5CaseBDistances` leaves open, the facts on Hensel's lemma that it uses, and Step 1 of the proof of Theorem 9.41.4. The rest of the proof of Theorem 9.41.4 is in `Singularity.T5CaseBProof`.

We work in `M = HahnSeries ℝ k` with the valuation `ν = HahnSeries.orderTop`.

## Main results

* `isHenselian_top`, `eq_of_hensel` and `isHenselian_henselization`: `M` is henselian, a Hensel root is unique, and the henselization `h(B)` is henselian.
* `mem_of_pow_mem_of_simple_root`: in characteristic `p`, a simple root `b` of a polynomial over `E` with `b^p ∈ E` lies in `E`.
* `isHenselian_of_pow_mem`: if `K ⊆ E`, `K` is henselian and `x^p ∈ K` for every `x ∈ E`, then `E` is henselian.
* `isHenselian_of_frobenius_image`: the image of a henselian field under the Frobenius map is henselian.
* `pow_mem_of_mem_LPD`, `isHenselian_LPD` and `exists_decomp_of_mem_LPD`: **Lemma 9.41.1, part 3.** Every `x ∈ L'_Δ` has `x^p ∈ L_Δ`, the field `L'_Δ` is henselian, and `x = ∑_τ u^{g_τ/p} x_τ` with `x_τ ∈ L_Δ`. The sum is direct by `eq_zero_of_sum_shift_eq_zero` of `Singularity.T5CaseBDistances`.
* `sh_sub_not_mem`: the shifts `g_τ/p` of different classes lie in different cosets of `Δ` (Lemma 9.41.1, part 1).
* `exists_poly_of_pow_mem`: **Step 1 of Theorem 9.41.4.** If `x^p ∈ L_Δ`, then `x = G(Z)` for a polynomial `G` over `L'_Δ` of degree less than `p`.

## What is not proved

* The degree `[L'_Δ : L_Δ] = p^r` of Lemma 9.41.1, part 3, is not in Lean.
* Target T5 is not proved.

## References

* The handbook, Section 9.41 (Lemma 9.41.1) and Section 9.33.
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5CaseBField

open Set Filter Topology HahnSeries Polynomial
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn Singularity.T5RegimeANonempty
  Singularity.T5HenselInClosure Singularity.T5CaseBDistances Singularity.T5CaseBEveryPrime

variable {k : Type*} [Field k]

/-! ### Values of powers -/

section Powers

theorem orderTop_pow_nonneg {x : HahnSeries ℝ k} (hx : 0 ≤ x.orderTop) (n : ℕ) :
    0 ≤ (x ^ n).orderTop := by
  induction n with
  | zero => rw [pow_zero, orderTop_one]
  | succ n ih => rw [pow_succ, orderTop_mul]; exact add_nonneg ih hx

theorem orderTop_pow_pos {x : HahnSeries ℝ k} (hx : 0 < x.orderTop) {n : ℕ} (hn : 0 < n) :
    0 < (x ^ n).orderTop := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_pow hn.ne', orderTop_zero]; exact WithTop.coe_lt_top 0
  rw [orderTop_eq_order hx0] at hx
  rw [orderTop_pow (orderTop_eq_order hx0) n]
  have : (0 : ℝ) < x.order := by exact_mod_cast hx
  exact_mod_cast mul_pos (by exact_mod_cast hn) this

theorem orderTop_pow_eq_zero {x : HahnSeries ℝ k} (hx : x.orderTop = 0) (n : ℕ) :
    (x ^ n).orderTop = 0 := by
  rw [orderTop_pow (c := 0) (by rw [hx]; rfl) n]
  simp

theorem orderTop_nonneg_of_pow {x : HahnSeries ℝ k} {n : ℕ} (hn : 0 < n)
    (h : 0 ≤ (x ^ n).orderTop) : 0 ≤ x.orderTop := by
  by_cases hx0 : x = 0
  · rw [hx0, orderTop_zero]; exact le_top
  rw [orderTop_pow (orderTop_eq_order hx0) n] at h
  rw [orderTop_eq_order hx0]
  have h' : (0 : ℝ) ≤ n * x.order := by exact_mod_cast h
  exact_mod_cast nonneg_of_mul_nonneg_right h' (by exact_mod_cast hn)

theorem orderTop_pos_of_pow {x : HahnSeries ℝ k} {n : ℕ} (hn : 0 < n)
    (h : 0 < (x ^ n).orderTop) : 0 < x.orderTop := by
  by_cases hx0 : x = 0
  · rw [hx0, orderTop_zero]; exact WithTop.coe_lt_top 0
  rw [orderTop_pow (orderTop_eq_order hx0) n] at h
  rw [orderTop_eq_order hx0]
  have h' : (0 : ℝ) < n * x.order := by exact_mod_cast h
  exact_mod_cast pos_of_mul_pos_right h' (by exact_mod_cast hn.le)

theorem orderTop_eq_zero_of_pow {x : HahnSeries ℝ k} {n : ℕ} (hn : 0 < n)
    (h : (x ^ n).orderTop = 0) : x.orderTop = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_pow hn.ne', orderTop_zero] at h; exact absurd h WithTop.top_ne_coe
  rw [orderTop_pow (orderTop_eq_order hx0) n] at h
  rw [orderTop_eq_order hx0]
  have h' : (n : ℝ) * x.order = 0 := by exact_mod_cast h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [(mul_eq_zero.1 h').resolve_left hn']
  rfl

end Powers

/-! ### Hensel's lemma in `M` -/

section Hensel

theorem coeffs_subset_intRing {f : (HahnSeries ℝ k)[X]} (hf : ∀ i, 0 ≤ (f.coeff i).orderTop) :
    (↑f.coeffs : Set (HahnSeries ℝ k)) ⊆ (intRing (⊤ : Subfield (HahnSeries ℝ k))) := by
  intro z hz
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hz
  exact ⟨trivial, hf n⟩

theorem coe_eval_intRing (q : (intRing (⊤ : Subfield (HahnSeries ℝ k)))[X])
    (z : intRing (⊤ : Subfield (HahnSeries ℝ k))) :
    ((q.eval z : intRing ⊤) : HahnSeries ℝ k) =
      (q.map (intRing ⊤).subtype).eval (z : HahnSeries ℝ k) := by
  rw [eval_map]
  exact (eval₂_at_apply (p := q) (intRing ⊤).subtype z).symm

/-- **Taylor's formula of order two with an integral rest.** If `f` has integral coefficients and `x`, `y` are integral, then `f(x + y) = f(x) + f'(x) y + c y^2` with `c` integral. -/
theorem exists_eval_add {f : (HahnSeries ℝ k)[X]} (hf : ∀ i, 0 ≤ (f.coeff i).orderTop)
    {x y : HahnSeries ℝ k} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    ∃ c : HahnSeries ℝ k, 0 ≤ c.orderTop ∧
      f.eval (x + y) = f.eval x + f.derivative.eval x * y + c * y ^ 2 := by
  have hsub := coeffs_subset_intRing hf
  have hg : (f.toSubring _ hsub).map (intRing (⊤ : Subfield (HahnSeries ℝ k))).subtype = f := map_toSubring f _ hsub
  obtain ⟨c, hc⟩ := binomExpansion (f.toSubring _ hsub)
    (⟨x, trivial, hx⟩ : intRing (⊤ : Subfield (HahnSeries ℝ k))) ⟨y, trivial, hy⟩
  refine ⟨c, c.2.2, ?_⟩
  have h := congrArg (fun z : intRing (⊤ : Subfield (HahnSeries ℝ k)) => (z : HahnSeries ℝ k)) hc
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h
  rw [coe_eval_intRing, coe_eval_intRing, coe_eval_intRing, hg, ← derivative_map, hg] at h
  exact h

/-- If `f` has integral coefficients and `x`, `y` are integral, then `f(x) - f(y) = c (x - y)` with `c` integral. -/
theorem exists_eval_sub {f : (HahnSeries ℝ k)[X]} (hf : ∀ i, 0 ≤ (f.coeff i).orderTop)
    {x y : HahnSeries ℝ k} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    ∃ c : HahnSeries ℝ k, 0 ≤ c.orderTop ∧ f.eval x - f.eval y = c * (x - y) := by
  have hsub := coeffs_subset_intRing hf
  have hg : (f.toSubring _ hsub).map (intRing (⊤ : Subfield (HahnSeries ℝ k))).subtype = f := map_toSubring f _ hsub
  obtain ⟨c, hc⟩ := evalSubFactor (f.toSubring _ hsub)
    (⟨x, trivial, hx⟩ : intRing (⊤ : Subfield (HahnSeries ℝ k))) ⟨y, trivial, hy⟩
  refine ⟨c, c.2.2, ?_⟩
  have h := congrArg (fun z : intRing (⊤ : Subfield (HahnSeries ℝ k)) => (z : HahnSeries ℝ k)) hc
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at h
  rw [coe_eval_intRing, coe_eval_intRing, hg] at h
  exact h

theorem le_orderTop_eval_sub {f : (HahnSeries ℝ k)[X]} (hf : ∀ i, 0 ≤ (f.coeff i).orderTop)
    {x y : HahnSeries ℝ k} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    (x - y).orderTop ≤ (f.eval x - f.eval y).orderTop := by
  obtain ⟨c, hc, h⟩ := exists_eval_sub hf hx hy
  rw [h, orderTop_mul]
  exact le_add_of_nonneg_left hc

theorem derivative_coeff_nonneg {f : (HahnSeries ℝ k)[X]} (hf : ∀ i, 0 ≤ (f.coeff i).orderTop)
    (i : ℕ) : 0 ≤ (f.derivative.coeff i).orderTop := by
  rw [coeff_derivative, ← Nat.cast_add_one, ← nsmul_eq_mul']
  exact (hf (i + 1)).trans (le_orderTop_nsmul _ _)

theorem orderTop_nonneg_of_near {a b : HahnSeries ℝ k} (ha : 0 ≤ a.orderTop)
    (hb : 0 < (b - a).orderTop) : 0 ≤ b.orderTop := by
  have : b = a + (b - a) := by ring
  rw [this]
  exact le_orderTop_add ha hb.le

/-- Near a point `a` with `ν(f'(a)) = 0`, the derivative keeps the value `0`. -/
theorem orderTop_derivative_eval_of_near {f : (HahnSeries ℝ k)[X]}
    (hf : ∀ i, 0 ≤ (f.coeff i).orderTop) {a b : HahnSeries ℝ k} (ha : 0 ≤ a.orderTop)
    (hb : 0 < (b - a).orderTop) (hf'a : (f.derivative.eval a).orderTop = 0) :
    (f.derivative.eval b).orderTop = 0 := by
  have hb0 := orderTop_nonneg_of_near ha hb
  have h := le_orderTop_eval_sub (derivative_coeff_nonneg hf) hb0 ha
  have heq : f.derivative.eval b = f.derivative.eval a +
      (f.derivative.eval b - f.derivative.eval a) := by ring
  rw [heq, orderTop_add_eq_left (by rw [hf'a]; exact lt_of_lt_of_le hb h), hf'a]

/-- **Uniqueness of Hensel roots.** Let `f` have integral coefficients, let `a` be integral with `ν(f'(a)) = 0`, and let `r₁`, `r₂` be roots of `f` with `ν(rᵢ - a) > 0`. Then `r₁ = r₂`. -/
theorem eq_of_hensel {f : (HahnSeries ℝ k)[X]} (hf : ∀ i, 0 ≤ (f.coeff i).orderTop)
    {a r₁ r₂ : HahnSeries ℝ k} (ha : 0 ≤ a.orderTop)
    (hf'a : (f.derivative.eval a).orderTop = 0) (h₁ : f.eval r₁ = 0) (h₂ : f.eval r₂ = 0)
    (hr₁ : 0 < (r₁ - a).orderTop) (hr₂ : 0 < (r₂ - a).orderTop) : r₁ = r₂ := by
  have hr₂0 := orderTop_nonneg_of_near ha hr₂
  have hh : 0 < (r₁ - r₂).orderTop := by
    have : r₁ - r₂ = (r₁ - a) - (r₂ - a) := by ring
    rw [this]
    exact lt_orderTop_sub hr₁ hr₂
  obtain ⟨c, hc, heq⟩ := exists_eval_add hf hr₂0 hh.le
  rw [add_sub_cancel, h₁, h₂, zero_add] at heq
  by_contra hne
  have hne' : r₁ - r₂ ≠ 0 := sub_ne_zero.2 hne
  have hd : f.derivative.eval r₂ = -(c * (r₁ - r₂)) := by
    have : (r₁ - r₂) * (f.derivative.eval r₂ + c * (r₁ - r₂)) = 0 := by
      rw [heq]; ring
    have := (mul_eq_zero.1 this).resolve_left hne'
    exact eq_neg_of_add_eq_zero_left this
  have h0 := orderTop_derivative_eval_of_near hf ha hr₂ hf'a
  rw [hd, orderTop_neg, orderTop_mul] at h0
  have : 0 < c.orderTop + (r₁ - r₂).orderTop := lt_of_lt_of_le hh (le_add_of_nonneg_left hc)
  rw [h0] at this
  exact lt_irrefl _ this

/-- **`M` is henselian.** -/
theorem isHenselian_top : IsHenselian (⊤ : Subfield (HahnSeries ℝ k)) :=
  isHenselian_of_closed fun _ _ => trivial

/-- **The henselization is henselian.** Every henselian field `L ⊇ B` contains the Hensel root in `M`, by the uniqueness of Hensel roots. -/
theorem isHenselian_henselization (B : Subfield (HahnSeries ℝ k)) :
    IsHenselian (T5RegimeANonempty.henselization B) := by
  intro f hf hcoeff a ha ha0 hfa hf'a
  obtain ⟨b, -, hb, hba⟩ := isHenselian_top f hf (fun i => ⟨trivial, (hcoeff i).2⟩) a trivial
    ha0 hfa hf'a
  refine ⟨b, ?_, hb, hba⟩
  rw [T5RegimeANonempty.henselization, Subfield.mem_sInf]
  rintro L ⟨hBL, hL⟩
  have hle : T5RegimeANonempty.henselization B ≤ L := sInf_le ⟨hBL, hL⟩
  obtain ⟨b', hb'L, hb', hb'a⟩ := hL f hf (fun i => ⟨hle (hcoeff i).1, (hcoeff i).2⟩) a (hle ha)
    ha0 hfa hf'a
  rwa [eq_of_hensel (fun i => (hcoeff i).2) ha0 hf'a hb hb' hba hb'a]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **A simple root with a `p`-th power in `E` lies in `E`.** In characteristic `p`, let `f` have its coefficients in `E`, let `f(b) = 0`, `f'(b) ≠ 0` and `b^p ∈ E`. Then `b ∈ E`. Otherwise `X^p - b^p = (X - b)^p` is the minimal polynomial of `b` over `E`, it divides `f`, and `b` is a multiple root of `f`. -/
theorem mem_of_pow_mem_of_simple_root {E : Subfield (HahnSeries ℝ k)} {f : (HahnSeries ℝ k)[X]}
    (hf : ∀ i, f.coeff i ∈ E) {b : HahnSeries ℝ k} (hb : f.eval b = 0)
    (hb' : f.derivative.eval b ≠ 0) (hbp : b ^ p ∈ E) : b ∈ E := by
  have := charP_hahn (k := k) p
  have hpr : p.Prime := Fact.out
  by_contra hbE
  obtain ⟨hirr, -⟩ := irreducible_and_finrank_of_pow_mem E hbE hbp
  have hlift : f ∈ Polynomial.lifts E.subtype :=
    (Polynomial.lifts_iff_coeff_lifts f).2 fun n => ⟨⟨f.coeff n, hf n⟩, rfl⟩
  obtain ⟨fE, hfE⟩ := Polynomial.mem_lifts f |>.1 hlift
  set q : E[X] := X ^ p - Polynomial.C (⟨b ^ p, hbp⟩ : E) with hq
  have hqm : q.Monic := monic_X_pow_sub_C _ hpr.ne_zero
  have hqb : aeval b q = 0 := by
    rw [hq, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self (b ^ p)
  have hmin : q = minpoly E b := minpoly.eq_of_irreducible_of_monic hirr hqb hqm
  have hfb : aeval b fE = 0 := by
    rw [aeval_def, ← eval_map]
    have : fE.map (algebraMap E (HahnSeries ℝ k)) = f := hfE
    rw [this, hb]
  have hdvd : q ∣ fE := hmin ▸ minpoly.dvd E b hfb
  have hdvd' : q.map E.subtype ∣ f := hfE ▸ Polynomial.map_dvd E.subtype hdvd
  have hqmap : q.map E.subtype = (X - Polynomial.C b) ^ p := by
    rw [hq, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, sub_pow_char, ← C_pow]
    rfl
  rw [hqmap] at hdvd'
  obtain ⟨r, hr⟩ := (pow_dvd_pow (X - Polynomial.C b) hpr.two_le).trans hdvd'
  apply hb'
  rw [hr]
  simp [derivative_mul, derivative_pow]

/-- **Lemma B.** Let `K ⊆ E`, let `K` be henselian, and let `x^p ∈ K` for every `x ∈ E`. Then `E` is henselian. The Hensel root `b ∈ M` of `f` has `b^p` equal to the Hensel root in `K` of the Frobenius image of `f`, by uniqueness, so `b^p ∈ E`, and `b ∈ E` since `b` is a simple root. -/
theorem isHenselian_of_pow_mem {K E : Subfield (HahnSeries ℝ k)} (hKE : K ≤ E)
    (hK : IsHenselian K) (hE : ∀ x ∈ E, x ^ p ∈ K) : IsHenselian E := by
  have := charP_hahn (k := k) p
  have : ExpChar (HahnSeries ℝ k) p := ExpChar.prime Fact.out
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  intro f hf hcoeff a ha ha0 hfa hf'a
  set φ := frobenius (HahnSeries ℝ k) p with hφ
  have hφx : ∀ x, φ x = x ^ p := fun x => frobenius_def p x
  have hev : ∀ (g : (HahnSeries ℝ k)[X]) x, (g.map φ).eval (φ x) = φ (g.eval x) := fun g x => by
    rw [eval_map, eval₂_hom]
  have hcoeffg : ∀ i, 0 ≤ ((f.map φ).coeff i).orderTop := fun i => by
    rw [coeff_map, hφx]; exact orderTop_pow_nonneg (hcoeff i).2 p
  have hg'a : ((f.map φ).derivative.eval (φ a)).orderTop = 0 := by
    rw [derivative_map, hev, hφx]; exact orderTop_pow_eq_zero hf'a p
  obtain ⟨β, hβK, hβ, hβa⟩ := hK (f.map φ) (hf.map φ)
    (fun i => ⟨by rw [coeff_map, hφx]; exact hE _ (hcoeff i).1, hcoeffg i⟩) (φ a)
    (by rw [hφx]; exact hE a ha) (by rw [hφx]; exact orderTop_pow_nonneg ha0 p)
    (by rw [hev, hφx]; exact orderTop_pow_pos hfa hp0) hg'a
  obtain ⟨b, -, hb, hba⟩ := isHenselian_top f hf (fun i => ⟨trivial, (hcoeff i).2⟩) a trivial
    ha0 hfa hf'a
  have hbp : φ b = β := by
    refine eq_of_hensel hcoeffg (by rw [hφx]; exact orderTop_pow_nonneg ha0 p) hg'a
      (by rw [hev, hb, map_zero]) hβ ?_ hβa
    rw [← map_sub, hφx]
    exact orderTop_pow_pos hba hp0
  have hb' : f.derivative.eval b ≠ 0 := by
    intro h0
    have := orderTop_derivative_eval_of_near (fun i => (hcoeff i).2) ha0 hba hf'a
    rw [h0, orderTop_zero] at this
    exact WithTop.top_ne_coe this
  refine ⟨b, mem_of_pow_mem_of_simple_root (fun i => (hcoeff i).1) hb hb' ?_, hb, hba⟩
  rw [← hφx, hbp]
  exact hKE hβK

/-- **The Frobenius image of a henselian field is henselian.** If `E = {y^p | y ∈ R}` and `R` is henselian, then `E` is henselian. -/
theorem isHenselian_of_frobenius_image {R E : Subfield (HahnSeries ℝ k)} (hR : IsHenselian R)
    (hE : ∀ x, x ∈ E ↔ ∃ y ∈ R, y ^ p = x) : IsHenselian E := by
  have := charP_hahn (k := k) p
  have : ExpChar (HahnSeries ℝ k) p := ExpChar.prime Fact.out
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set φ := frobenius (HahnSeries ℝ k) p with hφ
  have hφx : ∀ x, φ x = x ^ p := fun x => frobenius_def p x
  have hinj : Function.Injective φ := frobenius_inj (HahnSeries ℝ k) p
  have hev : ∀ (g : (HahnSeries ℝ k)[X]) x, (g.map φ).eval (φ x) = φ (g.eval x) := fun g x => by
    rw [eval_map, eval₂_hom]
  intro f hf hcoeff a ha ha0 hfa hf'a
  choose y hyR hy using fun i => (hE _).1 (hcoeff i).1
  set f₁ : (HahnSeries ℝ k)[X] := ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (y i) with hf₁
  have hc₁ : ∀ n, f₁.coeff n = if n < f.natDegree + 1 then y n else 0 := fun n => by
    rw [hf₁, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have hmap : f₁.map φ = f := by
    ext n : 1
    rw [coeff_map, hc₁]
    split_ifs with hn
    · rw [hφx]; exact hy n
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  have hm₁ : f₁.Monic := by
    have h := leadingCoeff_map_of_injective hinj f₁
    rw [hmap, hf.leadingCoeff] at h
    exact hinj (by rw [← h, map_one])
  have hc₁R : ∀ n, f₁.coeff n ∈ R := fun n => by
    rw [hc₁]; split_ifs
    · exact hyR n
    · exact zero_mem R
  have hc₁0 : ∀ n, 0 ≤ (f₁.coeff n).orderTop := fun n => by
    refine orderTop_nonneg_of_pow hp0 ?_
    rw [← hφx, ← coeff_map, hmap]
    exact (hcoeff n).2
  obtain ⟨a₁, ha₁R, rfl⟩ := (hE _).1 ha
  have ha₁0 : 0 ≤ a₁.orderTop := orderTop_nonneg_of_pow hp0 ha0
  have hfa₁ : 0 < (f₁.eval a₁).orderTop := by
    refine orderTop_pos_of_pow hp0 ?_
    rw [← hφx, ← hev, hmap, hφx]; exact hfa
  have hf'a₁ : (f₁.derivative.eval a₁).orderTop = 0 := by
    refine orderTop_eq_zero_of_pow hp0 ?_
    rw [← hφx, ← hev, ← derivative_map, hmap, hφx]; exact hf'a
  obtain ⟨b₁, hb₁R, hb₁, hb₁a⟩ := hR f₁ hm₁ (fun n => ⟨hc₁R n, hc₁0 n⟩) a₁ ha₁R ha₁0 hfa₁ hf'a₁
  refine ⟨b₁ ^ p, (hE _).2 ⟨b₁, hb₁R, rfl⟩, ?_, ?_⟩
  · rw [← hφx, ← hmap, hev, hb₁, map_zero]
  · rw [← sub_pow_char, ← hφx]
    exact orderTop_pow_pos hb₁a hp0

end Hensel

/-! ### The field `L'_Δ` (Lemma 9.41.1, part 3) -/

section PowField

variable {p : ℕ} [Fact p.Prime] [CharP k p]

variable (p) in
/-- The subfield `{x | x^p ∈ L}` of `M`. -/
noncomputable def powField (L : Subfield (HahnSeries ℝ k)) : Subfield (HahnSeries ℝ k) where
  carrier := {x | x ^ p ∈ L}
  mul_mem' {x y} hx hy := by
    show (x * y) ^ p ∈ L
    rw [mul_pow]
    exact mul_mem hx hy
  one_mem' := by
    show (1 : HahnSeries ℝ k) ^ p ∈ L
    rw [one_pow]
    exact one_mem L
  add_mem' {x y} hx hy := by
    have := charP_hahn (k := k) p
    show (x + y) ^ p ∈ L
    rw [add_pow_char]
    exact add_mem hx hy
  zero_mem' := by
    show (0 : HahnSeries ℝ k) ^ p ∈ L
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
    exact zero_mem L
  neg_mem' {x} hx := by
    show (-x) ^ p ∈ L
    rw [neg_pow]
    exact mul_mem (pow_mem (neg_mem (one_mem L)) p) hx
  inv_mem' x hx := by
    show x⁻¹ ^ p ∈ L
    rw [inv_pow]
    exact inv_mem hx

theorem mem_powField {L : Subfield (HahnSeries ℝ k)} {x : HahnSeries ℝ k} :
    x ∈ powField p L ↔ x ^ p ∈ L :=
  Iff.rfl

theorem natCast_mul_div_cancel (g : ℝ) : (p : ℝ) * (g / p) = g := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

/-- **Lemma 9.41.1, part 3, the `p`-th powers.** Every `x ∈ L'_Δ` has `x^p ∈ L_Δ`. -/
theorem LPD_le_powField {Γ₀ Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) (Y : HahnSeries ℝ k) :
    LPD k Γ₀ Δ p Y ≤ powField p (LD Δ Y) := by
  refine Subfield.closure_le.2 (Set.union_subset (fun x hx => pow_mem hx p) ?_)
  rintro _ ⟨g, hg, rfl⟩
  show single (g / p) (1 : k) ^ p ∈ LD Δ Y
  rw [single_pow, one_pow, nsmul_eq_mul, natCast_mul_div_cancel]
  exact KD_le_henselization (single_one_mem_KD (hΓ hg))

theorem pow_mem_of_mem_LPD {Γ₀ Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) {Y x : HahnSeries ℝ k}
    (hx : x ∈ LPD k Γ₀ Δ p Y) : x ^ p ∈ LD Δ Y :=
  LPD_le_powField hΓ Y hx

/-- **Lemma 9.41.1, part 3, Hensel.** The field `L'_Δ` is henselian. -/
theorem isHenselian_LPD {Γ₀ Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) (Y : HahnSeries ℝ k) :
    IsHenselian (LPD k Γ₀ Δ p Y) :=
  isHenselian_of_pow_mem (LD_le_LPD Γ₀ Δ p Y) (isHenselian_henselization _)
    fun _ hx => pow_mem_of_mem_LPD hΓ hx

end PowField

/-! ### The classes of `Γ₀/pΓ₀` -/

section Classes

variable {Γ₀ : AddSubgroup ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ Γ₀)
  (p : ℕ) [NeZero p]

/-- The representative `∑ᵢ τᵢ bᵢ ∈ Γ₀` of a class `τ ∈ (ℤ/p)^ι`. -/
noncomputable def repG (τ : ι → ZMod p) : Γ₀ :=
  ∑ i, ((τ i).val : ℤ) • b i

/-- The shift `g_τ/p` of a class `τ`. -/
noncomputable def sh (τ : ι → ZMod p) : ℝ :=
  (repG b p τ : ℝ) / p

omit [DecidableEq ι] [NeZero p] in
theorem repr_repG (τ : ι → ZMod p) (i : ι) : b.repr (repG b p τ) i = (τ i).val := by
  rw [repG]
  exact congrFun (b.repr_sum_self fun i => ((τ i).val : ℤ)) i

omit [DecidableEq ι] [NeZero p] in
theorem sh_zero : sh b p 0 = 0 := by
  simp [sh, repG]

omit [DecidableEq ι] in
theorem natCast_mul_sh (τ : ι → ZMod p) : (p : ℝ) * sh b p τ = repG b p τ := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [sh]
  field_simp

omit [Fintype ι] [DecidableEq ι] [NeZero p] in
theorem cast_repr_eq_zero_of_mem {x : Γ₀} (hx : (x : ℝ) ∈ pPow p 1 Γ₀) (i : ι) :
    ((b.repr x i : ℤ) : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using dvd_repr_of_mem_pPow b hx i

omit [DecidableEq ι] in
theorem div_mem_of_cast_repr_eq_zero {x : Γ₀} (hx : ∀ i, ((b.repr x i : ℤ) : ZMod p) = 0) :
    (x : ℝ) / p ∈ Γ₀ := by
  have h := mem_pPow_one_of_dvd b fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hx i)
  obtain ⟨y, hy, hxy⟩ := mem_pPow.1 h
  have : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [← hxy, pow_one, mul_div_cancel_left₀ _ this]
  exact hy

omit [DecidableEq ι] in
/-- Every `g ∈ Γ₀` has `g/p = g_τ/p + γ` with `γ ∈ Γ₀`, for the class `τ` of `g`. -/
theorem exists_sh (g : ℝ) (hg : g ∈ Γ₀) : ∃ τ : ι → ZMod p, g / p - sh b p τ ∈ Γ₀ := by
  set τ : ι → ZMod p := fun i => ((b.repr ⟨g, hg⟩ i : ℤ) : ZMod p) with hτ
  refine ⟨τ, ?_⟩
  have h := div_mem_of_cast_repr_eq_zero b p (x := ⟨g, hg⟩ - repG b p τ) fun i => by
    rw [map_sub, Finsupp.sub_apply, repr_repG]
    push_cast
    rw [ZMod.natCast_zmod_val, hτ, sub_self]
  rw [AddSubgroup.coe_sub, sub_div] at h
  exact h

omit [DecidableEq ι] in
/-- The shifts of different classes lie in different cosets of an admissible group `Δ`. -/
theorem sh_sub_not_mem {Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ) {τ σ : ι → ZMod p}
    (h : τ ≠ σ) : sh b p τ - sh b p σ ∉ Δ := by
  intro hmem
  apply h
  have hx : ((repG b p τ - repG b p σ : Γ₀) : ℝ) ∈ pPow p 1 Γ₀ := by
    by_contra hn
    refine hΔ.div_not_mem (Nat.pos_of_ne_zero (NeZero.ne p)) (Subtype.mem _) hn ?_
    rw [AddSubgroup.coe_sub, sub_div]
    exact hmem
  funext i
  have := cast_repr_eq_zero_of_mem b p hx i
  rw [map_sub, Finsupp.sub_apply, repr_repG, repr_repG] at this
  push_cast at this
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at this

omit [DecidableEq ι] in
theorem sh_add_sub_mem (τ σ : ι → ZMod p) : sh b p τ + sh b p σ - sh b p (τ + σ) ∈ Γ₀ := by
  have h := div_mem_of_cast_repr_eq_zero b p
    (x := repG b p τ + repG b p σ - repG b p (τ + σ)) fun i => by
      rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply, repr_repG, repr_repG,
        repr_repG]
      push_cast
      simp only [ZMod.natCast_zmod_val, Pi.add_apply, sub_self]
  rw [AddSubgroup.coe_sub, AddSubgroup.coe_add, sub_div, add_div] at h
  exact h

omit [DecidableEq ι] in
theorem sh_sub_add_sub_mem (μ σ : ι → ZMod p) : sh b p (μ - σ) + sh b p σ - sh b p μ ∈ Γ₀ := by
  have := sh_add_sub_mem b p (μ - σ) σ
  rwa [sub_add_cancel] at this

/-- Reindexing a double sum over the classes by `τ = μ - σ`. -/
theorem sum_sum_sub {N : Type*} [AddCommMonoid N] (f : (ι → ZMod p) → (ι → ZMod p) → N) :
    ∑ μ, ∑ σ, f (μ - σ) σ = ∑ τ, ∑ σ, f τ σ := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Fintype.sum_equiv (Equiv.subRight σ) _ _ fun _ => rfl

/-- The product of two class sums is a class sum. -/
theorem sum_mul_sum_sh (c c' : (ι → ZMod p) → HahnSeries ℝ k) :
    (∑ τ, single (sh b p τ) (1 : k) * c τ) * (∑ σ, single (sh b p σ) (1 : k) * c' σ) =
      ∑ μ, single (sh b p μ) (1 : k) *
        ∑ σ, single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) * (c (μ - σ) * c' σ) := by
  have hL : (∑ τ, single (sh b p τ) (1 : k) * c τ) * (∑ σ, single (sh b p σ) (1 : k) * c' σ) =
      ∑ τ, ∑ σ, single (sh b p τ + sh b p σ) (1 : k) * (c τ * c' σ) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_mul_mul_comm, single_mul_single, mul_one]
  have hR : ∀ μ, single (sh b p μ) (1 : k) *
      ∑ σ, single (sh b p (μ - σ) + sh b p σ - sh b p μ) (1 : k) * (c (μ - σ) * c' σ) =
      ∑ σ, single (sh b p (μ - σ) + sh b p σ) (1 : k) * (c (μ - σ) * c' σ) := by
    intro μ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_assoc, single_mul_single, mul_one,
      show sh b p μ + (sh b p (μ - σ) + sh b p σ - sh b p μ) = sh b p (μ - σ) + sh b p σ by ring]
  rw [hL, Finset.sum_congr rfl fun μ _ => hR μ]
  exact (sum_sum_sub p fun τ σ => single (sh b p τ + sh b p σ) (1 : k) * (c τ * c' σ)).symm

end Classes

/-! ### The decomposition of `L'_Δ` (Lemma 9.41.1, part 3) -/

section Decomp

variable {Γ₀ : AddSubgroup ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ Γ₀)
  {p : ℕ} [Fact p.Prime] [NeZero p] [CharP k p]

variable (p) in
/-- `x = ∑_τ u^{g_τ/p} x_τ` with every component `x_τ` in `L`. -/
def IsDecomp (L : Subfield (HahnSeries ℝ k)) (x : HahnSeries ℝ k) : Prop :=
  ∃ c : (ι → ZMod p) → HahnSeries ℝ k, (∀ τ, c τ ∈ L) ∧
    x = ∑ τ, single (sh b p τ) (1 : k) * c τ

variable {L : Subfield (HahnSeries ℝ k)}

omit [CharP k p] in
theorem isDecomp_of_mem {x : HahnSeries ℝ k} (hx : x ∈ L) : IsDecomp b p L x := by
  refine ⟨fun τ => if τ = 0 then x else 0, fun τ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hx
    · exact zero_mem L
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sh_zero,
      single_zero_one, one_mul]

omit [Fact p.Prime] [CharP k p] in
theorem IsDecomp.add {x y : HahnSeries ℝ k} (hx : IsDecomp b p L x) (hy : IsDecomp b p L y) :
    IsDecomp b p L (x + y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  exact ⟨c + c', fun τ => add_mem (hc τ) (hc' τ), by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩

omit [Fact p.Prime] [CharP k p] in
theorem IsDecomp.neg {x : HahnSeries ℝ k} (hx : IsDecomp b p L x) : IsDecomp b p L (-x) := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨-c, fun τ => neg_mem (hc τ), by simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]⟩

omit [Fact p.Prime] [CharP k p] in
theorem IsDecomp.mul (hKL : ∀ g ∈ Γ₀, single g (1 : k) ∈ L) {x y : HahnSeries ℝ k}
    (hx : IsDecomp b p L x) (hy : IsDecomp b p L y) : IsDecomp b p L (x * y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  exact ⟨_, fun μ => sum_mem fun σ _ => mul_mem (hKL _ (sh_sub_add_sub_mem b p μ σ))
    (mul_mem (hc _) (hc' σ)), sum_mul_sum_sh b p c c'⟩

omit [CharP k p] in
theorem IsDecomp.pow (hKL : ∀ g ∈ Γ₀, single g (1 : k) ∈ L) {x : HahnSeries ℝ k}
    (hx : IsDecomp b p L x) (n : ℕ) : IsDecomp b p L (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isDecomp_of_mem b (one_mem L)
  | succ n ih => rw [pow_succ]; exact ih.mul b hKL hx

theorem IsDecomp.pow_char_mem (hKL : ∀ g ∈ Γ₀, single g (1 : k) ∈ L) {x : HahnSeries ℝ k}
    (hx : IsDecomp b p L x) : x ^ p ∈ L := by
  have := charP_hahn (k := k) p
  have : ExpChar (HahnSeries ℝ k) p := ExpChar.prime Fact.out
  obtain ⟨c, hc, rfl⟩ := hx
  rw [sum_pow_char]
  refine sum_mem fun τ _ => ?_
  rw [mul_pow, single_pow, one_pow, nsmul_eq_mul, natCast_mul_sh]
  exact mul_mem (hKL _ (repG b p τ).2) (pow_mem (hc τ) p)

theorem IsDecomp.inv (hKL : ∀ g ∈ Γ₀, single g (1 : k) ∈ L) {x : HahnSeries ℝ k}
    (hx : IsDecomp b p L x) : IsDecomp b p L x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]
    exact isDecomp_of_mem b (zero_mem L)
  have hxp := hx.pow_char_mem b hKL
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  have heq : x⁻¹ = (x ^ p)⁻¹ * x ^ q := by
    rw [hq, pow_succ, mul_inv, mul_comm (x ^ q)⁻¹ x⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero q hx0), mul_one]
  rw [heq]
  exact (isDecomp_of_mem b (inv_mem hxp)).mul b hKL (hx.pow b hKL q)

variable (p) in
/-- The subfield of the elements with a decomposition `∑_τ u^{g_τ/p} x_τ`, `x_τ ∈ L`. -/
noncomputable def decompField (L : Subfield (HahnSeries ℝ k))
    (hKL : ∀ g ∈ Γ₀, single g (1 : k) ∈ L) : Subfield (HahnSeries ℝ k) where
  carrier := {x | IsDecomp b p L x}
  mul_mem' hx hy := hx.mul b hKL hy
  one_mem' := isDecomp_of_mem b (one_mem L)
  add_mem' hx hy := hx.add b hy
  zero_mem' := isDecomp_of_mem b (zero_mem L)
  neg_mem' hx := hx.neg b
  inv_mem' _ hx := hx.inv b hKL

theorem LPD_le_decompField {Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) (Y : HahnSeries ℝ k) :
    LPD k Γ₀ Δ p Y ≤ decompField b p (LD Δ Y)
      (fun _ hg => KD_le_henselization (single_one_mem_KD (hΓ hg))) := by
  refine Subfield.closure_le.2 (Set.union_subset (fun x hx => isDecomp_of_mem b hx) ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_sh b p g hg
  refine ⟨fun σ => if σ = τ then single (g / p - sh b p τ) (1 : k) else 0, fun σ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact KD_le_henselization (single_one_mem_KD (hΓ hτ))
    · exact zero_mem _
  · have e : sh b p τ + (g / p - sh b p τ) = g / p := by ring
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, single_mul_single,
      mul_one, e]

/-- **Lemma 9.41.1, part 3, the decomposition.** Every `x ∈ L'_Δ` is `x = ∑_τ u^{g_τ/p} x_τ` with components `x_τ ∈ L_Δ`, one for each class `τ` of `Γ₀/pΓ₀`. -/
theorem exists_decomp_of_mem_LPD {Δ : AddSubgroup ℝ} (hΓ : Γ₀ ≤ Δ) {Y x : HahnSeries ℝ k}
    (hx : x ∈ LPD k Γ₀ Δ p Y) :
    ∃ c : (ι → ZMod p) → HahnSeries ℝ k, (∀ τ, c τ ∈ LD Δ Y) ∧
      x = ∑ τ, single (sh b p τ) (1 : k) * c τ :=
  LPD_le_decompField b hΓ Y hx

end Decomp

/-! ### Every `x` with `x^p ∈ L_Δ` is a polynomial of degree less than `p` in `Z` -/

section PolyField

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem aeval_mem {L' S : Subfield (HahnSeries ℝ k)} (hLS : L' ≤ S) {z : HahnSeries ℝ k}
    (hz : z ∈ S) (F : L'[X]) : aeval z F ∈ S := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hLS (F.coeff i).2) (pow_mem hz i)

theorem exists_aeval_inv {L' : Subfield (HahnSeries ℝ k)} {z : HahnSeries ℝ k}
    (hL' : ∀ x ∈ L', x ^ p ∈ L') (hz : z ^ p ∈ L') (F : L'[X]) :
    ∃ G : L'[X], aeval z G = (aeval z F)⁻¹ := by
  obtain ⟨y, hy⟩ : ∃ y, aeval z F = y := ⟨_, rfl⟩
  have hyp : y ^ p ∈ L' := hy ▸ aeval_mem (S := powField p L') (fun x hx => hL' x hx) hz F
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  rw [hy]
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [map_zero, hy0, inv_zero]⟩
  refine ⟨Polynomial.C ⟨(y ^ p)⁻¹, inv_mem hyp⟩ * F ^ q, ?_⟩
  rw [map_mul, map_pow, aeval_C, hy]
  show (y ^ p)⁻¹ * y ^ q = y⁻¹
  rw [hq, pow_succ, mul_inv, mul_comm (y ^ q)⁻¹ y⁻¹, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero q hy0), mul_one]

variable (p) in
/-- The ring `L'[z]` of the values `F(z)` of polynomials over `L'`. It is a field when `x^p ∈ L'` for every `x ∈ L'` and `z^p ∈ L'`. -/
noncomputable def polyField (L' : Subfield (HahnSeries ℝ k)) (z : HahnSeries ℝ k)
    (hL' : ∀ x ∈ L', x ^ p ∈ L') (hz : z ^ p ∈ L') : Subfield (HahnSeries ℝ k) where
  carrier := Set.range fun F : L'[X] => aeval z F
  mul_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact ⟨F * G, map_mul _ _ _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact ⟨F + G, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨F, rfl⟩
    exact ⟨-F, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨F, rfl⟩
    exact exists_aeval_inv hL' hz F

omit [CharP k p] in
/-- Reduction modulo `X^p - z^p`: a value `F(z)` is `G(z)` with `deg G < p`. -/
theorem exists_poly_of_aeval {L' : Subfield (HahnSeries ℝ k)} {z : HahnSeries ℝ k}
    (hz : z ^ p ∈ L') (F : L'[X]) :
    ∃ G : (HahnSeries ℝ k)[X], (∀ n, G.coeff n ∈ L') ∧ G.natDegree < p ∧ G.eval z = aeval z F := by
  set q : L'[X] := X ^ p - Polynomial.C ⟨z ^ p, hz⟩ with hq
  have hqm : q.Monic := monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  have hqd : q.natDegree = p := natDegree_X_pow_sub_C
  have hq1 : q ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hqd
    exact (Fact.out : p.Prime).ne_zero hqd.symm
  have hqz : aeval z q = 0 := by
    rw [hq, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  refine ⟨(F %ₘ q).map L'.subtype, fun n => by rw [coeff_map]; exact ((F %ₘ q).coeff n).2, ?_, ?_⟩
  · exact natDegree_map_le.trans_lt (hqd ▸ natDegree_modByMonic_lt F hqm hq1)
  · have h2 : aeval z F = aeval z (F %ₘ q) := by
      conv_lhs => rw [← modByMonic_add_div F q]
      rw [map_add, map_mul, hqz, zero_mul, add_zero]
    rw [h2, aeval_def, eval_map]
    rfl

variable [IsAlgClosed k]

/-- **Step 1 of Theorem 9.41.4.** Let `Δ` be admissible, let `z^p = Y` and let `x^p ∈ L_Δ`. Then `x = G(z)` for a polynomial `G` over `L'_Δ` of degree less than `p`. The field `A = L'_Δ[z]` is henselian (Lemma B over `L_Δ`), so `{y^p | y ∈ A}` is a henselian field that contains `B_Δ`, hence `L_Δ`. So `x^p = y^p` with `y ∈ A`, and `x = y`. -/
theorem exists_poly_of_pow_mem {Γ₀ Δ : AddSubgroup ℝ} (hΔ : IsAdmissible Γ₀ p Δ)
    {z Y : HahnSeries ℝ k} (hzY : z ^ p = Y) {x : HahnSeries ℝ k} (hx : x ^ p ∈ LD Δ Y) :
    ∃ G : (HahnSeries ℝ k)[X], (∀ n, G.coeff n ∈ LPD k Γ₀ Δ p Y) ∧ G.natDegree < p ∧
      G.eval z = x := by
  have := charP_hahn (k := k) p
  have : ExpChar (HahnSeries ℝ k) p := ExpChar.prime Fact.out
  have hp : p.Prime := Fact.out
  set L := LD Δ Y with hLdef
  set L' := LPD k Γ₀ Δ p Y with hL'def
  have hLL' : L ≤ L' := LD_le_LPD Γ₀ Δ p Y
  have hYL : Y ∈ L := le_henselization _ Y_mem_baseField
  have hL'p : ∀ y ∈ L', y ^ p ∈ L' := fun y hy => hLL' (pow_mem_of_mem_LPD hΔ.1 hy)
  have hzp : z ^ p ∈ L' := hzY ▸ hLL' hYL
  set A := polyField p L' z hL'p hzp with hAdef
  have hL'A : L' ≤ A := fun y hy => ⟨Polynomial.C ⟨y, hy⟩, aeval_C _ _⟩
  have hzA : z ∈ A := ⟨X, aeval_X _⟩
  have hApow : ∀ y ∈ A, y ^ p ∈ L := by
    rintro _ ⟨F, rfl⟩
    exact aeval_mem (S := powField p L) (LPD_le_powField hΔ.1 Y) (by rw [mem_powField, hzY]; exact hYL) F
  have hAh : IsHenselian A :=
    isHenselian_of_pow_mem (hLL'.trans hL'A) (isHenselian_henselization _) hApow
  set E := A.map (frobenius (HahnSeries ℝ k) p) with hEdef
  have hE : ∀ y, y ∈ E ↔ ∃ w ∈ A, w ^ p = y := fun y => by
    rw [hEdef, Subfield.mem_map]
    simp only [frobenius_def]
  have hEh : IsHenselian E := isHenselian_of_frobenius_image hAh hE
  have hLA : L ≤ A := hLL'.trans hL'A
  have hKDE : KD k Δ ≤ E := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨α, rfl⟩
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α hp.pos
      exact (hE _).2 ⟨C β, hLA (KD_le_henselization (C_mem_KD β)), by rw [← map_pow, hβ]⟩
    · rintro _ ⟨h, hh, rfl⟩
      obtain ⟨n, -, hcop, hnΔ⟩ := hΔ.2
      have hbez : ((Nat.gcd n p : ℕ) : ℤ) = n * Nat.gcdA n p + p * Nat.gcdB n p :=
        Nat.gcd_eq_gcd_ab n p
      rw [hcop] at hbez
      have hbez' : (1 : ℝ) = n * (Nat.gcdA n p : ℝ) + p * (Nat.gcdB n p : ℝ) := by
        exact_mod_cast hbez
      set γ : ℝ := (Nat.gcdA n p : ℝ) * (n * h) with hγ
      set e : ℝ := (Nat.gcdB n p : ℝ) * h with he
      have hγΓ : γ ∈ Γ₀ := by
        rw [hγ, ← zsmul_eq_mul]
        exact zsmul_mem (hnΔ h hh) _
      have heΔ : e ∈ Δ := by
        rw [he, ← zsmul_eq_mul]
        exact zsmul_mem hh _
      refine (hE _).2 ⟨single (γ / p) (1 : k) * single e (1 : k), mul_mem
        (hL'A (Subfield.subset_closure (Or.inr ⟨γ, hγΓ, rfl⟩)))
        (hLA (KD_le_henselization (single_one_mem_KD heΔ))), ?_⟩
      have hpe : (p : ℝ) * (γ / p + e) = h := by
        rw [mul_add, natCast_mul_div_cancel, hγ, he]
        linear_combination (-h) * hbez'
      rw [single_mul_single, mul_one, single_pow, one_pow, nsmul_eq_mul, hpe]
  have hBE : baseField Δ Y ≤ E :=
    Subfield.closure_le.2 (Set.insert_subset ((hE _).2 ⟨z, hzA, hzY⟩) fun _ hy => hKDE hy)
  have hLE : L ≤ E := sInf_le ⟨hBE, hEh⟩
  obtain ⟨y, hyA, hyx⟩ := (hE _).1 (hLE hx)
  obtain ⟨F, rfl⟩ := hyA
  obtain ⟨G, hG, hGd, hGz⟩ := exists_poly_of_aeval hzp F
  exact ⟨G, hG, hGd, by rw [hGz]; exact eq_of_pow_eq hyx⟩

end PolyField

end Singularity.T5CaseBField
