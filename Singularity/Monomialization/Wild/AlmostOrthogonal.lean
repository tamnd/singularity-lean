/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.KummerPolynomial
import Singularity.Monomialization.OneVariable.Barycentre

/-!
# Almost orthogonal Taylor expansions at a `p`-th root

A step towards the inside case of Statement 16.6.4 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`, for `Ω` algebraically closed and `p` the characteristic exponent of `k`. Let `E ⊆ Ω` be a field over `k` and `z ∈ Ω` with `z^p ∈ E`. For finitely many polynomials `P` over `E` of degree less than `p` and a real `μ > 1`, there is a centre `h ∈ E` at which the Taylor expansions `P(z) = ∑_j c_j (z - h)^j` are almost orthogonal: `|c_j| |z - h|^j ≤ μ^{deg P} |P(z)|` for every `j`.

The proof has three steps. If `z ∉ E`, then `X^p - z^p` is irreducible over `E`, so a nonzero `P` of degree less than `p` has `P(z) ≠ 0`. By Corollary 15.3.6(b) (`distance_le_absVal_sub_of_pow_mem`), `dist(z, E) ≤ |z - ς|` for every root `ς` of each `P`, so a centre `h ∈ E` with `|z - h| ≤ μ |z - ς|` for all these roots exists. Last, the Gauss bound: for `Q = c ∏ (X - x_i)` and `r ≥ 0`, `|Q_j| r^j ≤ |c| ∏ max(r, |x_i|)`, applied to the Taylor expansion at `h` with `r = |z - h|` and `x_i = ς_i - h`, where `max(r, |ς_i - h|) ≤ μ |z - ς_i|`.

## Main results

* `absVal_coeff_C_mul_prod_mul_pow_le`: the Gauss bound `|Q_j| r^j ≤ |c| ∏ max(r, |x_i|)` for `Q = c ∏ (X - x_i)`.
* `aeval_ne_zero_of_pow_mem`: for `z ∉ E` with `z^p ∈ E`, a nonzero polynomial over `E` of degree less than `p` does not vanish at `z`.
* `exists_absVal_sub_le_of_pow_mem`: the choice of the centre `h ∈ E`.
* `exists_taylor_almostOrthogonal`: the almost orthogonal Taylor expansions at `h`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Gauss

/-- Multiplying by a linear factor `X - x` multiplies a bound `|P_j| r^j ≤ B` on the coefficients by `max(r, |x|)`. -/
theorem absVal_coeff_mul_X_sub_C_mul_pow_le {P : (HahnSeries ℝ κ)[X]} {r B : ℝ≥0}
    (hP : ∀ j, absVal (P.coeff j) * r ^ j ≤ B) (x : HahnSeries ℝ κ) (j : ℕ) :
    absVal ((P * (X - C x)).coeff j) * r ^ j ≤ B * max r (absVal x) := by
  rcases j with _ | j
  · have h0 := hP 0
    rw [pow_zero, mul_one] at h0 ⊢
    rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg,
      Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' h0 (le_max_right _ _)
  rw [coeff_mul_X_sub_C]
  refine (mul_le_mul_of_nonneg_right (Valuation.map_sub _ _ _) zero_le).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le, mul_max_of_nonneg _ _ zero_le]
  refine max_le_max ?_ ?_
  · rw [pow_succ, ← mul_assoc]
    exact mul_le_mul' (hP j) le_rfl
  · rw [Valuation.map_mul, mul_right_comm]
    exact mul_le_mul' (hP (j + 1)) le_rfl

/-- The Gauss bound: for `Q = c ∏ (X - x_i)` and `r ≥ 0`, every coefficient has `|Q_j| r^j ≤ |c| ∏ max(r, |x_i|)`. -/
theorem absVal_coeff_C_mul_prod_mul_pow_le (c : HahnSeries ℝ κ) (r : ℝ≥0)
    (s : Multiset (HahnSeries ℝ κ)) (j : ℕ) :
    absVal ((C c * (s.map fun x => X - C x).prod).coeff j) * r ^ j ≤
      absVal c * (s.map fun x => max r (absVal x)).prod := by
  induction s using Multiset.induction_on generalizing j with
  | empty => rcases j with _ | j <;> simp [coeff_C]
  | cons x s ih =>
    have h := absVal_coeff_mul_X_sub_C_mul_pow_le ih x j
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [show C c * ((X - C x) * (s.map fun x => X - C x).prod) =
      C c * (s.map fun x => X - C x).prod * (X - C x) by ring]
    exact h.trans_eq (by ring)

end Gauss

section Centre

/-- If `z^p ∈ E` and `z ∉ E`, a nonzero polynomial over `E` of degree less than `p` does not vanish at `z`: the polynomial `X^p - z^p` is irreducible over `E`, so it is the minimal polynomial of `z`. -/
theorem aeval_ne_zero_of_pow_mem (p : ℕ) [ExpChar k p] {E : IntermediateField k (HahnSeries ℝ κ)}
    {z : HahnSeries ℝ κ} (hz : z ^ p ∈ E) (hzE : z ∉ E) {P : E[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree < p) : aeval z P ≠ 0 := by
  have : ExpChar (HahnSeries ℝ κ) p :=
    expChar_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  rcases expChar_is_prime_or_one k p with hp | rfl
  · intro h0
    let a : E := ⟨z ^ p, hz⟩
    have ha : ∀ b : E, b ^ p ≠ a := by
      intro b hb
      have hb' : (b : HahnSeries ℝ κ) ^ p = z ^ p := by
        simpa [a] using congrArg (fun x : E => (x : HahnSeries ℝ κ)) hb
      have h1 : ((b : HahnSeries ℝ κ) - z) ^ p = 0 := by rw [sub_pow_expChar, hb', sub_self]
      exact hzE (sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 h1) ▸ b.2)
    have hmin : X ^ p - C a = minpoly E z :=
      minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp ha)
        (by simp [a]) (monic_X_pow_sub_C a hp.ne_zero)
    have h2 := natDegree_le_of_dvd (minpoly.dvd E z h0) hP
    rw [← hmin, natDegree_X_pow_sub_C] at h2
    omega
  · exact (hzE (by simpa using hz)).elim

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- The choice of a centre: let `z^p ∈ E`, let `s` be a finite set of elements `ς ≠ z` of `Ω`, each integral over `E` of degree less than `p`, and let `μ > 1`. Then some `h ∈ E` has `|z - h| ≤ μ |z - ς|` for every `ς ∈ s`. This rests on Corollary 15.3.6(b), `dist(z, E) ≤ |z - ς|`. -/
theorem exists_absVal_sub_le_of_pow_mem (p : ℕ) [ExpChar k p]
    {E : IntermediateField k (HahnSeries ℝ κ)} {z : HahnSeries ℝ κ} (hz : z ^ p ∈ E)
    (s : Finset (HahnSeries ℝ κ)) (hs : ∀ ς ∈ s, ς ≠ z ∧ IsIntegral E ς ∧
      Module.finrank E (IntermediateField.adjoin E {ς}) < p)
    {μ : ℝ≥0} (hμ : 1 < μ) :
    ∃ h : E, ∀ ς ∈ s, absVal (z - (h : HahnSeries ℝ κ)) ≤ μ * absVal (z - ς) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨ς₀, hς₀, hmin⟩ := s.exists_min_image (fun ς => absVal (z - ς)) hne
  have hpos : 0 < absVal (z - ς₀) := by
    rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff, sub_eq_zero]
    exact (hs ς₀ hς₀).1.symm
  have hlt : distance E z < μ * absVal (z - ς₀) :=
    (distance_le_absVal_sub_of_pow_mem p hz (hs ς₀ hς₀).2.1 (hs ς₀ hς₀).2.2).trans_lt
      (lt_mul_of_one_lt_left hpos hμ)
  obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨h, fun ς hς => hh.le.trans (mul_le_mul' le_rfl (hmin ς hς))⟩

end Centre

section Taylor

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Almost orthogonal Taylor expansions.** Let `z^p ∈ E`, with `p` the characteristic exponent of `k`, let `F` be a finite set of polynomials over `E` of degree less than `p`, and let `μ > 1`. Then there is a centre `h ∈ E` such that, for every `P ∈ F`, the coefficients `c_j` of the Taylor expansion `P(z) = ∑_j c_j (z - h)^j` satisfy `|c_j| |z - h|^j ≤ μ^{deg P} |P(z)|`. -/
theorem exists_taylor_almostOrthogonal (p : ℕ) [ExpChar k p]
    {E : IntermediateField k (HahnSeries ℝ κ)} {z : HahnSeries ℝ κ} (hz : z ^ p ∈ E)
    (F : Finset E[X]) (hF : ∀ P ∈ F, P.natDegree < p) {μ : ℝ≥0} (hμ : 1 < μ) :
    ∃ h : E, ∀ P ∈ F, ∀ j, absVal ((taylor h P).coeff j : HahnSeries ℝ κ) *
      absVal (z - (h : HahnSeries ℝ κ)) ^ j ≤ μ ^ P.natDegree * absVal (aeval z P) := by
  classical
  by_cases hzE : z ∈ E
  · refine ⟨⟨z, hzE⟩, fun P _ j => ?_⟩
    rcases j with _ | j
    · have he : aeval z P = ((P.eval ⟨z, hzE⟩ : E) : HahnSeries ℝ κ) := by
        rw [aeval_def]
        exact (eval₂_hom (algebraMap E (HahnSeries ℝ κ)) ⟨z, hzE⟩ (p := P)).symm ▸ rfl
      rw [pow_zero, mul_one, taylor_coeff_zero, he]
      exact le_mul_of_one_le_left zero_le (one_le_pow₀ hμ.le)
    · simp
  let ι := algebraMap E (HahnSeries ℝ κ)
  let s : Finset (HahnSeries ℝ κ) := F.biUnion fun P => (P.map ι).roots.toFinset
  have hs : ∀ ς ∈ s, ς ≠ z ∧ IsIntegral E ς ∧
      Module.finrank E (IntermediateField.adjoin E {ς}) < p := by
    intro ς hς
    obtain ⟨P, hP, hςP⟩ := Finset.mem_biUnion.1 hς
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hςP
    rw [Multiset.mem_toFinset, mem_roots_map_of_injective ι.injective hP0, ← aeval_def] at hςP
    have hint : IsIntegral E ς := IsAlgebraic.isIntegral ⟨P, hP0, hςP⟩
    refine ⟨?_, hint, ?_⟩
    · rintro rfl
      exact aeval_ne_zero_of_pow_mem p hz hzE hP0 (hF P hP) hςP
    · rw [IntermediateField.adjoin.finrank hint]
      exact (natDegree_le_of_dvd (minpoly.dvd E ς hςP) hP0).trans_lt (hF P hP)
  obtain ⟨h, hh⟩ := exists_absVal_sub_le_of_pow_mem p hz s hs hμ
  refine ⟨h, fun P hP j => ?_⟩
  by_cases hP0 : P = 0
  · simp [hP0]
  have hcard : Multiset.card (P.map ι).roots = (P.map ι).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  set c := (P.map ι).leadingCoeff
  set R := (P.map ι).roots with hR
  have hRs : ∀ ς ∈ R, ς ∈ s := fun ς hς =>
    Finset.mem_biUnion.2 ⟨P, hP, Multiset.mem_toFinset.2 hς⟩
  have heval : aeval z P = c * (R.map fun ς => z - ς).prod := by
    rw [aeval_def, ← eval_map, ← hprod, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have htay : (taylor h P).map ι =
      C c * ((R.map fun ς => ς - (h : HahnSeries ℝ κ)).map fun x => X - C x).prod := by
    have hm := map_multiset_prod (taylorAlgHom (h : HahnSeries ℝ κ)) (R.map fun ς => X - C ς)
    simp only [taylorAlgHom_apply] at hm
    rw [map_taylor, ← hprod, taylor_mul, taylor_C, IntermediateField.algebraMap_apply, hm,
      Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun ς _ => ?_
    simp only [Function.comp_apply, map_sub, taylor_X, taylor_C]
    ring
  have hmax : ∀ ς ∈ R, max (absVal (z - (h : HahnSeries ℝ κ)))
      (absVal (ς - (h : HahnSeries ℝ κ))) ≤ μ * absVal (z - ς) := by
    intro ς hς
    have h1 := hh ς (hRs ς hς)
    refine max_le h1 ?_
    calc absVal (ς - (h : HahnSeries ℝ κ))
        = absVal ((ς - z) + (z - (h : HahnSeries ℝ κ))) := by rw [sub_add_sub_cancel]
      _ ≤ max (absVal (ς - z)) (absVal (z - (h : HahnSeries ℝ κ))) := Valuation.map_add _ _ _
      _ ≤ μ * absVal (z - ς) := max_le (by
          rw [Valuation.map_sub_swap]
          exact le_mul_of_one_le_left zero_le hμ.le) h1
  have hdegR : Multiset.card R = P.natDegree := by rw [hR, hcard, natDegree_map]
  calc absVal ((taylor h P).coeff j : HahnSeries ℝ κ) * absVal (z - (h : HahnSeries ℝ κ)) ^ j
      = absVal (((taylor h P).map ι).coeff j) * absVal (z - (h : HahnSeries ℝ κ)) ^ j := by
        rw [coeff_map]
        rfl
    _ ≤ absVal c * ((R.map fun ς => ς - (h : HahnSeries ℝ κ)).map
          fun x => max (absVal (z - (h : HahnSeries ℝ κ))) (absVal x)).prod := by
        rw [htay]
        exact absVal_coeff_C_mul_prod_mul_pow_le c _ _ j
    _ ≤ absVal c * (R.map fun ς => μ * absVal (z - ς)).prod := by
        rw [Multiset.map_map]
        exact mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ hmax)
    _ = μ ^ P.natDegree * absVal (aeval z P) := by
        rw [heval, Valuation.map_mul, map_multiset_prod, Multiset.prod_map_mul,
          Multiset.map_const', Multiset.prod_replicate, hdegR, Multiset.map_map]
        simp only [Function.comp_def]
        ring

end Taylor

end Singularity.Monomialization
