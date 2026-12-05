/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FrameNormalization

/-!
# The classification of frame suprema: the value algebra and the combinatorial core

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4. It formalizes the value algebra and the combinatorial core of Section 9.35 of the handbook (the classification of frame suprema and the twisted coordinate), and it uses the frames of `Singularity.T5FrameSuprema` and the weights of `Singularity.T5DominantCounterexample`.

The valuation is an abstract additive valuation `ν : AddValuation Ω (WithTop ℝ)` on an algebraically closed field `Ω` of characteristic `p`: a smaller value means that the element is farther from `0`. A frame `(B, L, W)` with the distance `λ` is `IsFrame ν B L W lam`. The weight `w_i(F) = ν(F^[i](W)) + iλ` is `weight ν lam W F i`, and `M(F)` is `dominantSet ν lam W F`.

## Main results

* **The strict bound (Str).** `val_eval_lt_minWeight`: in a frame, each nonconstant `Q ∈ B[X]` has `ν(Q(W)) < μ_Q`. The proof factors `Q` over `Ω` and uses the algebraic point test of the frame for each root (`taylor_prod_bound`, `val_eval_lt_weight`).
* **Lemma 9.35.2.** `val_eval_sub_pow_lt`: for `U ∈ B[X]`, `c ∈ L` and `i ≥ 1` with `p ∤ i` and `w_i(U)` finite, `ν(U(W) - c ^ p) < w_i(U)`. `nsmul_val_sub_lt` and `nsmul_le_weight` give the forms with `η ^ p = U(W)`: `p ν(η - c) < w_i(U)` and `p dist(η, N) ≤ w_i(U)` for `N ≤ L`.
* **Theorem 9.35.15 (the `γ` criterion).** `val_add_lt` is the bound (I): `ν(η + a₁) < ν(b) + pλ`. `nsmul_dist_le` and `gamma_nonneg` are part 1: `γ₁ = ν(a) + λ₁ - p δ₂ ≥ 0`. `gamma_add_pos` is part 2: if `ξ₂ ≥ χ₂` and `ξ₁ ≥ χ₁`, then `γ₁ + γ₂ > 0`. `not_double_obstruction`: `γ₁ = γ₂ = 0` and both obstructions do not hold together.
* **Lemma 9.35.16 (parity).** For `η ^ p = w + o` with the support split `ParitySplit`, `nsmul_dist_eq_min` gives `p dist(η, N) = min(dist(w, N ^ p), ν(o))`, `dist_attained_iff` gives the attainment, and `nsmul_dist_eq_of_not_attained` the unattained case. `oddWeightLowerBound_of_parity` turns the parity count into the lower bound of Theorem 9.35.20.
* **Theorems 9.35.20 and 9.35.21.** `nsmul_dist_eq`: if `δ₂ = dist(η, N₁)` is finite and not attained and the lower bound `OddWeightLowerBound` holds, then `a ≠ 0`, `p δ₂ = ν(a) + λ₁` and `dist(η, N₂) = δ₂`. `not_double_unattained`: two unattained distances with these lower bounds do not give a double obstruction. This is also the core of Theorem 9.35.17.
* **Proposition 9.35.26.** `weight_lt_weight_add`: if `F^[i + j] ≠ 0`, `0 < j` and `p ∤ binom(i + j, i)`, then `w_i(F) < w_{i + j}(F)`. `weight_one_lt_weight_natDegree`: `w₁(F) < w_d(F)` if `p ∤ d` and `d > 1`. `mem_dominantSet_eq_pow`: `M(F)` consists of powers of `p` (part 1). `dominantSet_C_mul_X_pow`: `M(c X ^ (p ^ e m)) = {p ^ e}` for `p ∤ m` (part 2). The theorem of Lucas enters through `choose_pow_mul_modEq` and `dvd_choose_pow_mul`.
* **Lemma 9.35.30.** For `F_a = A + c X + B X ^ p` (`linPoly p A c B`) and `j < p`: `hasseDeriv_linPoly_pow_of_lt` and `hasseDeriv_p_linPoly_pow` are part 1, `hasseDeriv_sum_pow_mul_linPoly` is part 2, and `eval_sum_pow_mul_linPoly` is part 3.

## The choices

* The frame axioms that are not in Lean are the fields of `IsFrame` of `Singularity.T5FrameSuprema`.
* Theorem 9.35.15 is stated for two abstract frames `(B₂, N₂, t₁)` and `(N₁, N₂, t₂)` and for the coefficients of the handbook. The numbers `δ₁` and `δ₂` in part 2 are any real numbers, so the statement also holds when they are not the distances.
* Lemma 9.35.16 is stated for an abstract split `η ^ p = w + o`. The fact that the Frobenius images have their support in `pΓ` in the Hahn field is the named proposition `ParitySplit`.
* The lower bound of Theorem 9.35.20 is the named proposition `OddWeightLowerBound`. Its proof in the handbook uses the accumulation points of Hahn series of Lemma 9.35.19.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* `ParitySplit` and `OddWeightLowerBound` are not derived here from Setting H. They need the Hahn field `H`, the support of its elements and Lemma 9.35.19. `Singularity.T5SettingH` proves them in Setting H (`paritySplit`, `oddWeightLowerBound_settingH`).
* Theorems 9.35.17 and 9.35.18 in the data (S2): the attained case needs Lemma 9.35.6 and the ramification of a class, and Theorem 9.35.18 needs Theorem 9.35.4 and Theorem 9.28.27. Only the unattained core is here (`not_double_unattained`).
* Lemma 9.35.25 is not formalized. Its part 1 needs Hensel's lemma for the Artin-Schreier map (Lemma 4.2.19 of the handbook), and its choice of `b` needs the algebraic point test for all the Hasse derivatives at once.
* The parts of Section 9.35 that are not in the list above are not formalized.

## References

* The handbook, Volume 9, Section 9.35 (Lemma 9.35.2, Theorem 9.35.15, Lemma 9.35.16, Theorems 9.35.17, 9.35.20 and 9.35.21, Proposition 9.35.26, Lemma 9.35.30), Section 9.26 (Proposition 9.26.18) and Section 9.28.
* The fifth, sixth and seventh research notes on the dominant index question, and their referee reports.
* The plan of Target T5 (issue #678).
-/

open Polynomial

namespace Singularity

namespace T5FrameClassification

open T5DominantCounterexample T5FrameSuprema

/-! ### Real numbers and the scalar multiples -/

section WithTopReal

theorem coe_lt_add_coe_iff (a b : ℝ) (x : WithTop ℝ) :
    (a : WithTop ℝ) < x + b ↔ ((a - b : ℝ) : WithTop ℝ) < x := by
  induction x using WithTop.recTopCoe with
  | top =>
    rw [WithTop.top_add]
    exact iff_of_true (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)
  | coe r =>
    rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

theorem nsmul_le_coe_iff {p : ℕ} (hp : 0 < p) (x : WithTop ℝ) (r : ℝ) :
    p • x ≤ (r : WithTop ℝ) ↔ x ≤ ((r / p : ℝ) : WithTop ℝ) := by
  induction x using WithTop.recTopCoe with
  | top => simp [nsmul_top_eq hp.ne']
  | coe s =>
    rw [← coe_mul_eq_nsmul, WithTop.coe_le_coe, WithTop.coe_le_coe,
      le_div_iff₀ (Nat.cast_pos.2 hp), mul_comm]

theorem nsmul_lt_coe_iff {p : ℕ} (hp : 0 < p) (x : WithTop ℝ) (r : ℝ) :
    p • x < (r : WithTop ℝ) ↔ x < ((r / p : ℝ) : WithTop ℝ) := by
  induction x using WithTop.recTopCoe with
  | top => simp [nsmul_top_eq hp.ne']
  | coe s =>
    rw [← coe_mul_eq_nsmul, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
      lt_div_iff₀ (Nat.cast_pos.2 hp), mul_comm]

theorem lt_of_nsmul_lt_nsmul {p : ℕ} {x y : WithTop ℝ} (h : p • x < p • y) : x < y :=
  lt_of_not_ge fun hyx => absurd (nsmul_le_nsmul_of_le hyx p) (not_le.2 h)

/-- If `p • x ≤ r` for each `x ∈ S` and `δ` is the least upper bound of `S`, then `p • δ ≤ r`. -/
theorem nsmul_isLUB_le {p : ℕ} (hp : 0 < p) {S : Set (WithTop ℝ)} {δ : WithTop ℝ}
    (hδ : IsLUB S δ) {r : WithTop ℝ} (h : ∀ x ∈ S, p • x ≤ r) : p • δ ≤ r := by
  induction r using WithTop.recTopCoe with
  | top => exact le_top
  | coe r =>
    rw [nsmul_le_coe_iff hp]
    exact hδ.2 fun x hx => (nsmul_le_coe_iff hp x r).1 (h x hx)

end WithTopReal

/-! ### The strict bound (Str) -/

section Str

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)}

/-- **The root bound, the monic case.** Let `P = ∏ (X - z)` over a multiset of points `z` with `ν(W - z) < λ`. Then `ν(P(W)) < w_i(P)` for each `i ≥ 1`. The proof is an induction on the factors, with the Taylor expansion of `P` at `W`. -/
theorem taylor_prod_bound (m : Multiset Ω) {W : Ω} {lam : ℝ} (hm : ∀ z ∈ m, ν (W - z) < lam) :
    ∃ r : ℝ, ν ((taylor W (m.map fun z => X - C z).prod).coeff 0) = r ∧
      ∀ i : ℕ, 1 ≤ i → ((r - i * lam : ℝ) : WithTop ℝ) <
        ν ((taylor W (m.map fun z => X - C z).prod).coeff i) := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun i hi => ?_⟩
    · simp
    · rw [Multiset.map_zero, Multiset.prod_zero, taylor_one, coeff_C_of_ne_zero (by omega),
        AddValuation.map_zero]
      exact WithTop.coe_lt_top _
  | cons z m ih =>
    obtain ⟨r, hr, hi⟩ := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
    have hz := hm z (Multiset.mem_cons_self z m)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hz)
    rw [← hs, WithTop.coe_lt_coe] at hz
    have htay : taylor W ((m.map fun z => X - C z).prod * (X - C z)) =
        taylor W (m.map fun z => X - C z).prod * (X + C (W - z)) := by
      rw [taylor_mul, map_sub, taylor_X, taylor_C, C_sub]
      ring
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, htay]
    set T := taylor W (m.map fun z => X - C z).prod
    refine ⟨r + s, ?_, fun i hi1 => ?_⟩
    · rw [mul_coeff_zero, AddValuation.map_mul, hr, coeff_add, coeff_X_zero, coeff_C_zero,
        zero_add, ← hs, WithTop.coe_add]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hcoeff : (T * (X + C (W - z))).coeff (j + 1) = T.coeff j + T.coeff (j + 1) * (W - z) := by
      rw [mul_add, coeff_add, coeff_mul_X, coeff_mul_C]
    rw [hcoeff]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (AddValuation.map_add ν _ _)
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hr, WithTop.coe_lt_coe]
        push_cast
        linarith
      · refine lt_trans ?_ (hi j hj)
        rw [WithTop.coe_lt_coe]
        push_cast
        linarith
    · rw [AddValuation.map_mul, ← hs]
      have h2 := hi (j + 1) (by omega)
      have h3 := WithTop.add_lt_add_right (WithTop.coe_ne_top (a := s)) h2
      refine lt_of_eq_of_lt ?_ h3
      rw [← WithTop.coe_add, WithTop.coe_eq_coe]
      push_cast
      ring

/-- **The root bound.** Let `P ≠ 0` have all its roots `z` with `ν(W - z) < λ`. Then `ν(P(W)) < w_i(P)` for each `i ≥ 1`. -/
theorem val_eval_lt_weight_of_roots [IsAlgClosed Ω] {P : Polynomial Ω} (hP : P ≠ 0) {W : Ω}
    {lam : ℝ} (hroots : ∀ z ∈ P.roots, ν (W - z) < lam) {i : ℕ} (hi : 1 ≤ i) :
    ν (P.eval W) < weight ν lam W P i := by
  obtain ⟨r, hr, hlt⟩ := taylor_prod_bound P.roots hroots
  have hP' := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have hlc : ν P.leadingCoeff ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact leadingCoeff_ne_zero.2 hP
  rw [← hP', weight_C_mul, eval_mul, eval_C, AddValuation.map_mul]
  refine WithTop.add_lt_add_left hlc ?_
  rw [weight, ← taylor_coeff, ← taylor_coeff_zero, hr, coe_lt_add_coe_iff]
  exact hlt i hi

variable {B L : Subfield Ω} {W : Ω} {lam : ℝ}

/-- **(Str), the weightwise form.** In a frame, `ν(P(W)) < w_i(P)` for each nonzero `P ∈ B[X]` and each `i ≥ 1`. -/
theorem val_eval_lt_weight [IsAlgClosed Ω] (hF : IsFrame ν B L W lam) {P : Polynomial Ω}
    (hP : P ∈ coeffs B) (hP0 : P ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    ν (P.eval W) < weight ν lam W P i :=
  val_eval_lt_weight_of_roots hP0
    (fun z hz => hF.apt z ⟨P, hP, hP0, ((mem_roots hP0).1 hz).eq_zero⟩) hi

/-- **(Str).** In a frame, `ν(Q(W)) < μ_Q` for each nonconstant `Q ∈ B[X]`. -/
theorem val_eval_lt_minWeight [IsAlgClosed Ω] (hF : IsFrame ν B L W lam) {Q : Polynomial Ω}
    (hQ : Q ∈ coeffs B) (hdeg : 0 < Q.natDegree) : ν (Q.eval W) < minWeight ν lam W Q := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hdeg
  have h1 := val_eval_lt_weight hF hQ hQ0 le_rfl
  rw [minWeight, Finset.lt_inf_iff (lt_top_of_lt h1)]
  exact fun i hi => val_eval_lt_weight hF hQ hQ0 (Finset.mem_Icc.1 hi).1

/-- In a frame, `ν(W) < λ`: the point `0` is algebraic over `B`. -/
theorem val_lt_of_isFrame (hF : IsFrame ν B L W lam) : ν W < lam := by
  have := hF.apt 0 ⟨X, X_mem_coeffs B, X_ne_zero, eval_X⟩
  rwa [sub_zero] at this

end Str

theorem weight_zero {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {lam : ℝ} {W : Ω}
    (i : ℕ) : weight ν lam W 0 i = ⊤ := by
  rw [weight, map_zero, eval_zero, AddValuation.map_zero, WithTop.top_add]

/-! ### Lemma 9.35.2 -/

section OddWeights

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

omit [IsAlgClosed Ω] in
/-- The weights of `U - C ^ p` at the indices prime to `p` are the weights of `U` (fact (HD1)). -/
theorem weight_sub_pow_of_not_dvd (U G : Polynomial Ω) {i : ℕ} (hpi : ¬ p ∣ i) :
    weight ν lam W (U - G ^ p) i = weight ν lam W U i := by
  rw [weight, weight, map_sub, eval_sub, eval_hasseDeriv_pow_char, ite_eq_right hpi, sub_zero]

/-- **Lemma 9.35.2.** Let `(B, L, W)` be a frame, `U ∈ B[X]` and `c ∈ L`. For each index `i ≥ 1` with `p ∤ i` and `w_i(U)` finite, `ν(U(W) - c ^ p) < w_i(U)`. So `ν(U(W) - c ^ p) < m`, where `m` is the least weight of `U` at an index prime to `p`. -/
theorem val_eval_sub_pow_lt (hF : IsFrame ν B L W lam) {U : Polynomial Ω} (hU : U ∈ coeffs B)
    {c : Ω} (hc : c ∈ L) {i : ℕ} (hi : 1 ≤ i) (hpi : ¬ p ∣ i) (hw : weight ν lam W U i ≠ ⊤) :
    ν (U.eval W - c ^ p) < weight ν lam W U i := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hw
  obtain ⟨G, hG, hGv⟩ := hF.dense c hc (m / p)
  have hwQ := weight_sub_pow_of_not_dvd (ν := ν) (lam := lam) (W := W) U G hpi
  have hQ0 : U - G ^ p ≠ 0 := fun h0 => hw (by rw [← hwQ, h0, weight_zero])
  have hstr := val_eval_lt_weight hF (sub_mem hU (pow_mem hG p)) hQ0 hi
  rw [hwQ] at hstr
  have hsplit : U.eval W - c ^ p = (U - G ^ p).eval W + (G.eval W - c) ^ p := by
    rw [sub_pow_char, eval_sub, eval_pow]
    ring
  have hbig : weight ν lam W U i < ν ((G.eval W - c) ^ p) := by
    rw [AddValuation.map_pow, AddValuation.map_sub_swap, ← hm]
    have h := nsmul_lt_nsmul_of_lt hGv hp.out.ne_zero
    rwa [← coe_mul_eq_nsmul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.out.ne_zero)] at h
  rw [hsplit, AddValuation.map_add_eq_of_lt_left ν (hstr.trans hbig)]
  exact hstr

/-- **Lemma 9.35.2, the `p`-th root form.** If `η ^ p = U(W)`, then `p ν(η - c) < w_i(U)` for each `c ∈ L`. -/
theorem nsmul_val_sub_lt (hF : IsFrame ν B L W lam) {U : Polynomial Ω} (hU : U ∈ coeffs B)
    {η : Ω} (hη : η ^ p = U.eval W) {c : Ω} (hc : c ∈ L) {i : ℕ} (hi : 1 ≤ i) (hpi : ¬ p ∣ i)
    (hw : weight ν lam W U i ≠ ⊤) : p • ν (η - c) < weight ν lam W U i := by
  rw [← AddValuation.map_pow, sub_pow_char, hη]
  exact val_eval_sub_pow_lt hF hU hc hi hpi hw

/-- **Lemma 9.35.2, the distance.** If `η ^ p = U(W)`, `N ≤ L` and `δ = dist(η, N)`, then `p δ ≤ w_i(U)` for each `i ≥ 1` with `p ∤ i`. With `N = L` this is `p dist(ϑ, L) ≤ m`. -/
theorem nsmul_le_weight (hF : IsFrame ν B L W lam) {U : Polynomial Ω} (hU : U ∈ coeffs B)
    {η : Ω} (hη : η ^ p = U.eval W) {N : Subfield Ω} (hN : N ≤ L) {δ : WithTop ℝ}
    (hδ : IsLUB (valSet ν N η) δ) {i : ℕ} (hi : 1 ≤ i) (hpi : ¬ p ∣ i) :
    p • δ ≤ weight ν lam W U i := by
  by_cases hw : weight ν lam W U i = ⊤
  · rw [hw]
    exact le_top
  refine nsmul_isLUB_le hp.out.pos hδ ?_
  rintro x ⟨c, hc, rfl⟩
  exact (nsmul_val_sub_lt hF hU hη (hN hc) hi hpi hw).le

end OddWeights

/-! ### Theorem 9.35.15, the `γ` criterion -/

section Gamma

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ}

/-- The polynomial `h + a X + e X ^ p`. -/
noncomputable def linPoly (p : ℕ) (h a e : Ω) : Polynomial Ω :=
  C h + C a * X + C e * X ^ p

theorem eval_linPoly (h a e x : Ω) : (linPoly p h a e).eval x = h + a * x + e * x ^ p := by
  simp [linPoly]

theorem linPoly_mem_coeffs {B : Subfield Ω} {h a e : Ω} (hh : h ∈ B) (ha : a ∈ B) (he : e ∈ B) :
    linPoly p h a e ∈ coeffs B :=
  add_mem (add_mem (C_mem_coeffs hh) (mul_mem (C_mem_coeffs ha) (X_mem_coeffs B)))
    (mul_mem (C_mem_coeffs he) (pow_mem (X_mem_coeffs B) p))

theorem natDegree_linPoly_le (h a e : Ω) (hp1 : 1 ≤ p) : (linPoly p h a e).natDegree ≤ p := by
  unfold linPoly
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · exact (natDegree_C h).le.trans (Nat.zero_le p)
  · exact (natDegree_C_mul_le a X).trans (natDegree_X_le.trans hp1)
  · exact (natDegree_C_mul_le e _).trans (natDegree_X_pow_le p)

variable [hp : Fact p.Prime] [CharP Ω p]

omit hp in
/-- The weight of index `1` of `h + a X + e X ^ p` is `ν(a) + λ`. -/
theorem weight_linPoly_one (h a e W : Ω) (lam : ℝ) :
    weight ν lam W (linPoly p h a e) 1 = ν a + lam := by
  rw [weight, hasseDeriv_one', linPoly]
  simp [derivative_X_pow, CharP.cast_eq_zero]

omit [CharP Ω p] in
/-- The weight of index `p` of `r + c X + b X ^ p` is `ν(b) + pλ`. -/
theorem weight_linPoly_p (r c b W : Ω) (lam : ℝ) :
    weight ν lam W (linPoly p r c b) p = ν b + (((p : ℝ) * lam : ℝ) : WithTop ℝ) := by
  have h1 : (C c * X : Polynomial Ω) = monomial 1 c := by
    rw [← C_mul_X_pow_eq_monomial, pow_one]
  have h2 : (C b * X ^ p : Polynomial Ω) = monomial p b := C_mul_X_pow_eq_monomial
  rw [weight, linPoly, map_add, map_add, hasseDeriv_C (r := r) (hk := hp.out.pos), h1, h2,
    hasseDeriv_monomial, hasseDeriv_monomial, Nat.choose_eq_zero_of_lt hp.out.one_lt,
    Nat.choose_self, Nat.sub_self]
  simp

variable [IsAlgClosed Ω] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

/-- **The bound (I) of Theorem 9.35.15.** Let `(B, L, W)` be a frame, `η ^ p = h + a W + e W ^ p` and `a₁ = r + c W + b W ^ p` with `h, a, e, r, c, b ∈ B` and `b ≠ 0`. Then `ν(η + a₁) < ν(b) + pλ`. The proof applies (Str) to `Q = U + A ^ p` at the index `p ^ 2`, where `Q(W) = (η + a₁) ^ p`. -/
theorem val_add_lt (hF : IsFrame ν B L W lam) {h a e r c b η : Ω} (hh : h ∈ B) (ha : a ∈ B)
    (he : e ∈ B) (hr : r ∈ B) (hc : c ∈ B) (hb : b ∈ B) (hb0 : b ≠ 0)
    (hη : η ^ p = h + a * W + e * W ^ p) :
    ν (η + (r + c * W + b * W ^ p)) < ν b + (((p : ℝ) * lam : ℝ) : WithTop ℝ) := by
  have hp1 := hp.out.one_lt
  have hQ : linPoly p h a e + linPoly p r c b ^ p ∈ coeffs B :=
    add_mem (linPoly_mem_coeffs hh ha he) (pow_mem (linPoly_mem_coeffs hr hc hb) p)
  have hdeg : (linPoly p h a e).natDegree < p * p :=
    (natDegree_linPoly_le h a e hp1.le).trans_lt (by nlinarith)
  have hvb : ν b ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact hb0
  obtain ⟨vb, hvb'⟩ := WithTop.ne_top_iff_exists.1 hvb
  have hwA : p • weight ν lam W (linPoly p r c b) p = (((p : ℝ) * (vb + p * lam) : ℝ) : WithTop ℝ) := by
    rw [weight_linPoly_p, ← hvb', ← WithTop.coe_add, coe_mul_eq_nsmul]
  have hwQ : weight ν lam W (linPoly p h a e + linPoly p r c b ^ p) (p * p) =
      p • weight ν lam W (linPoly p r c b) p := by
    rw [weight_add_eq_right, weight_pow_char_mul]
    rw [weight_pow_char_mul, weight_eq_top_of_natDegree_lt hdeg, hwA]
    exact WithTop.coe_lt_top _
  have hQ0 : linPoly p h a e + linPoly p r c b ^ p ≠ 0 := by
    intro h0
    rw [h0, weight_zero, hwA] at hwQ
    exact WithTop.coe_ne_top hwQ.symm
  have hstr := val_eval_lt_weight hF hQ hQ0 (i := p * p) (Nat.one_le_iff_ne_zero.2
    (mul_ne_zero hp.out.ne_zero hp.out.ne_zero))
  rw [hwQ, eval_add, eval_pow, eval_linPoly, eval_linPoly, ← hη, ← add_pow_char,
    AddValuation.map_pow] at hstr
  refine lt_of_nsmul_lt_nsmul (p := p) (hstr.trans_eq ?_)
  rw [weight_linPoly_p]

variable {B₂ N₁ N₂ : Subfield Ω} {t₁ t₂ : Ω} {lam₁ lam₂ : ℝ}

/-- **Theorem 9.35.15, part 1** (and the upper bound of Theorem 9.35.20). In the frame `F₁ = (B₂, N₂, t₁)`, let `η ^ p = u = h + a t₁ + e t₁ ^ p` with `h, a, e ∈ B₂`, let `N₁ ≤ N₂` and `δ₂ = dist(η, N₁)`. Then `p δ₂ ≤ ν(a) + lam₁`, that is, `γ₁ ≥ 0`. This is Lemma 9.35.2 in `F₁` with `U = h + a X + e X ^ p`. -/
theorem nsmul_dist_le (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hN : N₁ ≤ N₂) {h a e η : Ω} (hh : h ∈ B₂)
    (ha : a ∈ B₂) (he : e ∈ B₂) (hη : η ^ p = h + a * t₁ + e * t₁ ^ p) {δ₂ : WithTop ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η) δ₂) : p • δ₂ ≤ ν a + lam₁ := by
  have := nsmul_le_weight hF₁ (linPoly_mem_coeffs (p := p) hh ha he)
    (by rw [eval_linPoly]; exact hη) hN hδ₂ le_rfl hp.out.prime.not_dvd_one
  rwa [weight_linPoly_one] at this

/-- **Theorem 9.35.15, part 1, with real numbers.** `γ₁ = ν(a) + lam₁ - p δ₂ ≥ 0`. -/
theorem gamma_nonneg (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hN : N₁ ≤ N₂) {h a e η : Ω} (hh : h ∈ B₂)
    (ha : a ∈ B₂) (he : e ∈ B₂) (hη : η ^ p = h + a * t₁ + e * t₁ ^ p) {va δ₂ : ℝ}
    (hva : ν a = va) (hδ₂ : IsLUB (valSet ν N₁ η) (δ₂ : WithTop ℝ)) :
    0 ≤ va + lam₁ - p * δ₂ := by
  have := nsmul_dist_le hF₁ hN hh ha he hη hδ₂
  rw [hva, ← coe_mul_eq_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe] at this
  linarith

/-- **Theorem 9.35.15, part 2 (the `γ` criterion).** Let `F₁ = (B₂, N₂, t₁)` and `F₂ = (N₁, N₂, t₂)` be frames. In `F₂` the representative has `u = h + a t₁ + e t₁ ^ p = η₂ ^ p` and `a₁ = r + c t₁ + b t₁ ^ p` with `h, e, r, c ∈ B₂`, and in `F₁` it has `u' = h' + b t₂ + e' t₂ ^ p = η₁ ^ p` and `a'₁ = r' + c' t₂ + a t₂ ^ p` with `h', e', r', c' ∈ N₁`, where `a, b ∈ N₁ ∩ B₂` are not `0`. If `ξ₂ ≥ χ₂` and `ξ₁ ≥ χ₁` for real numbers `δ₂` and `δ₁`, then `γ₁ + γ₂ > 0`. The numbers `δ₁` and `δ₂` need not be the distances here, and the signs of `χ₁` and `χ₂` do not matter. -/
theorem gamma_add_pos (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) {a b : Ω}
    {va vb : ℝ} (hva : ν a = va) (hvb : ν b = vb) (ha₁ : a ∈ B₂) (hb₁ : b ∈ B₂) (ha₂ : a ∈ N₁)
    (hb₂ : b ∈ N₁) {h e r c η₂ : Ω} (hh : h ∈ B₂) (he : e ∈ B₂) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p) {h' e' r' c' η₁ : Ω} (hh' : h' ∈ N₁) (he' : e' ∈ N₁)
    (hr' : r' ∈ N₁) (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) {δ₁ δ₂ : ℝ}
    (hξ₂ : p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂)
    (hξ₁ : p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁) :
    0 < (va + lam₁ - p * δ₂) + (vb + lam₂ - p * δ₁) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hva
    exact WithTop.top_ne_coe hva
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at hvb
    exact WithTop.top_ne_coe hvb
  have hI := val_add_lt hF₁ hh ha₁ he hr hc hb₁ hb0 hη₂
  have hII := val_add_lt hF₂ hh' hb₂ he' hr' hc' ha₂ ha0 hη₁
  rw [hvb, ← WithTop.coe_add] at hI
  rw [hva, ← WithTop.coe_add] at hII
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hI)
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hII)
  rw [← hs₂, WithTop.coe_lt_coe] at hI
  rw [← hs₁, WithTop.coe_lt_coe] at hII
  rw [← hs₂, nsmul_coe_add, ← WithTop.coe_add, WithTop.coe_le_coe, mul_add] at hξ₂
  rw [← hs₁, nsmul_coe_add, ← WithTop.coe_add, WithTop.coe_le_coe, mul_add] at hξ₁
  linarith

/-- **No double obstruction with `γ₁ = γ₂ = 0`** (the core of Theorems 9.35.17 and 9.35.21). In the setting of `gamma_add_pos`, the equalities `p δ₂ = ν(a) + lam₁` and `p δ₁ = ν(b) + lam₂` exclude `ξ₂ ≥ χ₂` and `ξ₁ ≥ χ₁` at once. -/
theorem not_double_obstruction (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂)
    {a b : Ω} {va vb : ℝ} (hva : ν a = va) (hvb : ν b = vb) (ha₁ : a ∈ B₂) (hb₁ : b ∈ B₂)
    (ha₂ : a ∈ N₁) (hb₂ : b ∈ N₁) {h e r c η₂ : Ω} (hh : h ∈ B₂) (he : e ∈ B₂) (hr : r ∈ B₂)
    (hc : c ∈ B₂) (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p) {h' e' r' c' η₁ : Ω} (hh' : h' ∈ N₁)
    (he' : e' ∈ N₁) (hr' : r' ∈ N₁) (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p)
    {δ₁ δ₂ : ℝ} (hγ₁ : p * δ₂ = va + lam₁) (hγ₂ : p * δ₁ = vb + lam₂)
    (hξ₂ : p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂)
    (hξ₁ : p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁) : False := by
  have := gamma_add_pos hF₁ hF₂ hva hvb ha₁ hb₁ ha₂ hb₂ hh he hr hc hη₂ hh' he' hr' hc' hη₁ hξ₂ hξ₁
  linarith

end Gamma

/-! ### Theorems 9.35.20 and 9.35.21 -/

section Unattained

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ}

/-- **The lower bound of Theorem 9.35.20, as a proposition.** For a finite distance `δ = dist(η, N)` that is not attained, `κ ≤ p δ`. In Setting H of Section 3.60 of the handbook, with `η ^ p = h + a t₁ + e t₁ ^ p`, coefficients in `h(K₀)` and `N = N₁`, the handbook proves it with `κ = ν(a) + lam₁` from the accumulation points of Hahn series (Lemma 9.35.19, parts 2 to 5). This is a definition of a proposition, not an axiom. -/
def OddWeightLowerBound (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (N : Subfield Ω) (η : Ω)
    (κ : WithTop ℝ) : Prop :=
  ∀ δ : ℝ, IsLUB (valSet ν N η) (δ : WithTop ℝ) → (∀ c ∈ N, ν (η - c) ≠ δ) →
    κ ≤ p • (δ : WithTop ℝ)

variable [hp : Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] {B₂ N₁ N₂ : Subfield Ω} {t₁ t₂ : Ω}
  {lam₁ lam₂ : ℝ}

/-- **Theorem 9.35.20, from its lower bound.** In the frame `F₁ = (B₂, N₂, t₁)`, let `η ^ p = h + a t₁ + e t₁ ^ p` with `h, a, e ∈ B₂`, `N₁ ≤ N₂`, and let `δ₂ = dist(η, N₁)` be finite and not attained. If the lower bound `ν(a) + lam₁ ≤ p δ₂` holds, then `a ≠ 0`, `p δ₂ = ν(a) + lam₁` (so `γ₁ = 0`), and `dist(η, N₂) = δ₂`. The upper bound is Lemma 9.35.2. -/
theorem nsmul_dist_eq (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hN : N₁ ≤ N₂) {h a e η : Ω} (hh : h ∈ B₂)
    (ha : a ∈ B₂) (he : e ∈ B₂) (hη : η ^ p = h + a * t₁ + e * t₁ ^ p) {δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η) (δ₂ : WithTop ℝ)) (hna : ∀ c ∈ N₁, ν (η - c) ≠ δ₂)
    (hlb : OddWeightLowerBound ν p N₁ η (ν a + lam₁)) :
    a ≠ 0 ∧ p • (δ₂ : WithTop ℝ) = ν a + lam₁ ∧ IsLUB (valSet ν N₂ η) (δ₂ : WithTop ℝ) := by
  have heq := le_antisymm (nsmul_dist_le hF₁ hN hh ha he hη hδ₂) (hlb δ₂ hδ₂ hna)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero, WithTop.top_add, ← coe_mul_eq_nsmul] at heq
    exact WithTop.coe_ne_top heq
  refine ⟨ha0, heq, ⟨?_, fun y hy => hδ₂.2 ?_⟩⟩
  swap
  · rintro x ⟨c, hc, hx⟩
    exact hy ⟨c, hN hc, hx⟩
  rintro x ⟨c, hc, rfl⟩
  have hw : weight ν lam₁ t₁ (linPoly p h a e) 1 ≠ ⊤ := by
    rw [weight_linPoly_one, ← heq, ← coe_mul_eq_nsmul]
    exact WithTop.coe_ne_top
  have := nsmul_val_sub_lt hF₁ (linPoly_mem_coeffs (p := p) hh ha he) (by rw [eval_linPoly]; exact hη) hc
    le_rfl hp.out.prime.not_dvd_one hw
  rw [weight_linPoly_one, ← heq] at this
  exact (lt_of_nsmul_lt_nsmul this).le

/-- **Theorem 9.35.21, from the lower bounds of Theorem 9.35.20.** Let `F₁ = (B₂, N₂, t₁)` and `F₂ = (N₁, N₂, t₂)` be frames with `N₁, B₂ ≤ N₂`, and take the data of `gamma_add_pos`. If `δ₂ = dist(η₂, N₁)` and `δ₁ = dist(η₁, B₂)` are finite and not attained and the lower bounds of Theorem 9.35.20 hold for them, then `ξ₂ ≥ χ₂` and `ξ₁ ≥ χ₁` do not both hold. So the element is not a double unattained obstruction. -/
theorem not_double_unattained (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂)
    (hN₁ : N₁ ≤ N₂) (hB₂ : B₂ ≤ N₂) {a b : Ω} (ha₁ : a ∈ B₂) (hb₁ : b ∈ B₂) (ha₂ : a ∈ N₁)
    (hb₂ : b ∈ N₁) {h e r c η₂ : Ω} (hh : h ∈ B₂) (he : e ∈ B₂) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p) {h' e' r' c' η₁ : Ω} (hh' : h' ∈ N₁) (he' : e' ∈ N₁)
    (hr' : r' ∈ N₁) (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) {δ₁ δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hna₂ : ∀ c ∈ N₁, ν (η₂ - c) ≠ δ₂)
    (hlb₂ : OddWeightLowerBound ν p N₁ η₂ (ν a + lam₁))
    (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ)) (hna₁ : ∀ c ∈ B₂, ν (η₁ - c) ≠ δ₁)
    (hlb₁ : OddWeightLowerBound ν p B₂ η₁ (ν b + lam₂))
    (hξ₂ : p • ((δ₂ : WithTop ℝ) + lam₂) ≤ ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂)
    (hξ₁ : p • ((δ₁ : WithTop ℝ) + lam₁) ≤ ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁) : False := by
  obtain ⟨ha0, heq₂, -⟩ := nsmul_dist_eq hF₁ hN₁ hh ha₁ he hη₂ hδ₂ hna₂ hlb₂
  obtain ⟨hb0, heq₁, -⟩ := nsmul_dist_eq hF₂ hB₂ hh' hb₂ he' hη₁ hδ₁ hna₁ hlb₁
  obtain ⟨va, hva⟩ := WithTop.ne_top_iff_exists.1 (by rwa [Ne, AddValuation.top_iff] : ν a ≠ ⊤)
  obtain ⟨vb, hvb⟩ := WithTop.ne_top_iff_exists.1 (by rwa [Ne, AddValuation.top_iff] : ν b ≠ ⊤)
  rw [← hva, ← coe_mul_eq_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe] at heq₂
  rw [← hvb, ← coe_mul_eq_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe] at heq₁
  exact not_double_obstruction hF₁ hF₂ hva.symm hvb.symm ha₁ hb₁ ha₂ hb₂ hh he hr hc hη₂ hh' he'
    hr' hc' hη₁ heq₂ heq₁ hξ₂ hξ₁

end Unattained

/-! ### Lemma 9.35.16, the parity split -/

section Parity

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ}

/-- The values `ν(w - c ^ p)` for `c ∈ N`. The least upper bound of this set is the distance `dist(w, N ^ p)` of Lemma 9.35.16. -/
def powDistSet (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (N : Subfield Ω) (w : Ω) :
    Set (WithTop ℝ) :=
  {γ | ∃ c ∈ N, ν (w - c ^ p) = γ}

/-- **The support split of Lemma 9.35.16, as a proposition.** For each `c ∈ N`, `ν(w + o - c ^ p) = min(ν(w - c ^ p), ν(o))`. In the Hahn field `H` of Section 3.60, with `w = u_ev` supported in `pΓ` and `o = u_od` supported outside `pΓ`, this holds because `c ^ p` has its support in `pΓ`. This is a definition of a proposition, not an axiom. -/
def ParitySplit (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (N : Subfield Ω) (w o : Ω) : Prop :=
  ∀ c ∈ N, ν (w + o - c ^ p) = min (ν (w - c ^ p)) (ν o)

/-- Under the support split, `dist(w + o, N ^ p) = min(dist(w, N ^ p), ν(o))`. -/
theorem isLUB_powDistSet_add {N : Subfield Ω} {w o : Ω} (hs : ParitySplit ν p N w o)
    {D : WithTop ℝ} (hD : IsLUB (powDistSet ν p N w) D) :
    IsLUB (powDistSet ν p N (w + o)) (min D (ν o)) := by
  refine ⟨?_, fun y hy => ?_⟩
  · rintro x ⟨c, hc, rfl⟩
    rw [hs c hc]
    exact min_le_min (hD.1 ⟨c, hc, rfl⟩) le_rfl
  · by_contra hlt
    rw [not_le, lt_min_iff] at hlt
    obtain ⟨x, ⟨c, hc, rfl⟩, hx⟩ := (lt_isLUB_iff hD).1 hlt.1
    have := hy ⟨c, hc, rfl⟩
    rw [hs c hc] at this
    exact absurd this (not_le.2 (lt_min hx hlt.2))

/-- Under the support split, `dist(w + o, N ^ p)` is attained if and only if `ν(o) < dist(w, N ^ p)` or `dist(w, N ^ p)` is attained. -/
theorem exists_eq_min_iff {N : Subfield Ω} {w o : Ω} (hs : ParitySplit ν p N w o)
    {D : WithTop ℝ} (hD : IsLUB (powDistSet ν p N w) D) :
    (∃ c ∈ N, ν (w + o - c ^ p) = min D (ν o)) ↔ ν o < D ∨ ∃ c ∈ N, ν (w - c ^ p) = D := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [hs c hc] at h
    have hx : ν (w - c ^ p) ≤ D := hD.1 ⟨c, hc, rfl⟩
    by_cases hlt : ν o < D
    · exact Or.inl hlt
    · right
      refine ⟨c, hc, ?_⟩
      rw [not_lt] at hlt
      rw [min_eq_left hlt] at h
      rcases le_total (ν (w - c ^ p)) (ν o) with h' | h'
      · rwa [min_eq_left h'] at h
      · rw [min_eq_right h'] at h
        rw [← h] at hx ⊢
        exact le_antisymm hx h'
  · rintro (h | ⟨c, hc, h⟩)
    · obtain ⟨x, ⟨c, hc, rfl⟩, hx⟩ := (lt_isLUB_iff hD).1 h
      exact ⟨c, hc, by rw [hs c hc, min_eq_right hx.le, min_eq_right h.le]⟩
    · exact ⟨c, hc, by rw [hs c hc, h]⟩

variable [hp : Fact p.Prime] [CharP Ω p]

theorem val_pow_sub_pow (η c : Ω) : ν (η ^ p - c ^ p) = p • ν (η - c) := by
  rw [← sub_pow_char, AddValuation.map_pow]

/-- If `δ = dist(η, N)`, then `p δ = dist(η ^ p, N ^ p)`. -/
theorem isLUB_powDistSet_pow {N : Subfield Ω} {η : Ω} {δ : WithTop ℝ}
    (hδ : IsLUB (valSet ν N η) δ) : IsLUB (powDistSet ν p N (η ^ p)) (p • δ) := by
  refine ⟨?_, fun y hy => nsmul_isLUB_le hp.out.pos hδ ?_⟩
  · rintro x ⟨c, hc, rfl⟩
    rw [val_pow_sub_pow]
    exact nsmul_le_nsmul_of_le (hδ.1 ⟨c, hc, rfl⟩) p
  · rintro x ⟨c, hc, rfl⟩
    rw [← val_pow_sub_pow]
    exact hy ⟨c, hc, rfl⟩

/-- `dist(η, N)` is attained if and only if `dist(η ^ p, N ^ p)` is attained. -/
theorem exists_val_sub_eq_iff {N : Subfield Ω} {η : Ω} {δ : WithTop ℝ} :
    (∃ c ∈ N, ν (η - c) = δ) ↔ ∃ c ∈ N, ν (η ^ p - c ^ p) = p • δ := by
  refine ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, by rw [val_pow_sub_pow, h]⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, ?_⟩⟩
  rw [val_pow_sub_pow] at h
  exact nsmul_injective_of_ne_zero hp.out.ne_zero h

variable {N : Subfield Ω} {η w o : Ω} {δ D : WithTop ℝ}

/-- **Lemma 9.35.16, the value.** Let `η ^ p = w + o` with the support split, `δ = dist(η, N)` and `D = dist(w, N ^ p)`. Then `p δ = min(D, ν(o))`. -/
theorem nsmul_dist_eq_min (hη : η ^ p = w + o) (hs : ParitySplit ν p N w o)
    (hδ : IsLUB (valSet ν N η) δ) (hD : IsLUB (powDistSet ν p N w) D) : p • δ = min D (ν o) := by
  have h := isLUB_powDistSet_pow (p := p) hδ
  rw [hη] at h
  exact h.unique (isLUB_powDistSet_add hs hD)

/-- **Lemma 9.35.16, the attainment.** In the setting of `nsmul_dist_eq_min`, `dist(η, N)` is attained if and only if `ν(o) < D` or `D` is attained. -/
theorem dist_attained_iff (hη : η ^ p = w + o) (hs : ParitySplit ν p N w o)
    (hδ : IsLUB (valSet ν N η) δ) (hD : IsLUB (powDistSet ν p N w) D) :
    (∃ c ∈ N, ν (η - c) = δ) ↔ ν o < D ∨ ∃ c ∈ N, ν (w - c ^ p) = D := by
  rw [exists_val_sub_eq_iff (p := p), nsmul_dist_eq_min hη hs hδ hD, hη]
  exact exists_eq_min_iff hs hD

/-- **Lemma 9.35.16, the unattained case.** If `dist(η, N)` is not attained, then `D ≤ ν(o)`, `D` is not attained, and `p dist(η, N) = D`. -/
theorem nsmul_dist_eq_of_not_attained (hη : η ^ p = w + o) (hs : ParitySplit ν p N w o)
    (hδ : IsLUB (valSet ν N η) δ) (hD : IsLUB (powDistSet ν p N w) D)
    (hna : ∀ c ∈ N, ν (η - c) ≠ δ) :
    D ≤ ν o ∧ (∀ c ∈ N, ν (w - c ^ p) ≠ D) ∧ p • δ = D := by
  have hiff := dist_attained_iff hη hs hδ hD
  have hno : ¬ (∃ c ∈ N, ν (η - c) = δ) := fun ⟨c, hc, h⟩ => hna c hc h
  rw [hiff, not_or, not_lt] at hno
  refine ⟨hno.1, fun c hc h => hno.2 ⟨c, hc, h⟩, ?_⟩
  rw [nsmul_dist_eq_min hη hs hδ hD, min_eq_left hno.1]

/-- **Lemma 9.35.16 gives the lower bound of Theorem 9.35.20.** If `η ^ p = w + o` with the support split for `N`, and `κ ≤ dist(w, N ^ p)`, then `OddWeightLowerBound ν p N η κ` holds. -/
theorem oddWeightLowerBound_of_parity (hη : η ^ p = w + o) (hs : ParitySplit ν p N w o)
    (hD : IsLUB (powDistSet ν p N w) D) {κ : WithTop ℝ} (hκ : κ ≤ D) :
    OddWeightLowerBound ν p N η κ := by
  intro δ hδ hna
  rw [(nsmul_dist_eq_of_not_attained hη hs hδ hD hna).2.2]
  exact hκ

end Parity

/-! ### Proposition 9.35.26 -/

section Lucas

variable {p : ℕ} [hp : Fact p.Prime]

/-- `binom(p ^ e m, p ^ e) ≡ m (mod p)` (theorem of Lucas). -/
theorem choose_pow_mul_modEq (e m : ℕ) : (p ^ e * m).choose (p ^ e) ≡ m [MOD p] := by
  induction e with
  | zero =>
    simp only [pow_zero, one_mul, Nat.choose_one_right]
    exact Nat.ModEq.refl m
  | succ e ih =>
    have hp0 := hp.out.pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p ^ (e + 1) * m)
      (k := p ^ (e + 1))
    have h1 : p ^ (e + 1) * m = p * (p ^ e * m) := by ring
    have h2 : p ^ (e + 1) = p * p ^ e := by ring
    rw [h1, h2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp0,
      Nat.mul_div_cancel_left _ hp0, Nat.choose_self, one_mul] at h
    rw [h1, h2]
    exact h.trans ih

/-- `p` divides `binom(p ^ e m, i)` for `0 < i < p ^ e` (theorem of Lucas). -/
theorem dvd_choose_pow_mul (e m : ℕ) {i : ℕ} (hi0 : 0 < i) (hi : i < p ^ e) :
    p ∣ (p ^ e * m).choose i := by
  induction e generalizing i with
  | zero =>
    rw [pow_zero] at hi
    omega
  | succ e ih =>
    have hp0 := hp.out.pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p ^ (e + 1) * m)
      (k := i)
    have h1 : p ^ (e + 1) * m = p * (p ^ e * m) := by ring
    rw [h1, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp0] at h
    rw [h1, Nat.dvd_iff_mod_eq_zero, (h : _ % p = _ % p), ← Nat.dvd_iff_mod_eq_zero]
    by_cases him : i % p = 0
    · have hi' : 0 < i / p := Nat.div_pos (Nat.le_of_dvd hi0 (Nat.dvd_of_mod_eq_zero him)) hp0
      have hi'' : i / p < p ^ e := by
        rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
        exact hi
      exact Dvd.dvd.mul_left (ih hi' hi'') _
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero him), zero_mul]
      exact dvd_zero p

theorem not_dvd_choose_pow_mul (e : ℕ) {m : ℕ} (hpm : ¬ p ∣ m) :
    ¬ p ∣ (p ^ e * m).choose (p ^ e) := by
  rw [Nat.dvd_iff_mod_eq_zero, (choose_pow_mul_modEq e m : _ % p = m % p),
    ← Nat.dvd_iff_mod_eq_zero]
  exact hpm

end Lucas

section Weights

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {lam : ℝ}

/-- The weight is `⊤` when the Hasse derivative is `0`. -/
theorem hasseDeriv_ne_zero_of_weight_ne_top {W : Ω} {F : Polynomial Ω} {k : ℕ}
    (h : weight ν lam W F k ≠ ⊤) : hasseDeriv k F ≠ 0 := by
  intro h0
  apply h
  rw [weight, h0, eval_zero, AddValuation.map_zero, WithTop.top_add]

/-- The weights of `c X ^ d`: `w_i(c X ^ d) = ν(binom(d, i)) + ν(c) + (d - i) ν(W) + iλ`. -/
theorem weight_C_mul_X_pow (c W : Ω) (d i : ℕ) :
    weight ν lam W (C c * X ^ d) i =
      ν ((d.choose i : ℕ) : Ω) + ν c + (d - i) • ν W + (((i : ℝ) * lam : ℝ) : WithTop ℝ) := by
  rw [weight, C_mul_X_pow_eq_monomial, hasseDeriv_monomial, eval_monomial, AddValuation.map_mul,
    AddValuation.map_mul, AddValuation.map_pow]

/-- A natural number that is not `0` in `Ω` has the value `0`: it is a root of unity, as an element of the prime field. -/
theorem val_natCast_eq_zero (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] {n : ℕ} (hn : (n : Ω) ≠ 0) :
    ν (n : Ω) = 0 := by
  have hz : ((n : ZMod p) : ZMod p) ≠ 0 := by
    intro h
    apply hn
    rw [← map_natCast (ZMod.castHom (dvd_refl p) Ω) n, h, map_zero]
  have h1 : (n : Ω) ^ (p - 1) = 1 := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) Ω) n, ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
      map_one]
  have h2 : (p - 1) • ν (n : Ω) = (p - 1) • (0 : WithTop ℝ) := by
    rw [← AddValuation.map_pow, h1, AddValuation.map_one, nsmul_zero]
  exact nsmul_injective_of_ne_zero (by have := hp.out.two_le; omega) h2

end Weights

section NeverDominate

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p]

variable [IsAlgClosed Ω] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

/-- **Proposition 9.35.26, part 1.** Let `F ∈ B[X]`, `0 < i`, `0 < j`, `F^[i + j] ≠ 0` and `p ∤ binom(i + j, i)`. Then `w_i(F) < w_{i + j}(F)`. The proof applies (Str) to `F^[i]` at the index `j`, with `(F^[i])^[j] = binom(i + j, i) F^[i + j]`. -/
theorem weight_lt_weight_add (hF : IsFrame ν B L W lam) {F : Polynomial Ω} (hFB : F ∈ coeffs B)
    {i j : ℕ} (hj : 0 < j) (hne : hasseDeriv (i + j) F ≠ 0) (hpc : ¬ p ∣ (i + j).choose i) :
    weight ν lam W F i < weight ν lam W F (i + j) := by
  have hcomp : hasseDeriv j (hasseDeriv i F) = ((i + j).choose i : Ω) • hasseDeriv (i + j) F := by
    have := congrArg (fun φ => φ F) (hasseDeriv_comp j i)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [this, add_comm j i, ← Nat.choose_symm_add, Nat.cast_smul_eq_nsmul]
  have hc : (((i + j).choose i : ℕ) : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact hpc
  have hG0 : hasseDeriv i F ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, smul_eq_zero] at hcomp
    exact hcomp.elim hc hne
  have hstr := val_eval_lt_weight hF (hasseDeriv_mem_coeffs hFB i) hG0 hj
  rw [weight, hcomp, eval_smul, smul_eq_mul, AddValuation.map_mul, val_natCast_eq_zero p hc,
    zero_add] at hstr
  have h := WithTop.add_lt_add_right (WithTop.coe_ne_top (a := (i : ℝ) * lam)) hstr
  rw [weight, weight]
  convert h using 1
  rw [add_assoc, ← WithTop.coe_add, Nat.cast_add, add_mul, add_comm ((i : ℝ) * lam)]

/-- **Proposition 9.35.26, part 1, the degree.** If `F ∈ B[X]` has the degree `d > 1` with `p ∤ d`, then `w_1(F) < w_d(F)`. -/
theorem weight_one_lt_weight_natDegree (hF : IsFrame ν B L W lam) {F : Polynomial Ω}
    (hFB : F ∈ coeffs B) (hd : 1 < F.natDegree) (hpd : ¬ p ∣ F.natDegree) :
    weight ν lam W F 1 < weight ν lam W F F.natDegree := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hd
  have h := weight_lt_weight_add hF hFB (i := 1) (j := F.natDegree - 1) (by omega)
    (by
      rw [Nat.add_sub_cancel' (by omega), hasseDeriv_natDegree_eq_C, Ne, C_eq_zero,
        leadingCoeff_eq_zero]
      exact hF0)
    (by rwa [Nat.add_sub_cancel' (by omega), Nat.choose_one_right])
  rwa [Nat.add_sub_cancel' (by omega)] at h

/-- **Proposition 9.35.26, part 1, the dominant set.** For `F ∈ B[X]`, `M(F)` consists of powers of `p`. -/
theorem mem_dominantSet_eq_pow (hF : IsFrame ν B L W lam) {F : Polynomial Ω} (hFB : F ∈ coeffs B)
    {k : ℕ} (hk : k ∈ dominantSet ν lam W F) : ∃ e : ℕ, k = p ^ e := by
  obtain ⟨hk1, htop, hkeq⟩ := hk
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) p
    hp.out.ne_one
  refine ⟨e, ?_⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hk1
  by_contra hne
  have hm1 : 1 < m := by
    by_contra h
    exact hne (by rw [show m = 1 by omega, mul_one])
  have hpe := pow_pos hp.out.pos e
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsplit : p ^ e * (m' + 1) = p ^ e + p ^ e * m' := by ring
  have hne' : hasseDeriv (p ^ e * (m' + 1)) F ≠ 0 :=
    hasseDeriv_ne_zero_of_weight_ne_top (ν := ν) (lam := lam) (W := W) (by rw [hkeq]; exact htop)
  have hpc := not_dvd_choose_pow_mul e hpm
  have hlt := weight_lt_weight_add hF hFB (i := p ^ e) (j := p ^ e * m')
    (Nat.mul_pos hpe (by omega)) (by rw [← hsplit]; exact hne') (by rw [← hsplit]; exact hpc)
  rw [← hsplit, hkeq] at hlt
  exact absurd (minWeight_le (Nat.one_le_iff_ne_zero.2 hpe.ne')) (not_le.2 hlt)

omit [IsAlgClosed Ω] in
/-- **Proposition 9.35.26, part 2.** Let `c ≠ 0` and `d = p ^ e m` with `p ∤ m`. Then `M(c X ^ d) = {p ^ e}`. -/
theorem dominantSet_C_mul_X_pow (hF : IsFrame ν B L W lam) {c : Ω} (hc : c ≠ 0) (e m : ℕ)
    (hpm : ¬ p ∣ m) : dominantSet ν lam W (C c * X ^ (p ^ e * m)) = {p ^ e} := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hpm (dvd_zero p)
  have hpe := pow_pos hp.out.pos e
  set d := p ^ e * m
  have hWl := val_lt_of_isFrame hF
  obtain ⟨vw, hvw⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hWl)
  obtain ⟨vc, hvc⟩ := WithTop.ne_top_iff_exists.1
    (by rw [Ne, AddValuation.top_iff]; exact hc : ν c ≠ ⊤)
  rw [← hvw, WithTop.coe_lt_coe] at hWl
  -- the weight at an index with a nonzero binomial coefficient
  have hval : ∀ i, ((d.choose i : ℕ) : Ω) ≠ 0 →
      weight ν lam W (C c * X ^ d) i = ((vc + (d - i : ℕ) * vw + i * lam : ℝ) : WithTop ℝ) := by
    intro i hci
    rw [weight_C_mul_X_pow, val_natCast_eq_zero p hci, zero_add, ← hvc, ← hvw, ← coe_mul_eq_nsmul,
      ← WithTop.coe_add, ← WithTop.coe_add]
  have htop : ∀ i, ((d.choose i : ℕ) : Ω) = 0 → weight ν lam W (C c * X ^ d) i = ⊤ := by
    intro i hci
    rw [weight_C_mul_X_pow, hci, AddValuation.map_zero, WithTop.top_add, WithTop.top_add,
      WithTop.top_add]
  have hcpe : ((d.choose (p ^ e) : ℕ) : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact not_dvd_choose_pow_mul e hpm
  have hped : p ^ e ≤ d := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  -- each other index has a larger weight
  have hlt : ∀ i, 1 ≤ i → i ≠ p ^ e →
      weight ν lam W (C c * X ^ d) (p ^ e) < weight ν lam W (C c * X ^ d) i := by
    intro i hi hine
    rw [hval _ hcpe]
    by_cases hci : ((d.choose i : ℕ) : Ω) = 0
    · rw [htop i hci]
      exact WithTop.coe_lt_top _
    rcases Nat.lt_or_gt_of_ne hine with hlt' | hgt
    · exact absurd ((CharP.cast_eq_zero_iff Ω p _).2 (dvd_choose_pow_mul e m hi hlt')) hci
    · have hid : i ≤ d := by
        by_contra hid
        exact hci (by rw [Nat.choose_eq_zero_of_lt (not_le.1 hid), Nat.cast_zero])
      rw [hval i hci, WithTop.coe_lt_coe, Nat.cast_sub hid, Nat.cast_sub hped]
      have hgt' : ((p ^ e : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hmin : minWeight ν lam W (C c * X ^ d) = weight ν lam W (C c * X ^ d) (p ^ e) :=
    le_antisymm (minWeight_le (Nat.one_le_iff_ne_zero.2 hpe.ne')) (le_minWeight fun i hi => by
      rcases eq_or_ne i (p ^ e) with rfl | hine
      · exact le_rfl
      · exact (hlt i hi hine).le)
  ext k
  simp only [dominantSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk1, -, hkeq⟩
    by_contra hne
    rw [hmin] at hkeq
    exact (hlt k hk1 hne).ne' hkeq
  · rintro rfl
    refine ⟨Nat.one_le_iff_ne_zero.2 hpe.ne', ?_, hmin.symm⟩
    rw [hmin, hval _ hcpe]
    exact WithTop.coe_ne_top

end NeverDominate

/-! ### Lemma 9.35.30 -/

section Candidate

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

omit hp [CharP Ω p] in
/-- The Hasse derivatives of `F_a = A + c X + B X ^ p`, in one formula. -/
theorem hasseDeriv_linPoly (A c B : Ω) (k : ℕ) :
    hasseDeriv k (linPoly p A c B) = hasseDeriv k (C A) +
      monomial (1 - k) (((Nat.choose 1 k : ℕ) : Ω) * c) +
      monomial (p - k) (((p.choose k : ℕ) : Ω) * B) := by
  rw [linPoly, map_add, map_add, C_mul_X_eq_monomial, C_mul_X_pow_eq_monomial,
    hasseDeriv_monomial, hasseDeriv_monomial]

omit hp in
/-- `F_a^[1] = c`. -/
theorem hasseDeriv_one_linPoly (A c B : Ω) : hasseDeriv 1 (linPoly p A c B) = C c := by
  rw [hasseDeriv_linPoly, hasseDeriv_C 1 A one_pos, Nat.choose_self, Nat.cast_one,
    Nat.choose_one_right, CharP.cast_eq_zero Ω p, zero_mul, monomial_zero_right, Nat.sub_self,
    one_mul, monomial_zero_left, zero_add, add_zero]

omit [CharP Ω p] in
/-- `F_a^[p] = B`. -/
theorem hasseDeriv_p_linPoly (A c B : Ω) : hasseDeriv p (linPoly p A c B) = C B := by
  rw [hasseDeriv_linPoly, hasseDeriv_C p A hp.out.pos, Nat.choose_eq_zero_of_lt hp.out.one_lt,
    Nat.choose_self, Nat.cast_zero, zero_mul, monomial_zero_right, Nat.sub_self, Nat.cast_one,
    one_mul, monomial_zero_left, zero_add, zero_add]

/-- `F_a^[k] = 0` for `k ≥ 2` and `k ≠ p`. -/
theorem hasseDeriv_linPoly_eq_zero (A c B : Ω) {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≠ p) :
    hasseDeriv k (linPoly p A c B) = 0 := by
  have hpk : (((p.choose k : ℕ) : Ω)) = 0 := by
    rcases Nat.lt_or_gt_of_ne hkp with h | h
    · have hd := dvd_choose_pow_mul (p := p) 1 1 (i := k) (by omega) (by rwa [pow_one])
      rw [pow_one, mul_one] at hd
      exact (CharP.cast_eq_zero_iff Ω p _).2 hd
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
  rw [hasseDeriv_linPoly, hasseDeriv_C k A (by omega), Nat.choose_eq_zero_of_lt (by omega : 1 < k),
    hpk, Nat.cast_zero, zero_mul, zero_mul, monomial_zero_right, monomial_zero_right, add_zero,
    add_zero]

omit hp in
theorem derivative_linPoly (A c B : Ω) : derivative (linPoly p A c B) = C c := by
  rw [← hasseDeriv_one', hasseDeriv_one_linPoly]

omit hp in
/-- The iterated derivatives of `F_a ^ j`: `D^i(F_a ^ j) = j (j - 1) ⋯ (j - i + 1) c ^ i F_a ^ (j - i)`. -/
theorem iterate_derivative_linPoly_pow (A c B : Ω) (j i : ℕ) :
    derivative^[i] (linPoly p A c B ^ j) =
      C (((j.descFactorial i : ℕ) : Ω) * c ^ i) * linPoly p A c B ^ (j - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow, derivative_linPoly,
      Nat.sub_sub, Nat.descFactorial_succ]
    simp only [Nat.cast_mul, map_mul, map_pow, map_natCast, pow_succ]
    ring

/-- **Lemma 9.35.30, part 1, the indices below `p`.** For `i < p`, `(F_a ^ j)^[i] = binom(j, i) c ^ i F_a ^ (j - i)`. -/
theorem hasseDeriv_linPoly_pow_of_lt (A c B : Ω) (j : ℕ) {i : ℕ} (hi : i < p) :
    hasseDeriv i (linPoly p A c B ^ j) =
      C (((j.choose i : ℕ) : Ω) * c ^ i) * linPoly p A c B ^ (j - i) := by
  have hfac : ((i.factorial : ℕ) : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p, hp.out.dvd_factorial]
    omega
  have h1 := congrFun (factorial_smul_hasseDeriv (R := Ω) (k := i)) (linPoly p A c B ^ j)
  rw [LinearMap.smul_apply, iterate_derivative_linPoly_pow] at h1
  have h2 : C ((i.factorial : ℕ) : Ω) * hasseDeriv i (linPoly p A c B ^ j) =
      C ((i.factorial : ℕ) : Ω) * (C (((j.choose i : ℕ) : Ω) * c ^ i) * linPoly p A c B ^ (j - i)) := by
    rw [← smul_eq_C_mul, Nat.cast_smul_eq_nsmul, h1, Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.cast_mul, map_mul]
    ring
  exact mul_left_cancel₀ (by rwa [Ne, C_eq_zero]) h2

/-- The Leibniz rule for a product with `F_a` at the index `p`. -/
theorem hasseDeriv_p_mul_linPoly (A c B : Ω) (f : Polynomial Ω) :
    hasseDeriv p (f * linPoly p A c B) = hasseDeriv p f * linPoly p A c B +
      hasseDeriv (p - 1) f * C c + f * C B := by
  have hp2 := hp.out.two_le
  rw [hasseDeriv_mul, ← Finset.sum_subset (s₁ := {(p, 0), (p - 1, 1), (0, p)})]
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_singleton, hasseDeriv_zero', hasseDeriv_zero', hasseDeriv_one_linPoly,
      hasseDeriv_p_linPoly, add_assoc]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega
  · rintro ⟨a, b⟩ hab hn
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hn
    rw [hasseDeriv_linPoly_eq_zero A c B (by omega) (by omega), mul_zero]

/-- **Lemma 9.35.30, part 1, the index `p`.** For `j < p`, `(F_a ^ j)^[p] = j B F_a ^ (j - 1)`. -/
theorem hasseDeriv_p_linPoly_pow (A c B : Ω) {j : ℕ} (hj : j < p) :
    hasseDeriv p (linPoly p A c B ^ j) = C ((j : Ω) * B) * linPoly p A c B ^ (j - 1) := by
  induction j with
  | zero =>
    rw [pow_zero, ← C_1, hasseDeriv_C p (1 : Ω) hp.out.pos, Nat.cast_zero, zero_mul, map_zero, zero_mul]
  | succ j ih =>
    rw [pow_succ, hasseDeriv_p_mul_linPoly, ih (by omega),
      hasseDeriv_linPoly_pow_of_lt A c B j (by omega : p - 1 < p),
      Nat.choose_eq_zero_of_lt (by omega : j < p - 1), Nat.cast_zero, zero_mul, map_zero, zero_mul,
      zero_mul, add_zero, Nat.add_sub_cancel]
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_natCast, map_one, pow_succ]
      ring

omit hp in
/-- The Leibniz rule for `G ^ p H` at the index `1`: `(G ^ p H)^[1] = G ^ p H^[1]`. -/
theorem hasseDeriv_one_pow_mul (G H : Polynomial Ω) :
    hasseDeriv 1 (G ^ p * H) = G ^ p * hasseDeriv 1 H := by
  rw [hasseDeriv_one', hasseDeriv_one', derivative_mul, derivative_pow, CharP.cast_eq_zero,
    map_zero, zero_mul, zero_mul, zero_mul, zero_add]

/-- The Leibniz rule for `G ^ p H` at the index `p`: `(G ^ p H)^[p] = G ^ p H^[p] + (G^[1]) ^ p H`. -/
theorem hasseDeriv_p_pow_mul (G H : Polynomial Ω) :
    hasseDeriv p (G ^ p * H) = G ^ p * hasseDeriv p H + (hasseDeriv 1 G) ^ p * H := by
  have hp2 := hp.out.two_le
  rw [hasseDeriv_mul, ← Finset.sum_subset (s₁ := {(0, p), (p, 0)})]
  · rw [Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega),
      Finset.sum_singleton, hasseDeriv_zero', hasseDeriv_zero',
      ← hasseDeriv_mul_pow_char (p := p) G 1, mul_one]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rcases hx with rfl | rfl <;> dsimp only <;> omega
  · rintro ⟨a, b⟩ hab hn
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hn
    have hpa : ¬ p ∣ a := by
      rintro ⟨q, rfl⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · nlinarith
    rw [hasseDeriv_pow_char_of_not_dvd G hpa, zero_mul]

/-- **Lemma 9.35.30, part 2.** For `F = ∑_{j < p} G_j ^ p F_a ^ j`, `F^[1] = c ∑_j j G_j ^ p F_a ^ (j - 1)` and `F^[p] = ∑_j (j B G_j ^ p F_a ^ (j - 1) + (G_j^[1]) ^ p F_a ^ j)`. -/
theorem hasseDeriv_sum_pow_mul_linPoly (A c B : Ω) (G : ℕ → Polynomial Ω) :
    hasseDeriv 1 (∑ j ∈ Finset.range p, G j ^ p * linPoly p A c B ^ j) =
        C c * ∑ j ∈ Finset.range p, C (j : Ω) * G j ^ p * linPoly p A c B ^ (j - 1) ∧
      hasseDeriv p (∑ j ∈ Finset.range p, G j ^ p * linPoly p A c B ^ j) =
        ∑ j ∈ Finset.range p, (C ((j : Ω) * B) * G j ^ p * linPoly p A c B ^ (j - 1) +
          (hasseDeriv 1 (G j)) ^ p * linPoly p A c B ^ j) := by
  refine ⟨?_, ?_⟩
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_one_pow_mul, hasseDeriv_linPoly_pow_of_lt A c B j hp.out.one_lt,
      Nat.choose_one_right, pow_one, map_mul]
    ring
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hasseDeriv_p_pow_mul, hasseDeriv_p_linPoly_pow A c B (Finset.mem_range.1 hj)]
    ring

/-- `j ^ p = j` in a field of characteristic `p`. -/
theorem natCast_pow_char (j : ℕ) : (j : Ω) ^ p = j := by
  rw [← map_natCast (ZMod.castHom (dvd_refl p) Ω), ← map_pow, ZMod.pow_card]

/-- **Lemma 9.35.30, part 3.** Let `F_a(t) = θ ^ p` and `B = β ^ p`, and let `F = ∑_{j < p} G_j ^ p F_a ^ j`. With `V' = ∑_j j G_j(t) θ ^ (j - 1)` and `U = ∑_j G_j^[1](t) θ ^ j`, we have `F(t) = (∑_j G_j(t) θ ^ j) ^ p`, `F^[1](t) = c V' ^ p` and `F^[p](t) = (β V' + U) ^ p`. -/
theorem eval_sum_pow_mul_linPoly (A c β : Ω) (G : ℕ → Polynomial Ω) {t θ : Ω}
    (hθ : (linPoly p A c (β ^ p)).eval t = θ ^ p) :
    (∑ j ∈ Finset.range p, G j ^ p * linPoly p A c (β ^ p) ^ j).eval t =
        (∑ j ∈ Finset.range p, (G j).eval t * θ ^ j) ^ p ∧
      (hasseDeriv 1 (∑ j ∈ Finset.range p, G j ^ p * linPoly p A c (β ^ p) ^ j)).eval t =
        c * (∑ j ∈ Finset.range p, (j : Ω) * ((G j).eval t * θ ^ (j - 1))) ^ p ∧
      (hasseDeriv p (∑ j ∈ Finset.range p, G j ^ p * linPoly p A c (β ^ p) ^ j)).eval t =
        (β * ∑ j ∈ Finset.range p, (j : Ω) * ((G j).eval t * θ ^ (j - 1)) +
          ∑ j ∈ Finset.range p, (hasseDeriv 1 (G j)).eval t * θ ^ j) ^ p := by
  obtain ⟨h1, hpp⟩ := hasseDeriv_sum_pow_mul_linPoly A c (β ^ p) G
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_finsetSum, sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_mul, eval_pow, hθ, mul_pow]
    ring
  · rw [h1, eval_mul, eval_C, eval_finsetSum, sum_pow_char]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_mul, eval_C, eval_pow, hθ, mul_pow, natCast_pow_char]
    ring
  · rw [hpp, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib, sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_add, eval_mul, eval_C, eval_pow, hθ, add_pow_char, mul_pow, natCast_pow_char]
    ring

end Candidate

end T5FrameClassification

end Singularity
