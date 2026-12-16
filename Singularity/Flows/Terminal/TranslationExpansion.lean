/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.DefectBound
import Singularity.Flows.Terminal.JacobianInverse

/-!
# The translated flow to first order in the translation

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3c-3a of item T4. Let `F ∈ K[[u, X_i : i ∈ ι]]` and let `ε_i ∈ K[[s, t]]` have no constant terms. The substitution `u ↦ s + t`, `X_i ↦ ε_i` (`Singularity.translationSubst`) sends `F` to

  `F(s + t, ε) = F_0(s + t) + ∑_k F_k(s + t) ε_k + Q(ε)`,

where `F_0` is the part of `F` without the `X_i`, `F_k` is the coefficient of `X_k`, and `Q(ε)` is the image of the part of `F` of degree at least `2` in the `X_i`. The remainder `Q` is small in two ways. If `ε - ε'` has order at least `N`, then `Q(ε) - Q(ε')` has order at least `N + 1`. And if each `ε_i` is bounded by `ξ |τ_i|` at a radius `ρ`, then `Q(ε)` gains the factor `(c^2 ξ)^2` over `F`. For `F = T_τ(θ(τ_j))`, with `T_τ` the Taylor map of a `p`-basis, `F_0 = θ(τ_j)` and `F_k = ∂_k θ(τ_j)` is an entry of the Jacobian of `θ`, so `F(s + t, ε)` is the translated flow `Φ_ε(τ_j)` and its linear part is the Jacobian at `s + t` applied to `ε`. This is what the fixed point for `ε` in part 3c-3b needs.

## Main definitions

* `Singularity.quadPart F`: the part of `F` of degree at least `2` in the `X_i`.
* `Singularity.constPart F`, `Singularity.linPart F k`: the parts `F_0` and `F_k` of `F`, as series in `u`.

## Main results

* `Singularity.subst_translationSubst_eq`: the expansion of `F(s + t, ε)` to first order in `ε`.
* `Singularity.hasOrd_subst_quadPart_sub`: the remainder is a contraction for the order.
* `Singularity.SeriesBdd.subst_translationSubst`: a bound on `F(s + t, ε)` at a radius, term by term.
* `Singularity.seriesBdd_subst_quadPart_extendCoeffwise`: the remainder of `T(θ(g))` is bounded by `(c^2 ξ)^2 ‖θ g‖_ρ`.
* `Singularity.IsRingPBasis.subst_translationSubst_taylor`: `Φ_ε(τ_j)` is `θ(τ_j)(s + t) + ∑_k J_{jk}(s + t) ε_k` plus the remainder.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity

open scoped NNReal

variable {K : Type*} [Field K] {ι : Type*}

section Expansion

theorem hasSubst_X_inl :
    HasSubst (fun _ : Unit => (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ ι) K)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

@[simp]
theorem sumSplit_symm_apply_inl (m : Unit →₀ ℕ) (I : ι →₀ ℕ) (u : Unit) :
    (sumSplit Unit ι).symm (m, I) (Sum.inl u) = m u := by
  simp [sumSplit]

@[simp]
theorem sumSplit_symm_apply_inr (m : Unit →₀ ℕ) (I : ι →₀ ℕ) (i : ι) :
    (sumSplit Unit ι).symm (m, I) (Sum.inr i) = I i := by
  simp [sumSplit]

theorem sumSplit_symm_zero_single_inr (k : ι) :
    (sumSplit Unit ι).symm (0, Finsupp.single k 1) = Finsupp.single (Sum.inr k) 1 := by
  classical
  ext j
  rcases j with u | i
  · simp
  · simp [Finsupp.single_apply]

open Classical in
/-- The coefficient of `u^m X^I` in `f(u)` is the coefficient of `u^m` in `f` if `I = 0`, and `0` otherwise. -/
theorem coeff_subst_X_inl (f : MvPowerSeries Unit K) (m : Unit →₀ ℕ) (I : ι →₀ ℕ) :
    coeff ((sumSplit Unit ι).symm (m, I)) (subst (fun _ => X (Sum.inl ())) f) =
      if I = 0 then coeff m f else 0 := by
  classical
  rw [coeff_subst hasSubst_X_inl, finsum_eq_single _ m]
  · rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_unique, coeff_X_pow,
      smul_eq_mul]
    by_cases hI : I = 0
    · subst hI
      have h : (sumSplit Unit ι).symm (m, 0) = Finsupp.single (Sum.inl ()) (m default) := by
        ext j
        rcases j with u | i
        · simp
        · simp
      simp [h]
    · have h : (sumSplit Unit ι).symm (m, I) ≠ Finsupp.single (Sum.inl ()) (m default) := by
        intro h
        refine hI (Finsupp.ext fun i => ?_)
        have := congrArg (fun d => d (Sum.inr i)) h
        simpa using this
      simp [h, hI]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_unique, coeff_X_pow]
    have h : (sumSplit Unit ι).symm (m, I) ≠ Finsupp.single (Sum.inl ()) (d default) := by
      intro h
      refine hd (Finsupp.ext fun u => ?_)
      have := congrArg (fun d => d (Sum.inl ())) h
      simpa using this.symm
    simp [h]

open Classical in
/-- The coefficient of `u^m X^I` in `f(u) X_k` is the coefficient of `u^m` in `f` if `I = e_k`, and `0` otherwise. -/
theorem coeff_subst_X_inl_mul_X (f : MvPowerSeries Unit K) (k : ι) (m : Unit →₀ ℕ)
    (I : ι →₀ ℕ) :
    coeff ((sumSplit Unit ι).symm (m, I)) (subst (fun _ => X (Sum.inl ())) f * X (Sum.inr k)) =
      if I = Finsupp.single k 1 then coeff m f else 0 := by
  classical
  by_cases hk : I k = 0
  · have hne : I ≠ Finsupp.single k 1 := fun h => by simp [h] at hk
    rw [X_def (Sum.inr k), coeff_mul_monomial]
    have hle : ¬ Finsupp.single (Sum.inr k) 1 ≤ (sumSplit Unit ι).symm (m, I) := by
      intro hle
      have := hle (Sum.inr k)
      simp [hk] at this
    simp [hle, hne]
  · obtain ⟨J, rfl⟩ : ∃ J, I = J + Finsupp.single k 1 :=
      ⟨I - Finsupp.single k 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk))).symm⟩
    have hs : (sumSplit Unit ι).symm (m, J + Finsupp.single k 1) =
        (sumSplit Unit ι).symm (m, J) + Finsupp.single (Sum.inr k) 1 := by
      rw [← sumSplit_symm_zero_single_inr, ← map_add, Prod.mk_add_mk, add_zero]
    rw [hs, X_def (Sum.inr k), coeff_add_mul_monomial, mul_one, coeff_subst_X_inl]
    simp

/-- The part of `F ∈ K[[u, X_i]]` of degree at least `2` in the variables `X_i`. -/
def quadPart (F : MvPowerSeries (Unit ⊕ ι) K) : MvPowerSeries (Unit ⊕ ι) K :=
  fun d => if 2 ≤ (sumSplit Unit ι d).2.degree then coeff d F else 0

theorem coeff_quadPart (F : MvPowerSeries (Unit ⊕ ι) K) (d : Unit ⊕ ι →₀ ℕ) :
    coeff d (quadPart F) = if 2 ≤ (sumSplit Unit ι d).2.degree then coeff d F else 0 :=
  rfl

/-- The part of `F ∈ K[[u, X_i]]` without the variables `X_i`, as a series in `u`. -/
def constPart (F : MvPowerSeries (Unit ⊕ ι) K) : MvPowerSeries Unit K :=
  fun m => coeff ((sumSplit Unit ι).symm (m, 0)) F

/-- The coefficient of `X_k` in `F ∈ K[[u, X_i]]`, as a series in `u`. -/
def linPart (F : MvPowerSeries (Unit ⊕ ι) K) (k : ι) : MvPowerSeries Unit K :=
  fun m => coeff ((sumSplit Unit ι).symm (m, Finsupp.single k 1)) F

theorem coeff_constPart (F : MvPowerSeries (Unit ⊕ ι) K) (m : Unit →₀ ℕ) :
    coeff m (constPart F) = coeff ((sumSplit Unit ι).symm (m, 0)) F :=
  rfl

theorem coeff_linPart (F : MvPowerSeries (Unit ⊕ ι) K) (k : ι) (m : Unit →₀ ℕ) :
    coeff m (linPart F k) = coeff ((sumSplit Unit ι).symm (m, Finsupp.single k 1)) F :=
  rfl

variable [Fintype ι]

/-- `F = Q + F_0(u) + ∑_k F_k(u) X_k`, with `Q` the part of degree at least `2` in the `X_i`. -/
theorem eq_quadPart_add (F : MvPowerSeries (Unit ⊕ ι) K) :
    F = quadPart F + subst (fun _ => X (Sum.inl ())) (constPart F) +
      ∑ k, subst (fun _ => X (Sum.inl ())) (linPart F k) * X (Sum.inr k) := by
  classical
  ext d
  obtain ⟨⟨m, I⟩, rfl⟩ := (sumSplit Unit ι).symm.surjective d
  simp only [map_add, map_sum, coeff_quadPart, AddEquiv.apply_symm_apply, coeff_subst_X_inl,
    coeff_subst_X_inl_mul_X, coeff_constPart, coeff_linPart]
  rcases Nat.lt_or_ge I.degree 2 with h | h
  · rcases (by omega : I.degree = 0 ∨ I.degree = 1) with h0 | h1
    · obtain rfl : I = 0 := (Finsupp.degree_eq_zero_iff I).1 h0
      have hk (k : ι) : (0 : ι →₀ ℕ) ≠ Finsupp.single k 1 :=
        (Finsupp.single_ne_zero.2 one_ne_zero).symm
      simp [hk]
    · obtain ⟨k, hk⟩ : ∃ k, I k ≠ 0 := by
        by_contra! h'
        have : I = 0 := Finsupp.ext h'
        simp [this] at h1
      have hle : Finsupp.single k 1 ≤ I := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
      obtain rfl : I = Finsupp.single k 1 := by
        have hdeg : (I - Finsupp.single k 1).degree = 0 := by
          have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single, h1] at this
          omega
        exact le_antisymm (tsub_eq_zero_iff_le.1 ((Finsupp.degree_eq_zero_iff _).1 hdeg)) hle
      simp [Finsupp.single_left_inj one_ne_zero]
  · have h0 : I ≠ 0 := by rintro rfl; simp at h
    have h1 (k : ι) : I ≠ Finsupp.single k 1 := by rintro rfl; simp at h
    simp [h, h0, h1]

/-- **The expansion to first order.** For `ε_i` without constant terms,
`F(s + t, ε) = Q(s + t, ε) + F_0(s + t) + ∑_k F_k(s + t) ε_k`, where `Q` is the part of `F` of degree at least `2` in the `X_i`. -/
theorem subst_translationSubst_eq {ε : ι → MvPowerSeries (Unit ⊕ Unit) K}
    (hε : ∀ i, constantCoeff (ε i) = 0) (F : MvPowerSeries (Unit ⊕ ι) K) :
    subst (translationSubst ε) F = subst (translationSubst ε) (quadPart F) +
      addSubst (constPart F) + ∑ k, addSubst (linPart F k) * ε k := by
  have ha := hasSubst_translationSubst hε
  have h1 (f : MvPowerSeries Unit K) :
      subst (translationSubst ε)
        (subst (fun _ => (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ ι) K)) f) = addSubst f := by
    rw [subst_comp_subst_apply (hasSubst_X_inl (ι := ι) (K := K)) ha, addSubst_apply]
    congr 1
    funext _
    rw [subst_X ha]
    rfl
  conv_lhs => rw [eq_quadPart_add F]
  rw [← coe_substAlgHom ha]
  simp only [map_add, map_sum, map_mul, coe_substAlgHom, h1, subst_X ha]
  rfl

end Expansion

section Order

variable {σ : Type*} {m n : ℕ} {f g : MvPowerSeries σ K}

theorem hasOrd_zero_series (n : ℕ) : HasOrd n (0 : MvPowerSeries σ K) :=
  fun α _ => by simp

theorem HasOrd.add (hf : HasOrd n f) (hg : HasOrd n g) : HasOrd n (f + g) :=
  fun α h => by rw [map_add, hf α h, hg α h, add_zero]

theorem HasOrd.neg (hf : HasOrd n f) : HasOrd n (-f) :=
  fun α h => by rw [map_neg, hf α h, neg_zero]

theorem HasOrd.sub (hf : HasOrd n f) (hg : HasOrd n g) : HasOrd n (f - g) :=
  fun α h => by rw [map_sub, hf α h, hg α h, sub_zero]

theorem hasOrd_pow_sub_pow {w M : ℕ} (hf : HasOrd w f) (hg : HasOrd w g)
    (hfg : HasOrd (w + M) (f - g)) (k : ℕ) : HasOrd (k * w + M) (f ^ k - g ^ k) := by
  induction k with
  | zero => simpa using hasOrd_zero_series (σ := σ) (K := K) M
  | succ k ih =>
    have h : f ^ (k + 1) - g ^ (k + 1) = (f ^ k - g ^ k) * f + g ^ k * (f - g) := by ring
    rw [h]
    exact HasOrd.add ((ih.mul hf).mono (le_of_eq (by ring)))
      (((hg.pow k).mul hfg).mono (le_of_eq (by ring)))

theorem hasOrd_prod_pow {α : Type*} (s : Finset α) {x : α → MvPowerSeries σ K} (k w : α → ℕ)
    (hx : ∀ j ∈ s, HasOrd (w j) (x j)) : HasOrd (∑ j ∈ s, k j * w j) (∏ j ∈ s, x j ^ k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrd_zero (1 : MvPowerSeries σ K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ((hx a (Finset.mem_insert_self a s)).pow (k a)).mul
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

/-- If `x_j ≡ y_j` modulo the order `w_j + M` and both have order `w_j`, then `∏ x_j^{k_j} ≡ ∏ y_j^{k_j}` modulo the order `∑ k_j w_j + M`. -/
theorem hasOrd_prod_pow_sub {α : Type*} (s : Finset α) {x y : α → MvPowerSeries σ K}
    (k w : α → ℕ) (M : ℕ) (hx : ∀ j ∈ s, HasOrd (w j) (x j)) (hy : ∀ j ∈ s, HasOrd (w j) (y j))
    (hxy : ∀ j ∈ s, HasOrd (w j + M) (x j - y j)) :
    HasOrd (∑ j ∈ s, k j * w j + M) (∏ j ∈ s, x j ^ k j - ∏ j ∈ s, y j ^ k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrd_zero_series (σ := σ) (K := K) M
  | insert a s ha ih =>
    have hs := Finset.mem_insert_self a s
    have hs' : ∀ j ∈ s, j ∈ insert a s := fun j hj => Finset.mem_insert_of_mem hj
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have h : x a ^ k a * ∏ j ∈ s, x j ^ k j - y a ^ k a * ∏ j ∈ s, y j ^ k j =
        (x a ^ k a - y a ^ k a) * ∏ j ∈ s, x j ^ k j +
          y a ^ k a * (∏ j ∈ s, x j ^ k j - ∏ j ∈ s, y j ^ k j) := by ring
    rw [h]
    exact HasOrd.add
      (((hasOrd_pow_sub_pow (hx a hs) (hy a hs) (hxy a hs) (k a)).mul
        (hasOrd_prod_pow s k w fun j hj => hx j (hs' j hj))).mono (le_of_eq (by ring)))
      ((((hy a hs).pow (k a)).mul (ih (fun j hj => hx j (hs' j hj))
        (fun j hj => hy j (hs' j hj)) fun j hj => hxy j (hs' j hj))).mono (le_of_eq (by ring)))

/-- A coefficient of `f(a) - f(b)` vanishes if it vanishes term by term. -/
theorem coeff_subst_sub_subst_eq_zero {ω : Type*} {a b : σ → MvPowerSeries ω K}
    (ha : HasSubst a) (hb : HasSubst b) (f : MvPowerSeries σ K) (e : ω →₀ ℕ)
    (h : ∀ d : σ →₀ ℕ, coeff d f * (coeff e (d.prod fun s k => a s ^ k) -
      coeff e (d.prod fun s k => b s ^ k)) = 0) :
    coeff e (subst a f - subst b f) = 0 := by
  classical
  have hfa : (Function.support fun d => coeff d f • coeff e (d.prod fun s k => a s ^ k)).Finite :=
    coeff_subst_finite ha f e
  have hfb : (Function.support fun d => coeff d f • coeff e (d.prod fun s k => b s ^ k)).Finite :=
    coeff_subst_finite hb f e
  rw [map_sub, coeff_subst ha, coeff_subst hb,
    finsum_eq_sum_of_support_subset _ (s := hfa.toFinset ∪ hfb.toFinset)
      fun d hd => Finset.mem_union_left _ (hfa.mem_toFinset.2 hd),
    finsum_eq_sum_of_support_subset _ (s := hfa.toFinset ∪ hfb.toFinset)
      fun d hd => Finset.mem_union_right _ (hfb.mem_toFinset.2 hd),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub]
  exact h d

variable [Fintype ι]

/-- **The remainder contracts the order.** Let `ε_i, ε'_i` have no constant terms, with `ε_i - ε'_i` of order at least `N`. Then `Q(s + t, ε) - Q(s + t, ε')` has order at least `N + 1`, where `Q` is the part of `F` of degree at least `2` in the `X_i`. -/
theorem hasOrd_subst_quadPart_sub {ε ε' : ι → MvPowerSeries (Unit ⊕ Unit) K}
    (hε : ∀ i, constantCoeff (ε i) = 0) (hε' : ∀ i, constantCoeff (ε' i) = 0) {N : ℕ}
    (hN : ∀ i, HasOrd N (ε i - ε' i)) (F : MvPowerSeries (Unit ⊕ ι) K) :
    HasOrd (N + 1)
      (subst (translationSubst ε) (quadPart F) - subst (translationSubst ε') (quadPart F)) := by
  classical
  intro e he
  refine coeff_subst_sub_subst_eq_zero (hasSubst_translationSubst hε)
    (hasSubst_translationSubst hε') _ e fun d => ?_
  rw [coeff_quadPart]
  split_ifs with hd
  · set w : Unit ⊕ ι → ℕ := Sum.elim 0 1
    have hw : ∑ j ∈ d.support, d j * w j = (sumSplit Unit ι d).2.degree := by
      have h := Finsupp.sum_fintype d (fun j n => n * w j) fun _ => zero_mul _
      rw [Finsupp.sum] at h
      rw [h, Fintype.sum_sum_type, Finsupp.degree_eq_sum]
      simp [w, sumSplit]
    have h := hasOrd_prod_pow_sub d.support (x := translationSubst ε)
      (y := translationSubst ε') d w (N - 1) (fun j _ => ?_) (fun j _ => ?_) (fun j _ => ?_)
    · rw [hw] at h
      rw [← map_sub, Finsupp.prod, Finsupp.prod, h e (by omega), mul_zero]
    · rcases j with u | i
      · exact hasOrd_zero _
      · exact hasOrd_one_iff.2 (hε i)
    · rcases j with u | i
      · exact hasOrd_zero _
      · exact hasOrd_one_iff.2 (hε' i)
    · rcases j with u | i
      · simpa [translationSubst, w] using hasOrd_zero_series (σ := Unit ⊕ Unit) (K := K) (N - 1)
      · rcases Nat.eq_zero_or_pos N with rfl | hN0
        · exact (hasOrd_one_iff.2 (hε i)).sub (hasOrd_one_iff.2 (hε' i))
        · simpa [w, translationSubst, show 1 + (N - 1) = N by omega] using hN i
  · rw [zero_mul]

end Order

section Bound

variable [Fintype ι] {v : Valuation K ℝ≥0} {ρ B : ℝ≥0}

/-- **A bound on `F(s + t, ε)`.** If each `ε_i` is bounded by `r_i` at the radius `ρ` and `|F_d| ρ^{d_u} ∏ r_i^{d_i} ≤ B` for every exponent `d`, then `F(s + t, ε)` is bounded by `B` at `ρ`. -/
theorem SeriesBdd.subst_translationSubst {r : ι → ℝ≥0} {ε : ι → MvPowerSeries (Unit ⊕ Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε : ∀ i, SeriesBdd v ρ (r i) (ε i))
    {F : MvPowerSeries (Unit ⊕ ι) K}
    (hF : ∀ d, v (coeff d F) * (ρ ^ d (Sum.inl ()) * ∏ i, r i ^ d (Sum.inr i)) ≤ B) :
    SeriesBdd v ρ B (subst (translationSubst ε) F) := by
  classical
  intro n
  set a := translationSubst ε
  have ha : HasSubst a := hasSubst_translationSubst hε0
  have hfa : (Function.support fun d => coeff d F • coeff n (d.prod fun s k => a s ^ k)).Finite :=
    coeff_subst_finite ha F n
  rw [coeff_subst ha, finsum_eq_sum_of_support_subset _ (s := hfa.toFinset)
    fun d hd => hfa.mem_toFinset.2 hd]
  refine valuation_sum_mul_le_of_le _ _ fun d _ => ?_
  have hX (j : Unit ⊕ Unit) : SeriesBdd v ρ ρ (X j : MvPowerSeries (Unit ⊕ Unit) K) := by
    intro α
    rw [coeff_X]
    split_ifs with h
    · simp [h]
    · simp
  have haj (j : Unit ⊕ ι) : SeriesBdd v ρ (Sum.elim (fun _ => ρ) r j) (a j) := by
    rcases j with ⟨⟩ | i
    · simpa [a, translationSubst] using (hX (Sum.inl ())).add (hX (Sum.inr ()))
    · exact hε i
  have hprod := SeriesBdd.finset_prod (v := v) (ρ := ρ) d.support
    (B := fun j => Sum.elim (fun _ => ρ) r j ^ d j)
    (F := fun j => a j ^ d j) fun j _ => (haj j).pow (d j)
  have hB' : (∏ j ∈ d.support, Sum.elim (fun _ => ρ) r j ^ d j) =
      ρ ^ d (Sum.inl ()) * ∏ i, r i ^ d (Sum.inr i) := by
    rw [show (∏ j ∈ d.support, Sum.elim (fun _ => ρ) r j ^ d j) =
        d.prod fun j k => Sum.elim (fun _ => ρ) r j ^ k from rfl,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
    simp
  rw [smul_eq_mul, v.map_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((hprod.mono hB'.le) n) zero_le).trans (hF d)

variable {θ : K →+* PowerSeries K} {T : K →+* MvPowerSeries ι K} {τ : ι → K} {c ξ : ℝ≥0}

/-- **The remainder is quadratically small.** Suppose that `T` satisfies the Hasse bound `|D^{(I)} h| |τ|^I ≤ c^{2|I|} |h|`, that each `ε_i` is bounded by `ξ |τ_i|` at the radius `ρ`, that `c^2 ξ ≤ 1`, and that the terms `|θ_m g| ρ^m` are bounded by `B`. Then the part of `T(θ(g))` of degree at least `2` in the `X_i`, at `u = s + t` and `X = ε`, is bounded by `(c^2 ξ)^2 B` at `ρ`. -/
theorem seriesBdd_subst_quadPart_extendCoeffwise
    (hT : ∀ (h : K) (I : ι →₀ ℕ),
      v (coeff I (T h)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v h)
    {ε : ι → MvPowerSeries (Unit ⊕ Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (hε : ∀ i, SeriesBdd v ρ (ξ * v (τ i)) (ε i)) (hcξ : c ^ 2 * ξ ≤ 1) {g : K}
    (hB : ∀ m, v (PowerSeries.coeff m (θ g)) * ρ ^ m ≤ B) :
    SeriesBdd v ρ ((c ^ 2 * ξ) ^ 2 * B)
      (subst (translationSubst ε) (quadPart (extendCoeffwise (σ := Unit) T (θ g)))) := by
  refine SeriesBdd.subst_translationSubst hε0 hε fun d => ?_
  rw [coeff_quadPart]
  split_ifs with hd
  · set I := (sumSplit Unit ι d).2
    have hI (i : ι) : I i = d (Sum.inr i) := by simp [I, sumSplit]
    have h1 : (sumSplit Unit ι d).1 = Finsupp.single () (d (Sum.inl ())) := by
      ext
      simp [sumSplit]
    set h' := PowerSeries.coeff (d (Sum.inl ())) (θ g)
    have hcoeff : coeff d (extendCoeffwise (σ := Unit) T (θ g)) = coeff I (T h') := by
      rw [coeff_extendCoeffwise, h1]
      rfl
    have hprodξ : ∏ i, (ξ * v (τ i)) ^ d (Sum.inr i) =
        ξ ^ I.degree * ∏ i, v (τ i) ^ I i := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finsupp.degree_eq_sum, hI]
    calc v (coeff d (extendCoeffwise (σ := Unit) T (θ g))) *
          (ρ ^ d (Sum.inl ()) * ∏ i, (ξ * v (τ i)) ^ d (Sum.inr i))
        = (v (coeff I (T h')) * ∏ i, v (τ i) ^ I i) * ξ ^ I.degree *
            ρ ^ d (Sum.inl ()) := by
          rw [hcoeff, hprodξ]
          ring
      _ ≤ (c ^ (2 * I.degree) * v h') * ξ ^ I.degree * ρ ^ d (Sum.inl ()) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hT _ _) zero_le) zero_le
      _ = (c ^ 2 * ξ) ^ I.degree * (v h' * ρ ^ d (Sum.inl ())) := by
          rw [pow_mul]
          ring
      _ ≤ (c ^ 2 * ξ) ^ 2 * B :=
          mul_le_mul' (pow_le_pow_of_le_one zero_le hcξ hd) (hB _)
  · simp

end Bound

section Taylor

variable [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP K p] {τ : ι → K}

omit [Fintype ι] [DecidableEq ι] in
/-- The part of `T(f)` without the `X_i` is `f`, when `T` has constant term the identity. -/
theorem constPart_extendCoeffwise {T : K →+* MvPowerSeries ι K}
    (hT : ∀ g, constantCoeff (T g) = g) (f : MvPowerSeries Unit K) :
    constPart (extendCoeffwise (σ := Unit) T f) = f := by
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_constPart, coeff_extendCoeffwise, AddEquiv.apply_symm_apply,
    coeff_zero_eq_constantCoeff_apply, hT]

/-- The coefficient of `X_k` in `T_τ(f)` is `∂_k f`, with `∂_k` applied to each coefficient. -/
theorem IsRingPBasis.linPart_extendCoeffwise (hτ : IsRingPBasis p τ) (f : MvPowerSeries Unit K)
    (k : ι) : linPart (extendCoeffwise (σ := Unit) hτ.taylor f) k = coeffDeriv (hτ.pderiv k) f := by
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_linPart, coeff_extendCoeffwise, AddEquiv.apply_symm_apply, coeff_coeffDeriv,
    hτ.pderiv_apply]
  exact hτ.coeff_single_taylor k _

/-- **The translated flow to first order.** For a finite `p`-basis `τ` and `ε_i` without constant terms, `Φ_ε(τ_j) = Q_j(ε) + θ(τ_j)(s + t) + ∑_k J_{jk}(s + t) ε_k`, where `J` is the Jacobian of `θ` along `τ` and `Q_j(ε)` is the remainder of degree at least `2` in `ε`. -/
theorem IsRingPBasis.subst_translationSubst_taylor (hτ : IsRingPBasis p τ)
    {ε : ι → MvPowerSeries (Unit ⊕ Unit) K} (hε : ∀ i, constantCoeff (ε i) = 0)
    (θ : K →+* PowerSeries K) (j : ι) :
    subst (translationSubst ε) (extendCoeffwise (σ := Unit) hτ.taylor (θ (τ j))) =
      subst (translationSubst ε) (quadPart (extendCoeffwise (σ := Unit) hτ.taylor (θ (τ j)))) +
        addSubst (θ (τ j)) + ∑ k, addSubst (hτ.flowJacobian θ j k) * ε k := by
  rw [subst_translationSubst_eq hε, constPart_extendCoeffwise hτ.taylor_constantCoeff]
  simp only [hτ.linPart_extendCoeffwise]
  rfl

end Taylor

end Singularity
