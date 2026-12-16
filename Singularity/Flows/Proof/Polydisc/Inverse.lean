/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.Subst

/-!
# The formal inverse function theorem for bounded series

Item F8 of the plan for Statement F (issue #1434). Let `g_i = X_i + e_i` be power series in
finitely many variables, where each `e_i` has order at least `2`. Then `g` has a two sided
inverse `h` for substitution: `g(h) = X` and `h(g) = X`. The inverse is the limit of the iteration
`h_0 = X`, `h_{k+1} = X - e(h_k)`. Since `e` has order at least `2`, the map `a ↦ e(a)` gains one
order of contact (`Singularity.Polydisc.le_order_subst_sub_subst`), so `h_{k+1} - h_k` has order
at least `k + 1` and the coefficients of the `h_k` stabilize.

If moreover the `e_i` are bounded on the polydisc of radii `r` with `|e_i|_r ≤ r_i`, then every
`h_k` maps the polydisc into itself by item F7, hence so does `h`: `|h_i|_r ≤ r_i` and
`|h_i - X_i|_r ≤ |e_i|_r`.

For series whose linear part is an invertible matrix `M`, composing with the linear substitution
of the inverse matrix reduces to the case above (`Singularity.Polydisc.inverseLinear_spec`).

## Main results

* `Singularity.Polydisc.subst_inverse`: `g(h) = X` for `h = Polydisc.inverse e`.
* `Singularity.Polydisc.subst_inverse_left`: `h(g) = X`.
* `Singularity.Polydisc.eq_inverse_of_subst_eq_X`: the inverse is unique.
* `Singularity.Polydisc.gaussNorm_inverse_le`, `Singularity.Polydisc.gaussNorm_inverse_sub_X_le`:
  the norm bounds `|h_i|_r ≤ r_i` and `|h_i - X_i|_r ≤ |e_i|_r`.
* `Singularity.Polydisc.inverseLinear_spec`: the two sided inverse of a series with invertible
  linear part.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Polydisc

section Order

variable {A σ τ : Type*} [CommRing A]

theorem coeff_eq_zero_of_le_order {f : MvPowerSeries τ A} {k : ℕ} (h : (k : ℕ∞) ≤ f.order)
    {u : τ →₀ ℕ} (hu : u.degree < k) : coeff u f = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hu) h)

theorem le_order_mul_of_le {f g : MvPowerSeries τ A} {k l : ℕ} (hf : (k : ℕ∞) ≤ f.order)
    (hg : (l : ℕ∞) ≤ g.order) : ((k + l : ℕ) : ℕ∞) ≤ (f * g).order := by
  push_cast
  exact (add_le_add hf hg).trans le_order_mul

theorem le_order_add_of_le {f g : MvPowerSeries τ A} {k : ℕ∞} (hf : k ≤ f.order)
    (hg : k ≤ g.order) : k ≤ (f + g).order :=
  (le_min hf hg).trans min_order_le_add

theorem le_order_of_le_of_le {f : MvPowerSeries τ A} {k l : ℕ} (hkl : k ≤ l)
    (h : (l : ℕ∞) ≤ f.order) : (k : ℕ∞) ≤ f.order :=
  le_trans (by exact_mod_cast hkl) h

/-- The step of the product estimate: if `P ≡ Q` to order `m + p - 1` with `P, Q` of order at
least `p`, and likewise for `P', Q'` with `p'`, then `PP' ≡ QQ'` to order `m + p + p' - 1`. -/
theorem le_order_mul_sub_mul {m p p' : ℕ} (hm : 1 ≤ m) {P Q P' Q' : MvPowerSeries τ A}
    (h : (p : ℕ∞) ≤ P.order ∧ (p : ℕ∞) ≤ Q.order ∧ ((m + p - 1 : ℕ) : ℕ∞) ≤ (P - Q).order)
    (h' : (p' : ℕ∞) ≤ P'.order ∧ (p' : ℕ∞) ≤ Q'.order ∧
      ((m + p' - 1 : ℕ) : ℕ∞) ≤ (P' - Q').order) :
    ((p + p' : ℕ) : ℕ∞) ≤ (P * P').order ∧ ((p + p' : ℕ) : ℕ∞) ≤ (Q * Q').order ∧
      ((m + (p + p') - 1 : ℕ) : ℕ∞) ≤ (P * P' - Q * Q').order := by
  refine ⟨le_order_mul_of_le h.1 h'.1, le_order_mul_of_le h.2.1 h'.2.1, ?_⟩
  rw [show P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') by ring]
  exact le_order_add_of_le (le_order_of_le_of_le (by omega) (le_order_mul_of_le h.2.2 h'.1))
    (le_order_of_le_of_le (by omega) (le_order_mul_of_le h.2.1 h'.2.2))

theorem le_order_pow_sub_pow {m : ℕ} (hm : 1 ≤ m) {x y : MvPowerSeries τ A}
    (hx : 1 ≤ x.order) (hy : 1 ≤ y.order) (hxy : (m : ℕ∞) ≤ (x - y).order) (k : ℕ) :
    (k : ℕ∞) ≤ (x ^ k).order ∧ (k : ℕ∞) ≤ (y ^ k).order ∧
      ((m + k - 1 : ℕ) : ℕ∞) ≤ (x ^ k - y ^ k).order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_order_mul_sub_mul hm ih ⟨by simpa using hx, by simpa using hy,
      by simpa using hxy⟩

/-- If `a ≡ b` to order `m ≥ 1` and all `a_i, b_i` have zero constant terms, then
`a^d ≡ b^d` to order `m + |d| - 1`. -/
theorem le_order_prod_pow_sub {m : ℕ} (hm : 1 ≤ m) {a b : σ → MvPowerSeries τ A}
    (ha : ∀ i, 1 ≤ (a i).order) (hb : ∀ i, 1 ≤ (b i).order)
    (hab : ∀ i, (m : ℕ∞) ≤ (a i - b i).order) (d : σ →₀ ℕ) :
    (d.degree : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order ∧
      (d.degree : ℕ∞) ≤ (d.prod fun s e => b s ^ e).order ∧
      ((m + d.degree - 1 : ℕ) : ℕ∞) ≤
        ((d.prod fun s e => a s ^ e) - d.prod fun s e => b s ^ e).order := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      map_add]
    exact le_order_mul_sub_mul hm hf hg
  | single i k =>
    rw [Finsupp.prod_single_index (h := fun s e => a s ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun s e => b s ^ e) (pow_zero _), Finsupp.degree_single]
    exact le_order_pow_sub_pow hm (ha i) (hb i) (hab i) k

variable [Finite σ]

/-- **Contraction.** If `e` has order at least `2`, the `a_i, b_i` have zero constant terms and
`a ≡ b` to order `m ≥ 1`, then `e(a) ≡ e(b)` to order `m + 1`. -/
theorem le_order_subst_sub_subst {m : ℕ} (hm : 1 ≤ m) {a b : σ → MvPowerSeries τ A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, (m : ℕ∞) ≤ (a i - b i).order) {e : MvPowerSeries σ A} (he : 2 ≤ e.order) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (subst a e - subst b e).order := by
  refine nat_le_order fun u hu => ?_
  rw [map_sub, coeff_subst (hasSubst_of_constantCoeff_zero ha),
    coeff_subst (hasSubst_of_constantCoeff_zero hb), sub_eq_zero]
  refine finsum_congr fun d => ?_
  by_cases hd : coeff d e = 0
  · simp [hd]
  have h2 : 2 ≤ d.degree := by exact_mod_cast he.trans (order_le hd)
  have h := (le_order_prod_pow_sub hm (fun i => one_le_order_iff_constCoeff_eq_zero.2 (ha i))
    (fun i => one_le_order_iff_constCoeff_eq_zero.2 (hb i)) hab d).2.2
  have h0 := coeff_eq_zero_of_le_order h (u := u) (by omega)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]

/-- Substituting series with zero constant terms into a series of order at least `2` gives a
series of order at least `2`. -/
theorem two_le_order_subst {a : σ → MvPowerSeries τ A} (ha : ∀ i, constantCoeff (a i) = 0)
    {f : MvPowerSeries σ A} (hf : 2 ≤ f.order) : 2 ≤ (subst a f).order := by
  have h := le_order_subst_sub_subst (le_refl 1) ha (b := 0) (fun _ => by simp) (fun j => by
    rw [Pi.zero_apply, sub_zero, Nat.cast_one]
    exact one_le_order_iff_constCoeff_eq_zero.2 (ha j)) hf
  rw [subst_zero_of_constantCoeff_zero
    (one_le_order_iff_constCoeff_eq_zero.1 (le_trans (by norm_num) hf)), sub_zero] at h
  exact_mod_cast h

end Order

section Inverse

variable {A σ : Type*} [CommRing A] [Finite σ]

omit [Finite σ] in
theorem constantCoeff_eq_zero_of_two_le_order {f : MvPowerSeries σ A} (hf : 2 ≤ f.order) :
    constantCoeff f = 0 :=
  one_le_order_iff_constCoeff_eq_zero.1 (le_trans (by norm_num) hf)

/-- The approximations `h_0 = X`, `h_{k+1} = X - e(h_k)` of the inverse of `X + e`. -/
noncomputable def inverseApprox (e : σ → MvPowerSeries σ A) : ℕ → σ → MvPowerSeries σ A
  | 0 => X
  | k + 1 => fun i => X i - subst (inverseApprox e k) (e i)

variable {e : σ → MvPowerSeries σ A}

omit [Finite σ] in
theorem inverseApprox_zero (e : σ → MvPowerSeries σ A) : inverseApprox e 0 = X := rfl

omit [Finite σ] in
theorem inverseApprox_succ (e : σ → MvPowerSeries σ A) (k : ℕ) (i : σ) :
    inverseApprox e (k + 1) i = X i - subst (inverseApprox e k) (e i) := rfl

theorem constantCoeff_inverseApprox (he : ∀ i, 2 ≤ (e i).order) (k : ℕ) (i : σ) :
    constantCoeff (inverseApprox e k i) = 0 := by
  induction k generalizing i with
  | zero => simp [inverseApprox_zero]
  | succ k ih =>
    rw [inverseApprox_succ, map_sub, constantCoeff_X, constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero ih) ih (constantCoeff_eq_zero_of_two_le_order (he i)),
      sub_zero]

theorem le_order_inverseApprox_succ_sub (he : ∀ i, 2 ≤ (e i).order) (k : ℕ) (i : σ) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (inverseApprox e (k + 1) i - inverseApprox e k i).order := by
  induction k generalizing i with
  | zero =>
    rw [inverseApprox_succ, inverseApprox_zero, congrFun subst_self, id,
      show X i - e i - X i = -e i by ring, order_neg]
    exact le_trans (by norm_num) (he i)
  | succ k ih =>
    rw [inverseApprox_succ, inverseApprox_succ e k,
      show ∀ x y z : MvPowerSeries σ A, x - y - (x - z) = -(y - z) by intros; ring, order_neg]
    exact le_order_subst_sub_subst (by omega) (constantCoeff_inverseApprox he _)
      (constantCoeff_inverseApprox he _) ih (he i)

/-- The coefficient of exponent `u` of `h_n` does not depend on `n ≥ |u|`. -/
theorem coeff_inverseApprox_of_le (he : ∀ i, 2 ≤ (e i).order) {u : σ →₀ ℕ} {n : ℕ}
    (hn : u.degree ≤ n) (i : σ) :
    coeff u (inverseApprox e n i) = coeff u (inverseApprox e u.degree i) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h := coeff_eq_zero_of_le_order (le_order_inverseApprox_succ_sub he n i) (u := u)
      (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [h, ih]

/-- The inverse of `X + e` for substitution, when each `e_i` has order at least `2`: the
coefficientwise limit of the `h_k`. -/
noncomputable def inverse (e : σ → MvPowerSeries σ A) (i : σ) : MvPowerSeries σ A :=
  fun u => coeff u (inverseApprox e u.degree i)

theorem coeff_inverse (he : ∀ i, 2 ≤ (e i).order) {u : σ →₀ ℕ} {n : ℕ} (hn : u.degree ≤ n)
    (i : σ) : coeff u (inverse e i) = coeff u (inverseApprox e n i) := by
  exact (coeff_inverseApprox_of_le he hn i).symm

theorem constantCoeff_inverse (he : ∀ i, 2 ≤ (e i).order) (i : σ) :
    constantCoeff (inverse e i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_inverse he (n := 0) (by simp),
    coeff_zero_eq_constantCoeff_apply, constantCoeff_inverseApprox he]

theorem hasSubst_inverse (he : ∀ i, 2 ≤ (e i).order) : HasSubst (inverse e) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_inverse he)

theorem le_order_inverse_sub (he : ∀ i, 2 ≤ (e i).order) (n : ℕ) (i : σ) :
    (n : ℕ∞) ≤ (inverse e i - inverseApprox e n i).order :=
  nat_le_order fun u hu => by rw [map_sub, coeff_inverse he hu.le, sub_self]

/-- `h = X - e(h)`. -/
theorem inverse_eq (he : ∀ i, 2 ≤ (e i).order) (i : σ) :
    inverse e i = X i - subst (inverse e) (e i) := by
  ext u
  have h := coeff_eq_zero_of_le_order (le_order_subst_sub_subst (by omega : 1 ≤ u.degree + 1)
    (constantCoeff_inverse he) (constantCoeff_inverseApprox he _)
    (le_order_inverse_sub he (u.degree + 1)) (he i)) (u := u) (by omega)
  rw [map_sub, sub_eq_zero] at h
  rw [coeff_inverse he (n := u.degree + 2) (by omega), inverseApprox_succ, map_sub, map_sub, h]

/-- **The formal inverse function theorem**, right inverse: `(X + e)(h) = X`. -/
theorem subst_inverse (he : ∀ i, 2 ≤ (e i).order) (i : σ) :
    subst (inverse e) (X i + e i) = X i := by
  rw [subst_add (hasSubst_inverse he), subst_X (hasSubst_inverse he), inverse_eq he i]
  ring

omit [Finite σ] in
theorem constantCoeff_X_add (he : ∀ i, 2 ≤ (e i).order) (i : σ) :
    constantCoeff (X i + e i : MvPowerSeries σ A) = 0 := by
  rw [map_add, constantCoeff_X, constantCoeff_eq_zero_of_two_le_order (he i), add_zero]

/-- The inverse is again of the form `X + e'` with `e'` of order at least `2`. -/
theorem two_le_order_inverse_sub_X (he : ∀ i, 2 ≤ (e i).order) (i : σ) :
    2 ≤ (inverse e i - X i).order := by
  rw [inverse_eq he i, show X i - subst (inverse e) (e i) - X i = -subst (inverse e) (e i) by ring,
    order_neg]
  exact two_le_order_subst (constantCoeff_inverse he) (he i)

/-- **The formal inverse function theorem**, left inverse: `h(X + e) = X`. -/
theorem subst_inverse_left (he : ∀ i, 2 ≤ (e i).order) (i : σ) :
    subst (fun j => X j + e j) (inverse e i) = X i := by
  set e' : σ → MvPowerSeries σ A := fun j => inverse e j - X j
  have he' : ∀ j, 2 ≤ (e' j).order := two_le_order_inverse_sub_X he
  have hK : ∀ j, subst (inverse e') (inverse e j) = X j := fun j => by
    simpa [e'] using subst_inverse he' j
  have hKg : inverse e' = fun j => X j + e j := by
    funext s
    have h := subst_comp_subst_apply (hasSubst_inverse he) (hasSubst_inverse he') (X s + e s)
    rw [subst_inverse he s, subst_X (hasSubst_inverse he')] at h
    rw [h]
    simp only [hK]
    exact congrFun subst_self _
  rw [← hKg, hK]

/-- The inverse is unique. -/
theorem eq_inverse_of_subst_eq_X (he : ∀ i, 2 ≤ (e i).order) {h : σ → MvPowerSeries σ A}
    (h0 : ∀ i, constantCoeff (h i) = 0) (hh : ∀ i, subst h (X i + e i) = X i) :
    h = inverse e := by
  have hs := hasSubst_of_constantCoeff_zero h0
  have hg : HasSubst fun j => X j + e j := hasSubst_of_constantCoeff_zero (constantCoeff_X_add he)
  funext j
  have h1 := subst_comp_subst_apply hg hs (inverse e j)
  rw [subst_inverse_left he j, subst_X hs] at h1
  rw [h1]
  simp only [hh]
  exact congrFun (subst_self (R := A)) _

end Inverse

section Norm

variable {A σ : Type*} [CommRing A] [Finite σ] {v : MulRingSeminorm A} {r : σ → ℝ}
  {e : σ → MvPowerSeries σ A}

omit [Finite σ] in
theorem gaussNorm_neg (f : MvPowerSeries σ A) : gaussNorm v r (-f) = gaussNorm v r f := by
  simp only [gaussNorm_eq_iSup_gaussTerm, gaussTerm, map_neg, map_neg_eq_map]

omit [Finite σ] in
theorem isGaussBounded_X (hr : ∀ i, 0 < r i) (i : σ) :
    IsGaussBounded v r (X i : MvPowerSeries σ A) := by
  simpa using isGaussBounded_coe (v := v) hr (MvPolynomial.X i : MvPolynomial σ A)

/-- If `|e_i|_r ≤ r_i`, every approximation `h_k` maps the polydisc of radii `r` into itself. -/
theorem gaussNorm_inverseApprox_le (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    (he : ∀ i, 2 ≤ (e i).order) (hb : ∀ i, IsGaussBounded v r (e i))
    (hle : ∀ i, gaussNorm v r (e i) ≤ r i) (k : ℕ) (i : σ) :
    IsGaussBounded v r (inverseApprox e k i) ∧ gaussNorm v r (inverseApprox e k i) ≤ r i := by
  induction k generalizing i with
  | zero => exact ⟨isGaussBounded_X hr i, (gaussNorm_X hr i).le⟩
  | succ k ih =>
    have hs := hasSubst_of_constantCoeff_zero (constantCoeff_inverseApprox he k)
    have hsb := IsGaussBounded.subst hv hr hs (fun j => (ih j).1) (fun j => (ih j).2) (hb i)
    rw [inverseApprox_succ, sub_eq_add_neg]
    refine ⟨(isGaussBounded_X hr i).add hv hr hsb.neg,
      (gaussNorm_add_le_of_isGaussBounded hv hr (isGaussBounded_X hr i) hsb.neg).trans
        (max_le (gaussNorm_X hr i).le ?_)⟩
    rw [gaussNorm_neg]
    exact (gaussNorm_subst_le hv hr hs (fun j => (ih j).1) (fun j => (ih j).2) (hb i)).trans
      (hle i)

/-- If `|e_i|_r ≤ r_i`, the inverse of `X + e` is bounded with `|h_i|_r ≤ r_i`. -/
theorem gaussNorm_inverse_le (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    (he : ∀ i, 2 ≤ (e i).order) (hb : ∀ i, IsGaussBounded v r (e i))
    (hle : ∀ i, gaussNorm v r (e i) ≤ r i) (i : σ) :
    IsGaussBounded v r (inverse e i) ∧ gaussNorm v r (inverse e i) ≤ r i := by
  have hterm : ∀ u, gaussTerm v r (inverse e i) u ≤ r i := fun u => by
    have h := gaussNorm_inverseApprox_le hv hr he hb hle u.degree i
    rw [gaussTerm, coeff_inverse he le_rfl]
    exact (h.1.gaussTerm_le u).trans h.2
  exact ⟨⟨r i, hterm⟩, gaussNorm_le_of_forall_le (hr i).le hterm⟩

/-- If `|e_i|_r ≤ r_i`, the inverse `h` of `X + e` satisfies `|h_i - X_i|_r ≤ |e_i|_r`. -/
theorem gaussNorm_inverse_sub_X_le (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    (he : ∀ i, 2 ≤ (e i).order) (hb : ∀ i, IsGaussBounded v r (e i))
    (hle : ∀ i, gaussNorm v r (e i) ≤ r i) (i : σ) :
    gaussNorm v r (inverse e i - X i) ≤ gaussNorm v r (e i) := by
  have h := gaussNorm_inverse_le hv hr he hb hle
  rw [inverse_eq he i, show X i - subst (inverse e) (e i) - X i = -subst (inverse e) (e i) by ring,
    gaussNorm_neg]
  exact gaussNorm_subst_le hv hr (hasSubst_inverse he) (fun j => (h j).1) (fun j => (h j).2)
    (hb i)

end Norm

section Linear

variable {A σ : Type*} [CommRing A] [Fintype σ]

/-- The linear substitution `X_i ↦ ∑_j M_ij X_j` of a square matrix `M`. -/
noncomputable def linearSubst (M : Matrix σ σ A) (i : σ) : MvPowerSeries σ A :=
  ∑ j, M i j • X j

theorem constantCoeff_linearSubst (M : Matrix σ σ A) (i : σ) :
    constantCoeff (linearSubst M i) = 0 := by
  simp [linearSubst]

theorem hasSubst_linearSubst (M : Matrix σ σ A) : HasSubst (linearSubst M) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_linearSubst M)

theorem subst_linearSubst {a : σ → MvPowerSeries σ A} (ha : HasSubst a) (M : Matrix σ σ A)
    (i : σ) : subst a (linearSubst M i) = ∑ j, M i j • a j := by
  rw [← coe_substAlgHom ha, linearSubst, map_sum]
  simp only [map_smul, substAlgHom_X]

theorem subst_linearSubst_linearSubst (M N : Matrix σ σ A) (i : σ) :
    subst (linearSubst N) (linearSubst M i) = linearSubst (M * N) i := by
  rw [subst_linearSubst (hasSubst_linearSubst N), linearSubst]
  simp only [linearSubst, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem linearSubst_one [DecidableEq σ] (i : σ) : linearSubst (1 : Matrix σ σ A) i = X i := by
  simp [linearSubst, Matrix.one_apply, ite_smul]

variable [DecidableEq σ]

/-- The inverse of a series `g` with invertible linear part `M`, `N` being the inverse matrix:
the linear substitution of `N` followed by the inverse of `g(NX)`, which is tangent to the
identity. -/
noncomputable def inverseLinear (N : Matrix σ σ A) (g : σ → MvPowerSeries σ A) (i : σ) :
    MvPowerSeries σ A :=
  subst (inverse fun j => subst (linearSubst N) (g j) - X j) (linearSubst N i)

/-- **The formal inverse function theorem** for series with invertible linear part. If
`g_i - ∑_j M_ij X_j` has order at least `2` and `MN = NM = 1`, then `h = Polydisc.inverseLinear N g`
is a two sided inverse of `g` for substitution. -/
theorem inverseLinear_spec {M N : Matrix σ σ A} (hMN : M * N = 1) (hNM : N * M = 1)
    {g : σ → MvPowerSeries σ A} (hg : ∀ i, 2 ≤ (g i - linearSubst M i).order) :
    (∀ i, constantCoeff (inverseLinear N g i) = 0) ∧
      (∀ i, subst (inverseLinear N g) (g i) = X i) ∧
      ∀ i, subst g (inverseLinear N g i) = X i := by
  set ℓ := linearSubst (A := A) N
  set e : σ → MvPowerSeries σ A := fun j => subst ℓ (g j) - X j
  have hℓ : HasSubst ℓ := hasSubst_linearSubst N
  have hg0 : ∀ i, constantCoeff (g i) = 0 := fun i => by
    rw [show g i = (g i - linearSubst M i) + linearSubst M i by ring, map_add,
      constantCoeff_eq_zero_of_two_le_order (hg i), constantCoeff_linearSubst, add_zero]
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg0
  have he : ∀ i, 2 ≤ (e i).order := fun i => by
    have h := two_le_order_subst (constantCoeff_linearSubst N) (hg i)
    rwa [subst_sub hℓ, subst_linearSubst_linearSubst, hMN, linearSubst_one] at h
  have hH := hasSubst_inverse he
  have hge : (fun j => X j + e j) = fun j => subst ℓ (g j) := by
    funext j
    simp only [e]
    ring
  have h0 : ∀ i, constantCoeff (inverseLinear N g i) = 0 := fun i =>
    constantCoeff_subst_eq_zero hH (constantCoeff_inverse he) (constantCoeff_linearSubst N i)
  refine ⟨h0, fun i => ?_, fun i => ?_⟩
  · have h := subst_comp_subst_apply hℓ hH (g i)
    rw [← congrFun hge i, subst_inverse he i] at h
    exact h.symm
  · -- `g` is `g(NX)` composed with the linear substitution of `M`
    have hgM : (fun j => subst (linearSubst M) (subst ℓ (g j))) = g := by
      funext j
      rw [subst_comp_subst_apply hℓ (hasSubst_linearSubst M)]
      simp only [ℓ, subst_linearSubst_linearSubst, hNM, linearSubst_one]
      exact congrFun (subst_self (R := A)) _
    have hgH : ∀ t, subst g (inverse e t) = linearSubst M t := fun t => by
      have hg' : HasSubst fun j => subst ℓ (g j) := hasSubst_of_constantCoeff_zero fun j =>
        constantCoeff_subst_eq_zero hℓ (constantCoeff_linearSubst N) (hg0 j)
      have h : subst (linearSubst M) (subst (fun j => subst ℓ (g j)) (inverse e t)) =
          subst (fun j => subst (linearSubst M) (subst ℓ (g j))) (inverse e t) :=
        subst_comp_subst_apply hg' (hasSubst_linearSubst M) _
      rw [hgM, ← hge, subst_inverse_left he t, subst_X (hasSubst_linearSubst M)] at h
      exact h.symm
    rw [inverseLinear, subst_comp_subst_apply hH hgs]
    simp only [hgH]
    rw [subst_linearSubst_linearSubst, hNM, linearSubst_one]

end Linear

end Singularity.Polydisc
