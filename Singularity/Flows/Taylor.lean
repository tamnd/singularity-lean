/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Flows.HasseSchmidt
import Singularity.Monomialization.PBasis.Taylor

/-!
# The exact group law of the Taylor map

This file proves Corollary 18.2.6(a) and (b) of Volume 10 and the equivalent form of Definition 18.2.2. Corollary 18.2.6(a) is Theorem 3.3.5(b). Let `B` be a finite `p`-basis of a field `K` and `T_B : K → K[[X]]` its Taylor map (`Singularity.IsRingPBasis.taylor`). Applying `T_B` coefficientwise in new variables `Y` to `T_B(g)` gives the same as substituting `X + Y` for `X` in `T_B(g)`:

  `T_B^{(Y)} ∘ T_B^{(X)} = T_B^{(X + Y)}`.

Both sides are ring maps `K → K[[X, Y]]` with constant term the identity that send `b ∈ B` to `b + X_b + Y_b`, so they agree by the uniqueness in Theorem 3.3.5(c) with `2|B|` variables.

The variables `X, Y` are indexed by `ι ⊕ ι`, with `X_i = X (inl i)` and `Y_i = X (inr i)`. In one variable the coefficient of `s^m t^l` in `f(s + t)` is `C(m + l, l)` times the coefficient of `u^{m + l}` in `f(u)` (`Singularity.coeff_subst_inl_add_inr`). This gives the equivalence of Definition 18.2.2: a Hasse-Schmidt map `θ` satisfies `θ_m θ_l = C(m + l, l) θ_{m + l}` if and only if `θ^{(t)} ∘ θ^{(s)} = θ^{(s + t)}`. Corollary 18.2.6(b) follows by the uniqueness in Theorem 3.3.5(c) with two variables. In several variables the coefficient of `X^I Y^J` in `f(X + Y)` is `C(I + J, I)` times the coefficient of `X^{I + J}` in `f(X)` (`Singularity.coeff_subst_X_inl_add_X_inr`), and this gives the identity of Hasse derivatives `D^{(J)} D^{(I)} = C(I + J, I) D^{(I + J)}`.

## Main definitions

* `Singularity.sumFlatten`: the ring map `R[[X]][[Y]] → R[[X, Y]]`, with `X` indexed by `σ` and `Y` by `τ`.
* `Singularity.extendCoeffwise θ`: for a ring map `θ : R → R[[Y]]`, the ring map `R[[X]] → R[[X, Y]]` that applies `θ` to each coefficient, `∑_I h_I X^I ↦ ∑_I θ(h_I) X^I`.

## Main results

* `Singularity.IsRingPBasis.taylor_comp`: Corollary 18.2.6(a), the exact group law of the Taylor map.
* `Singularity.IsRingPBasis.coeff_taylor_coeff_taylor`: Corollary 18.2.6(a), the binomial form `D^{(J)} D^{(I)} = C(I + J, I) D^{(I + J)}`.
* `Singularity.HasseSchmidtMap.isIterative_iff`: the equivalent form of Definition 18.2.2.
* `Singularity.HasseSchmidtMap.isIterative_of_isRingPBasis`: Corollary 18.2.6(b), a translation along a member of a finite `p`-basis that fixes its step is iterative.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity

section Flatten

variable {σ τ R : Type*} [CommSemiring R]

variable (σ τ) in
/-- The splitting `ℕ^{(σ ⊕ τ)} ≅ ℕ^{(σ)} × ℕ^{(τ)}` of the exponents of `X^I Y^J`. -/
def sumSplit : (σ ⊕ τ →₀ ℕ) ≃+ (σ →₀ ℕ) × (τ →₀ ℕ) := Finsupp.sumFinsuppAddEquivProdFinsupp

/-- The underlying function of `Singularity.sumFlatten`: the coefficient of `X^I Y^J` is the coefficient of `Y^J` in the coefficient of `X^I`. -/
def sumFlattenFun (F : MvPowerSeries σ (MvPowerSeries τ R)) : MvPowerSeries (σ ⊕ τ) R :=
  fun n => coeff (sumSplit σ τ n).2
    (coeff (sumSplit σ τ n).1 F)

theorem coeff_sumFlattenFun (F : MvPowerSeries σ (MvPowerSeries τ R)) (n : σ ⊕ τ →₀ ℕ) :
    coeff n (sumFlattenFun F) = coeff (sumSplit σ τ n).2
      (coeff (sumSplit σ τ n).1 F) := rfl

/-- The ring map `R[[X]][[Y]] → R[[X, Y]]` with `X` indexed by `σ` and `Y` by `τ`: the coefficient of `X^I Y^J` is the coefficient of `Y^J` in the coefficient of `X^I`. -/
def sumFlatten : MvPowerSeries σ (MvPowerSeries τ R) →+* MvPowerSeries (σ ⊕ τ) R where
  toFun := sumFlattenFun
  map_one' := by
    classical
    ext n
    have h : n = 0 ↔ (sumSplit σ τ n).1 = 0 ∧ (sumSplit σ τ n).2 = 0 := by
      rw [← EmbeddingLike.map_eq_zero_iff (f := sumSplit σ τ), Prod.ext_iff, Prod.fst_zero,
        Prod.snd_zero]
    rw [coeff_sumFlattenFun, coeff_one, coeff_one]
    by_cases h1 : (sumSplit σ τ n).1 = 0 <;> by_cases h2 : (sumSplit σ τ n).2 = 0 <;>
      simp [h, h1, h2, coeff_one]
  map_mul' F G := by
    classical
    ext n
    rw [coeff_sumFlattenFun, coeff_mul, map_sum, coeff_mul]
    simp_rw [coeff_mul, coeff_sumFlattenFun]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun q => ((sumSplit σ τ).symm (q.1.1, q.2.1), (sumSplit σ τ).symm (q.1.2, q.2.2)))
      (fun u => (((sumSplit σ τ u.1).1, (sumSplit σ τ u.2).1),
        ((sumSplit σ τ u.1).2, (sumSplit σ τ u.2).2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at h ⊢
      rw [← map_add, Prod.mk_add_mk, h.1, h.2, Prod.mk.eta, (sumSplit σ τ).symm_apply_apply]
    · rintro ⟨u, w⟩ h
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at h ⊢
      rw [← h, map_add]
      exact ⟨rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ -
      simp
    · rintro ⟨u, w⟩ -
      simp
    · rintro ⟨⟨a, b⟩, c, d⟩ -
      simp
  map_zero' := by
    ext n
    rw [coeff_sumFlattenFun]
    simp
  map_add' F G := by
    ext n
    rw [coeff_sumFlattenFun]
    simp [coeff_sumFlattenFun]

/-- The coefficient of `X^I Y^J` in `sumFlatten F` is the coefficient of `Y^J` in the coefficient of `X^I` in `F`. -/
theorem coeff_sumFlatten (F : MvPowerSeries σ (MvPowerSeries τ R)) (n : σ ⊕ τ →₀ ℕ) :
    coeff n (sumFlatten F) = coeff (sumSplit σ τ n).2 (coeff (sumSplit σ τ n).1 F) := rfl

/-- `sumFlatten` sends the monomial `(c Y^J) X^I` to `c X^I Y^J`. -/
theorem sumFlatten_monomial (a : σ →₀ ℕ) (b : τ →₀ ℕ) (c : R) :
    sumFlatten (monomial a (monomial b c)) = monomial ((sumSplit σ τ).symm (a, b)) c := by
  classical
  ext n
  have h : n = (sumSplit σ τ).symm (a, b) ↔ (sumSplit σ τ n).1 = a ∧ (sumSplit σ τ n).2 = b := by
    rw [AddEquiv.eq_symm_apply, Prod.ext_iff]
  rw [coeff_sumFlatten, coeff_monomial, coeff_monomial]
  by_cases h1 : (sumSplit σ τ n).1 = a <;> by_cases h2 : (sumSplit σ τ n).2 = b <;>
    simp [h, h1, h2, coeff_monomial]

@[simp]
theorem sumFlatten_C_C (c : R) :
    sumFlatten (C (C c) : MvPowerSeries σ (MvPowerSeries τ R)) = C c := by
  rw [← monomial_zero_eq_C_apply, ← monomial_zero_eq_C_apply, sumFlatten_monomial,
    ← Prod.zero_eq_mk, map_zero, monomial_zero_eq_C_apply]

@[simp]
theorem sumFlatten_C_X (j : τ) :
    sumFlatten (C (X j) : MvPowerSeries σ (MvPowerSeries τ R)) = X (Sum.inr j) := by
  have h : (sumSplit σ τ).symm (0, Finsupp.single j 1) = Finsupp.single (Sum.inr j) 1 := by
    rw [AddEquiv.symm_apply_eq]
    ext k <;> simp [sumSplit]
  rw [X_def, ← monomial_zero_eq_C_apply, sumFlatten_monomial, X_def, h]

@[simp]
theorem sumFlatten_X (i : σ) :
    sumFlatten (X i : MvPowerSeries σ (MvPowerSeries τ R)) = X (Sum.inl i) := by
  have h : (sumSplit σ τ).symm (Finsupp.single i 1, 0) = Finsupp.single (Sum.inl i) 1 := by
    rw [AddEquiv.symm_apply_eq]
    ext k <;> simp [sumSplit]
  rw [X_def, ← map_one (C : R →+* MvPowerSeries τ R), ← monomial_zero_eq_C_apply,
    sumFlatten_monomial, X_def, h]

/-- The ring map `R[[X]] → R[[X, Y]]` that applies `θ : R → R[[Y]]` to each coefficient, `∑_I h_I X^I ↦ ∑_I θ(h_I) X^I`. This is the coefficientwise extension of Section 18.2. -/
def extendCoeffwise (θ : R →+* MvPowerSeries τ R) : MvPowerSeries σ R →+* MvPowerSeries (σ ⊕ τ) R :=
  sumFlatten.comp (MvPowerSeries.map θ)

/-- The coefficient of `X^I Y^J` in the coefficientwise extension of `θ` is the coefficient of `Y^J` in `θ(h_I)`. -/
theorem coeff_extendCoeffwise (θ : R →+* MvPowerSeries τ R) (f : MvPowerSeries σ R)
    (n : σ ⊕ τ →₀ ℕ) :
    coeff n (extendCoeffwise θ f) = coeff (sumSplit σ τ n).2 (θ (coeff (sumSplit σ τ n).1 f)) :=
  rfl

theorem constantCoeff_extendCoeffwise (θ : R →+* MvPowerSeries τ R) (f : MvPowerSeries σ R) :
    constantCoeff (extendCoeffwise θ f) = constantCoeff (θ (constantCoeff f)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_extendCoeffwise, map_zero, Prod.fst_zero,
    Prod.snd_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

end Flatten

section Subst

variable {σ τ R : Type*} [CommRing R]

/-- A substitution of series without constant terms keeps the constant term. -/
theorem constantCoeff_subst_of_constantCoeff_zero {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha' : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hf : constantCoeff (f - C (constantCoeff f)) = 0 := by
    rw [map_sub, constantCoeff_C, sub_self]
  rw [← add_sub_cancel (C (constantCoeff f)) f, subst_add ha, subst_C, map_add,
    constantCoeff_subst_eq_zero ha ha' hf, constantCoeff_C, add_zero, add_sub_cancel]

/-- The coefficient of `s^m t^l` in `f(s + t)` is `C(m + l, l)` times the coefficient of `u^{m + l}` in `f(u)`. The variable `s` is `X (inl ())` and `t` is `X (inr ())`. -/
theorem coeff_subst_inl_add_inr (f : MvPowerSeries Unit R) (m l : ℕ) :
    coeff ((sumSplit Unit Unit).symm (Finsupp.single () m, Finsupp.single () l))
        (subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R)) f) =
      ((m + l).choose l : R) * coeff (Finsupp.single () (m + l)) f := by
  classical
  have ha : HasSubst (fun _ : Unit => (X (Sum.inl ()) + X (Sum.inr ()) :
      MvPowerSeries (Unit ⊕ Unit) R)) := hasSubst_of_constantCoeff_zero fun _ => by simp
  have hn : (sumSplit Unit Unit).symm (Finsupp.single () m, Finsupp.single () l) =
      Finsupp.single (Sum.inl ()) m + Finsupp.single (Sum.inr ()) l := by
    rw [AddEquiv.symm_apply_eq]
    ext <;> simp [sumSplit]
  have key : ∀ a b : ℕ, Finsupp.single (Sum.inl ()) a + Finsupp.single (Sum.inr ()) b =
      Finsupp.single (Sum.inl ()) m + Finsupp.single (Sum.inr ()) l ↔ a = m ∧ b = l := by
    refine fun a b => ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
    · simpa using DFunLike.congr_fun h (Sum.inl ())
    · simpa using DFunLike.congr_fun h (Sum.inr ())
  have hpow : ∀ k, coeff (Finsupp.single (Sum.inl ()) m + Finsupp.single (Sum.inr ()) l)
      ((X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R) ^ k) =
      if k = m + l then ((m + l).choose l : R) else 0 := by
    intro k
    rw [add_pow, map_sum]
    simp_rw [X_pow_eq, monomial_mul_monomial, one_mul, ← map_natCast (C (σ := Unit ⊕ Unit) (R := R)),
      coeff_mul_C, coeff_monomial, eq_comm (a := Finsupp.single (Sum.inl ()) m + _), key,
      ite_mul, one_mul, zero_mul]
    split_ifs with hk
    · subst hk
      rw [Finset.sum_eq_single m]
      · rw [Nat.choose_symm_add]
        simp
      · intro b _ hb
        simp [hb]
      · intro hm
        simp at hm
    · refine Finset.sum_eq_zero fun j hj => ite_eq_right_iff.mpr ?_
      rintro ⟨rfl, h⟩
      rw [Finset.mem_range] at hj
      exact absurd (by omega) hk
  rw [hn, coeff_subst ha, finsum_eq_single _ (Finsupp.single () (m + l))]
  · rw [Finsupp.prod_single_index (by simp), hpow, ite_eq_left rfl, smul_eq_mul, mul_comm]
  · intro d hd
    rw [Finsupp.unique_single d, Finsupp.prod_single_index (by simp), hpow, smul_eq_mul]
    split_ifs with h
    · exact absurd (by rw [Finsupp.unique_single d, h]) hd
    · rw [mul_zero]

/-- The binomial theorem in `R[[X, Y]]`: `(X_s + Y_s)^n = ∑_m C(n, m) X_s^m Y_s^{n - m}`, with `X_s = X (inl s)` and `Y_s = X (inr s)`. -/
theorem X_inl_add_X_inr_pow (s : σ) (n : ℕ) :
    (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n =
      ∑ m ∈ Finset.range (n + 1), monomial
        (Finsupp.single (Sum.inl s) m + Finsupp.single (Sum.inr s) (n - m)) (n.choose m : R) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul,
    ← map_natCast (C (σ := σ ⊕ σ) (R := R)), ← monomial_zero_eq_C_apply, monomial_mul_monomial,
    add_zero, one_mul]

/-- The coefficient of `X^I Y^J` in `∏_s (X_s + Y_s)^{d_s}` is `∏_s C(d_s, I_s)` if `d = I + J`, and `0` otherwise. -/
theorem coeff_prod_X_inl_add_X_inr_pow [Fintype σ] [DecidableEq σ] (d I J : σ →₀ ℕ) :
    coeff ((sumSplit σ σ).symm (I, J))
        (∏ s, (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ d s) =
      if d = I + J then ∏ s, ((d s).choose (I s) : R) else 0 := by
  have hn (n : σ ⊕ σ →₀ ℕ) : (sumSplit σ σ).symm (I, J) = n ↔
      (∀ t, I t = n (Sum.inl t)) ∧ ∀ t, J t = n (Sum.inr t) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      simp [sumSplit]
    · ext (t | t) <;> simp [sumSplit, h.1, h.2]
  have key : ∀ k ∈ Fintype.piFinset fun s => Finset.range (d s + 1),
      (sumSplit σ σ).symm (I, J) = ∑ s, (Finsupp.single (Sum.inl s) (k s) +
        Finsupp.single (Sum.inr s) (d s - k s)) ↔ k = ⇑I ∧ d = I + J := by
    intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [hn]
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, ite_false, add_zero, zero_add, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    refine ⟨fun h => ⟨funext fun t => (h.1 t).symm, Finsupp.ext fun t => ?_⟩, fun h => ⟨fun t => ?_, fun t => ?_⟩⟩
    · rw [Finsupp.add_apply, h.1 t, h.2 t]
      have := hk t
      omega
    · rw [h.1]
    · rw [h.2, h.1, Finsupp.add_apply]
      omega
  simp_rw [X_inl_add_X_inr_pow, Finset.prod_univ_sum, prod_monomial, map_sum, coeff_monomial]
  have h : ∀ k ∈ Fintype.piFinset fun s => Finset.range (d s + 1),
      (if (sumSplit σ σ).symm (I, J) = ∑ s, (Finsupp.single (Sum.inl s) (k s) +
        Finsupp.single (Sum.inr s) (d s - k s)) then ∏ s, ((d s).choose (k s) : R) else 0) =
      if k = ⇑I ∧ d = I + J then ∏ s, ((d s).choose (I s) : R) else 0 := by
    intro k hk
    simp only [key k hk]
    split_ifs with hk'
    · rw [hk'.1]
    all_goals rfl
  rw [Finset.sum_congr rfl h]
  by_cases hd : d = I + J
  · subst hd
    simp [Fintype.mem_piFinset]
  · simp [hd]

/-- The coefficient of `X^I Y^J` in `f(X + Y)` is `C(I + J, I)` times the coefficient of `X^{I + J}` in `f(X)`, where `C(I + J, I) = ∏_s C(I_s + J_s, I_s)`. The variables are `X_s = X (inl s)` and `Y_s = X (inr s)`. -/
theorem coeff_subst_X_inl_add_X_inr [Fintype σ] (f : MvPowerSeries σ R) (I J : σ →₀ ℕ) :
    coeff ((sumSplit σ σ).symm (I, J))
        (subst (fun s => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) f) =
      (∏ s, ((I s + J s).choose (I s) : R)) * coeff (I + J) f := by
  classical
  have ha : HasSubst (fun s => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) :=
    hasSubst_of_constantCoeff_zero fun s => by simp
  rw [coeff_subst ha, finsum_eq_single _ (I + J)]
  · rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, coeff_prod_X_inl_add_X_inr_pow, smul_eq_mul,
      mul_comm]
    simp
  · intro d hd
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, coeff_prod_X_inl_add_X_inr_pow, smul_eq_mul]
    simp [hd]

end Subst

/-- An exponent `n` in the two variables `s = X (inl ())` and `t = X (inr ())` is the exponent of `s^{n_s} t^{n_t}`. -/
theorem eq_sumSplit_symm (n : Unit ⊕ Unit →₀ ℕ) : n = (sumSplit Unit Unit).symm
    (Finsupp.single () (n (Sum.inl ())), Finsupp.single () (n (Sum.inr ()))) := by
  rw [AddEquiv.eq_symm_apply]
  ext <;> simp [sumSplit]

namespace HasseSchmidtMap

variable {K : Type*} [CommRing K] (θ : HasseSchmidtMap K)

/-- The coefficient of `s^l t^m` in `θ^{(t)}(θ^{(s)}(g))` is `θ_m(θ_l(g))`. The variable `s` is `X (inl ())`, and `θ^{(t)}` is `θ` applied coefficientwise with values in the variable `t = X (inr ())`. -/
theorem coeff_extendCoeffwise_apply (g : K) (l m : ℕ) :
    MvPowerSeries.coeff ((sumSplit Unit Unit).symm (Finsupp.single () l, Finsupp.single () m))
        (extendCoeffwise θ.toRingHom (θ.toRingHom g)) = θ.coeff m (θ.coeff l g) := by
  rw [coeff_extendCoeffwise, AddEquiv.apply_symm_apply, θ.coeff_apply, θ.coeff_apply]
  rfl

/-- **Definition 18.2.2**, the equivalent form. A Hasse-Schmidt map `θ` is iterative if and only if `θ^{(t)} ∘ θ^{(s)} = θ^{(s + t)}` as maps `K → K[[s, t]]`, where `θ^{(t)}` is applied coefficientwise to `θ^{(s)}(g)`. The variables are `s = X (inl ())` and `t = X (inr ())`. -/
theorem isIterative_iff : θ.IsIterative ↔ ∀ g, extendCoeffwise θ.toRingHom (θ.toRingHom g) =
    subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K))
      (θ.toRingHom g) := by
  refine ⟨fun h g => MvPowerSeries.ext fun n => ?_, fun h m l g => ?_⟩
  · rw [eq_sumSplit_symm n, θ.coeff_extendCoeffwise_apply, coeff_subst_inl_add_inr, h,
      add_comm (n (Sum.inl ())), Nat.choose_symm_add]
    rfl
  · have := congrArg (MvPowerSeries.coeff
      ((sumSplit Unit Unit).symm (Finsupp.single () l, Finsupp.single () m))) (h g)
    rw [θ.coeff_extendCoeffwise_apply, coeff_subst_inl_add_inr] at this
    rw [this, add_comm l m, Nat.choose_symm_add]
    rfl

end HasseSchmidtMap

section Taylor

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {x : ι → K}

/-- **Corollary 18.2.6(a)**, the exact group law of the Taylor map, which is Theorem 3.3.5(b): `T_B^{(Y)} ∘ T_B^{(X)} = T_B^{(X + Y)}`. Applying `T_B` coefficientwise in the variables `Y_i = X (inr i)` to `T_B(g)` in the variables `X_i = X (inl i)` gives `T_B(g)` with `X_i + Y_i` substituted for `X_i`. -/
theorem IsRingPBasis.taylor_comp (hx : IsRingPBasis p x) (g : K) :
    extendCoeffwise hx.taylor (hx.taylor g) =
      subst (fun i => (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (ι ⊕ ι) K)) (hx.taylor g) := by
  have ha : HasSubst (fun i => (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (ι ⊕ ι) K)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  obtain ⟨θ, -, hθ⟩ := hx.existsUnique_ringHom_mvPowerSeries
    (fun i => C (x i) + X (Sum.inl i) + X (Sum.inr i)) fun i => by simp
  have h1 : (extendCoeffwise hx.taylor).comp hx.taylor = θ := hθ _ ⟨fun f => by
      rw [RingHom.comp_apply, constantCoeff_extendCoeffwise, hx.taylor_constantCoeff,
        hx.taylor_constantCoeff], fun i => by
      simp [extendCoeffwise, hx.taylor_coord]
      ring⟩
  have h2 : (substAlgHom ha).toRingHom.comp hx.taylor = θ := hθ _ ⟨fun f => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
        constantCoeff_subst_of_constantCoeff_zero ha (fun i => by simp),
        hx.taylor_constantCoeff], fun i => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
        hx.taylor_coord, subst_add ha, subst_C, subst_X ha, add_assoc]⟩
  have h := congrArg (fun φ : K →+* MvPowerSeries (ι ⊕ ι) K => φ g) (h1.trans h2.symm)
  simpa using h

/-- **Corollary 18.2.6(a)**, the binomial form, which is Theorem 3.3.5(b): `D^{(J)} D^{(I)} = C(I + J, I) D^{(I + J)}` for all `I, J ∈ ℕ^B`, where `D^{(I)} g` is the coefficient of `X^I` in `T_B(g)` and `C(I + J, I) = ∏_b C(I_b + J_b, I_b)`. -/
theorem IsRingPBasis.coeff_taylor_coeff_taylor (hx : IsRingPBasis p x) (g : K) (I J : ι →₀ ℕ) :
    coeff J (hx.taylor (coeff I (hx.taylor g))) =
      (∏ i, ((I i + J i).choose (I i) : K)) * coeff (I + J) (hx.taylor g) := by
  have h := congrArg (coeff ((sumSplit ι ι).symm (I, J))) (hx.taylor_comp g)
  rwa [coeff_extendCoeffwise, AddEquiv.apply_symm_apply, coeff_subst_X_inl_add_X_inr] at h

/-- **Corollary 18.2.6(b).** Let `x` be a finite `p`-basis of `K`, `i₀` an index and `λ ∈ K`. The translation along `x i₀` with step `λ`, the Hasse-Schmidt map `θ` with `θ(x i₀) = x i₀ + λ t` and `θ(x j) = x j` for `j ≠ i₀`, is iterative if `θ(λ) = λ`. -/
theorem HasseSchmidtMap.isIterative_of_isRingPBasis (hx : IsRingPBasis p x) (θ : HasseSchmidtMap K)
    (i₀ : ι) (lam : K)
    (h₀ : θ.toRingHom (x i₀) = PowerSeries.C (x i₀) + PowerSeries.C lam * PowerSeries.X)
    (h₁ : ∀ j, j ≠ i₀ → θ.toRingHom (x j) = PowerSeries.C (x j))
    (hlam : θ.toRingHom lam = PowerSeries.C lam) : θ.IsIterative := by
  have ha : HasSubst (fun _ : Unit => (X (Sum.inl ()) + X (Sum.inr ()) :
      MvPowerSeries (Unit ⊕ Unit) K)) := hasSubst_of_constantCoeff_zero fun _ => by simp
  have hc (f : K) : MvPowerSeries.constantCoeff (σ := Unit) (θ.toRingHom f) = f := θ.constantCoeff_apply' f
  obtain ⟨φ, -, hφ⟩ := hx.existsUnique_ringHom_mvPowerSeries (σ := Unit ⊕ Unit)
    (fun i => if i = i₀ then C (x i₀) + C lam * (X (Sum.inl ()) + X (Sum.inr ()))
      else (C (x i) : MvPowerSeries (Unit ⊕ Unit) K)) fun i => by
    split_ifs with h
    · simp [h]
    · simp
  have h1 : (extendCoeffwise θ.toRingHom).comp θ.toRingHom = φ := hφ _ ⟨fun f => by
      rw [RingHom.comp_apply, constantCoeff_extendCoeffwise, hc, hc], fun i => by
      rw [RingHom.comp_apply]
      split_ifs with h
      · subst h
        simp only [h₀, hlam, PowerSeries.C_apply, PowerSeries.X_apply, extendCoeffwise,
          RingHom.comp_apply, map_add, map_mul, map_C, map_X, sumFlatten_C_C, sumFlatten_C_X,
          sumFlatten_X]
        ring
      · simp only [h₁ i h, PowerSeries.C_apply, extendCoeffwise, RingHom.comp_apply, map_C,
          sumFlatten_C_C]⟩
  have h2 : (substAlgHom ha).toRingHom.comp θ.toRingHom = φ := hφ _ ⟨fun f => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
        constantCoeff_subst_of_constantCoeff_zero ha (fun _ => by simp), hc], fun i => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      split_ifs with h
      · subst h
        rw [h₀, PowerSeries.C_apply, PowerSeries.C_apply, PowerSeries.X_apply, map_add, map_mul,
          coe_substAlgHom, subst_C, subst_C, subst_X ha]
      · rw [h₁ i h, PowerSeries.C_apply, coe_substAlgHom, subst_C]⟩
  rw [θ.isIterative_iff]
  intro g
  have h := congrArg (fun ψ : K →+* MvPowerSeries (Unit ⊕ Unit) K => ψ g) (h1.trans h2.symm)
  simpa using h

end Taylor

end Singularity

end
