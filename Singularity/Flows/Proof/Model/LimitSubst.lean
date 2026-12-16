/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Flows.Proof.Model.ChartCoordinates
import Singularity.Flows.Proof.Polydisc.Inverse

/-!
# The limit substitution

Item F19 of the plan for Statement F (issue #1434), part 5. This file proves that step 4 of the
initial model, `Singularity.Model.ExistsLimitLinearPart`, implies step 5,
`Singularity.Model.ExistsLimitSubstitution`: over a spherically complete field `P` whose absolute
value takes all values, a family of tuples `D_c`, `1 < c ≤ c₀`, with `D_{c₀} = X` and
`D_{c'} = D_c(T)` for a `c`-automorphism `T` whenever `c' ≤ c`, has a limit `G = D_{c'}(U)` with
`1 < c' ≤ c` and `U` a `c`-automorphism, for every `c`.

Write `f(g)` for the tuple `i ↦ f_i(g)`, and a matrix for its linear substitution.

* The linear parts `A_c` of the `D_c` satisfy `A_{c₀} = 1` and `A_{c'} = A_c L`, with `L` the
  linear part of `T`, which is unitary up to `c`. Step 4 gives `B = A_c M_c` with `M_c` unitary
  up to `c`, of inverse `N_c`.
* With `E_c` the inverse of `D_c`, the tuples `Q_c = N_c(E_c(B))` are tangent to the identity,
  and for `c' ≤ c` they satisfy `Q_{c'} = V(Q_c)` with `V = N_{c'}(T⁻¹(M_c))`, which is tangent
  to the identity and bounded with weight `c³`.
* Degree by degree, spherical completeness gives a tuple `F` tangent to the identity such that
  the coefficients of degree `d` of every `Q_c(F)` are at most `c^(6(d - 1))`. These coefficients
  for the various `c` are the centres of balls of radii `c^(6(d - 1))`, and two of them differ by
  a coefficient of `(V - X)(Q_c(F))`, which only depends on the terms of degree below `d` of
  `Q_c(F)`. Since `V - X` starts in degree `2` with weight `c³`, this coefficient is small enough.
* Then `Y = Q_c(F)` is a `c⁶`-automorphism: the formal inverse function theorem bounds its
  inverse on the polydisc of radius `c⁻⁶`. With `G = B(F)`, `G = D_c(U)` for the
  `c⁷`-automorphism `U = M_c(Y)`. Replacing `c` by `c^(1/7)` gives step 5.

## Main definitions

* `Singularity.Model.substComp f g`: the composite tuple `f(g)`.
* `Singularity.Model.seriesLinearPart f`: the matrix of the linear terms of a tuple of series.
* `Singularity.Model.HasLinearPart f M`: each `f_i - ∑_j M_ij X_j` has order at least `2`.

## Main results

* `Singularity.Model.exists_normalizing`: the degree by degree construction of `F`.
* `Singularity.Model.isAlmostAutomorphism_of_tangent`: a tuple tangent to the identity with
  coefficients at most `θ^(|u| - 1)` is a `θ`-automorphism.
* `Singularity.Model.existsLimitSubstitution_of_linearPart`: step 4 implies step 5.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc

section Linear

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The composite `f(g)`, the tuple `i ↦ f_i(g)`. -/
def substComp (f g : Fin n → MvPowerSeries (Fin n) A) : Fin n → MvPowerSeries (Fin n) A :=
  fun i => subst g (f i)

/-- The matrix of the linear terms of a tuple of series. -/
def seriesLinearPart (f : Fin n → MvPowerSeries (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => coeff (Finsupp.single j 1) (f i)

/-- The tuple `f` has linear part `M`: each `f_i - ∑_j M_ij X_j` has order at least `2`. -/
def HasLinearPart (f : Fin n → MvPowerSeries (Fin n) A) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ i, 2 ≤ (f i - linearSubst M i).order

/-- The terms of degree at most `d` of a series. -/
def truncDeg (d : ℕ) (f : MvPowerSeries (Fin n) A) : MvPowerSeries (Fin n) A :=
  fun v => if v.degree ≤ d then coeff v f else 0

theorem coeff_truncDeg (d : ℕ) (f : MvPowerSeries (Fin n) A) (v : Fin n →₀ ℕ) :
    coeff v (truncDeg d f) = if v.degree ≤ d then coeff v f else 0 :=
  rfl

theorem coeff_eq_zero_of_two_le_order {f : MvPowerSeries (Fin n) A} (hf : 2 ≤ f.order)
    {v : Fin n →₀ ℕ} (hv : v.degree < 2) : coeff v f = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hv) hf)

theorem two_le_order_of_coeff {f : MvPowerSeries (Fin n) A}
    (h : ∀ v : Fin n →₀ ℕ, v.degree < 2 → coeff v f = 0) : 2 ≤ f.order := by
  exact_mod_cast nat_le_order (n := 2) h

theorem constantCoeff_eq_zero_of_tangent {f : MvPowerSeries (Fin n) A} {k : Fin n}
    (hf : 2 ≤ (f - X k).order) : constantCoeff f = 0 := by
  have h := constantCoeff_eq_zero_of_two_le_order hf
  rwa [map_sub, constantCoeff_X, sub_zero] at h

/-- If `f - X_k` has order at least `2`, then `f(a) - f(b) ≡ a_k - b_k` to order `m + 1`. -/
theorem le_order_subst_sub_subst_sub {m : ℕ} (hm : 1 ≤ m) {a b : Fin n → MvPowerSeries (Fin n) A}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, (m : ℕ∞) ≤ (a i - b i).order) {f : MvPowerSeries (Fin n) A} {k : Fin n}
    (hf : 2 ≤ (f - X k).order) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (subst a f - subst b f - (a k - b k)).order := by
  have hsa := hasSubst_of_constantCoeff_zero ha
  have hsb := hasSubst_of_constantCoeff_zero hb
  have h := le_order_subst_sub_subst hm ha hb hab hf
  rwa [subst_sub hsa, subst_sub hsb, subst_X hsa, subst_X hsb,
    show subst a f - a k - (subst b f - b k) = subst a f - subst b f - (a k - b k) by ring] at h

theorem constantCoeff_substComp {f g : Fin n → MvPowerSeries (Fin n) A}
    (hf : ∀ i, constantCoeff (f i) = 0) (hg : ∀ i, constantCoeff (g i) = 0) (i : Fin n) :
    constantCoeff (substComp f g i) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hg) hg (hf i)

theorem substComp_assoc (f : Fin n → MvPowerSeries (Fin n) A)
    {g h : Fin n → MvPowerSeries (Fin n) A} (hg : ∀ i, constantCoeff (g i) = 0)
    (hh : ∀ i, constantCoeff (h i) = 0) :
    substComp (substComp f g) h = substComp f (substComp g h) :=
  funext fun i => subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg)
    (hasSubst_of_constantCoeff_zero hh) (f i)

theorem X_substComp {g : Fin n → MvPowerSeries (Fin n) A} (hg : ∀ i, constantCoeff (g i) = 0) :
    substComp X g = g :=
  funext fun i => subst_X (hasSubst_of_constantCoeff_zero hg) i

theorem substComp_X (f : Fin n → MvPowerSeries (Fin n) A) : substComp f X = f :=
  funext fun i => congrFun (subst_self (R := A)) (f i)

theorem linearSubst_substComp (M N : Matrix (Fin n) (Fin n) A) :
    substComp (linearSubst M) (linearSubst N) = linearSubst (M * N) :=
  funext (subst_linearSubst_linearSubst M N)

theorem linearSubst_one_eq_X : linearSubst (1 : Matrix (Fin n) (Fin n) A) = X :=
  funext linearSubst_one

/-- A left inverse of `f` equals a right inverse of `f`. -/
theorem eq_of_substComp_eq_X {f g h : Fin n → MvPowerSeries (Fin n) A}
    (hf : ∀ i, constantCoeff (f i) = 0) (hh : ∀ i, constantCoeff (h i) = 0)
    (hgf : substComp g f = X) (hfh : substComp f h = X) : g = h :=
  calc g = substComp g (substComp f h) := by rw [hfh, substComp_X]
    _ = h := by rw [← substComp_assoc g hf hh, hgf, X_substComp hh]

theorem hasLinearPart_one_iff {f : Fin n → MvPowerSeries (Fin n) A} :
    HasLinearPart f 1 ↔ ∀ k, 2 ≤ (f k - X k).order := by
  simp only [HasLinearPart, linearSubst_one]

theorem hasLinearPart_linearSubst (M : Matrix (Fin n) (Fin n) A) :
    HasLinearPart (linearSubst M) M := fun i => by
  simp

theorem coeff_single_linearSubst (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    coeff (Finsupp.single j 1) (linearSubst M i) = M i j := by
  classical
  simp [linearSubst, coeff_X, Finsupp.single_left_inj one_ne_zero]

theorem hasLinearPart_seriesLinearPart {f : Fin n → MvPowerSeries (Fin n) A}
    (hf : ∀ i, constantCoeff (f i) = 0) : HasLinearPart f (seriesLinearPart f) := fun i =>
  two_le_order_of_coeff fun v hv => by
    obtain h0 | h1 : v.degree = 0 ∨ v.degree = 1 := by omega
    · rw [(Finsupp.degree_eq_zero_iff v).1 h0, map_sub, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, hf, constantCoeff_linearSubst, sub_zero]
    · obtain ⟨j, rfl⟩ : v ∈ Set.range fun a => Finsupp.single a 1 := by
        rw [Finsupp.range_single_one]
        exact h1
      rw [map_sub, coeff_single_linearSubst, seriesLinearPart, Matrix.of_apply, sub_self]

theorem seriesLinearPart_eq {f : Fin n → MvPowerSeries (Fin n) A} {M : Matrix (Fin n) (Fin n) A}
    (h : HasLinearPart f M) : seriesLinearPart f = M := by
  ext i j
  have h0 := coeff_eq_zero_of_two_le_order (h i) (v := Finsupp.single j 1) (by simp)
  rw [map_sub, coeff_single_linearSubst, sub_eq_zero] at h0
  rw [seriesLinearPart, Matrix.of_apply, h0]

/-- The linear part of `f(g)` is the product of the linear parts. -/
theorem HasLinearPart.comp {f g : Fin n → MvPowerSeries (Fin n) A}
    {M N : Matrix (Fin n) (Fin n) A} (hf : HasLinearPart f M) (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hg : HasLinearPart g N) : HasLinearPart (substComp f g) (M * N) := fun i => by
  have hs := hasSubst_of_constantCoeff_zero hg0
  have h1 := two_le_order_subst hg0 (hf i)
  rw [subst_sub hs, subst_linearSubst hs] at h1
  have h2 : 2 ≤ (∑ j, M i j • g j - linearSubst (M * N) i).order := by
    rw [← subst_linearSubst_linearSubst, subst_linearSubst (hasSubst_linearSubst N)]
    refine two_le_order_of_coeff fun v hv => ?_
    rw [← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← smul_sub, coeff_smul, coeff_eq_zero_of_two_le_order (hg j) hv, mul_zero]
  have h3 := le_trans (le_min h1 h2) min_order_le_add
  rwa [sub_add_sub_cancel] at h3

theorem seriesLinearPart_mul_eq_one {f g : Fin n → MvPowerSeries (Fin n) A}
    (hf : ∀ i, constantCoeff (f i) = 0) (hg : ∀ i, constantCoeff (g i) = 0)
    (hfg : substComp f g = X) : seriesLinearPart f * seriesLinearPart g = 1 := by
  have h := (hasLinearPart_seriesLinearPart hf).comp hg (hasLinearPart_seriesLinearPart hg)
  rw [hfg] at h
  exact (seriesLinearPart_eq h).symm.trans
    (seriesLinearPart_eq (hasLinearPart_one_iff.2 fun k => by simp))

end Linear

section Bounds

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {n : ℕ}

/-- If the `Y_k` have zero constant terms and coefficients at most `ρ θ^|v|`, and the
coefficients of `f` satisfy `|f_I| ρ^|I| ≤ K`, then the coefficients of `f(Y)` are at most
`K θ^|u|`. -/
theorem valuation_coeff_subst_le_mul {θ ρ K : ℝ≥0} (hθ : 0 < θ)
    {Y : Fin n → MvPowerSeries (Fin n) P} (hY0 : ∀ k, constantCoeff (Y k) = 0)
    (hY : ∀ k v, w (coeff v (Y k)) ≤ ρ * θ ^ v.degree) {f : MvPowerSeries (Fin n) P}
    (hf : ∀ I, w (coeff I f) * ρ ^ I.degree ≤ K) (u : Fin n →₀ ℕ) :
    w (coeff u (subst Y f)) ≤ K * θ ^ u.degree := by
  have hθ' : (0 : ℝ) < θ := hθ
  have hr : ∀ _ : Fin n, (0 : ℝ) < (θ : ℝ)⁻¹ := fun _ => inv_pos.2 hθ'
  have hg : ∀ k v, gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (θ : ℝ)⁻¹) (Y k) v ≤
      ρ := fun k v => by
    rw [gaussTerm_const, inv_pow, mul_inv_le_iff₀ (pow_pos hθ' _)]
    exact_mod_cast hY k v
  have hfb : ∀ I, gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (ρ : ℝ)) f I ≤ K :=
    fun I => by
      rw [gaussTerm_const]
      exact_mod_cast hf I
  have key := gaussTerm_subst_le (isNonarchimedean_seminormOfValuation w) hr
    (hasSubst_of_constantCoeff_zero hY0) (fun k => ⟨_, hg k⟩)
    (fun k => gaussNorm_le_of_forall_le ρ.coe_nonneg (hg k)) ⟨_, hfb⟩ u
  have h2 := key.trans (gaussNorm_le_of_forall_le K.coe_nonneg hfb)
  rw [gaussTerm_const, inv_pow, mul_inv_le_iff₀ (pow_pos hθ' _)] at h2
  exact_mod_cast h2

theorem IsWeightBounded.of_le {a b : ℝ≥0} {f : Fin n → MvPowerSeries (Fin n) P}
    (h : IsWeightBounded w a f) (hab : a ≤ b) : IsWeightBounded w b f :=
  ⟨h.1, fun i u => (h.2 i u).trans (pow_le_pow_left₀ zero_le hab _)⟩

theorem IsAlmostAutomorphism.of_le {a b : ℝ≥0} {f : Fin n → MvPowerSeries (Fin n) P}
    (h : IsAlmostAutomorphism w a f) (hab : a ≤ b) : IsAlmostAutomorphism w b f :=
  ⟨h.1.of_le hab, h.2.imp fun _ hV => ⟨hV.1.of_le hab, hV.2⟩⟩

/-- A tuple bounded with weight `a` composed with a tuple bounded with weight `b` is bounded with
weight `ab`. -/
theorem IsWeightBounded.comp {a b : ℝ≥0} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {f g : Fin n → MvPowerSeries (Fin n) P} (hf : IsWeightBounded w a f)
    (hg : IsWeightBounded w b g) : IsWeightBounded w (a * b) (substComp f g) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hgb : ∀ k v, w (coeff v (g k)) ≤ a⁻¹ * (a * b) ^ v.degree := fun k v => by
    rcases Nat.eq_zero_or_pos v.degree with h0 | h0
    · rw [(Finsupp.degree_eq_zero_iff v).1 h0, coeff_zero_eq_constantCoeff_apply, hg.1 k,
        map_zero]
      exact zero_le
    · calc w (coeff v (g k)) ≤ b ^ v.degree := hg.2 k v
        _ = 1 * b ^ v.degree := (one_mul _).symm
        _ ≤ a⁻¹ * a ^ v.degree * b ^ v.degree := by
            gcongr
            exact (one_le_inv_mul₀ ha0).2 (le_self_pow₀ ha h0.ne')
        _ = a⁻¹ * (a * b) ^ v.degree := by rw [mul_pow, mul_assoc]
  have hfb : ∀ i I, w (coeff I (f i)) * a⁻¹ ^ I.degree ≤ 1 := fun i I => by
    calc w (coeff I (f i)) * a⁻¹ ^ I.degree ≤ a ^ I.degree * a⁻¹ ^ I.degree := by
          gcongr
          exact hf.2 i I
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow]
  refine ⟨constantCoeff_substComp hf.1 hg.1, fun i u => ?_⟩
  have h := valuation_coeff_subst_le_mul (mul_pos ha0 (zero_lt_one.trans_le hb)) hg.1 hgb
    (hfb i) u
  rwa [one_mul] at h

theorem isWeightBounded_linearSubst {c : ℝ≥0} {M : Matrix (Fin n) (Fin n) P}
    (hM : ∀ i j, w (M i j) ≤ c) : IsWeightBounded w c (linearSubst M) := by
  classical
  refine ⟨constantCoeff_linearSubst M, fun i u => ?_⟩
  rw [linearSubst, map_sum]
  refine w.map_sum_le fun j _ => ?_
  rw [coeff_smul, coeff_X]
  split_ifs with h
  · rw [mul_one, h, Finsupp.degree_single, pow_one]
    exact hM i j
  · rw [mul_zero, map_zero]
    exact zero_le

/-- A matrix unitary up to `c` gives a `c`-automorphism. -/
theorem IsAlmostUnitary.isAlmostAutomorphism {c : ℝ≥0} {M : Matrix (Fin n) (Fin n) P}
    (hM : IsAlmostUnitary w c M) : IsAlmostAutomorphism w c (linearSubst M) := by
  obtain ⟨hM, N, hMN, hNM, hN⟩ := hM
  exact ⟨isWeightBounded_linearSubst hM, linearSubst N, isWeightBounded_linearSubst hN,
    fun i => by rw [subst_linearSubst_linearSubst, hNM, linearSubst_one],
    fun i => by rw [subst_linearSubst_linearSubst, hMN, linearSubst_one]⟩

/-- The linear part of a `c`-automorphism is unitary up to `c`. -/
theorem IsAlmostAutomorphism.isAlmostUnitary {c : ℝ≥0} {T : Fin n → MvPowerSeries (Fin n) P}
    (hT : IsAlmostAutomorphism w c T) : IsAlmostUnitary w c (seriesLinearPart T) := by
  obtain ⟨hTb, V, hVb, hTV, hVT⟩ := hT
  refine ⟨fun i j => ?_, seriesLinearPart V, seriesLinearPart_mul_eq_one hTb.1 hVb.1 (funext hVT),
    seriesLinearPart_mul_eq_one hVb.1 hTb.1 (funext hTV), fun i j => ?_⟩
  · simpa [seriesLinearPart] using hTb.2 i (Finsupp.single j 1)
  · simpa [seriesLinearPart] using hVb.2 i (Finsupp.single j 1)

/-- The composite of an `a`-automorphism and a `b`-automorphism is an `ab`-automorphism. -/
theorem IsAlmostAutomorphism.comp {a b : ℝ≥0} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {f g : Fin n → MvPowerSeries (Fin n) P} (hf : IsAlmostAutomorphism w a f)
    (hg : IsAlmostAutomorphism w b g) : IsAlmostAutomorphism w (a * b) (substComp f g) := by
  obtain ⟨hfb, f', hf'b, hff', hf'f⟩ := hf
  obtain ⟨hgb, g', hg'b, hgg', hg'g⟩ := hg
  have e1 : substComp f' f = X := funext hff'
  have e2 : substComp g' g = X := funext hgg'
  have e3 : substComp f f' = X := funext hf'f
  have e4 : substComp g g' = X := funext hg'g
  refine ⟨hfb.comp ha hb hgb, substComp g' f', (hg'b.comp hb ha hf'b).of_le (mul_comm b a).le,
    fun i => ?_, fun i => ?_⟩
  · change substComp (substComp g' f') (substComp f g) i = X i
    rw [substComp_assoc g' hf'b.1 (constantCoeff_substComp hfb.1 hgb.1),
      ← substComp_assoc f' hfb.1 hgb.1, e1, X_substComp hgb.1, e2]
  · change substComp (substComp f g) (substComp g' f') i = X i
    rw [substComp_assoc f hgb.1 (constantCoeff_substComp hg'b.1 hf'b.1),
      ← substComp_assoc g hg'b.1 hf'b.1, e4, X_substComp hf'b.1, e3]

/-- `σ^m θ^(-m) ≤ θ⁻¹` for `m ≥ 2` when `1 ≤ σ` and `σ² ≤ θ`. -/
theorem pow_mul_inv_pow_le {σ θ : ℝ≥0} (hσ : 1 ≤ σ) (hσθ : σ ^ 2 ≤ θ) {m : ℕ} (hm : 2 ≤ m) :
    σ ^ m * θ⁻¹ ^ m ≤ θ⁻¹ := by
  have hθ : 0 < θ := lt_of_lt_of_le (one_pos.trans_le (one_le_pow₀ hσ)) hσθ
  have hst : σ * θ⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hθ]
    exact (le_self_pow₀ hσ two_ne_zero).trans hσθ
  rw [← mul_pow]
  induction m, hm using Nat.le_induction with
  | base =>
    calc (σ * θ⁻¹) ^ 2 = σ ^ 2 * θ⁻¹ * θ⁻¹ := by ring
      _ ≤ θ * θ⁻¹ * θ⁻¹ := by gcongr
      _ = θ⁻¹ := by rw [mul_inv_cancel₀ hθ.ne', one_mul]
  | succ m _ ih =>
    rw [pow_succ]
    exact (mul_le_of_le_one_right zero_le hst).trans ih

/-- A tuple tangent to the identity whose coefficients are at most `θ^(|u| - 1)` is a
`θ`-automorphism: by the formal inverse function theorem on the polydisc of radius `θ⁻¹`. -/
theorem isAlmostAutomorphism_of_tangent {θ : ℝ≥0} (hθ : 1 ≤ θ)
    {Y : Fin n → MvPowerSeries (Fin n) P} (hYX : ∀ k, 2 ≤ (Y k - X k).order)
    (hY : ∀ k u, w (coeff u (Y k)) ≤ θ⁻¹ * θ ^ u.degree) : IsAlmostAutomorphism w θ Y := by
  have hθ0 : (0 : ℝ) < θ := by exact_mod_cast zero_lt_one.trans_le hθ
  have hθi : θ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hθ
  set e : Fin n → MvPowerSeries (Fin n) P := fun k => Y k - X k with he_def
  have he : ∀ k, 2 ≤ (e k).order := hYX
  have hr : ∀ _ : Fin n, (0 : ℝ) < (θ : ℝ)⁻¹ := fun _ => inv_pos.2 hθ0
  have hg : ∀ k u, gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (θ : ℝ)⁻¹) (e k) u ≤
      (θ : ℝ)⁻¹ := fun k u => by
    rw [gaussTerm_const, inv_pow, mul_inv_le_iff₀ (pow_pos hθ0 _)]
    have h : w (coeff u (e k)) ≤ θ⁻¹ * θ ^ u.degree := by
      by_cases hu : u.degree < 2
      · rw [coeff_eq_zero_of_two_le_order (he k) hu, map_zero]
        exact zero_le
      · rw [he_def, map_sub, coeff_X,
          ite_eq_right fun h => hu (by rw [h, Finsupp.degree_single]; norm_num), sub_zero]
        exact hY k u
    exact_mod_cast h
  have hinv := gaussNorm_inverse_le (isNonarchimedean_seminormOfValuation w) hr he
    (fun k => ⟨_, hg k⟩) (fun k => gaussNorm_le_of_forall_le (inv_pos.2 hθ0).le (hg k))
  have hYe : (fun j => X j + e j) = Y := funext fun j => by simp [he_def]
  refine ⟨⟨fun k => constantCoeff_eq_zero_of_tangent (hYX k), fun k u =>
    (hY k u).trans (mul_le_of_le_one_left zero_le hθi)⟩, inverse e,
    ⟨constantCoeff_inverse he, fun k u => ?_⟩, fun k => ?_, fun k => ?_⟩
  · have h := ((hinv k).1.gaussTerm_le u).trans (hinv k).2
    rw [gaussTerm_const, inv_pow, mul_inv_le_iff₀ (pow_pos hθ0 _)] at h
    have h' : w (coeff u (inverse e k)) ≤ θ⁻¹ * θ ^ u.degree := by exact_mod_cast h
    exact h'.trans (mul_le_of_le_one_left zero_le hθi)
  · have h := subst_inverse_left he k
    rwa [hYe] at h
  · have h := subst_inverse he k
    rwa [show X k + e k = Y k by simp [he_def]] at h

end Bounds

section Normalize

variable {P : Type*} [Field P] {n : ℕ} {ι : Type*}

/-- The tuple `F` is tangent to the identity, and every coefficient of degree `|u| ≤ d` of every
`Q_i(F)` is at most `θ_i^(|u| - 1)`. -/
def IsNormalizingTo (w : Valuation P ℝ≥0) (θ : ι → ℝ≥0) (Q : ι → Fin n → MvPowerSeries (Fin n) P)
    (d : ℕ) (F : Fin n → MvPowerSeries (Fin n) P) : Prop :=
  (∀ k, 2 ≤ (F k - X k).order) ∧
    ∀ i k u, u.degree ≤ d → w (coeff u (substComp (Q i) F k)) ≤ (θ i)⁻¹ * θ i ^ u.degree

variable {w : Valuation P ℝ≥0} {θ : ι → ℝ≥0} {Q : ι → Fin n → MvPowerSeries (Fin n) P}

/-- Two coefficients of degree `d + 1` of `Q_j(F)` and `Q_i(F)` differ by at most `θ_i^d`: the
difference is a coefficient of `(V - X)(Q_i(F))`, which only depends on the terms of degree at
most `d` of `Q_i(F)`. -/
theorem valuation_coeff_substComp_sub_le (hQ : ∀ i k, 2 ≤ (Q i k - X k).order)
    (hV : ∀ i j, θ j ≤ θ i → ∃ σ : ℝ≥0, 1 ≤ σ ∧ σ ^ 2 ≤ θ i ∧
      ∃ V : Fin n → MvPowerSeries (Fin n) P, (∀ k, 2 ≤ (V k - X k).order) ∧
        (∀ k I, w (coeff I (V k)) ≤ σ ^ I.degree) ∧ Q j = substComp V (Q i))
    {d : ℕ} {F : Fin n → MvPowerSeries (Fin n) P} (hF : IsNormalizingTo w θ Q d F) {i j : ι}
    (hij : θ j ≤ θ i) (k : Fin n) {u : Fin n →₀ ℕ} (hu : u.degree = d + 1) :
    w (coeff u (substComp (Q j) F k) - coeff u (substComp (Q i) F k)) ≤
      (θ i)⁻¹ * θ i ^ u.degree := by
  obtain ⟨σ, hσ, hσθ, V, hVX, hVb, hQV⟩ := hV i j hij
  have hθ : 0 < θ i := lt_of_lt_of_le (one_pos.trans_le (one_le_pow₀ hσ)) hσθ
  have hF0 : ∀ s, constantCoeff (F s) = 0 := fun s => constantCoeff_eq_zero_of_tangent (hF.1 s)
  have hQ0 : ∀ s, constantCoeff (Q i s) = 0 := fun s => constantCoeff_eq_zero_of_tangent (hQ i s)
  have hY0 : ∀ s, constantCoeff (substComp (Q i) F s) = 0 := constantCoeff_substComp hQ0 hF0
  have hYs := hasSubst_of_constantCoeff_zero hY0
  have h1 : substComp (Q j) F k = substComp (Q i) F k +
      subst (substComp (Q i) F) (V k - X k) := by
    rw [hQV, substComp_assoc V hQ0 hF0]
    change subst (substComp (Q i) F) (V k) = _
    rw [subst_sub hYs, subst_X hYs]
    ring
  have hZ0 : ∀ s, constantCoeff (truncDeg d (substComp (Q i) F s)) = 0 := fun s => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_truncDeg, ite_eq_left (by simp),
      coeff_zero_eq_constantCoeff_apply, hY0]
  have h2 := le_order_subst_sub_subst (m := d + 1) (by omega) hY0 hZ0 (fun s => nat_le_order
    fun v hv => by rw [map_sub, coeff_truncDeg, ite_eq_left (by omega), sub_self]) (hVX k)
  have h3 := coeff_eq_zero_of_le_order h2 (u := u) (by omega)
  rw [map_sub, sub_eq_zero] at h3
  have hZb : ∀ s v, w (coeff v (truncDeg d (substComp (Q i) F s))) ≤
      (θ i)⁻¹ * θ i ^ v.degree := fun s v => by
    rw [coeff_truncDeg]
    split_ifs with hv
    · exact hF.2 i s v hv
    · rw [map_zero]
      exact zero_le
  have hgb : ∀ I, w (coeff I (V k - X k)) * (θ i)⁻¹ ^ I.degree ≤ (θ i)⁻¹ := fun I => by
    by_cases hI : I.degree < 2
    · rw [coeff_eq_zero_of_two_le_order (hVX k) hI, map_zero, zero_mul]
      exact zero_le
    · rw [map_sub, coeff_X, ite_eq_right fun h => hI (by rw [h, Finsupp.degree_single]; norm_num),
        sub_zero]
      exact (mul_le_mul_left (hVb k I) _).trans (pow_mul_inv_pow_le hσ hσθ (by omega))
  rw [h1, map_add, add_sub_cancel_left, h3]
  exact valuation_coeff_subst_le_mul hθ hZ0 hZb hgb u

/-- One step of the construction: spherical completeness corrects the terms of degree `d + 1`. -/
theorem exists_isNormalizingTo_succ (hP : IsSphericallyComplete w)
    (hQ : ∀ i k, 2 ≤ (Q i k - X k).order)
    (hV : ∀ i j, θ j ≤ θ i → ∃ σ : ℝ≥0, 1 ≤ σ ∧ σ ^ 2 ≤ θ i ∧
      ∃ V : Fin n → MvPowerSeries (Fin n) P, (∀ k, 2 ≤ (V k - X k).order) ∧
        (∀ k I, w (coeff I (V k)) ≤ σ ^ I.degree) ∧ Q j = substComp V (Q i))
    {d : ℕ} (hd : 1 ≤ d) {F : Fin n → MvPowerSeries (Fin n) P} (hF : IsNormalizingTo w θ Q d F) :
    ∃ F', IsNormalizingTo w θ Q (d + 1) F' ∧ ∀ k, ((d + 1 : ℕ) : ℕ∞) ≤ (F' k - F k).order := by
  have hball : ∀ (u : Fin n →₀ ℕ) (k : Fin n), ∃ h : P, u.degree = d + 1 → ∀ i,
      w (coeff u (substComp (Q i) F k) + h) ≤ (θ i)⁻¹ * θ i ^ u.degree := by
    intro u k
    by_cases hu : u.degree = d + 1
    · obtain ⟨x, hx⟩ := hP.exists_forall (fun i => -coeff u (substComp (Q i) F k))
        (fun i => (θ i)⁻¹ * θ i ^ u.degree) fun i j => by
          rw [neg_sub_neg]
          rcases le_total (θ j) (θ i) with hij | hij
          · exact (valuation_coeff_substComp_sub_le hQ hV hF hij k hu).trans (le_max_left _ _)
          · rw [Valuation.map_sub_swap]
            exact (valuation_coeff_substComp_sub_le hQ hV hF hij k hu).trans (le_max_right _ _)
      exact ⟨x, fun _ i => by rw [add_comm, ← sub_neg_eq_add]; exact hx i⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose h hh using hball
  obtain ⟨H, hH⟩ : ∃ H : Fin n → MvPowerSeries (Fin n) P,
      ∀ k u, coeff u (H k) = if u.degree = d + 1 then h u k else 0 :=
    ⟨fun k u => if u.degree = d + 1 then h u k else 0, fun _ _ => rfl⟩
  have hHo : ∀ k, ((d + 1 : ℕ) : ℕ∞) ≤ (H k).order := fun k => nat_le_order fun v hv => by
    rw [hH, ite_eq_right (by omega)]
  have hF0 : ∀ s, constantCoeff (F s) = 0 := fun s => constantCoeff_eq_zero_of_tangent (hF.1 s)
  have hH0 : ∀ k, constantCoeff (H k) = 0 := fun k => by
    rw [← coeff_zero_eq_constantCoeff_apply, hH, ite_eq_right (by simp)]
  refine ⟨fun k => F k + H k, ⟨fun k => ?_, fun i k u hu => ?_⟩, fun k => by simpa using hHo k⟩
  · have h2 : (2 : ℕ∞) ≤ (H k).order := le_trans (by norm_cast; omega) (hHo k)
    have h3 := le_trans (le_min (hF.1 k) h2) min_order_le_add
    rwa [sub_add_eq_add_sub] at h3
  · have h1 := le_order_subst_sub_subst_sub (m := d + 1) (by omega) (a := fun k => F k + H k)
      (b := F) (fun s => by rw [map_add, hF0, hH0, add_zero]) hF0
      (fun s => by simpa using hHo s) (hQ i k)
    have h2 := coeff_eq_zero_of_le_order h1 (u := u) (by omega)
    simp only [map_sub, map_add] at h2
    have h3 : coeff u (substComp (Q i) (fun k => F k + H k) k) =
        coeff u (substComp (Q i) F k) + coeff u (H k) := by
      change coeff u (subst (fun k => F k + H k) (Q i k)) = coeff u (subst F (Q i k)) + _
      linear_combination h2
    rw [h3, hH]
    split_ifs with hud
    · exact hh u k hud i
    · rw [add_zero]
      exact hF.2 i k u (by omega)

/-- **The normalizing tuple.** Let `Q_i` be tuples tangent to the identity such that for
`θ_j ≤ θ_i`, `Q_j = V(Q_i)` with `V` tangent to the identity and bounded with weight `σ`,
`1 ≤ σ`, `σ² ≤ θ_i`. Over a spherically complete field there is a tuple `F` tangent to the
identity such that every coefficient of `Q_i(F)` is at most `θ_i^(|u| - 1)`. -/
theorem exists_normalizing (hP : IsSphericallyComplete w) (hQ : ∀ i k, 2 ≤ (Q i k - X k).order)
    (hV : ∀ i j, θ j ≤ θ i → ∃ σ : ℝ≥0, 1 ≤ σ ∧ σ ^ 2 ≤ θ i ∧
      ∃ V : Fin n → MvPowerSeries (Fin n) P, (∀ k, 2 ≤ (V k - X k).order) ∧
        (∀ k I, w (coeff I (V k)) ≤ σ ^ I.degree) ∧ Q j = substComp V (Q i)) :
    ∃ F : Fin n → MvPowerSeries (Fin n) P, (∀ k, 2 ≤ (F k - X k).order) ∧
      ∀ i k u, w (coeff u (substComp (Q i) F k)) ≤ (θ i)⁻¹ * θ i ^ u.degree := by
  have h1 : IsNormalizingTo w θ Q 1 X := by
    refine ⟨fun k => by simp, fun i k u hu => ?_⟩
    rw [substComp_X]
    obtain h0 | h1 : u.degree = 0 ∨ u.degree = 1 := by omega
    · rw [(Finsupp.degree_eq_zero_iff u).1 h0, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_eq_zero_of_tangent (hQ i k), map_zero]
      exact zero_le
    · have hθ : 0 < θ i := by
        obtain ⟨σ, hσ, hσθ, -⟩ := hV i i le_rfl
        exact lt_of_lt_of_le (one_pos.trans_le (one_le_pow₀ hσ)) hσθ
      have h2 := coeff_eq_zero_of_two_le_order (hQ i k) (v := u) (by omega)
      rw [map_sub, sub_eq_zero] at h2
      rw [h2, h1, pow_one, inv_mul_cancel₀ hθ.ne', coeff_X]
      split_ifs <;> simp
  choose! step hstep hord using fun (d : ℕ) (F : Fin n → MvPowerSeries (Fin n) P) (hd : 1 ≤ d)
    (hF : IsNormalizingTo w θ Q d F) => exists_isNormalizingTo_succ hP hQ hV hd hF
  obtain ⟨seq, hs0, hss⟩ : ∃ seq : ℕ → Fin n → MvPowerSeries (Fin n) P, seq 0 = X ∧
      ∀ m, seq (m + 1) = step (m + 1) (seq m) :=
    ⟨fun m => Nat.rec (motive := fun _ => Fin n → MvPowerSeries (Fin n) P) X
      (fun m F => step (m + 1) F) m, rfl, fun _ => rfl⟩
  have hseq : ∀ m, IsNormalizingTo w θ Q (m + 1) (seq m) := by
    intro m
    induction m with
    | zero => rw [hs0]; exact h1
    | succ m ih => rw [hss]; exact hstep _ _ (by omega) ih
  have hcoh : ∀ k (v : Fin n →₀ ℕ) m, v.degree ≤ m →
      coeff v (seq m k) = coeff v (seq v.degree k) := by
    intro k v m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have h := coeff_eq_zero_of_le_order (hord _ _ (by omega) (hseq m) k) (u := v) (by omega)
      rw [map_sub, sub_eq_zero, ← hss] at h
      rw [h, ih]
  obtain ⟨F, hF⟩ : ∃ F : Fin n → MvPowerSeries (Fin n) P,
      ∀ k v, coeff v (F k) = coeff v (seq v.degree k) :=
    ⟨fun k v => coeff v (seq v.degree k), fun _ _ => rfl⟩
  have hFm : ∀ m k, ((m + 1 : ℕ) : ℕ∞) ≤ (F k - seq m k).order := fun m k =>
    nat_le_order fun v hv => by
      rw [map_sub, sub_eq_zero, hF]
      exact (hcoh k v m (by omega)).symm
  have hF0 : ∀ k, constantCoeff (F k) = 0 := fun k => by
    rw [← coeff_zero_eq_constantCoeff_apply, hF, (Finsupp.degree_eq_zero_iff 0).2 rfl,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_eq_zero_of_tangent ((hseq 0).1 k)]
  refine ⟨F, fun k => ?_, fun i k u => ?_⟩
  · have h2 : (2 : ℕ∞) ≤ (F k - seq 1 k).order := le_trans (by norm_num) (hFm 1 k)
    have h3 := le_trans (le_min h2 ((hseq 1).1 k)) min_order_le_add
    rwa [sub_add_sub_cancel] at h3
  · have h1 := le_order_subst_sub_subst_sub (m := u.degree + 1) (by omega) hF0
      (fun s => constantCoeff_eq_zero_of_tangent ((hseq u.degree).1 s)) (fun s => hFm u.degree s)
      (hQ i k)
    have h2 := coeff_eq_zero_of_le_order h1 (u := u) (by omega)
    have h3 := coeff_eq_zero_of_le_order (hFm u.degree k) (u := u) (by omega)
    simp only [map_sub] at h2 h3
    have h4 : coeff u (substComp (Q i) F k) = coeff u (substComp (Q i) (seq u.degree) k) := by
      change coeff u (subst F (Q i k)) = coeff u (subst (seq u.degree) (Q i k))
      linear_combination h2 + h3
    rw [h4]
    exact (hseq u.degree).2 i k u (by omega)

end Normalize

/-- **Step 4 implies step 5.** The limit linear part gives the limit substitution. -/
theorem existsLimitSubstitution_of_linearPart (h : ExistsLimitLinearPart.{u}) :
    ExistsLimitSubstitution.{u} := by
  intro P _ w hP hw n c₀ hc₀ D hD0 hD
  have hDc : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ → IsAlmostAutomorphism w c₀ (D c) := fun c hc hcc => by
    obtain ⟨T, hT, hDT⟩ := hD c₀ c hc hcc le_rfl
    rwa [show D c = T from funext fun i => by
      rw [hDT i, hD0, subst_X (hasSubst_of_constantCoeff_zero hT.1.1)]]
  have hD0' : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ → ∀ i, constantCoeff (D c i) = 0 :=
    fun c hc hcc => (hDc c hc hcc).1.1
  obtain ⟨B, hB⟩ := h P w hP hw n c₀ hc₀ (fun c => seriesLinearPart (D c))
    (by
      rw [hD0]
      exact seriesLinearPart_eq (hasLinearPart_one_iff.2 fun k => by simp))
    fun c c' hc' hc'c hcc => by
      obtain ⟨T, hT, hDT⟩ := hD c c' hc' hc'c hcc
      refine ⟨_, hT.isAlmostUnitary, seriesLinearPart_eq ?_⟩
      have h1 := (hasLinearPart_seriesLinearPart (hD0' c (hc'.trans_le hc'c) hcc)).comp hT.1.1
        (hasLinearPart_seriesLinearPart hT.1.1)
      rwa [show substComp (D c) T = D c' from funext fun i => (hDT i).symm] at h1
  choose! M hM hBM using hB
  choose! N hMN hNM hN using fun c hc hcc => (hM c hc hcc).2
  choose! E hEb hDE hED using fun c hc hcc => (hDc c hc hcc).2
  have hz := constantCoeff_linearSubst (A := P) (σ := Fin n)
  have hE0 : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ → ∀ i, constantCoeff (E c i) = 0 :=
    fun c hc hcc => (hEb c hc hcc).1
  have hMN' : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ →
      substComp (linearSubst (M c)) (linearSubst (N c)) = X := fun c hc hcc => by
    rw [linearSubst_substComp, hMN c hc hcc, linearSubst_one_eq_X]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0 → Fin n → MvPowerSeries (Fin n) P,
      ∀ c, Q c = substComp (linearSubst (N c)) (substComp (E c) (linearSubst B)) :=
    ⟨_, fun _ => rfl⟩
  have hQt : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ → HasLinearPart (Q c) 1 := fun c hc hcc => by
    have hE := hasLinearPart_seriesLinearPart (hE0 c hc hcc)
    have hL : seriesLinearPart (E c) * seriesLinearPart (D c) = 1 :=
      seriesLinearPart_mul_eq_one (hE0 c hc hcc) (hD0' c hc hcc) (funext (hDE c hc hcc))
    have h1 := (hasLinearPart_linearSubst (N c)).comp
      (constantCoeff_substComp (hE0 c hc hcc) (hz B)) (hE.comp (hz B) (hasLinearPart_linearSubst B))
    have hBM' : B = seriesLinearPart (D c) * M c := hBM c hc hcc
    rw [hQ]
    convert h1 using 1
    rw [hBM', ← Matrix.mul_assoc (seriesLinearPart (E c)), hL, Matrix.one_mul, hNM c hc hcc]
  have hQ0 : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ → ∀ k, constantCoeff (Q c k) = 0 := fun c hc hcc k =>
    constantCoeff_eq_zero_of_tangent (hasLinearPart_one_iff.1 (hQt c hc hcc) k)
  have hEB0 : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ → ∀ k,
      constantCoeff (substComp (E c) (linearSubst B) k) = 0 := fun c hc hcc =>
    constantCoeff_substComp (hE0 c hc hcc) (hz B)
  obtain ⟨F, hFX, hFb⟩ := exists_normalizing (ι := {c : ℝ≥0 // 1 < c ∧ c ≤ c₀})
    (θ := fun c => c.1 ^ 6) (Q := fun c => Q c.1) hP
    (fun c k => hasLinearPart_one_iff.1 (hQt c.1 c.2.1 c.2.2) k) (by
      rintro ⟨c, hc, hcc⟩ ⟨c', hc', hc'c₀⟩ hcc'
      have hc'c : c' ≤ c := le_of_pow_le_pow_left₀ (by norm_num) zero_le hcc'
      obtain ⟨T, ⟨hTb, T', hT'b, hTT', hT'T⟩, hDT⟩ := hD c c' hc' hc'c hcc
      refine ⟨c ^ 3, one_le_pow₀ hc.le, le_of_eq (by ring), ?_⟩
      set V := substComp (linearSubst (N c')) (substComp T' (linearSubst (M c))) with hVdef
      have hT'M0 := constantCoeff_substComp hT'b.1 (hz (M c))
      have hV0 : ∀ k, constantCoeff (V k) = 0 := constantCoeff_substComp (hz (N c')) hT'M0
      have hVb : IsWeightBounded w (c ^ 3) V := by
        have h1 := ((isWeightBounded_linearSubst (hN c' hc' hc'c₀)).comp hc'.le hc.le hT'b).comp
          (one_le_mul hc'.le hc.le) hc.le (isWeightBounded_linearSubst (hM c hc hcc).1)
        rw [substComp_assoc _ hT'b.1 (hz (M c))] at h1
        refine h1.of_le ?_
        calc c' * c * c ≤ c * c * c := by gcongr
          _ = c ^ 3 := by ring
      have hEc0 := hE0 c hc hcc
      have hDi : E c' = substComp T' (E c) := by
        refine eq_of_substComp_eq_X (hD0' c' hc' hc'c₀) (constantCoeff_substComp hT'b.1 hEc0)
          (funext (hDE c' hc' hc'c₀)) ?_
        rw [show D c' = substComp (D c) T from funext hDT,
          substComp_assoc _ hTb.1 (constantCoeff_substComp hT'b.1 hEc0),
          ← substComp_assoc T hT'b.1 hEc0, show substComp T T' = X from funext hT'T,
          X_substComp hEc0, show substComp (D c) (E c) = X from funext (hED c hc hcc)]
      have hrel : Q c' = substComp V (Q c) := by
        rw [hQ c', hDi, hVdef, substComp_assoc T' hEc0 (hz B),
          substComp_assoc _ hT'M0 (hQ0 c hc hcc), substComp_assoc T' (hz (M c)) (hQ0 c hc hcc),
          hQ c, ← substComp_assoc (linearSubst (M c)) (hz (N c)) (hEB0 c hc hcc), hMN' c hc hcc,
          X_substComp (hEB0 c hc hcc)]
      have hVX : HasLinearPart V 1 := by
        have hL := (hasLinearPart_seriesLinearPart hV0).comp (hQ0 c hc hcc) (hQt c hc hcc)
        rw [← hrel, Matrix.mul_one] at hL
        have h1 : seriesLinearPart V = 1 :=
          (seriesLinearPart_eq hL).symm.trans (seriesLinearPart_eq (hQt c' hc' hc'c₀))
        rw [← h1]
        exact hasLinearPart_seriesLinearPart hV0
      exact ⟨V, hasLinearPart_one_iff.1 hVX, hVb.2, hrel⟩)
  have hF0 : ∀ k, constantCoeff (F k) = 0 := fun k => constantCoeff_eq_zero_of_tangent (hFX k)
  have hmain : ∀ c : ℝ≥0, 1 < c → c ≤ c₀ → ∃ U, IsAlmostAutomorphism w (c * c ^ 6) U ∧
      substComp (D c) U = substComp (linearSubst B) F := by
    intro c hc hcc
    have hY : IsAlmostAutomorphism w (c ^ 6) (substComp (Q c) F) := by
      refine isAlmostAutomorphism_of_tangent (one_le_pow₀ hc.le) (fun k => ?_)
        (fun k u => hFb ⟨c, hc, hcc⟩ k u)
      have h1 := (hQt c hc hcc).comp hF0 (hasLinearPart_one_iff.2 hFX)
      rw [Matrix.mul_one] at h1
      exact hasLinearPart_one_iff.1 h1 k
    refine ⟨_, (hM c hc hcc).isAlmostAutomorphism.comp hc.le (one_le_pow₀ hc.le) hY, ?_⟩
    have hBF0 := constantCoeff_substComp (hz B) hF0
    have hEBF0 := constantCoeff_substComp (hE0 c hc hcc) hBF0
    rw [hQ, substComp_assoc _ (hEB0 c hc hcc) hF0, substComp_assoc _ (hz B) hF0,
      ← substComp_assoc (linearSubst (M c)) (hz (N c)) hEBF0, hMN' c hc hcc, X_substComp hEBF0,
      ← substComp_assoc (D c) (hE0 c hc hcc) hBF0,
      show substComp (D c) (E c) = X from funext (hED c hc hcc), X_substComp hBF0]
  refine ⟨substComp (linearSubst B) F, fun c hc hcc => ?_⟩
  obtain ⟨c₁, hc₁, h7⟩ : ∃ c₁ : ℝ≥0, 1 < c₁ ∧ c₁ ^ 7 = c :=
    ⟨c ^ ((7 : ℕ) : ℝ)⁻¹, NNReal.one_lt_rpow hc (by positivity),
      NNReal.rpow_inv_natCast_pow c (by norm_num)⟩
  have hc₁c : c₁ ≤ c := h7 ▸ le_self_pow₀ hc₁.le (by norm_num)
  obtain ⟨U, hU, hGU⟩ := hmain c₁ hc₁ (hc₁c.trans hcc)
  exact ⟨c₁, hc₁, hc₁c, U, hU.of_le (le_of_eq (by rw [← h7]; ring)),
    fun i => (congrFun hGU i).symm⟩

end Model

end Singularity
