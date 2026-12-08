/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Examples.CorankOneLevelZero

/-!
# The corank one point at level one

Steps 5 and 6 and the flow of Step 7 of Worked example 20.4.6 of Volume 10 of the handbook, at level `1`. Let `x = t`, let `y ∈ Ω` have rational exponents and coefficients in `k`, be transcendental over `k[x]`, and have order `q₁ = (ℓ - 1) / ℓ` for some `ℓ = n + 1 ≥ 2` with `ℓ ≠ 0` in `k`, and let `K = k(x, y)`. Let `u` be a Gauss element over `K` of radius `|u|`, with `θ = ord u` irrational and `ord y < θ`. Put

`z = x / y`, `ε = y^ℓ / x^{ℓ - 1}`, `v = u / z^{ℓ - 1}`, `w = (ε - 1) / (ℓ v)`,

so that `y = ε z^{ℓ - 1}`, `x = ε z^ℓ`, `u = v z^{ℓ - 1}` and `ε = 1 + ℓ v w`. Assume `θ - q₁ < ord (ε - 1)`, so `|w| < 1`. For the point of Example 20.1.10, `ord (ε - 1) = q₂ - q₁`, and this is the condition `|x|^{q₂} < |u| < |y|` of level `1`.

* Step 5: the chart `C₁ = (k[z, v, w]_{(z, v, w)}; z, v; w; )`, the pair chart of `(w, z, v)`, is a monomial chart of `K(u)` (`isMonomialChart_chart₁`) with monomial denominators over `A[u] = k[x, y, u]` (`hasMonomialDenominators_chart₁`), the multiplier being `(x y u)^{ℓ - 1}`.
* Step 6, the translation: the translation `α` of `K(u)` along `y` that fixes `x` and `u`, rescaled by `u`, maps the ring of `C₁` into its power series ring, `α_u(z_j) / z_j` lies there for each `j`, and the coefficient of `X` at `w` is `(1 + v w) / ε`, of absolute value `1` (`rescaled_mem_ring_chart₁`). The same holds on the refinement `C` below (`rescaled_mem_ring_chart`).
* Step 7, the flow: the torus flow `θ₁` of `u` over `K` fixes `z` and `ε`, sends `v` to `v (1 + a_l)` and `w` to `w (1 + a_l)⁻¹`, and is stable at `C₁` (`isStableAt_chart₁`).
* The refinement: for `m` with `m (θ - q₁) < 1 / ℓ < (m + 1)(θ - q₁)`, the chart `C = (k[z', w]_{(z', w)}; z'; w; )` with `z' = (v^{m + 1} / z, z / v^m)` is a toric refinement of `C₁` (`isToricRefinement_chart`), so a monomial chart with monomial denominators on which `θ₁` is stable. Both `x = ε z'₁^{m ℓ} z'₂^{(m + 1) ℓ}`, for `m ≥ 1`, and `u = z'₁^{1 + m (ℓ - 1)} z'₂^{1 + (m + 1)(ℓ - 1)}` are adapted monomials of `C` (`isAdapted_x`, `isAdapted_u`).
-/

open HahnSeries

universe u

namespace Singularity.Charts.CorankOneLevelOne

open Monomialization Cardinal
open AbhyankarPoint (x order_x x_ne_zero order_div absVal_algebraMap)
open CorankOneLevelZero (pairGens pairChart model_pairChart isMonomialChart_pairChart
  isStableAt_pairChart ne_zero_of_order_pos linearIndependent_rat_irrational
  model_gaussChart_le isMonomialChart_gaussChart_chart zRef expMatrix refChart X_eq U_eq
  zRef_ne_zero isToricRefinement_refChart isAdapted_refChart)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

section Coordinates

/-- The monomial coordinate `z = x / y` of `C₁`. -/
noncomputable def z (y : HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  x κ / y

/-- The unit `ε = y^ℓ / x^{ℓ - 1}`, with `ℓ = n + 1`. -/
noncomputable def ε (y : HahnSeries ℝ κ) (n : ℕ) : HahnSeries ℝ κ :=
  y ^ (n + 1) / x κ ^ n

/-- The monomial coordinate `v = u / z^{ℓ - 1}` of `C₁`. -/
noncomputable def v (y u : HahnSeries ℝ κ) (n : ℕ) : HahnSeries ℝ κ :=
  u / z y ^ n

/-- The non-monomial coordinate `w = (ε - 1) / (ℓ v) = P₁(y) / (u P₁'(y))` of `C₁`. -/
noncomputable def w (y u : HahnSeries ℝ κ) (n : ℕ) : HahnSeries ℝ κ :=
  (ε y n - 1) / ((n + 1 : HahnSeries ℝ κ) * v y u n)

variable (k) in
/-- The chart `C₁ = (k[z, v, w]_{(z, v, w)}; z, v; w; )` of level `1`: the pair chart of `(w, z, v)`. -/
noncomputable abbrev chart₁ (y u : HahnSeries ℝ κ) (n : ℕ) : Chart k κ :=
  pairChart k (w y u n) (z y) (v y u n)

variable (k) in
/-- The chart `C = (k[z', w]_{(z', w)}; z'; w; )` of level `1`, the refinement of `C₁` by `z' = (v^{m + 1} / z, z / v^m)`. -/
noncomputable abbrev chart (y u : HahnSeries ℝ κ) (n m : ℕ) : Chart k κ :=
  refChart k (w y u n) (z y) (v y u n) m

variable {y u : HahnSeries ℝ κ} {n : ℕ}

/-- `ℓ = n + 1` is the image of `ℓ ∈ k`. -/
theorem natCast_add_one_eq : (n + 1 : HahnSeries ℝ κ) = algebraMap k (HahnSeries ℝ κ) (n + 1) := by
  rw [map_add, map_natCast, map_one]

/-- `ℓ ≠ 0` in `Ω` when `ℓ ≠ 0` in `k`. -/
theorem natCast_add_one_ne_zero (hℓ : (n + 1 : k) ≠ 0) : (n + 1 : HahnSeries ℝ κ) ≠ 0 := by
  rw [natCast_add_one_eq (k := k)]
  exact (map_ne_zero _).2 hℓ

/-- `ord y > 0` when `(n + 1) ord y = n` with `n ≥ 1`. -/
theorem order_y_pos (hn0 : 0 < n) (hn : (n + 1 : ℝ) * y.order = n) : 0 < y.order := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn0
  by_contra hy
  have hy' := not_lt.1 hy
  nlinarith

/-- `y = ε z^{ℓ - 1}`. -/
theorem y_eq (hy0 : y ≠ 0) : y = ε y n * z y ^ n := by
  rw [ε, z, div_pow, div_mul_div_comm,
    eq_div_iff (mul_ne_zero (pow_ne_zero _ x_ne_zero) (pow_ne_zero _ hy0))]
  ring

/-- `x = ε z^ℓ`. -/
theorem x_eq (hy0 : y ≠ 0) : x κ = ε y n * z y ^ (n + 1) := by
  rw [ε, z, div_pow, div_mul_div_comm,
    eq_div_iff (mul_ne_zero (pow_ne_zero _ x_ne_zero) (pow_ne_zero _ hy0))]
  ring

/-- `z ≠ 0`. -/
theorem z_ne_zero (hy0 : y ≠ 0) : z y ≠ 0 :=
  div_ne_zero x_ne_zero hy0

/-- `u = v z^{ℓ - 1}`. -/
theorem u_eq (hy0 : y ≠ 0) : u = v y u n * z y ^ n :=
  (div_mul_cancel₀ u (pow_ne_zero n (z_ne_zero hy0))).symm

/-- `v ≠ 0`. -/
theorem v_ne_zero (hy0 : y ≠ 0) (hu0 : u ≠ 0) : v y u n ≠ 0 :=
  div_ne_zero hu0 (pow_ne_zero n (z_ne_zero hy0))

/-- `ε = 1 + ℓ v w`. -/
theorem ε_eq (hℓ : (n + 1 : k) ≠ 0) (hy0 : y ≠ 0) (hu0 : u ≠ 0) :
    ε y n = 1 + (n + 1) * v y u n * w y u n := by
  have h : (n + 1 : HahnSeries ℝ κ) * v y u n * w y u n = ε y n - 1 := by
    rw [w, mul_div_cancel₀ _ (mul_ne_zero (natCast_add_one_ne_zero hℓ) (v_ne_zero hy0 hu0))]
  linear_combination -h

/-- `ord z = 1 - ord y`. -/
theorem order_z (hy0 : y ≠ 0) : (z y).order = 1 - y.order := by
  rw [z, order_div x_ne_zero hy0, order_x]

/-- `ord ε = 0` when `(n + 1) ord y = n`. -/
theorem order_ε (hy0 : y ≠ 0) (hn : (n + 1 : ℝ) * y.order = n) : (ε y n).order = 0 := by
  rw [ε, order_div (pow_ne_zero _ hy0) (pow_ne_zero _ x_ne_zero), HahnSeries.order_pow,
    HahnSeries.order_pow, order_x, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination hn

/-- `ord v = ord u - ord y` when `(n + 1) ord y = n`. -/
theorem order_v (hy0 : y ≠ 0) (hu0 : u ≠ 0) (hn : (n + 1 : ℝ) * y.order = n) :
    (v y u n).order = u.order - y.order := by
  rw [v, order_div hu0 (pow_ne_zero _ (z_ne_zero hy0)), HahnSeries.order_pow, order_z hy0,
    nsmul_eq_mul]
  linear_combination hn

/-- `|ε| = 1` when `(n + 1) ord y = n`. -/
theorem absVal_ε (hy0 : y ≠ 0) (hn : (n + 1 : ℝ) * y.order = n) : absVal (ε y n) = 1 := by
  have hε0 : ε y n ≠ 0 := div_ne_zero (pow_ne_zero _ hy0) (pow_ne_zero _ x_ne_zero)
  rw [absVal_of_ne_zero hε0, order_ε hy0 hn, neg_zero, Real.exp_zero, Real.toNNReal_one]

/-- `ε = 1 + ℓ v w` is a unit of the ring of `C₁`, as `|ε| = 1`. -/
theorem isUnitIn_ε (hℓ : (n + 1 : k) ≠ 0) (hy0 : y ≠ 0) (hu0 : u ≠ 0)
    (hn : (n + 1 : ℝ) * y.order = n) : IsUnitIn (chart₁ k y u n).ring (ε y n) := by
  have hR : ∀ i, pairGens (w y u n) (z y) (v y u n) i ∈ (chart₁ k y u n).ring := fun i =>
    mem_localRing_of_mem (by rw [model_pairChart]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hεR : ε y n ∈ (chart₁ k y u n).ring := by
    rw [ε_eq hℓ hy0 hu0]
    exact add_mem (one_mem _)
      (mul_mem (mul_mem (add_mem (natCast_mem _ n) (one_mem _)) (hR 1)) (hR 2))
  exact ⟨hεR, div_ne_zero (pow_ne_zero _ hy0) (pow_ne_zero _ x_ne_zero),
    inv_mem_localRing hεR (absVal_ε hy0 hn)⟩

/-- `z ∈ K(u)`. -/
theorem z_mem : z y ∈ adjoinOne (IntermediateField.adjoin k {x κ, y}) u :=
  le_adjoinOne _ u (div_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
    (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)))

/-- `v ∈ K(u)`. -/
theorem v_mem : v y u n ∈ adjoinOne (IntermediateField.adjoin k {x κ, y}) u :=
  div_mem mem_adjoinOne_self (pow_mem z_mem _)

end Coordinates

section Steps

variable {y u : HahnSeries ℝ κ} {n : ℕ}
  (hyS : y ∈ CorankOnePoint.ratSeries k κ)
  (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x κ)) y)
  (hG : IsGaussTuple (IntermediateField.adjoin k {x κ, y}) (fun _ : Unit => u) fun _ => absVal u)
  (hθ : Irrational u.order) (hn0 : 0 < n) (hn : (n + 1 : ℝ) * y.order = n)
  (hℓ : (n + 1 : k) ≠ 0) (hyu : y.order < u.order)
  (hε : u.order - y.order < (ε y n - 1).order)

include hyS hxy hG hθ hn0 hn hℓ hyu hε

omit hyS hxy hG hθ in
/-- `ord w > 0`: `ord w = ord (ε - 1) - ord v` and `ord v = θ - q₁`. -/
theorem order_w_pos : 0 < (w y u n).order := by
  have hy := order_y_pos hn0 hn
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos (hy.trans hyu)
  have hε1 : ε y n - 1 ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.order_zero] at hε
    linarith
  rw [w, order_div hε1 (mul_ne_zero (natCast_add_one_ne_zero hℓ) (v_ne_zero hy0 hu0)),
    HahnSeries.order_mul (natCast_add_one_ne_zero hℓ) (v_ne_zero hy0 hu0),
    order_v hy0 hu0 hn, natCast_add_one_eq (k := k), HahnSeries.algebraMap_apply,
    HahnSeries.order_C]
  linarith

/-- **Worked example 20.4.6**, Step 5, the chart of level `1`: `C₁ = (k[z, v, w]_{(z, v, w)}; z, v; w; )` is a monomial chart of `K(u)`. Its model contains `x = ε z^ℓ`, `y = ε z^{ℓ - 1}` and `u = v z^{ℓ - 1}`, with `ε = 1 + ℓ v w`, so `K(u)` is its fraction field, and `ord z = 1 / ℓ` and `ord v = θ - q₁` are independent over `ℤ`, as `θ` is irrational. -/
theorem isMonomialChart_chart₁ :
    IsMonomialChart (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) (chart₁ k y u n) := by
  set F := IntermediateField.adjoin k {x κ, y}
  set G := Algebra.adjoin k (Set.range (pairGens (w y u n) (z y) (v y u n)))
  have hy := order_y_pos hn0 hn
  have hu : 0 < u.order := hy.trans hyu
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos hu
  have hxF : x κ ∈ F := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hyF : y ∈ F := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hzG : z y ∈ G := Algebra.subset_adjoin ⟨0, rfl⟩
  have hvG : v y u n ∈ G := Algebra.subset_adjoin ⟨1, rfl⟩
  have hwG : w y u n ∈ G := Algebra.subset_adjoin ⟨2, rfl⟩
  have hεG : ε y n ∈ G := by
    rw [ε_eq hℓ hy0 hu0]
    exact add_mem (one_mem _)
      (mul_mem (mul_mem (add_mem (natCast_mem G n) (one_mem G)) hvG) hwG)
  have hxG : x κ ∈ G := by
    rw [x_eq (n := n) hy0]
    exact mul_mem hεG (pow_mem hzG _)
  have hyG : y ∈ G := by
    rw [y_eq (n := n) hy0]
    exact mul_mem hεG (pow_mem hzG _)
  have huG : u ∈ G := by
    rw [u_eq (u := u) (n := n) hy0]
    exact mul_mem hvG (pow_mem hzG _)
  have hεL : ε y n ∈ adjoinOne F u :=
    le_adjoinOne F u (div_mem (pow_mem hyF _) (pow_mem hxF _))
  have hzL : z y ∈ adjoinOne F u := z_mem
  have hvL : v y u n ∈ adjoinOne F u := v_mem
  have hw0 := order_w_pos hn0 hn hℓ hyu hε
  have hord : (z y).order = ((1 / (n + 1) : ℚ) : ℝ) := by
    rw [order_z hy0]
    have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination -hn
  refine isMonomialChart_pairChart (isMonomialChart_gaussChart_chart hyS hxy hG hy hu hθ)
    rfl rfl rfl (model_gaussChart_le hxG hyG huG) (fun i => ?_) (fun i => ?_) (z_ne_zero hy0)
    (v_ne_zero hy0 hu0) ?_
  · fin_cases i
    · exact hzL
    · exact hvL
    · exact div_mem (sub_mem hεL (one_mem _))
        (mul_mem (add_mem (natCast_mem _ n) (one_mem _)) hvL)
  · fin_cases i
    · refine absVal_lt_one_of_order_pos ?_
      change 0 < (z y).order
      rw [order_z hy0]
      have h : (y.order) * (n + 1) = n := by linear_combination hn
      have h' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    · refine absVal_lt_one_of_order_pos ?_
      change 0 < (v y u n).order
      rw [order_v hy0 hu0 hn]
      linarith
    · exact absVal_lt_one_of_order_pos hw0
  · rw [hord, order_v hy0 hu0 hn]
    refine linearIndependent_rat_irrational (by positivity) ?_
    have hq : y.order = ((n / (n + 1) : ℚ) : ℝ) := by
      have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      linear_combination hn
    rw [hq]
    exact Irrational.sub_ratCast _ hθ

/-- **Worked example 20.4.6**, Step 5, monomial denominators: `C₁` has monomial denominators over `A[u] = k[x, y, u]`. The product `(x y u)^{ℓ - 1} = ε^{2 (ℓ - 1)} v^{ℓ - 1} z^{(ℓ - 1)(3 ℓ - 2)}` is a monomial of `C₁`, and `z (x y u)^{ℓ - 1} = x^ℓ y^{ℓ - 2} u^{ℓ - 1}`, `v (x y u)^{ℓ - 1} = y^{2 ℓ - 2} u^ℓ` and `w (x y u)^{ℓ - 1} = x^{ℓ - 1} u^{ℓ - 2} (y^ℓ - x^{ℓ - 1}) / ℓ` lie in `k[x, y, u]`. -/
theorem hasMonomialDenominators_chart₁ :
    HasMonomialDenominators (chart₁ k y u n) (Algebra.adjoin k {x κ, y, u}) := by
  have hy := order_y_pos hn0 hn
  have hu : 0 < u.order := hy.trans hyu
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos hu
  have hx0 : x κ ≠ 0 := x_ne_zero
  have hz0 := z_ne_zero (κ := κ) hy0
  have hv0 := v_ne_zero (n := n) hy0 hu0
  have hℓ0 := natCast_add_one_ne_zero (κ := κ) hℓ
  have hC := isMonomialChart_chart₁ hyS hxy hG hθ hn0 hn hℓ hyu hε
  set C := chart₁ k y u n
  set A := Algebra.adjoin k {x κ, y, u}
  have hxA : x κ ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hyA : y ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have huA : u ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hR : ∀ i, pairGens (w y u n) (z y) (v y u n) i ∈ C.ring := fun i =>
    mem_localRing_of_mem (by rw [model_pairChart]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hεU : IsUnitIn C.ring (ε y n) := isUnitIn_ε hℓ hy0 hu0 hn
  have hεR : ε y n ∈ C.ring := hεU.1
  have hzM : IsMonomial C (z y) := isMonomial_z (C := C) (0 : Fin 2)
  have hvM : IsMonomial C (v y u n) := isMonomial_z (C := C) (1 : Fin 2)
  have hεM : IsMonomial C (ε y n) := isMonomial_of_isUnitIn hεU
  have hxM : IsMonomial C (x κ) := by
    rw [x_eq (n := n) hy0]
    exact isMonomial_mul hC.z_ne_zero hεM (isMonomial_pow hC.z_ne_zero hzM _)
  have hyM : IsMonomial C y := by
    rw [y_eq (n := n) hy0]
    exact isMonomial_mul hC.z_ne_zero hεM (isMonomial_pow hC.z_ne_zero hzM _)
  have huM : IsMonomial C u := by
    rw [u_eq (u := u) (n := n) hy0]
    exact isMonomial_mul hC.z_ne_zero hvM (isMonomial_pow hC.z_ne_zero hzM _)
  have hbM : IsMonomial C ((x κ * y * u) ^ n) :=
    isMonomial_pow hC.z_ne_zero
      (isMonomial_mul hC.z_ne_zero (isMonomial_mul hC.z_ne_zero hxM hyM) huM) _
  have hbA : (x κ * y * u) ^ n ∈ A := pow_mem (mul_mem (mul_mem hxA hyA) huA) _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine hasMonomialDenominators_of_adjoin hC.z_ne_zero hC.model.2.2.2 model_pairChart
    (Algebra.adjoin_le ?_) ?_
  · refine Set.insert_subset_iff.2 ⟨?_, Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩⟩
    · change x κ ∈ C.ring
      rw [x_eq (n := m + 1) hy0]
      exact mul_mem hεR (pow_mem (hR 0) _)
    · change y ∈ C.ring
      rw [y_eq (n := m + 1) hy0]
      exact mul_mem hεR (pow_mem (hR 0) _)
    · change u ∈ C.ring
      rw [u_eq (u := u) (n := m + 1) hy0]
      exact mul_mem (hR 1) (pow_mem (hR 0) _)
  · rintro _ ⟨i, rfl⟩
    refine ⟨_, hbA, hbM, ?_⟩
    fin_cases i
    · change z y * (x κ * y * u) ^ (m + 1) ∈ A
      rw [show z y * (x κ * y * u) ^ (m + 1) = x κ ^ (m + 2) * y ^ m * u ^ (m + 1) by
        rw [z, div_mul_eq_mul_div, div_eq_iff hy0]
        ring]
      exact mul_mem (mul_mem (pow_mem hxA _) (pow_mem hyA _)) (pow_mem huA _)
    · change v y u (m + 1) * (x κ * y * u) ^ (m + 1) ∈ A
      rw [show v y u (m + 1) * (x κ * y * u) ^ (m + 1) = y ^ (2 * (m + 1)) * u ^ (m + 2) by
        rw [v, z, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div,
          div_eq_iff (pow_ne_zero _ hx0)]
        ring]
      exact mul_mem (pow_mem hyA _) (pow_mem huA _)
    · change w y u (m + 1) * (x κ * y * u) ^ (m + 1) ∈ A
      rw [show w y u (m + 1) * (x κ * y * u) ^ (m + 1) =
          algebraMap k (HahnSeries ℝ κ) ((m + 1 + 1 : k)⁻¹) * x κ ^ (m + 1) * u ^ m *
            (y ^ (m + 1 + 1) - x κ ^ (m + 1)) by
        have hℓ' : ((m : HahnSeries ℝ κ) + 1 + 1) ≠ 0 := by
          have := hℓ0
          push_cast at this
          exact this
        have hv' : v y u (m + 1) = u * y ^ (m + 1) / x κ ^ (m + 1) := by
          rw [v, z, div_pow, div_div_eq_mul_div]
        rw [map_inv₀, map_add, map_add, map_natCast, map_one, w, hv', ε]
        field_simp
        push_cast
        ring]
      exact mul_mem (mul_mem (mul_mem (A.algebraMap_mem _) (pow_mem hxA _)) (pow_mem huA _))
        (sub_mem (pow_mem hyA _) (pow_mem hxA _))

omit hyS hxy hG hθ hℓ hε in
/-- **Worked example 20.4.6**, Step 7, the torus flow: let `g` be an isometric automorphism of `Ω` that fixes `k` and the tuple `a`, with `|1 + a_l| = 1` for all `l`, and that is a torus flow of `u` over `K`: it fixes `K` and sends `u` to `u (1 + a_l)` for some `l`. Then `g` fixes `z` and `ε`, sends `v` to `v (1 + a_l)` and `w` to `w (1 + a_l)⁻¹`, and is stable at `C₁` by Lemma 21.1.7(d). -/
theorem isStableAt_chart₁ {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ l, g (a l) = a l) (ha1 : ∀ l, absVal (1 + a l) = 1)
    (hT : IsTorusFlow (IntermediateField.adjoin k {x κ, y}) ![u] 0 a g) :
    IsStableAt (chart₁ k y u n) a g := by
  have hy := order_y_pos hn0 hn
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos (hy.trans hyu)
  obtain ⟨hF, ⟨l, hl⟩, -⟩ := hT
  have hgu : g u = u * (1 + a l) := hl
  have hgx : g (x κ) = x κ := hF _ (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hgy : g y = y :=
    hF _ (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
  have hgz : g (z y) = z y := by rw [z, map_div₀, hgx, hgy]
  have hgε : g (ε y n) = ε y n := by rw [ε, map_div₀, map_pow, map_pow, hgx, hgy]
  have hgv : g (v y u n) = v y u n * (1 + a l) := by
    rw [v, map_div₀, map_pow, hgz, hgu, div_mul_eq_mul_div]
  refine isStableAt_pairChart hg hk ha (ha1 l) (z_ne_zero hy0) (v_ne_zero hy0 hu0) hgz hgv ?_
  rw [w, map_div₀, map_sub, map_one, hgε, map_mul, map_add, map_natCast, map_one, hgv,
    ← mul_assoc, div_mul_eq_div_div, div_eq_mul_inv (_ / _)]

set_option maxHeartbeats 1000000 in
omit hyS hxy hG hθ in
/-- **Worked example 20.4.6**, Step 6, the translation at level `1`. Let `α` be the translation of `K(u)` along the non-monomial coordinate `y` of the chart of `K(u)` given by Proposition 13.2.4, so `α(x) = x`, `α(u) = u` and `α(y) = y + X`, and let `β = α_u` be its rescaling by `u`. With `q = u / y = v / ε ∈ R`, `β(y) = y (1 + q X)`, so `β(z) = z (1 + q X)⁻¹`, `β(v) = v (1 + q X)^{ℓ - 1}` and `ℓ (1 + q X)^{ℓ - 1} β(w) = ℓ w + X ∑_{i < ℓ} (1 + q X)^i`. So `β` maps the ring `R` of `C₁` into `R[[X]]` and `β(z_j) / z_j ∈ R[[X]]` for both monomial coordinates, which is clause (3b) of Statement C at `C₁`, and the coefficient of `X` in `β(w)` is `(1 + v w) / ε`, of absolute value `1`, which is clause (3c). Here `ℓ ≠ 0` in `k` is used. -/
theorem rescaled_mem_ring_chart₁
    {α : adjoinOne (IntermediateField.adjoin k {x κ, y}) u →ₐ[k]
      PowerSeries (adjoinOne (IntermediateField.adjoin k {x κ, y}) u)}
    (h : IsCoordinateTranslation _ (gaussChart (CorankOnePoint.chart k y) u)
      (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    (∀ f ∈ (chart₁ k y u n).ring, ∀ e,
      u ^ e * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α e f ∈
        (chart₁ k y u n).ring) ∧
    (∀ j e, u ^ e * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α e
      ((chart₁ k y u n).z j) / (chart₁ k y u n).z j ∈ (chart₁ k y u n).ring) ∧
    u * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α 1 (w y u n) =
      (1 + v y u n * w y u n) / ε y n ∧
    absVal (u * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α 1
      (w y u n)) = 1 := by
  have hxF : x κ ∈ IntermediateField.adjoin k {x κ, y} :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hyF : y ∈ IntermediateField.adjoin k {x κ, y} :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hxL : x κ ∈ adjoinOne (IntermediateField.adjoin k {x κ, y}) u := le_adjoinOne _ u hxF
  have hyL : y ∈ adjoinOne (IntermediateField.adjoin k {x κ, y}) u := le_adjoinOne _ u hyF
  have huL : u ∈ adjoinOne (IntermediateField.adjoin k {x κ, y}) u := mem_adjoinOne_self
  have hzL : z y ∈ adjoinOne (IntermediateField.adjoin k {x κ, y}) u := z_mem
  have hvL : v y u n ∈ adjoinOne (IntermediateField.adjoin k {x κ, y}) u := v_mem
  revert α hxL hyL huL hzL hvL
  generalize adjoinOne (IntermediateField.adjoin k {x κ, y}) u = L
  intro α h hxL hyL huL hzL hvL
  set C₁ := chart₁ k y u n
  set R := C₁.ring
  have hy := order_y_pos hn0 hn
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos (hy.trans hyu)
  have hz0 := z_ne_zero (κ := κ) hy0
  have hv0 := v_ne_zero (n := n) hy0 hu0
  have hε0 : ε y n ≠ 0 := div_ne_zero (pow_ne_zero _ hy0) (pow_ne_zero _ x_ne_zero)
  have hℓ0 := natCast_add_one_ne_zero (κ := κ) (n := n) hℓ
  have hεU := isUnitIn_ε hℓ hy0 hu0 hn
  have hR : ∀ i, pairGens (w y u n) (z y) (v y u n) i ∈ R := fun i =>
    mem_localRing_of_mem (by rw [model_pairChart]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  -- The elements of `L`.
  have hεL : ε y n ∈ L := div_mem (pow_mem hyL _) (pow_mem hxL _)
  have hℓL : (n + 1 : HahnSeries ℝ κ) ∈ L := add_mem (natCast_mem L n) (one_mem L)
  have hwL : w y u n ∈ L := div_mem (sub_mem hεL (one_mem L)) (mul_mem hℓL hvL)
  have hqL : u / y ∈ L := div_mem huL hyL
  set xL : L := ⟨x κ, hxL⟩
  set yL : L := ⟨y, hyL⟩
  set uL : L := ⟨u, huL⟩
  set zL : L := ⟨z y, hzL⟩
  set vL : L := ⟨v y u n, hvL⟩
  set εL : L := ⟨ε y n, hεL⟩
  set wL : L := ⟨w y u n, hwL⟩
  set qL : L := ⟨u / y, hqL⟩
  have hvL0 : vL ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  have hzL0 : zL ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
  -- The relations between them.
  have hzy : zL * yL = xL := Subtype.ext (div_mul_cancel₀ (x κ) hy0)
  have hvz : vL * zL ^ n = uL := Subtype.ext (u_eq hy0).symm
  have hεx : εL * xL ^ n = yL ^ (n + 1) :=
    Subtype.ext (div_mul_cancel₀ (y ^ (n + 1)) (pow_ne_zero _ x_ne_zero))
  have hεw : εL = 1 + (n + 1) * vL * wL := Subtype.ext (by
    push_cast
    change ε y n = 1 + (n + 1) * v y u n * w y u n
    exact ε_eq hℓ hy0 hu0)
  have hyq : yL * qL = uL := Subtype.ext (mul_div_cancel₀ u hy0)
  have hεq : εL * qL = vL := Subtype.ext (by
    change ε y n * (u / y) = v y u n
    have hx0 : x κ ≠ 0 := x_ne_zero
    rw [ε, v, z, div_pow]
    field_simp
    ring)
  -- The translation `α` and its rescaling `β = α_u`.
  have hα0 : ∀ f, PowerSeries.constantCoeff (α.toRingHom f) = f := h.constantCoeff_eq
  have hk : ∀ c : k, α.toRingHom (algebraMap k L c) = PowerSeries.C (algebraMap k L c) :=
    fun c => by
      change α (algebraMap k L c) = _
      rw [α.commutes, PowerSeries.algebraMap_apply]
  have hαx : α xL = PowerSeries.C xL := by
    have h' : α (ofAmbient L (x κ)) = PowerSeries.C (ofAmbient L (x κ)) :=
      h.map_other (Sum.inl (Fin.castSucc (0 : Fin 1))) Sum.inl_ne_inr
    rwa [ofAmbient_of_mem hxL] at h'
  have hαu : α uL = PowerSeries.C uL := by
    have h' : α (ofAmbient L u) = PowerSeries.C (ofAmbient L u) :=
      h.map_other (Sum.inl (Fin.last 1)) Sum.inl_ne_inr
    rwa [ofAmbient_of_mem huL] at h'
  have hαy : α yL = PowerSeries.C yL + PowerSeries.C 1 * PowerSeries.X := by
    have h' : α (ofAmbient L y) = PowerSeries.C (ofAmbient L y) +
        PowerSeries.C 1 * PowerSeries.X := by
      have h' := h.map_self
      rwa [show ofAmbient L ((gaussChart (CorankOnePoint.chart k y) u).normalizer
        (Sum.inr (Sum.inl (0 : Fin 1)))) = 1 from ofAmbient_of_mem (one_mem L)] at h'
    rwa [ofAmbient_of_mem hyL] at h'
  set β : L →+* PowerSeries L := (PowerSeries.rescale uL).comp α.toRingHom
  have hβ : ∀ f : L, ∀ e, ((PowerSeries.coeff e (β f) : L) : HahnSeries ℝ κ) =
      u ^ e * seriesCoeff L α e f := fun f e => coe_coeff_rescale α uL e f
  have hrC : ∀ c : L, PowerSeries.rescale uL (PowerSeries.C c) = PowerSeries.C c := fun c =>
    PowerSeries.ext fun e => by
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with he
      · rw [he, pow_zero, one_mul]
      · rw [mul_zero]
  have hβC : ∀ c : L, α c = PowerSeries.C c → β c = PowerSeries.C c := fun c hc => by
    change PowerSeries.rescale uL (α c) = _
    rw [hc, hrC]
  set Q : PowerSeries L := 1 + PowerSeries.C qL * PowerSeries.X with hQ
  have hβy : β yL = PowerSeries.C yL * Q := by
    change PowerSeries.rescale uL (α yL) = _
    rw [hQ, hαy, map_add, map_mul, hrC, hrC, PowerSeries.rescale_X, map_one, one_mul, mul_add,
      mul_one, ← mul_assoc, ← map_mul, hyq]
  have hC0 : ∀ c : L, c ≠ 0 → PowerSeries.C c ≠ 0 := fun c hc h' =>
    hc (by simpa using congrArg PowerSeries.constantCoeff h')
  -- `β(z) (1 + q X) = z`, `β(v) = v (1 + q X)^{ℓ - 1}` and `β(ε) = ε (1 + q X)^ℓ`.
  have hβz : Q * β zL = PowerSeries.C zL := by
    have h' : β zL * β yL = PowerSeries.C zL * PowerSeries.C yL := by
      rw [← map_mul, hzy, hβC _ hαx, ← map_mul, hzy]
    rw [hβy] at h'
    have hy0' : PowerSeries.C yL ≠ 0 := hC0 _ fun h => hy0 (congrArg Subtype.val h)
    exact mul_right_cancel₀ hy0' (by linear_combination h')
  have hβv : β vL = PowerSeries.C vL * Q ^ n := by
    have h' : β vL * β zL ^ n = PowerSeries.C vL * PowerSeries.C zL ^ n := by
      rw [← map_pow, ← map_mul, hvz, hβC _ hαu, ← map_pow, ← map_mul, hvz]
    have hzn : PowerSeries.C zL ^ n ≠ 0 := pow_ne_zero _ (hC0 _ hzL0)
    have hz' : Q ^ n * β zL ^ n = PowerSeries.C zL ^ n := by rw [← mul_pow, hβz]
    refine mul_right_cancel₀ hzn ?_
    linear_combination Q ^ n * h' - β vL * hz'
  have hβε : β εL = PowerSeries.C εL * Q ^ (n + 1) := by
    have hxL0 : xL ≠ 0 := fun h => x_ne_zero (congrArg Subtype.val h)
    have h' : β εL * PowerSeries.C xL ^ n = PowerSeries.C yL ^ (n + 1) * Q ^ (n + 1) := by
      rw [← hβC _ hαx, ← map_pow β, ← map_mul β, hεx, map_pow, hβy, mul_pow]
    have h'' : PowerSeries.C εL * PowerSeries.C xL ^ n = PowerSeries.C yL ^ (n + 1) := by
      rw [← map_pow, ← map_pow, ← map_mul, hεx]
    refine mul_right_cancel₀ (pow_ne_zero n (hC0 _ hxL0)) ?_
    linear_combination h' - Q ^ (n + 1) * h''
  -- `ℓ (1 + q X)^{ℓ - 1} β(w) = ℓ w + X S` with `S = ∑_{i < ℓ} (1 + q X)^i`.
  set S : PowerSeries L := ∑ i ∈ Finset.range (n + 1), Q ^ i with hSdef
  have hS : S * (Q - 1) = Q ^ (n + 1) - 1 := geom_sum_mul Q (n + 1)
  have hβw : ((n + 1 : PowerSeries L) * Q ^ n) * β wL =
      (n + 1 : PowerSeries L) * PowerSeries.C wL + PowerSeries.X * S := by
    have hw : wL * ((n + 1) * vL) = εL - 1 := Subtype.ext (by
      push_cast
      change w y u n * ((n + 1) * v y u n) = ε y n - 1
      rw [w, div_mul_cancel₀ _ (mul_ne_zero hℓ0 hv0)])
    have h' : β wL * ((n + 1) * β vL) = β εL - 1 := by
      rw [← map_natCast β n, ← map_one β, ← map_add β, ← map_mul β, ← map_mul β, hw, map_sub,
        map_one]
    rw [hβv, hβε] at h'
    have hεw' : PowerSeries.C εL = 1 + (n + 1) * PowerSeries.C vL * PowerSeries.C wL := by
      rw [hεw, map_add, map_mul, map_mul, map_one, map_add, map_natCast, map_one]
    have hεq' : PowerSeries.C εL * PowerSeries.C qL = PowerSeries.C vL := by
      rw [← map_mul, hεq]
    refine mul_left_cancel₀ (hC0 _ hvL0) ?_
    linear_combination h' + hεw' - PowerSeries.C εL * hS + PowerSeries.C εL * S * hQ +
      PowerSeries.X * S * hεq'
  -- `β` maps the generators of `C₁` into `R[[X]]`.
  have hCm : ∀ c : L, (c : HahnSeries ℝ κ) ∈ R → PowerSeries.C c ∈ seriesSubring L R :=
    fun c hc => mem_seriesSubring.2 fun e => by
      rw [PowerSeries.coeff_C]
      split_ifs
      · exact hc
      · exact zero_mem R
  have hXm : PowerSeries.X ∈ seriesSubring L R := mem_seriesSubring.2 fun e => by
    rw [PowerSeries.coeff_X]
    split_ifs
    · exact one_mem R
    · exact zero_mem R
  have hεqΩ : ε y n * (u / y) = v y u n := congrArg Subtype.val hεq
  have hqR : u / y ∈ R := by
    have h' : u / y = v y u n * (ε y n)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hε0, mul_comm]
      exact hεqΩ
    rw [h']
    exact mul_mem (hR 1) hεU.2.2
  have hQm : Q ∈ seriesSubring L R := add_mem (one_mem _) (mul_mem (hCm qL hqR) hXm)
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by
    rw [hQ, map_add, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero]
  have hQ0' : PowerSeries.constantCoeff Q ≠ 0 := by
    rw [hQ0]
    exact one_ne_zero
  have hQ0'' : ((PowerSeries.constantCoeff Q : L) : HahnSeries ℝ κ)⁻¹ ∈ R := by
    rw [hQ0, OneMemClass.coe_one, inv_one]
    exact one_mem R
  have hSm : S ∈ seriesSubring L R := sum_mem fun i _ => pow_mem hQm i
  have hzm' : β zL * PowerSeries.C zL⁻¹ ∈ seriesSubring L R := by
    refine mem_seriesSubring_of_mul_eq (F := Q) (H := 1) ?_ hQm (one_mem _) hQ0' hQ0''
    rw [← mul_assoc, hβz, ← map_mul, mul_inv_cancel₀ hzL0, map_one]
  have hzm : β zL ∈ seriesSubring L R := by
    have h' : β zL = β zL * PowerSeries.C zL⁻¹ * PowerSeries.C zL := by
      rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hzL0, map_one, mul_one]
    rw [h']
    exact mul_mem hzm' (hCm zL (hR 0))
  have hvm' : β vL * PowerSeries.C vL⁻¹ ∈ seriesSubring L R := by
    rw [hβv, mul_comm (PowerSeries.C vL), mul_assoc, ← map_mul, mul_inv_cancel₀ hvL0, map_one,
      mul_one]
    exact pow_mem hQm n
  have hvm : β vL ∈ seriesSubring L R := by
    rw [hβv]
    exact mul_mem (hCm vL (hR 1)) (pow_mem hQm n)
  obtain ⟨ℓL, hℓL⟩ : ∃ c : L, c = n + 1 := ⟨_, rfl⟩
  have hℓL0 : ℓL ≠ 0 := fun h' => hℓ0 (by simpa [hℓL] using congrArg Subtype.val h')
  have hℓC : (n + 1 : PowerSeries L) = PowerSeries.C ℓL := by
    rw [hℓL, map_add, map_natCast, map_one]
  rw [hℓC] at hβw
  have hwm : β wL ∈ seriesSubring L R := by
    refine mem_seriesSubring_of_mul_eq hβw (mul_mem (hCm ℓL ?_) (pow_mem hQm n))
      (add_mem (mul_mem (hCm ℓL ?_) (hCm wL (hR 2))) (mul_mem hXm hSm)) ?_ ?_
    · rw [hℓL]
      push_cast
      exact add_mem (natCast_mem R n) (one_mem R)
    · rw [hℓL]
      push_cast
      exact add_mem (natCast_mem R n) (one_mem R)
    · rw [map_mul, map_pow, hQ0, one_pow, mul_one, PowerSeries.constantCoeff_C]
      exact hℓL0
    · rw [map_mul, map_pow, hQ0, one_pow, mul_one, PowerSeries.constantCoeff_C, hℓL]
      push_cast
      rw [natCast_add_one_eq (k := k), ← map_inv₀]
      exact R.algebraMap_mem _
  -- The coefficient of `X` in `β(w)` is `1 - (ℓ - 1) q w`.
  have hmul1 : ∀ φ ψ : PowerSeries L, PowerSeries.coeff 1 (φ * ψ) =
      PowerSeries.coeff 0 φ * PowerSeries.coeff 1 ψ +
        PowerSeries.coeff 1 φ * PowerSeries.coeff 0 ψ := fun φ ψ => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hX1 : ∀ φ : PowerSeries L, PowerSeries.coeff 1 (PowerSeries.X * φ) =
      PowerSeries.coeff 0 φ := fun φ => PowerSeries.coeff_succ_X_mul 0 φ
  have hQc0 : ∀ j : ℕ, PowerSeries.coeff 0 (Q ^ j) = 1 := fun j => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hQ0, one_pow]
  have hQ00 : PowerSeries.coeff 0 Q = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ0]
  have hQ1 : PowerSeries.coeff 1 Q = qL := by
    rw [hQ, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right one_ne_zero, ite_eq_left rfl, zero_add, mul_one]
  have hQc1 : ∀ j : ℕ, PowerSeries.coeff 1 (Q ^ j) = j * qL := fun j => by
    induction j with
    | zero => rw [pow_zero, PowerSeries.coeff_one, ite_eq_right one_ne_zero, Nat.cast_zero,
        zero_mul]
    | succ j ih =>
      rw [pow_succ, hmul1, ih, hQc0, hQ1, hQ00]
      push_cast
      ring
  have hS0 : PowerSeries.coeff 0 S = ℓL := by
    rw [hSdef, map_sum]
    simp only [hQc0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hℓL,
      Nat.cast_add, Nat.cast_one]
  have hβ0 : ∀ f : L, PowerSeries.coeff 0 (β f) = f := fun f => by
    change PowerSeries.coeff 0 (PowerSeries.rescale uL (α f)) = f
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hα0 f
  have hw1 : PowerSeries.coeff 1 (β wL) = 1 - n * qL * wL := by
    have h1 := congrArg (PowerSeries.coeff 1) hβw
    rw [hmul1, map_add (PowerSeries.coeff 1), hX1, hS0, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C, ite_eq_right one_ne_zero, hQc0, hQc1,
      hβ0] at h1
    refine mul_left_cancel₀ hℓL0 ?_
    linear_combination h1
  have hc1 : u * seriesCoeff L α 1 (w y u n) = 1 - n * (u / y) * w y u n := by
    have h' : ((PowerSeries.coeff 1 (β wL) : L) : HahnSeries ℝ κ) =
        u ^ 1 * seriesCoeff L α 1 (w y u n) := hβ wL 1
    rw [hw1, pow_one] at h'
    rw [← h']
    push_cast
    rfl
  have hform : 1 - n * (u / y) * w y u n = (1 + v y u n * w y u n) / ε y n := by
    rw [eq_div_iff hε0]
    linear_combination ε_eq hℓ hy0 hu0 - (n : HahnSeries ℝ κ) * w y u n * hεqΩ
  have hvw : absVal (v y u n * w y u n) < 1 := by
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le
      (absVal_lt_one_of_order_pos (order_w_pos hn0 hn hℓ hyu hε)).le).trans_lt
      (absVal_lt_one_of_order_pos ?_)
    rw [order_v hy0 hu0 hn]
    linarith
  -- Assembling: `β` maps `R` into `R[[X]]`, and `β(z_j) / z_j ∈ R[[X]]`.
  have hL : (C₁.model : Set (HahnSeries ℝ κ)) ⊆ L := fun a ha => by
    rw [model_pairChart] at ha
    refine Algebra.adjoin_le (S := L.toSubalgebra) ?_ ha
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hzL, hvL, hwL]
  have hgen : ∀ s ∈ Set.range (pairGens (w y u n) (z y) (v y u n)), ∀ e,
      u ^ e * seriesCoeff L α e s ∈ R := by
    rintro _ ⟨i, rfl⟩ e
    fin_cases i
    · have h' := mem_seriesSubring.1 hzm e
      rw [hβ] at h'
      exact h'
    · have h' := mem_seriesSubring.1 hvm e
      rw [hβ] at h'
      exact h'
    · have h' := mem_seriesSubring.1 hwm e
      rw [hβ] at h'
      exact h'
  have hRz : ∀ j e, u ^ e * seriesCoeff L α e (C₁.z j) / C₁.z j ∈ R := by
    intro j e
    fin_cases j
    · have h' := mem_seriesSubring.1 hzm' e
      rw [PowerSeries.coeff_mul_C, IntermediateField.coe_mul, hβ, IntermediateField.coe_inv,
        ← div_eq_mul_inv] at h'
      exact h'
    · have h' := mem_seriesSubring.1 hvm' e
      rw [PowerSeries.coeff_mul_C, IntermediateField.coe_mul, hβ, IntermediateField.coe_inv,
        ← div_eq_mul_inv] at h'
      exact h'
  refine ⟨fun f hf e => rescaled_mem_ring (α := α.toRingHom) (v := uL) hα0 hk hL
    model_pairChart.symm hgen hf e, hRz, hc1.trans hform, ?_⟩
  rw [hc1, hform, map_div₀, absVal.map_one_add_of_lt hvw, absVal_ε hy0 hn, div_one]

variable {m : ℕ} (hm1 : (m : ℝ) * (u.order - y.order) < 1 - y.order)
  (hm2 : 1 - y.order < (m + 1 : ℝ) * (u.order - y.order))

include hm1 hm2

/-- **Worked example 20.4.6**, Step 5, the toric refinement of level `1`: for `m` with `m (θ - q₁) < 1 / ℓ < (m + 1)(θ - q₁)`, that is `m ord v < ord z < (m + 1) ord v`, `z' = (v^{m + 1} / z, z / v^m)` gives a toric refinement of `C₁` with exponent matrix `(m, m + 1; 1, 1)`: `|z'_j| < 1`, the determinant is `-1`, and `z = z'₁^m z'₂^{m + 1}`, `v = z'₁ z'₂`. -/
theorem isToricRefinement_chart :
    IsToricRefinement (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) (chart₁ k y u n)
      (zRef (z y) (v y u n) m) Fin.elim0 (expMatrix m) := by
  have hy := order_y_pos hn0 hn
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos (hy.trans hyu)
  exact isToricRefinement_refChart (isMonomialChart_chart₁ hyS hxy hG hθ hn0 hn hℓ hyu hε)
    z_mem v_mem (z_ne_zero hy0) (v_ne_zero hy0 hu0)
    (by rwa [order_z hy0, order_v hy0 hu0 hn]) (by rwa [order_z hy0, order_v hy0 hu0 hn])

/-- **Worked example 20.4.6**, Step 5, the chart of level `1`: `C` is a monomial chart of `K(u)`. -/
theorem isMonomialChart_chart :
    IsMonomialChart (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) (chart k y u n m) :=
  (isToricRefinement_chart hyS hxy hG hθ hn0 hn hℓ hyu hε hm1 hm2).isMonomialChart
    (isMonomialChart_chart₁ hyS hxy hG hθ hn0 hn hℓ hyu hε)

/-- **Worked example 20.4.6**, Step 5, monomial denominators: `C` has monomial denominators over `A[u] = k[x, y, u]`, by Lemma 20.3.3(a). -/
theorem hasMonomialDenominators_chart :
    HasMonomialDenominators (chart k y u n m) (Algebra.adjoin k {x κ, y, u}) :=
  (isToricRefinement_chart hyS hxy hG hθ hn0 hn hℓ hyu hε hm1 hm2).hasMonomialDenominators_of
    (isMonomialChart_chart₁ hyS hxy hG hθ hn0 hn hℓ hyu hε)
    (A := (Algebra.adjoin k {x κ, y, u}).toSubring)
    (hasMonomialDenominators_chart₁ hyS hxy hG hθ hn0 hn hℓ hyu hε)

/-- **Worked example 20.4.6**, Step 7, the torus flow on `C`: a torus flow `θ₁` of `u` over `K` as in `isStableAt_chart₁` is stable at `C`, since `C` is a toric refinement of `C₁`. -/
theorem isStableAt_chart {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ l, g (a l) = a l) (ha1 : ∀ l, absVal (1 + a l) = 1)
    (hT : IsTorusFlow (IntermediateField.adjoin k {x κ, y}) ![u] 0 a g) :
    IsStableAt (chart k y u n m) a g :=
  (isStableAt_chart₁ hn0 hn hyu hg hk ha ha1 hT).toricRefinement
    (isToricRefinement_chart hyS hxy hG hθ hn0 hn hℓ hyu hε hm1 hm2)
    (isMonomialChart_chart₁ hyS hxy hG hθ hn0 hn hℓ hyu hε).z_ne_zero hg

/-- **Worked example 20.4.6**, Step 6 at level `1`, on `C`: the translation `α` of `K(u)` along `y`, rescaled by `u` as in `rescaled_mem_ring_chart₁`, maps the ring of `C` into its power series ring, `α_u(z'_j) / z'_j` lies there for each `j`, and the coefficient of `X` at `w` is `(1 + v w) / ε`, of absolute value `1`. These are clauses (3b) and (3c) of Statement C at `C`, since `C` is a toric refinement of `C₁` and `w` is a coordinate of both. -/
theorem rescaled_mem_ring_chart
    {α : adjoinOne (IntermediateField.adjoin k {x κ, y}) u →ₐ[k]
      PowerSeries (adjoinOne (IntermediateField.adjoin k {x κ, y}) u)}
    (h : IsCoordinateTranslation _ (gaussChart (CorankOnePoint.chart k y) u)
      (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    (∀ f ∈ (chart k y u n m).ring, ∀ e,
      u ^ e * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α e f ∈
        (chart k y u n m).ring) ∧
    (∀ j e, u ^ e * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α e
      (zRef (z y) (v y u n) m j) / zRef (z y) (v y u n) m j ∈ (chart k y u n m).ring) ∧
    u * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α 1 (w y u n) =
      (1 + v y u n * w y u n) / ε y n ∧
    absVal (u * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α 1
      (w y u n)) = 1 := by
  have hC := isMonomialChart_chart₁ hyS hxy hG hθ hn0 hn hℓ hyu hε
  have hk : ∀ c : k, α.toRingHom (algebraMap k _ c) = PowerSeries.C (algebraMap k _ c) :=
    fun c => by
      change α (algebraMap k _ c) = _
      rw [α.commutes, PowerSeries.algebraMap_apply]
  obtain ⟨hR, hRz, hc, habs⟩ := rescaled_mem_ring_chart₁ hn0 hn hℓ hyu hε h
  obtain ⟨hA, hB⟩ := (isToricRefinement_chart hyS hxy hG hθ hn0 hn hℓ hyu hε hm1 hm2).rescaled_mem_ring
    (α := α.toRingHom) (v := ⟨u, mem_adjoinOne_self⟩) h.constantCoeff_eq hk hC.model.2.1
    hC.z_ne_zero hR hRz
  exact ⟨hA, hB, hc, habs⟩

omit hyS hxy hG hθ hε hm1 hm2 in
/-- **Worked example 20.4.6**, level `1`, the element of `Ψ`: for `m ≥ 1`, `x = ε z'₁^{m ℓ} z'₂^{(m + 1) ℓ}` is an adapted monomial of `C`, as `ε` is a unit. -/
theorem isAdapted_x (hm : 0 < m) : IsAdapted (chart k y u n m) (x κ) := by
  have hy := order_y_pos hn0 hn
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos (hy.trans hyu)
  have hz0 := z_ne_zero (κ := κ) hy0
  have hv0 := v_ne_zero (n := n) hy0 hu0
  have hεU := isUnitIn_ε hℓ hy0 hu0 hn
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hX := X_eq (n := m + 1) hz0 hv0
  have hsub := Chart.ring_subset_refine (chart₁ k y u n) (zRef (z y) (v y u n) (m + 1)) Fin.elim0
  set Z := zRef (z y) (v y u n) (m + 1)
  refine isAdapted_refChart ⟨hsub hεU.1, hεU.2.1, hsub hεU.2.2⟩ (m * (n + 1) + n)
    ((m + 1) * (n + 1) + n) ?_ (zRef_ne_zero hz0 hv0)
  conv_lhs => rw [x_eq (n := n) hy0, hX]
  ring

omit hyS hxy hG hθ hℓ hε hm1 hm2 in
/-- **Worked example 20.4.6**, level `1`, the new variable: `u = v z^{ℓ - 1} = z'₁^{1 + m (ℓ - 1)} z'₂^{1 + (m + 1)(ℓ - 1)}` is an adapted monomial of `C`. -/
theorem isAdapted_u : IsAdapted (chart k y u n m) u := by
  have hy := order_y_pos hn0 hn
  have hy0 := ne_zero_of_order_pos hy
  have hu0 := ne_zero_of_order_pos (hy.trans hyu)
  have hz0 := z_ne_zero (κ := κ) hy0
  have hv0 := v_ne_zero (n := n) hy0 hu0
  have hX := X_eq (n := m) hz0 hv0
  have hU := U_eq (n := m) hz0 hv0
  set Z := zRef (z y) (v y u n) m
  refine isAdapted_refChart isUnitIn_one (m * n) ((m + 1) * n) ?_ (zRef_ne_zero hz0 hv0)
  conv_lhs => rw [u_eq (u := u) (n := n) hy0, hX, hU]
  ring

end Steps

end Singularity.Charts.CorankOneLevelOne
