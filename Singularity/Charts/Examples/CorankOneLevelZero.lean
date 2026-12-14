/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Examples.AbhyankarPoint
import Singularity.Charts.Examples.CorankOne
import Singularity.Monomialization.Chart.GaussChart

/-!
# The corank one point at level zero

Steps 2 to 4 of Worked example 20.4.6 of Volume 10 of the handbook, at level `0`; Example 21.2.3 restates them as a solution of Statement C. Let `x = t`, let `y ∈ Ω` have positive order, rational exponents and coefficients in `k`, and be transcendental over `k[x]`, as the corank one point of Example 18.3.9 is, and let `K = k(x, y)`. Let `u` be a Gauss element over `K` of radius `|u|`, with `θ = ord u` irrational and `0 < θ < ord y`, so `|y| < |u| < 1`: the radius of `u` lies at level `0`.

* The charts of both levels are pair charts `(k[X, U, W]_{(X, U, W)}; X, U; W; )` (`pairChart`), with the general facts `isMonomialChart_pairChart`, `isStableAt_pairChart`, `isToricRefinement_refChart` and `isAdapted_refChart`.
* Step 2: the chart `C₀ = (k[x, u, w]_{(x, u, w)}; x, u; w; )`, with `w = y / u`, is a monomial chart of `K(u)` (`isMonomialChart_chart₀`), with monomial denominators over `A[u] = k[x, y, u]` (`hasMonomialDenominators_chart₀`). Its number of coordinates, rational rank and residue transcendence degree are those of the chart of `K(u)` that Proposition 13.2.4 builds from the chart `(k[x, y]_{(x, y)}; x; y; )` of `K` (Example 20.1.10(1)).
* Step 3: the torus flow `θ₁` of `u` over `K`, which fixes `K` and sends `u` to `u (1 + a_l)` and so `w` to `w (1 + a_l)⁻¹`, is stable at `C₀` by Lemma 21.1.7(d) (`isStableAt_chart₀`).
* Step 4: for `n` with `n θ < 1 < (n + 1) θ`, `z = (u^{n + 1} / x, x / u^n)` gives a toric refinement `C` of `C₀` with exponent matrix `(n, n + 1; 1, 1)` of determinant `-1` (`isToricRefinement_chart`). So `C` is a monomial chart of `K(u)` (`isMonomialChart_chart`) with monomial denominators over `k[x, y, u]` (`hasMonomialDenominators_chart`), in which `x` and `u` are adapted monomials when `n ≥ 1` (`isAdapted_x`, `isAdapted_u`) and `θ₁` is stable (`isStableAt_chart`). The integer `m` of the book is the `n` here.
* Steps 3 and 4, the translation: the translation `α` of `K(u)` along `y` that fixes `x` and `u`, rescaled by `v = u`, sends `w` to `w + X`. It maps the ring of `C` into its power series ring, `α_u(z_j) / z_j` lies there for each `j`, and the coefficient of `X` at `w` is `1` (`rescaled_mem_ring_chart`): the translation is integral and visible.

Step 1, which compares the radius of `u` with `r(α) = |x|` of Example 20.1.10(2), and the levels `m ≥ 1` are not in this file.
-/

open HahnSeries

universe u

namespace Singularity.Charts.CorankOneLevelZero

open Monomialization Cardinal
open AbhyankarPoint (x order_x x_ne_zero order_div absVal_algebraMap absVal_le_one_of_mem_adjoin
  residue_mem_range)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

section PairChart

/-! ### Pair charts

The charts of levels `0` and `1` of Worked example 20.4.6 have the shape `(k[X, U, W]_{(X, U, W)}; X, U; W; )`, with two monomial coordinates `X, U` and one non-monomial coordinate `W`: `x, u` and `y / u` at level `0`. The refinements of Steps 4 and 7 replace `X, U` by `U^{n + 1} / X, X / U^n`. -/

variable {W X U : HahnSeries ℝ κ} {n : ℕ}

/-- The generators `(X, U, W)` of the model of a pair chart. -/
noncomputable def pairGens (W X U : HahnSeries ℝ κ) : Fin 3 → HahnSeries ℝ κ :=
  ![X, U, W]

variable (k) in
/-- The chart `(k[W]; X, U; W; )`, which the pair chart refines; it is a step of the construction, not a chart of a field. -/
noncomputable def baseChart (W X U : HahnSeries ℝ κ) : Chart k κ :=
  ⟨Algebra.adjoin k {W}, 2, 1, 0, ![X, U], fun _ => W, Fin.elim0⟩

variable (k) in
/-- The pair chart `(k[X, U, W]_{(X, U, W)}; X, U; W; )`. -/
noncomputable def pairChart (W X U : HahnSeries ℝ κ) : Chart k κ :=
  (baseChart k W X U).refine ![X, U] Fin.elim0

/-- The monomial coordinates `z = (U^{n + 1} / X, X / U^n)` of the refinement of a pair chart. -/
noncomputable def zRef (X U : HahnSeries ℝ κ) (n : ℕ) : Fin 2 → HahnSeries ℝ κ :=
  ![U ^ (n + 1) / X, X / U ^ n]

/-- The exponent matrix of the refinement: `X = z₁^n z₂^{n + 1}` and `U = z₁ z₂`. -/
def expMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  !![n, n + 1; 1, 1]

variable (k) in
/-- The refinement `(k[z, W]_{(z, W)}; z; W; )` of the pair chart by `z = (U^{n + 1} / X, X / U^n)`. -/
noncomputable def refChart (W X U : HahnSeries ℝ κ) (n : ℕ) : Chart k κ :=
  (pairChart k W X U).refine (zRef X U n) Fin.elim0

/-- An element of positive order is nonzero. -/
theorem ne_zero_of_order_pos {f : HahnSeries ℝ κ} (hf : 0 < f.order) : f ≠ 0 := by
  rintro rfl
  rw [HahnSeries.order_zero] at hf
  exact lt_irrefl _ hf

/-- A nonzero rational number and an irrational number are linearly independent over `ℤ`. -/
theorem linearIndependent_rat_irrational {q : ℚ} (hq : q ≠ 0) {θ : ℝ} (hθ : Irrational θ) :
    LinearIndependent ℤ ![(q : ℝ), θ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [zsmul_eq_mul, zsmul_eq_mul] at hst
  have ht : t = 0 := by
    by_contra ht
    refine hθ ⟨-(s * q) / t, ?_⟩
    push_cast
    rw [div_eq_iff (Int.cast_ne_zero.2 ht)]
    linear_combination -hst
  subst ht
  rw [Int.cast_zero, zero_mul, add_zero, mul_eq_zero, Int.cast_eq_zero] at hst
  exact ⟨hst.resolve_right (Rat.cast_ne_zero.2 hq), rfl⟩

/-- The affine model of the pair chart is `k[X, U, W]`. -/
theorem model_pairChart :
    (pairChart k W X U).model = Algebra.adjoin k (Set.range (pairGens W X U)) := by
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset (fun a ha => Algebra.adjoin_mono
    (Set.singleton_subset_iff.2 (show W ∈ Set.range (pairGens W X U) from ⟨2, rfl⟩)) ha) ?_))
    (Algebra.adjoin_le ?_)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Algebra.subset_adjoin ⟨0, rfl⟩
    · exact Algebra.subset_adjoin ⟨1, rfl⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Algebra.subset_adjoin (Or.inr ⟨(0 : Fin 2), rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨(1 : Fin 2), rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.self_mem_adjoin_singleton k _))

/-- `X = z₁^n z₂^{n + 1}`. -/
theorem X_eq (hX0 : X ≠ 0) (hU0 : U ≠ 0) : X = zRef X U n 0 ^ n * zRef X U n 1 ^ (n + 1) := by
  change X = (U ^ (n + 1) / X) ^ n * (X / U ^ n) ^ (n + 1)
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm,
    eq_div_iff (mul_ne_zero (pow_ne_zero _ hX0) (pow_ne_zero _ hU0))]
  ring

/-- `U = z₁ z₂`. -/
theorem U_eq (hX0 : X ≠ 0) (hU0 : U ≠ 0) : U = zRef X U n 0 * zRef X U n 1 := by
  change U = U ^ (n + 1) / X * (X / U ^ n)
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hX0 (pow_ne_zero _ hU0))]
  ring

/-- The coordinates `z` are nonzero. -/
theorem zRef_ne_zero (hX0 : X ≠ 0) (hU0 : U ≠ 0) : ∀ j, zRef X U n j ≠ 0 := by
  intro j
  fin_cases j
  · exact div_ne_zero (pow_ne_zero _ hU0) hX0
  · exact div_ne_zero hX0 (pow_ne_zero _ hU0)

/-- `|z_j| < 1` when `n ord U < ord X < (n + 1) ord U`: the orders of `z` are `(n + 1) ord U - ord X` and `ord X - n ord U`. -/
theorem absVal_zRef_lt_one (hX0 : X ≠ 0) (hU0 : U ≠ 0) (hlo : (n : ℝ) * U.order < X.order)
    (hhi : X.order < (n + 1 : ℝ) * U.order) : ∀ j, absVal (zRef X U n j) < 1 := by
  intro j
  fin_cases j <;> refine absVal_lt_one_of_order_pos ?_
  · change 0 < (U ^ (n + 1) / X).order
    rw [order_div (pow_ne_zero _ hU0) hX0, HahnSeries.order_pow, nsmul_eq_mul]
    push_cast
    linarith
  · change 0 < (X / U ^ n).order
    rw [order_div hX0 (pow_ne_zero _ hU0), HahnSeries.order_pow, nsmul_eq_mul]
    linarith

/-- `det (n, n + 1; 1, 1) = -1`. -/
theorem det_expMatrix : ((expMatrix n).map (Nat.cast : ℕ → ℤ)).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [expMatrix]

/-- A pair chart is a monomial chart of `L` when `X, U, W` lie in `L` with absolute values less than `1`, the orders of `X` and `U` are independent over `ℤ`, and the model of a monomial chart `D` of `L` with two monomial coordinates, one non-monomial coordinate and no residue coordinate lies in `k[X, U, W]`. The chart `D` gives the transcendence degree, the rational rank and the residue transcendence degree of `L`, and shows that `L` is the fraction field of `k[X, U, W]`. -/
theorem isMonomialChart_pairChart {L : IntermediateField k (HahnSeries ℝ κ)} {D : Chart k κ}
    (hD : IsMonomialChart L D) (hDr : D.r = 2) (hDc : D.c = 1) (hDs : D.s = 0)
    (hle : D.model ≤ Algebra.adjoin k (Set.range (pairGens W X U)))
    (hL : ∀ i, pairGens W X U i ∈ L) (h1 : ∀ i, absVal (pairGens W X U i) < 1)
    (hX0 : X ≠ 0) (hU0 : U ≠ 0) (hord : LinearIndependent ℤ ![X.order, U.order]) :
    IsMonomialChart L (pairChart k W X U) := by
  classical
  set B := baseChart k W X U
  have hA1 : ∀ a ∈ Algebra.adjoin k (Set.range (pairGens W X U)), absVal a ≤ 1 := fun a ha =>
    absVal_le_one_of_mem_adjoin (fun i => (h1 i).le) ha
  have hgensL : Set.range (pairGens W X U) ⊆ (L.toSubalgebra : Set (HahnSeries ℝ κ)) := by
    rintro _ ⟨i, rfl⟩
    exact hL i
  have hmodel : IsAffineModelIn L (pairChart k W X U).model := by
    rw [model_pairChart]
    refine ⟨⟨Finset.univ.image (pairGens W X U), by rw [Finset.coe_image, Finset.coe_univ,
      Set.image_univ]⟩, fun a ha => Algebra.adjoin_le hgensL ha, fun f hf => ?_, hA1⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hD.model.2.2.1 f hf
    exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩
  have hW1 : absVal W < 1 := h1 2
  -- The model `k[W]` of the base chart: every element is `c + g` with `c ∈ k` and `g ∈ (W)`.
  have hB1 : ∀ a ∈ B.model, absVal a ≤ 1 := fun a ha =>
    hA1 a (Algebra.adjoin_mono
      (Set.singleton_subset_iff.2 (show W ∈ Set.range (pairGens W X U) from ⟨2, rfl⟩)) ha)
  have hBz : ∀ i, absVal (B.z i) < 1 := by
    intro i
    fin_cases i
    · exact h1 0
    · exact h1 1
  have hsub : ∀ a ∈ B.model, ∃ c : k, IsInCoordIdeal B (a - algebraMap k (HahnSeries ℝ κ) c) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff.1 ha]
      exact ⟨0, by rw [map_zero, sub_zero]; exact isInCoordIdeal_y (C := B) (0 : Fin 1)⟩
    | algebraMap c => exact ⟨c, by rw [sub_self]; exact isInCoordIdeal_zero⟩
    | add a b _ _ iha ihb =>
      obtain ⟨c, hc⟩ := iha
      obtain ⟨c', hc'⟩ := ihb
      refine ⟨c + c', ?_⟩
      rw [map_add, show a + b - (algebraMap k _ c + algebraMap k _ c') =
        (a - algebraMap k _ c) + (b - algebraMap k _ c') by ring]
      exact hc.add hc'
    | mul a b _ hb iha ihb =>
      obtain ⟨c, hc⟩ := iha
      obtain ⟨c', hc'⟩ := ihb
      refine ⟨c * c', ?_⟩
      rw [map_mul, show a * b - algebraMap k _ c * algebraMap k _ c' =
        b * (a - algebraMap k _ c) + algebraMap k _ c * (b - algebraMap k _ c') by ring]
      exact (hc.mul_left (mem_localRing_of_mem hb)).add
        (hc'.mul_left (mem_localRing_of_mem (B.model.algebraMap_mem c)))
  have hord' : LinearIndependent ℤ fun j => (![X, U] j).order := by
    convert hord using 1
    ext j
    fin_cases j <;> rfl
  refine isMonomialChart_refine_of (C := B) hmodel
    (fun _ => mem_localRing_of_mem (Algebra.self_mem_adjoin_singleton k _)) (fun _ => hW1)
    (fun a ha ha1 => ?_) (by have h := hD.card_eq_trdeg; rw [hDr, hDc, hDs] at h; exact h)
    (by have h := hD.r_eq; rw [hDr] at h; exact h) (by have h := hD.s_eq; rw [hDs] at h; exact h)
    hBz (fun i => by fin_cases i; exacts [hX0, hU0])
    (fun i => isInCoordIdeal_z (C := pairChart k W X U) i) hord' (fun l => l.elim0)
    (algebraicIndependent_empty_type (ι := Fin 0)) (fun f hf => ?_)
  · obtain ⟨c, hc⟩ := hsub a ha
    have hc1 := hc.absVal_lt_one hB1 hBz fun _ => hW1
    have hc0 : c = 0 := by
      by_contra hc0
      have h := absVal.map_add_eq_of_lt_left (hc1.trans_eq (absVal_algebraMap hc0).symm)
      rw [add_sub_cancel, absVal_algebraMap hc0] at h
      exact lt_irrefl _ (h ▸ ha1)
    rwa [hc0, map_zero, sub_zero] at hc
  · obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
    have ha' : a ∈ Algebra.adjoin k (Set.range (pairGens W X U)) := by
      rw [← model_pairChart]; exact ha
    have hs' : s ∈ Algebra.adjoin k (Set.range (pairGens W X U)) := by
      rw [← model_pairChart]; exact hs
    set F' := IntermediateField.adjoin k
      (Set.range fun l : Fin 0 => residue (Fin.elim0 l : HahnSeries ℝ κ))
    have hF : ∀ b ∈ Algebra.adjoin k (Set.range (pairGens W X U)), residue b ∈ F' := fun b hb => by
      obtain ⟨c, hc⟩ := residue_mem_range h1 hb
      rw [← hc]
      exact F'.algebraMap_mem c
    have hmem : residue (a / s) ∈ F' := by
      rw [residue_div (hA1 a ha') hs1]
      exact F'.div_mem (hF a ha') (hF s hs')
    exact isSeparable_algebraMap (⟨residue (a / s), hmem⟩ : F')

/-- An isometric automorphism `g` of `Ω` that fixes `k` and the tuple `a`, fixes `X`, multiplies `U` by `1 + a_l` and `W` by `(1 + a_l)⁻¹`, with `|1 + a_l| = 1`, is stable at the pair chart, by Lemma 21.1.7(d). -/
theorem isStableAt_pairChart {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ l, g (a l) = a l) {l : Fin N} (ha1 : absVal (1 + a l) = 1) (hX0 : X ≠ 0)
    (hU0 : U ≠ 0) (hgX : g X = X) (hgU : g U = U * (1 + a l)) (hgW : g W = W * (1 + a l)⁻¹) :
    IsStableAt (pairChart k W X U) a g := by
  have hεH : 1 + a l ∈ chartHensel (pairChart k W X U) a :=
    add_mem (one_mem _) (le_hensClosure _ (Subring.subset_closure (Or.inr ⟨l, rfl⟩)))
  have hgε : g (1 + a l) = 1 + a l := by rw [map_add, map_one, ha l]
  refine isStableAt_of_model_eq_adjoin model_pairChart hg hk ha ?_ fun j => ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, one_mem _, map_one _, map_one g, by rw [mul_one]; exact hgX⟩
    · exact ⟨1 + a l, hεH, ha1, hgε, hgU⟩
    · exact ⟨(1 + a l)⁻¹, (isHenselClosed_hensClosure _).1 _ hεH ha1,
        by rw [map_inv₀, ha1, inv_one], by rw [map_inv₀, hgε], hgW⟩
  · fin_cases j
    · change g X / X ∈ _
      rw [hgX, div_self hX0]
      exact one_mem _
    · change g U / U ∈ _
      rw [hgU, mul_div_cancel_left₀ _ hU0]
      exact hεH

/-- The refinement of a pair chart by `z = (U^{n + 1} / X, X / U^n)`, for `n ord U < ord X < (n + 1) ord U`, is a toric refinement with exponent matrix `(n, n + 1; 1, 1)`: `|z_j| < 1`, the determinant is `-1`, and `X = z₁^n z₂^{n + 1}`, `U = z₁ z₂`. -/
theorem isToricRefinement_refChart {L : IntermediateField k (HahnSeries ℝ κ)}
    (hC : IsMonomialChart L (pairChart k W X U)) (hXL : X ∈ L) (hUL : U ∈ L) (hX0 : X ≠ 0)
    (hU0 : U ≠ 0) (hlo : (n : ℝ) * U.order < X.order) (hhi : X.order < (n + 1 : ℝ) * U.order) :
    IsToricRefinement L (pairChart k W X U) (zRef X U n) Fin.elim0 (expMatrix n) := by
  refine
    { mem := fun j => ?_
      absVal_lt_one := absVal_zRef_lt_one hX0 hU0 hlo hhi
      isUnit_det := (show IsUnit ((expMatrix n).map (Nat.cast : ℕ → ℤ)).det by
        rw [det_expMatrix]; exact isUnit_one.neg)
      z_eq := fun i => ?_
      w_mem := fun l => l.elim0
      residue_algebraicIndependent := algebraicIndependent_empty_type (ι := Fin 0)
      residue_isSeparable := fun f hf => ?_ }
  · fin_cases j
    · exact L.div_mem (pow_mem hUL _) hXL
    · exact L.div_mem hXL (pow_mem hUL _)
  · revert i
    change ∀ i : Fin 2, ![X, U] i = ∏ j : Fin 2, zRef X U n j ^ expMatrix n i j
    intro i
    rw [Fin.prod_univ_two]
    fin_cases i
    · simpa [expMatrix] using X_eq (n := n) hX0 hU0
    · simpa [expMatrix] using U_eq (n := n) hX0 hU0
  · obtain ⟨f₀, hf₀, hres⟩ := exists_residue_eq_refine hC.model.2.2.2
      (absVal_zRef_lt_one hX0 hU0 hlo hhi) hC.absVal_y_lt_one hf
    rw [hres]
    exact hC.residue_isSeparable f₀ hf₀

/-- An element `e z₁^{a + 1} z₂^{b + 1}` of `Ω`, with `e` a unit of the ring of the refinement of a pair chart, is an adapted monomial of the refinement: all its exponents are at least `1`. -/
theorem isAdapted_refChart {e f : HahnSeries ℝ κ} (he : IsUnitIn (refChart k W X U n).ring e)
    (a b : ℕ) (hf : f = e * zRef X U n 0 ^ (a + 1) * zRef X U n 1 ^ (b + 1))
    (hz0 : ∀ j, zRef X U n j ≠ 0) : IsAdapted (refChart k W X U n) f := by
  have hzR : ∀ j, zRef X U n j ∈ (refChart k W X U n).ring := fun j =>
    mem_localRing_of_mem (z_mem_refine_model (C := pairChart k W X U) (w' := Fin.elim0) j)
  refine ⟨⟨e, he, ![((a + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ)], ?_⟩, fun _ => ?_, fun _ => ?_⟩
  · change f = e * ∏ i : Fin 2, zRef X U n i ^ (![((a + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ)] i)
    rw [Fin.prod_univ_two, hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast]
    ring
  · rw [hf]
    exact mul_mem (mul_mem he.1 (pow_mem (hzR 0) _)) (pow_mem (hzR 1) _)
  · change f / ∏ i : Fin 2, zRef X U n i ∈ (refChart k W X U n).ring
    rw [Fin.prod_univ_two, hf, show e * zRef X U n 0 ^ (a + 1) * zRef X U n 1 ^ (b + 1) /
      (zRef X U n 0 * zRef X U n 1) = e * zRef X U n 0 ^ a * zRef X U n 1 ^ b by
      field_simp [hz0 0, hz0 1]
      ring]
    exact mul_mem (mul_mem he.1 (pow_mem (hzR 0) _)) (pow_mem (hzR 1) _)

end PairChart

section Charts

/-- The non-monomial coordinate `w = y / u` of the chart `C₀`. -/
noncomputable def w (y u : HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  y / u

variable (k) in
/-- The chart `C₀ = (k[x, u, w]_{(x, u, w)}; x, u; w; )` of level `0`, with `w = y / u`: the pair chart of `(w, x, u)`. -/
noncomputable abbrev chart₀ (y u : HahnSeries ℝ κ) : Chart k κ :=
  pairChart k (w y u) (x κ) u

variable (k) in
/-- The chart `C = (k[z, w]_{(z, w)}; z; w; )`, the refinement of `C₀` by `z = (u^{n + 1} / x, x / u^n)`. -/
noncomputable abbrev chart (y u : HahnSeries ℝ κ) (n : ℕ) : Chart k κ :=
  refChart k (w y u) (x κ) u n

variable {y u : HahnSeries ℝ κ}

/-- `ord w = ord y - ord u`. -/
theorem order_w (hu : 0 < u.order) (hy : 0 < y.order) : (w y u).order = y.order - u.order :=
  order_div (ne_zero_of_order_pos hy) (ne_zero_of_order_pos hu)

end Charts

section GaussChart

variable {y u : HahnSeries ℝ κ}

/-- The model `k[x, y, u]` of the chart of `K(u)` that Proposition 13.2.4 builds from the chart `(k[x, y]_{(x, y)}; x; y; )` of `K` lies in every subalgebra containing `x`, `y` and `u`. -/
theorem model_gaussChart_le {S : Subalgebra k (HahnSeries ℝ κ)} (hx : x κ ∈ S) (hy : y ∈ S)
    (hu : u ∈ S) : (gaussChart (CorankOnePoint.chart k y) u).model ≤ S := by
  refine Algebra.adjoin_le (Set.union_subset (Algebra.adjoin_le (Set.insert_subset_iff.2
    ⟨hx, Set.singleton_subset_iff.2 hy⟩)) ?_)
  rintro _ ⟨j, rfl⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [snocChart_z_last]
    exact hu
  · rw [snocChart_z_castSucc]
    exact hx

/-- Proposition 13.2.4 for `K = k(x, y)`: let `y ∈ Ω` have positive order, rational exponents and coefficients in `k`, and be transcendental over `k[x]`, and let `u` be a Gauss element over `K` of radius `|u|`, with `ord u` positive and irrational. Then the chart of `K(u)` built from the chart `(k[x, y]_{(x, y)}; x; y; )` of `K` and `u` is a monomial chart of `K(u)`. No power `u^m`, `m ≠ 0`, has the absolute value of an element of `K`, since the values of `K` lie in `e^ℚ`. -/
theorem isMonomialChart_gaussChart_chart (hyS : y ∈ CorankOnePoint.ratSeries k κ)
    (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x κ)) y)
    (hG : IsGaussTuple (IntermediateField.adjoin k {x κ, y}) (fun _ : Unit => u) fun _ => absVal u)
    (hy : 0 < y.order) (hu : 0 < u.order) (hθ : Irrational u.order) :
    IsMonomialChart (adjoinOne (IntermediateField.adjoin k {x κ, y}) u)
      (gaussChart (CorankOnePoint.chart k y) u) := by
  have hu0 := ne_zero_of_order_pos hu
  have hAS : ∀ a ∈ Algebra.adjoin k {x κ, y}, a ∈ CorankOnePoint.ratSeries k κ := fun a ha =>
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨CorankOnePoint.x_mem_ratSeries,
      Set.singleton_subset_iff.2 hyS⟩) ha
  refine isMonomialChart_gaussChart
    (CorankOnePoint.isMonomialChart_chart hyS hy CorankOnePoint.transcendental_x hxy) hG hu0
    (absVal_lt_one_of_order_pos hu) fun g hg m hgm => ?_
  have hgm0 : g * u ^ m ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hgm
    exact zero_ne_one hgm
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hgm0
  have h0 := order_eq_zero_of_absVal_eq_one hgm
  rw [HahnSeries.order_mul hg0 (zpow_ne_zero m hu0), order_zpow hu0, zsmul_eq_mul] at h0
  obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_div_of_mem_adjoin hg
  obtain ⟨q, hq⟩ := CorankOnePoint.order_div_mem_range (hAS a ha) (hAS b hb) hg0
  by_contra hm
  refine hθ ⟨-q / m, ?_⟩
  push_cast
  rw [div_eq_iff (Int.cast_ne_zero.2 hm), hq]
  linarith

end GaussChart

section Steps

variable {y u : HahnSeries ℝ κ}
  (hyS : y ∈ CorankOnePoint.ratSeries k κ)
  (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x κ)) y)
  (hG : IsGaussTuple (IntermediateField.adjoin k {x κ, y}) (fun _ : Unit => u) fun _ => absVal u)
  (hu : 0 < u.order) (hyu : u.order < y.order) (hθ : Irrational u.order)

include hyS hxy hG hu hyu hθ

/-- **Worked example 20.4.6**, level `0`, the chart of level `0`: `C₀ = (k[x, u, w]_{(x, u, w)}; x, u; w; )`, with `w = y / u`, is a monomial chart of `K(u)`. It has the coordinates of the chart of `K(u)` that Proposition 13.2.4 builds from the chart `(k[x, y]_{(x, y)}; x; y; )` of `K`, with the non-monomial coordinate `y` replaced by `w`. -/
theorem isMonomialChart_chart₀ :
    IsMonomialChart (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) (chart₀ k y u) := by
  set F := IntermediateField.adjoin k {x κ, y}
  set G := Algebra.adjoin k (Set.range (pairGens (w y u) (x κ) u))
  have hy : 0 < y.order := hu.trans hyu
  have hu0 := ne_zero_of_order_pos hu
  have hxF : x κ ∈ F := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hyF : y ∈ F := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hxG : x κ ∈ G := Algebra.subset_adjoin ⟨0, rfl⟩
  have huG : u ∈ G := Algebra.subset_adjoin ⟨1, rfl⟩
  have hyG : y ∈ G := by
    have h := mul_mem huG (Algebra.subset_adjoin ⟨2, rfl⟩ : w y u ∈ G)
    rwa [w, mul_div_cancel₀ _ hu0] at h
  have hGc := isMonomialChart_gaussChart_chart hyS hxy hG hy hu hθ
  refine isMonomialChart_pairChart hGc rfl rfl rfl ?_ (fun i => ?_) (fun i => ?_) x_ne_zero hu0 ?_
  · exact model_gaussChart_le hxG hyG huG
  · fin_cases i
    · exact le_adjoinOne F u hxF
    · exact mem_adjoinOne_self
    · exact div_mem (le_adjoinOne F u hyF) mem_adjoinOne_self
  · fin_cases i
    · exact CorankOnePoint.absVal_x_lt_one
    · exact absVal_lt_one_of_order_pos hu
    · refine absVal_lt_one_of_order_pos ?_
      change 0 < (w y u).order
      rw [order_w hu hy]
      linarith
  · rw [order_x]
    simpa using linearIndependent_rat_irrational (q := 1) one_ne_zero hθ

/-- **Worked example 20.4.6**, level `0`, monomial denominators: `C₀` has monomial denominators over `A[u] = k[x, y, u]`, since `u` is a monomial of `C₀` and `w u = y`. -/
theorem hasMonomialDenominators_chart₀ :
    HasMonomialDenominators (chart₀ k y u) (Algebra.adjoin k {x κ, y, u}) := by
  have hu0 := ne_zero_of_order_pos hu
  have hC := isMonomialChart_chart₀ hyS hxy hG hu hyu hθ
  set A := Algebra.adjoin k {x κ, y, u}
  have hxA : x κ ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hyA : y ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have huA : u ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hR : ∀ i, pairGens (w y u) (x κ) u i ∈ (chart₀ k y u).ring := fun i =>
    mem_localRing_of_mem (by rw [model_pairChart]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  refine hasMonomialDenominators_of_adjoin hC.z_ne_zero hC.model.2.2.2 model_pairChart
    (Algebra.adjoin_le ?_) ?_
  · refine Set.insert_subset_iff.2 ⟨hR 0, Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (hR 1)⟩⟩
    have h := mul_mem (hR 1) (hR 2)
    rwa [show pairGens (w y u) (x κ) u 1 * pairGens (w y u) (x κ) u 2 = y from mul_div_cancel₀ _ hu0] at h
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact HasMonomialMultiple.of_mem hxA
    · exact HasMonomialMultiple.of_mem huA
    · refine ⟨u, huA, isMonomial_z (C := chart₀ k y u) (1 : Fin 2), ?_⟩
      change y / u * u ∈ A
      rw [div_mul_cancel₀ _ hu0]
      exact hyA

omit hyS hxy hG hyu hθ in
/-- **Worked example 20.4.6**, level `0`, the torus flow: let `g` be an isometric automorphism of `Ω` that fixes `k` and the tuple `a`, with `|1 + a_l| = 1` for all `l`, and that is a torus flow of `u` over `K`: it fixes `K` and sends `u` to `u (1 + a_l)` for some `l`. Then `g` is stable at `C₀`, by Lemma 21.1.7(d): it fixes `x`, multiplies `u` by `1 + a_l` and `w` by `(1 + a_l)⁻¹`. -/
theorem isStableAt_chart₀ {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ l, g (a l) = a l) (ha1 : ∀ l, absVal (1 + a l) = 1)
    (hT : IsTorusFlow (IntermediateField.adjoin k {x κ, y}) ![u] 0 a g) :
    IsStableAt (chart₀ k y u) a g := by
  have hu0 := ne_zero_of_order_pos hu
  obtain ⟨hF, ⟨l, hl⟩, -⟩ := hT
  have hgu : g u = u * (1 + a l) := hl
  have hgx : g (x κ) = x κ := hF _ (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hgy : g y = y :=
    hF _ (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
  refine isStableAt_pairChart hg hk ha (ha1 l) x_ne_zero hu0 hgx hgu ?_
  rw [w, map_div₀, hgy, hgu, div_mul_eq_div_div, div_eq_mul_inv (y / u)]

variable {n : ℕ} (h1 : 1 < (n + 1 : ℝ) * u.order) (h2 : (n : ℝ) * u.order < 1)

include h1 h2

/-- **Worked example 20.4.6**, level `0`, the toric refinement (Step 4 of Worked example 20.4.6 at level `0`): for `n` with `n θ < 1 < (n + 1) θ`, `z = (u^{n + 1} / x, x / u^n)` gives a toric refinement of `C₀` with exponent matrix `(n, n + 1; 1, 1)`: `|z_j| < 1`, the determinant is `-1`, and `x = z₁^n z₂^{n + 1}`, `u = z₁ z₂`. -/
theorem isToricRefinement_chart :
    IsToricRefinement (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) (chart₀ k y u)
      (zRef (x κ) u n) Fin.elim0 (expMatrix n) :=
  isToricRefinement_refChart (isMonomialChart_chart₀ hyS hxy hG hu hyu hθ)
    (le_adjoinOne _ u (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))
    mem_adjoinOne_self x_ne_zero (ne_zero_of_order_pos hu) (by rwa [order_x])
    (by rwa [order_x])

/-- **Worked example 20.4.6**, level `0`, the chart: `C` is a monomial chart of `K(u)`. -/
theorem isMonomialChart_chart :
    IsMonomialChart (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) (chart k y u n) :=
  (isToricRefinement_chart hyS hxy hG hu hyu hθ h1 h2).isMonomialChart
    (isMonomialChart_chart₀ hyS hxy hG hu hyu hθ)

/-- **Worked example 20.4.6**, level `0`, monomial denominators: `C` has monomial denominators over `A[u] = k[x, y, u]`, by Lemma 20.3.3(a). -/
theorem hasMonomialDenominators_chart :
    HasMonomialDenominators (chart k y u n) (Algebra.adjoin k {x κ, y, u}) :=
  (isToricRefinement_chart hyS hxy hG hu hyu hθ h1 h2).hasMonomialDenominators_of
    (isMonomialChart_chart₀ hyS hxy hG hu hyu hθ)
    (A := (Algebra.adjoin k {x κ, y, u}).toSubring)
    (hasMonomialDenominators_chart₀ hyS hxy hG hu hyu hθ)

omit hyS hxy hG hyu hθ in
/-- **Worked example 20.4.6**, level `0`, the element of `Ψ`: for `n ≥ 1`, `x = z₁^n z₂^{n + 1}` is an adapted monomial of `C`, with `x / (z₁ z₂) = z₁^{n - 1} z₂^n`. -/
theorem isAdapted_x (hn : 0 < n) : IsAdapted (chart k y u n) (x κ) := by
  have hu0 := ne_zero_of_order_pos hu
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isAdapted_refChart isUnitIn_one m (m + 1) (by rw [one_mul]; exact X_eq x_ne_zero hu0)
    (zRef_ne_zero x_ne_zero hu0)

omit hyS hxy hG hyu hθ h1 h2 in
/-- **Worked example 20.4.6**, level `0`, the new variable: `u = z₁ z₂` is an adapted monomial of `C`. -/
theorem isAdapted_u : IsAdapted (chart k y u n) u := by
  have hu0 := ne_zero_of_order_pos hu
  exact isAdapted_refChart isUnitIn_one 0 0
    (by rw [one_mul, zero_add, pow_one, pow_one]; exact U_eq x_ne_zero hu0)
    (zRef_ne_zero x_ne_zero hu0)

/-- **Worked example 20.4.6**, level `0`, the torus flow on `C`: a torus flow `θ₁` of `u` over `K` as in `isStableAt_chart₀` is stable at `C`, since `C` is a toric refinement of `C₀`. -/
theorem isStableAt_chart {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ l, g (a l) = a l) (ha1 : ∀ l, absVal (1 + a l) = 1)
    (hT : IsTorusFlow (IntermediateField.adjoin k {x κ, y}) ![u] 0 a g) :
    IsStableAt (chart k y u n) a g :=
  (isStableAt_chart₀ hu hg hk ha ha1 hT).toricRefinement
    (isToricRefinement_chart hyS hxy hG hu hyu hθ h1 h2)
    (isMonomialChart_chart₀ hyS hxy hG hu hyu hθ).z_ne_zero hg

/-- **Worked example 20.4.6**, level `0`, the rescaled translation. Let `α` be the translation of `K(u)` along the non-monomial coordinate `y` of the chart of `K(u)` given by Proposition 13.2.4, so `α(x) = x`, `α(u) = u` and `α(y) = y + X`. Rescaled by `v = u`, it sends `w` to `w + X`. So it maps the ring of `C` into its power series ring and `α_u(z_j) / z_j` lies there for every `j`, which is clause (3b) of Statement C at `C`, and the coefficient `u · coeff_1 α(w)` of `X` at `w` is `1`, which is clause (3c). -/
theorem rescaled_mem_ring_chart
    {α : adjoinOne (IntermediateField.adjoin k {x κ, y}) u →ₐ[k]
      PowerSeries (adjoinOne (IntermediateField.adjoin k {x κ, y}) u)}
    (h : IsCoordinateTranslation _ (gaussChart (CorankOnePoint.chart k y) u)
      (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    (∀ f ∈ (chart k y u n).ring, ∀ e,
      u ^ e * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α e f ∈
        (chart k y u n).ring) ∧
    (∀ j e, u ^ e * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α e (zRef (x κ) u n j) /
      zRef (x κ) u n j ∈ (chart k y u n).ring) ∧
    u * seriesCoeff (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) α 1 (w y u) = 1 := by
  let L := adjoinOne (IntermediateField.adjoin k {x κ, y}) u
  set C₀ := chart₀ k y u
  have hu0 := ne_zero_of_order_pos hu
  have hxL : x κ ∈ L :=
    le_adjoinOne _ u (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hyL : y ∈ L :=
    le_adjoinOne _ u (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
  have huL : u ∈ L := mem_adjoinOne_self
  have hwL : w y u ∈ L := div_mem hyL huL
  have hR : ∀ i, pairGens (w y u) (x κ) u i ∈ C₀.ring := fun i =>
    mem_localRing_of_mem (by rw [model_pairChart]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hα0 : ∀ f, PowerSeries.constantCoeff (α.toRingHom f) = f := h.constantCoeff_eq
  have hk : ∀ c : k, α.toRingHom (algebraMap k L c) = PowerSeries.C (algebraMap k L c) :=
    fun c => by
      change α (algebraMap k L c) = _
      rw [α.commutes, PowerSeries.algebraMap_apply]
  have hL : (C₀.model : Set (HahnSeries ℝ κ)) ⊆ L := fun a ha => by
    rw [model_pairChart] at ha
    refine Algebra.adjoin_le (S := L.toSubalgebra) ?_ ha
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hxL, huL, hwL]
  -- The coefficients of `α` at the coordinates `x`, `u` and `y`.
  have hαx : α (ofAmbient L (x κ)) = PowerSeries.C (ofAmbient L (x κ)) :=
    h.map_other (Sum.inl (Fin.castSucc (0 : Fin 1))) Sum.inl_ne_inr
  have hαu : α (ofAmbient L u) = PowerSeries.C (ofAmbient L u) :=
    h.map_other (Sum.inl (Fin.last 1)) Sum.inl_ne_inr
  have hαy : α (ofAmbient L y) = PowerSeries.C (ofAmbient L y) + PowerSeries.C 1 * PowerSeries.X := by
    have h' := h.map_self
    rwa [show ofAmbient L ((gaussChart (CorankOnePoint.chart k y) u).normalizer
      (Sum.inr (Sum.inl (0 : Fin 1)))) = 1 from ofAmbient_of_mem (one_mem L)] at h'
  have hconst : ∀ {f}, f ∈ L → α (ofAmbient L f) = PowerSeries.C (ofAmbient L f) →
      ∀ e, seriesCoeff L α e f = if e = 0 then f else 0 := fun hf hαf e => by
    rw [seriesCoeff, hαf, PowerSeries.coeff_C, ofAmbient_of_mem hf]
    split_ifs <;> rfl
  have hwe : ∀ e, seriesCoeff L α e (w y u) * u =
      (if e = 0 then y else 0) + if e = 1 then 1 else 0 := fun e => by
    have hmul : ofAmbient L (w y u) * ofAmbient L u = ofAmbient L y := by
      rw [ofAmbient_of_mem hwL, ofAmbient_of_mem huL, ofAmbient_of_mem hyL]
      exact Subtype.ext (div_mul_cancel₀ y hu0)
    have h' : PowerSeries.coeff e (α (ofAmbient L (w y u))) * ofAmbient L u =
        PowerSeries.coeff e (α (ofAmbient L y)) := by
      rw [← PowerSeries.coeff_mul_C, ← hαu, ← map_mul, hmul]
    rw [hαy, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ofAmbient_of_mem huL, ofAmbient_of_mem hyL] at h'
    have h'' := congrArg Subtype.val h'
    rw [seriesCoeff]
    split_ifs at h'' ⊢ <;> simpa using h''
  have hw0 : seriesCoeff L α 0 (w y u) = w y u := by
    have h0 := hwe 0
    rw [ite_eq_left rfl, ite_eq_right zero_ne_one, add_zero] at h0
    exact (eq_div_iff hu0).2 h0
  have hw1 : u * seriesCoeff L α 1 (w y u) = 1 := by
    have h0 := hwe 1
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl, zero_add] at h0
    rw [mul_comm, h0]
  have hw2 : ∀ e, seriesCoeff L α (e + 2) (w y u) = 0 := fun e => by
    have h0 := hwe (e + 2)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right hu0
  have hgen : ∀ s ∈ Set.range (pairGens (w y u) (x κ) u), ∀ e, u ^ e * seriesCoeff L α e s ∈ C₀.ring := by
    rintro _ ⟨i, rfl⟩ e
    fin_cases i
    · change u ^ e * seriesCoeff L α e (x κ) ∈ C₀.ring
      rw [hconst hxL hαx e]
      split_ifs
      · exact mul_mem (pow_mem (hR 1) e) (hR 0)
      · rw [mul_zero]
        exact zero_mem _
    · change u ^ e * seriesCoeff L α e u ∈ C₀.ring
      rw [hconst huL hαu e]
      split_ifs
      · exact mul_mem (pow_mem (hR 1) e) (hR 1)
      · rw [mul_zero]
        exact zero_mem _
    · change u ^ e * seriesCoeff L α e (w y u) ∈ C₀.ring
      rcases e with _ | _ | e
      · rw [pow_zero, one_mul, hw0]
        exact hR 2
      · rw [pow_one, hw1]
        exact one_mem _
      · rw [hw2, mul_zero]
        exact zero_mem _
  have hRC₀ : ∀ f ∈ C₀.ring, ∀ e, u ^ e * seriesCoeff L α e f ∈ C₀.ring := fun f hf e =>
    rescaled_mem_ring (α := α.toRingHom) (v := ⟨u, huL⟩) hα0 hk hL model_pairChart.symm hgen hf e
  have hRz : ∀ i e, u ^ e * seriesCoeff L α e (C₀.z i) / C₀.z i ∈ C₀.ring := fun i e => by
    fin_cases i
    · change u ^ e * seriesCoeff L α e (x κ) / x κ ∈ C₀.ring
      rw [hconst hxL hαx e]
      split_ifs with he
      · rw [he, pow_zero, one_mul, div_self x_ne_zero]
        exact one_mem _
      · rw [mul_zero, zero_div]
        exact zero_mem _
    · change u ^ e * seriesCoeff L α e u / u ∈ C₀.ring
      rw [hconst huL hαu e]
      split_ifs with he
      · rw [he, pow_zero, one_mul, div_self hu0]
        exact one_mem _
      · rw [mul_zero, zero_div]
        exact zero_mem _
  obtain ⟨hA, hB⟩ := (isToricRefinement_chart hyS hxy hG hu hyu hθ h1 h2).rescaled_mem_ring
    (α := α.toRingHom) (v := ⟨u, huL⟩) hα0 hk hL
    (isMonomialChart_chart₀ hyS hxy hG hu hyu hθ).z_ne_zero hRC₀ hRz
  exact ⟨hA, hB, hw1⟩

end Steps

end Singularity.Charts.CorankOneLevelZero
