/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Gauss
import Singularity.Monomialization.Abhyankar.Henselization
import Singularity.Valuation.RankTwoLexExamples

/-!
# Example 13.4.7, steps (2) to (4): the Hensel root `θ`

This file proves steps (2), (3) and (4) of Example 13.4.7 of Volume 10 of the handbook, inside
`Ω = κ((t^ℝ))` with its absolute value `|f| = e^{-ord f}`, as in Chapter 13.

Let `ζ ∈ κ` be transcendental over `k`, and let `x = t` (`SquareRootExample.ex`) and `z = ζ`
(`SquareRootExample.ez`), a constant series. Then `|x| = e^{-1}`, `|z| = 1` with residue `ζ`,
and `K = k(x, z)` (`SquareRootExample.fieldK`) is the field of the example: `x` and `z` are
algebraically independent over `k` (`SquareRootExample.algebraicIndependent_ex_ez`), and the
absolute value of `Ω` on `K` is the order in `x`. Let `w = z^2 - x` and assume `2 ≠ 0` in `k`.

* Step (2). There is `θ ∈ K^h` with `θ^2 = w` and `|θ - z| < 1`, so the residue of `θ` is `z̄`
  (`SquareRootExample.exists_henselRoot`). It is the Hensel root of `X^2 - w` near `z`: the
  value at `z` is `x`, of absolute value `e^{-1} < 1`, and the derivative is `2z`, of absolute
  value `1`. Such a `θ` does not lie in `K` (`SquareRootExample.not_mem_fieldK`), since
  `z^2 - x` is not a square in `k(x, z)` (`RankTwo.not_exists_sq_eq_y_sq_sub_x`).
* Step (3). The field `κ_0 = k(θ)` is trivially valued
  (`SquareRootExample.absVal_eq_one_of_mem_adjoin_theta`), because the residue `ζ` of `θ` is
  transcendental over `k`. The Gauss formula holds on `K_0 = k(θ, x)`: for a non-zero
  `P = ∑ c_i X^i` with `c_i ∈ k(θ)`, `|P(x)| = |x|^i₀ = e^{-i₀}` with `i₀ = min {i : c_i ≠ 0}`
  (`SquareRootExample.absVal_aeval_ex`). The general form for any trivially valued subfield and
  any `a` with `0 < |a| < 1` is `SquareRootExample.absVal_aeval_eq_pow_natTrailingDegree`.
* Step (4). `z ∈ K_0^h` (`SquareRootExample.ez_mem_henselizationIn`): `z` is the Hensel root of
  `X^2 - θ^2 - x` near `θ`, as the root near `θ` is `z` or `-z`, and `|-z - θ| = 1`. Hence
  `K^h = K_0^h` by (H2) of Proposition 13.3.2 (`SquareRootExample.henselizationIn_fieldK_eq`).

The Hensel roots come from `exists_root_henselizationIn`, through the general statement
`SquareRootExample.exists_sq_eq_near`: if `u, a ∈ L^h`, `|u| = 1`, `|u^2 - a| < 1` and
`|2| = 1`, then `a` has a square root `ρ ∈ L^h` with `|ρ - u| < 1`. The results assume that `Ω`
is algebraically closed, as the henselization of Chapter 13 does. The explicit binomial series
for `θ` is in `Singularity.Valuation.RankTwoLexHenselSeries`. Step (5), the charts, is not
formalized here. The chart `(k[x, z]_(x); x; ∅; z)` of step (5) is described in
`Singularity.Valuation.RankTwoLexExamples`.
-/

open Polynomial Singularity.Charts
open scoped IntermediateField

universe u

namespace Singularity.Monomialization.SquareRootExample

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ### The field `K = k(x, z)` -/

variable (κ) in
/-- The element `x = t` of `Ω`. -/
noncomputable def ex : HahnSeries ℝ κ := HahnSeries.single (1 : ℝ) (1 : κ)

/-- The element `z = ζ` of `Ω`, a constant series. -/
noncomputable def ez (ζ : κ) : HahnSeries ℝ κ := HahnSeries.C ζ

variable (k) in
/-- The field `K = k(x, z)` of Example 13.4.7. -/
noncomputable def fieldK (ζ : κ) : IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k {ex κ, ez ζ}

variable (k) in
/-- The field `K_0 = k(θ, x)` of Example 13.4.7. -/
noncomputable def fieldK0 (θ : HahnSeries ℝ κ) : IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k {θ, ex κ}

theorem ex_ne_zero : ex κ ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

theorem order_ex : (ex κ).order = 1 :=
  HahnSeries.order_single one_ne_zero

/-- `|x| = e^{-1}`. -/
theorem absVal_ex : absVal (ex κ) = (Real.exp (-1)).toNNReal := by
  rw [absVal_of_ne_zero ex_ne_zero, order_ex]

theorem absVal_ex_lt_one : absVal (ex κ) < 1 :=
  absVal_lt_one_of_order_pos (by rw [order_ex]; exact one_pos)

theorem absVal_ez {ζ : κ} (hζ : ζ ≠ 0) : absVal (ez ζ) = 1 :=
  absVal_C hζ

theorem residue_ez (ζ : κ) : residue (ez ζ) = ζ :=
  residue_C ζ

theorem ex_mem_fieldK (ζ : κ) : ex κ ∈ fieldK k ζ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

theorem ez_mem_fieldK (ζ : κ) : ez ζ ∈ fieldK k ζ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)

theorem ne_zero_of_transcendental {ζ : κ} (hζ : Transcendental k ζ) : ζ ≠ 0 := fun h =>
  hζ (h ▸ isAlgebraic_zero)

/-- `|2| = 1` in `Ω` when `2 ≠ 0` in `k`. -/
theorem absVal_two (h2 : (2 : k) ≠ 0) : absVal (2 : HahnSeries ℝ κ) = 1 := by
  have h : (2 : κ) ≠ 0 := by
    have h' := (map_ne_zero (algebraMap k κ)).2 h2
    rwa [map_ofNat] at h'
  have h' : (2 : HahnSeries ℝ κ) = HahnSeries.C (2 : κ) := (map_ofNat _ 2).symm
  rw [h']
  exact absVal_C h

/-- **`x` and `z` are algebraically independent over `k`**, so `K = k(x, z)` is the field of
rational functions in two variables. The order of `x` is `1 ≠ 0`, and the residue `ζ` of `z` is
transcendental over `k`. -/
theorem algebraicIndependent_ex_ez {ζ : κ} (hζ : Transcendental k ζ) :
    AlgebraicIndependent k ![ex κ, ez ζ] := by
  have hres : AlgebraicIndependent k fun _ : Unit => residue (ez ζ) := by
    rw [algebraicIndependent_unique_type_iff]
    simpa only [residue_ez] using hζ
  have hx : LinearIndependent ℤ fun _ : Unit => (ex κ).order := by
    rw [linearIndependent_unique_iff, order_ex]
    exact one_ne_zero
  have h := algebraicIndependent_sumElim (W := fun _ : Unit => ez ζ)
    (fun _ => absVal_C_le_one ζ) hres (x := fun _ : Unit => ex κ) (fun _ => ex_ne_zero) hx
  have he : Function.Injective (![Sum.inl (), Sum.inr ()] : Fin 2 → Unit ⊕ Unit) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  convert h.comp _ he using 1
  funext i
  fin_cases i <;> rfl

/-! ### Square roots by Hensel's lemma -/

/-- **A square root by Hensel's lemma in `L^h`.** If `u, a ∈ L^h`, `|u| = 1`, `|u^2 - a| < 1`
and `|2| = 1`, then `a = ρ^2` for some `ρ ∈ L^h` with `|ρ - u| < 1`. -/
theorem exists_sq_eq_near [IsAlgClosed (HahnSeries ℝ κ)] (L : IntermediateField k (HahnSeries ℝ κ))
    (h2 : absVal (2 : HahnSeries ℝ κ) = 1) {a u : HahnSeries ℝ κ} (ha : a ∈ henselizationIn L)
    (hu : u ∈ henselizationIn L) (hu1 : absVal u = 1) (hau : absVal (u ^ 2 - a) < 1) :
    ∃ ρ ∈ henselizationIn L, ρ ^ 2 = a ∧ absVal (ρ - u) < 1 := by
  have ha1 : absVal a ≤ 1 := by
    rw [show a = u ^ 2 - (u ^ 2 - a) by ring]
    exact (absVal.map_sub _ _).trans (max_le (by rw [map_pow, hu1, one_pow]) hau.le)
  have hsub : ∀ c d : HahnSeries ℝ κ, (c ∈ henselizationIn L ∧ absVal c ≤ 1) →
      (d ∈ henselizationIn L ∧ absVal d ≤ 1) → (c - d ∈ henselizationIn L ∧ absVal (c - d) ≤ 1) :=
    fun c d hc hd => ⟨sub_mem hc.1 hd.1, (absVal.map_sub _ _).trans (max_le hc.2 hd.2)⟩
  have h0 : (0 : HahnSeries ℝ κ) ∈ henselizationIn L ∧ absVal (0 : HahnSeries ℝ κ) ≤ 1 :=
    ⟨zero_mem _, by simp⟩
  have h1 : (1 : HahnSeries ℝ κ) ∈ henselizationIn L ∧ absVal (1 : HahnSeries ℝ κ) ≤ 1 :=
    ⟨one_mem _, by simp⟩
  have hcoeff : ∀ i, (X ^ 2 - C a : (HahnSeries ℝ κ)[X]).coeff i ∈ henselizationIn L ∧
      absVal ((X ^ 2 - C a : (HahnSeries ℝ κ)[X]).coeff i) ≤ 1 := by
    intro i
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs
    all_goals first
      | exact hsub _ _ h1 ⟨ha, ha1⟩
      | exact hsub _ _ h1 h0
      | exact hsub _ _ h0 ⟨ha, ha1⟩
      | exact hsub _ _ h0 h0
  obtain ⟨ρ, hρ, hρ0, hρu⟩ := exists_root_henselizationIn L (G := X ^ 2 - C a)
    (monic_X_pow_sub_C a two_ne_zero) (fun i => (hcoeff i).1) (fun i => (hcoeff i).2) hu hu1.le
    (by rwa [eval_sub, eval_pow, eval_X, eval_C])
    (by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow,
        eval_X, map_mul, map_pow, hu1, one_pow, mul_one, Nat.cast_ofNat]
      exact h2)
  refine ⟨ρ, hρ, ?_, hρu⟩
  rwa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hρ0

/-! ### Step (2): the Hensel root `θ` -/

/-- **Example 13.4.7, step (2).** There is `θ ∈ K^h` with `θ^2 = z^2 - x` and `|θ - z| < 1`, the
Hensel root of `X^2 - w` near `z`, for `w = z^2 - x`. -/
theorem exists_henselRoot [IsAlgClosed (HahnSeries ℝ κ)] (h2 : (2 : k) ≠ 0) {ζ : κ}
    (hζ : ζ ≠ 0) :
    ∃ θ ∈ henselizationIn (fieldK k ζ), θ ^ 2 = ez ζ ^ 2 - ex κ ∧ absVal (θ - ez ζ) < 1 :=
  exists_sq_eq_near _ (absVal_two h2)
    (le_henselizationIn _ (sub_mem (pow_mem (ez_mem_fieldK ζ) 2) (ex_mem_fieldK ζ)))
    (le_henselizationIn _ (ez_mem_fieldK ζ)) (absVal_ez hζ)
    (by rw [sub_sub_cancel]; exact absVal_ex_lt_one)

/-- **Example 13.4.7, step (2): `θ ∉ K`.** A square root of `z^2 - x` does not lie in
`K = k(x, z)`. The map `k(x, y) → K` with `x ↦ x` and `y ↦ z` is an isomorphism onto `K`, and
`y^2 - x` is not a square in `k(x, y)`. -/
theorem not_mem_fieldK {ζ : κ} (hζ : Transcendental k ζ) {θ : HahnSeries ℝ κ}
    (hθ : θ ^ 2 = ez ζ ^ 2 - ex κ) : θ ∉ fieldK k ζ := by
  intro hmem
  have hg : Function.Injective (MvPolynomial.aeval (R := k) ![ex κ, ez ζ]) :=
    algebraicIndependent_ex_ez hζ
  let φ : RankTwo.K k →ₐ[k] HahnSeries ℝ κ := IsFractionRing.liftAlgHom hg
  have hφ (f : MvPolynomial (Fin 2) k) :
      φ (algebraMap _ (RankTwo.K k) f) = MvPolynomial.aeval ![ex κ, ez ζ] f :=
    IsFractionRing.lift_algebraMap hg f
  have hφx : φ (RankTwo.x k) = ex κ := by
    rw [RankTwo.x, hφ]
    simp
  have hφy : φ (RankTwo.y k) = ez ζ := by
    rw [RankTwo.y, hφ]
    simp
  have hle : fieldK k ζ ≤ φ.fieldRange := by
    rw [fieldK, IntermediateField.adjoin_le_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨AlgHom.mem_fieldRange.2 ⟨_, hφx⟩, AlgHom.mem_fieldRange.2 ⟨_, hφy⟩⟩
  obtain ⟨s, hs⟩ := AlgHom.mem_fieldRange.1 (hle hmem)
  have hinj : Function.Injective φ := φ.toRingHom.injective
  refine RankTwo.not_exists_sq_eq_y_sq_sub_x ⟨s, hinj ?_⟩
  rw [map_pow, hs, hθ, map_sub, map_pow, hφx, hφy]

/-! ### Step (3): the fields `k(θ)` and `k(θ, x)` -/

theorem absVal_le_one_of_near {ζ : κ} {θ : HahnSeries ℝ κ} (hθz : absVal (θ - ez ζ) < 1) :
    absVal θ ≤ 1 := by
  rw [show θ = ez ζ + (θ - ez ζ) by ring]
  exact (absVal.map_add _ _).trans (max_le (absVal_C_le_one ζ) hθz.le)

theorem absVal_eq_one_of_near {ζ : κ} (hζ : ζ ≠ 0) {θ : HahnSeries ℝ κ}
    (hθz : absVal (θ - ez ζ) < 1) : absVal θ = 1 := by
  rw [show θ = ez ζ + (θ - ez ζ) by ring,
    absVal.map_add_eq_of_lt_left (by rw [absVal_ez hζ]; exact hθz), absVal_ez hζ]

/-- **Example 13.4.7, step (3): `κ_0 = k(θ)` is trivially valued.** If `|θ - z| < 1`, then the
residue of `θ` is `ζ`, which is transcendental over `k`, so every non-zero element of `k(θ)` has
absolute value `1`. -/
theorem absVal_eq_one_of_mem_adjoin_theta {ζ : κ} (hζ : Transcendental k ζ)
    {θ : HahnSeries ℝ κ} (hθz : absVal (θ - ez ζ) < 1) {c : HahnSeries ℝ κ} (hc : c ∈ k⟮θ⟯)
    (hc0 : c ≠ 0) : absVal c = 1 := by
  have hres : AlgebraicIndependent k fun _ : Unit => residue θ := by
    rw [algebraicIndependent_unique_type_iff]
    simpa only [residue_eq_of_absVal_sub_lt_one hθz, residue_ez] using hζ
  refine absVal_eq_one_of_mem_adjoin (W := fun _ : Unit => θ)
    (fun _ => absVal_le_one_of_near hθz) hres ?_ hc0
  rwa [Set.range_const]

/-- **The Gauss formula in one variable.** Let `F` be a subfield of `Ω` on which the absolute
value is trivial, and let `0 < |a| < 1`. Then `|∑ c_i a^i| = |a|^i₀` for a non-zero polynomial
`∑ c_i X^i` over `F`, where `i₀` is the least `i` with `c_i ≠ 0`. -/
theorem absVal_aeval_eq_pow_natTrailingDegree {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : ∀ c ∈ F, c ≠ 0 → absVal c = 1) {a : HahnSeries ℝ κ} (ha0 : a ≠ 0)
    (ha : absVal a < 1) {P : F[X]} (hP : P ≠ 0) :
    absVal (aeval a P) = absVal a ^ P.natTrailingDegree := by
  classical
  have hpos : 0 < absVal a := (Valuation.pos_iff _).2 ha0
  have hterm : ∀ i ∈ P.support,
      absVal (algebraMap F (HahnSeries ℝ κ) (P.coeff i) * a ^ i) = absVal a ^ i := fun i hi => by
    have hc : P.coeff i ≠ 0 := mem_support_iff.1 hi
    rw [map_mul, map_pow, IntermediateField.algebraMap_apply,
      hF _ (P.coeff i).2 (by simpa using hc), one_mul]
  have hn := natTrailingDegree_mem_support_of_nonzero hP
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, absVal_sum_eq_sup]
  · refine le_antisymm (Finset.sup_le fun i hi => ?_) ?_
    · rw [hterm i hi]
      exact pow_le_pow_of_le_one hpos.le ha.le (natTrailingDegree_le_of_mem_supp i hi)
    · rw [← hterm _ hn]
      exact Finset.le_sup
        (f := fun i => absVal (algebraMap F (HahnSeries ℝ κ) (P.coeff i) * a ^ i)) hn
  · intro i hi j hj h
    simp only at h
    rw [hterm i hi, hterm j hj] at h
    exact pow_right_injective₀ hpos ha.ne h

/-- **Example 13.4.7, step (3): the Gauss formula on `K_0 = k(θ, x)`.** For a non-zero
`P = ∑ c_i X^i` with `c_i ∈ k(θ)`, `|P(x)| = |x|^i₀ = e^{-i₀}`, where `i₀` is the least `i` with
`c_i ≠ 0`. -/
theorem absVal_aeval_ex {ζ : κ} (hζ : Transcendental k ζ) {θ : HahnSeries ℝ κ}
    (hθz : absVal (θ - ez ζ) < 1) {P : (k⟮θ⟯ : IntermediateField k (HahnSeries ℝ κ))[X]}
    (hP : P ≠ 0) : absVal (aeval (ex κ) P) = (Real.exp (-1)).toNNReal ^ P.natTrailingDegree := by
  rw [absVal_aeval_eq_pow_natTrailingDegree
    (fun c hc hc0 => absVal_eq_one_of_mem_adjoin_theta hζ hθz hc hc0) ex_ne_zero
    absVal_ex_lt_one hP, absVal_ex]

/-! ### Step (4): `K^h = K_0^h` -/

theorem theta_mem_fieldK0 (θ : HahnSeries ℝ κ) : θ ∈ fieldK0 k θ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

theorem ex_mem_fieldK0 (θ : HahnSeries ℝ κ) : ex κ ∈ fieldK0 k θ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)

/-- **Example 13.4.7, step (4): `z ∈ K_0^h`.** Since `z^2 = θ^2 + x`, the element `z` is the
Hensel root of `X^2 - θ^2 - x` near `θ`: the root `ρ` near `θ` given by Hensel's lemma satisfies
`ρ^2 = z^2`, and `ρ ≠ -z` because `|-z - θ| = |2z + (θ - z)| = 1`. -/
theorem ez_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)] (h2 : (2 : k) ≠ 0) {ζ : κ}
    (hζ : ζ ≠ 0) {θ : HahnSeries ℝ κ} (hθ : θ ^ 2 = ez ζ ^ 2 - ex κ)
    (hθz : absVal (θ - ez ζ) < 1) : ez ζ ∈ henselizationIn (fieldK0 k θ) := by
  obtain ⟨ρ, hρ, hρ2, hρθ⟩ := exists_sq_eq_near (fieldK0 k θ) (absVal_two h2)
    (a := θ ^ 2 + ex κ)
    (le_henselizationIn _ (add_mem (pow_mem (theta_mem_fieldK0 θ) 2) (ex_mem_fieldK0 θ)))
    (le_henselizationIn _ (theta_mem_fieldK0 θ)) (absVal_eq_one_of_near hζ hθz)
    (by
      rw [show θ ^ 2 - (θ ^ 2 + ex κ) = -ex κ by ring, Valuation.map_neg]
      exact absVal_ex_lt_one)
  have hρz : ρ ^ 2 = ez ζ ^ 2 := by
    rw [hρ2, hθ]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hρz with h | h
  · rw [← h]
    exact hρ
  · exfalso
    have h2z : absVal (2 * ez ζ) = 1 := by
      rw [map_mul, absVal_two h2, absVal_ez hζ, one_mul]
    rw [h, show -ez ζ - θ = -(2 * ez ζ + (θ - ez ζ)) by ring, Valuation.map_neg,
      absVal.map_add_eq_of_lt_left (by rw [h2z]; exact hθz), h2z] at hρθ
    exact lt_irrefl _ hρθ

/-- **Example 13.4.7, step (4): `K^h = K_0^h`.** For `θ ∈ K^h` with `θ^2 = z^2 - x` and
`|θ - z| < 1`, the henselizations of `K = k(x, z)` and `K_0 = k(θ, x)` in `Ω` agree, by (H2) of
Proposition 13.3.2: `K ⊆ K_0^h` since `z ∈ K_0^h`, and `K_0 ⊆ K^h` since `θ ∈ K^h`. -/
theorem henselizationIn_fieldK_eq [IsAlgClosed (HahnSeries ℝ κ)] (h2 : (2 : k) ≠ 0) {ζ : κ}
    (hζ : ζ ≠ 0) {θ : HahnSeries ℝ κ} (hθK : θ ∈ henselizationIn (fieldK k ζ))
    (hθ : θ ^ 2 = ez ζ ^ 2 - ex κ) (hθz : absVal (θ - ez ζ) < 1) :
    henselizationIn (fieldK k ζ) = henselizationIn (fieldK0 k θ) := by
  apply le_antisymm
  · apply henselizationIn_le
    rw [fieldK, IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨le_henselizationIn _ (ex_mem_fieldK0 θ), ez_mem_henselizationIn h2 hζ hθ hθz⟩
  · apply henselizationIn_le
    rw [fieldK0, IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hθK, le_henselizationIn _ (ex_mem_fieldK ζ)⟩

/-- **Example 13.4.7, steps (2) to (4).** Let `ζ ∈ κ` be transcendental over `k` and `2 ≠ 0` in
`k`. There is `θ ∈ K^h` with `θ^2 = z^2 - x` and `|θ - z| < 1`, it does not lie in `K`, the
field `k(θ)` is trivially valued, `z ∈ K_0^h` and `K^h = K_0^h`. -/
theorem example_steps [IsAlgClosed (HahnSeries ℝ κ)] (h2 : (2 : k) ≠ 0) {ζ : κ}
    (hζ : Transcendental k ζ) :
    ∃ θ ∈ henselizationIn (fieldK k ζ), θ ^ 2 = ez ζ ^ 2 - ex κ ∧ absVal (θ - ez ζ) < 1 ∧
      θ ∉ fieldK k ζ ∧ (∀ c ∈ k⟮θ⟯, c ≠ 0 → absVal c = 1) ∧
      ez ζ ∈ henselizationIn (fieldK0 k θ) ∧
      henselizationIn (fieldK k ζ) = henselizationIn (fieldK0 k θ) := by
  have hζ0 := ne_zero_of_transcendental hζ
  obtain ⟨θ, hθK, hθ, hθz⟩ := exists_henselRoot h2 hζ0
  exact ⟨θ, hθK, hθ, hθz, not_mem_fieldK hζ hθ,
    fun c hc hc0 => absVal_eq_one_of_mem_adjoin_theta hζ hθz hc hc0,
    ez_mem_henselizationIn h2 hζ0 hθ hθz, henselizationIn_fieldK_eq h2 hζ0 hθK hθ hθz⟩

end Singularity.Monomialization.SquareRootExample
