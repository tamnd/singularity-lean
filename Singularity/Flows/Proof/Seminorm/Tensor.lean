/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.RingTheory.TensorProduct.Basic
import Singularity.Flows.Proof.Seminorm.Functional

/-!
# The ultrametric seminorm on a tensor product of normed fields

Part of item R-W of the plan for Statement F (issue #1434). Let `A` and `B` be normed fields that
are algebras over a commutative ring `R`. An element `x` of `A ⊗[R] B` has the bound `r` if it is a
finite sum `∑ a_i ⊗ b_i` with `‖a_i‖ * ‖b_i‖ ≤ r` for every `i`. The infimum of the nonnegative
bounds of `x` is a nonarchimedean ring seminorm on `A ⊗[R] B`. If `R` is a complete normed field,
`A` and `B` are ultrametric and `R` sits isometrically in both, its value at `1` is `1`, so the
multiplicative seminorms of `Singularity.Seminorm.exists_map_mul_le_of_isNonarchimedean` apply.

## Main definitions

* `Singularity.Seminorm.TensorBound x r`: `x` is a finite sum of pure tensors whose norm
  products are at most `r`.
* `Singularity.Seminorm.tensorSeminorm`: the infimum of the nonnegative bounds, as a
  `RingSeminorm` on `A ⊗[R] B`.

## Main results

* `Singularity.Seminorm.isNonarchimedean_tensorSeminorm`: the seminorm of a sum is at most the
  larger of the two seminorms.
* `Singularity.Seminorm.tensorSeminorm_tmul_le`: the seminorm of `a ⊗ b` is at most
  `‖a‖ * ‖b‖`.
* `Singularity.Seminorm.tensorSeminorm_one`: the value at `1` is `1`.

## Proof

Bounds add up as maxima along sums of index types and multiply along products of index types, and
every `s` above the infimum is itself a bound. This gives the ultrametric and submultiplicative
inequalities, the latter in the limit `t → 0` of `(ν x + t) * (ν y + t)`. For the value at `1`, a
bound `r` of `1 = ∑ a_i ⊗ b_i` and a constant `C > 1` give a linear map `φ : A → R` with
`φ 1 = 1` and `‖φ a_i‖ ≤ C * ‖a_i‖` (`Singularity.Seminorm.exists_functional_eq_one_norm_le_mul`).
Applying `a ⊗ b ↦ φ a • b` writes `1 = ∑ φ a_i • b_i` in `B`, so `1 ≤ C * r`, and `1 ≤ r` in the
limit `C → 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped TensorProduct

namespace Singularity.Seminorm

/-- If `b ≤ f t` for every `t > a` and `f` is continuous at `a`, then `b ≤ f a`. -/
theorem le_of_forall_gt_of_continuousAt {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousAt f a)
    (h : ∀ t, a < t → b ≤ f t) : b ≤ f a :=
  ge_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi a) fun t ht => h t ht)

section Bound

variable {R A B : Type*} [CommRing R] [NormedField A] [NormedField B] [Algebra R A]
  [Algebra R B]

/-- The element `x` of `A ⊗[R] B` has the bound `r`: it is a finite sum `∑ a_i ⊗ b_i` with
`‖a_i‖ * ‖b_i‖ ≤ r` for every `i`. -/
def TensorBound (x : A ⊗[R] B) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (b : ι → B),
    x = ∑ i, a i ⊗ₜ[R] b i ∧ ∀ i, ‖a i‖ * ‖b i‖ ≤ r

namespace TensorBound

/-- A pure tensor `a ⊗ b` has the bound `‖a‖ * ‖b‖`. -/
theorem tmul (a : A) (b : B) : TensorBound (a ⊗ₜ[R] b) (‖a‖ * ‖b‖) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => b, by simp, fun _ => le_rfl⟩

/-- The element `0` has the bound `0`, as the empty sum. -/
theorem zero : TensorBound (0 : A ⊗[R] B) 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, fun i => i.elim⟩

/-- A bound stays a bound when it is enlarged. -/
theorem mono {x : A ⊗[R] B} {r s : ℝ} (hx : TensorBound x r) (hrs : r ≤ s) : TensorBound x s := by
  obtain ⟨ι, _, a, b, rfl, h⟩ := hx
  exact ⟨ι, inferInstance, a, b, rfl, fun i => (h i).trans hrs⟩

/-- Bounds `r` of `x` and `s` of `y` give the bound `max r s` of `x + y`. -/
theorem add {x y : A ⊗[R] B} {r s : ℝ} (hx : TensorBound x r) (hy : TensorBound y s) :
    TensorBound (x + y) (max r s) := by
  obtain ⟨ι, _, a, b, rfl, h⟩ := hx
  obtain ⟨κ, _, a', b', rfl, h'⟩ := hy
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim b b', by simp [Fintype.sum_sum_type],
    fun k => ?_⟩
  cases k with
  | inl i => exact le_max_of_le_left (h i)
  | inr j => exact le_max_of_le_right (h' j)

/-- A bound of `x` is a bound of `-x`. -/
theorem neg {x : A ⊗[R] B} {r : ℝ} (hx : TensorBound x r) : TensorBound (-x) r := by
  obtain ⟨ι, _, a, b, rfl, h⟩ := hx
  refine ⟨ι, inferInstance, fun i => -a i, b, ?_, fun i => by simpa only [norm_neg] using h i⟩
  simp only [TensorProduct.neg_tmul, Finset.sum_neg_distrib]

/-- Bounds `r ≥ 0` of `x` and `s` of `y` give the bound `r * s` of `x * y`. -/
theorem mul {x y : A ⊗[R] B} {r s : ℝ} (hx : TensorBound x r) (hy : TensorBound y s)
    (hr : 0 ≤ r) : TensorBound (x * y) (r * s) := by
  obtain ⟨ι, _, a, b, rfl, h⟩ := hx
  obtain ⟨κ, _, a', b', rfl, h'⟩ := hy
  refine ⟨ι × κ, inferInstance, fun q => a q.1 * a' q.2, fun q => b q.1 * b' q.2, ?_,
    fun q => ?_⟩
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  · calc ‖a q.1 * a' q.2‖ * ‖b q.1 * b' q.2‖
        = (‖a q.1‖ * ‖b q.1‖) * (‖a' q.2‖ * ‖b' q.2‖) := by rw [norm_mul, norm_mul]; ring
      _ ≤ r * s := mul_le_mul (h q.1) (h' q.2) (by positivity) hr

end TensorBound

/-- Every element of `A ⊗[R] B` has a nonnegative bound. -/
theorem exists_tensorBound (x : A ⊗[R] B) : ∃ r, 0 ≤ r ∧ TensorBound x r := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact ⟨‖a‖ * ‖b‖, by positivity, TensorBound.tmul a b⟩
  | add x y hx hy =>
    obtain ⟨r, hr, hxr⟩ := hx
    obtain ⟨s, -, hys⟩ := hy
    exact ⟨max r s, le_max_of_le_left hr, hxr.add hys⟩

/-- The infimum of the nonnegative bounds of `x`. -/
noncomputable def tensorBoundInf (x : A ⊗[R] B) : ℝ :=
  sInf {r | 0 ≤ r ∧ TensorBound x r}

/-- The infimum of the bounds is nonnegative. -/
theorem tensorBoundInf_nonneg (x : A ⊗[R] B) : 0 ≤ tensorBoundInf x :=
  le_csInf (exists_tensorBound x) fun _ h => h.1

/-- The infimum of the bounds is at most every nonnegative bound. -/
theorem tensorBoundInf_le {x : A ⊗[R] B} {r : ℝ} (hr : 0 ≤ r) (hx : TensorBound x r) :
    tensorBoundInf x ≤ r :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr, hx⟩

/-- Every number above the infimum of the bounds of `x` is a bound of `x`. -/
theorem tensorBound_of_tensorBoundInf_lt {x : A ⊗[R] B} {s : ℝ} (hs : tensorBoundInf x < s) :
    TensorBound x s := by
  obtain ⟨r, ⟨-, hr⟩, hrs⟩ := exists_lt_of_csInf_lt (exists_tensorBound x) hs
  exact hr.mono hrs.le

/-- The infimum of the bounds of a sum is at most the larger infimum of the summands. -/
theorem tensorBoundInf_add_le_max (x y : A ⊗[R] B) :
    tensorBoundInf (x + y) ≤ max (tensorBoundInf x) (tensorBoundInf y) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hx := tensorBound_of_tensorBoundInf_lt (lt_of_le_of_lt (le_max_left _ _) hc)
  have hy := tensorBound_of_tensorBoundInf_lt (lt_of_le_of_lt (le_max_right _ _) hc)
  have h0 : 0 ≤ c := ((tensorBoundInf_nonneg x).trans (le_max_left _ _)).trans hc.le
  simpa only [max_self] using tensorBoundInf_le (le_max_of_le_left h0) (hx.add hy)

/-- Negation does not change the infimum of the bounds. -/
theorem tensorBoundInf_neg (x : A ⊗[R] B) : tensorBoundInf (-x) = tensorBoundInf x := by
  have key : ∀ y : A ⊗[R] B, tensorBoundInf (-y) ≤ tensorBoundInf y := fun y =>
    le_of_forall_gt_imp_ge_of_dense fun c hc =>
      tensorBoundInf_le ((tensorBoundInf_nonneg y).trans hc.le)
        (tensorBound_of_tensorBoundInf_lt hc).neg
  exact le_antisymm (key x) (by simpa only [neg_neg] using key (-x))

/-- The infimum of the bounds is submultiplicative. -/
theorem tensorBoundInf_mul_le (x y : A ⊗[R] B) :
    tensorBoundInf (x * y) ≤ tensorBoundInf x * tensorBoundInf y := by
  have hf : ContinuousAt (fun t : ℝ => (tensorBoundInf x + t) * (tensorBoundInf y + t)) 0 := by
    fun_prop
  have h := le_of_forall_gt_of_continuousAt (b := tensorBoundInf (x * y)) hf fun t ht => by
    have hx := tensorBound_of_tensorBoundInf_lt (lt_add_of_pos_right (tensorBoundInf x) ht)
    have hy := tensorBound_of_tensorBoundInf_lt (lt_add_of_pos_right (tensorBoundInf y) ht)
    have hx0 : 0 ≤ tensorBoundInf x + t := by linarith [tensorBoundInf_nonneg x]
    have hy0 : 0 ≤ tensorBoundInf y + t := by linarith [tensorBoundInf_nonneg y]
    exact tensorBoundInf_le (mul_nonneg hx0 hy0) (hx.mul hy hx0)
  simpa only [add_zero] using h

variable (R A B) in
/-- The tensor seminorm on `A ⊗[R] B`: the infimum of the nonnegative bounds `r` of `x`, that is
of the `r` with `x = ∑ a_i ⊗ b_i` and `‖a_i‖ * ‖b_i‖ ≤ r` for every `i`. -/
noncomputable def tensorSeminorm : RingSeminorm (A ⊗[R] B) where
  toFun := tensorBoundInf
  map_zero' := le_antisymm (tensorBoundInf_le le_rfl TensorBound.zero) (tensorBoundInf_nonneg 0)
  add_le' x y := (tensorBoundInf_add_le_max x y).trans
    (max_le_add_of_nonneg (tensorBoundInf_nonneg x) (tensorBoundInf_nonneg y))
  neg' := tensorBoundInf_neg
  mul_le' := tensorBoundInf_mul_le

/-- The tensor seminorm is the infimum of the nonnegative bounds. -/
theorem tensorSeminorm_apply (x : A ⊗[R] B) : tensorSeminorm R A B x = tensorBoundInf x := rfl

/-- The tensor seminorm is nonarchimedean. -/
theorem isNonarchimedean_tensorSeminorm : IsNonarchimedean (tensorSeminorm R A B) :=
  tensorBoundInf_add_le_max

/-- The tensor seminorm of `a ⊗ b` is at most `‖a‖ * ‖b‖`. -/
theorem tensorSeminorm_tmul_le (a : A) (b : B) :
    tensorSeminorm R A B (a ⊗ₜ[R] b) ≤ ‖a‖ * ‖b‖ :=
  tensorBoundInf_le (by positivity) (TensorBound.tmul a b)

end Bound

/-- **The value at `1`.** If `R` is a complete normed field, `A` and `B` are ultrametric and the
algebra maps from `R` preserve norms, the tensor seminorm of `1` is `1`. -/
theorem tensorSeminorm_one {R A B : Type*} [NormedField R] [CompleteSpace R] [NormedField A]
    [NormedField B] [IsUltrametricDist A] [IsUltrametricDist B] [Algebra R A] [Algebra R B]
    (hA : ∀ c : R, ‖algebraMap R A c‖ = ‖c‖) (hB : ∀ c : R, ‖algebraMap R B c‖ = ‖c‖) :
    tensorSeminorm R A B 1 = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [norm_one, mul_one, ← Algebra.TensorProduct.one_def] using
      tensorSeminorm_tmul_le (R := R) (1 : A) (1 : B)
  rw [tensorSeminorm_apply]
  refine le_csInf (exists_tensorBound 1) ?_
  rintro r ⟨hr, ι, _, a, b, h1, hab⟩
  let _ : NormedSpace R A :=
    { (inferInstance : Module R A) with
      norm_smul_le := fun c y => le_of_eq (by rw [Algebra.smul_def, norm_mul, hA]) }
  have hC : ∀ C, 1 < C → 1 ≤ C * r := fun C hC => by
    obtain ⟨φ, hφ1, hφ⟩ := exists_functional_eq_one_norm_le_mul (K := R) (norm_one (α := A)) a hC
    let Φ : A ⊗[R] B →ₗ[R] B := (TensorProduct.lid R B).toLinearMap ∘ₗ φ.rTensor B
    have hΦ : ∀ (y : A) (z : B), Φ (y ⊗ₜ z) = φ y • z := fun y z => by
      simp only [Φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    have hsum : (1 : B) = ∑ i, φ (a i) • b i := by
      have e : Φ 1 = 1 := by rw [Algebra.TensorProduct.one_def, hΦ, hφ1, one_smul]
      rw [← e, h1, map_sum]
      simp only [hΦ]
    have hr0 : 0 ≤ C * r := mul_nonneg (by linarith) hr
    rw [← norm_one (α := B), hsum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun i _ => ?_
    rw [Algebra.smul_def, norm_mul, hB]
    calc ‖φ (a i)‖ * ‖b i‖ ≤ C * ‖a i‖ * ‖b i‖ := mul_le_mul_of_nonneg_right (hφ i) (norm_nonneg _)
      _ = C * (‖a i‖ * ‖b i‖) := mul_assoc _ _ _
      _ ≤ C * r := mul_le_mul_of_nonneg_left (hab i) (by linarith)
  simpa only [one_mul] using le_of_forall_gt_of_continuousAt (f := fun C : ℝ => C * r)
    (by fun_prop) hC

end Singularity.Seminorm
