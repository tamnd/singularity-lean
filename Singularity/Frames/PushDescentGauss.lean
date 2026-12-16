/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussValue
import Singularity.Link.BethAn

/-!
# The Gauss formulas for the norm of the push

This file holds the Gauss formulas behind step (G15b) of item PC.7 of the plan for Statement P (issue #1432), in the form that `Singularity.Hartogs.valuation_eq_iSup_coeff_rescaleFlow` takes as `hwG` and `hvG`. That theorem reads a seminorm point `η′` of the link of a cube frame as a function `w` on the function field `K′`, and both Gauss formulas run over finite sums `Σ_n g_n t^n` with exponents `n : S →₀ ℕ`.

## The reading of a seminorm on the function field

The seminorm of a point `w` of `X^beth` lives on the local ring at its centre. Since `X` is integral, that ring maps injectively to `K`, so `|·|_w` reads off a function `BethPoint.fieldNorm w : K → ℝ≥0` that is `|a|_w` at the image of `a` and `0` off the image. It is multiplicative and ultrametric on the image only. A consumer must show that the ring it works on lies in the image, and must not use `fieldNorm` as a valuation on all of `K`.

## Main results

* `Singularity.BethPoint.fieldNorm`: the seminorm of `w` read on `K`.
* `LinkFrame.CubeFrame.IsGaussGraded.seminorm_sum_eq_sup`: at a graded point the norm of a sum of germs `Σ_n a_n t^n` is the largest of the norms `|a_n| |t|^n`.
* `LinkFrame.CubeFrame.IsGaussGraded.fieldNorm_sum_eq`: the same read on `K′` (the `hwG` of G15).
* `LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_sum_finsupp`: the value of the Gauss extension `γ(w, ρ)` with exponents in `S →₀ ℕ` (the `hvG` of G15).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

open scoped NNReal

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}} [IsIntegral X] (w : BethPoint X)

/-- The seminorm of `w` read on the function field: `|f|_w = |a|_w` if `f` is the image of a germ
`a` at the centre, and `0` otherwise. It is well defined because the local ring at the centre maps
injectively to the function field, `X` being integral. It is multiplicative and ultrametric only on
the image of the local ring, and is not a valuation on all of `K`. -/
noncomputable def fieldNorm (f : X.functionField) : ℝ≥0 :=
  open Classical in
  if h : ∃ a : X.presheaf.stalk w.centre, algebraMap _ X.functionField a = f then
    Real.toNNReal (w.seminorm h.choose) else 0

/-- `|a|_w` read on the function field is `|a|_w`. -/
theorem fieldNorm_algebraMap (a : X.presheaf.stalk w.centre) :
    w.fieldNorm (algebraMap _ X.functionField a) = Real.toNNReal (w.seminorm a) := by
  have h : ∃ b : X.presheaf.stalk w.centre, algebraMap _ X.functionField b =
      algebraMap _ X.functionField a := ⟨a, rfl⟩
  rw [fieldNorm, dite_eq_left h, IsFractionRing.injective (X.presheaf.stalk w.centre) X.functionField
    h.choose_spec]

theorem fieldNorm_zero : w.fieldNorm 0 = 0 := by
  rw [← map_zero (algebraMap (X.presheaf.stalk w.centre) X.functionField), fieldNorm_algebraMap,
    map_zero, Real.toNNReal_zero]

theorem fieldNorm_one : w.fieldNorm 1 = 1 := by
  rw [← map_one (algebraMap (X.presheaf.stalk w.centre) X.functionField), fieldNorm_algebraMap,
    map_one, Real.toNNReal_one]

/-- `fieldNorm` is multiplicative on the image of the local ring. -/
theorem fieldNorm_mul {f g : X.functionField}
    (hf : f ∈ (algebraMap (X.presheaf.stalk w.centre) X.functionField).range)
    (hg : g ∈ (algebraMap (X.presheaf.stalk w.centre) X.functionField).range) :
    w.fieldNorm (f * g) = w.fieldNorm f * w.fieldNorm g := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [← map_mul, fieldNorm_algebraMap, fieldNorm_algebraMap, fieldNorm_algebraMap, map_mul,
    Real.toNNReal_mul (apply_nonneg _ _)]

/-- `fieldNorm` is ultrametric on the image of the local ring. -/
theorem fieldNorm_add_le {f g : X.functionField}
    (hf : f ∈ (algebraMap (X.presheaf.stalk w.centre) X.functionField).range)
    (hg : g ∈ (algebraMap (X.presheaf.stalk w.centre) X.functionField).range) :
    w.fieldNorm (f + g) ≤ max (w.fieldNorm f) (w.fieldNorm g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [← map_add, fieldNorm_algebraMap, fieldNorm_algebraMap, fieldNorm_algebraMap,
    ← Monotone.map_max Real.toNNReal_monotone]
  exact Real.toNNReal_le_toNNReal (w.isNonarchimedean a b)

/-- `fieldNorm` is at most `1` on the image of the local ring. -/
theorem fieldNorm_le_one {f : X.functionField}
    (hf : f ∈ (algebraMap (X.presheaf.stalk w.centre) X.functionField).range) :
    w.fieldNorm f ≤ 1 := by
  obtain ⟨a, rfl⟩ := hf
  rw [fieldNorm_algebraMap]
  exact Real.toNNReal_le_one.2 (w.le_one a)

end BethPoint

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} {C : A.CubeFrame S}

/-- The norm of a term `a t^n`, as an element of `ℝ≥0`. -/
private theorem toNNReal_seminorm_germMonomial (u : C.frame.Link)
    (a : C.frame.X.presheaf.stalk u.centre) (n : S →₀ ℕ) :
    Real.toNNReal (u.seminorm (a * C.germMonomial u.centre (extendExp n))) =
      Real.toNNReal (u.seminorm a) * ∏ v, Real.toNNReal (C.coordNorm v u) ^ n v := by
  have hc (v : S) : 0 ≤ C.coordNorm v u := apply_nonneg _ _
  rw [seminorm_germMonomial, Real.toNNReal_mul (apply_nonneg _ _),
    Real.toNNReal_prod_of_nonneg fun v _ => pow_nonneg (hc v) _]
  exact congrArg _ (Finset.prod_congr rfl fun v _ => Real.toNNReal_pow (hc v) _)

/-- **The Gauss formula at a graded point.** The norm of a sum `Σ_n a_n t^n` of germs, with
coefficients from the local ring of `X`, is the largest of the norms `|a_n| ∏_v |t_v|^(n_v)`: each
term is at most the sum by the grading, and the sum is at most the largest term since the seminorm
is ultrametric. -/
theorem IsGaussGraded.seminorm_sum_eq_sup {u : C.frame.Link} (h : C.IsGaussGraded u)
    (s : Finset (S →₀ ℕ)) (a : (S →₀ ℕ) → A.X.presheaf.stalk (C.proj u.centre)) :
    Real.toNNReal (u.seminorm (∑ n ∈ s, C.proj.stalkMap u.centre (a n) *
      C.germMonomial u.centre (extendExp n))) =
        s.sup fun n => Real.toNNReal (u.seminorm (C.proj.stalkMap u.centre (a n))) *
          ∏ v, Real.toNNReal (C.coordNorm v u) ^ n v := by
  refine le_antisymm ?_ (Finset.sup_le fun n hn => ?_)
  · rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty, map_zero, Real.toNNReal_zero]
      exact zero_le
    obtain ⟨m, hm, hle⟩ := u.toBethPoint.isNonarchimedean.finset_image_add_of_nonempty
      (g := fun n => C.proj.stalkMap u.centre (a n) * C.germMonomial u.centre (extendExp n)) hne
    refine (Real.toNNReal_le_toNNReal hle).trans ?_
    rw [toNNReal_seminorm_germMonomial]
    exact Finset.le_sup (f := fun n => Real.toNNReal (u.seminorm (C.proj.stalkMap u.centre (a n))) *
      ∏ v, Real.toNNReal (C.coordNorm v u) ^ n v) hm
  · rw [← toNNReal_seminorm_germMonomial]
    exact Real.toNNReal_le_toNNReal (h.seminorm_le_sum s (fun n => ⇑n)
      DFunLike.coe_injective.injOn a hn)

/-- **The Gauss formula on the function field.** At a graded point `u` of the link of `A_S`, read
on `K′` through `BethPoint.fieldNorm`, the norm of `Σ_n g_n t^n` with `g_n` in the image of the local
ring of `X` is `max_n |g_n| ∏_v |t_v|^(n_v)`. This is the input `hwG` of G15, with `K₀` the image
of the local ring of `X` at the image of the centre. -/
theorem IsGaussGraded.fieldNorm_sum_eq {u : C.frame.Link} (h : C.IsGaussGraded u)
    (s : Finset (S →₀ ℕ)) (g : (S →₀ ℕ) → C.frame.X.functionField)
    (hg : ∀ n, g n ∈ (C.ι.comp (algebraMap (A.X.presheaf.stalk (C.proj u.centre))
      A.X.functionField)).range) :
    u.fieldNorm (∑ n ∈ s, g n * ∏ v, C.coordFn v ^ n v) =
      s.sup fun n => u.fieldNorm (g n) * ∏ v, Real.toNNReal (C.coordNorm v u) ^ n v := by
  choose a ha using hg
  have hg' : ∀ n, g n = algebraMap _ C.frame.X.functionField (C.proj.stalkMap u.centre (a n)) :=
    fun n => by rw [← ha n, algebraMap_proj_stalkMap]; rfl
  have hsum := C.algebraMap_sum_germMonomial u.centre s (fun n => ⇑n) a
  simp only [← RingHom.comp_apply, ha] at hsum
  rw [← hsum, BethPoint.fieldNorm_algebraMap, h.seminorm_sum_eq_sup s a]
  exact Finset.sup_congr rfl fun n _ => by rw [hg' n, BethPoint.fieldNorm_algebraMap]

/-- The image of the local ring of `X` lies in the image of the local ring of `X_S` at `u`. -/
theorem range_ι_algebraMap_le (u : C.frame.Link) :
    (C.ι.comp (algebraMap (A.X.presheaf.stalk (C.proj u.centre)) A.X.functionField)).range ≤
      (algebraMap (C.frame.X.presheaf.stalk u.centre) C.frame.X.functionField).range := by
  rintro _ ⟨a, rfl⟩
  exact ⟨C.proj.stalkMap u.centre a, algebraMap_proj_stalkMap C u.centre a⟩

variable (C) {w : A.Link} (hw : w.toBethPoint.IsValuative) {ρ : Patching.Var → ℝ}
  (hρ : ρ ∈ cubeBox S)

/-- **The Gauss extension with exponents in `S →₀ ℕ`.** For `g_n` in the image of `K`,
`|Σ_n g_n t^n|_ζ = max_n |g_n|_ζ ∏_v (e^(ρ_v))^(n_v)` at `ζ = γ(w, ρ)`. This is the input `hvG` of
G15. -/
theorem functionFieldValuation_gaussExtOf_sum_finsupp (s : Finset (S →₀ ℕ))
    (g : (S →₀ ℕ) → C.frame.X.functionField) (hg : ∀ n, g n ∈ C.ι.range) :
    (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (∑ n ∈ s, g n * ∏ v, C.coordFn v ^ n v) =
        s.sup fun n => (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation
          (C.isValuative_gaussExtOf hw ρ hρ) (g n) * ∏ v : S, Real.toNNReal (Real.exp (ρ v)) ^ n v := by
  choose g₀ hg₀ using hg
  have key := C.functionFieldValuation_gaussExtOf_sum_of_injOn hw hρ s (fun n v => (n v : ℤ))
    (fun n _ m _ hnm => Finsupp.ext fun v => Nat.cast_injective (R := ℤ) (congrFun hnm v)) g₀
  simp only [zpow_natCast, hg₀] at key
  rw [key]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [← hg₀ n, C.functionFieldValuation_gaussExtOf_ι hw hρ, Real.exp_sum,
    Real.toNNReal_prod_of_nonneg fun v _ => (Real.exp_pos _).le]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  rw [Int.cast_natCast, Real.exp_nat_mul, Real.toNNReal_pow (Real.exp_pos _).le]

end LinkFrame.CubeFrame

end Singularity
