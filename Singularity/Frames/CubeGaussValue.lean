/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussValuative
import Singularity.Frames.TorusReduction

/-!
# The value of the Gauss extension on the function field

Let `A` be a link frame, `C` a cube frame of `A` for a finite set `S` of variables, `w` a valuative point of the link of `A` and `ρ` in the box `-N_v ≤ ρ_v < 0`. The Gauss extension `ζ = γ(w, ρ)` is valuative, so it defines a valuation `|·|_ζ` of the function field `K'` of `X × 𝔸^S`. This file computes it on Laurent polynomials in the coordinates over `K`:

`|∑_n ι(g_n) t^n|_ζ = max_n |g_n|_w e^(n · ρ)`.

This is the formula behind the cells of Theorem 7.12 of Statement P (item PC.9).

## The proof

On `K` the valuation `|·|_ζ ∘ ι` is `|·|_w`, since `ζ` lies over `w`, and `|t_v|_ζ = e^(ρ_v)`; this gives the value of each term. The sum is at most the maximum since the valuation is nonarchimedean. For the other inequality clear the denominators of the `g_n` by some `b ≠ 0` of the local ring of `X` and the negative exponents by `t^N`: then `ι(b) t^N ∑_n ι(g_n) t^n` is the image of a sum of germs with coefficients from the local ring of `X` and distinct exponents, and the grading of `ζ` (`IsGaussGraded`) bounds each term by the sum.

## Main results

* `LinkFrame.CubeFrame.IsGaussGraded.functionFieldValuation_le_sum`: at a graded valuative point each term of a Laurent polynomial with distinct exponents has value at most that of the sum.
* `LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_ι`: `|ι g|_ζ = |g|_w`.
* `LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_monomial`: `|ι(g) t^n|_ζ = |g|_w e^(n · ρ)`.
* `LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_sum`: the formula above.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

open scoped NNReal

universe u

namespace Singularity.LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

variable (C : A.CubeFrame S)

/-- The valuation of a valuative point `u` of the link of `A_S` on `ι K` is the valuation of its image in the link of `A`. -/
theorem functionFieldValuation_ι (u : C.frame.Link) (hu : u.toBethPoint.IsValuative)
    (w₀ : BethPoint A.X) (hw₀ : w₀.IsValuative) (h : w₀ = u.toBethPoint.comap C.proj)
    (g : A.X.functionField) :
    u.toBethPoint.functionFieldValuation hu (C.ι g) = w₀.functionFieldValuation hw₀ g := by
  subst h
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
    (A := A.X.presheaf.stalk (C.proj u.centre)) g
  have key (a : A.X.presheaf.stalk (C.proj u.centre)) :
      u.toBethPoint.functionFieldValuation hu (C.ι (algebraMap _ A.X.functionField a)) =
        (u.toBethPoint.comap C.proj).functionFieldValuation hw₀
          (algebraMap _ A.X.functionField a) := by
    rw [← algebraMap_proj_stalkMap]
    exact NNReal.coe_injective ((BethPoint.functionFieldValuation_algebraMap _ hu _).trans
      (BethPoint.functionFieldValuation_algebraMap _ hw₀ a).symm)
  rw [map_div₀, map_div₀, map_div₀, key, key]

variable {C} in
/-- At a graded valuative point, the value of each term of a Laurent polynomial `∑_i ι(g_i) t^(e_i)` with distinct exponents is at most the value of the sum. Clear the denominators of the `g_i` by some `b ≠ 0` and the negative exponents by `t^N`, and use the grading on the resulting sum of germs. -/
theorem IsGaussGraded.functionFieldValuation_le_sum {u : C.frame.Link} (hg : C.IsGaussGraded u)
    (hu : u.toBethPoint.IsValuative) (hc : ∀ v, C.coordFn v ≠ 0) {ι : Type} (s : Finset ι)
    (e : ι → S → ℤ) (he : Set.InjOn e s) (g : ι → A.X.functionField) {m : ι} (hm : m ∈ s) :
    u.toBethPoint.functionFieldValuation hu (C.ι (g m) * ∏ v, C.coordFn v ^ e m v) ≤
      u.toBethPoint.functionFieldValuation hu (∑ i ∈ s, C.ι (g i) * ∏ v, C.coordFn v ^ e i v) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (A.X.presheaf.stalk (C.proj u.centre))) s g
  choose! a ha using hb
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ s, ∀ v, 0 ≤ e i v + N := ⟨s.sup fun i => ∑ v, (e i v).natAbs,
    fun i hi v => by
      have h₁ : (e i v).natAbs ≤ ∑ v, (e i v).natAbs :=
        Finset.single_le_sum (f := fun v => (e i v).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have h₂ := Finset.le_sup (f := fun i => ∑ v, (e i v).natAbs) hi
      omega⟩
  obtain ⟨en, hen⟩ : ∃ en : ι → S → ℕ, ∀ i v, en i v = (e i v + N).toNat := ⟨_, fun _ _ => rfl⟩
  have hinj : Set.InjOn en s := fun i hi j hj hij => he hi hj (funext fun v => by
    have h := congrFun hij v
    have := hN i hi v
    have := hN j hj v
    rw [hen, hen] at h
    omega)
  obtain ⟨B, hB⟩ : ∃ B, B = C.ι (algebraMap _ A.X.functionField
    (b : A.X.presheaf.stalk (C.proj u.centre))) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ v, C.coordFn v ^ (N : ℤ) := ⟨_, rfl⟩
  have hprod : ∀ i ∈ s, ∏ v, C.coordFn v ^ en i v = (∏ v, C.coordFn v ^ e i v) * D :=
    fun i hi => by
      rw [hD, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [hen, ← zpow_natCast, ← zpow_add₀ (hc v), Int.toNat_of_nonneg (hN i hi v)]
  have hsum : ∀ t ⊆ s, algebraMap _ C.frame.X.functionField
      (∑ i ∈ t, C.proj.stalkMap u.centre (a i) * C.germMonomial u.centre (extendExp (en i))) =
        B * D * ∑ i ∈ t, C.ι (g i) * ∏ v, C.coordFn v ^ e i v := fun t ht => by
    rw [algebraMap_sum_germMonomial C u.centre t en a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ha i (ht hi), Algebra.smul_def, map_mul, hprod i (ht hi), hB]
    ring
  have hV : ∀ t ⊆ s, (u.toBethPoint.functionFieldValuation hu
      (B * D * ∑ i ∈ t, C.ι (g i) * ∏ v, C.coordFn v ^ e i v) : ℝ) =
        u.seminorm (∑ i ∈ t, C.proj.stalkMap u.centre (a i) *
          C.germMonomial u.centre (extendExp (en i))) := fun t ht => by
    rw [← hsum t ht]
    exact BethPoint.functionFieldValuation_algebraMap _ hu _
  have h₁ := hV {m} (Finset.singleton_subset_iff.2 hm)
  rw [Finset.sum_singleton, Finset.sum_singleton] at h₁
  have hle := hg.seminorm_le_sum s en hinj a hm
  rw [← h₁, ← hV s subset_rfl, NNReal.coe_le_coe, map_mul, map_mul _ (B * D)] at hle
  have hBD : B * D ≠ 0 := by
    rw [hB, hD]
    exact mul_ne_zero ((map_ne_zero _).2 ((map_ne_zero_iff _
      (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero b.2)))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hc v))
  exact le_of_mul_le_mul_left hle (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hBD))

variable {w : A.Link} (hw : w.toBethPoint.IsValuative) {ρ : Patching.Var → ℝ}
  (hρ : ρ ∈ cubeBox S)

/-- `|ι g|_ζ = |g|_w` at the Gauss extension `ζ = γ(w, ρ)`. -/
theorem functionFieldValuation_gaussExtOf_ι (g : A.X.functionField) :
    (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (C.ι g) = w.toBethPoint.functionFieldValuation hw g :=
  C.functionFieldValuation_ι _ _ _ hw (C.gaussExt_liesOver w _ _).eq_comap g

/-- `|t_v|_ζ = e^(ρ_v)` at the Gauss extension `ζ = γ(w, ρ)`. -/
theorem functionFieldValuation_gaussExtOf_coordFn (v : S) :
    ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (C.coordFn v) : ℝ) = Real.exp (ρ v) := by
  rw [← algebraMap_germ_coord C (C.gaussExtOf w ρ hρ).centre,
    BethPoint.functionFieldValuation_algebraMap]
  exact C.coordNorm_gaussExt w _ _ v

include hw hρ in
/-- The coordinate `t_v` is a nonzero rational function, since `|t_v|_ζ = e^(ρ_v) > 0`. -/
theorem coordFn_ne_zero (v : S) : C.coordFn v ≠ 0 := fun h => by
  have h' := C.functionFieldValuation_gaussExtOf_coordFn hw hρ v
  rw [h, map_zero, NNReal.coe_zero] at h'
  exact (Real.exp_pos _).ne' h'.symm

/-- The value of a monomial at the Gauss extension: `|ι(g) t^n|_ζ = |g|_w e^(n · ρ)`. -/
theorem functionFieldValuation_gaussExtOf_monomial (g : A.X.functionField) (n : S → ℤ) :
    ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (C.ι g * ∏ v, C.coordFn v ^ n v) : ℝ) =
        w.toBethPoint.functionFieldValuation hw g * Real.exp (∑ v, (n v : ℝ) * ρ v) := by
  rw [map_mul, map_prod, NNReal.coe_mul, NNReal.coe_prod, C.functionFieldValuation_gaussExtOf_ι hw hρ,
    Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_zpow₀, NNReal.coe_zpow, C.functionFieldValuation_gaussExtOf_coordFn hw hρ,
    ← Real.rpow_intCast, ← Real.exp_mul, mul_comm]

/-- The value of a Laurent polynomial in the coordinates at the Gauss extension `ζ = γ(w, ρ)`, for any finite family of terms with distinct exponents: `|∑_i ι(g_i) t^(e_i)|_ζ = max_i |g_i|_w e^(e_i · ρ)`. -/
theorem functionFieldValuation_gaussExtOf_sum_of_injOn {ι : Type} (s : Finset ι) (e : ι → S → ℤ)
    (he : Set.InjOn e s) (g : ι → A.X.functionField) :
    (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (∑ i ∈ s, C.ι (g i) * ∏ v, C.coordFn v ^ e i v) =
        s.sup fun i => w.toBethPoint.functionFieldValuation hw (g i) *
          Real.toNNReal (Real.exp (∑ v, (e i v : ℝ) * ρ v)) := by
  have hterm (i : ι) : (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation
      (C.isValuative_gaussExtOf hw ρ hρ) (C.ι (g i) * ∏ v, C.coordFn v ^ e i v) =
        w.toBethPoint.functionFieldValuation hw (g i) *
          Real.toNNReal (Real.exp (∑ v, (e i v : ℝ) * ρ v)) := NNReal.coe_injective (by
    rw [C.functionFieldValuation_gaussExtOf_monomial, NNReal.coe_mul,
      Real.coe_toNNReal _ (Real.exp_pos _).le])
  refine le_antisymm (Valuation.map_sum_le _ fun i hi => (hterm i).le.trans
    (Finset.le_sup (f := fun i => w.toBethPoint.functionFieldValuation hw (g i) *
      Real.toNNReal (Real.exp (∑ v, (e i v : ℝ) * ρ v))) hi)) (Finset.sup_le fun m hm => ?_)
  rw [← hterm m]
  exact (C.isGaussGraded_gaussExt w _ _).functionFieldValuation_le_sum _
    (C.coordFn_ne_zero hw hρ) s e he g hm

/-- The value of a Laurent polynomial in the coordinates at the Gauss extension `ζ = γ(w, ρ)`: `|∑_n ι(g_n) t^n|_ζ = max_n |g_n|_w e^(n · ρ)`. -/
theorem functionFieldValuation_gaussExtOf_sum (s : Finset (S → ℤ)) (g : (S → ℤ) → A.X.functionField) :
    (C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (∑ n ∈ s, C.ι (g n) * ∏ v, C.coordFn v ^ n v) =
        s.sup fun n => w.toBethPoint.functionFieldValuation hw (g n) *
          Real.toNNReal (Real.exp (∑ v, (n v : ℝ) * ρ v)) :=
  C.functionFieldValuation_gaussExtOf_sum_of_injOn hw hρ s id (Set.injOn_id _) g

