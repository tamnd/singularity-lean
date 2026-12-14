/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.StepE6
import Singularity.Frames.Toric.StarFan
import Singularity.Frames.Toric.StarSequence
import Singularity.Link.DivisorialVertex
import Singularity.Link.ToricResolutionProof
import Singularity.Link.ToricSubdivisionIso
import Singularity.Scheme.ToricNormalFan

/-!
# E2b: the link of the toric surface `z³ = xy`

This file proves Example 7.5.7 of Volume 10 (E2b). Let `X = V(z³ - xy) ⊆ 𝔸³_k`, the toric surface `U_σ` with `σ = ℝ²_{≥0}` in the lattice `N = {n ∈ ℤ² : n_1 + n_2 ≡ 0 mod 3}`, and `π = (z)`.

Lean works with the lattice `ℤ²`, so we write `N` in the basis `(1, 2)`, `(2, 1)`: a point `a (1, 2) + c (2, 1)` of the book is the point `(a, c)` here. In these coordinates the rays `(3, 0)`, `(2, 1)`, `(1, 2)`, `(0, 3)` of the book are `(-1, 2)`, `(0, 1)`, `(1, 0)`, `(2, -1)`, the cone is `σ = ⟨(2, -1), (-1, 2)⟩`, and `x = χ^{(1, 2)}`, `y = χ^{(2, 1)}`, `z = χ^{(1, 1)}`, so `m_0 = (1, 1)` and `z³ = xy` (`Singularity.ATwoLink.charZ_pow`). The polytope `P_σ` is the segment `{(a, 1 - a) : -1 ≤ a ≤ 2}`, the segment from `(3, 0)` to `(0, 3)` of the book, and at its point `(a, 1 - a)` we have `|x| = e^{-(2 - a)}`, `|y| = e^{-(1 + a)}` and `|z| = e^{-1}`: the book's `n = (2 - a, 1 + a)`.

The fan `Σ` of the minimal resolution is the star subdivision of the faces of `σ` at `(0, 1)` and then at `(1, 0)`. Its maximal cones `⟨(0, 1), (-1, 2)⟩`, `⟨(1, 0), (0, 1)⟩` and `⟨(2, -1), (1, 0)⟩` have determinant `1`, and every cone of `Σ` is a face of one of them, so `Σ` is a regular fan with support `σ`. By Proposition 7.5.4(3) (`Singularity.toricResolution`), `X_Σ` is a model of `(X, π)`, the pair it gives is snc, its four boundary components correspond to the four rays, all with multiplicity `⟨m_0, v_ρ⟩ = 1`, its skeleton is the segment `P_σ`, and its retraction is `r_σ`.

## Main results

* `Singularity.ATwoLink.fan`: the fan of the minimal resolution of the `A_2` singularity, a regular fan with support `σ` (`Singularity.ATwoLink.support_fan`).
* `Singularity.ATwoLink.rays_fan`: its rays are the four rays above.
* `Singularity.ATwoLink.mem_toricPolytope`: `P_σ` is the segment `{(a, 1 - a) : -1 ≤ a ≤ 2}`.
* `Singularity.ATwoLink.toricNorm_charX`, `Singularity.ATwoLink.toricNorm_charY`, `Singularity.ATwoLink.toricNorm_charZ`: the values of `x`, `y`, `z` on it.
* `Singularity.ATwoLink.skeleton_resolution`: Example 7.5.7, the resolution `X_Σ → X` is a model, the pair is snc, the four components have multiplicity `1`, the skeleton is `P_σ` and the retraction is `r_σ`.
* `Singularity.ATwoLink.divisorialPoint_vertex`: Example (3) after Definition 7.6.1, the vertex `(2, 1)` of the book is the divisorial point `w_E` of the first exceptional curve, with `m_E = 1`.
-/

open AlgebraicGeometry CategoryTheory
open scoped Matrix NNReal

universe u

namespace Singularity

namespace ATwoLink

open Toric

/-! ### Cones in the plane -/

/-- The points of the cone spanned by two integer vectors. -/
theorem mem_cone_pair {g h : Fin 2 → ℤ} {u : Fin 2 → ℝ} :
    u ∈ cone {g, h} ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u = a • toReal g + b • toReal h := by
  rw [cone, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, a.2, b.2, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

/-- Membership in the cone of two integer vectors `g`, `h` with `det(g, h) > 0`, by Cramer's
rule. -/
theorem mem_cone_pair_iff {g h : Fin 2 → ℤ} (hd : 0 < g 0 * h 1 - g 1 * h 0) {u : Fin 2 → ℝ} :
    u ∈ cone {g, h} ↔ 0 ≤ u 0 * h 1 - u 1 * h 0 ∧ 0 ≤ g 0 * u 1 - g 1 * u 0 := by
  have hd' : (0 : ℝ) < g 0 * h 1 - g 1 * h 0 := by exact_mod_cast hd
  rw [mem_cone_pair]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toReal]
    constructor <;> nlinarith [mul_nonneg ha hd'.le, mul_nonneg hb hd'.le]
  · rintro ⟨h1, h2⟩
    refine ⟨(u 0 * h 1 - u 1 * h 0) / (g 0 * h 1 - g 1 * h 0),
      (g 0 * u 1 - g 1 * u 0) / (g 0 * h 1 - g 1 * h 0), div_nonneg h1 hd'.le,
      div_nonneg h2 hd'.le, ?_⟩
    have hD : ((g 0 : ℝ) * h 1 - g 1 * h 0) / (g 0 * h 1 - g 1 * h 0) = 1 := div_self hd'.ne'
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toReal]
      linear_combination (-u 0) * hD
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toReal]
      linear_combination (-u 1) * hD

/-- The cone of two integer vectors with determinant `1` is regular. -/
theorem isRegular_cone_pair_of_det {g h : Fin 2 → ℤ} (hd : g 0 * h 1 - g 1 * h 0 = 1) :
    Toric.IsRegular (cone {g, h}) := by
  refine StepE6.isRegular_cone_pair ?_ fun x _ => ?_
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have e0 := congrFun hst 0
    have e1 := congrFun hst 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
    exact ⟨by linear_combination h 1 * e0 - h 0 * e1 - s * hd,
      by linear_combination g 0 * e1 - g 1 * e0 - t * hd⟩
  · have hx : x = (x 0 * h 1 - x 1 * h 0) • g + (g 0 * x 1 - g 1 * x 0) • h := by
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-x 0) * hd
      · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-x 1) * hd
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The cone `⟨g, h⟩` is `⟨g⟩ + ℝ_{≥0} h`. -/
theorem cone_pair_eq_sup (g h : Fin 2 → ℤ) :
    cone {g, h} = cone {g} ⊔ PointedCone.hull ℝ {toReal h} := by
  rw [cone, cone, Finset.coe_insert, Finset.coe_singleton, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton, Set.image_singleton]
  change Submodule.span _ _ = Submodule.span _ _ ⊔ Submodule.span _ _
  rw [Set.insert_eq, Submodule.span_union]

/-- The ray `⟨g⟩` is a face of `⟨g, h⟩` if `det(g, h) > 0`. -/
theorem isFace_cone_left {g h : Fin 2 → ℤ} (hd : 0 < g 0 * h 1 - g 1 * h 0) :
    IsFace (cone {g}) (cone {g, h}) := by
  have hd' : (0 : ℝ) < g 0 * h 1 - g 1 * h 0 := by exact_mod_cast hd
  refine ⟨![-(g 1 : ℝ), g 0], ?_, fun u => ⟨fun hu => ?_, fun ⟨hu, hm⟩ => ?_⟩⟩
  · rw [mem_dual_cone_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, dotProduct,
      Fin.sum_univ_two, toReal, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith
  · obtain ⟨c, hc, rfl⟩ := mem_cone_singleton.1 hu
    refine ⟨mem_cone_pair.2 ⟨c, 0, hc, le_rfl, by rw [zero_smul, add_zero]⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, toReal, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_cone_pair.1 hu
    simp only [dotProduct, Fin.sum_univ_two, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    have hb0 : b = 0 := by
      have : b * (g 0 * h 1 - g 1 * h 0 : ℝ) = 0 := by linear_combination hm
      exact (mul_eq_zero.1 this).resolve_right hd'.ne'
    rw [hb0, zero_smul, add_zero]
    exact mem_cone_singleton.2 ⟨a, ha, rfl⟩

/-- The ray `⟨h⟩` is a face of `⟨g, h⟩` if `det(g, h) > 0`. -/
theorem isFace_cone_right {g h : Fin 2 → ℤ} (hd : 0 < g 0 * h 1 - g 1 * h 0) :
    IsFace (cone {h}) (cone {g, h}) := by
  have hd' : (0 : ℝ) < g 0 * h 1 - g 1 * h 0 := by exact_mod_cast hd
  refine ⟨![(h 1 : ℝ), -(h 0 : ℝ)], ?_, fun u => ⟨fun hu => ?_, fun ⟨hu, hm⟩ => ?_⟩⟩
  · rw [mem_dual_cone_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, dotProduct,
      Fin.sum_univ_two, toReal, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith
  · obtain ⟨c, hc, rfl⟩ := mem_cone_singleton.1 hu
    refine ⟨mem_cone_pair.2 ⟨0, c, le_rfl, hc, by rw [zero_smul, zero_add]⟩, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, toReal, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_cone_pair.1 hu
    simp only [dotProduct, Fin.sum_univ_two, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    have ha0 : a = 0 := by
      have : a * (g 0 * h 1 - g 1 * h 0 : ℝ) = 0 := by linear_combination hm
      exact (mul_eq_zero.1 this).resolve_right hd'.ne'
    rw [ha0, zero_smul, zero_add]
    exact mem_cone_singleton.2 ⟨b, hb, rfl⟩

/-- An integer vector off the line of `w` is not on the ray of `w`. -/
theorem notMem_cone_singleton {v w : Fin 2 → ℤ} (h : v 0 * w 1 ≠ v 1 * w 0) :
    toReal v ∉ cone {w} := fun hv => by
  obtain ⟨c, -, e⟩ := mem_cone_singleton.1 hv
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Pi.smul_apply, smul_eq_mul, toReal] at e0 e1
  have hr : ((v 0 * w 1 : ℤ) : ℝ) = ((v 1 * w 0 : ℤ) : ℝ) := by
    push_cast
    rw [← e0, ← e1]
    ring
  exact h (by exact_mod_cast hr)

/-- An integer vector with a coordinate `±1` is primitive. -/
theorem isPrimitive_of_coord {v : Fin 2 → ℤ} (i : Fin 2) (hv : v i = 1 ∨ v i = -1) :
    IsPrimitive v := fun n w h => by
  have hi := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  rcases hv with hv | hv
  · rw [hv] at hi
    exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg n) hi.symm
  · rw [hv] at hi
    have h' : (n : ℤ) * -w i = 1 := by linear_combination hi
    exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg n) h'

/-- A primitive ray that is a face of `⟨g, h⟩`, `g`, `h` primitive with `det(g, h) > 0`, is the ray
of `g` or of `h`. -/
theorem eq_or_eq_of_isFace {g h u : Fin 2 → ℤ} (hd : 0 < g 0 * h 1 - g 1 * h 0)
    (hg : IsPrimitive g) (hh : IsPrimitive h) (hu : IsPrimitive u)
    (hf : IsFace (cone {u}) (cone {g, h})) : u = g ∨ u = h := by
  obtain ⟨m, hm, hiff⟩ := hf
  have hu' := (hiff (toReal u)).1 (toReal_mem_cone (Finset.mem_singleton_self u))
  obtain ⟨a, b, ha, hb, e⟩ := mem_cone_pair.1 hu'.1
  have hmg : 0 ≤ m ⬝ᵥ toReal g := mem_dual.1 hm _ (toReal_mem_cone (by simp))
  have hmh : 0 ≤ m ⬝ᵥ toReal h := mem_dual.1 hm _ (toReal_mem_cone (by simp))
  have hsum : a * (m ⬝ᵥ toReal g) + b * (m ⬝ᵥ toReal h) = 0 := by
    have h2 := hu'.2
    rwa [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
  rcases ha.eq_or_lt with ha0 | ha0
  · exact Or.inr (hh.eq_of_toReal_eq_smul hu hb (by rw [e, ← ha0, zero_smul, zero_add]))
  rcases hb.eq_or_lt with hb0 | hb0
  · exact Or.inl (hg.eq_of_toReal_eq_smul hu ha (by rw [e, ← hb0, zero_smul, add_zero]))
  exfalso
  have h1 : m ⬝ᵥ toReal g = 0 := by
    have : a * (m ⬝ᵥ toReal g) = 0 := by linarith [mul_nonneg ha hmg, mul_nonneg hb hmh]
    exact (mul_eq_zero.1 this).resolve_left ha0.ne'
  have h2 : m ⬝ᵥ toReal h = 0 := by
    have : b * (m ⬝ᵥ toReal h) = 0 := by linarith [mul_nonneg ha hmg, mul_nonneg hb hmh]
    exact (mul_eq_zero.1 this).resolve_left hb0.ne'
  obtain ⟨s, -, hs⟩ := mem_cone_singleton.1 ((hiff _).2 ⟨toReal_mem_cone (by simp), h1⟩)
  obtain ⟨t, -, ht⟩ := mem_cone_singleton.1 ((hiff _).2 ⟨toReal_mem_cone (by simp), h2⟩)
  have hs0 := congrFun hs 0
  have hs1 := congrFun hs 1
  have ht0 := congrFun ht 0
  have ht1 := congrFun ht 1
  simp only [Pi.smul_apply, smul_eq_mul, toReal] at hs0 hs1 ht0 ht1
  have hd0 : ((g 0 * h 1 - g 1 * h 0 : ℤ) : ℝ) = 0 := by
    push_cast
    rw [← hs0, ← hs1, ← ht0, ← ht1]
    ring
  exact hd.ne' (by exact_mod_cast hd0)

/-! ### The cone of E2b -/

/-- The cone `σ = ⟨(2, -1), (-1, 2)⟩`, the quadrant of the book in the lattice
`N = {n_1 + n_2 ≡ 0 mod 3}`, written in the basis `(1, 2)`, `(2, 1)` of `N`. -/
noncomputable def sigma : PointedCone ℝ (Fin 2 → ℝ) := cone {![2, -1], ![-1, 2]}

theorem mem_sigma {u : Fin 2 → ℝ} : u ∈ sigma ↔ 0 ≤ 2 * u 0 + u 1 ∧ 0 ≤ u 0 + 2 * u 1 := by
  rw [sigma, mem_cone_pair_iff (by norm_num)]
  norm_num
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem isToricCone_sigma : IsToricCone sigma := by
  refine ⟨⟨_, rfl⟩, fun u hu hnu => ?_⟩
  obtain ⟨hu1, hu2⟩ := mem_sigma.1 hu
  obtain ⟨hn1, hn2⟩ := mem_sigma.1 hnu
  simp only [Pi.neg_apply] at hn1 hn2
  have h0 : u 0 = 0 := by linarith
  have h1 : u 1 = 0 := by linarith
  funext i
  fin_cases i <;> simp [h0, h1]

theorem span_sigma : Submodule.span ℝ (sigma : Set (Fin 2 → ℝ)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hA : toReal ![-1, 2] ∈ Submodule.span ℝ (sigma : Set (Fin 2 → ℝ)) :=
    Submodule.subset_span (toReal_mem_cone (by simp))
  have hD : toReal ![2, -1] ∈ Submodule.span ℝ (sigma : Set (Fin 2 → ℝ)) :=
    Submodule.subset_span (toReal_mem_cone (by simp))
  have e : x = ((x 0 + 2 * x 1) / 3) • toReal ![-1, 2] +
      ((2 * x 0 + x 1) / 3) • toReal ![2, -1] := by
    funext i
    fin_cases i <;> simp [toReal] <;> ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hA) (Submodule.smul_mem _ _ hD)

/-- The character `x = χ^{(1, 2)}`. -/
def charX : monoid sigma := ⟨![1, 2], StepE6.mem_monoid_pair.2 (by norm_num)⟩

/-- The character `y = χ^{(2, 1)}`. -/
def charY : monoid sigma := ⟨![2, 1], StepE6.mem_monoid_pair.2 (by norm_num)⟩

/-- The character `z = χ^{(1, 1)}`, which generates `π`. -/
def charZ : monoid sigma := ⟨![1, 1], StepE6.mem_monoid_pair.2 (by norm_num)⟩

variable (k : Type u) [Field k]

/-- `z³ = xy` in `k[σ^∨ ∩ M]`. -/
theorem charZ_pow : (AddMonoidAlgebra.single charZ (1 : k) : toricRing k sigma) ^ 3 =
    AddMonoidAlgebra.single charX 1 * AddMonoidAlgebra.single charY 1 := by
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [charX, charY, charZ]

theorem interior_charZ :
    toReal (charZ : Fin 2 → ℤ) ∈ interior (dual sigma : Set (Fin 2 → ℝ)) := by
  have hsub : {y : Fin 2 → ℝ | 0 < 2 * y 0 - y 1} ∩ {y | 0 < -y 0 + 2 * y 1} ⊆
      (dual sigma : Set (Fin 2 → ℝ)) := fun y ⟨hy1, hy2⟩ => by
    change y ∈ dual sigma
    rw [sigma, mem_dual_cone_iff]
    simp only [Set.mem_ofPred_eq] at hy1 hy2
    norm_num [dotProduct, Fin.sum_univ_two, toReal]
    constructor <;> linarith
  have hopen : IsOpen ({y : Fin 2 → ℝ | 0 < 2 * y 0 - y 1} ∩ {y | 0 < -y 0 + 2 * y 1}) :=
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
  exact interior_maximal hsub hopen (by norm_num [charZ, toReal])

/-- The polytope `P_σ = {n ∈ σ : ⟨(1, 1), n⟩ = 1}` is the segment `{(a, 1 - a) : -1 ≤ a ≤ 2}`,
the segment from `(3, 0)` to `(0, 3)` of the book. -/
theorem mem_toricPolytope {n : Fin 2 → ℝ} :
    n ∈ toricPolytope sigma charZ ↔ ∃ a ∈ Set.Icc (-1 : ℝ) 2, n = ![a, 1 - a] := by
  have hdot : ∀ n : Fin 2 → ℝ, toReal (charZ : Fin 2 → ℤ) ⬝ᵥ n = n 0 + n 1 := fun n => by
    simp [charZ, toReal, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨hn, h1⟩
    rw [hdot] at h1
    obtain ⟨hn1, hn2⟩ := mem_sigma.1 hn
    have e1 : n 1 = 1 - n 0 := by linarith
    refine ⟨n 0, ⟨by linarith, by linarith⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [e1]
  · rintro ⟨a, ⟨h0, h1⟩, rfl⟩
    refine ⟨mem_sigma.2 ⟨?_, ?_⟩, ?_⟩
    · norm_num
      linarith
    · norm_num
      linarith
    · rw [hdot]
      simp

/-- At the point `(a, 1 - a)` of `P_σ`, `|x| = e^{-(2 - a)}`. -/
theorem toricNorm_charX (a : ℝ) :
    toricNorm ![a, 1 - a] (AddMonoidAlgebra.single charX (1 : k)) = Real.exp (-(2 - a)) := by
  rw [toricNorm_single _ _ one_ne_zero]
  congr 1
  simp [weight, charX, toReal, dotProduct, Fin.sum_univ_two]; ring

/-- At the point `(a, 1 - a)` of `P_σ`, `|y| = e^{-(1 + a)}`. -/
theorem toricNorm_charY (a : ℝ) :
    toricNorm ![a, 1 - a] (AddMonoidAlgebra.single charY (1 : k)) = Real.exp (-(1 + a)) := by
  rw [toricNorm_single _ _ one_ne_zero]
  congr 1
  simp [weight, charY, toReal, dotProduct, Fin.sum_univ_two]; ring

/-- At every point of `P_σ`, `|z| = e^{-1}`. -/
theorem toricNorm_charZ (a : ℝ) :
    toricNorm ![a, 1 - a] (AddMonoidAlgebra.single charZ (1 : k)) = Real.exp (-1) := by
  rw [toricNorm_single _ _ one_ne_zero]
  congr 1
  simp [weight, charZ, toReal, dotProduct, Fin.sum_univ_two]

/-! ### The fan of the minimal resolution -/

/-- The fan of faces of `σ`. -/
noncomputable def facesSigma : Set (PointedCone ℝ (Fin 2 → ℝ)) := {τ | IsFace τ sigma}

/-- The star subdivision of the faces of `σ` at `(0, 1)`, the book's `(2, 1)`. -/
noncomputable def fanOne : Set (PointedCone ℝ (Fin 2 → ℝ)) := starSubdivision facesSigma ![0, 1]

/-- The cones of the fan of the minimal resolution: the star subdivision of `fanOne` at `(1, 0)`,
the book's `(1, 2)`. -/
noncomputable def fanCones : Set (PointedCone ℝ (Fin 2 → ℝ)) := starSubdivision fanOne ![1, 0]

theorem support_facesSigma : support facesSigma = (sigma : Set (Fin 2 → ℝ)) :=
  Fan.support_faces isToricCone_sigma

theorem toReal_mem_sigma_zero_one : toReal ![0, 1] ∈ sigma := by
  rw [mem_sigma]
  norm_num [toReal]

theorem fanOne_spec : IsFan fanOne ∧ Subdivides fanOne facesSigma :=
  starSubdivisionIsFan 2 facesSigma ![0, 1] (isFan_faces isToricCone_sigma)
    (isPrimitive_of_coord 1 (Or.inl rfl))
    (by rw [support_facesSigma]; exact toReal_mem_sigma_zero_one)

theorem fanCones_spec : IsFan fanCones ∧ Subdivides fanCones fanOne :=
  starSubdivisionIsFan 2 fanOne ![1, 0] fanOne_spec.1 (isPrimitive_of_coord 0 (Or.inl rfl))
    (by rw [fanOne_spec.2.2, support_facesSigma]; exact mem_sigma.2 (by norm_num [toReal]))

theorem support_fanCones : support fanCones = (sigma : Set (Fin 2 → ℝ)) := by
  rw [fanCones_spec.2.2, fanOne_spec.2.2, support_facesSigma]

theorem le_sigma_two_neg_one : cone {![2, -1]} ≤ sigma :=
  (isFace_cone_left (by norm_num)).le

/-- The cone `⟨(2, -1), (0, 1)⟩` of `fanOne`. -/
theorem cone_two_neg_one_zero_one_mem : cone {![2, -1], ![0, 1]} ∈ fanOne :=
  Or.inr ⟨cone {![2, -1]}, isFace_cone_left (by norm_num),
    notMem_cone_singleton (by norm_num), ⟨sigma, isFace_refl _, le_sigma_two_neg_one,
      toReal_mem_sigma_zero_one⟩, cone_pair_eq_sup _ _⟩

/-- The ray `⟨(0, 1)⟩` of `fanOne`. -/
theorem cone_zero_one_mem : cone {![0, 1]} ∈ fanOne :=
  Or.inr ⟨⊥, Fan.bot_mem (Fan.faces isToricCone_sigma) (isFace_refl sigma),
    fun h => by simpa [toReal] using congrFun ((Submodule.mem_bot _).1 h) 1,
    ⟨sigma, isFace_refl _, bot_le, toReal_mem_sigma_zero_one⟩,
    by rw [bot_sup_eq, cone, Finset.coe_singleton, Set.image_singleton]⟩

theorem toReal_one_zero_mem : toReal ![1, 0] ∈ cone {![2, -1], ![0, 1]} := by
  rw [mem_cone_pair_iff (by norm_num)]
  norm_num [toReal]

/-- The cone `C_1 = ⟨(0, 1), (-1, 2)⟩` of `Σ`, spanned by the book's `(2, 1)` and `(3, 0)`. -/
theorem coneOne_mem : cone {![0, 1], ![-1, 2]} ∈ fanCones := by
  refine Or.inl ⟨Or.inr ⟨cone {![-1, 2]}, isFace_cone_right (g := ![2, -1]) (by norm_num),
    notMem_cone_singleton (by norm_num), ⟨sigma, isFace_refl _,
      (isFace_cone_right (g := ![2, -1]) (by norm_num)).le, toReal_mem_sigma_zero_one⟩, ?_⟩, ?_⟩
  · rw [Finset.pair_comm, cone_pair_eq_sup]
  · rw [mem_cone_pair_iff (by norm_num)]
    norm_num [toReal]

/-- The cone `C_2 = ⟨(1, 0), (0, 1)⟩` of `Σ`, spanned by the book's `(1, 2)` and `(2, 1)`. -/
theorem coneTwo_mem : cone {![1, 0], ![0, 1]} ∈ fanCones := by
  refine Or.inr ⟨cone {![0, 1]}, cone_zero_one_mem, notMem_cone_singleton (by norm_num),
    ⟨_, cone_two_neg_one_zero_one_mem, (isFace_cone_right (by norm_num)).le,
      toReal_one_zero_mem⟩, ?_⟩
  rw [Finset.pair_comm, cone_pair_eq_sup]

/-- The cone `C_3 = ⟨(2, -1), (1, 0)⟩` of `Σ`, spanned by the book's `(0, 3)` and `(1, 2)`. -/
theorem coneThree_mem : cone {![2, -1], ![1, 0]} ∈ fanCones :=
  Or.inr ⟨cone {![2, -1]}, Or.inl ⟨isFace_cone_left (by norm_num),
    notMem_cone_singleton (by norm_num)⟩, notMem_cone_singleton (by norm_num),
    ⟨_, cone_two_neg_one_zero_one_mem, (isFace_cone_left (by norm_num)).le,
      toReal_one_zero_mem⟩, cone_pair_eq_sup _ _⟩

/-- Every cone of `Σ` is a face of one of `C_1`, `C_2`, `C_3`: a point `u` of its relative
interior lies in one of them, and the face `ρ ∩ C_i` of `ρ` containing `u` is `ρ`. -/
theorem exists_isFace {ρ : PointedCone ℝ (Fin 2 → ℝ)} (hρ : ρ ∈ fanCones) :
    IsFace ρ (cone {![0, 1], ![-1, 2]}) ∨ IsFace ρ (cone {![1, 0], ![0, 1]}) ∨
      IsFace ρ (cone {![2, -1], ![1, 0]}) := by
  obtain ⟨u, hu⟩ := Set.Nonempty.intrinsicInterior ρ.convex ⟨0, ρ.zero_mem⟩
  have huρ : u ∈ ρ := intrinsicInterior_subset hu
  have huσ : u ∈ sigma := by
    rw [← SetLike.mem_coe, ← support_fanCones]
    exact Set.mem_biUnion hρ huρ
  have key : ∀ C ∈ fanCones, u ∈ C → IsFace ρ C := fun C hC huC => by
    have h := fanCones_spec.1.2.2.2 ρ hρ C hC
    have heq := h.1.eq_of_mem_intrinsicInterior hu (Submodule.mem_inf.mpr ⟨huρ, huC⟩)
    rw [heq] at h
    exact h.2
  obtain ⟨hs1, hs2⟩ := mem_sigma.1 huσ
  rcases le_or_gt (u 0) 0 with h0 | h0
  · refine Or.inl (key _ coneOne_mem ?_)
    rw [mem_cone_pair_iff (by norm_num)]
    refine ⟨?_, ?_⟩ <;> norm_num <;> linarith
  rcases le_or_gt (u 1) 0 with h1 | h1
  · refine Or.inr (Or.inr (key _ coneThree_mem ?_))
    rw [mem_cone_pair_iff (by norm_num)]
    refine ⟨?_, ?_⟩ <;> norm_num <;> linarith
  · refine Or.inr (Or.inl (key _ coneTwo_mem ?_))
    rw [mem_cone_pair_iff (by norm_num)]
    refine ⟨?_, ?_⟩ <;> norm_num <;> linarith

theorem isRegularFan_fanCones : IsRegularFan fanCones := fun ρ hρ => by
  rcases exists_isFace hρ with h | h | h
  · exact (isRegular_cone_pair_of_det (by norm_num)).of_isFace h
  · exact (isRegular_cone_pair_of_det (by norm_num)).of_isFace h
  · exact (isRegular_cone_pair_of_det (by norm_num)).of_isFace h

/-- The fan `Σ` of the minimal resolution of the `A_2` singularity, with rays the book's `(3, 0)`,
`(2, 1)`, `(1, 2)`, `(0, 3)`: a regular fan. -/
def fan : RegularFan 2 where
  cones := fanCones
  isFan := fanCones_spec.1
  isRegular := isRegularFan_fanCones

theorem support_fan : support fan.cones = sigma := support_fanCones

/-- The rays of `Σ` are the four rays `(-1, 2)`, `(0, 1)`, `(1, 0)`, `(2, -1)`, the book's
`(3, 0)`, `(2, 1)`, `(1, 2)`, `(0, 3)`. -/
theorem rays_fan : {u : Fin 2 → ℤ | IsPrimitive u ∧ cone {u} ∈ fan.cones} =
    {![-1, 2], ![0, 1], ![1, 0], ![2, -1]} := by
  have pA : IsPrimitive (![-1, 2] : Fin 2 → ℤ) := isPrimitive_of_coord 0 (Or.inr rfl)
  have pB : IsPrimitive (![0, 1] : Fin 2 → ℤ) := isPrimitive_of_coord 1 (Or.inl rfl)
  have pC : IsPrimitive (![1, 0] : Fin 2 → ℤ) := isPrimitive_of_coord 0 (Or.inl rfl)
  have pD : IsPrimitive (![2, -1] : Fin 2 → ℤ) := isPrimitive_of_coord 1 (Or.inr rfl)
  have hface := fanCones_spec.1.2.2.1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu, hρ⟩
    rcases exists_isFace hρ with h | h | h
    · rcases eq_or_eq_of_isFace (by norm_num) pB pA hu h with rfl | rfl <;> simp
    · rcases eq_or_eq_of_isFace (by norm_num) pC pB hu h with rfl | rfl <;> simp
    · rcases eq_or_eq_of_isFace (by norm_num) pD pC hu h with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨pA, hface _ coneOne_mem _ (isFace_cone_right (by norm_num))⟩
    · exact ⟨pB, hface _ coneOne_mem _ (isFace_cone_left (by norm_num))⟩
    · exact ⟨pC, hface _ coneTwo_mem _ (isFace_cone_left (by norm_num))⟩
    · exact ⟨pD, hface _ coneThree_mem _ (isFace_cone_left (by norm_num))⟩

/-! ### The link -/

/-- **Example 7.5.7** of Volume 10 (E2b: a toric surface singularity). Let `X = U_σ`, the surface
`z³ = xy` (`Singularity.ATwoLink.charZ_pow`), `π = (z)`, and `p : X_Σ → X` the toric morphism of
the fan `Σ` of the minimal resolution. Then `p` is a model of `(X, π)`, the pair
`(X_Σ, π 𝒪_{X_Σ})` is snc, its boundary components correspond bijectively to the four rays of `Σ`,
all with multiplicity `1`, its skeleton is the segment `P_σ = {(a, 1 - a) : -1 ≤ a ≤ 2}` of
points `|·|_n` (`Singularity.ATwoLink.mem_toricPolytope`), with `|x| = e^{-(2 - a)}`,
`|y| = e^{-(1 + a)}` and `|z| = e^{-1}`, and the retraction of `X_Σ` is `r_σ`: `r(w)` is the point
`|·|_{n(w)}`, where `⟨m, n(w)⟩ = -log |χ^m|_w`.

This is Proposition 7.5.4(3) (`Singularity.toricResolution`) for the regular fan `Σ`. The
multiplicity of the component of the ray `v` is `⟨m_0, v⟩ = ⟨(1, 1), v⟩ = 1` for the four rays
(`Singularity.ATwoLink.rays_fan`). -/
theorem skeleton_resolution :
    let p := fan.toricMorphism k sigma (fan.le_of_support_eq support_fan)
    let π := (toricBoundary k sigma charZ).comap p
    let value := fun (w : LinkPoint (fan.toricVariety k) π) (f : toricRing k sigma) =>
      BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint (toricSection k sigma f)
    IsModel p (toricBoundary k sigma charZ) ∧ IsSncPair π ∧
    (∃ v : Set (fan.toricVariety k) → Fin 2 → ℤ,
      Set.BijOn v (boundaryComponents π) {![-1, 2], ![0, 1], ![1, 0], ![2, -1]}) ∧
    (∀ Z ∈ boundaryComponents π, ∀ x ∈ Z, boundaryMultiplicity π x Z = 1) ∧
    (∀ u, u ∈ skeleton π ↔
      ∃ a ∈ Set.Icc (-1 : ℝ) 2, ∀ f, value u f = toricNorm ![a, 1 - a] f) ∧
    ∀ (w u : LinkPoint (fan.toricVariety k) π) (n : Fin 2 → ℝ),
      (∀ m : monoid sigma, toReal (m : Fin 2 → ℤ) ⬝ᵥ n =
        -Real.log (value w (AddMonoidAlgebra.single m 1))) →
      (w.IsRetraction u ↔ ∀ f, value u f = toricNorm n f) := by
  intro p π value
  obtain ⟨hmod, hsnc, v, hinj, himage, hmult, -, -, hskel, hretr⟩ := toricResolution k 2 sigma
    isToricCone_sigma span_sigma charZ interior_charZ fan support_fan
  rw [rays_fan] at himage
  refine ⟨hmod, hsnc, ⟨v, by rw [← himage]; exact hinj.bijOn_image⟩, fun Z hZ x hx => ?_,
    fun u => (hskel u).trans ⟨?_, ?_⟩, hretr⟩
  · have h := hmult Z hZ x hx
    have hv : v Z ∈ v '' boundaryComponents π := ⟨Z, hZ, rfl⟩
    rw [himage] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have h1 : (charZ : Fin 2 → ℤ) ⬝ᵥ v Z = 1 := by
      rcases hv with hv | hv | hv | hv <;>
        simp [hv, charZ, dotProduct, Fin.sum_univ_two]
    rw [h1] at h
    exact_mod_cast h
  · rintro ⟨n, hn, h⟩
    obtain ⟨a, ha, rfl⟩ := mem_toricPolytope.1 hn
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, mem_toricPolytope.2 ⟨a, ha, rfl⟩, h⟩

/-! ### The vertex `(2, 1)` -/

/-- The ray through `(0, 1)`, the book's `(2, 1)`, is a cone of `Σ`. -/
theorem hull_zero_one_mem :
    PointedCone.hull ℝ {toReal (![0, 1] : Fin 2 → ℤ)} ∈ fan.cones := by
  have h := fanCones_spec.1.2.2.1 _ coneOne_mem _
    (isFace_cone_left (g := ![0, 1]) (h := ![-1, 2]) (by norm_num))
  rwa [cone, Finset.coe_singleton, Set.image_singleton] at h

theorem hull_zero_one_ne_bot :
    PointedCone.hull ℝ {toReal (![0, 1] : Fin 2 → ℤ)} ≠ ⊥ := fun h => by
  have h1 := mem_hull_singleton_self (toReal (![0, 1] : Fin 2 → ℤ))
  rw [h, Submodule.mem_bot] at h1
  have h0 := congrFun h1 1
  simp [toReal] at h0

/-- **Example (3) after Definition 7.6.1** of Volume 10, with Example 7.5.7. On the minimal
resolution `X_Σ` of E2b, the stratum of the ray through the book's `(2, 1)` is the generic point
`η` of a single component `E = E_{(2, 1)}`, the first exceptional curve, with multiplicity
`m_E = ord_E(z) = 1`. Its divisorial point `w_E` exists, is centred at `η`, and is the vertex
`|·|_{(2, 1)}` of the skeleton: the toric point of `(0, 1)`, where `|x| = e^{-2}` and
`|y| = |z| = e^{-1}` (`Singularity.ATwoLink.toricNorm_charX` and its neighbours at `a = 0`).

By Proposition 7.5.4(3) (`Singularity.toricResolution`) the vector `v_E` of each component
through `η` is primitive on the ray through `(0, 1)`, so it is `(0, 1)`, and `E` is the only
component through `η`. Then `m_E = ⟨(1, 1), (0, 1)⟩ = 1`, and the vertex `Φ_E(1/m_E)` is the
toric point of `(0, 1)`. It is the divisorial point `w_E`
(`Singularity.LinkPoint.exists_isDivisorialPoint_isMonomialAt`). -/
theorem divisorialPoint_vertex :
    let p := fan.toricMorphism k sigma (fan.le_of_support_eq support_fan)
    let π := (toricBoundary k sigma charZ).comap p
    ∃ (η : fan.toricVariety k) (E : Set (fan.toricVariety k)), IsStratumPoint π η ∧
      componentsThrough π η = {E} ∧ boundaryMultiplicity π η E = 1 ∧
      ∃ w : LinkPoint (fan.toricVariety k) π, w.centre = η ∧ w.IsDivisorialPoint ∧
        ∀ f : toricRing k sigma,
          BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint (toricSection k sigma f) =
            toricNorm ![0, 1] f := by
  intro p π
  obtain ⟨-, hsnc, v, hinj, himage, hmult, hbij, hcell, -, -⟩ := toricResolution k 2 sigma
    isToricCone_sigma span_sigma charZ interior_charZ fan support_fan
  obtain ⟨η, hη, hηc⟩ := hbij.surjOn ⟨hull_zero_one_mem, hull_zero_one_ne_bot⟩
  have hv : ∀ Z ∈ componentsThrough π η, v Z = ![0, 1] := fun Z hZ => by
    have hZv : v Z ∈ v '' boundaryComponents π := ⟨Z, hZ.1, rfl⟩
    rw [himage] at hZv
    have hηc' : PointedCone.hull ℝ ((fun Z => toReal (v Z)) '' componentsThrough π η) =
        PointedCone.hull ℝ {toReal (![0, 1] : Fin 2 → ℤ)} := hηc
    have hmem : toReal (v Z) ∈ PointedCone.hull ℝ {toReal (![0, 1] : Fin 2 → ℤ)} := by
      rw [← hηc']
      exact Submodule.subset_span ⟨Z, hZ, rfl⟩
    obtain ⟨c, hc, hcu⟩ := PointedCone.mem_hull_singleton.1 hmem
    exact (isPrimitive_of_coord 1 (Or.inl rfl)).eq_of_toReal_eq_smul hZv.1 hc hcu.symm
  obtain ⟨E, hE⟩ := hη.1
  have hcomp : componentsThrough π η = {E} := Set.eq_singleton_iff_unique_mem.2
    ⟨hE, fun Z hZ => hinj hZ.1 hE.1 ((hv Z hZ).trans (hv E hE).symm)⟩
  have hm : boundaryMultiplicity π η E = 1 := by
    have h := hmult E hE.1 η hE.2
    rw [hv E hE] at h
    have h1 : ((charZ : monoid sigma) : Fin 2 → ℤ) ⬝ᵥ ![0, 1] = 1 := by
      simp [charZ, dotProduct, Fin.sum_univ_two]
    exact_mod_cast h.trans h1
  obtain ⟨T, z, hz⟩ := hsnc.exists_isLocalEquations η
  have hTE : T = {E} := Finset.coe_eq_singleton.1 (hz.1.trans hcomp)
  have hT : Fintype.card T = 1 := by
    rw [Fintype.card_coe, hTE, Finset.card_singleton]
  obtain ⟨w, hwc, hwd, hwm⟩ := LinkPoint.exists_isDivisorialPoint_isMonomialAt
    (fan.toSpec k) hsnc hη hz hT
  refine ⟨η, E, hη, hcomp, hm, w, hwc, hwd, fun f => ?_⟩
  have hα := LinkPoint.one_div_mem_stratumSimplex hsnc hz hT
  refine (((hcell η hη T z hz).2 _ hα w).1 hwm f).trans ?_
  have : Unique T := (Fintype.card_eq_one_iff_nonempty_unique.mp hT).some
  have hiE : ∀ i : T, i.1 = E := fun ⟨i, hi⟩ => by
    rw [hTE, Finset.mem_singleton] at hi
    exact hi
  congr 1
  rw [Fintype.sum_unique, hiE, hm, hv E hE]
  funext j
  fin_cases j <;> simp [toReal]

end ATwoLink

end Singularity
