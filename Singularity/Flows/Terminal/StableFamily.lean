/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Countable
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Statements.Flow

/-!
# Convergent stable families: definitions and the choice of the radius

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3). After overconvergence, an approximate additive flow `θ` of radius `Λ` converges at a radius `ρ` a little above `Λ` on a finitely generated algebra `A`. This file sets up the objects of that step: the Gauss norm of the family `θ_m` at `ρ`, the elements of index zero, and the convergent stable families, together with their first properties and the choice of a radius `ρ` outside the divisible hull of the value group.

Here `θ : K →+* K⟦X⟧` is a ring map, `θ_m g` is the coefficient of `X^m` in `θ g`, and `v` is a valuation of `K` with values in `ℝ≥0`.

## Main definitions

* `familyGaussNorm v θ ρ g`: the Gauss norm `sup_m |θ_m g| ρ^m` of the family at `ρ`.
* `IsIndexZero v θ ρ g`: `g ≠ 0` and `|θ_m g| ρ^m < |g|` for every `m > 0`.
* `IsGenericRadius v ρ`: `|a| ρ^i = |b| ρ^j` with `a ≠ 0` forces `i = j`, that is, no positive power of `ρ` is a value of `v`.
* `IsConvergentStableFamily v θ ρ A c`: the family `θ_m` converges at `ρ` on the subalgebra `A`, keeps `A`, satisfies the group law up to the factor `c < 1` of the Gauss norm, the elements of index zero of `A` are units of `A`, and some nonzero element of `A` is not of index zero.

## Main results

* `exists_eq_familyGaussNorm`: on a convergent element the Gauss norm is attained.
* `familyGaussNorm_add_le` and `familyGaussNorm_mul_le`: the Gauss norm is ultrametric and submultiplicative.
* `IsIndexZero.familyGaussNorm_eq`: an element of index zero has Gauss norm `|g|`.
* `IsIndexZero.mul`: a product of elements of index zero has index zero.
* `exists_isGenericRadius`: if `v` has countably many values, every open interval of radii contains a generic radius.
* `countable_range_absVal_comap`: a subfield of `Ω` finitely generated over `k` has countably many absolute values.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries Filter Topology Cardinal
open scoped NNReal

universe u

namespace Singularity

section Family

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (θ : K →+* K⟦X⟧) (ρ : ℝ≥0)

/-- The Gauss norm `‖θ g‖_ρ = sup_m |θ_m g| ρ^m` of the family `θ_m` at the radius `ρ`. It is meant for elements whose terms are bounded; otherwise the supremum is `0` by convention. -/
noncomputable def familyGaussNorm (g : K) : ℝ≥0 :=
  ⨆ m : ℕ, v (coeff m (θ g)) * ρ ^ m

/-- The element `g` has index zero for the family `θ_m` at the radius `ρ`: `g ≠ 0` and `|θ_m g| ρ^m < |g|` for every `m > 0`. -/
def IsIndexZero (g : K) : Prop :=
  g ≠ 0 ∧ ∀ m : ℕ, 0 < m → v (coeff m (θ g)) * ρ ^ m < v g

/-- The radius `ρ` is generic for `v`: an equality `|a| ρ^i = |b| ρ^j` with `a ≠ 0` forces `i = j`. Equivalently, no positive power of `ρ` is a value of `v`, so `ρ` lies outside the divisible hull of the value group. -/
def IsGenericRadius : Prop :=
  ∀ (a b : K) (i j : ℕ), a ≠ 0 → v a * ρ ^ i = v b * ρ ^ j → i = j

/-- A convergent stable family at the radius `ρ` on the `k`-subalgebra `A` of `K`, with constant `c`.

* `θ_0` is the identity, `0 < ρ`, `c < 1`, and `ρ` is generic for `v`.
* For `g ∈ A` the terms `|θ_m g| ρ^m` tend to `0`, and every `θ_m g` lies in `A`.
* The elements of index zero of `A` are units of `A`.
* The group law holds up to `c` times the Gauss norm: `|θ_m θ_l g - binom(m + l, l) θ_{m+l} g| ρ^{m+l} ≤ c ‖θ g‖_ρ` for `g ∈ A`.
* Some nonzero element of `A` does not have index zero. -/
structure IsConvergentStableFamily {k : Type*} [Field k] [Algebra k K] (A : Subalgebra k K)
    (c : ℝ≥0) : Prop where
  constantCoeff_eq : ∀ g : K, constantCoeff (θ g) = g
  pos : 0 < ρ
  lt_one : c < 1
  isGenericRadius : IsGenericRadius v ρ
  tendsto : ∀ g ∈ A, Tendsto (fun m : ℕ => v (coeff m (θ g)) * ρ ^ m) atTop (𝓝 0)
  coeff_mem : ∀ g ∈ A, ∀ m : ℕ, coeff m (θ g) ∈ A
  inv_mem : ∀ g ∈ A, IsIndexZero v θ ρ g → g⁻¹ ∈ A
  almostAdditive : ∀ g ∈ A, ∀ l m : ℕ,
    v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) *
      ρ ^ (m + l) ≤ c * familyGaussNorm v θ ρ g
  exists_not_isIndexZero : ∃ g ∈ A, g ≠ 0 ∧ ¬IsIndexZero v θ ρ g

variable {v θ ρ}

/-- Each term `|θ_m g| ρ^m` of a bounded family is at most the Gauss norm. -/
theorem le_familyGaussNorm {g : K}
    (hg : BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m)) (m : ℕ) :
    v (coeff m (θ g)) * ρ ^ m ≤ familyGaussNorm v θ ρ g :=
  le_ciSup hg m

/-- A bound on every term `|θ_m g| ρ^m` bounds the Gauss norm. -/
theorem familyGaussNorm_le {g : K} {C : ℝ≥0} (h : ∀ m : ℕ, v (coeff m (θ g)) * ρ ^ m ≤ C) :
    familyGaussNorm v θ ρ g ≤ C :=
  ciSup_le h

/-- If `θ_0 g = g` and the terms are bounded, then `|g|` is at most the Gauss norm. -/
theorem le_familyGaussNorm_self {g : K} (h0 : constantCoeff (θ g) = g)
    (hg : BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m)) :
    v g ≤ familyGaussNorm v θ ρ g := by
  have := le_familyGaussNorm hg 0
  rwa [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, h0] at this

/-- When the terms `|θ_m g| ρ^m` tend to `0`, the Gauss norm is attained at some `m`. -/
theorem exists_eq_familyGaussNorm {g : K}
    (hg : Tendsto (fun m : ℕ => v (coeff m (θ g)) * ρ ^ m) atTop (𝓝 0)) :
    ∃ m : ℕ, v (coeff m (θ g)) * ρ ^ m = familyGaussNorm v θ ρ g := by
  set f : ℕ → ℝ≥0 := fun m => v (coeff m (θ g)) * ρ ^ m with hf
  have hb : BddAbove (Set.range f) := hg.bddAbove_range
  by_cases hpos : ∃ m₀, 0 < f m₀
  · obtain ⟨m₀, hm₀⟩ := hpos
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds hm₀))
    have hm₀N : m₀ < N := by
      by_contra h
      exact lt_irrefl _ (hN m₀ (not_lt.1 h))
    obtain ⟨m₁, hm₁, hmax⟩ := (Finset.range N).exists_max_image f ⟨m₀, Finset.mem_range.2 hm₀N⟩
    have hall (m : ℕ) : f m ≤ f m₁ := by
      rcases lt_or_ge m N with h | h
      · exact hmax m (Finset.mem_range.2 h)
      · exact (hN m h).le.trans (hmax m₀ (Finset.mem_range.2 hm₀N))
    exact ⟨m₁, le_antisymm (le_familyGaussNorm hb m₁) (familyGaussNorm_le hall)⟩
  · push Not at hpos
    have h0 (m : ℕ) : f m = 0 := le_antisymm (hpos m) bot_le
    refine ⟨0, ?_⟩
    change f 0 = _
    rw [h0, eq_comm]
    exact le_antisymm (familyGaussNorm_le fun m => (h0 m).le) bot_le

/-- The terms of `g + h` are bounded by the larger of the Gauss norms of `g` and `h`. -/
theorem le_max_familyGaussNorm_add {g h : K}
    (hg : BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m))
    (hh : BddAbove (Set.range fun m : ℕ => v (coeff m (θ h)) * ρ ^ m)) (m : ℕ) :
    v (coeff m (θ (g + h))) * ρ ^ m ≤ max (familyGaussNorm v θ ρ g) (familyGaussNorm v θ ρ h) := by
  rw [map_add, map_add]
  calc v (coeff m (θ g) + coeff m (θ h)) * ρ ^ m
      ≤ max (v (coeff m (θ g))) (v (coeff m (θ h))) * ρ ^ m :=
        mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le
    _ = max (v (coeff m (θ g)) * ρ ^ m) (v (coeff m (θ h)) * ρ ^ m) := max_mul_of_nonneg _ _ bot_le
    _ ≤ _ := max_le_max (le_familyGaussNorm hg m) (le_familyGaussNorm hh m)

/-- The Gauss norm is ultrametric on elements with bounded terms. -/
theorem familyGaussNorm_add_le {g h : K}
    (hg : BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m))
    (hh : BddAbove (Set.range fun m : ℕ => v (coeff m (θ h)) * ρ ^ m)) :
    familyGaussNorm v θ ρ (g + h) ≤ max (familyGaussNorm v θ ρ g) (familyGaussNorm v θ ρ h) :=
  familyGaussNorm_le (le_max_familyGaussNorm_add hg hh)

/-- The terms of `g h` are bounded by the product of the Gauss norms of `g` and `h`. -/
theorem le_familyGaussNorm_mul_familyGaussNorm {g h : K}
    (hg : BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m))
    (hh : BddAbove (Set.range fun m : ℕ => v (coeff m (θ h)) * ρ ^ m)) (m : ℕ) :
    v (coeff m (θ (g * h))) * ρ ^ m ≤ familyGaussNorm v θ ρ g * familyGaussNorm v θ ρ h := by
  rw [map_mul θ, coeff_mul]
  rcases eq_or_ne (ρ ^ m) 0 with hρm | hρm
  · rw [hρm, mul_zero]
    exact zero_le
  have hρm : 0 < ρ ^ m := pos_iff_ne_zero.2 hρm
  rw [← le_div_iff₀ hρm]
  refine Valuation.map_sum_le _ fun x hx => ?_
  rw [le_div_iff₀ hρm, map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]
  calc v (coeff x.1 (θ g)) * v (coeff x.2 (θ h)) * (ρ ^ x.1 * ρ ^ x.2)
      = (v (coeff x.1 (θ g)) * ρ ^ x.1) * (v (coeff x.2 (θ h)) * ρ ^ x.2) := by ring
    _ ≤ _ := mul_le_mul' (le_familyGaussNorm hg _) (le_familyGaussNorm hh _)

/-- The Gauss norm is submultiplicative on elements with bounded terms. -/
theorem familyGaussNorm_mul_le {g h : K}
    (hg : BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m))
    (hh : BddAbove (Set.range fun m : ℕ => v (coeff m (θ h)) * ρ ^ m)) :
    familyGaussNorm v θ ρ (g * h) ≤ familyGaussNorm v θ ρ g * familyGaussNorm v θ ρ h :=
  familyGaussNorm_le (le_familyGaussNorm_mul_familyGaussNorm hg hh)

/-- If `θ_0 g = g`, each term `|θ_m g| ρ^m` of an element `g` of index zero is at most `|g|`. -/
theorem IsIndexZero.le {g : K} (h0 : constantCoeff (θ g) = g) (hg : IsIndexZero v θ ρ g)
    (m : ℕ) : v (coeff m (θ g)) * ρ ^ m ≤ v g := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, h0]
  · exact (hg.2 m hm).le

/-- If `θ_0 g = g`, an element `g` of index zero has Gauss norm `|g|`. -/
theorem IsIndexZero.familyGaussNorm_eq {g : K} (h0 : constantCoeff (θ g) = g)
    (hg : IsIndexZero v θ ρ g) : familyGaussNorm v θ ρ g = v g :=
  le_antisymm (familyGaussNorm_le (hg.le h0))
    (le_familyGaussNorm_self h0 ⟨v g, Set.forall_mem_range.2 (hg.le h0)⟩)

/-- If `θ_0` is the identity, a product of two elements of index zero has index zero. -/
theorem IsIndexZero.mul (h0 : ∀ g : K, constantCoeff (θ g) = g) {g h : K}
    (hg : IsIndexZero v θ ρ g) (hh : IsIndexZero v θ ρ h) : IsIndexZero v θ ρ (g * h) := by
  refine ⟨mul_ne_zero hg.1 hh.1, fun m hm => ?_⟩
  have hvg : 0 < v g := (Valuation.pos_iff _).2 hg.1
  have hvh : 0 < v h := (Valuation.pos_iff _).2 hh.1
  rw [map_mul θ, coeff_mul, v.map_mul g h]
  rcases eq_or_ne (ρ ^ m) 0 with hρm | hρm
  · rw [hρm, mul_zero]
    exact mul_pos hvg hvh
  have hρm : 0 < ρ ^ m := pos_iff_ne_zero.2 hρm
  rw [← lt_div_iff₀ hρm]
  refine Valuation.map_sum_lt _ (div_pos (mul_pos hvg hvh) hρm).ne' fun x hx => ?_
  rw [lt_div_iff₀ hρm, map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]
  have hx' : 0 < x.1 ∨ 0 < x.2 := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx] at hm
    omega
  calc v (coeff x.1 (θ g)) * v (coeff x.2 (θ h)) * (ρ ^ x.1 * ρ ^ x.2)
      = (v (coeff x.1 (θ g)) * ρ ^ x.1) * (v (coeff x.2 (θ h)) * ρ ^ x.2) := by ring
    _ < v g * v h := by
      rcases hx' with h1 | h2
      · calc _ ≤ (v (coeff x.1 (θ g)) * ρ ^ x.1) * v h :=
              mul_le_mul_of_nonneg_left (hh.le (h0 h) _) zero_le
          _ < v g * v h := mul_lt_mul_of_pos_right (hg.2 _ h1) hvh
      · calc _ ≤ v g * (v (coeff x.2 (θ h)) * ρ ^ x.2) :=
              mul_le_mul_of_nonneg_right (hg.le (h0 g) _) zero_le
          _ < v g * v h := mul_lt_mul_of_pos_left (hh.2 _ h2) hvg

end Family

section Radius

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0}

/-- A radius `ρ > 0` no positive power of which is a value of `v` is generic for `v`. -/
theorem isGenericRadius_of_forall_pow_notMem {ρ : ℝ≥0} (hρ : 0 < ρ)
    (h : ∀ n : ℕ, 0 < n → ρ ^ n ∉ Set.range v) : IsGenericRadius v ρ := by
  intro a b i j ha hab
  have hva : v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rcases lt_trichotomy i j with hlt | heq | hlt
  · -- `|a| ρ^i = |b| ρ^(i + d)` with `d > 0`: then `ρ^d = |a / b|`.
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    have hvb : v b ≠ 0 := by
      rintro hb
      rw [hb, zero_mul] at hab
      exact mul_ne_zero hva (pow_ne_zero _ hρ0) hab
    refine absurd ⟨a / b, ?_⟩ (h d (by omega))
    rw [map_div₀, div_eq_iff hvb]
    refine mul_right_cancel₀ (pow_ne_zero i hρ0) ?_
    rw [hab, pow_add]
    ring
  · exact heq
  · -- `|a| ρ^(j + d) = |b| ρ^j` with `d > 0`: then `ρ^d = |b / a|`.
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    refine absurd ⟨b / a, ?_⟩ (h d (by omega))
    rw [map_div₀, div_eq_iff hva]
    refine mul_right_cancel₀ (pow_ne_zero j hρ0) ?_
    rw [← hab, pow_add]
    ring

/-- If `v` takes countably many values, every open interval `(Λ, Λ')` contains a radius `ρ` that is generic for `v`. -/
theorem exists_isGenericRadius (hv : (Set.range v).Countable) {Λ Λ' : ℝ≥0} (hΛ : Λ < Λ') :
    ∃ ρ : ℝ≥0, Λ < ρ ∧ ρ < Λ' ∧ IsGenericRadius v ρ := by
  set B : Set ℝ≥0 := ⋃ n : ℕ, ⋃ x ∈ Set.range v, {ρ | n ≠ 0 ∧ ρ ^ n = x} with hB
  have hBc : B.Countable := by
    refine Set.countable_iUnion fun n => hv.biUnion fun x _ => ?_
    refine Set.Subsingleton.countable fun ρ₁ h₁ ρ₂ h₂ => ?_
    exact (pow_left_inj₀ zero_le zero_le h₁.1).1 (h₁.2.trans h₂.2.symm)
  have hI : ¬(Set.Ioo (Λ : ℝ) Λ').Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by exact_mod_cast hΛ),
      not_le]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨r, hr, hrB⟩ : ∃ r ∈ Set.Ioo (Λ : ℝ) Λ', r ∉ (↑) '' B := by
    by_contra hcon
    push Not at hcon
    exact hI ((hBc.image _).mono hcon)
  have hr0 : 0 ≤ r := (NNReal.coe_nonneg Λ).trans hr.1.le
  refine ⟨⟨r, hr0⟩, by exact_mod_cast hr.1, by exact_mod_cast hr.2, ?_⟩
  refine isGenericRadius_of_forall_pow_notMem ?_ fun n hn hmem => hrB ⟨⟨r, hr0⟩, ?_, rfl⟩
  · exact lt_of_le_of_lt zero_le (by exact_mod_cast hr.1 : Λ < ⟨r, hr0⟩)
  · exact Set.mem_iUnion.2 ⟨n, Set.mem_biUnion hmem ⟨hn.ne', rfl⟩⟩

end Radius

section Omega

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open Charts Monomialization

/-- A subfield `L` of `Ω` finitely generated over `k` has countably many absolute values: its orders span a `ℚ`-vector space of finite dimension `rr(L)`. -/
theorem countable_range_absVal_comap {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) :
    (Set.range (absVal.comap (algebraMap L (HahnSeries ℝ κ)))).Countable := by
  set V := Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}
  have hfin : Module.rank ℚ V < ℵ₀ := (ratRank_add_residueTrdeg_le hL).1
  have : Module.Finite ℚ V := Module.rank_lt_aleph0_iff.1 hfin
  have : Countable V := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := V)
  have hVc : (V : Set ℝ).Countable := by
    have : (V : Set ℝ) = Set.range ((↑) : V → ℝ) := by simp
    rw [this]
    exact Set.countable_range _
  refine ((hVc.image fun x => (Real.exp (-x)).toNNReal).insert 0).mono ?_
  rintro _ ⟨f, rfl⟩
  by_cases hf : (f : HahnSeries ℝ κ) = 0
  · left
    simp [Valuation.comap_apply, hf]
  · right
    refine ⟨(f : HahnSeries ℝ κ).order, Submodule.subset_span ⟨f, f.2, hf, rfl⟩, ?_⟩
    simp [Valuation.comap_apply, absVal, hf]

end Omega

end Singularity
