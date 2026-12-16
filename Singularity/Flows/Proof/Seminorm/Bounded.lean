/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.SeminormFromConst
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
import Mathlib.Basic.Real.Pointwise
import Mathlib.Order.Zorn

/-!
# Multiplicative seminorms below an ultrametric seminorm

Part of item R-W of the plan for Statement F (issue #1434). Let `T` be a commutative ring and
`ν : T → ℝ` a function. A unital ultrametric minorant of `ν` is a ring seminorm `μ` on `T` which
is nonarchimedean, takes the value `1` at `1`, and satisfies `μ x ≤ ν x` for every `x`
(`Singularity.Seminorm.IsUltraMinorant`). This file shows that below every unital ultrametric
minorant of `ν` there is a multiplicative one. In particular a nonarchimedean ring seminorm with
value `1` at `1` dominates a multiplicative one.

## Main results

* `Singularity.Seminorm.exists_isUltraMinorant_le_of_total`: a nonempty family of unital
  ultrametric minorants, any two of them comparable at every point, has a unital ultrametric
  minorant below all its members.
* `Singularity.Seminorm.exists_isMinimalUltraMinorant_le`: below every unital ultrametric
  minorant there is a minimal one.
* `Singularity.Seminorm.IsMinimalUltraMinorant.isPowMul` and
  `Singularity.Seminorm.IsMinimalUltraMinorant.map_mul`: a minimal unital ultrametric minorant
  is power multiplicative, and multiplicative.
* `Singularity.Seminorm.exists_isUltraMinorant_map_mul` and
  `Singularity.Seminorm.exists_map_mul_le_of_isNonarchimedean`: the multiplicative minorants.

## Proof

For a family as in the first result, the pointwise infimum `g` is again a unital ultrametric
minorant. The values at `0`, `1` and `-x` are infima of constant families. If
`max (g x) (g y) < g (x + y)`, then some member is below `g (x + y)` at `x` and some member is
below it at `y`; the smaller of the two members is then below `g (x + y)` at `x + y`, which is
absurd. For products, `g x * g y` is the infimum of `μ x * ρ y` over pairs of members, and each
of these numbers bounds the value at `x * y` of the smaller of `μ` and `ρ`. Zorn's lemma, applied
to the functions `T → ℝ` underlying unital ultrametric minorants, then gives minimal ones.

Let `μ` be minimal. The smoothing `x ↦ lim μ (x ^ n) ^ (1 / n)` of `μ` (`smoothingSeminorm`) is
a unital ultrametric minorant below `μ`, so it is `μ`, and `μ` is power multiplicative. For `x`
with `μ x ≠ 0`, the seminorm `y ↦ lim μ (y * x ^ n) / μ x ^ n` (`seminormFromConst`) is a unital
ultrametric minorant below `μ`, so it is `μ`, and it is multiplicative at `x`. When `μ x = 0`,
the bound `μ (x * y) ≤ μ x * μ y` gives `μ (x * y) = 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Seminorm

variable {T : Type*} [CommRing T]

/-- A ring seminorm `μ` on `T` is a unital ultrametric minorant of `ν : T → ℝ` if it is
nonarchimedean, takes the value `1` at `1`, and is at most `ν` at every point. -/
def IsUltraMinorant (ν : T → ℝ) (μ : RingSeminorm T) : Prop :=
  IsNonarchimedean μ ∧ μ 1 = 1 ∧ ∀ x, μ x ≤ ν x

/-- A unital ultrametric minorant `μ` of `ν` is minimal if every unital ultrametric minorant of
`ν` which is at most `μ` at every point agrees with `μ`. -/
def IsMinimalUltraMinorant (ν : T → ℝ) (μ : RingSeminorm T) : Prop :=
  IsUltraMinorant ν μ ∧
    ∀ ρ : RingSeminorm T, IsUltraMinorant ν ρ → (∀ x, ρ x ≤ μ x) → ∀ x, μ x ≤ ρ x

/-- A nonempty family of unital ultrametric minorants of `ν`, any two of which are comparable at
every point, has a unital ultrametric minorant of `ν` below all its members: the pointwise
infimum. -/
theorem exists_isUltraMinorant_le_of_total {ν : T → ℝ} (c : Set (RingSeminorm T))
    (hc : ∀ μ ∈ c, IsUltraMinorant ν μ)
    (htot : ∀ μ ∈ c, ∀ ρ ∈ c, (∀ x, μ x ≤ ρ x) ∨ ∀ x, ρ x ≤ μ x)
    {μ₀ : RingSeminorm T} (h₀ : μ₀ ∈ c) :
    ∃ m : RingSeminorm T, IsUltraMinorant ν m ∧ ∀ ρ ∈ c, ∀ x, m x ≤ ρ x := by
  have : Nonempty c := ⟨⟨μ₀, h₀⟩⟩
  let g : T → ℝ := fun x => ⨅ μ : c, (μ : RingSeminorm T) x
  have hbdd : ∀ x, BddBelow (Set.range fun μ : c => (μ : RingSeminorm T) x) :=
    fun x => ⟨0, by rintro _ ⟨μ, rfl⟩; exact apply_nonneg _ x⟩
  have hle : ∀ ρ ∈ c, ∀ x, g x ≤ ρ x := fun ρ hρ x => ciInf_le (hbdd x) ⟨ρ, hρ⟩
  have hnn : ∀ x, 0 ≤ g x := fun x => le_ciInf fun μ => apply_nonneg _ x
  have hmin : ∀ μ ∈ c, ∀ ρ ∈ c, ∃ σ ∈ c, (∀ x, σ x ≤ μ x) ∧ ∀ x, σ x ≤ ρ x := by
    intro μ hμ ρ hρ
    rcases htot μ hμ ρ hρ with h | h
    · exact ⟨μ, hμ, fun x => le_rfl, h⟩
    · exact ⟨ρ, hρ, h, fun x => le_rfl⟩
  have hna : IsNonarchimedean g := by
    intro x y
    by_contra hxy
    obtain ⟨hx, hy⟩ := sup_lt_iff.1 (not_le.1 hxy)
    obtain ⟨⟨μ, hμ⟩, h1⟩ := exists_lt_of_ciInf_lt hx
    obtain ⟨⟨ρ, hρ⟩, h2⟩ := exists_lt_of_ciInf_lt hy
    obtain ⟨σ, hσ, hσμ, hσρ⟩ := hmin μ hμ ρ hρ
    have h3 : g (x + y) ≤ μ x ⊔ ρ y :=
      ((hle σ hσ (x + y)).trans ((hc σ hσ).1 x y)).trans (sup_le_sup (hσμ x) (hσρ y))
    exact lt_irrefl _ (h3.trans_lt (sup_lt_iff.2 ⟨h1, h2⟩))
  have hmul : ∀ x y, g (x * y) ≤ g x * g y := by
    intro x y
    show g (x * y) ≤ (⨅ μ : c, (μ : RingSeminorm T) x) * g y
    rw [Real.iInf_mul_of_nonneg (hnn y)]
    refine le_ciInf fun μ => ?_
    show g (x * y) ≤ (μ : RingSeminorm T) x * ⨅ ρ : c, (ρ : RingSeminorm T) y
    rw [Real.mul_iInf_of_nonneg (apply_nonneg _ x)]
    refine le_ciInf fun ρ => ?_
    obtain ⟨σ, hσ, hσμ, hσρ⟩ := hmin μ μ.2 ρ ρ.2
    calc g (x * y) ≤ σ (x * y) := hle σ hσ _
      _ ≤ σ x * σ y := map_mul_le_mul σ x y
      _ ≤ (μ : RingSeminorm T) x * (ρ : RingSeminorm T) y :=
        mul_le_mul (hσμ x) (hσρ y) (apply_nonneg σ y) (apply_nonneg _ x)
  have hone' : ∀ μ : c, (μ : RingSeminorm T) 1 = 1 := fun μ => (hc μ μ.2).2.1
  have hzero : g 0 = 0 := by simp only [g, map_zero, ciInf_const]
  have hone : g 1 = 1 := by simp only [g, hone', ciInf_const]
  have hneg : ∀ x, g (-x) = g x := fun x => by simp only [g, map_neg_eq_map]
  let m : RingSeminorm T :=
    { toFun := g
      map_zero' := hzero
      add_le' := fun x y => hna.add_le hnn
      neg' := hneg
      mul_le' := hmul }
  exact ⟨m, ⟨hna, hone, fun x => (hle μ₀ h₀ x).trans ((hc μ₀ h₀).2.2 x)⟩, hle⟩

/-- Below every unital ultrametric minorant `μ₀` of `ν` there is a minimal one. -/
theorem exists_isMinimalUltraMinorant_le {ν : T → ℝ} {μ₀ : RingSeminorm T}
    (h₀ : IsUltraMinorant ν μ₀) :
    ∃ μ : RingSeminorm T, IsMinimalUltraMinorant ν μ ∧ ∀ x, μ x ≤ μ₀ x := by
  let s : Set (T → ℝ) := {g | ∃ μ : RingSeminorm T, IsUltraMinorant ν μ ∧ ⇑μ = g}
  have hs : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ lb ∈ s, ∀ z ∈ c, lb ≤ z := by
    intro c hcs hch y hy
    obtain ⟨μ₁, h₁, rfl⟩ := hcs hy
    obtain ⟨m, hm, hlb⟩ := exists_isUltraMinorant_le_of_total
      {μ | IsUltraMinorant ν μ ∧ ⇑μ ∈ c} (fun μ hμ => hμ.1)
      (fun μ hμ ρ hρ => (hch.total hμ.2 hρ.2).symm) (μ₀ := μ₁) ⟨h₁, hy⟩
    refine ⟨m, ⟨m, hm, rfl⟩, fun z hz => ?_⟩
    obtain ⟨ρ, hρ, rfl⟩ := hcs hz
    exact hlb ρ ⟨hρ, hz⟩
  obtain ⟨g, hg, hmin⟩ := zorn_ge_nonempty₀ s hs ⇑μ₀ ⟨μ₀, h₀, rfl⟩
  obtain ⟨μ, hμ, rfl⟩ := hmin.prop
  exact ⟨μ, ⟨hμ, fun ρ hρ hle => hmin.2 (y := ⇑ρ) ⟨ρ, hρ, rfl⟩ hle⟩, hg⟩

namespace IsMinimalUltraMinorant

variable {ν : T → ℝ} {μ : RingSeminorm T}

/-- A unital ultrametric minorant of `ν` which is at most a minimal one agrees with it. -/
theorem eq_of_le (hμ : IsMinimalUltraMinorant ν μ) {ρ : RingSeminorm T}
    (hρ : IsUltraMinorant ν ρ) (hle : ∀ x, ρ x ≤ μ x) (x : T) : ρ x = μ x :=
  le_antisymm (hle x) (hμ.2 ρ hρ hle x)

/-- A minimal unital ultrametric minorant is power multiplicative, since it agrees with its
smoothing. -/
theorem isPowMul (hμ : IsMinimalUltraMinorant ν μ) : IsPowMul μ := by
  have h1 : μ 1 ≤ 1 := hμ.1.2.1.le
  have hs : IsUltraMinorant ν (smoothingSeminorm μ h1 hμ.1.1) := by
    refine ⟨isNonarchimedean_smoothingFun μ h1 hμ.1.1, ?_,
      fun x => (smoothingFun_le_self μ x).trans (hμ.1.2.2 x)⟩
    rw [smoothingSeminorm_apply_of_map_mul_eq_mul μ h1 hμ.1.1 fun y => by
      rw [one_mul, hμ.1.2.1, one_mul], hμ.1.2.1]
  have heq : smoothingFun μ = μ := funext (hμ.eq_of_le hs (smoothingFun_le_self μ))
  rw [← heq]
  exact isPowMul_smoothingFun μ h1

/-- A minimal unital ultrametric minorant is multiplicative. -/
theorem map_mul (hμ : IsMinimalUltraMinorant ν μ) (x y : T) : μ (x * y) = μ x * μ y := by
  by_cases hx : μ x = 0
  · rw [hx, zero_mul]
    exact le_antisymm ((map_mul_le_mul μ x y).trans_eq (by rw [hx, zero_mul]))
      (apply_nonneg μ _)
  have hpm := hμ.isPowMul
  have hc : IsUltraMinorant ν (seminormFromConst hx hpm) :=
    ⟨seminormFromConst_isNonarchimedean hx hpm hμ.1.1, seminormFromConst_one hx hpm,
      fun z => (seminormFromConst_le_seminorm hx hpm z).trans (hμ.1.2.2 z)⟩
  have heq : ∀ z, seminormFromConst' x μ z = μ z :=
    hμ.eq_of_le hc (seminormFromConst_le_seminorm hx hpm)
  have hxy := seminormFromConst_const_mul hx hpm y
  rwa [heq, heq, heq] at hxy

end IsMinimalUltraMinorant

/-- Below every unital ultrametric minorant `μ₀` of `ν` there is a multiplicative one. -/
theorem exists_isUltraMinorant_map_mul {ν : T → ℝ} {μ₀ : RingSeminorm T}
    (h₀ : IsUltraMinorant ν μ₀) :
    ∃ μ : RingSeminorm T, IsUltraMinorant ν μ ∧ (∀ x, μ x ≤ μ₀ x) ∧
      ∀ x y, μ (x * y) = μ x * μ y := by
  obtain ⟨μ, hμ, hle⟩ := exists_isMinimalUltraMinorant_le h₀
  exact ⟨μ, hμ.1, hle, hμ.map_mul⟩

/-- A nonarchimedean ring seminorm `ν` with `ν 1 = 1` dominates a multiplicative nonarchimedean
ring seminorm with value `1` at `1`. -/
theorem exists_map_mul_le_of_isNonarchimedean (ν : RingSeminorm T) (hna : IsNonarchimedean ν)
    (h1 : ν 1 = 1) :
    ∃ μ : RingSeminorm T, IsNonarchimedean μ ∧ μ 1 = 1 ∧ (∀ x, μ x ≤ ν x) ∧
      ∀ x y, μ (x * y) = μ x * μ y := by
  obtain ⟨μ, ⟨hμ, hμ1, -⟩, hle, hmul⟩ :=
    exists_isUltraMinorant_map_mul (ν := ν) (μ₀ := ν) ⟨hna, h1, fun _ => le_rfl⟩
  exact ⟨μ, hμ, hμ1, hle, hmul⟩

end Singularity.Seminorm
