/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete
import Singularity.Charts.Henselization

/-!
# Bounded derivations extend to the closure

Let `L` be a subfield of `Ω = HahnSeries ℝ κ` and let `D` be a derivation of `L` into `Ω` with
`|D g| c ≤ |g|` for a constant `c > 0`. Then `D` extends to a derivation of the closure `L̄`
(`Charts.limitClosure`) with the same bound.

## Main results

* `Charts.exists_derivation_limitClosure`: the extension.

## The proof

A point `x` of `L̄` is a limit of `a_n ∈ L`. The bound makes `D` Lipschitz, so `D a_n` is a
Cauchy sequence, with a limit `y` in `Ω` by the completeness of `Ω`, and `y` is a limit value at
`x`: `|y - D g| c ≤ |x - g|` for every `g ∈ L`. A limit value is unique, since then
`|y - y'| c ≤ |x - g|` for every `g ∈ L`. Sums and products of limit values are limit values of
sums and products, by the ultrametric inequality.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `a ≤ b` in `ℝ≥0` once `a ≤ max η b` for every `η > 0`. -/
private theorem le_of_forall_le_max' {a b : ℝ≥0} (h : ∀ η : ℝ≥0, 0 < η → a ≤ max η b) :
    a ≤ b := by
  by_contra hab
  obtain ⟨η, h1, h2⟩ := exists_between (not_le.1 hab)
  exact (h η (zero_le.trans_lt h1)).not_gt (max_lt h2 (h1.trans h2))

/-- The ultrametric bound for a sum, with a factor `c`. -/
theorem absVal_add_mul_le {a b : HahnSeries ℝ κ} {c X : ℝ≥0} (ha : absVal a * c ≤ X)
    (hb : absVal b * c ≤ X) : absVal (a + b) * c ≤ X := by
  rcases le_max_iff.1 (absVal.map_add a b) with h | h
  · exact (mul_le_mul' h le_rfl).trans ha
  · exact (mul_le_mul' h le_rfl).trans hb

/-- The ultrametric bound for a difference, with a factor `c`. -/
theorem absVal_sub_mul_le {a b : HahnSeries ℝ κ} {c X : ℝ≥0} (ha : absVal a * c ≤ X)
    (hb : absVal b * c ≤ X) : absVal (a - b) * c ≤ X := by
  rw [sub_eq_add_neg]
  exact absVal_add_mul_le ha (by rwa [Valuation.map_neg])

/-- The ultrametric bound for a difference. -/
theorem absVal_sub_le_max {a b : HahnSeries ℝ κ} {X : ℝ≥0} (ha : absVal a ≤ X)
    (hb : absVal b ≤ X) : absVal (a - b) ≤ X :=
  (absVal.map_sub a b).trans (max_le ha hb)

section Extension

variable {L : IntermediateField k (HahnSeries ℝ κ)} (D : Derivation k L (HahnSeries ℝ κ))

/-- `y` is the value at `x` of the extension of `D` with constant `c`: `|y - D g| c ≤ |x - g|`
for every `g ∈ L`. -/
private def IsLimitValue (c : ℝ≥0) (x y : HahnSeries ℝ κ) : Prop :=
  ∀ g : L, absVal (y - D g) * c ≤ absVal (x - (g : HahnSeries ℝ κ))

variable {D} {c : ℝ≥0}

/-- A limit value at a point of the closure is unique. -/
private theorem IsLimitValue.eq {x y y' : HahnSeries ℝ κ} (hx : x ∈ limitClosure L) (hc : 0 < c)
    (h : IsLimitValue D c x y) (h' : IsLimitValue D c x y') : y = y' := by
  have hle : absVal (y - y') * c ≤ 0 := le_of_forall_le_max' fun η hη => by
    obtain ⟨g, hg, hxg⟩ := hx η hη
    rw [← sub_sub_sub_cancel_right y y' (D ⟨g, hg⟩)]
    exact absVal_sub_mul_le ((h _).trans (le_max_of_le_left hxg.le))
      ((h' _).trans (le_max_of_le_left hxg.le))
  have h0 : absVal (y - y') = 0 :=
    (mul_eq_zero.1 (le_antisymm hle zero_le)).resolve_right hc.ne'
  exact sub_eq_zero.1 ((Valuation.zero_iff _).1 h0)

/-- A point of the closure has a limit value, by the completeness of `Ω`. -/
private theorem exists_isLimitValue (hc : 0 < c)
    (hD : ∀ g : L, absVal (D g) * c ≤ absVal (g : HahnSeries ℝ κ)) {x : HahnSeries ℝ κ}
    (hx : x ∈ limitClosure L) : ∃ y, IsLimitValue D c x y := by
  choose a ha hxa using fun n : ℕ => hx (1 / (n + 1)) (by positivity)
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → absVal (x - a n) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn => (hxa n).trans_le ((Nat.one_div_le_one_div hn).trans hN.le)⟩
  have hDa : ∀ i j, absVal (D ⟨a i, ha i⟩ - D ⟨a j, ha j⟩) * c ≤ absVal (a i - a j) :=
    fun i j => by rw [← map_sub]; exact hD _
  obtain ⟨y, hy⟩ := exists_limit_absVal (fun n => D ⟨a n, ha n⟩) fun ε hε => by
    obtain ⟨N, hN⟩ := hsmall (ε * c) (mul_pos hε hc)
    refine ⟨N, fun i j hi hj => lt_of_mul_lt_mul_right ((hDa i j).trans_lt ?_) zero_le⟩
    rw [← sub_sub_sub_cancel_left (a j) (a i) x]
    exact (absVal.map_sub _ _).trans_lt (max_lt (hN j hj) (hN i hi))
  refine ⟨y, fun g => le_of_forall_le_max' fun η hη => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hsmall η hη
  obtain ⟨N₂, hN₂⟩ := hy (η / c) (div_pos hη hc)
  set n := max N₁ N₂
  rw [← sub_add_sub_cancel y (D ⟨a n, ha n⟩) (D g)]
  refine absVal_add_mul_le ?_ ?_
  · rw [absVal.map_sub_swap]
    exact le_max_of_le_left ((lt_div_iff₀ hc).1 (hN₂ n (le_max_right _ _))).le
  · rw [← map_sub]
    refine (hD _).trans ?_
    rw [show ((⟨a n, ha n⟩ - g : L) : HahnSeries ℝ κ) = (x - g) - (x - a n) by
      push_cast; ring]
    exact absVal_sub_le_max (le_max_right _ _) (le_max_of_le_left (hN₁ n (le_max_left _ _)).le)

/-- The values of `D` are limit values on `L`. -/
private theorem isLimitValue_self (hD : ∀ g : L, absVal (D g) * c ≤ absVal (g : HahnSeries ℝ κ))
    (g : L) : IsLimitValue D c g (D g) := fun g' => by
  rw [← map_sub]; exact hD _

private theorem IsLimitValue.add {x x' y y' : HahnSeries ℝ κ} (hx : x ∈ limitClosure L)
    (h : IsLimitValue D c x y) (h' : IsLimitValue D c x' y') :
    IsLimitValue D c (x + x') (y + y') := fun g => le_of_forall_le_max' fun η hη => by
  obtain ⟨g₁, hg₁, hxg⟩ := hx η hη
  rw [show y + y' - D g = (y - D ⟨g₁, hg₁⟩) + (y' - D (g - ⟨g₁, hg₁⟩)) by rw [map_sub]; ring]
  refine absVal_add_mul_le ((h _).trans (le_max_of_le_left hxg.le)) ((h' _).trans ?_)
  rw [show x' - ((g - ⟨g₁, hg₁⟩ : L) : HahnSeries ℝ κ) = (x + x' - g) - (x - g₁) by
    push_cast; ring]
  exact absVal_sub_le_max (le_max_right _ _) (le_max_of_le_left hxg.le)

private theorem IsLimitValue.mul (hD : ∀ g : L, absVal (D g) * c ≤ absVal (g : HahnSeries ℝ κ))
    {x x' y y' : HahnSeries ℝ κ} (hx : x ∈ limitClosure L) (hx' : x' ∈ limitClosure L)
    (h : IsLimitValue D c x y) (h' : IsLimitValue D c x' y') :
    IsLimitValue D c (x * x') (x * y' + x' * y) := fun g => le_of_forall_le_max' fun η hη => by
  set M : ℝ≥0 := max (max (absVal x) (absVal x')) 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ : ℝ≥0 := min 1 (η / M)
  have hδ : 0 < δ := lt_min one_pos (div_pos hη hM)
  have hMδ : M * δ ≤ η := by
    rw [mul_comm]; exact (le_div_iff₀ hM).1 (min_le_right _ _)
  obtain ⟨g₁, hg₁, hxg⟩ := hx δ hδ
  obtain ⟨g₂, hg₂, hxg'⟩ := hx' δ hδ
  have hxM : absVal x ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hxM' : absVal x' ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hgM : ∀ {z g' : HahnSeries ℝ κ}, absVal z ≤ M → absVal (z - g') < δ → absVal g' ≤ M :=
    fun {z g'} hz hzg => by
      rw [show g' = z - (z - g') by ring]
      exact absVal_sub_le_max hz (hzg.le.trans ((min_le_left _ _).trans (le_max_right _ _)))
  have hg₁M := hgM hxM hxg
  have hg₂M := hgM hxM' hxg'
  set G₁ : L := ⟨g₁, hg₁⟩
  set G₂ : L := ⟨g₂, hg₂⟩
  have hDg : D g = g₁ * D G₂ + g₂ * D G₁ + D (g - G₁ * G₂) := by
    rw [map_sub, Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply]
    ring
  rw [hDg, show x * y' + x' * y - (g₁ * D G₂ + g₂ * D G₁ + D (g - G₁ * G₂)) =
      x * (y' - D G₂) + (x - g₁) * D G₂ + x' * (y - D G₁) + (x' - g₂) * D G₁ -
        D (g - G₁ * G₂) by ring]
  have t₁ : ∀ {z w w' : HahnSeries ℝ κ}, absVal z ≤ M → absVal w * c ≤ absVal w' →
      absVal w' < δ → absVal (z * w) * c ≤ max η (absVal (x * x' - (g : HahnSeries ℝ κ))) :=
    fun {z w w'} hz hw hw' => by
      rw [map_mul, mul_assoc]
      exact le_max_of_le_left ((mul_le_mul' hz (hw.trans hw'.le)).trans hMδ)
  have t₂ : ∀ {z w : HahnSeries ℝ κ}, absVal z < δ → absVal w * c ≤ M →
      absVal (z * w) * c ≤ max η (absVal (x * x' - (g : HahnSeries ℝ κ))) := fun {z w} hz hw => by
    rw [map_mul, mul_assoc]
    exact le_max_of_le_left ((mul_le_mul' hz.le hw).trans ((mul_comm δ M).trans_le hMδ))
  refine absVal_sub_mul_le (absVal_add_mul_le (absVal_add_mul_le (absVal_add_mul_le
    (t₁ hxM (h' G₂) hxg') (t₂ hxg ((hD G₂).trans hg₂M))) (t₁ hxM' (h G₁) hxg))
    (t₂ hxg' ((hD G₁).trans hg₁M))) ((hD _).trans ?_)
  rw [show ((g - G₁ * G₂ : L) : HahnSeries ℝ κ) =
      (x * (x' - g₂) + g₂ * (x - g₁)) - (x * x' - g) by push_cast; ring]
  refine absVal_sub_le_max (le_max_of_le_left ?_) (le_max_right _ _)
  refine (absVal.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul' hxM hxg'.le).trans hMδ
  · exact (mul_le_mul' hg₂M hxg.le).trans hMδ

/-- **Extension to the closure.** A derivation `D` of `L` into `Ω` with `|D g| c ≤ |g|`, `c > 0`,
extends to a derivation of the closure `L̄` with the same bound. -/
theorem exists_derivation_limitClosure (D : Derivation k L (HahnSeries ℝ κ)) (hc : 0 < c)
    (hD : ∀ g : L, absVal (D g) * c ≤ absVal (g : HahnSeries ℝ κ)) :
    ∃ D' : Derivation k (limitClosure L) (HahnSeries ℝ κ),
      (∀ g : L, D' (IntermediateField.inclusion (le_limitClosure L) g) = D g) ∧
      ∀ g : limitClosure L, absVal (D' g) * c ≤ absVal (g : HahnSeries ℝ κ) := by
  choose f hf using fun x : limitClosure L => exists_isLimitValue hc hD x.2
  have hu : ∀ (x : limitClosure L) y, IsLimitValue D c x y → f x = y :=
    fun x y h => (hf x).eq x.2 hc h
  have hmul : ∀ a b : limitClosure L, f (a * b) = (a : HahnSeries ℝ κ) * f b + b * f a :=
    fun a b => hu _ _ ((hf a).mul hD a.2 b.2 (hf b))
  let D₁ : limitClosure L →ₗ[k] HahnSeries ℝ κ :=
    { toFun := f
      map_add' := fun a b => hu _ _ ((hf a).add a.2 (hf b))
      map_smul' := fun r a => by
        have h0 := isLimitValue_self hD (algebraMap k L r)
        rw [Derivation.map_algebraMap] at h0
        have := h0.mul hD (le_limitClosure L (algebraMap k L r).2) a.2 (hf a)
        refine hu _ _ ?_
        convert this using 1
        · simp [Algebra.smul_def]
        · simp [Algebra.smul_def] }
  refine ⟨Derivation.mk' D₁ ?_, fun g => hu _ _ (isLimitValue_self hD g),
    fun g => by show absVal (f g) * c ≤ _; simpa using hf g 0⟩
  intro a b
  change f (a * b) = a • f b + b • f a
  rw [hmul, Algebra.smul_def, Algebra.smul_def]
  rfl

end Extension

end Singularity.Charts
