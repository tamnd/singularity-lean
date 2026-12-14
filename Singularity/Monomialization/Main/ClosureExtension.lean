/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete
import Singularity.Monomialization.Basic.Setting

/-!
# Bounded derivations extend to the closure

Step 2 of the proof of Theorem 17.1.6 of Volume 10 of the handbook. Let `F ⊆ E` be subfields of `Ω` such that every element of `E` is a limit of elements of `F`, and let `D : F → Ω` be a `k`-derivation with `|D f| ≤ B |f|` for all `f ∈ F`. Then `D` extends to a `k`-derivation `D' : E → Ω` with `|D' e| ≤ B |e|` for all `e ∈ E`.

The book says that `D` is uniformly continuous and that `Ω` is complete. Here the value of `D'` at `e` is described by inequalities: it is the element `z` with `|z - D f| ≤ B |e - f|` for every `f ∈ F` (`IsBoundedValue`). Such a `z` is unique because `F` approximates `e`. It exists because the values `D f_n` along a sequence `f_n → e` form a Cauchy sequence, which has a limit by Theorem 5.1.5(b) (`Charts.exists_limit_absVal`). The values add and satisfy the Leibniz rule, so they form a derivation.

## Main definitions

* `IsBoundedValue D B e z`: `|z - D f| ≤ B |e - f|` for every `f ∈ F`.

## Main results

* `IsBoundedValue.unique`, `exists_isBoundedValue`: the value exists and is unique.
* `IsBoundedValue.add`, `IsBoundedValue.smul`, `IsBoundedValue.mul`: the values are additive, `k`-linear and satisfy the Leibniz rule.
* `exists_derivation_extension_of_approx`: Step 2 of Theorem 17.1.6, a bounded derivation of `F` extends to every subfield `E ⊇ F` whose elements are limits of elements of `F`, with the same bound.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)}

/-- `a ≤ b` if `a ≤ max γ b` for every `γ > 0`. -/
theorem le_of_forall_pos_le_max {a b : ℝ≥0} (h : ∀ γ : ℝ≥0, 0 < γ → a ≤ max γ b) : a ≤ b := by
  by_contra hlt
  obtain ⟨c, hbc, hca⟩ := exists_between (not_le.1 hlt)
  have h' := h c (lt_of_le_of_lt zero_le hbc)
  rw [max_eq_left hbc.le] at h'
  exact hca.not_ge h'

/-- The value `z` at `e ∈ Ω` of the continuous extension of `D : F → Ω`, a derivation with `|D f| ≤ B |f|`: `|z - D f| ≤ B |e - f|` for every `f ∈ F`. -/
abbrev IsBoundedValue (D : Derivation k F (HahnSeries ℝ κ)) (B : ℝ≥0) (e z : HahnSeries ℝ κ) :
    Prop :=
  ∀ f : F, absVal (z - D f) ≤ B * absVal (e - (f : HahnSeries ℝ κ))

variable {D : Derivation k F (HahnSeries ℝ κ)} {B : ℝ≥0}

/-- The Leibniz rule of `D` with values in `Ω`. -/
theorem derivation_mul_eq (D : Derivation k F (HahnSeries ℝ κ)) (a b : F) :
    D (a * b) = (a : HahnSeries ℝ κ) * D b + (b : HahnSeries ℝ κ) * D a := by
  rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
    IntermediateField.algebraMap_apply]

/-- For `e` approximated by `F` and `γ > 0` there is `f ∈ F` with `|e - f| < η` and `B |e - f| < γ`. -/
theorem exists_approx_mul_lt {e : HahnSeries ℝ κ}
    (he : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e - (f : HahnSeries ℝ κ)) < ε) (B : ℝ≥0)
    {γ η : ℝ≥0} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ f : F, absVal (e - (f : HahnSeries ℝ κ)) ≤ η ∧ B * absVal (e - (f : HahnSeries ℝ κ)) < γ := by
  obtain ⟨f, hf⟩ := he (min η (γ / (B + 1))) (lt_min hη (div_pos hγ (by positivity)))
  refine ⟨f, hf.le.trans (min_le_left _ _), ?_⟩
  calc B * absVal (e - (f : HahnSeries ℝ κ)) ≤ B * (γ / (B + 1)) :=
        mul_le_mul_right (hf.le.trans (min_le_right _ _)) _
    _ < γ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      calc B * γ < B * γ + γ := lt_add_of_pos_right _ hγ
        _ = γ * (B + 1) := by ring

/-- The value of the extension at an element of `F` is the value of `D`. -/
theorem isBoundedValue_coe (hB : ∀ f : F, absVal (D f) ≤ B * absVal (f : HahnSeries ℝ κ))
    (f₀ : F) : IsBoundedValue D B f₀ (D f₀) := fun f => by
  have h := hB (f₀ - f)
  rwa [map_sub, AddSubgroupClass.coe_sub] at h

/-- The value of the extension is unique. -/
theorem IsBoundedValue.unique {e z z' : HahnSeries ℝ κ}
    (he : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e - (f : HahnSeries ℝ κ)) < ε)
    (hz : IsBoundedValue D B e z)
    (hz' : IsBoundedValue D B e z') : z = z' := by
  by_contra hne
  have hpos : 0 < absVal (z - z') := (Valuation.pos_iff _).2 (sub_ne_zero.2 hne)
  obtain ⟨f, -, hf⟩ := exists_approx_mul_lt he B hpos one_pos
  have e1 : z - z' = (z - D f) - (z' - D f) := by ring
  have h := Valuation.map_sub absVal (z - D f) (z' - D f)
  rw [← e1] at h
  exact (h.trans (max_le (hz f) (hz' f))).not_gt hf

/-- The value of the extension exists, since `Ω` is complete (Theorem 5.1.5(b)). -/
theorem exists_isBoundedValue (hB : ∀ f : F, absVal (D f) ≤ B * absVal (f : HahnSeries ℝ κ))
    {e : HahnSeries ℝ κ} (he : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e - (f : HahnSeries ℝ κ)) < ε) :
    ∃ z, IsBoundedValue D B e z := by
  have hn : ∀ n : ℕ, (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := fun n => by positivity
  choose g _ hg using fun n : ℕ => exists_approx_mul_lt he B (hn n) one_pos
  have hmono : ∀ {N i : ℕ}, N ≤ i → (1 : ℝ≥0) / ((i : ℝ≥0) + 1) ≤ 1 / ((N : ℝ≥0) + 1) :=
    fun h => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have hDg : ∀ i j, absVal (D (g i) - D (g j)) ≤
      max (B * absVal (e - (g i : HahnSeries ℝ κ))) (B * absVal (e - (g j : HahnSeries ℝ κ))) := by
    intro i j
    have h := hB (g i - g j)
    rw [map_sub, AddSubgroupClass.coe_sub] at h
    have e1 : (g i : HahnSeries ℝ κ) - g j = -(e - g i) + (e - g j) := by ring
    refine h.trans ?_
    rw [e1, ← mul_max]
    refine mul_le_mul_right ((Valuation.map_add absVal _ _).trans ?_) _
    rw [Valuation.map_neg]
  obtain ⟨z, hz⟩ := exists_limit_absVal (fun n => D (g n)) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun i j hi hj => (hDg i j).trans_lt (max_lt ?_ ?_)⟩
    · exact ((hg i).trans_le (hmono hi)).trans hN
    · exact ((hg j).trans_le (hmono hj)).trans hN
  refine ⟨z, fun f => le_of_forall_pos_le_max fun γ hγ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hγ
  obtain ⟨N₂, hN₂⟩ := hz γ hγ
  set n := max N₁ N₂
  have h1 : absVal (z - D (g n)) ≤ γ := by
    rw [Valuation.map_sub_swap]
    exact (hN₂ n (le_max_right _ _)).le
  have h2 : absVal (D (g n) - D f) ≤ max γ (B * absVal (e - (f : HahnSeries ℝ κ))) := by
    have h := hB (g n - f)
    rw [map_sub, AddSubgroupClass.coe_sub] at h
    have e1 : (g n : HahnSeries ℝ κ) - f = -(e - g n) + (e - f) := by ring
    refine h.trans ?_
    rw [e1]
    refine (mul_le_mul_right (Valuation.map_add absVal _ _) _).trans ?_
    rw [mul_max, Valuation.map_neg]
    exact max_le_max (((hg n).trans_le (hmono (le_max_left _ _))).trans hN₁).le le_rfl
  have e1 : z - D f = (z - D (g n)) + (D (g n) - D f) := by ring
  rw [e1]
  exact (Valuation.map_add absVal _ _).trans (max_le (h1.trans (le_max_left _ _)) h2)

/-- The values of the extension add. -/
theorem IsBoundedValue.add {e₁ e₂ z₁ z₂ : HahnSeries ℝ κ}
    (he₁ : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e₁ - (f : HahnSeries ℝ κ)) < ε)
    (he₂ : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e₂ - (f : HahnSeries ℝ κ)) < ε)
    (hB : ∀ f : F, absVal (D f) ≤ B * absVal (f : HahnSeries ℝ κ))
    (h₁ : IsBoundedValue D B e₁ z₁) (h₂ : IsBoundedValue D B e₂ z₂) :
    IsBoundedValue D B (e₁ + e₂) (z₁ + z₂) := fun f => le_of_forall_pos_le_max fun γ hγ => by
  obtain ⟨f₁, -, hf₁⟩ := exists_approx_mul_lt he₁ B hγ one_pos
  obtain ⟨f₂, -, hf₂⟩ := exists_approx_mul_lt he₂ B hγ one_pos
  have h3 := hB (f₁ + f₂ - f)
  rw [map_sub, map_add, AddSubgroupClass.coe_sub, AddMemClass.coe_add] at h3
  have e1 : z₁ + z₂ - D f = (z₁ - D f₁) + (z₂ - D f₂) + (D f₁ + D f₂ - D f) := by ring
  have e2 : (f₁ : HahnSeries ℝ κ) + f₂ - f = (e₁ + e₂ - f) + (-(e₁ - f₁) + -(e₂ - f₂)) := by ring
  rw [e2] at h3
  have h4 : absVal (D f₁ + D f₂ - D f) ≤ max γ (B * absVal (e₁ + e₂ - (f : HahnSeries ℝ κ))) := by
    refine h3.trans ?_
    refine (mul_le_mul_right (Valuation.map_add absVal _ _) _).trans ?_
    rw [mul_max]
    refine max_le (le_max_right _ _) (le_max_of_le_left ?_)
    refine (mul_le_mul_right (Valuation.map_add absVal _ _) _).trans ?_
    rw [mul_max, Valuation.map_neg, Valuation.map_neg]
    exact max_le hf₁.le hf₂.le
  rw [e1]
  refine (Valuation.map_add absVal _ _).trans (max_le ?_ h4)
  refine (Valuation.map_add absVal _ _).trans (max_le ?_ ?_)
  · exact le_max_of_le_left ((h₁ f₁).trans hf₁.le)
  · exact le_max_of_le_left ((h₂ f₂).trans hf₂.le)

/-- The ultrametric inequality in the form used below. -/
theorem absVal_add_le_of_le {x y : HahnSeries ℝ κ} {c : ℝ≥0} (hx : absVal x ≤ c)
    (hy : absVal y ≤ c) : absVal (x + y) ≤ c :=
  (Valuation.map_add absVal x y).trans (max_le hx hy)

/-- The values of the extension satisfy the Leibniz rule. -/
theorem IsBoundedValue.mul {e₁ e₂ z₁ z₂ : HahnSeries ℝ κ}
    (he₁ : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e₁ - (f : HahnSeries ℝ κ)) < ε)
    (he₂ : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e₂ - (f : HahnSeries ℝ κ)) < ε)
    (hB : ∀ f : F, absVal (D f) ≤ B * absVal (f : HahnSeries ℝ κ))
    (h₁ : IsBoundedValue D B e₁ z₁) (h₂ : IsBoundedValue D B e₂ z₂) :
    IsBoundedValue D B (e₁ * e₂) (e₁ * z₂ + e₂ * z₁) := fun f =>
  le_of_forall_pos_le_max fun γ hγ => by
  obtain ⟨K, hK1, hKe₁, hKe₂, hKz₁, hKz₂⟩ : ∃ K : ℝ≥0, 1 ≤ K ∧ absVal e₁ ≤ K ∧ absVal e₂ ≤ K ∧
      absVal z₁ ≤ K ∧ absVal z₂ ≤ K :=
    ⟨absVal e₁ + absVal e₂ + absVal z₁ + absVal z₂ + 1, le_add_self,
      le_add_right (le_add_right (le_add_right (le_add_right le_rfl))),
      le_add_right (le_add_right (le_add_right le_add_self)),
      le_add_right (le_add_right le_add_self),
      le_add_right le_add_self⟩
  have hM : 0 < (B + 1) * K := mul_pos (by positivity) (zero_lt_one.trans_le hK1)
  obtain ⟨η, hη, hη1, hηγ⟩ : ∃ η : ℝ≥0, 0 < η ∧ η ≤ 1 ∧ (B + 1) * K * η ≤ γ :=
    ⟨min 1 (γ / ((B + 1) * K)), lt_min one_pos (div_pos hγ hM), min_le_left _ _,
      (mul_le_mul_right (min_le_right _ _) _).trans_eq (by field_simp)⟩
  obtain ⟨f₁, hf₁⟩ := he₁ η hη
  obtain ⟨f₂, hf₂⟩ := he₂ η hη
  have hBη : ∀ c : ℝ≥0, c ≤ η → B * c ≤ (B + 1) * η := fun c hc => mul_le_mul' le_self_add hc
  have hz₁ : absVal (z₁ - D f₁) ≤ (B + 1) * η := (h₁ f₁).trans (hBη _ hf₁.le)
  have hz₂ : absVal (z₂ - D f₂) ≤ (B + 1) * η := (h₂ f₂).trans (hBη _ hf₂.le)
  have hDf : ∀ {z : HahnSeries ℝ κ} {g : F}, absVal z ≤ K → absVal (z - D g) ≤ (B + 1) * η →
      absVal (D g) ≤ (B + 1) * K := fun {z g} hz hzg => by
    have e1 : D g = z - (z - D g) := by ring
    rw [e1]
    refine (Valuation.map_sub absVal _ _).trans (max_le ?_ ?_)
    · exact hz.trans (le_mul_of_one_le_left zero_le le_add_self)
    · exact hzg.trans (mul_le_mul_right (hη1.trans hK1) _)
  have hDf₁ := hDf hKz₁ hz₁
  have hDf₂ := hDf hKz₂ hz₂
  have hf₂K : absVal (f₂ : HahnSeries ℝ κ) ≤ K := by
    have e1 : (f₂ : HahnSeries ℝ κ) = e₂ - (e₂ - f₂) := by ring
    rw [e1]
    exact (Valuation.map_sub absVal _ _).trans (max_le hKe₂ (hf₂.le.trans (hη1.trans hK1)))
  have hA : absVal (e₁ * z₂ + e₂ * z₁ - D (f₁ * f₂)) ≤ γ := by
    have e1 : e₁ * z₂ + e₂ * z₁ - D (f₁ * f₂) = (e₁ * (z₂ - D f₂) + (e₁ - f₁) * D f₂) +
        (e₂ * (z₁ - D f₁) + (e₂ - f₂) * D f₁) := by
      rw [derivation_mul_eq]
      ring
    rw [e1]
    refine absVal_add_le_of_le (absVal_add_le_of_le ?_ ?_) (absVal_add_le_of_le ?_ ?_) <;>
      rw [map_mul] <;> refine le_trans ?_ hηγ
    · exact (mul_le_mul' hKe₁ hz₂).trans_eq (by ring)
    · exact (mul_le_mul' hf₁.le hDf₂).trans_eq (by ring)
    · exact (mul_le_mul' hKe₂ hz₁).trans_eq (by ring)
    · exact (mul_le_mul' hf₂.le hDf₁).trans_eq (by ring)
  have hP : B * absVal ((f₁ : HahnSeries ℝ κ) * (f₂ : HahnSeries ℝ κ) - e₁ * e₂) ≤ γ := by
    have e1 : (f₁ : HahnSeries ℝ κ) * (f₂ : HahnSeries ℝ κ) - e₁ * e₂ = -(e₁ * (e₂ - f₂)) +
        -((e₁ - f₁) * (f₂ : HahnSeries ℝ κ)) := by
      ring
    rw [e1]
    refine (mul_le_mul_right (Valuation.map_add absVal _ _) _).trans ?_
    rw [mul_max, Valuation.map_neg, Valuation.map_neg, map_mul, map_mul]
    refine max_le (le_trans ?_ hηγ) (le_trans ?_ hηγ)
    · exact (mul_le_mul' (le_self_add : B ≤ B + 1) (mul_le_mul' hKe₁ hf₂.le)).trans_eq (by ring)
    · exact (mul_le_mul' (le_self_add : B ≤ B + 1) (mul_le_mul' hf₁.le hf₂K)).trans_eq (by ring)
  have hR : absVal (D (f₁ * f₂) - D f) ≤ max γ (B * absVal (e₁ * e₂ - (f : HahnSeries ℝ κ))) := by
    have h := hB (f₁ * f₂ - f)
    rw [map_sub, AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at h
    have e1 : (f₁ : HahnSeries ℝ κ) * (f₂ : HahnSeries ℝ κ) - f =
        ((f₁ : HahnSeries ℝ κ) * (f₂ : HahnSeries ℝ κ) - e₁ * e₂) +
        (e₁ * e₂ - f) := by ring
    rw [e1] at h
    refine h.trans ((mul_le_mul_right (Valuation.map_add absVal _ _) _).trans ?_)
    rw [mul_max]
    exact max_le_max hP le_rfl
  have e1 : e₁ * z₂ + e₂ * z₁ - D f =
      (e₁ * z₂ + e₂ * z₁ - D (f₁ * f₂)) + (D (f₁ * f₂) - D f) := by ring
  rw [e1]
  exact absVal_add_le_of_le (hA.trans (le_max_left _ _)) hR

/-- The values of the extension commute with scalars from `k`. -/
theorem IsBoundedValue.smul {e z : HahnSeries ℝ κ}
    (he : ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e - (f : HahnSeries ℝ κ)) < ε)
    (hB : ∀ f : F, absVal (D f) ≤ B * absVal (f : HahnSeries ℝ κ)) (h : IsBoundedValue D B e z)
    (c : k) : IsBoundedValue D B (c • e) (c • z) := by
  have hc := (isBoundedValue_coe hB (algebraMap k F c)).mul
    (fun ε hε => ⟨algebraMap k F c, by rwa [sub_self, map_zero]⟩) he hB h
  rw [Derivation.map_algebraMap, mul_zero, add_zero] at hc
  rw [Algebra.smul_def, Algebra.smul_def]
  exact hc

/-- Step 2 of the proof of Theorem 17.1.6: a `k`-derivation `D : F → Ω` with `|D f| ≤ B |f|` extends to a `k`-derivation `D' : E → Ω` with `|D' e| ≤ B |e|`, for every subfield `E ⊇ F` of `Ω` whose elements are limits of elements of `F`. -/
theorem exists_derivation_extension_of_approx {E : IntermediateField k (HahnSeries ℝ κ)}
    (hFE : F ≤ E)
    (hdense : ∀ e ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ f : F, absVal (e - (f : HahnSeries ℝ κ)) < ε)
    (hB : ∀ f : F, absVal (D f) ≤ B * absVal (f : HahnSeries ℝ κ)) :
    ∃ D' : Derivation k E (HahnSeries ℝ κ),
      (∀ f : F, D' (IntermediateField.inclusion hFE f) = D f) ∧
        ∀ e : E, absVal (D' e) ≤ B * absVal (e : HahnSeries ℝ κ) := by
  choose v hv using fun e : E => exists_isBoundedValue hB (hdense e e.2)
  have hu : ∀ (e : E) z, IsBoundedValue D B e z → v e = z := fun e z hz =>
    IsBoundedValue.unique (hdense e e.2) (hv e) hz
  let L : E →ₗ[k] HahnSeries ℝ κ :=
    { toFun := v
      map_add' := fun a b => hu (a + b) _ ((hv a).add (hdense a a.2) (hdense b b.2) hB (hv b))
      map_smul' := fun c a => hu (c • a) _ ((hv a).smul (hdense a a.2) hB c) }
  refine ⟨Derivation.mk' L fun a b => hu (a * b) _ ?_, fun f => hu _ _ (isBoundedValue_coe hB f),
    fun e => ?_⟩
  · rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply]
    exact (hv a).mul (hdense a a.2) (hdense b b.2) hB (hv b)
  · have h := hv e 0
    rwa [map_zero, sub_zero, ZeroMemClass.coe_zero, sub_zero] at h

end Singularity.Monomialization
