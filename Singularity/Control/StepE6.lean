/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricLink
import Singularity.Scheme.ToricRegular

/-!
# The step on `E6`: the toric surface of `(x², y³)`

This file proves the first part of Example 9.3.9 of Volume 10 of the handbook, on the charts. On `(𝔸², (x y))` let `J = (x², y³)`. The step `step(𝒪, J)` is the normalized blowup of `J`, the toric surface whose fan subdivides the positive quadrant by the ray `(3, 2)`, with the cones `σ₁ = ⟨(1, 0), (3, 2)⟩` and `σ₂ = ⟨(3, 2), (0, 1)⟩`. The identification of the normalized blowup with this toric surface is not formalized; we work on the two charts `U_{σ_i} = Spec k[S_{σ_i}]`.

* On `σ₁` the exponent `(2, -3)` lies in `S_{σ₁}`, so `x² = y³ χ^(2, -3)` and `J = (y³)` on this chart. On `σ₂` the exponent `(-2, 3)` lies in `S_{σ₂}`, so `J = (x²)`. So `J` is principal on both charts.
* Neither cone is regular. For a regular cone `σ` of dimension `2` without units, `k[S_σ]` is regular, and the count of Proposition 6.4.4(4) (`Singularity.Toric.card_add_le`) bounds the number of irreducible elements of `S_σ` by `2`. A linear form `c` that is positive on `S_σ ∖ 0` and takes the value `1` on given elements makes them irreducible. For `σ₁` the form `2a + b` takes the value `1` on `(0, 1)`, `(1, -1)` and `(2, -3)`, the generators `u`, `t`, `v` of the `A_1` chart `k[u, t, v] / (t² - u v)`; for `σ₂` the form `a + b` takes the value `1` on `(1, 0)`, `(0, 1)`, `(-1, 2)` and `(-2, 3)`, the generators of the cone over the twisted cubic.

## Main results

* `StepE6.mem_monoid_pair`, `StepE6.not_isRegular_of_weight`, `StepE6.isRegular_cone_pair`, `StepE6.span_pair_eq`: cones of `ℝ²` spanned by two vectors, a test for non-regularity, and principal monomial ideals.
* `StepE6.sigmaOne`, `StepE6.sigmaTwo`: the two cones of `step(𝒪, J)`.
* `StepE6.span_J_sigmaOne`, `StepE6.span_J_sigmaTwo`: `J = (y³)` on `U_{σ₁}` and `J = (x²)` on `U_{σ₂}`.
* `StepE6.not_isRegular_sigmaOne`, `StepE6.not_isRegular_sigmaTwo`: the two charts are not regular.

The vertex `P₂` of `U_{σ₂}` is in `Control/StepE6Vertex.lean` and the second step in `Control/StepE6Second.lean`.
-/

open IsLocalRing
open scoped Matrix

universe u

namespace Singularity

namespace StepE6

open Toric

section General

variable {r : ℕ}

/-- The monoid of the cone spanned by two vectors of `ℤ²`: `m ∈ S_σ` if and only if `m` pairs nonnegatively with both. -/
theorem mem_monoid_pair {v w m : Fin 2 → ℤ} :
    m ∈ monoid (cone {v, w}) ↔ 0 ≤ m 0 * v 0 + m 1 * v 1 ∧ 0 ≤ m 0 * w 0 + m 1 * w 1 := by
  rw [mem_monoid_cone_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, dotProduct,
    Fin.sum_univ_two]

/-- A rational polyhedral cone in `ℝ²` whose monoid contains `(1, 0)` and `(0, 1)` contains no line. -/
theorem isToricCone_of_mem {σ : PointedCone ℝ (Fin 2 → ℝ)} (hσ : IsRationalPolyhedral σ)
    (h0 : ![1, 0] ∈ monoid σ) (h1 : ![0, 1] ∈ monoid σ) : IsToricCone σ := by
  refine ⟨hσ, fun u hu hnu => ?_⟩
  have key : ∀ m : Fin 2 → ℤ, m ∈ monoid σ → toReal m ⬝ᵥ u = 0 := fun m hm =>
    le_antisymm (by have h := hm (-u) hnu; rwa [dotProduct_neg, neg_nonneg] at h) (hm u hu)
  have e0 := key _ h0
  have e1 := key _ h1
  funext i
  fin_cases i
  · simpa [toReal, dotProduct, Fin.sum_univ_two] using e0
  · simpa [toReal, dotProduct, Fin.sum_univ_two] using e1

/-- A regular cone has few irreducible elements. Let `c` be an integral linear form that is nonnegative on `S_σ` and vanishes only at `0`. If more than `r` elements of `S_σ` take the value `1` at `c`, then `σ` is not regular. Such elements are irreducible, `S_σ` has no units but `0`, and for `σ` regular the count of Proposition 6.4.4(4) (`Singularity.Toric.card_add_le`) allows at most `r` irreducible elements. -/
theorem not_isRegular_of_weight {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ)
    (c : Fin r → ℤ) (hc : ∀ m ∈ monoid σ, 0 ≤ m ⬝ᵥ c)
    (hc0 : ∀ m ∈ monoid σ, m ⬝ᵥ c = 0 → m = 0) (F : Finset (Fin r → ℤ))
    (hF : ∀ h ∈ F, h ∈ monoid σ ∧ h ⬝ᵥ c = 1) (hr : r < F.card) : ¬ Toric.IsRegular σ := by
  intro hreg
  have := hreg.isRegularRing_toricRing ℚ
  have hL : ∀ m ∈ unitLattice σ, m = 0 := fun m hm =>
    hc0 m hm.1 (le_antisymm (by
      have h := hc (-m) hm.2
      rwa [neg_dotProduct, neg_nonneg] at h) (hc m hm.1))
  have : Subsingleton (unitLattice σ).toIntSubmodule :=
    ⟨fun a b => Subtype.ext ((hL _ (mem_toIntSubmodule_unitLattice.1 a.2)).trans
      (hL _ (mem_toIntSubmodule_unitLattice.1 b.2)).symm)⟩
  have hirr : IsIrredSystem σ F := by
    refine ⟨fun h hh => ⟨(hF h hh).1, fun hL' => ?_, fun a ha b hb hab => ?_⟩,
      fun h _ h' _ hd => sub_eq_zero.mp (hL _ hd)⟩
    · have h1 := (hF h hh).2
      rw [hL h hL', zero_dotProduct] at h1
      exact zero_ne_one h1
    · have h1 := (hF h hh).2
      rw [← hab, add_dotProduct] at h1
      have ha' := hc a ha
      have hb' := hc b hb
      rcases (show a ⬝ᵥ c = 0 ∨ b ⬝ᵥ c = 0 by omega) with h | h
      · left
        rw [hc0 a ha h]
        exact zero_mem _
      · right
        rw [hc0 b hb h]
        exact zero_mem _
  have h := card_add_le ℚ (Module.Basis.empty _ : Module.Basis (Fin 0) ℤ _) hσ hirr
  omega

/-- The cone spanned by a basis `v, w` of `ℤ²` is regular. -/
theorem isRegular_cone_pair {v w : Fin 2 → ℤ} (hli : LinearIndependent ℤ ![v, w])
    (hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![v, w])) : Toric.IsRegular (cone {v, w}) := by
  refine ⟨Module.Basis.mk hli hsp, Finset.univ, ?_⟩
  have hr : Set.range ![v, w] = (({v, w} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    rw [Finset.coe_insert, Finset.coe_singleton, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [cone, Module.Basis.coe_mk, Finset.coe_univ, Set.image_univ, hr]

variable {k : Type u} [Field k] {σ : PointedCone ℝ (Fin r → ℝ)}

/-- If `a - b ∈ S_σ`, then `χ^b` divides `χ^a`, and `(χ^a, χ^b) = (χ^b)`. -/
theorem span_pair_eq {a b : Fin r → ℤ} (ha : a ∈ monoid σ) (hb : b ∈ monoid σ)
    (hab : a - b ∈ monoid σ) :
    Ideal.span {(AddMonoidAlgebra.single ⟨a, ha⟩ 1 : toricRing k σ),
      AddMonoidAlgebra.single ⟨b, hb⟩ 1} = Ideal.span {AddMonoidAlgebra.single ⟨b, hb⟩ 1} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton']
      refine ⟨AddMonoidAlgebra.single ⟨a - b, hab⟩ 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      exact Subtype.ext (sub_add_cancel a b)
    · exact Ideal.mem_span_singleton_self _
  · exact Ideal.span_mono (Set.subset_insert _ _)

end General

/-! ### The first step -/

/-- The cone `σ₁ = ⟨(1, 0), (3, 2)⟩`, the chart of `step(𝒪, J)` with the `A_1` point. -/
noncomputable def sigmaOne : PointedCone ℝ (Fin 2 → ℝ) := cone {![1, 0], ![3, 2]}

/-- The cone `σ₂ = ⟨(3, 2), (0, 1)⟩`, the chart of `step(𝒪, J)` with the cyclic quotient singularity of order `3`. -/
noncomputable def sigmaTwo : PointedCone ℝ (Fin 2 → ℝ) := cone {![3, 2], ![0, 1]}

/-- `S_{σ₁} = {(a, b) : a ≥ 0, 3a + 2b ≥ 0}`. -/
theorem mem_monoid_sigmaOne {m : Fin 2 → ℤ} :
    m ∈ monoid sigmaOne ↔ 0 ≤ m 0 ∧ 0 ≤ 3 * m 0 + 2 * m 1 := by
  rw [sigmaOne, mem_monoid_pair]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `S_{σ₂} = {(a, b) : 3a + 2b ≥ 0, b ≥ 0}`. -/
theorem mem_monoid_sigmaTwo {m : Fin 2 → ℤ} :
    m ∈ monoid sigmaTwo ↔ 0 ≤ 3 * m 0 + 2 * m 1 ∧ 0 ≤ m 1 := by
  rw [sigmaTwo, mem_monoid_pair]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem isToricCone_sigmaOne : IsToricCone sigmaOne :=
  isToricCone_of_mem ⟨_, rfl⟩ (mem_monoid_sigmaOne.mpr (by norm_num))
    (mem_monoid_sigmaOne.mpr (by norm_num))

theorem isToricCone_sigmaTwo : IsToricCone sigmaTwo :=
  isToricCone_of_mem ⟨_, rfl⟩ (mem_monoid_sigmaTwo.mpr (by norm_num))
    (mem_monoid_sigmaTwo.mpr (by norm_num))

theorem eq_zero_of_eq {m : Fin 2 → ℤ} (h0 : m 0 = 0) (h1 : m 1 = 0) : m = 0 := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- **Example 9.3.9 of Volume 10**: the chart `U_{σ₁}` is not regular. The form `2a + b` is positive on `S_{σ₁} ∖ 0` and takes the value `1` at the three generators `u = y`, `t = x / y` and `v = x² / y³` of the `A_1` singularity `k[u, t, v] / (t² - u v)`. -/
theorem not_isRegular_sigmaOne : ¬ Toric.IsRegular sigmaOne := by
  refine not_isRegular_of_weight isToricCone_sigmaOne ![2, 1] (fun m hm => ?_) (fun m hm h => ?_)
    {![0, 1], ![1, -1], ![2, -3]} ?_ (by decide)
  · obtain ⟨h1, h2⟩ := mem_monoid_sigmaOne.mp hm
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    omega
  · obtain ⟨h1, h2⟩ := mem_monoid_sigmaOne.mp hm
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    exact eq_zero_of_eq (by omega) (by omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro h (rfl | rfl | rfl) <;>
      exact ⟨mem_monoid_sigmaOne.mpr (by norm_num), by norm_num [dotProduct, Fin.sum_univ_two]⟩

/-- **Example 9.3.9 of Volume 10**: the chart `U_{σ₂}` is not regular. The form `a + b` is positive on `S_{σ₂} ∖ 0` and takes the value `1` at the four generators `x`, `y`, `y² / x` and `y³ / x²` of the cone over the twisted cubic. -/
theorem not_isRegular_sigmaTwo : ¬ Toric.IsRegular sigmaTwo := by
  refine not_isRegular_of_weight isToricCone_sigmaTwo ![1, 1] (fun m hm => ?_) (fun m hm h => ?_)
    {![1, 0], ![0, 1], ![-1, 2], ![-2, 3]} ?_ (by decide)
  · obtain ⟨h1, h2⟩ := mem_monoid_sigmaTwo.mp hm
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    omega
  · obtain ⟨h1, h2⟩ := mem_monoid_sigmaTwo.mp hm
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    exact eq_zero_of_eq (by omega) (by omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro h (rfl | rfl | rfl | rfl) <;>
      exact ⟨mem_monoid_sigmaTwo.mpr (by norm_num), by norm_num [dotProduct, Fin.sum_univ_two]⟩

variable (k : Type u) [Field k]

/-- **Example 9.3.9 of Volume 10**: `J = (x², y³)` is `(y³)` on the chart `U_{σ₁}`, since `x² = y³ χ^(2, -3)` with `(2, -3) ∈ S_{σ₁}`. -/
theorem span_J_sigmaOne :
    Ideal.span {(AddMonoidAlgebra.single ⟨![2, 0], mem_monoid_sigmaOne.mpr (by norm_num)⟩ 1 :
        toricRing k sigmaOne),
      AddMonoidAlgebra.single ⟨![0, 3], mem_monoid_sigmaOne.mpr (by norm_num)⟩ 1} =
      Ideal.span {AddMonoidAlgebra.single ⟨![0, 3], mem_monoid_sigmaOne.mpr (by norm_num)⟩ 1} :=
  span_pair_eq _ _ (mem_monoid_sigmaOne.mpr (by norm_num))

/-- **Example 9.3.9 of Volume 10**: `J = (x², y³)` is `(x²)` on the chart `U_{σ₂}`, since `y³ = x² χ^(-2, 3)` with `(-2, 3) ∈ S_{σ₂}`. -/
theorem span_J_sigmaTwo :
    Ideal.span {(AddMonoidAlgebra.single ⟨![2, 0], mem_monoid_sigmaTwo.mpr (by norm_num)⟩ 1 :
        toricRing k sigmaTwo),
      AddMonoidAlgebra.single ⟨![0, 3], mem_monoid_sigmaTwo.mpr (by norm_num)⟩ 1} =
      Ideal.span {AddMonoidAlgebra.single ⟨![2, 0], mem_monoid_sigmaTwo.mpr (by norm_num)⟩ 1} := by
  rw [Set.pair_comm]
  exact span_pair_eq _ _ (mem_monoid_sigmaTwo.mpr (by norm_num))

end StepE6

end Singularity
