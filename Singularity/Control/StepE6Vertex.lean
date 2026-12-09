/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.StepE6

/-!
# The step on `E6`: control without principality

This file proves the second part of Example 9.3.9 of Volume 10 of the handbook, on the chart `U_{σ₂}` of `step(𝒪, (x², y³))` with the cone `σ₂ = ⟨(3, 2), (0, 1)⟩` of `Control/StepE6.lean`. The ideal `(x, y)` is not principal in the local ring at the vertex `P₂` of `U_{σ₂}`. If `(x, y) = (g)` there, the local ring gives `y ∈ (x)` or `x ∈ (y)`, so `s y = f x` or `s x = f y` in `k[S_{σ₂}]` with `s` a unit at `P₂`. The monomial seminorms of the rays, `|χ^m| = e^{-⟨m, n⟩}` for `n = (3, 2)` and `n = (0, 1)`, are multiplicative and at most `1` on `k[S_{σ₂}]` and take the value `1` at `s`, while `|y| = e^{-2} > e^{-3} = |x|` at `(3, 2)` and `|x| = 1 > e^{-1} = |y|` at `(0, 1)`.

## Main results

* `StepE6.vertexIdeal`, `StepE6.mem_vertexIdeal_iff`, `StepE6.VertexRing`: the vertex `P₂` and its local ring.
* `StepE6.span_xy_ne_span_singleton`: `(x, y)` is not principal at `P₂`.

That `(x, y)` is nevertheless controlled at `P₂` is `Singularity.StepE6.controlsAt_idealXY`, in `Control/StepE6Control.lean`.
-/

open IsLocalRing
open scoped Matrix

universe u

namespace Singularity

namespace StepE6

open Toric

variable (k : Type u) [Field k]

/-! ### Control without principality at the vertex of `U_{σ₂}` -/

theorem unitLattice_sigmaTwo {m : Fin 2 → ℤ} (hm : m ∈ unitLattice sigmaTwo) : m = 0 := by
  obtain ⟨h1, h2⟩ := mem_monoid_sigmaTwo.mp hm.1
  obtain ⟨h3, h4⟩ := mem_monoid_sigmaTwo.mp hm.2
  simp only [Pi.neg_apply] at h3 h4
  exact eq_zero_of_eq (by omega) (by omega)

/-- The vertex `P₂` of `U_{σ₂}`, the kernel of the augmentation `χ^m ↦ [m = 0]`, the distinguished point of Proposition 6.4.4(4). -/
noncomputable def vertexIdeal : Ideal (toricRing k sigmaTwo) :=
  RingHom.ker (AddMonoidAlgebra.lift k k (monoid sigmaTwo) (unitChar sigmaTwo k))

instance vertexIdeal_isPrime : (vertexIdeal k).IsPrime :=
  RingHom.ker_isPrime _

variable {k}

theorem lift_unitChar_apply (f : toricRing k sigmaTwo) :
    AddMonoidAlgebra.lift k k (monoid sigmaTwo) (unitChar sigmaTwo k) f = f.coeff 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single m c =>
    rw [AddMonoidAlgebra.lift_single, unitChar_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hm : m = 0
    · subst hm
      simp [zero_mem]
    · rw [ite_eq_right (fun h => hm (Subtype.ext (unitLattice_sigmaTwo h))), smul_zero,
        ite_eq_right hm]

theorem mem_vertexIdeal_iff {f : toricRing k sigmaTwo} : f ∈ vertexIdeal k ↔ f.coeff 0 = 0 := by
  rw [vertexIdeal, RingHom.mem_ker, lift_unitChar_apply]

/-- A function that is a unit at `P₂` has value `1` at every monomial seminorm of `σ₂`. -/
theorem toricNorm_eq_one_of_notMem {n : Fin 2 → ℝ} (hn : n ∈ sigmaTwo) {s : toricRing k sigmaTwo}
    (hs : s ∉ vertexIdeal k) : toricNorm n s = 1 := by
  refine le_antisymm (toricNorm_le_one hn s) ?_
  have h := le_toricNorm n (f := s) (m := 0)
    (Finsupp.mem_support_iff.mpr fun h => hs (mem_vertexIdeal_iff.mpr h))
  rwa [weight_zero, neg_zero, Real.exp_zero] at h

/-- If `⟨a, n⟩ < ⟨b, n⟩` for a weight `n ∈ σ₂`, then `χ^b` does not divide `χ^a` at `P₂`: `χ^a s ≠ f χ^b` for `s ∉ P₂`. -/
theorem single_mul_ne {n : Fin 2 → ℝ} (hn : n ∈ sigmaTwo) {a b : monoid sigmaTwo}
    (hab : weight n a < weight n b) {s f : toricRing k sigmaTwo} (hs : s ∉ vertexIdeal k) :
    AddMonoidAlgebra.single a 1 * s ≠ f * AddMonoidAlgebra.single b 1 := by
  intro h
  have h1 := congrArg (toricNorm n) h
  rw [toricNorm_mul, toricNorm_mul, toricNorm_eq_one_of_notMem hn hs, mul_one,
    toricNorm_single _ _ one_ne_zero, toricNorm_single _ _ one_ne_zero] at h1
  have h2 := toricNorm_le_one hn f
  have h3 : Real.exp (-weight n b) < Real.exp (-weight n a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  have h4 : 0 < Real.exp (-weight n b) := Real.exp_pos _
  nlinarith

/-- The local ring `𝒪_{X, P₂}` of `U_{σ₂}` at its vertex. -/
abbrev VertexRing (k : Type u) [Field k] : Type u := Localization.AtPrime (vertexIdeal k)

theorem notMem_span_singleton {n : Fin 2 → ℝ} (hn : n ∈ sigmaTwo) {a b : monoid sigmaTwo}
    (hab : weight n a < weight n b) :
    algebraMap _ (VertexRing k) (AddMonoidAlgebra.single a (1 : k)) ∉
      Ideal.span {algebraMap _ (VertexRing k) (AddMonoidAlgebra.single b (1 : k))} := by
  rw [Ideal.mem_span_singleton']
  rintro ⟨z, hz⟩
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (vertexIdeal k).primeCompl z
  apply single_mul_ne (k := k) (f := f) hn hab s.2
  apply IsLocalization.injective (VertexRing k)
    (Ideal.primeCompl_le_nonZeroDivisors (vertexIdeal k))
  have hs := IsLocalization.mk'_spec (VertexRing k) f s
  rw [map_mul, map_mul, ← hz, ← hs]
  exact mul_right_comm _ _ _

/-- The exponents `x = (1, 0)` and `y = (0, 1)` of `S_{σ₂}`. -/
theorem x_mem : ![1, 0] ∈ monoid sigmaTwo := mem_monoid_sigmaTwo.mpr (by norm_num)

theorem y_mem : ![0, 1] ∈ monoid sigmaTwo := mem_monoid_sigmaTwo.mpr (by norm_num)

variable (k) in
/-- The monomial `x = χ^(1, 0)` of `k[S_{σ₂}]`. -/
noncomputable def monoX : toricRing k sigmaTwo := AddMonoidAlgebra.single ⟨![1, 0], x_mem⟩ 1

variable (k) in
/-- The monomial `y = χ^(0, 1)` of `k[S_{σ₂}]`. -/
noncomputable def monoY : toricRing k sigmaTwo := AddMonoidAlgebra.single ⟨![0, 1], y_mem⟩ 1

theorem weight_x_y :
    weight (toReal ![3, 2]) (⟨![0, 1], y_mem⟩ : monoid sigmaTwo) <
        weight (toReal ![3, 2]) (⟨![1, 0], x_mem⟩ : monoid sigmaTwo) ∧
      weight (toReal ![0, 1]) (⟨![1, 0], x_mem⟩ : monoid sigmaTwo) <
        weight (toReal ![0, 1]) (⟨![0, 1], y_mem⟩ : monoid sigmaTwo) := by
  simp only [weight, toReal, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- **Example 9.3.9 of Volume 10**, control without principality: the ideal `(x, y)` is not principal in the local ring of `X_{s'}` at the singular point `P₂` of the second chart. The pairings of `y / x` with the rays `(3, 2)` and `(0, 1)` are `-1` and `1`, so neither of `x`, `y` divides the other there. -/
theorem span_xy_ne_span_singleton (g : VertexRing k) :
    Ideal.span {algebraMap _ (VertexRing k) (monoX k), algebraMap _ (VertexRing k) (monoY k)} ≠
      Ideal.span {g} := by
  set X := algebraMap _ (VertexRing k) (monoX k)
  set Y := algebraMap _ (VertexRing k) (monoY k)
  have h32 : toReal ![3, 2] ∈ sigmaTwo := toReal_mem_cone (by simp)
  have h01 : toReal ![0, 1] ∈ sigmaTwo := toReal_mem_cone (by simp)
  have hYX : Y ∉ Ideal.span {X} := notMem_span_singleton h32 weight_x_y.1
  have hXY : X ∉ Ideal.span {Y} := notMem_span_singleton h01 weight_x_y.2
  intro h
  have hX : X ∈ Ideal.span {g} := by
    rw [← h]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hY : Y ∈ Ideal.span {g} := by
    rw [← h]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hg : g ∈ Ideal.span {X, Y} := by
    rw [h]
    exact Ideal.mem_span_singleton_self g
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hX
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hY
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hg
  have hX0 : X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsLocalization.injective (VertexRing k)
      (Ideal.primeCompl_le_nonZeroDivisors (vertexIdeal k)))]
    exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hX0
    rw [← ha, mul_zero]
  have h1 : c * a + d * b = 1 := by
    apply mul_right_cancel₀ hg0
    rw [one_mul, add_mul, mul_assoc, mul_assoc, ha, hb, hcd]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with hu | hu
  · have ha' := isUnit_of_mul_isUnit_right hu
    apply hYX
    rw [Ideal.mem_span_singleton']
    refine ⟨b * ↑ha'.unit⁻¹, ?_⟩
    rw [← ha, ← hb, mul_assoc, ← mul_assoc (↑ha'.unit⁻¹) a g, IsUnit.val_inv_mul, one_mul]
  · have hb' := isUnit_of_mul_isUnit_right hu
    apply hXY
    rw [Ideal.mem_span_singleton']
    refine ⟨a * ↑hb'.unit⁻¹, ?_⟩
    rw [← ha, ← hb, mul_assoc, ← mul_assoc (↑hb'.unit⁻¹) b g, IsUnit.val_inv_mul, one_mul]

end StepE6

end Singularity
