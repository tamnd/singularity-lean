/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassChartRing
import Singularity.Frames.WallModelTransport

/-!
# Fraction models of the graded chart rings

This file proves two steps of item 8e2c, (DS.4c) of the plan for P2 (item PC.5c.2 of issue #1432).

**Denominators of the chart ring** (`WallQuotient.HomChart.exists_mul_mem_of_mem_chartRing`). Every element `x` of the graded chart ring `D' = D[κ_c t^{deg c} : c ∈ P_j]` has a nonzero denominator in `D`: some `b ∈ D`, `b ≠ 0`, has `b x ∈ D`. For a generator `κ_c t^{deg c}` with `c = q₁ - q₂`, write `κ_{q_i} t^{deg q_i}` as fractions with homogeneous denominators `s_i = c_i t^{e_i}`, so that `n_i = c_i κ_{q_i} t^{e_i + deg q_i} ∈ D`. Then `b = s₁ n₂` is a nonzero element of `D` with `b κ_c t^{deg c} = n₁ s₂`. Sums, products and negatives follow, since `D` is a ring.

**Fraction models along a larger ring** (`LinkFrame.CubeFrame.IsFracModel.of_le`). Let `(D, y, e)` be a fraction model of the stalk of `Z` at `ρ' z'`, let `D ≤ D'` be graded with such denominators, and let `e' : D'_{y'} ≅ 𝒪_{Z', z'}` agree with `e` along the injective stalk map of `ρ'`. Then `(D', y', e')` is a fraction model of the stalk of `Z'` at `z'`. Given `e'(a / s) = g`, clear the denominators of `a` and `s` with `b₁, b₂ ∈ D`, so that `A₀ = b₁ b₂ a` and `S₀ = b₁ b₂ s` lie in `D` and `e(A₀) = g e(S₀)`. Write `e⁻¹(g) = c / u`, so that `Λ c = g Λ u` and `u A₀ = c S₀` in `D`. Apply `Λ` and cancel `Λ u`, `Λ b₁` and `Λ b₂`, which are nonzero since `Λ` is injective.

## Main results

* `Singularity.WallQuotient.HomChart.exists_mul_mem_of_mem_chartRing`: elements of the chart ring have nonzero denominators in `D`.
* `Singularity.LinkFrame.CubeFrame.IsFracModel.of_le`: a fraction model moves to a larger graded ring with such denominators.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open LaurentPolynomial AlgebraicGeometry CategoryTheory

namespace Singularity

namespace WallQuotient.HomChart

variable {F : Type u} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
  {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π)

/-- The generator `κ_c t^{deg c}` has a nonzero denominator in `D`. -/
theorem exists_mul_monoPoly_mem (c : Fin Ch.chart.rank → ℤ) :
    ∃ b ∈ D, b ≠ 0 ∧ b * Ch.monoPoly c ∈ D := by
  set q₁ := (Ch.chart.exists_sub_eq c).choose
  set q₂ := (Ch.chart.exists_sub_eq c).choose_spec.choose
  have hq : (q₁ : Fin Ch.chart.rank → ℤ) - q₂ = c :=
    (Ch.chart.exists_sub_eq c).choose_spec.choose_spec
  have hm : Ch.monoPoly c = C (Ch.coef q₁ / Ch.coef q₂) * T (Ch.deg q₁ - Ch.deg q₂) := by
    rw [← map_sub Ch.deg, hq]
    rfl
  rw [hm]
  clear_value q₁ q₂
  obtain ⟨s₁, hs₁, c₁, e₁, hsc₁, hn₁⟩ := Ch.isFrac_coef q₁
  obtain ⟨s₂, hs₂, c₂, e₂, hsc₂, hn₂⟩ := Ch.isFrac_coef q₂
  have hκ : Ch.coef q₂ ≠ 0 := fun h0 =>
    Ch.toField_mono_ne_zero q₂ (by rw [toField_mono, h0, map_zero, zero_mul, map_zero])
  have hc₁ := coeff_ne_zero_of_notMem hs₁ hsc₁
  have hc₂ := coeff_ne_zero_of_notMem hs₂ hsc₂
  refine ⟨(s₁ : F[T;T⁻¹]) * (C (c₂ * Ch.coef q₂) * T (e₂ + Ch.deg q₂)), D.mul_mem s₁.2 hn₂, ?_, ?_⟩
  · rw [hsc₁, C_mul_T_mul_C_mul_T]
    exact (isUnit_C_mul_T (mul_ne_zero hc₁ (mul_ne_zero hc₂ hκ)) _).ne_zero
  · convert D.mul_mem hn₁ s₂.2 using 1
    rw [hsc₁, hsc₂, C_mul_T_mul_C_mul_T, C_mul_T_mul_C_mul_T, C_mul_T_mul_C_mul_T]
    congr 2
    · rw [mul_div_assoc', div_eq_iff hκ]
      ring
    · ring

/-- **Denominators in the chart ring.** Every element of `D' = D[κ_c t^{deg c} : c ∈ P_j]` has a
nonzero denominator in `D`. -/
theorem exists_mul_mem_of_mem_chartRing {n : ℕ} (q : Fin n → Ch.chart.monoid) (j : Fin n)
    {x : F[T;T⁻¹]} (hx : x ∈ Ch.chartRing q j) : ∃ b ∈ D, b ≠ 0 ∧ b * x ∈ D := by
  unfold chartRing at hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, -, rfl⟩
    · exact ⟨1, D.one_mem, one_ne_zero, by rwa [one_mul]⟩
    · exact Ch.exists_mul_monoPoly_mem c
  | zero => exact ⟨1, D.one_mem, one_ne_zero, by rw [mul_zero]; exact D.zero_mem⟩
  | one => exact ⟨1, D.one_mem, one_ne_zero, by rw [mul_one]; exact D.one_mem⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨b, hb, hb0, hbx⟩ := hx
    obtain ⟨b', hb', hb0', hbx'⟩ := hx'
    refine ⟨b * b', D.mul_mem hb hb', mul_ne_zero hb0 hb0', ?_⟩
    rw [show b * b' * (x + x') = b' * (b * x) + b * (b' * x') by ring]
    exact D.add_mem (D.mul_mem hb' hbx) (D.mul_mem hb hbx')
  | neg x _ hx =>
    obtain ⟨b, hb, hb0, hbx⟩ := hx
    exact ⟨b, hb, hb0, by rw [mul_neg]; exact D.neg_mem hbx⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨b, hb, hb0, hbx⟩ := hx
    obtain ⟨b', hb', hb0', hbx'⟩ := hx'
    refine ⟨b * b', D.mul_mem hb hb', mul_ne_zero hb0 hb0', ?_⟩
    rw [show b * b' * (x * x') = (b * x) * (b' * x') by ring]
    exact D.mul_mem hbx hbx'

end WallQuotient.HomChart

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField} {v : T}

/-- **Fraction models along a larger ring.** A fraction model `(D, y, e)` at `ρ' z'` gives a
fraction model `(D', y', e')` at `z'` for a graded `D' ≥ D` whose elements have nonzero
denominators in `D`, when `e'` agrees with `e` along the injective stalk map of `ρ'`. -/
theorem IsFracModel.of_le (hL : Function.Injective (laurentMap κ v)) {Z Z' : Scheme.{u}}
    {ρ : Z ⟶ C.frame.X} {ρ' : Z' ⟶ Z} {z' : Z'}
    {D D' : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} {y' : Ideal D'} [y.IsPrime]
    [y'.IsPrime] {e : Localization.AtPrime y ≃+* Z.presheaf.stalk (ρ' z')}
    {e' : Localization.AtPrime y' ≃+* Z'.presheaf.stalk z'}
    (hD : IsFracModel κ v ρ (ρ' z') D y e) (hle : D ≤ D') (hD' : WallQuotient.IsGraded D')
    (hden : ∀ x ∈ D', ∃ b ∈ D, b ≠ 0 ∧ b * x ∈ D)
    (hinj : Function.Injective (ρ'.stalkMap z').hom)
    (he : ∀ d : D, e' (algebraMap D' _ (Subring.inclusion hle d)) =
      ρ'.stalkMap z' (e (algebraMap D _ d))) :
    IsFracModel κ v (ρ' ≫ ρ) z' D' y' e' := by
  refine ⟨hD', fun a s g hg => ?_⟩
  obtain ⟨b₁, hb₁, hb₁0, hab⟩ := hden _ a.2
  obtain ⟨b₂, hb₂, hb₂0, hsb⟩ := hden _ (s : D').2
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : D, (A₀ : C₀.frame.X.functionField[T;T⁻¹]) = b₂ * (b₁ * a) :=
    ⟨⟨_, D.mul_mem hb₂ hab⟩, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : D, (S₀ : C₀.frame.X.functionField[T;T⁻¹]) = b₁ * (b₂ * s) :=
    ⟨⟨_, D.mul_mem hb₁ hsb⟩, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : D', (β : C₀.frame.X.functionField[T;T⁻¹]) = b₁ * b₂ :=
    ⟨⟨_, hle (D.mul_mem hb₁ hb₂)⟩, rfl⟩
  have hβa : Subring.inclusion hle A₀ = β * a :=
    Subtype.ext (show (A₀ : C₀.frame.X.functionField[T;T⁻¹]) = β * a by rw [hA₀, hβ]; ring)
  have hβs : Subring.inclusion hle S₀ = β * s :=
    Subtype.ext (show (S₀ : C₀.frame.X.functionField[T;T⁻¹]) = β * s by rw [hS₀, hβ]; ring)
  have hgc : (ρ' ≫ ρ).stalkMap z' g = ρ'.stalkMap z' (ρ.stalkMap (ρ' z') g) := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  -- In `𝒪_{Z', z'}`: `e'(A₀) = g e'(S₀)`.
  have h1 : e' (algebraMap D' _ (Subring.inclusion hle A₀)) =
      ρ'.stalkMap z' (ρ.stalkMap (ρ' z') g) * e' (algebraMap D' _ (Subring.inclusion hle S₀)) := by
    rw [hβa, hβs, map_mul, map_mul, ← IsLocalization.mk'_spec (Localization.AtPrime y') a s,
      map_mul, map_mul, map_mul, hg, hgc]
    ring
  -- In `𝒪_{Z, ρ' z'}`: `e(A₀) = g e(S₀)`.
  have hG : e (algebraMap D _ A₀) = ρ.stalkMap (ρ' z') g * e (algebraMap D _ S₀) := hinj <| by
    have h2 := (he A₀).symm.trans (h1.trans (congrArg (_ * ·) (he S₀)))
    rw [← map_mul] at h2
    exact h2
  obtain ⟨⟨c, w⟩, hcw⟩ :=
    IsLocalization.mk'_surjective y.primeCompl (e.symm (ρ.stalkMap (ρ' z') g))
  have hcw' : IsLocalization.mk' (Localization.AtPrime y) c w =
      e.symm (ρ.stalkMap (ρ' z') g) := hcw
  have hL1 : laurentMap κ v c = algebraMap (C.frame.X.presheaf.stalk ((ρ' ≫ ρ) z'))
      C.frame.X.functionField g * laurentMap κ v (w : D) :=
    hD.laurentMap_mk' c w g (by rw [hcw', RingEquiv.apply_symm_apply])
  -- In `D`: `w A₀ = c S₀`.
  have h3 : algebraMap D (Localization.AtPrime y) ((w : D) * A₀) =
      algebraMap D _ (c * S₀) := by
    have h4 := congrArg e.symm hG
    rw [RingEquiv.symm_apply_apply, map_mul, RingEquiv.symm_apply_apply, ← hcw'] at h4
    rw [map_mul, map_mul, h4, ← IsLocalization.mk'_spec (Localization.AtPrime y) c w]
    ring
  have h5 := congrArg (fun d : D => laurentMap κ v d)
    (IsLocalization.injective (Localization.AtPrime y) y.primeCompl_le_nonZeroDivisors h3)
  simp only [Subring.coe_mul, map_mul, hA₀, hS₀] at h5
  have hw : laurentMap κ v ((w : D) : C₀.frame.X.functionField[T;T⁻¹]) ≠ 0 :=
    (map_ne_zero_iff _ hL).2 fun h0 =>
      w.2 (by rw [show (w : D) = 0 from Subtype.ext h0]; exact y.zero_mem)
  have hb₁' : laurentMap κ v b₁ ≠ 0 := (map_ne_zero_iff _ hL).2 hb₁0
  have hb₂' : laurentMap κ v b₂ ≠ 0 := (map_ne_zero_iff _ hL).2 hb₂0
  have h7 : laurentMap κ v ((w : D) : C₀.frame.X.functionField[T;T⁻¹]) * laurentMap κ v b₁ *
      laurentMap κ v b₂ * (laurentMap κ v a - algebraMap _ C.frame.X.functionField g *
        laurentMap κ v (s : D')) = 0 := by
    linear_combination h5 + (laurentMap κ v b₁ * laurentMap κ v b₂ * laurentMap κ v (s : D')) * hL1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (mul_ne_zero (mul_ne_zero hw hb₁') hb₂'))

end LinkFrame.CubeFrame

end Singularity
