/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTuple

/-!
# Automorphisms of a polydisc

Plan item SC-pdisc of Statement C (issue #1435). Let `F` be a subfield of `Ω` and `c` a tuple of
radii. A substitution `φ = (φ_i)_i` of polynomials over `F` is an automorphism of the `c`-polydisc
when `φ(0) = 0`, every term `λ Y^d` of every `φ_i` has `|λ| c^d ≤ c_i`, and `φ` has a two-sided
inverse `ψ` with the same bound. The Gauss norm of radii `c` (Definition 20.2.3(a)) is then
invariant under `φ`, and `φ` carries Gauss tuples of radii `c` over `F` to Gauss tuples of radii
`c` over `F`. Shift invariance, Lemma 20.2.9(b) (`Charts.gaussNorm_bind₁_add`), is the same
argument for `Y ↦ Y + e`.

## Main definitions and results

* `Charts.IsPolydiscAut`: automorphisms of the `c`-polydisc.
* `Charts.gaussNorm_bind₁_le_of_le`: a substitution with `‖φ_i‖_c ≤ c_i` does not increase the
  Gauss norm.
* `Charts.IsPolydiscAut.gaussNorm_bind₁`: the Gauss norm of `G ∘ φ` is that of `G`.
* `Charts.IsGaussTuple.aeval_of_isPolydiscAut`: `φ(a)` is a Gauss tuple of radii `c` when `a` is.
* `Charts.isPolydiscAut_unit_mul`, `Charts.isPolydiscAut_perm`: scalings `Y_i ↦ ε_i Y_i` with
  `|ε_i| = 1`, and permutations of axes of equal radii.
* `Charts.IsPolydiscAut.comp`: automorphisms of the `c`-polydisc compose.

## The proof

The Gauss norm is ultrametric and submultiplicative, so `‖G ∘ φ‖_c ≤ ‖G‖_c` when `‖φ_i‖_c ≤ c_i`,
term by term. Applying this to the inverse gives `‖G‖_c = ‖(G ∘ φ) ∘ ψ‖_c ≤ ‖G ∘ φ‖_c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {c : ι → ℝ≥0}

/-- **Automorphisms of the `c`-polydisc.** The substitution `φ` over `F` fixes `0`, every term
`λ Y^d` of every `φ_i` has `|λ| c^d ≤ c_i`, that is `‖φ_i‖_c ≤ c_i`, and `φ` has a two-sided
inverse `ψ` with `‖ψ_i‖_c ≤ c_i`. Here `G ∘ φ` is `bind₁ φ G`. -/
def IsPolydiscAut (c : ι → ℝ≥0) (φ : ι → MvPolynomial ι F) : Prop :=
  (∀ i, constantCoeff (φ i) = 0) ∧ (∀ i, gaussNorm (φ i) c ≤ c i) ∧
    ∃ ψ : ι → MvPolynomial ι F, (∀ i, gaussNorm (ψ i) c ≤ c i) ∧
      (∀ i, bind₁ φ (ψ i) = X i) ∧ ∀ i, bind₁ ψ (φ i) = X i

/-- A substitution `φ` with `‖φ_i‖_c ≤ c_i` does not increase the Gauss norm of radii `c`. -/
theorem gaussNorm_bind₁_le_of_le {φ : ι → MvPolynomial ι F} (hφ : ∀ i, gaussNorm (φ i) c ≤ c i)
    (P : MvPolynomial ι F) : gaussNorm (bind₁ φ P) c ≤ gaussNorm P c := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine gaussNorm_sum_le _ _ fun d _ => ?_
  rw [bind₁_monomial]
  refine ((gaussNorm_mul_le _ _).trans (mul_le_mul_right ((gaussNorm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => (gaussNorm_pow_le _ _).trans
      (pow_le_pow_left₀ zero_le (hφ i) _))) _)).trans ?_
  rw [gaussNorm_C]
  exact coeff_mul_le_gaussNorm P c d

/-- **The Gauss norm is invariant under automorphisms of the polydisc**: `‖G ∘ φ‖_c = ‖G‖_c`. -/
theorem IsPolydiscAut.gaussNorm_bind₁ {φ : ι → MvPolynomial ι F} (h : IsPolydiscAut c φ)
    (P : MvPolynomial ι F) : gaussNorm (bind₁ φ P) c = gaussNorm P c := by
  obtain ⟨-, hφ, ψ, hψ, -, hψφ⟩ := h
  refine le_antisymm (gaussNorm_bind₁_le_of_le hφ P) ?_
  have hP : bind₁ ψ (bind₁ φ P) = P := by
    rw [bind₁_bind₁, show (fun i => bind₁ ψ (φ i)) = X from funext hψφ, bind₁_X_left]
    rfl
  conv_lhs => rw [← hP]
  exact gaussNorm_bind₁_le_of_le hψ _

/-- An automorphism of the `c`-polydisc carries a Gauss tuple `a` of radii `c` over `F` to the
Gauss tuple `φ(a)` of radii `c` over `F`: `|G(φ(a))| = ‖G ∘ φ‖_c = ‖G‖_c`. -/
theorem IsGaussTuple.aeval_of_isPolydiscAut {a : ι → HahnSeries ℝ κ} (ha : IsGaussTuple F a c)
    {φ : ι → MvPolynomial ι F} (h : IsPolydiscAut c φ) :
    IsGaussTuple F (fun i => aeval a (φ i)) c := fun P => by
  rw [← aeval_bind₁, ha (bind₁ φ P)]
  exact h.gaussNorm_bind₁ P

/-- The scaling `Y_i ↦ ε_i Y_i` with `|ε_i| = 1` is an automorphism of every polydisc. -/
theorem isPolydiscAut_unit_mul {ε : ι → F} (hε : ∀ i, absVal (ε i : HahnSeries ℝ κ) = 1) :
    IsPolydiscAut c fun i => C (ε i) * X i := by
  have hε0 : ∀ i, ε i ≠ 0 := fun i h0 => by
    have := hε i
    rw [h0, ZeroMemClass.coe_zero, map_zero] at this
    exact zero_ne_one this
  have hn : ∀ (e : F), absVal (e : HahnSeries ℝ κ) = 1 → ∀ i,
      gaussNorm (C e * X i : MvPolynomial ι F) c ≤ c i := fun e he i => le_of_eq <| by
    rw [C_mul_X_eq_monomial, gaussNorm_monomial, he, one_mul, Finsupp.prod_single_index (by simp),
      pow_one]
  refine ⟨fun i => by simp, fun i => hn _ (hε i) i, fun i => C (ε i)⁻¹ * X i,
    fun i => hn _ ?_ i, fun i => ?_, fun i => ?_⟩
  · rw [IntermediateField.coe_inv, map_inv₀, hε i, inv_one]
  · rw [map_mul, bind₁_C_right, bind₁_X_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hε0 i),
      map_one, one_mul]
  · rw [map_mul, bind₁_C_right, bind₁_X_right, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hε0 i),
      map_one, one_mul]

/-- A permutation of the axes that preserves the radii is an automorphism of the polydisc. -/
theorem isPolydiscAut_perm (σ : ι ≃ ι) (hσ : ∀ i, c (σ i) = c i) :
    IsPolydiscAut c fun i => (X (σ i) : MvPolynomial ι F) := by
  refine ⟨fun _ => by simp, fun i => le_of_eq (by rw [gaussNorm_X, hσ]),
    fun i => X (σ.symm i),
    fun i => le_of_eq (by rw [gaussNorm_X, ← hσ (σ.symm i), σ.apply_symm_apply]), fun i => ?_,
    fun i => ?_⟩
  · rw [bind₁_X_right, σ.apply_symm_apply]
  · rw [bind₁_X_right, σ.symm_apply_apply]

/-- The constant coefficient of `G ∘ φ` is that of `G` when `φ(0) = 0`. -/
theorem constantCoeff_bind₁_of_eq_zero {φ : ι → MvPolynomial ι F}
    (hφ : ∀ i, constantCoeff (φ i) = 0) (P : MvPolynomial ι F) :
    constantCoeff (bind₁ φ P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hφ]

/-- **Automorphisms of the polydisc compose**: if `φ` and `φ'` are automorphisms of the
`c`-polydisc, so is `φ' ∘ φ = (φ'_i(φ))_i`. -/
theorem IsPolydiscAut.comp {φ φ' : ι → MvPolynomial ι F} (h : IsPolydiscAut c φ)
    (h' : IsPolydiscAut c φ') : IsPolydiscAut c fun i => bind₁ φ (φ' i) := by
  obtain ⟨h0, hφ, ψ, hψ, hφψ, hψφ⟩ := h
  obtain ⟨h0', hφ', ψ', hψ', hφψ', hψφ'⟩ := h'
  have hb : ∀ (f g : ι → MvPolynomial ι F) (P : MvPolynomial ι F),
      bind₁ (fun i => bind₁ f (g i)) P = bind₁ f (bind₁ g P) := fun f g P =>
    (bind₁_bind₁ _ _ _).symm
  refine ⟨fun i => by rw [constantCoeff_bind₁_of_eq_zero h0, h0'],
    fun i => (gaussNorm_bind₁_le_of_le hφ _).trans (hφ' i), fun i => bind₁ ψ' (ψ i),
    fun i => (gaussNorm_bind₁_le_of_le hψ' _).trans (hψ i), fun i => ?_, fun i => ?_⟩
  · rw [hb, bind₁_bind₁ ψ' φ', show (fun j => bind₁ φ' (ψ' j)) = X from funext hφψ',
      bind₁_X_left]
    exact hφψ i
  · rw [hb, bind₁_bind₁ φ ψ, show (fun j => bind₁ ψ (φ j)) = X from funext hψφ, bind₁_X_left]
    exact hψφ' i

end Singularity.Charts
