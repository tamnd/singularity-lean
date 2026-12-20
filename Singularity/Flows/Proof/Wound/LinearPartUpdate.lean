/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationAlong
import Singularity.Flows.Proof.Level.OrderPNilpotent
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# The linear part of a fibre after adjoining a `p`-th root

This file is part of item R-W of the plan for Statement F (issue #1434). Let `Ψ` send a field `M`
to power series over `P` in `m` variables. The degree one coefficients `δ_l(h)` of `Ψ(h)` are
derivations along the constant term of `Ψ` (`Singularity.Polydisc.isDerivationAlong_coeff_single`),
and they vanish on `p`-th powers in characteristic `p`
(`Singularity.Polydisc.coeff_single_map_pow_char`).

Let `y` be a family in `M` with `M` separable over `B(y)`, `Ψ` constant on `B`, and the matrix
`(δ_l(y_b))` invertible. Let `ι : M → M'`, `z^p = ι(f)` where the gradient coordinate of `f` at
`a` is nonzero, and let `Ψ'` on `M'` satisfy `Ψ'(ι h) = c^*(Ψ h)` for a family `c` without
constant terms whose linear part only kills vectors supported at `i`. If the coefficient of
`Ψ'(z)` at `X_i` is nonzero, then the linear part of `Ψ'` at the family `ι(y)` with `ι(y_a)`
replaced by `z` has trivial kernel
(`Singularity.Polydisc.eq_zero_of_mulVec_linearPart_update`), hence nonzero determinant
(`Singularity.Polydisc.det_linearPart_update_ne_zero`).

## Proof

A derivation along the constant term of `Ψ` which is zero on `B`, at `f` and at the `y_b` with
`b ≠ a` is zero on `M`: the gradient expansion at `f` leaves only the term `grad_a(f) e(y_a)`, so
`e(y_a) = 0`, and the gradient expansion at any `h` is then zero
(`Singularity.Polydisc.eq_zero_of_isDerivationAlong_update`).

Pair the degree one coefficients of `Ψ'` with a kernel vector `u`. On the image of `ι` this pairing
is the derivation `∑_k v_k δ_k`, where `v` is the image of `u` under the linear part of `c`. It is
zero on `B`, at `f` (as `ι(f) = z^p`) and at the `y_b` with `b ≠ a` (rows of the matrix). Hence it
vanishes, `v` is killed by the invertible matrix `(δ_l(y_b))`, and `v = 0`. So `u` is supported
at `i`, and the row of `z` gives `u_i = 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries
open scoped Matrix

namespace Singularity.Polydisc

/-- The degree one coefficient at `X_l` of a ring map to power series is a derivation along its
constant term. -/
theorem isDerivationAlong_coeff_single {L P σ : Type*} [Field L] [Field P]
    (Φ : L →+* MvPowerSeries σ P) (l : σ) :
    IsDerivationAlong (RingHom.comp constantCoeff Φ) ⊤
      fun h => coeff (Finsupp.single l 1) (Φ h) where
  map_add x _ y _ := by simp only [map_add]
  leibniz x _ y _ := by
    simp only [map_mul, coeff_single_one_mul, RingHom.comp_apply]
    ring

variable {P : Type*} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] {k : Type*} [Field k]
  {M M' : Type*} [Field M] [Field M'] [Algebra k M] [Algebra k M'] {m : ℕ}

/-- The degree one coefficients of the image of a `p`-th power vanish in characteristic `p`. -/
theorem coeff_single_map_pow_char {L σ : Type*} [Field L] (Φ : L →+* MvPowerSeries σ P) (l : σ)
    (x : L) : coeff (Finsupp.single l 1) (Φ (x ^ p)) = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcast : ((p - 1 : ℕ) : P) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_one_add_one hp0, CharP.cast_eq_zero]
  have hd := (isDerivationAlong_coeff_single Φ l).map_pow (Subfield.mem_top x) (p - 1)
  rw [hcast, zero_mul, zero_mul, Nat.sub_one_add_one hp0] at hd
  exact hd

/-- **A vanishing criterion for derivations.** Let the `δ_l` be derivations along `φ` on `M`, zero
on `B`, with `(δ_l(y_b))` invertible and `M` separable over `B(y)`, and let the gradient
coordinate of `f` at `a` be nonzero. A derivation `e` along `φ` on `M` which is zero on `B`, at `f`
and at every `y_b` with `b ≠ a` is zero. -/
theorem eq_zero_of_isDerivationAlong_update {φ : M →+* P} {B : IntermediateField k M}
    {y : Fin m → M} {δ : Fin m → M → P}
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin B (Set.range y)) M)
    (hδ : ∀ l, IsDerivationAlong φ ⊤ (δ l)) (hδB : ∀ l, ∀ b ∈ B, δ l b = 0)
    (hA : (derivMatrix y δ).det ≠ 0) {f : M} {a : Fin m} (hfa : gradientCoords y δ f a ≠ 0)
    {e : M → P} (he : IsDerivationAlong φ ⊤ e) (heB : ∀ b ∈ B, e b = 0) (hef : e f = 0)
    (hey : ∀ b, b ≠ a → e (y b) = 0) (h : M) : e h = 0 := by
  have expand := fun x : M => he.eq_sum_gradientCoords_mul hsep hδ hδB hA
    (fun b _ => Subfield.mem_top b) (fun s => Subfield.mem_top (y s)) heB (Subfield.mem_top x)
  have hsum : ∑ b, gradientCoords y δ f b * e (y b) = gradientCoords y δ f a * e (y a) :=
    Fintype.sum_eq_single a fun b hb => mul_eq_zero_of_right _ (hey b hb)
  have hya : e (y a) = 0 :=
    (mul_eq_zero.1 (hsum.symm.trans ((expand f).symm.trans hef))).resolve_left hfa
  have hall : ∀ b, e (y b) = 0 := fun b => (eq_or_ne b a).elim (fun hb => hb ▸ hya) (hey b)
  exact (expand h).trans (Fintype.sum_eq_zero _ fun b => mul_eq_zero_of_right _ (hall b))

section Update

variable (ι : M →ₐ[k] M') {B : IntermediateField k M}
    {y : Fin m → M} (hsep : Algebra.IsSeparable (IntermediateField.adjoin B (Set.range y)) M)
    (Ψ : M →+* MvPowerSeries (Fin m) P) (hΨB : ∀ b ∈ B, ∃ x, Ψ b = C x)
    (hA : (derivMatrix y fun l h => coeff (Finsupp.single l 1) (Ψ h)).det ≠ 0) {f : M}
    {a : Fin m} (hfa : gradientCoords y (fun l h => coeff (Finsupp.single l 1) (Ψ h)) f a ≠ 0)
    {z : M'} (hz : z ^ p = ι f) {c : Fin m → MvPowerSeries (Fin m) P}
    (hc0 : ∀ l, constantCoeff (c l) = 0) {i : Fin m}
    (hker : ∀ u : Fin m → P, (Matrix.of fun a b => coeff (Finsupp.single b 1) (c a)) *ᵥ u = 0 →
      ∀ l, l ≠ i → u l = 0)
    (Ψ' : M' →+* MvPowerSeries (Fin m) P) (hΨ' : ∀ h, Ψ' (ι h) = subst c (Ψ h))
    (hzi : coeff (Finsupp.single i 1) (Ψ' z) ≠ 0)

include hsep hΨB hA hfa hz hc0 hker hΨ' hzi

/-- **The kernel of the linear part after adjoining a `p`-th root.** Under the hypotheses in the
module docstring, a vector killed by the linear part of `Ψ'` at `ι(y)` with the `a`-th entry
replaced by `z` is zero. -/
theorem eq_zero_of_mulVec_linearPart_update {u : Fin m → P}
    (hu : (Matrix.of fun b l => coeff (Finsupp.single l 1)
      (Ψ' (Function.update (fun b => ι (y b)) a z b))) *ᵥ u = 0) : u = 0 := by
  classical
  let lam : M' → P := fun h' => (fun l => coeff (Finsupp.single l 1) (Ψ' h')) ⬝ᵥ u
  let v : Fin m → P := (Matrix.of fun a b => coeff (Finsupp.single b 1) (c a)) *ᵥ u
  have hrow : ∀ b, lam (Function.update (fun b => ι (y b)) a z b) = 0 := fun b => congrFun hu b
  have hchain : ∀ h, lam (ι h) = ∑ k, v k * coeff (Finsupp.single k 1) (Ψ h) := fun h => by
    simp only [lam, v, dotProduct, Matrix.mulVec, Matrix.of_apply, hΨ', coeff_single_subst hc0,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun l => ?_
    ring
  have hδB : ∀ l, ∀ b ∈ B, coeff (Finsupp.single l 1) (Ψ b) = 0 := fun l b hb => by
    obtain ⟨x, hx⟩ := hΨB b hb
    simp [hx, coeff_C, Finsupp.single_eq_zero]
  have he : IsDerivationAlong (constantCoeff.comp Ψ) ⊤
      fun h => ∑ k, v k * coeff (Finsupp.single k 1) (Ψ h) :=
    { map_add := fun x _ y _ => by simp only [Finset.sum_add_distrib, map_add, left_distrib]
      leibniz := fun x _ y _ => by
        simp only [map_mul, coeff_single_one_mul, RingHom.comp_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Fintype.sum_congr _ _ fun k => ?_
        ring }
  have heB : ∀ b ∈ B, ∑ k, v k * coeff (Finsupp.single k 1) (Ψ b) = 0 := fun b hb =>
    Fintype.sum_eq_zero _ fun k => mul_eq_zero_of_right _ (hδB k b hb)
  have hef : ∑ k, v k * coeff (Finsupp.single k 1) (Ψ f) = 0 := by
    rw [← hchain f, ← hz]
    simp only [lam, dotProduct, coeff_single_map_pow_char, zero_mul, Finset.sum_const_zero]
  have hey : ∀ b, b ≠ a → ∑ k, v k * coeff (Finsupp.single k 1) (Ψ (y b)) = 0 := fun b hb => by
    have hb' := hrow b
    rw [Function.update_of_ne hb] at hb'
    rw [← hchain]
    exact hb'
  have hzero := eq_zero_of_isDerivationAlong_update
    (δ := fun l h => coeff (Finsupp.single l 1) (Ψ h)) hsep (isDerivationAlong_coeff_single Ψ)
    hδB hA hfa he heB hef hey
  have hv0 : v = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hA (funext fun b => Eq.trans ?_ (hzero (y b)))
    simp only [Matrix.mulVec, dotProduct, derivMatrix, Matrix.of_apply, mul_comm]
  have hui : ∀ l, l ≠ i → u l = 0 := hker u hv0
  have hia : coeff (Finsupp.single i 1) (Ψ' z) * u i = 0 := by
    have ha' := hrow a
    rw [Function.update_self] at ha'
    refine Eq.trans ?_ ha'
    exact (Fintype.sum_eq_single (f := fun l => coeff (Finsupp.single l 1) (Ψ' z) * u l) i
      fun l hl => mul_eq_zero_of_right _ (hui l hl)).symm
  funext l
  rcases eq_or_ne l i with rfl | hl
  · exact (mul_eq_zero.1 hia).resolve_left hzi
  · exact hui l hl

/-- **The linear part after adjoining a `p`-th root.** Under the hypotheses in the module
docstring, the linear part of `Ψ'` at `ι(y)` with the `a`-th entry replaced by `z` has nonzero
determinant. -/
theorem det_linearPart_update_ne_zero :
    (Matrix.of fun b l => coeff (Finsupp.single l 1)
      (Ψ' (Function.update (fun b => ι (y b)) a z b))).det ≠ 0 := by
  classical
  have hinj : Function.Injective (Matrix.of fun b l => coeff (Finsupp.single l 1)
      (Ψ' (Function.update (fun b => ι (y b)) a z b))).mulVec := fun u₁ u₂ h12 =>
    sub_eq_zero.1 (eq_zero_of_mulVec_linearPart_update ι hsep Ψ hΨB hA hfa hz hc0 hker Ψ' hΨ' hzi
      (by rw [Matrix.mulVec_sub, h12, sub_self]))
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

end Update

end Singularity.Polydisc
