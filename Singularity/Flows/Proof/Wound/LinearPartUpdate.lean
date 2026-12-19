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
derivations along the constant term of `Ψ` (`Singularity.Polydisc.isDerivationAlong_coeff_single`).

Let `y` be a family in `M` with `M` separable over `B(y)`, `Ψ` constant on `B`, and the matrix
`(δ_l(y_b))` invertible. Let `ι : M → M'`, `z^p = ι(f)` where the gradient coordinate of `f` at
`a` is nonzero, and let `Ψ'` on `M'` satisfy `Ψ'(ι h) = c^*(Ψ h)` for a family `c` without
constant terms whose linear part only kills vectors supported at `i`. If the coefficient of
`Ψ'(z)` at `X_i` is nonzero, then the linear part of `Ψ'` at the family `ι(y)` with `ι(y_a)`
replaced by `z` is invertible (`Singularity.Polydisc.det_linearPart_update_ne_zero`).

## Proof

Suppose a vector `u ≠ 0` is killed by that linear part. With `v` the image of `u` under the
linear part of `c`, the combination `e = ∑_k v_k δ_k` is a derivation on `M` vanishing on `B`, and
the chain rule for degree one coefficients gives `∑_l u_l δ'_l(ι h) = e(h)`, where `δ'_l` are the
degree one coefficients of `Ψ'`. So `e(y_b) = 0` for `b ≠ a`, and `e(f) = 0` since `Ψ'(z^p)` is a
`p`-th power. The gradient expansion `e(f) = ∑_b grad_b(f) e(y_b)` gives `e(y_a) = 0`, so `e`
vanishes on `M` by separability and `v = 0`. Then `u` is supported at `i`, and the row of `z`
forces `u_i = 0`.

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
      fun h => coeff (Finsupp.single l 1) (Φ h) := by
  constructor
  · intro x _ y _
    simp only [map_add]
  · intro x _ y _
    simp only [map_mul, coeff_single_one_mul, RingHom.comp_apply]
    ring

variable {k M M' P : Type*} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] [Field P]
  {p : ℕ} [Fact p.Prime] [CharP P p] {m : ℕ}

/-- The degree one coefficients of the image of a `p`-th power vanish in characteristic `p`. -/
theorem coeff_single_map_pow_char {L σ : Type*} [Field L] (Φ : L →+* MvPowerSeries σ P) (l : σ)
    (x : L) : coeff (Finsupp.single l 1) (Φ (x ^ p)) = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
  have hq : ((q : P) + 1) = 0 := by exact_mod_cast CharP.cast_eq_zero P (q + 1)
  rw [(isDerivationAlong_coeff_single Φ l).map_pow (Subfield.mem_top x) q, hq, zero_mul, zero_mul]

/-- **The linear part after adjoining a `p`-th root.** Under the hypotheses in the module
docstring, the linear part of `Ψ'` at `ι(y)` with the `a`-th entry replaced by `z` has nonzero
determinant. -/
theorem det_linearPart_update_ne_zero (ι : M →ₐ[k] M') {B : IntermediateField k M}
    {y : Fin m → M} (hsep : Algebra.IsSeparable (IntermediateField.adjoin B (Set.range y)) M)
    (Ψ : M →+* MvPowerSeries (Fin m) P) (hΨB : ∀ b ∈ B, ∃ x, Ψ b = C x)
    (hA : (derivMatrix y fun l h => coeff (Finsupp.single l 1) (Ψ h)).det ≠ 0) {f : M}
    {a : Fin m} (hfa : gradientCoords y (fun l h => coeff (Finsupp.single l 1) (Ψ h)) f a ≠ 0)
    {z : M'} (hz : z ^ p = ι f) {c : Fin m → MvPowerSeries (Fin m) P}
    (hc0 : ∀ l, constantCoeff (c l) = 0) {i : Fin m}
    (hker : ∀ u : Fin m → P, (Matrix.of fun a b => coeff (Finsupp.single b 1) (c a)) *ᵥ u = 0 →
      ∀ l, l ≠ i → u l = 0)
    (Ψ' : M' →+* MvPowerSeries (Fin m) P) (hΨ' : ∀ h, Ψ' (ι h) = subst c (Ψ h))
    (hzi : coeff (Finsupp.single i 1) (Ψ' z) ≠ 0) :
    (Matrix.of fun b l => coeff (Finsupp.single l 1)
      (Ψ' (Function.update (fun b => ι (y b)) a z b))).det ≠ 0 := by
  classical
  set δ : Fin m → M → P := fun l h => coeff (Finsupp.single l 1) (Ψ h) with hδ
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hrow : ∀ b, ∑ l, coeff (Finsupp.single l 1)
      (Ψ' (Function.update (fun b => ι (y b)) a z b)) * u l = 0 := fun b => congrFun hu b
  obtain ⟨v, hv⟩ : ∃ v, v = (Matrix.of fun a b => coeff (Finsupp.single b 1) (c a)) *ᵥ u :=
    ⟨_, rfl⟩
  have hι : ∀ h, ∑ l, coeff (Finsupp.single l 1) (Ψ' (ι h)) * u l = ∑ k, v k * δ k h :=
    fun h => by
      simp only [hΨ', coeff_single_subst hc0, hv, hδ, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Finset.sum_mul]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring)
  obtain ⟨E, hE⟩ : ∃ E : M → P, E = fun x => 0 - ∑ k, v k * δ k x := ⟨_, rfl⟩
  have hEx : ∀ x, E x = 0 - ∑ k, v k * δ k x := fun x => by rw [hE]
  have hD : IsDerivationAlong (RingHom.comp constantCoeff Ψ) ⊤ E := by
    rw [hE]
    exact (⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩ :
      IsDerivationAlong (RingHom.comp constantCoeff Ψ) ⊤ fun _ => (0 : P)).sub_sum_mul Finset.univ
      (fun k _ => isDerivationAlong_coeff_single Ψ k) v
  have hC : ∀ l, ∀ b ∈ B, δ l b = 0 := fun l b hb => by
    obtain ⟨x, hx⟩ := hΨB b hb
    simp [hδ, hx, coeff_C]
  have hDB : ∀ b ∈ B, E b = 0 := fun b hb => by simp [hEx, fun l => hC l b hb]
  have hDf : E f = 0 := by
    have h := hι f
    rw [← hz] at h
    simp only [coeff_single_map_pow_char, zero_mul, Finset.sum_const_zero] at h
    rw [hEx, ← h, sub_zero]
  have hDy : ∀ b, b ≠ a → E (y b) = 0 := fun b hb => by
    have h := hrow b
    simp only [Function.update_of_ne hb] at h
    rw [hι] at h
    rw [hEx, h, sub_zero]
  have hexp := hD.eq_sum_gradientCoords_mul hsep (fun l => isDerivationAlong_coeff_single Ψ l)
    hC hA (fun _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) hDB (Subfield.mem_top f)
  have hsum : ∑ b, gradientCoords y δ f b * E (y b) = gradientCoords y δ f a * E (y a) :=
    Fintype.sum_eq_single a fun b hb => by rw [hDy b hb, mul_zero]
  have hDa : E (y a) = 0 :=
    (mul_eq_zero.1 (hsum.symm.trans (hexp.symm.trans hDf))).resolve_left hfa
  have hD0 : ∀ x, E x = 0 := fun x =>
    hD.eq_zero_of_isSeparable_adjoin hsep (fun _ _ => Subfield.mem_top _)
      (fun _ => Subfield.mem_top _) hDB
      (fun b => by
        rcases eq_or_ne b a with rfl | hb
        exacts [hDa, hDy b hb]) (Subfield.mem_top x)
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA (by
    funext b
    have h := hD0 (y b)
    rw [hEx, zero_sub, neg_eq_zero] at h
    simp only [derivMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans h)
  have hul := hker u (hv.symm.trans hv0)
  have hs : ∑ l, coeff (Finsupp.single l 1) (Ψ' z) * u l =
      coeff (Finsupp.single i 1) (Ψ' z) * u i :=
    Fintype.sum_eq_single i fun l hl => by rw [hul l hl, mul_zero]
  have hui : u i = 0 := by
    have h := hrow a
    rw [Function.update_self, hs] at h
    exact (mul_eq_zero.1 h).resolve_left hzi
  exact hu0 (funext fun l => by
    rcases eq_or_ne l i with rfl | hl
    exacts [hui, hul l hl])

end Singularity.Polydisc
