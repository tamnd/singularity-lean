/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.OrbitResidue

/-!
# Lifting relations to a generic transporter

This file is the fourth part of item D3-a of the split of item F33 of the plan for the proof of
Statement F (issue #1434). Let `x` and `e` be points over a field `L ⊇ k₁ ⊇ κ`, and let `S` be a
family of matrices `s` over `κ` such that, for each `s`, the point `(A(s) x, s e)` satisfies a
polynomial relation `Φ` over `k₁`, where `A(s) = a(s) / μ(s)` is a rational matrix. Then `Φ` also
holds at the generic point: at `(A(y) x, z e)` in `L((t^ℝ))`, where `z` is a generic point of `S`
over `κ((t^ℝ))` and `y` is its image in `k₁((t^ℝ))` (`Singularity.Wound.aeval_lift_eq_zero`).

The file also computes the residue of such a lifted point
(`Singularity.Wound.residue_sum_hahnMap_mul_C`), and writes an equation of `e_i` over the
polynomials in `x` as a polynomial relation in `(x, e)` (`Singularity.Wound.aeval_eval₂_rename`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

section Lift

variable {κ k₁ L : Type*} [Field κ] [Field k₁] [Field L] [Algebra κ k₁] [Algebra k₁ L]
  [Algebra κ L] [IsScalarTower κ k₁ L]

/-- The maps of Hahn series induced by `κ → k₁` and `k₁ → L` compose to the map induced by
`κ → L`. -/
theorem hahnMap_algebraMap_hahnMap (w : HahnSeries ℝ κ) :
    hahnMap (algebraMap k₁ L) (hahnMap (algebraMap κ k₁) w) = hahnMap (algebraMap κ L) w := by
  ext g
  rw [coeff_hahnMap, coeff_hahnMap, coeff_hahnMap, ← IsScalarTower.algebraMap_apply]

/-- Evaluating the image over `L` of a polynomial over `k₁` at a point over `κ` is the image of
its value in `k₁`. -/
theorem aeval_algebraMap_map {τ : Type*} (s : τ → κ) (P : MvPolynomial τ k₁) :
    aeval (fun q => algebraMap κ L (s q)) (map (algebraMap k₁ L) P) =
      algebraMap k₁ L (aeval (fun q => algebraMap κ k₁ (s q)) P) := by
  rw [aeval_map_algebraMap L, ← aeval_algebraMap_apply]
  exact congrArg (fun f => aeval f P) (funext fun q => IsScalarTower.algebraMap_apply κ k₁ L (s q))

/-- Evaluating `Φ` at the sums `∑_l X_{bl} x_l` and `∑_l X_{il} e_l` and then at `v` is evaluating
`Φ` at the sums `∑_l v_{bl} x_l` and `∑_l v_{il} e_l`. -/
theorem aeval_aeval_sum_X_mul_C {m N : ℕ} {R : Type*} [CommRing R] [Algebra k₁ R] [Algebra L R]
    [IsScalarTower k₁ L R] (x : Fin m → L) (e : Fin N → L) (Φ : MvPolynomial (Fin m ⊕ Fin N) k₁)
    (v : (Fin m × Fin m) ⊕ (Fin N × Fin N) → R) :
    aeval v (aeval (Sum.elim (fun b => ∑ l, X (Sum.inl (b, l)) * C (x l))
        (fun i => ∑ l, X (Sum.inr (i, l)) * C (e l))) Φ) =
      aeval (Sum.elim (fun b => ∑ l, v (Sum.inl (b, l)) * algebraMap L R (x l))
        (fun i => ∑ l, v (Sum.inr (i, l)) * algebraMap L R (e l))) Φ := by
  rw [← AlgHom.restrictScalars_apply k₁, comp_aeval_apply]
  refine congrArg (fun f => aeval f Φ) (funext fun j => ?_)
  rcases j with b | i
  · simp only [Sum.elim_inl, AlgHom.restrictScalars_apply, map_sum, map_mul, aeval_X, aeval_C]
  · simp only [Sum.elim_inr, AlgHom.restrictScalars_apply, map_sum, map_mul, aeval_X, aeval_C]

variable {m N : ℕ}

/-- **Lifting relations to a generic transporter.** Let `S` be a family of matrices `s` over `κ`
with a generic point `z` over `κ((t^ℝ))`, and let `μ` and `a` be polynomials over `k₁` with `μ`
nonzero on `S` and at the image `y` of `z` in `k₁((t^ℝ))`. If a relation `Φ` over `k₁` holds at
`(A(s) x, s e)` for every `s ∈ S`, where `A(s) = a(s) / μ(s)`, then it holds at `(A(y) x, z e)`
in `L((t^ℝ))`. -/
theorem aeval_lift_eq_zero {x : Fin m → L} {e : Fin N → L} {S : Set (Fin N × Fin N → κ)}
    {z : Fin N × Fin N → HahnSeries ℝ κ}
    (hz : ∀ f : MvPolynomial (Fin N × Fin N) κ, (∀ s ∈ S, eval s f = 0) → aeval z f = 0)
    {μ : MvPolynomial (Fin N × Fin N) k₁}
    {a : Matrix (Fin m) (Fin m) (MvPolynomial (Fin N × Fin N) k₁)}
    (hμ : ∀ s ∈ S, aeval (fun q => algebraMap κ k₁ (s q)) μ ≠ 0)
    (hμz : aeval (fun q => hahnMap (algebraMap κ k₁) (z q)) μ ≠ 0)
    (Φ : MvPolynomial (Fin m ⊕ Fin N) k₁)
    (hΦ : ∀ s ∈ S, aeval (Sum.elim
        (fun b => ∑ l, algebraMap k₁ L (ratMat μ a (fun q => algebraMap κ k₁ (s q)) b l) * x l)
        (fun i => ∑ l, algebraMap κ L (s (i, l)) * e l)) Φ = 0) :
    aeval (Sum.elim
        (fun b => ∑ l, hahnMap (algebraMap k₁ L)
          (ratMat μ a (fun q => hahnMap (algebraMap κ k₁) (z q)) b l) * HahnSeries.C (x l))
        (fun i => ∑ l, hahnMap (algebraMap κ L) (z (i, l)) * HahnSeries.C (e l))) Φ = 0 := by
  classical
  set ψ := hahnMap (Γ := ℝ) (algebraMap k₁ L) with hψ
  set y₁ : Fin N × Fin N → HahnSeries ℝ k₁ := fun q => hahnMap (algebraMap κ k₁) (z q)
  set y : Fin N × Fin N → HahnSeries ℝ L := fun q => hahnMap (algebraMap κ L) (z q) with hy_def
  have hyy : y = fun q => ψ (y₁ q) := funext fun q => (hahnMap_algebraMap_hahnMap (z q)).symm
  have hy : ∀ f : MvPolynomial (Fin N × Fin N) κ, (∀ s ∈ S, eval s f = 0) → aeval y f = 0 :=
    fun f hf => by rw [hy_def, aeval_hahnMap, hz f hf, map_zero]
  have hψy : ∀ P : MvPolynomial (Fin N × Fin N) k₁,
      aeval y (map (algebraMap k₁ L) P) = ψ (aeval y₁ P) := fun P => by
    rw [hyy, aeval_hahnMap_map]
  have hμy : aeval y (map (algebraMap k₁ L) μ) ≠ 0 := by
    rw [hψy]
    intro h
    refine hμz ((Valuation.zero_iff Charts.absVal).1 ?_)
    rw [← absVal_hahnMap (algebraMap k₁ L), ← hψ, h, map_zero]
  -- The relation as a polynomial over `L` in the entries of `A` and of `s`.
  have h := aeval_div_eq_zero_of_forall (K₁ := L) (R := HahnSeries ℝ L) hy
    (a := fun q : Fin m × Fin m => map (algebraMap k₁ L) (a q.1 q.2))
    (fun s hs => by rw [aeval_algebraMap_map]; exact (map_ne_zero _).2 (hμ s hs)) hμy
    (aeval (Sum.elim (fun b => ∑ l, X (Sum.inl (b, l)) * C (x l))
      (fun i => ∑ l, X (Sum.inr (i, l)) * C (e l))) Φ)
    fun s hs => by
      refine (aeval_aeval_sum_X_mul_C x e Φ _).trans
        (Eq.trans (congrArg (fun f => aeval f Φ) (funext fun j => ?_)) (hΦ s hs))
      rcases j with b | i
      · simp only [Sum.elim_inl, aeval_algebraMap_map, Algebra.algebraMap_self, RingHom.id_apply,
          ratMat, map_div₀]
      · simp only [Sum.elim_inr, Algebra.algebraMap_self, RingHom.id_apply]
  refine Eq.trans (congrArg (fun f => aeval f Φ) (funext fun j => ?_))
    ((aeval_aeval_sum_X_mul_C x e Φ _).symm.trans h)
  rcases j with b | i
  · simp only [Sum.elim_inl, hψy, ratMat, map_div₀, algebraMap_hahnSeries_eq_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  · simp only [Sum.elim_inr, hy_def, algebraMap_hahnSeries_eq_C, Algebra.algebraMap_self,
      RingHom.id_apply]

/-- A lifted coordinate `∑_l ψ(w_l) C(c_l)`, with `|w_l| ≤ 1`, has absolute value at most `1`. -/
theorem absVal_sum_hahnMap_mul_C_le_one {ι : Type*} [Fintype ι] {w : ι → HahnSeries ℝ k₁}
    (hw : ∀ l, Charts.absVal (w l) ≤ 1) (c : ι → L) :
    Charts.absVal (∑ l, hahnMap (algebraMap k₁ L) (w l) * HahnSeries.C (c l)) ≤ 1 := by
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul, absVal_hahnMap]
  exact mul_le_one' (hw l) (Charts.absVal_C_le_one _)

/-- The residue of a lifted coordinate `∑_l ψ(w_l) C(c_l)` is `∑_l res(w_l) c_l`. -/
theorem residue_sum_hahnMap_mul_C {ι : Type*} [Fintype ι] {w : ι → HahnSeries ℝ k₁}
    (hw : ∀ l, Charts.absVal (w l) ≤ 1) (c : ι → L) :
    Charts.residue (∑ l, hahnMap (algebraMap k₁ L) (w l) * HahnSeries.C (c l)) =
      ∑ l, algebraMap k₁ L (Charts.residue (w l)) * c l := by
  rw [Charts.residue, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := Monomialization.residue_mul (f := hahnMap (algebraMap k₁ L) (w l))
    (g := HahnSeries.C (c l)) (by rw [absVal_hahnMap]; exact hw l) (Charts.absVal_C_le_one (c l))
  rw [Monomialization.residue_C] at h
  exact h.trans (by rw [Charts.residue, Charts.residue, coeff_hahnMap])

end Lift

section Equation

variable {k₁ : Type*} [Field k₁] {m N : ℕ}

/-- An equation of `e_i` with coefficients polynomials in `x` is a polynomial relation in
`(x, e)`. -/
theorem aeval_eval₂_rename {R : Type*} [CommRing R] [Algebra k₁ R]
    (F : Polynomial (MvPolynomial (Fin m) k₁)) (i : Fin N) (v : Fin m ⊕ Fin N → R) :
    aeval v (F.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr i))) =
      F.eval₂ (aeval (v ∘ Sum.inl)).toRingHom (v (Sum.inr i)) := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, AlgHom.coe_toRingHom, aeval_X]
  congr 1
  exact RingHom.ext fun q => by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

end Equation

end Wound

end Singularity
