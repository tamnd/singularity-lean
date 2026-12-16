/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FrobeniusBasis
import Singularity.Flows.Proof.Model.ChartCoordinates
import Singularity.Flows.Proof.Model.VirtualWeight

/-!
# Box orthogonal values of virtual coordinates

Item F41 of the plan for Statement F (issue #1434), tensor norm, part 2. Let
`Φ : F → P[[X]]` be virtual coordinates over `η : F → P` for an absolute value `w` of `P`, in
finitely many variables. For the box `q = p^D` we choose elements `g_J ∈ F`, one for each exponent
`J < q`, such that the truncations of the `Φ(g_J) / η(g_J)` to the box are orthonormal up to any
factor `c > 1`: for every family `Z_J`,
`max_J |Z_J| |η(g_J)| ≤ c max_I |∑_J Z_J coeff_I Φ(g_J)|`.

## The proof

Write `β` for the box. By the bounded representations of monomials
(`Singularity.Model.IsVirtualCoordinates.exists_weightLE_monomial`) each monomial `X^K` with
`K ∈ β` agrees in the box with `∑_h y_{K,h} Φ(h)` where `|y_{K,h}| |η(h)| ≤ C`, and `C` tends to
`1` with `c`. Put `u_h = (coeff_I Φ(h) / η(h))_I`, a vector of norm at most `1`, and
`γ_{K,h} = y_{K,h} η(h)`, of absolute value at most `C`. Then `∑_h γ_{K,h} u_h` is the unit vector
`e_K`, so the identity matrix is a product of a `β × H` matrix with entries at most `C` and an
`H × β` matrix with entries at most `1`. Expanding the determinant of the identity row by row
shows that some choice `f : β → H` of rows has `1 ≤ C^|β| |det (u_{f J})|`
(`Singularity.Model.exists_one_le_pow_mul_det`). By Cramer's rule a matrix `M` with entries at most
`1` satisfies `|det M| |Z_J| ≤ max_I |(Z M)_I|`, since `Z det M = (Z M) adj M`
(`Singularity.Model.valuation_det_mul_le`).

## Main results

* `Singularity.Model.exists_det_ne_zero_valuation_le`: the selection of rows, for any field.
* `Singularity.Model.IsVirtualCoordinates.exists_boxOrthogonal`: the box orthogonal elements
  `g_J`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

noncomputable section

namespace Singularity

open MvPowerSeries NNReal

open scoped Matrix

namespace Model

section Select

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {β τ : Type*} [Fintype β] [DecidableEq β]
  [Fintype τ]

/-- A determinant with entries of absolute value at most `1` has absolute value at most `1`. -/
theorem valuation_det_le_one {M : Matrix β β P} (h : ∀ i j, w (M i j) ≤ 1) : w M.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine w.map_sum_le fun e _ => ?_
  have hs : w ((Equiv.Perm.sign e : ℤ) : P) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;> simp [hs]
  rw [map_mul, hs, one_mul, map_prod]
  calc ∏ i, w (M (e i) i) ≤ ∏ _i : β, (1 : ℝ≥0) := Finset.prod_le_prod fun i _ => h _ _
    _ = 1 := Finset.prod_const_one

/-- The adjugate of a matrix with entries of absolute value at most `1` has entries of absolute
value at most `1`. -/
theorem valuation_adjugate_le_one {M : Matrix β β P} (h : ∀ i j, w (M i j) ≤ 1) (i j : β) :
    w (M.adjugate i j) ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine valuation_det_le_one fun a b => ?_
  rcases eq_or_ne a j with rfl | ha
  · rw [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp
  · rw [Matrix.updateRow_ne ha]
    exact h a b

/-- **Cramer's bound.** If `M` has entries of absolute value at most `1` and every entry of the
row vector `Z M` has absolute value at most `B`, then `|det M| |Z_J| ≤ B`, since
`Z det M = (Z M) adj M`. -/
theorem valuation_det_mul_le {M : Matrix β β P} (hM : ∀ i j, w (M i j) ≤ 1) {Z : β → P}
    {B : ℝ≥0} (hZ : ∀ I, w (∑ J, Z J * M J I) ≤ B) (J : β) : w M.det * w (Z J) ≤ B := by
  have h := congrFun (show Z ᵥ* M ᵥ* M.adjugate = M.det • Z by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) J
  rw [Pi.smul_apply, smul_eq_mul] at h
  rw [← map_mul, ← h]
  show w (∑ I, (∑ K, Z K * M K I) * M.adjugate I J) ≤ B
  refine w.map_sum_le fun I _ => ?_
  rw [map_mul]
  calc w (∑ K, Z K * M K I) * w (M.adjugate I J) ≤ B * 1 :=
        mul_le_mul' (hZ I) (valuation_adjugate_le_one hM I J)
    _ = B := mul_one B

/-- **Selection of rows.** If the unit vectors `e_I` are combinations `∑_t γ_{I t} u_t` with
coefficients at most `C`, then some choice of rows `u_{f J}` has `1 ≤ C^|β| |det|`. Expand the
determinant of the identity in each row. -/
theorem exists_one_le_pow_mul_det (u : τ → β → P) (γ : β → τ → P) {C : ℝ≥0}
    (hγ : ∀ I t, w (γ I t) ≤ C) (hsum : ∀ I, ∑ t, γ I t • u t = Pi.single I 1) :
    ∃ f : β → τ, 1 ≤ C ^ Fintype.card β * w (Matrix.of fun J I => u (f J) I).det := by
  have h1 : (Matrix.of fun I => ∑ t, γ I t • u t : Matrix β β P) = 1 := by
    ext I K
    rw [Matrix.of_apply, hsum I, Matrix.one_eq_pi_single]
  have h2 : (1 : P) = ∑ f : β → τ, (∏ I, γ I (f I)) * (Matrix.of fun J I => u (f J) I).det := by
    rw [← Matrix.det_one (n := β), ← h1]
    change Matrix.detRowAlternating.toMultilinearMap (fun I => ∑ t, γ I t • u t) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  by_contra! hlt
  have h3 : w (1 : P) < 1 := by
    rw [h2]
    refine w.map_sum_lt one_ne_zero fun f _ => ?_
    calc w ((∏ I, γ I (f I)) * (Matrix.of fun J I => u (f J) I).det)
        = (∏ I, w (γ I (f I))) * w (Matrix.of fun J I => u (f J) I).det := by
          rw [map_mul, map_prod]
      _ ≤ C ^ Fintype.card β * w (Matrix.of fun J I => u (f J) I).det := by
          refine mul_le_mul' ?_ le_rfl
          calc ∏ I, w (γ I (f I)) ≤ ∏ _I : β, C := Finset.prod_le_prod fun I _ => hγ _ _
            _ = C ^ Fintype.card β := by rw [Finset.prod_const, Finset.card_univ]
      _ < 1 := hlt f
  rw [map_one] at h3
  exact lt_irrefl 1 h3

/-- **Orthogonal rows.** Under the hypotheses of `Singularity.Model.exists_one_le_pow_mul_det`,
with `|u_t| ≤ 1`, some choice of rows `u_{f J}` is independent and satisfies
`|Z_J| ≤ C^|β| max_I |∑_J Z_J u_{f J, I}|`. -/
theorem exists_det_ne_zero_valuation_le (u : τ → β → P) (hu : ∀ t I, w (u t I) ≤ 1)
    (γ : β → τ → P) {C : ℝ≥0} (hγ : ∀ I t, w (γ I t) ≤ C)
    (hsum : ∀ I, ∑ t, γ I t • u t = Pi.single I 1) :
    ∃ f : β → τ, (Matrix.of fun J I => u (f J) I).det ≠ 0 ∧ ∀ (Z : β → P) (B : ℝ≥0),
      (∀ I, w (∑ J, Z J * u (f J) I) ≤ B) → ∀ J, w (Z J) ≤ C ^ Fintype.card β * B := by
  obtain ⟨f, hf⟩ := exists_one_le_pow_mul_det u γ hγ hsum
  refine ⟨f, fun h0 => ?_, fun Z B hZ J => ?_⟩
  · rw [h0, map_zero, mul_zero] at hf
    exact not_le.2 one_pos hf
  have h := valuation_det_mul_le (M := Matrix.of fun J I => u (f J) I)
    (fun i j => by simpa only [Matrix.of_apply] using hu (f i) j)
    (fun I => by simpa only [Matrix.of_apply] using hZ I) J
  calc w (Z J) = 1 * w (Z J) := (one_mul _).symm
    _ ≤ C ^ Fintype.card β * w (Matrix.of fun J I => u (f J) I).det * w (Z J) :=
        mul_le_mul' hf le_rfl
    _ = C ^ Fintype.card β * (w (Matrix.of fun J I => u (f J) I).det * w (Z J)) := mul_assoc _ _ _
    _ ≤ C ^ Fintype.card β * B := mul_le_mul' le_rfl h

end Select

section Virtual

open Singularity.Algebra

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {σ : Type*}

/-- Distinct exponents in a box give distinct monomials. -/
theorem boxExp_injective [Fintype σ] {q : ℕ} : Function.Injective (boxExp (σ := σ) (q := q)) :=
  fun I K h => funext fun i => Fin.ext (by simpa only [boxExp_apply] using congrArg (· i) h)

namespace IsVirtualCoordinates

variable {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P}

/-- The product `η(h) (coeff_u Φ(h) / η(h))` is `coeff_u Φ(h)`, also when `η(h) = 0`. -/
theorem mul_coeff_div (hΦ : IsVirtualCoordinates p w η Φ) (h : F) (u : σ →₀ ℕ) :
    η h * (coeff u (Φ h) / η h) = coeff u (Φ h) := by
  rcases eq_or_ne (η h) 0 with h0 | h0
  · have hc := hΦ.valuation_coeff_le h u
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at hc
    rw [h0, hc, zero_mul]
  · rw [mul_div_assoc', mul_div_cancel_left₀ _ h0]

/-- **Box orthogonal elements.** For `c₀ > 1` there are `g_J ∈ F` with `η(g_J) ≠ 0`, one for
each exponent `J` in the box `p^D`, such that every family `Z_J` satisfies
`|Z_J| |η(g_J)| ≤ c₀ max_I |∑_J Z_J coeff_I Φ(g_J)|`. -/
theorem exists_boxOrthogonal [Fintype σ] [DecidableEq σ] (hΦ : IsVirtualCoordinates p w η Φ) (D : ℕ) {c₀ : ℝ≥0}
    (hc₀ : 1 < c₀) :
    ∃ g : (σ → Fin (p ^ D)) → F, (∀ J, η (g J) ≠ 0) ∧
      ∀ (Z : (σ → Fin (p ^ D)) → P) (B : ℝ≥0),
        (∀ I : σ → Fin (p ^ D), w (∑ J, Z J * coeff (boxExp I) (Φ (g J))) ≤ B) →
          ∀ J, w (Z J) * w (η (g J)) ≤ c₀ * B := by
  classical
  obtain ⟨c, hc, hcc₀⟩ :=
    exists_one_lt_pow_le hc₀ (Fintype.card σ * p ^ D * Fintype.card (σ → Fin (p ^ D)))
  choose y hy hbox using fun K : σ → Fin (p ^ D) => hΦ.exists_weightLE_monomial D hc (boxExp K)
  set S : Finset F := Finset.univ.biUnion fun K => (y K).coeff.support
  let u : S → (σ → Fin (p ^ D)) → P := fun h I => coeff (boxExp I) (Φ h) / η h
  let γ : (σ → Fin (p ^ D)) → S → P := fun K h => (y K).coeff h * η h
  have hu : ∀ t I, w (u t I) ≤ 1 := fun t I => by
    simp only [u]
    rw [map_div₀]
    exact div_le_one_of_le₀ (hΦ.valuation_coeff_le _ _) zero_le
  have hdeg : ∀ K : σ → Fin (p ^ D), (boxExp K).degree ≤ Fintype.card σ * p ^ D := fun K => by
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, boxExp K i ≤ ∑ _i : σ, p ^ D :=
          Finset.sum_le_sum fun i _ => by rw [boxExp_apply]; exact (K i).isLt.le
      _ = Fintype.card σ * p ^ D := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hγ : ∀ K t, w (γ K t) ≤ c ^ (Fintype.card σ * p ^ D) := fun K t => by
    simp only [γ]
    rw [map_mul]
    exact (hy K t).trans (pow_le_pow_right₀ hc.le (hdeg K))
  have hsum : ∀ K, ∑ t, γ K t • u t = Pi.single K 1 := fun K => by
    funext I
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, γ, u]
    have hI : ∀ i, boxExp I i < p ^ D := fun i => by rw [boxExp_apply]; exact (I i).isLt
    calc ∑ t : S, (y K).coeff t * η t * (coeff (boxExp I) (Φ t) / η t)
        = ∑ h ∈ S, (y K).coeff h * coeff (boxExp I) (Φ h) := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [mul_assoc, hΦ.mul_coeff_div]
      _ = coeff (boxExp I) (linExt Φ (y K)) := by
          rw [linExt_eq_sum, Finsupp.sum, map_sum]
          simp only [coeff_smul]
          refine (Finset.sum_subset (fun h hh => Finset.mem_biUnion.2
            ⟨K, Finset.mem_univ K, hh⟩) fun h _ hh => ?_).symm
          rw [Finsupp.notMem_support_iff.1 hh, zero_mul]
      _ = Pi.single (M := fun _ => P) K 1 I := by
          rw [← hbox K _ hI, coeff_monomial, Pi.single_apply]
          by_cases hIK : I = K
          · simp [hIK]
          · simp [hIK, boxExp_injective.ne hIK]
  obtain ⟨f, hdet, hf⟩ := exists_det_ne_zero_valuation_le u hu γ hγ hsum
  have hη : ∀ J, η (f J) ≠ 0 := fun J hJ =>
    hdet (Matrix.det_eq_zero_of_row_eq_zero J fun I => by simp [u, hJ])
  refine ⟨fun J => f J, hη, fun Z B hZ J => ?_⟩
  have h := hf (fun J => Z J * η (f J)) B (fun I =>
    (congrArg w (Finset.sum_congr rfl fun J _ => by
      simp only [u]
      rw [mul_assoc, hΦ.mul_coeff_div])).trans_le (hZ I)) J
  show w (Z J) * w (η (f J)) ≤ c₀ * B
  rw [← map_mul]
  refine h.trans (mul_le_mul' ?_ le_rfl)
  rw [← pow_mul]
  exact hcc₀

end IsVirtualCoordinates

end Virtual

end Model

end Singularity
