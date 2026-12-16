/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.TransportPoint

/-!
# The inverse point of a transport and the evaluation bound

This file is part 3 of the proof of the existence of transports, an open step of the re-cut of
item F41 of the plan for Statement F (issue #1434). It evaluates the inverse of an induced pair at
the displacement of a point of the curve, and bounds the values of a point of the curve on
`K'`-combinations of `η(K)` by the sup norm of the corresponding Taylor series.

* The inverse point. Let `σ` and `σ'` be families of series with integral coefficients and no
  constant terms, and `φ` an isometry of `P` with left inverse `ψ`, such that twisting by `ψ` and
  `σ'` and then by `φ` and `σ` is the identity. If `σ(δ') = φ(δ)` for points `δ` and `δ'` of the
  open unit polydisc, then `σ'(δ) = ψ(δ')`
  (`Singularity.Polydisc.hasValueAt_symm_of_subst_map_subst`): evaluate
  `σ(φ(σ'_i)) = X_i` at `δ'`. For an isometry `h` and a pair `(τ, σ)` induced by `h`, the
  inverse pair `(τ', σ')` takes the displacement `δ` of a point of the curve to `h⁻¹(δ')`
  (`Singularity.Arc.GenericFrameSetting.hasValueAt_inverse_point`).
* The evaluation bound. Let `x` be a point of the curve bounded and close to the inclusion, with
  displacement `δ = x(u) - u`. For bounded series `c_β` with values `c_β(δ)` and elements `g_β`
  of `K`,
  `|∑_β c_β(δ) x(η(g_β))| ≤ ‖∑_β base(c_β) taylor(η(g_β))‖`
  (`Singularity.Arc.GenericFrameSetting.valuation_sum_le_unitNorm`). The proof writes
  `η(g_β) = ∑_s d_βs z_s` over a family `z` of `A` with `|z_s| ≤ 1`, orthonormal over `K'`. Then
  `x(d) = T(d)(δ)` turns the sum into `∑_s c'_s(δ) x(z_s)` with `c'_s = ∑_β c_β T(d_βs)`, each
  value `c'_s(δ)` is at most `‖c'_s‖`, and the orthonormality of `z` bounds `‖c'_s‖` by the sup
  norm of `∑_s base(c'_s) taylor(z_s) = ∑_β base(c_β) taylor(η(g_β))`.

## Main results

* `Singularity.Polydisc.hasValueAt_symm_of_subst_map_subst`: values of a right inverse.
* `Singularity.Arc.GenericFrameSetting.hasValueAt_inverse_point`: the inverse point of a
  transport.
* `Singularity.Arc.GenericFrameSetting.valuation_sum_le_unitNorm`: the evaluation bound.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Values of a right inverse.** Over a spherically complete field, let `σ` and `σ'` be families
of series with integral coefficients and no constant terms, and `φ` an isometry with left inverse
`ψ`, such that moving by `ψ`, substituting `σ'`, moving by `φ` and substituting `σ` is the
identity. If `σ` takes the value `φ(δ)` at `δ'`, for points `δ` and `δ'` of the open unit polydisc,
then `σ'` takes the value `ψ(δ')` at `δ`. -/
theorem hasValueAt_symm_of_subst_map_subst (hsc : IsSphericallyComplete w)
    {σ σ' : Fin j → MvPowerSeries (Fin j) P} (hσ : ∀ i, HasIntegralCoeffs w (σ i))
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hσ' : ∀ i, HasIntegralCoeffs w (σ' i) ∧ constantCoeff (σ' i) = 0) {φ ψ : P →+* P}
    (hφ : ∀ x, w (φ x) = w x) (hψφ : ∀ x, ψ (φ x) = x)
    (hinv : ∀ F, subst σ (MvPowerSeries.map φ (subst σ' (MvPowerSeries.map ψ F))) = F)
    {δ δ' : Fin j → P} (hδ : InOpenUnitPolydisc w δ) (hδ' : InOpenUnitPolydisc w δ')
    (hv : ∀ i, HasValueAt w δ' (σ i) (φ (δ i))) (i : Fin j) :
    HasValueAt w δ (σ' i) (ψ (δ' i)) := by
  have hy := HasIntegralCoeffs.hasValueAt_valueAt hsc (hσ' i).1 hδ
  have e : subst σ (MvPowerSeries.map φ (σ' i)) = X i := by
    have h := hinv (X i)
    rwa [MvPowerSeries.map_X, subst_X (hasSubst_of_constantCoeff_zero fun m => (hσ' m).2)] at h
  have h1 := HasValueAt.subst hsc hσ hσ0 ((hσ' i).1.isUnitBounded.map_of_isometry φ hφ) hδ'
    (b := fun m => φ (δ m)) hv (hy.map φ hφ)
  rw [e] at h1
  rw [← h1.unique (hasValueAt_X δ' i), hψφ]
  exact hy

end Polydisc

namespace Arc

open Polydisc Hull

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)

/-- **The inverse point of a transport.** Let `h` be an isometry of `P`, `(τ, σ)` a pair induced
by `h`, and `σ'` a family of series with integral coefficients and no constant terms such that
twisting by `h⁻¹` and `σ'` is a right inverse of twisting by `h` and `σ`, as given by
`Singularity.Arc.GenericFrameSetting.exists_inverse_of_isInducedPair`. If `σ(δ') = h(δ)` for
points `δ` and `δ'` of the open unit polydisc, then `σ'(δ) = h⁻¹(δ')`. -/
theorem hasValueAt_inverse_point {h : S.P ≃ₐ[k] S.P} (hh : ∀ z, S.w (h z) = S.w z)
    {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P} {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P}
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    {σ' : Fin S.j → MvPowerSeries (Fin S.j) S.P}
    (hσ' : ∀ i, HasIntegralCoeffs S.w (σ' i) ∧ constantCoeff (σ' i) = 0)
    (hinv : ∀ F : MvPowerSeries (Fin S.j) S.P,
      subst σ (MvPowerSeries.map (h : S.P →+* S.P)
        (subst σ' (MvPowerSeries.map (h.symm : S.P →+* S.P) F))) = F)
    {δ δ' : Fin S.j → S.P} (hδ : InOpenUnitPolydisc S.w δ) (hδ' : InOpenUnitPolydisc S.w δ')
    (hv : ∀ i, HasValueAt S.w δ' (σ i) (h (δ i))) (i : Fin S.j) :
    HasValueAt S.w δ (σ' i) (h.symm (δ' i)) :=
  hasValueAt_symm_of_subst_map_subst S.isLarge.isSphericallyComplete (fun m => hτσ.2.2.1.1 m)
    hτσ.2.2.2.1 hσ' (φ := (h : S.P →+* S.P)) (ψ := (h.symm : S.P →+* S.P)) hh
    (fun z => h.symm_apply_apply z) hinv hδ hδ' hv i

/-- **The evaluation bound.** Let `x` be a point of the curve bounded and close to the inclusion,
with displacement `δ = x(u) - u`. For bounded series `c_β` with values `e_β` at `δ` and elements
`g_β` of `K`, the absolute value of `∑_β e_β x(η(g_β))` is at most the sup norm of
`∑_β base(c_β) taylor(η(g_β))`. -/
theorem valuation_sum_le_unitNorm {x : S.A →+* S.P}
    (hx : IsBoundedCloseToInclusion S.w S.K' S.A x) {m : ℕ}
    {c : Fin m → MvPowerSeries (Fin S.j) S.P} (hc : ∀ β, IsUnitBounded S.w (c β)) (g : Fin m → K)
    {e : Fin m → S.P}
    (he : ∀ β, HasValueAt S.w (fun i => x ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i) (c β)
      (e β)) :
    (S.w (∑ β, e β * x ⟨S.η (g β), S.mem_A (g β)⟩) : ℝ) ≤
      unitNorm S.w (∑ β, subst G.base (c β) * G.taylor ⟨S.η (g β), S.mem_A (g β)⟩) := by
  have hsc := S.isLarge.isSphericallyComplete
  have hδ := S.inOpenUnitPolydisc_displacement hx
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  obtain ⟨r, y, d, hy1, hdK, hηd, hy⟩ := G.exists_orthonormal_span m g
  obtain ⟨dk, rfl⟩ : ∃ dk : Fin m → Fin r → S.K', (fun β s => (dk β s : S.P)) = d :=
    ⟨fun β s => ⟨d β s, hdK β s⟩, rfl⟩
  -- `η(g_β) = ∑_s d_βs z_s` in the ring of the curve
  have e1 : ∀ β, (⟨S.η (g β), S.mem_A (g β)⟩ : S.A) =
      ∑ s, (⟨dk β s, S.mem_A_of_mem_K' (dk β s).2⟩ : S.A) * y s := by
    intro β
    apply Subtype.ext
    change S.η (g β) = _
    rw [hηd β]
    simp
  -- the sum is `∑_s c'_s(δ) x(z_s)`
  have e2 : ∑ β, e β * x ⟨S.η (g β), S.mem_A (g β)⟩ =
      ∑ s, (∑ β, e β * x ⟨dk β s, S.mem_A_of_mem_K' (dk β s).2⟩) * x (y s) := by
    have hx' : ∀ β, x ⟨S.η (g β), S.mem_A (g β)⟩ =
        ∑ s, x ⟨dk β s, S.mem_A_of_mem_K' (dk β s).2⟩ * x (y s) := fun β => by
      rw [e1 β, map_sum]
      simp only [map_mul]
    simp only [hx', Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hc' : ∀ s, IsUnitBounded S.w (∑ β, c β * S.taylorK' (dk β s)) := fun s =>
    isUnitBounded_finsetSum _ fun β => (hc β).mul (S.isUnitBounded_taylorK' _)
  have hv' : ∀ s, HasValueAt S.w (fun i => x ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i)
      (∑ β, c β * S.taylorK' (dk β s))
      (∑ β, e β * x ⟨dk β s, S.mem_A_of_mem_K' (dk β s).2⟩) := fun s =>
    HasValueAt.sum fun β _ => (he β).mul hsc (hc β) (S.isUnitBounded_taylorK' _) hδ
      (S.hasValueAt_taylorK' hx (dk β s))
  -- the Taylor series of `η(g_β)` in the orthonormal family
  have hT : ∀ β, G.taylor ⟨S.η (g β), S.mem_A (g β)⟩ =
      ∑ s, subst G.base (S.taylorK' (dk β s)) * G.taylor (y s) := by
    intro β
    rw [e1 β, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, G.taylor_K']
  have hF : ∑ s, subst G.base (∑ β, c β * S.taylorK' (dk β s)) * G.taylor (y s) =
      ∑ β, subst G.base (c β) * G.taylor ⟨S.η (g β), S.mem_A (g β)⟩ := by
    simp only [hT, ← substAlgHom_apply hb, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  have hterm : ∀ s ∈ Finset.univ,
      S.w ((∑ β, e β * x ⟨dk β s, S.mem_A_of_mem_K' (dk β s).2⟩) * x (y s)) ≤
        ⟨unitNorm S.w (∑ β, subst G.base (c β) * G.taylor ⟨S.η (g β), S.mem_A (g β)⟩),
          unitNorm_nonneg _⟩ := by
    intro s _
    rw [map_mul]
    refine (mul_le_of_le_one_right' ((hx.1 (y s)).trans (hy1 s))).trans ?_
    refine NNReal.coe_le_coe.1 ?_
    exact ((hv' s).valuation_le_unitNorm (hc' s) fun i => (hδ i).le).trans
      ((G.orthonormal r y hy1 hy _ hc' s).trans_eq (congrArg (unitNorm S.w) hF))
  rw [e2]
  exact NNReal.coe_le_coe.2 (S.w.map_sum_le hterm)

end GenericFrameSetting

end Arc

end Singularity
