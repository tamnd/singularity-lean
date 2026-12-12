/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FlowKernel

/-!
# The kernel coordinates of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow. The kernel field of level `k` is the subfield `M_k` of the `x ∈ K'` with `ψ_m(x) = 0` for `0 < m < p^k`. A layer of level `k` is an orthonormal `p`-basis `γ` of `M_k` such that the series `c_l = tay'(γ_l) - γ_l` give coordinates of the kernel of level `k` of the flow map: substitution of `c` is isometric on bounded series, and a bounded series is in the kernel exactly when it is a bounded series in `c`.

## Main definitions

* `Singularity.Model.LineFlow.kernelField`: the kernel field `M_k` of level `k`.
* `Singularity.Model.LineFlow.layerCoord`: the coordinates `c_l = tay'(γ_l) - γ_l`.
* `Singularity.Model.LineFlow.IsLayer`: `γ` is a layer of level `k`.

## Main results

* `Singularity.Model.LineFlow.mem_kernelField`: the membership condition of the kernel field.
* `Singularity.Model.LineFlow.kernelField_zero`: `M_0 = K'`.
* `Singularity.Model.LineFlow.kernelField_succ_le`: `M_{k+1} ≤ M_k`.
* `Singularity.Model.LineFlow.isLayer_zero`: the base coordinates `u` are a layer of level `0`.

## Proof

The kernel field is the image in `P` of the equaliser of the ring maps `ψ` and `C` from `K'` to `K'[[T]]` modulo `T^(p^k)`, so it is a subfield. At level `0` there is no `m` with `0 < m < 1`, the base coordinates `u` are an orthonormal `p`-basis of `K'`, and `tay'(u_l) - u_l = X_l`, so substitution of `c` is the identity.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

open Polydisc

namespace Model

namespace LineFlow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y)

/-- The equaliser of `ψ` and `C` modulo `T^N`: the `x ∈ K'` with `ψ_m(x) = 0` for `0 < m < N`. -/
private def eqLocusMod (N : ℕ) : Subfield Y.T.K' :=
  RingHom.eqLocusField ((Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N})).comp L.ψ)
    ((Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N})).comp PowerSeries.C)

/-- `φ ≡ C x` modulo `T^N` if and only if `φ_m = 0` for `0 < m < N`, when `φ_0 = x`. -/
private theorem mk_eq_mk_iff {F : Type*} [CommRing F] {φ : PowerSeries F} {x : F}
    (hx : PowerSeries.constantCoeff φ = x) {N : ℕ} :
    Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N}) φ =
      Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N}) (PowerSeries.C x) ↔
      ∀ m, 0 < m → m < N → PowerSeries.coeff m φ = 0 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  refine forall_congr' fun m => ⟨fun h hm hmN => ?_, fun h hmN => ?_⟩
  · have h' := h hmN
    rwa [map_sub, PowerSeries.coeff_C, ite_eq_right hm.ne', sub_zero] at h'
  · rw [map_sub, PowerSeries.coeff_C]
    split_ifs with hm
    · rw [hm, PowerSeries.coeff_zero_eq_constantCoeff_apply, hx, sub_self]
    · rw [h (Nat.pos_of_ne_zero hm) hmN, sub_zero]

private theorem mem_eqLocusMod {N : ℕ} {x : Y.T.K'} :
    x ∈ L.eqLocusMod N ↔ ∀ m, 0 < m → m < N → PowerSeries.coeff m (L.ψ x) = 0 :=
  mk_eq_mk_iff (L.constantCoeff_ψ x)

/-- The kernel field `M_k` of level `k`: the `x ∈ K'` with `ψ_m(x) = 0` for `0 < m < p^k`, as a
subfield of `P`. -/
def kernelField (k : ℕ) : Subfield P :=
  (L.eqLocusMod (p ^ k)).map Y.T.K'.subtype

theorem mem_kernelField {k : ℕ} {x : P} : x ∈ L.kernelField k ↔
    ∃ h : x ∈ Y.T.K', ∀ m, 0 < m → m < p ^ k → PowerSeries.coeff m (L.ψ ⟨x, h⟩) = 0 := by
  refine ⟨fun hx => ?_, fun ⟨h, hm⟩ => Subfield.mem_map.2 ⟨⟨x, h⟩, L.mem_eqLocusMod.2 hm, rfl⟩⟩
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
  exact ⟨y.2, L.mem_eqLocusMod.1 hy⟩

theorem kernelField_le (k : ℕ) : L.kernelField k ≤ Y.T.K' :=
  fun _ hx => (L.mem_kernelField.1 hx).1

theorem kernelField_zero : L.kernelField 0 = Y.T.K' := by
  refine le_antisymm (L.kernelField_le 0) fun x hx => L.mem_kernelField.2 ⟨hx, fun m h0 h1 => ?_⟩
  rw [pow_zero] at h1
  omega

theorem kernelField_succ_le (k : ℕ) : L.kernelField (k + 1) ≤ L.kernelField k := by
  intro x hx
  obtain ⟨h, hm⟩ := L.mem_kernelField.1 hx
  exact L.mem_kernelField.2 ⟨h, fun m h0 h1 =>
    hm m h0 (h1.trans_le (Nat.pow_le_pow_right (expChar_pos P p) k.le_succ))⟩

/-- The coordinates `c_l = tay'(γ_l) - γ_l` of a family `γ` in the kernel field of level `k`. -/
def layerCoord {k : ℕ} (γ : Fin (j + 1) → L.kernelField k) (l : Fin (j + 1)) :
    MvPowerSeries (Fin (j + 1)) P :=
  Y.tay' ⟨γ l, L.kernelField_le k (γ l).2⟩ - C (γ l : P)

/-- A layer of level `k`: an orthonormal `p`-basis `γ` of the kernel field of level `k` whose
coordinates `c` give an isometric substitution on bounded series, whose image is the bounded part
of the kernel of level `k` of the flow map. -/
structure IsLayer (k : ℕ) (γ : Fin (j + 1) → L.kernelField k) : Prop where
  isOrthonormalPBasis : IsOrthonormalPBasis p (w.comap (L.kernelField k).subtype) γ
  unitNorm_subst : ∀ g : MvPowerSeries (Fin (j + 1)) P, IsUnitBounded w g →
    unitNorm w (subst (L.layerCoord γ) g) = unitNorm w g
  isKernel_iff : ∀ f : MvPowerSeries (Fin (j + 1)) P, IsUnitBounded w f →
    (L.IsKernel k f ↔ ∃ g, IsUnitBounded w g ∧ f = subst (L.layerCoord γ) g)

/-- The base coordinates `u` are a layer of level `0`. -/
theorem isLayer_zero : ∃ γ, L.IsLayer 0 γ := by
  have hu : ∀ (F : Subfield P) (hF : F = Y.T.K'),
      IsOrthonormalPBasis p (w.comap F.subtype) fun l => (⟨Y.T.u l, hF.ge (Y.T.u l).2⟩ : F) := by
    rintro F rfl
    exact Y.T.isOrthonormalPBasis_u
  have hc : L.layerCoord (fun l => ⟨Y.T.u l, L.kernelField_zero.ge (Y.T.u l).2⟩) = X := by
    funext l
    simp only [layerCoord, Subtype.coe_eta, Y.tay'_u, add_sub_cancel_left]
  refine ⟨_, hu _ L.kernelField_zero, fun g _ => by rw [hc, subst_self, id], fun f hf => ?_⟩
  rw [hc, subst_self]
  exact ⟨fun _ => ⟨f, hf, rfl⟩, fun _ m h0 h1 => absurd h1 (by rw [pow_zero]; omega)⟩

end LineFlow

end Model

end Singularity
