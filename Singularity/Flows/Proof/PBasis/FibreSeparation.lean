/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.BaseHomogeneous
import Singularity.Flows.Proof.Wound.TowerOrbitPairs

/-!
# Separated fibres of the base map

Part of item F25 of Statement F (issue #1434). By Theorem H, the fibres of the base map `β` are
separated, which gives the separation hypothesis of `IsOrthonormalPBasis.adjoin_of_separated`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Separated fibres.** If `f ∘ (X + a) = g(f)` for an isometric `g` and the nonzero points of
the fibre of `f` through `0` have norm at least `ρ`, then so do the `x - a`, for `x ≠ a` in the
fibre through `a`. -/
theorem exists_le_sub_of_valueAt_eq (hsc : IsSphericallyComplete w) {ι : Type*}
    {f : ι → MvPowerSeries (Fin j) P} (hf : ∀ m, IsUnitBounded w (f m)) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) {g : P ≃+* P} (hg : ∀ x, w (g x) = w x)
    (hconj : ∀ m, comp w (pointShift a) (f m) = MvPowerSeries.map (g : P →+* P) (f m))
    {ρ : ℝ≥0} (hρ : ∀ y, InOpenUnitPolydisc w y → y ≠ 0 →
      (∀ m, valueAt w y (f m) = valueAt w 0 (f m)) → ∃ i, ρ ≤ w (y i))
    {x : Fin j → P} (hx : InOpenUnitPolydisc w x)
    (hax : ∀ m, valueAt w x (f m) = valueAt w a (f m)) (hne : x ≠ a) :
    ∃ i, ρ ≤ w (x i - a i) := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hps := isUnitPolydiscAutomorphism_pointShift ha
  have key : ∀ y, InOpenUnitPolydisc w y → ∀ m,
      valueAt w (fun i => y i + a i) (f m) = g (valueAt w (fun i => g.symm (y i)) (f m)) := by
    intro y hy m
    obtain ⟨v, hv⟩ := exists_hasValueAt hsc (hf m) (fun i => (hgs _).trans_lt (hy i))
    have h := hv.map (g : P →+* P) hg
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h
    have hy' : (fun m => valueAt w y (pointShift a m)) = fun i => y i + a i :=
      funext fun m => ((hasValueAt_X _ m).add (hasValueAt_C _ (a m))).valueAt_eq
    rw [hv.valueAt_eq, ← hy', ← valueAt_comp hsc hps.1 hps.2.1 (hf m) hy, hconj m, h.valueAt_eq]
  have hxa : InOpenUnitPolydisc w fun i => x i - a i := fun i =>
    (w.map_sub _ _).trans_lt (max_lt (hx i) (ha i))
  have hb : ∀ m, valueAt w (fun i => g.symm (x i - a i)) (f m) = valueAt w 0 (f m) := fun m => by
    have h1 := key _ hxa m; have h0 := key 0 (fun i => by simp) m
    simp only [sub_add_cancel, Pi.zero_apply, zero_add, map_zero] at h1 h0
    exact g.injective (h1.symm.trans ((hax m).trans h0))
  obtain ⟨i, hi⟩ := hρ (fun i => g.symm (x i - a i)) (fun i => (hgs _).trans_lt (hxa i))
    (fun h => hne (funext fun i => by simpa [sub_eq_zero] using congrFun h i)) hb
  exact ⟨i, hi.trans_eq (hgs _)⟩

/-- **Separated images give separated embeddings.** If `Z` is separated at the scale `ρ` and holds
the image of `b` under every embedding of `F(b)` over `F`, embeddings `ρ`-close on `b` agree. -/
theorem algHom_eq_of_separated {F : Subfield P} {N : ℕ} {b : Fin N → P}
    {Z : Set (Fin N → P)}
    {ρ : ℝ≥0} (hZ : ∀ x ∈ Z, ∀ y ∈ Z, (∀ m, w (x m - y m) < ρ) → x = y)
    (hτZ : ∀ τ : IntermediateField.adjoin F (Set.range b) →ₐ[F] P,
      (fun m => τ ⟨b m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩) ∈ Z)
    (τ τ' : IntermediateField.adjoin F (Set.range b) →ₐ[F] P)
    (h : ∀ m, w (τ ⟨b m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩ -
      τ' ⟨b m, IntermediateField.subset_adjoin F _ ⟨m, rfl⟩⟩) < ρ) : τ = τ' := by
  refine IntermediateField.adjoin_algHom_ext F ?_
  rintro _ ⟨m, rfl⟩
  exact congrFun (hZ _ (hτZ τ) _ (hτZ τ') h) m

end Singularity.Polydisc

namespace Singularity.Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

/-- **Fibres of the base map are separated** (item (v) of F25), by Theorem H. -/
theorem LevelData.exists_le_sub_of_fibre [Fact p.Prime] [CharP P p]
    (Y : LevelData p w η t j hj κ) (E : BigIsometricExtension k w) {ρ : ℝ≥0}
    (hρ : ∀ y : Fin j → E.Q, InOpenUnitPolydisc E.val y → y ≠ 0 →
      (∀ m, valueAt E.val y (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) =
        valueAt E.val 0 (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m))) →
      ∃ m, ρ ≤ E.val (y m))
    {a x : Fin j → E.Q} (ha : InOpenUnitPolydisc E.val a) (hx : InOpenUnitPolydisc E.val x)
    (hax : ∀ m, valueAt E.val x (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) =
      valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m))) (hne : x ≠ a) :
    ∃ m, ρ ≤ E.val (x m - a m) := by
  obtain ⟨g, hg, hgi⟩ := Y.exists_algEquiv_translateAt E ha
  refine exists_le_sub_of_valueAt_eq E.isLarge.isSphericallyComplete (fun m => ?_) ha
    (g := (g : E.Q ≃+* E.Q)) hg (fun m => ?_) hρ hx hax hne <;> rw [Y.β_eq m (Y.map_t_mem_K' m)]
  · exact isUnitBounded_map Y.valuation_coeff_tay'_le E.val_i _
  · rw [← Y.translateTay'_apply E ha, Y.translateTay'_eq_map E ha (g := (g : E.Q →+* E.Q)) hgi]
    rfl

end Singularity.Model
