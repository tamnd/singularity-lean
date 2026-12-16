/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.AutomorphismBase
import Singularity.Flows.Proof.Level.Isometric.Projection
import Singularity.Flows.Proof.Level.Isometric.TowerMap

/-!
# The hull of the model

This file is part 2 of step F26-4 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.ExistsSmoothModelHull` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3).

Taylor data of a level tower in `E` are carried along an isometric `k`-embedding `φ : E → E₂` over
`P`, to Taylor data of the image tower (`Singularity.Model.LevelTower.map`). Every Taylor map is
conjugated by the isomorphism of its field with the image and followed by `φ` on the coefficients,
every series is mapped by `φ`, and the model of the new data is any model `S₂` over `φ ∘ η'` that is
the image of the model `S'`: it expands the same subfield, with virtual coordinates mapped by `φ`.

For `ExistsSmoothModelHull`, take `E' = E₁`, a big extension of `P` through `E`, and `φ` the
embedding of `E` in `E₁`. The base change `S₁` of `S'` to `E₁` with hulls is such a model `S₂`, so
the Taylor data in `E₁` have the hulls of `S₁`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.map`: Taylor data along an isometric embedding.
* `Singularity.Model.existsSmoothModelHull`: the step `ExistsSmoothModelHull`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

namespace LevelTower

namespace TaylorData

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E} (Y : L.TaylorData)
  {E₂ : BigIsometricExtension k w} [ExpChar E₂.Q p] (φ : E.Q →ₐ[k] E₂.Q)
  (hφ : ∀ x, E₂.val (φ x) = E.val x) (hi : ∀ c, φ (E.i c) = E₂.i c)

local notation "φr" => (φ : E.Q →+* E₂.Q)

/-- The model `S₂` over `φ ∘ η'` is the image of the model `S'` of the Taylor data `Y`: it expands
the same subfield, and its virtual coordinates are those of `S'` mapped by `φ`. -/
def IsMapModel (S₂ : PowerSeriesModel p E₂.val (φ.comp L.η') t j) : Prop :=
  S₂.M = Y.S'.M ∧ ∀ (h : Y.S'.M) (h' : S₂.M), (h' : K) = h →
    S₂.Φ h' = MvPowerSeries.map φr (Y.S'.Φ h)

omit [ExpChar E₂.Q p] in
variable {Y φ} in
/-- The base map of an image model is the image of the base map. -/
theorem IsMapModel.baseMap_eq {S₂ : PowerSeriesModel p E₂.val (φ.comp L.η') t j}
    (h : Y.IsMapModel φ S₂) (m : Fin j) :
    S₂.baseMap hj m = MvPowerSeries.map φr (Y.S'.baseMap hj m) := by
  unfold baseMap
  rw [h.2 ⟨t (Fin.castLE hj m), Y.S'.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl]
  ext J
  exact coeff_map _ _ _

/-- The quotient coordinates `W'` have constant term `0`. -/
theorem constantCoeff_W' (i : Fin j) : constantCoeff (Y.W' i) = 0 := by
  have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  have hX : HasSubst fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) E.Q) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  rw [← constantCoeff_subst_of_constantCoeff_zero hX (fun m => constantCoeff_X _),
    ← constantCoeff_subst_of_constantCoeff_zero hc Y.constantCoeff_c, ← extendVars,
    ← Y.base_eq_subst, Y.constantCoeff_base]

/-- **Taylor data along an isometric embedding.** Taylor data `Y` of a level tower `L` in `E` give
Taylor data of the image tower in `E₂`, with any model `S₂` that is the image of the model of `Y`.
-/
def map (S₂ : PowerSeriesModel p E₂.val (φ.comp L.η') t j) (hS₂ : Y.IsMapModel φ S₂) :
    (L.map φ hφ hi).TaylorData where
  ε m := subfieldMapEquiv φr L.KK (Y.ε m)
  isOrthonormalPBasis_ε := Y.isOrthonormalPBasis_ε.subfieldMap (isometry_toRingHom φ hφ)
  taylor := (MvPowerSeries.map φr).comp
    (Y.taylor.comp (subfieldMapEquiv φr L.KK).symm.toRingHom)
  constantCoeff_taylor x := by
    show φr (constantCoeff (Y.taylor ((subfieldMapEquiv φr L.KK).symm x))) = x
    rw [Y.constantCoeff_taylor]
    exact map_subfieldMapEquiv_symm _ L.KK x
  taylor_ε m := by
    show MvPowerSeries.map φr (Y.taylor ((subfieldMapEquiv φr L.KK).symm
      (subfieldMapEquiv φr L.KK (Y.ε m)))) = _
    rw [RingEquiv.symm_apply_apply, Y.taylor_ε, map_add, map_C, map_X]
    rfl
  valuation_coeff_taylor_le x u := by
    show E₂.val (φr (coeff u (Y.taylor ((subfieldMapEquiv φr L.KK).symm x)))) ≤ _
    rw [isometry_toRingHom φ hφ, ← map_subfieldMapEquiv_symm φr L.KK x,
      isometry_toRingHom φ hφ]
    exact Y.valuation_coeff_taylor_le _ u
  Φ := (MvPowerSeries.mapAlgHom φ).comp Y.Φ
  constantCoeff_Φ h := by
    show φr (constantCoeff (Y.Φ h)) = φ (L.η' h)
    rw [Y.constantCoeff_Φ]
    rfl
  valuation_coeff_Φ_le h u := by
    show E₂.val (φr (coeff u (Y.Φ h))) ≤ E₂.val (φ (L.η' h))
    rw [isometry_toRingHom φ hφ, hφ]
    exact Y.valuation_coeff_Φ_le h u
  taylor_map h := by
    have hX : HasSubst fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q) :=
      hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
    have hm : φr (L.η' h) ∈ L.KK.map φr := Subfield.mem_map.2 ⟨_, L.map_mem_KK h, rfl⟩
    have e : (subfieldMapEquiv φr L.KK).symm ⟨φr (L.η' h), hm⟩ = ⟨L.η' h, L.map_mem_KK h⟩ :=
      subfieldMapEquiv_symm_eq φr L.KK hm _ rfl
    refine (congrArg (fun z => MvPowerSeries.map φr (Y.taylor z)) e).trans ?_
    show _ = subst (fun m => X (Sum.inl m)) (MvPowerSeries.map φr (Y.Φ h))
    rw [Y.taylor_map, map_subst hX]
    simp only [map_X]
  base i := MvPowerSeries.map φr (Y.base i)
  base_eq i := by
    have hm : φr (L.u i : E.Q) ∈ L.KK.map φr := Subfield.mem_map.2 ⟨_, L.K'_le (L.u i).2, rfl⟩
    have e : (subfieldMapEquiv φr L.KK).symm ⟨φr (L.u i : E.Q), hm⟩ =
        ⟨(L.u i : E.Q), L.K'_le (L.u i).2⟩ :=
      subfieldMapEquiv_symm_eq φr L.KK hm _ rfl
    refine Eq.trans ?_
      (congrArg (fun z => MvPowerSeries.map φr (Y.taylor z) - C (φr (L.u i : E.Q))) e).symm
    show MvPowerSeries.map φr (Y.base i) =
      MvPowerSeries.map φr (Y.taylor ⟨(L.u i : E.Q), L.K'_le (L.u i).2⟩) - C (φr (L.u i : E.Q))
    rw [Y.base_eq, map_sub, map_C]
  S' := S₂
  M_eq := hS₂.1.trans Y.M_eq
  coeff_Φ h h' I f hh hf := by
    have hm : (h' : K) ∈ Y.S'.M := hS₂.1 ▸ h'.2
    rw [hS₂.2 ⟨h', hm⟩ h' rfl, coeff_map, Y.coeff_Φ h ⟨h', hm⟩ I f hh hf]
    rfl
  tayj := (MvPowerSeries.map φr).comp
    (Y.tayj.comp (subfieldMapEquiv φr L.KKj).symm.toRingHom)
  constantCoeff_tayj x := by
    show φr (constantCoeff (Y.tayj ((subfieldMapEquiv φr L.KKj).symm x))) = x
    rw [Y.constantCoeff_tayj]
    exact map_subfieldMapEquiv_symm _ L.KKj x
  tayj_εj m := by
    show MvPowerSeries.map φr (Y.tayj ((subfieldMapEquiv φr L.KKj).symm
      (subfieldMapEquiv φr L.KKj (L.εj m)))) = _
    rw [RingEquiv.symm_apply_apply, Y.tayj_εj, map_add, map_C, map_X]
    rfl
  valuation_coeff_tayj_le x u := by
    show E₂.val (φr (coeff u (Y.tayj ((subfieldMapEquiv φr L.KKj).symm x)))) ≤ _
    rw [isometry_toRingHom φ hφ, ← map_subfieldMapEquiv_symm φr L.KKj x,
      isometry_toRingHom φ hφ]
    exact Y.valuation_coeff_tayj_le _ u
  c m := MvPowerSeries.map φr (Y.c m)
  valuation_coeff_c_le m u := by
    rw [coeff_map, isometry_toRingHom φ hφ]
    exact Y.valuation_coeff_c_le m u
  constantCoeff_c m := by
    rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  taylor_eq x hx := by
    have hx1 : (x : E₂.Q) ∈ L.KKj.map φr := x.2
    have hx2 : (x : E₂.Q) ∈ L.KK.map φr := hx
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.1 hx1
    have hyKK : y ∈ L.KK := by
      obtain ⟨y', hy', e⟩ := Subfield.mem_map.1 hx2
      exact RingHom.injective φr (e.trans hyx.symm) ▸ hy'
    have e1 : (subfieldMapEquiv φr L.KK).symm ⟨(x : E₂.Q), hx2⟩ = ⟨y, hyKK⟩ :=
      subfieldMapEquiv_symm_eq φr L.KK hx2 hyKK hyx
    have e2 : (subfieldMapEquiv φr L.KKj).symm ⟨(x : E₂.Q), hx1⟩ = ⟨y, hy⟩ :=
      subfieldMapEquiv_symm_eq φr L.KKj hx1 hy hyx
    show MvPowerSeries.map φr (Y.taylor ((subfieldMapEquiv φr L.KK).symm ⟨(x : E₂.Q), hx2⟩)) =
      subst (fun m => MvPowerSeries.map φr (Y.c m))
        (MvPowerSeries.map φr (Y.tayj ((subfieldMapEquiv φr L.KKj).symm ⟨(x : E₂.Q), hx1⟩)))
    rw [e1, e2]
    exact (congrArg _ (Y.taylor_eq ⟨y, hy⟩ hyKK)).trans
      (map_subst (hasSubst_of_constantCoeff_zero Y.constantCoeff_c) _)
  W' i := MvPowerSeries.map φr (Y.W' i)
  β' m := MvPowerSeries.map φr (Y.β' m)
  baseMap_eq m := by
    obtain ⟨hb, he⟩ := Y.baseMap_eq m
    refine ⟨hb.map_of_isometry _ (isometry_toRingHom φ hφ), ?_⟩
    show S₂.baseMap hj m = _
    rw [hS₂.baseMap_eq, he, map_subst (hasSubst_of_constantCoeff_zero Y.constantCoeff_W')]
  base_eq_subst i := by
    show _ = subst (fun m => MvPowerSeries.map φr (Y.c m))
      (extendVars hj (MvPowerSeries.map φr (Y.W' i)))
    rw [Y.base_eq_subst, map_subst (hasSubst_of_constantCoeff_zero Y.constantCoeff_c),
      map_extendVars]
  tay' := (MvPowerSeries.map φr).comp
    (Y.tay'.comp (subfieldMapEquiv φr L.K').symm.toRingHom)
  constantCoeff_tay' x := by
    show φr (constantCoeff (Y.tay' ((subfieldMapEquiv φr L.K').symm x))) = x
    rw [Y.constantCoeff_tay']
    exact map_subfieldMapEquiv_symm _ L.K' x
  tay'_u m := by
    show MvPowerSeries.map φr (Y.tay' ((subfieldMapEquiv φr L.K').symm
      (subfieldMapEquiv φr L.K' (L.u m)))) = _
    rw [RingEquiv.symm_apply_apply, Y.tay'_u, map_add, map_C, map_X]
    rfl
  valuation_coeff_tay'_le x u := by
    show E₂.val (φr (coeff u (Y.tay' ((subfieldMapEquiv φr L.K').symm x)))) ≤ _
    rw [isometry_toRingHom φ hφ, ← map_subfieldMapEquiv_symm φr L.K' x,
      isometry_toRingHom φ hφ]
    exact Y.valuation_coeff_tay'_le _ u
  taylor_eq_subst_base x := by
    set y := (subfieldMapEquiv φr L.K').symm x
    have hyx : φr y = x := map_subfieldMapEquiv_symm _ L.K' x
    have hm : (x : E₂.Q) ∈ L.KK.map φr := Subfield.mem_map.2 ⟨_, L.K'_le y.2, hyx⟩
    have e : (subfieldMapEquiv φr L.KK).symm ⟨(x : E₂.Q), hm⟩ = ⟨(y : E.Q), L.K'_le y.2⟩ :=
      subfieldMapEquiv_symm_eq φr L.KK hm _ hyx
    refine (congrArg (fun z => MvPowerSeries.map φr (Y.taylor z)) e).trans ?_
    show _ = subst (fun i => MvPowerSeries.map φr (Y.base i)) (MvPowerSeries.map φr (Y.tay' y))
    exact (congrArg _ (Y.taylor_eq_subst_base y)).trans
      (map_subst (hasSubst_of_constantCoeff_zero Y.constantCoeff_base) _)
  β'_eq m h := by
    have h' : φr (L.η' (t (Fin.castLE hj m))) ∈ L.K'.map φr := h
    set y := (subfieldMapEquiv φr L.K').symm ⟨_, h'⟩ with hy_def
    have hy : (y : E.Q) = L.η' (t (Fin.castLE hj m)) :=
      coe_subfieldMapEquiv_symm_apply φr L.K' h'
    have hm : L.η' (t (Fin.castLE hj m)) ∈ L.K' := hy ▸ y.2
    have e : y = ⟨_, hm⟩ := Subtype.ext hy
    show MvPowerSeries.map φr (Y.β' m) = MvPowerSeries.map φr (Y.tay' y)
    rw [e, Y.β'_eq m hm]

end TaylorData

end LevelTower

variable (k : Type u) [Field k] (p : ℕ)

/-- **The hull of the model** (step of item F26). Taylor data whose model has a base change with
hulls to a big extension `E₁` of `E` are carried to `E₁`, a big extension of `P` through `E`, and
the base change is the model of the carried Taylor data, with its hulls. -/
theorem existsSmoothModelHull : ExistsSmoothModelHull k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β _ E _ L Y E₁ ⟨S₁, hS₁, hH⟩
  have : ExpChar (E.trans E₁).Q p :=
    expChar_of_injective_ringHom (E₁.i : E.Q →+* E₁.Q).injective p
  exact ⟨E.trans E₁, this, E₁.i, E₁.val_i, fun _ => rfl,
    L.map (E₂ := E.trans E₁) E₁.i E₁.val_i fun _ => rfl,
    Y.map (E₂ := E.trans E₁) E₁.i E₁.val_i (fun _ => rfl) S₁ hS₁,
    ⟨⟨fun π h1 h2 => (hH π h1 h2).choose, fun π h1 h2 => (hH π h1 h2).choose_spec⟩⟩⟩

end Model

end Singularity
