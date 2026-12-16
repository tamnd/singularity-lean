/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafDisc
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Model.VirtualUnique

/-!
# Integral displacement from arcs

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file reduces integral displacement on the model
(`Singularity.Model.IntegralDisplacementOnModel`), an input of the leaf route to
`Singularity.Model.ExistsFibreSystem`, to a statement about discs in the base polydisc.

* Arcs force overconvergence (`Singularity.Model.ArcOverconvergent`): an integral disc `a`
  without constant terms, over an isometric extension, on which the factorisation `β` of the
  base map fixes the base members `t_m`, `m < j`, and moves the last base member `t_j` by more
  than the speed `|λ|` of a line flow, makes the flow overconvergent. Arcs are the discs in one
  variable.
* The reduction. A contractive fibre `Ψ'` of the model field is a substitution of integral series
  `τ` without constant terms into the virtual coordinates (uniqueness of virtual coordinates,
  `Singularity.Model.IsVirtualCoordinates.exists_subst_eq`). On the base members it is
  `β(a)` for the disc `a = W(τ_0, ..., τ_j)`, because the base map is `β(W)`. If `Ψ'` moved
  `t_j` by more than `|λ|`, the flow would be overconvergent, against the maximality of its
  radius.

## Main definitions

* `Singularity.Model.ArcOverconvergent`

## Main results

* `Singularity.Model.PowerSeriesModel.exists_subst_eq_of_contractive`: a map of the model field
  with constant terms `ι` and coefficients at most `|ι|` is a substitution into the virtual
  coordinates.
* `Singularity.Model.LevelData.subst_map_β_eq`: on the base members such a map is `β` of the disc
  `W(τ)`.
* `Singularity.Model.integralDisplacement_of_arc`: arcs give integral displacement on the model.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Reduction

variable {k : Type u} [Field k] {K P Q : Type u} [Field K] [Field P] [Field Q] [Algebra k K]
  [Algebra k P] [Algebra k Q] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP Q p]
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0} {η : K →ₐ[k] P} {n s j : ℕ}
  {t : Fin n → K}

/-- **Maps of the model field are substitutions.** Over a state frame, a `k`-algebra map `Ψ'` of
the model field into series over an isometric extension `i : P → Q`, with constant terms `i ∘ η`
and coefficients at most `|η|`, is `Ψ'(h) = Φ(h)(τ)` for integral series `τ` without constant
terms. -/
theorem PowerSeriesModel.exists_subst_eq_of_contractive (hS : StateFrame k p v t s)
    (S : PowerSeriesModel p w η t j) (i : P →ₐ[k] Q) (hi : ∀ x, w' (i x) = w x) {m' : ℕ}
    (Ψ' : S.M →ₐ[k] MvPowerSeries (Fin m') Q) (hΨ0 : ∀ h, constantCoeff (Ψ' h) = i (η h))
    (hΨ : ∀ h u, w' (coeff u (Ψ' h)) ≤ w' (i (η h))) :
    ∃ τ : Fin n → MvPowerSeries (Fin m') Q, (∀ l, constantCoeff (τ l) = 0) ∧
      (∀ l u, w' (coeff u (τ l)) ≤ 1) ∧
      ∀ h, Ψ' h = subst τ (MvPowerSeries.map (i : P →+* Q) (S.Φ h)) := by
  obtain ⟨τ, hτ0, hτ, heq⟩ := (S.isVirtualCoordinates.map i hi).exists_subst_eq
    (S.pDegreeLE hS) Ψ' hΨ0 (ρ := 1) fun h u _ => by rw [one_mul]; exact hΨ h u
  exact ⟨τ, hτ0, hτ, fun h => (heq h).symm⟩

end Reduction

section Base

variable {k : Type u} [Field k] {K P Q : Type u} [Field K] [Field P] [Field Q] [Algebra k K]
  [Algebra k P] [Algebra k Q] {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P}
  {n j : ℕ} {t : Fin n → K}

/-- **The base members along a substitution.** If a map `Ψ'` of the model field is the
substitution `Φ(τ)` with `τ` without constant terms, then on the base member `t_m` it is `β_m`
of the disc `W(τ_0, ..., τ_(j-1))`. -/
theorem LevelData.subst_map_β_eq {hj : j ≤ n} {κ : QuotientKind} (Y : LevelData p w η t j hj κ)
    (i : P →ₐ[k] Q) {m' : ℕ} (Ψ' : Y.S.M →ₐ[k] MvPowerSeries (Fin m') Q)
    {τ : Fin n → MvPowerSeries (Fin m') Q} (hτ0 : ∀ l, constantCoeff (τ l) = 0)
    (hΨτ : ∀ h, Ψ' h = subst τ (MvPowerSeries.map (i : P →+* Q) (Y.S.Φ h))) (m : Fin j) :
    Ψ' ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ =
      subst (fun l => subst (fun b => τ (Fin.castLE hj b))
        (MvPowerSeries.map (i : P →+* Q) (Y.W l))) (MvPowerSeries.map (i : P →+* Q) (Y.β m)) := by
  have hW0 := fun l => (Y.isQuotientCoordinates.isQuotientPolydisc.1 l).2
  have hWs : HasSubst Y.W := hasSubst_of_constantCoeff_zero hW0
  have hWs' : HasSubst fun l => MvPowerSeries.map (i : P →+* Q) (Y.W l) :=
    hasSubst_of_constantCoeff_zero fun l => by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hW0, map_zero]
  have hτs : HasSubst fun b : Fin j => τ (Fin.castLE hj b) :=
    hasSubst_of_constantCoeff_zero fun b => hτ0 _
  rw [hΨτ, Y.S.Φ_base_eq_extendVars hj m, map_extendVars,
    subst_extendVars hj (hasSubst_of_constantCoeff_zero hτ0),
    (Y.isQuotientCoordinates.baseMap_eq m).2, map_subst hWs, subst_comp_subst_apply hWs' hτs]

end Base

variable (k : Type u) [Field k] (p : ℕ)

/-- **Arcs force overconvergence.** For flat level data `Y` with a line flow `L`, an integral
disc `a` without constant terms over an isometric extension, on which the factorisation `β` of the
base map fixes the base members `t_m`, `m < j`, and moves the last base member `t_j` at some
coefficient by more than the speed `|λ|`, makes the flow of `L` overconvergent: there are `r > 1`
and `ρ < 1` with `|ψ_e(u_l)| r^e ≤ ρ` for all `l` and all `e > 0`.

Not vacuous: in the polydisc model of `Singularity.Model.ExistsLeafDisc`, where `β` is a
translation, the disc `a = (0, Z)` moves `t_1` by `Z`, so it meets the hypotheses for every speed
`|λ| < 1`, and a flow of such a speed is overconvergent. A line flow there has `|λ| = 1`, and no
integral disc moves `t_1` by more than `1`. -/
def ArcOverconvergent : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∀ (Q : Type u) [Field Q] [Algebra k Q] (w' : Valuation Q ℝ≥0) (i : P →ₐ[k] Q),
          (∀ x, w' (i x) = w x) → ∀ (m' : ℕ) (a : Fin (j + 1) → MvPowerSeries (Fin m') Q),
          (∀ l, constantCoeff (a l) = 0 ∧ ∀ u, w' (coeff u (a l)) ≤ 1) →
          (∀ m, m ≠ Fin.last j → subst a (MvPowerSeries.map (i : P →+* Q) (Y.β m)) =
            C (i (η (t (Fin.castLE hj m))))) →
          (∃ u, w' (i L.lam) < w' (coeff u (subst a (MvPowerSeries.map (i : P →+* Q)
            (Y.β (Fin.last j))) - C (i (η (lastBase t hj)))))) →
          ∃ r ρ : ℝ≥0, 1 < r ∧ ρ < 1 ∧
            ∀ l e, 0 < e → w ((PowerSeries.coeff e (L.ψ (Y.T.u l)) : Y.T.K') : P) * r ^ e ≤ ρ

variable {p} in
/-- **Arcs give integral displacement on the model.** If arcs force overconvergence, then every
contractive fibre of the model field moves the last base member by at most the speed of a line
flow: otherwise the disc `W(τ)` of the fibre would make the flow overconvergent, against the
maximality of its radius. -/
theorem integralDisplacement_of_arc (h : ArcOverconvergent k p) :
    IntegralDisplacementOnModel k p := by
  intro _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hY L Q _ _ w' i hi m' Ψ' hΨ' u
  by_contra hlt
  rw [not_le] at hlt
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (f := η.toRingHom) η.toRingHom.injective p
  have : CharP Q p := charP_of_injective_ringHom (f := i.toRingHom) i.toRingHom.injective p
  obtain ⟨τ, hτ0, hτ, hΨτ⟩ := Y.S.exists_subst_eq_of_contractive hS i hi Ψ'
    hΨ'.constantCoeff_eq hΨ'.valuation_coeff_le
  have hbase := Y.subst_map_β_eq i Ψ' hτ0 hΨτ
  set a : Fin (j + 1) → MvPowerSeries (Fin m') Q := fun l =>
    subst (fun b => τ (Fin.castLE hj b)) (MvPowerSeries.map (i : P →+* Q) (Y.W l))
  have hτs : HasSubst fun b : Fin (j + 1) => τ (Fin.castLE hj b) :=
    hasSubst_of_constantCoeff_zero fun b => hτ0 _
  have hWi := Y.isQuotientCoordinates.isQuotientPolydisc.1
  have ha0 : ∀ l, constantCoeff (a l) = 0 ∧ ∀ u, w' (coeff u (a l)) ≤ 1 := fun l =>
    ⟨constantCoeff_subst_eq_zero hτs (fun b => hτ0 _) (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        (hWi l).2, map_zero]),
      LineFlows.coeff_subst_le w' (fun b => hτ0 _) (fun b => hτ _) (fun u => by
        rw [coeff_map]; exact (hi (coeff u (Y.W l))).trans_le ((hWi l).1 u))⟩
  have hfix : ∀ m, m ≠ Fin.last j → subst a (MvPowerSeries.map (i : P →+* Q) (Y.β m)) =
      C (i (η (t (Fin.castLE hj m)))) := by
    intro m hm
    have hmj : ((Fin.castLE hj m : Fin n) : ℕ) < j := by
      have h1 : (m : ℕ) ≠ j := fun h1 => hm (Fin.ext (by simpa using h1))
      simpa using lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) h1
    have hmem : (⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ : Y.S.M) ∈
        (baseField k t j).comap Y.S.M.val :=
      IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, hmj, rfl⟩
    exact (hbase m).symm.trans (hΨ'.eq_C _ hmem)
  have hmove : ∃ u, w' (i L.lam) < w' (coeff u (subst a (MvPowerSeries.map (i : P →+* Q)
      (Y.β (Fin.last j))) - C (i (η (lastBase t hj))))) := by
    have hl : Ψ' ⟨lastBase t hj, Y.lastBase_mem⟩ =
        subst a (MvPowerSeries.map (i : P →+* Q) (Y.β (Fin.last j))) := hbase (Fin.last j)
    rw [hl] at hlt
    exact ⟨u, hlt⟩
  obtain ⟨r, ρ, hr, hρ, hle⟩ := h K v t s j hj hS hsj P w η hη Y hY L Q w' i hi m' a ha0 hfix
    hmove
  exact L.not_overconvergent ⟨r, ρ, hr, hρ, hle⟩

end Model

end Singularity
