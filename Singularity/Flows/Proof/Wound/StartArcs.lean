/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Rename
import Singularity.Flows.Proof.Action.Rename
import Singularity.Flows.Proof.Level.Isometric.SupField
import Singularity.Flows.Proof.Model.Initial
import Singularity.Flows.Proof.Model.PDegree
import Singularity.Flows.Proof.Model.VirtualUnique
import Singularity.Flows.Proof.Wound.DichotomySplit
import Singularity.Flows.Proof.Wound.StartPin
import Singularity.Monomialization.PBasis.Taylor

/-!
# Arcs at the start point through the Taylor map

This file is step T of the Taylor substitution in item F36 of the plan for Statement F
(issue #1434). Let `Z` be start data for a line flow of level data `Y`, with big field `Q`, and
let `ψ : K → Q[[X]]` be an arc through the image of `η`: a ring map with constant terms `η` and
coefficients outside the constant term at most `ρ |η|`. Step T writes `ψ` as a substitution of
the Taylor map of the start field in the start variables.

The input is the hypothesis T0, `Singularity.Model.LevelData.HasVirtualCoordinates`: the series
`Φ` of the tangent setting of `Y` are virtual coordinates on all of `K`. Under T0 the uniqueness
of virtual coordinates (`Singularity.Model.IsVirtualCoordinates.exists_subst_eq`) applies to `Φ`
directly, so no coordinate change between the Taylor maps of the level is needed.

## Main results

* `Singularity.map_eq_C_constantCoeff_of_forall_exists_pow_eq`: in characteristic `p`, a ring map
  into power series is constant on an element with a `p^e`-th root for every `e`.
* `Singularity.Model.LevelData.HasVirtualCoordinates`: the hypothesis T0.
* `Singularity.Model.StartData.i_mem_N`: the tangent field lies in the start field.
* `Singularity.Model.StartData.exists_arcs_inl`: under T0, an arc `ψ` with coefficients at most
  `ρ |η|` is `ψ(h) = taylor(η h)(τ, 0)` for series `τ` without constant terms and with
  coefficients at most `ρ`, for every `h ∈ K`.
* `Singularity.Model.StartData.exists_arcs_inl_of_subring`: the same for a ring map on a subring
  of `Q` containing the image of `η`.
* `Singularity.Model.StartData.eq_of_eq_on_pow`: two ring maps from `K` to `Q[[X]]` that agree on
  the subfield `M` of the model agree on `K`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

/-- In characteristic `p`, a ring map into power series is constant on an element that has a
`p^e`-th root for every `e`. -/
theorem map_eq_C_constantCoeff_of_forall_exists_pow_eq {R Q σ : Type*} [CommRing R] [Field Q]
    {p : ℕ} [hp : Fact p.Prime] [CharP Q p] (φ : R →+* MvPowerSeries σ Q) {x : R}
    (hx : ∀ e : ℕ, ∃ d : R, d ^ p ^ e = x) : φ x = C (constantCoeff (φ x)) := by
  have : CharP (MvPowerSeries σ Q) p :=
    charP_of_injective_ringHom (C_injective (σ := σ) (R := Q)) p
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_mem_orderIdeal fun e => ?_
  obtain ⟨d, rfl⟩ := hx e
  have hd : φ d - C (constantCoeff (φ d)) ∈ orderIdeal σ Q 1 := by
    rw [mem_orderIdeal_one, map_sub, constantCoeff_C, sub_self]
  have h := pow_mem_orderIdeal hd (p ^ e)
  rw [sub_pow_char_pow, mul_one] at h
  simp only [map_pow]
  exact orderIdeal_anti (Nat.lt_pow_self hp.out.one_lt).le h

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

/-- **T0.** The series `Φ` of the tangent setting of `Y` are virtual coordinates over `η` on all
of `K`, not only on the subfield `M` of the model. -/
def LevelData.HasVirtualCoordinates {hj : j ≤ n} {κ : QuotientKind}
    (Y : LevelData p w η t j hj κ) : Prop :=
  IsVirtualCoordinates p w η Y.T.Φ

namespace StartData

variable {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} {L : LineFlow Y}
  (Z : StartData L)

/-- The image of a member of the tangent field lies in the start field: it is `ζ` of a constant
series. -/
theorem i_mem_N {x : P} (hx : x ∈ Y.T.KK) : Z.E.i x ∈ Z.N := by
  have hC : (∀ m, PowerSeries.coeff m (PowerSeries.C x) ∈ Y.T.KK) ∧
      IsUnitBounded w (PowerSeries.C x) := by
    refine ⟨fun m => ?_, isUnitBounded_C x⟩
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact hx
    · exact zero_mem _
  rw [← Z.ζ_C ⟨_, hC⟩ x rfl]
  exact Z.ζ_mem _

/-- **Step T.** Under T0, let `ψ : K → Q[[X]]` be a ring map with constant terms `η` whose
coefficients outside the constant term are at most `ρ |η|`. Then there are series `τ_l` without
constant terms and with coefficients at most `ρ` such that `ψ(h)` is the Taylor series of `η(h)`
in the start field with `τ` substituted for the variables of the level and `0` for the last
variable, for every `h ∈ K`. -/
theorem exists_arcs_inl [Fact p.Prime] [CharP K p] [CharP P p] [PerfectField k]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) (hT0 : Y.HasVirtualCoordinates)
    (ψ : K →+* PowerSeries Z.E.Q) (hψ0 : ∀ h, PowerSeries.constantCoeff (ψ h) = Z.E.i (η h))
    {ρ : ℝ≥0} (hψρ : ∀ h m, 0 < m → Z.E.val (PowerSeries.coeff m (ψ h)) ≤ ρ * w (η h)) :
    ∃ τ : Fin n → PowerSeries Z.E.Q, (∀ l, PowerSeries.constantCoeff (τ l) = 0) ∧
      (∀ l m, Z.E.val (PowerSeries.coeff m (τ l)) ≤ ρ) ∧
      ∀ h, ψ h = subst (Sum.elim τ 0)
        (Z.taylor ⟨Z.E.i (η h), Z.i_mem_N (Y.T.map_mem_KK h)⟩) := by
  classical
  have : CharP Z.E.Q p := charP_of_injective_ringHom (Z.E.i : P →+* Z.E.Q).injective p
  have : CharP k p := RingHom.charP (algebraMap k K) (algebraMap k K).injective p
  have : ExpChar k p := ExpChar.prime Fact.out
  -- `ψ` is `k`-linear, since `k` is perfect.
  have hψk : ∀ c : k, ψ (algebraMap k K c) = C (algebraMap k Z.E.Q c) := by
    intro c
    have hc := map_eq_C_constantCoeff_of_forall_exists_pow_eq ψ (x := algebraMap k K c) fun e =>
      ⟨algebraMap k K ((iterateFrobeniusEquiv k p e).symm c), by
        have h := (iterateFrobeniusEquiv k p e).apply_symm_apply c
        rw [iterateFrobeniusEquiv_apply] at h
        rw [← map_pow, ← iterateFrobenius_def, h]⟩
    rw [hc]
    congr 1
    change PowerSeries.constantCoeff (ψ _) = _
    rw [hψ0, AlgHom.commutes, AlgHom.commutes]
  -- Virtual coordinates and the `p`-degree bound on `⊤ ≅ K`.
  let F := (⊤ : IntermediateField k K)
  have hF : Function.Surjective F.val := fun g => ⟨⟨g, IntermediateField.mem_top⟩, rfl⟩
  have hΦ := (hT0.map Z.E.i Z.E.val_i).comp F.val hF
  have := hS.isSeparable
  have hdeg : PDegreeLE k F p n :=
    pDegreeLE_of_pow_mem hS.isFunctionField hS.isTranscendenceBasis.1 F (a := 0)
      fun _ => IntermediateField.mem_top
  -- `ψ` in one variable indexed by `Fin 1`.
  let e1 : Unit ≃ Fin 1 := finOneEquiv.symm
  let Φ' : F →ₐ[k] MvPowerSeries (Fin 1) Z.E.Q :=
    { (rename e1 : MvPowerSeries Unit Z.E.Q →ₐ[Z.E.Q] _).toRingHom.comp
        (ψ.comp (F.val : F →+* K)) with
      commutes' := fun c => by
        change rename e1 (ψ (algebraMap k K c)) = _
        rw [hψk, rename_C, MvPowerSeries.algebraMap_apply] }
  have hΦ'0 : ∀ h, constantCoeff (Φ' h) = ((Z.E.i.comp η).comp F.val) h := fun h => by
    change constantCoeff (rename e1 (ψ h)) = _
    rw [constantCoeff_rename]
    exact hψ0 h
  have hΦ'ρ : ∀ h u, u ≠ 0 →
      Z.E.val (coeff u (Φ' h)) ≤ ρ * Z.E.val (((Z.E.i.comp η).comp F.val) h) := by
    intro h u hu
    change Z.E.val (coeff u (rename e1 (ψ h))) ≤ ρ * Z.E.val (Z.E.i (η h))
    have hm : 0 < u 0 := Nat.pos_of_ne_zero fun h0 =>
      hu (Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h0, Finsupp.coe_zero, Pi.zero_apply])
    rw [coeff_rename_equiv, Z.E.val_i, mvCoeff_eq_coeff]
    exact hψρ h _ hm
  obtain ⟨β, hβ0, hβρ, hβ⟩ := hΦ.exists_subst_eq hdeg Φ' hΦ'0 hΦ'ρ
  have hβs : HasSubst β := hasSubst_of_constantCoeff_zero hβ0
  set τ : Fin n → PowerSeries Z.E.Q := fun l => rename e1.symm (β l) with hτ
  have hτ0 : ∀ l, PowerSeries.constantCoeff (τ l) = 0 := fun l => by
    change constantCoeff (rename e1.symm (β l)) = 0
    rw [constantCoeff_rename, hβ0]
  refine ⟨τ, hτ0, fun l m => ?_, fun h => ?_⟩
  · rw [← Finsupp.single_eq_same (a := ()) (b := m), ← mvCoeff_eq_coeff, coeff_rename_equiv]
    exact hβρ l _
  -- `ψ(h) = Φ(h)(τ)`.
  have key : ψ h = subst τ (MvPowerSeries.map (Z.E.i : P →+* Z.E.Q) (Y.T.Φ h)) := by
    have h1 := hβ ⟨h, IntermediateField.mem_top⟩
    have h2 : ψ h = rename e1.symm (Φ' ⟨h, IntermediateField.mem_top⟩) := by
      change ψ h = rename e1.symm (rename e1 (ψ h))
      rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
    rw [h2, ← h1, rename_eq_subst, subst_comp_subst_apply hβs (HasSubst.X_comp _)]
    congr 1
    funext l
    exact (rename_eq_subst _ _).symm
  have hτs : HasSubst (Sum.elim τ 0 : Fin n ⊕ Fin 1 → PowerSeries Z.E.Q) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (l | l)
    · exact hτ0 l
    · simp
  have hB : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hB' : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hA : HasSubst (fun m : Fin n ⊕ Fin 0 =>
      (X (Sum.elim Sum.inl (fun i => i.elim0) m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hT : Z.taylor ⟨Z.E.i (η h), Z.i_mem_N (Y.T.map_mem_KK h)⟩ =
      subst (fun m : Fin n ⊕ Fin 0 => X (Sum.elim Sum.inl (fun i => i.elim0) m))
        (MvPowerSeries.map (Z.E.i : P →+* Z.E.Q) (Y.T.taylor ⟨η h, Y.T.map_mem_KK h⟩)) :=
    Z.taylor_KK ⟨η h, Y.T.map_mem_KK h⟩ _
  rw [key, hT, Y.T.taylor_map h, map_subst hB]
  simp only [map_X]
  rw [subst_comp_subst_apply hB' hA, subst_comp_subst_apply ?_ hτs]
  · congr 1
    funext l
    simp only [subst_X hA, Sum.elim_inl, subst_X hτs]
  · exact hasSubst_of_constantCoeff_zero fun _ => by
      rw [subst_X hA]
      exact constantCoeff_X _

/-- **Step T on a subring.** The form of `Singularity.Model.StartData.exists_arcs_inl` for a ring
map `ψ` on a subring `A₀` of `Q` that contains the image of `η`. -/
theorem exists_arcs_inl_of_subring [Fact p.Prime] [CharP K p] [CharP P p] [PerfectField k]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) (hT0 : Y.HasVirtualCoordinates)
    (A₀ : Subring Z.E.Q) (ψ : A₀ →+* PowerSeries Z.E.Q) (hη : ∀ h, Z.E.i (η h) ∈ A₀)
    (hψ0 : ∀ h, PowerSeries.constantCoeff (ψ ⟨Z.E.i (η h), hη h⟩) = Z.E.i (η h)) {ρ : ℝ≥0}
    (hψρ : ∀ h m, 0 < m →
      Z.E.val (PowerSeries.coeff m (ψ ⟨Z.E.i (η h), hη h⟩)) ≤ ρ * w (η h)) :
    ∃ τ : Fin n → PowerSeries Z.E.Q, (∀ l, PowerSeries.constantCoeff (τ l) = 0) ∧
      (∀ l m, Z.E.val (PowerSeries.coeff m (τ l)) ≤ ρ) ∧
      ∀ h, ψ ⟨Z.E.i (η h), hη h⟩ = subst (Sum.elim τ 0)
        (Z.taylor ⟨Z.E.i (η h), Z.i_mem_N (Y.T.map_mem_KK h)⟩) :=
  Z.exists_arcs_inl hS hT0 (ψ.comp (((Z.E.i.comp η) : K →+* Z.E.Q).codRestrict A₀ hη)) hψ0 hψρ

/-- Two ring maps from `K` to `Q[[X]]` that agree on the subfield `M` of the model of `Y` agree on
`K`: they agree on the `p^a`-th powers, and the Frobenius is injective on `Q[[X]]`. -/
theorem eq_of_eq_on_pow [Fact p.Prime] [CharP P p] (α β : K →+* PowerSeries Z.E.Q)
    (hαβ : ∀ g ∈ Y.S.M, α g = β g) : α = β := by
  have : CharP Z.E.Q p := charP_of_injective_ringHom (Z.E.i : P →+* Z.E.Q).injective p
  have : CharP (PowerSeries Z.E.Q) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := Z.E.Q)) p
  have : ExpChar (PowerSeries Z.E.Q) p := ExpChar.prime Fact.out
  refine RingHom.ext fun g => ?_
  have h := hαβ _ (Y.S.pow_mem g)
  rw [map_pow, map_pow] at h
  exact iterateFrobenius_inj (PowerSeries Z.E.Q) p Y.S.a (by simpa [iterateFrobenius_def] using h)

end StartData

end Model

end Singularity
