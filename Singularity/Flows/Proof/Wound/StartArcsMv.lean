/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FrobeniusFlat
import Singularity.Flows.Proof.Level.Isometric.TaylorMap
import Singularity.Flows.Proof.Wound.PowRootField
import Singularity.Flows.Proof.Wound.StartArcs

/-!
# Arcs in several variables through the Taylor map

This file extends step T of item F36 of the plan for Statement F (issue #1434) from arcs in one
variable to arcs in `m` variables. Let `Y` be level data with tangent field `KK`, model `S` and
model exponent `a`, and let `E` be a big isometric extension with field `Q`. An arc is a ring
map `ψ : K → Q[[Y_1, ..., Y_m]]` whose constant terms are `η`, and whose coefficients outside
the constant term are at most `σ^(p^a) |η|` on the subfield `M` of the model, for some `σ ≤ 1`.
Such an arc is the Taylor map of `KK` at `η(h)` with series `τ` substituted for its variables,
where the `τ_i` have constant terms `0` and coefficients at most `σ`.

The argument uses only the virtual coordinates of the model on `M`, through
`Singularity.Model.IsVirtualCoordinates.exists_subst_eq`, which is already stated for any
number of variables. They write `ψ` on `M` as a substitution `β` into the Taylor series `tayj`
of the closed field `KKj` of the level, so `ψj = β ∘ tayj` extends `ψ` from `M` to `KKj`. The
members `y` of `KK` have `y^(p^a)` in `KKj` with `ψj(y^(p^a))` a `p^a`-th power: such `y` form a
subfield (`Singularity.powRootField`, from `Proof/Wound/PowRootField.lean`), and it contains
`KKj` and `η(K)`. The roots at the orthonormal `p`-basis `ε` of `KK` give `τ`, and two ring maps
on `KK` that agree on `ε` and on constant terms are equal. Since the `p^a`-th power is injective
on power series over a field, this gives the identity for `ψ` itself.

## Main results

* `Singularity.Model.LevelData.exists_eq_subst_taylor`: an arc in `m` variables is a
  substitution into the Taylor map of the tangent field.
* `Singularity.Model.StartData.exists_arcs_inl_mvPowerSeries`: the same through the Taylor map of
  the start field, with `0` for the last variable. It is the form of
  `Singularity.Model.StartData.exists_arcs_inl` for arcs in `m` variables.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K}
  {j : ℕ}

namespace LevelData

variable {hj : j ≤ n} {κ : QuotientKind} (Y : LevelData p w η t j hj κ)

/-- **Step T in several variables.** Let `ψ : K → Q[[Y_1, ..., Y_m]]` be a ring map with
constant terms `η` whose coefficients outside the constant term are at most `σ^(p^a) |η|` on the
subfield `M` of the model, with `σ ≤ 1` and `a` the exponent of the model. Then `ψ(h)` is the
Taylor series of `η(h)` in the tangent field `KK` with series `τ_i` substituted for its
variables, where the `τ_i` have constant terms `0` and coefficients at most `σ`. -/
theorem exists_eq_subst_taylor [Fact p.Prime] [CharP K p] [CharP P p] [PerfectField k]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) (E : BigIsometricExtension k w)
    {m : ℕ} (ψ : K →+* MvPowerSeries (Fin m) E.Q)
    (hψ0 : ∀ h, constantCoeff (ψ h) = E.i (η h)) {σ : ℝ≥0} (hσ : σ ≤ 1)
    (hψσ : ∀ h ∈ Y.S.M, ∀ u, u ≠ 0 → E.val (coeff u (ψ h)) ≤ σ ^ p ^ Y.S.a * w (η h)) :
    ∃ τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin m) E.Q, (∀ i, constantCoeff (τ i) = 0) ∧
      (∀ i u, E.val (coeff u (τ i)) ≤ σ) ∧
      ∀ h, ψ h = subst τ
        (MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.taylor ⟨η h, Y.T.map_mem_KK h⟩)) := by
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  have : ExpChar E.Q p := ExpChar.prime Fact.out
  have : CharP k p := RingHom.charP (algebraMap k K) (algebraMap k K).injective p
  have : ExpChar k p := ExpChar.prime Fact.out
  have : CharP (MvPowerSeries (Fin m) E.Q) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin m) (R := E.Q)) p
  have : ExpChar (MvPowerSeries (Fin m) E.Q) p := ExpChar.prime Fact.out
  have : CharP Y.T.KK p := RingHom.charP Y.T.KK.subtype Subtype.val_injective p
  have : CharP Y.P₀ p := RingHom.charP Y.i₀.toRingHom Y.i₀.toRingHom.injective p
  have : PerfectRing Y.P₀ p := PerfectRing.ofSurjective Y.P₀ p fun c => by
    have hc : Y.i₀ c ∈ Y.T.P₀ := by
      change Y.i₀ c ∈ (Y.T.P₀ : Set P)
      rw [Y.coe_P₀]
      exact ⟨c, rfl⟩
    obtain ⟨y, hy, hyc⟩ := Y.T.exists_pow_eq _ hc
    have hy' : y ∈ (Y.T.P₀ : Set P) := hy
    rw [Y.coe_P₀] at hy'
    obtain ⟨d, rfl⟩ := hy'
    exact ⟨d, Y.i₀.toRingHom.injective (by rw [frobenius_def, map_pow]; exact hyc)⟩
  have hq0 : p ^ Y.S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  -- The arc is constant on `k`, since every element of `k` has all `p^e`-th roots.
  have hψk : ∀ c : k, ψ (algebraMap k K c) = C (algebraMap k E.Q c) := by
    intro c
    have hc := map_eq_C_constantCoeff_of_forall_exists_pow_eq ψ (x := algebraMap k K c) fun e =>
      ⟨algebraMap k K ((iterateFrobeniusEquiv k p e).symm c), by
        have h := (iterateFrobeniusEquiv k p e).apply_symm_apply c
        rw [iterateFrobeniusEquiv_apply] at h
        rw [← map_pow, ← iterateFrobenius_def, h]⟩
    rw [hc, hψ0, AlgHom.commutes, AlgHom.commutes]
  -- On `M` the arc is a substitution `β` into the model.
  have := hS.isSeparable
  have hdeg : PDegreeLE k Y.S.M p n :=
    pDegreeLE_of_pow_mem hS.isFunctionField hS.isTranscendenceBasis.1 Y.S.M Y.S.pow_mem
  have hΦ := Y.S.isVirtualCoordinates.map E.i E.val_i
  let Φ' : Y.S.M →ₐ[k] MvPowerSeries (Fin m) E.Q :=
    { ψ.comp (Y.S.M.val : Y.S.M →+* K) with
      commutes' := fun c => by
        change ψ (algebraMap k K c) = _
        rw [hψk, MvPowerSeries.algebraMap_apply] }
  have hΦ'0 : ∀ h, constantCoeff (Φ' h) = (E.i.comp (η.comp Y.S.M.val)) h := fun h => by
    change constantCoeff (ψ h) = E.i (η h)
    exact hψ0 h
  have hΦ'ρ : ∀ h u, u ≠ 0 → E.val (coeff u (Φ' h)) ≤
      σ ^ p ^ Y.S.a * E.val ((E.i.comp (η.comp Y.S.M.val)) h) := by
    intro h u hu
    change E.val (coeff u (ψ h)) ≤ σ ^ p ^ Y.S.a * E.val (E.i (η h))
    rw [E.val_i]
    exact hψσ h h.2 u hu
  obtain ⟨β, hβ0, hβρ, hβ⟩ := hΦ.exists_subst_eq hdeg Φ' hΦ'0 hΦ'ρ
  have hβs : HasSubst β := hasSubst_of_constantCoeff_zero hβ0
  have key : ∀ h : Y.S.M,
      ψ h = subst β (MvPowerSeries.map (E.i : P →+* E.Q) (Y.S.Φ h)) := fun h =>
    (hβ h).symm
  -- The arc `ψj = β ∘ tayj` on `KKj` extends `ψ` from `M`.
  let ψj : Y.KKj →+* MvPowerSeries (Fin m) E.Q :=
    (substAlgHom (R := E.Q) hβs).toRingHom.comp
      ((MvPowerSeries.map (E.i : P →+* E.Q)).comp Y.tayj)
  have hψj : ∀ x, ψj x = subst β (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tayj x)) :=
    fun x => by
      rw [← coe_substAlgHom hβs]
      rfl
  have hψjM : ∀ h : Y.S.M, ψj ⟨η h, Y.map_mem_KKj h⟩ = ψ h := fun h => by
    rw [hψj, ← Y.Φ_eq_tayj h, key h]
  have hψj0 : ∀ (x : P) (hx : x ∈ Y.KKj),
      constantCoeff (ψj ⟨x, hx⟩) = (E.i : P →+* E.Q) x := fun x hx => by
    rw [hψj, constantCoeff_subst_of_constantCoeff_zero hβs hβ0, constantCoeff_map]
    exact congrArg (E.i : P →+* E.Q) (Y.constantCoeff_tayj _)
  have hψjρ : ∀ x d, d ≠ 0 → E.val (coeff d (ψj x)) ≤ w x * σ ^ p ^ Y.S.a := by
    intro x d hd
    have h := valuation_coeff_subst_sub_C_le (w := E.val) hβ0 (pow_le_one₀ zero_le hσ) hβρ
      (f := MvPowerSeries.map (E.i : P →+* E.Q) (Y.tayj x)) (B := w x)
      (fun u => by
        rw [coeff_map]
        change E.val (E.i _) ≤ _
        rw [E.val_i]
        exact Y.valuation_coeff_tayj_le x u) d
    simp only [map_sub, coeff_C, hd, ↓reduceIte, sub_zero] at h
    rw [hψj]
    exact h
  have hmemq : ∀ h, η h ^ p ^ Y.S.a ∈ Y.KKj := fun h => by
    rw [← map_pow]
    exact Y.map_mem_KKj ⟨_, Y.S.pow_mem h⟩
  have hψpow : ∀ h, ψ h ^ p ^ Y.S.a = ψj ⟨η h ^ p ^ Y.S.a, hmemq h⟩ := fun h =>
    ((map_pow ψ h _).symm.trans (hψjM ⟨_, Y.S.pow_mem h⟩).symm).trans
      (congrArg ψj (Subtype.ext (map_pow η h _)))
  -- Every member of `KK` has its `p^a`-th power in `KKj`, with a `p^a`-th root under `ψj`.
  have hKK : Y.T.KK ≤ powRootField p Y.KKj ψj Y.S.a := by
    rw [Y.KK_eq]
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · exact (mem_powRootField p).2
        ⟨⟨y, hy⟩ ^ p ^ Y.S.a, SubmonoidClass.coe_pow _ _, ψj ⟨y, hy⟩, map_pow ψj _ _⟩
    · obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.1 (show y ∈ η.fieldRange from hy)
      exact (mem_powRootField p).2 ⟨⟨_, hmemq h⟩, rfl, ψ h, (hψpow h).symm⟩
  have hKKj : ∀ y : Y.T.KK, (y : P) ^ p ^ Y.S.a ∈ Y.KKj := fun y => by
    obtain ⟨x, hx, -⟩ := (mem_powRootField p).1 (hKK y.2)
    rw [← hx]
    exact x.2
  -- The ring map `y ↦ ψj(y^(p^a))` on `KK`.
  let α : Y.T.KK →+* MvPowerSeries (Fin m) E.Q :=
    ψj.comp (((iterateFrobenius P p Y.S.a).comp Y.T.KK.subtype).codRestrict Y.KKj hKKj)
  have hα : ∀ y : Y.T.KK, α y = ψj ⟨(y : P) ^ p ^ Y.S.a, hKKj y⟩ := fun _ => rfl
  have hαx : ∀ (y : Y.T.KK) (x : Y.KKj), (x : P) = (y : P) ^ p ^ Y.S.a → α y = ψj x :=
    fun y x hx => (hα y).trans (congrArg ψj (Subtype.ext hx.symm))
  -- The series `τ` from the roots at the `p`-basis `ε` of `KK`.
  choose x hx g hg using fun i => (mem_powRootField p).1 (hKK (Y.T.ε i).2)
  have hψj0' : ∀ x : Y.KKj, constantCoeff (ψj x) = (E.i : P →+* E.Q) x := fun x =>
    hψj0 x.1 x.2
  have hg0 : ∀ i, constantCoeff (g i) = (E.i : P →+* E.Q) (Y.T.ε i) := by
    intro i
    apply iterateFrobenius_inj E.Q p Y.S.a
    have h2 := congrArg constantCoeff (hg i)
    rw [hψj0', map_pow, hx i, map_pow] at h2
    exact h2.symm
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin m) E.Q,
      ∀ i, τ i = g i - C ((E.i : P →+* E.Q) (Y.T.ε i)) := ⟨_, fun _ => rfl⟩
  have hτ0 : ∀ i, constantCoeff (τ i) = 0 := fun i => by
    rw [hτ, map_sub, hg0, constantCoeff_C, sub_self]
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  -- The ring map `y ↦ taylor(y)(τ)^(p^a)` on `KK` agrees with `α`.
  let γ : Y.T.KK →+* MvPowerSeries (Fin m) E.Q :=
    (iterateFrobenius (MvPowerSeries (Fin m) E.Q) p Y.S.a).comp
      ((substAlgHom (R := E.Q) hτs).toRingHom.comp
        ((MvPowerSeries.map (E.i : P →+* E.Q)).comp Y.T.taylor))
  have hγ : ∀ y, γ y =
      subst τ (MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.taylor y)) ^ p ^ Y.S.a := fun y => by
    rw [← coe_substAlgHom hτs]
    rfl
  have hαγ : α = γ := by
    refine (IsAbsolutePBasis.isRingPBasis Y.T.isOrthonormalPBasis_ε.1.1).ringHom_mvPowerSeries_ext
      (fun y => ?_) (fun i => ?_)
    · rw [hα y, hψj0, hγ]
      simp only [map_pow]
      rw [constantCoeff_subst_of_constantCoeff_zero hτs hτ0, constantCoeff_map,
        Y.T.constantCoeff_taylor]
    · rw [hαx _ (x i) (hx i), hg i, hγ, Y.T.taylor_ε, map_add, MvPowerSeries.map_C,
        MvPowerSeries.map_X, subst_add hτs, subst_C, subst_X hτs, hτ i]
      congr 1
      ring
  refine ⟨τ, hτ0, fun i u => ?_, fun h => ?_⟩
  · -- The bound `|τ_i| ≤ σ`: the `p^a`-th power of a coefficient is a coefficient of `ψj`.
    by_cases hu : u = 0
    · rw [hu, coeff_zero_eq_constantCoeff_apply, hτ0, map_zero]
      exact zero_le
    have e1 : coeff u (τ i) = coeff u (g i) := by
      rw [hτ, map_sub, coeff_C]
      simp [hu]
    have hne : p ^ Y.S.a • u ≠ 0 := fun h0 => hu (Finsupp.ext fun l => by
      have h1 := DFunLike.congr_fun h0 l
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply,
        mul_eq_zero, hq0, false_or] at h1
      simpa using h1)
    refine le_of_pow_le_pow_left₀ hq0 zero_le ?_
    rw [← map_pow, e1, ← coeff_pow_expChar_pow_smul p (g i) Y.S.a u, ← hg i]
    refine (hψjρ _ _ hne).trans (le_of_eq ?_)
    rw [hx i, map_pow, show w (Y.T.ε i : P) = 1 from Y.T.isOrthonormalPBasis_ε.2 i, one_pow,
      one_mul]
  · -- Both sides have the same `p^a`-th power, and the `p^a`-th power is injective.
    apply Singularity.Algebra.pow_injective p Y.S.a
    change ψ h ^ p ^ Y.S.a = subst τ
      (MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.taylor ⟨η h, Y.T.map_mem_KK h⟩)) ^ p ^ Y.S.a
    rw [← hγ, ← hαγ, hαx ⟨η h, Y.T.map_mem_KK h⟩ ⟨_, hmemq h⟩ rfl]
    exact hψpow h

end LevelData

namespace StartData

variable {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} {L : LineFlow Y}
  (Z : StartData L)

/-- **Step T for arcs in several variables.** An arc `ψ : K → Q[[Y_1, ..., Y_m]]` with constant
terms `η` and coefficients at most `σ^(p^a) |η|` on the subfield `M` of the model, with
`σ ≤ 1`, is `ψ(h) = taylor(η h)(τ, 0)` for the Taylor map of the start field and series `τ`
without constant terms and with coefficients at most `σ`. -/
theorem exists_arcs_inl_mvPowerSeries [Fact p.Prime] [CharP K p] [CharP P p] [PerfectField k]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) {m : ℕ}
    (ψ : K →+* MvPowerSeries (Fin m) Z.E.Q) (hψ0 : ∀ h, constantCoeff (ψ h) = Z.E.i (η h))
    {σ : ℝ≥0} (hσ : σ ≤ 1) (hψσ : ∀ h ∈ Y.S.M, ∀ u, u ≠ 0 →
      Z.E.val (coeff u (ψ h)) ≤ σ ^ p ^ Y.S.a * w (η h)) :
    ∃ τ : Fin n → MvPowerSeries (Fin m) Z.E.Q, (∀ l, constantCoeff (τ l) = 0) ∧
      (∀ l u, Z.E.val (coeff u (τ l)) ≤ σ) ∧
      ∀ h, ψ h = subst (Sum.elim τ 0)
        (Z.taylor ⟨Z.E.i (η h), Z.i_mem_N (Y.T.map_mem_KK h)⟩) := by
  obtain ⟨τ, hτ0, hτσ, hτ⟩ := Y.exists_eq_subst_taylor hS Z.E ψ hψ0 hσ hψσ
  obtain ⟨τ', hτ'⟩ :
      ∃ τ' : Fin n → MvPowerSeries (Fin m) Z.E.Q, ∀ l, τ' l = τ (Sum.inl l) :=
    ⟨_, fun _ => rfl⟩
  have hτ'0 : ∀ l, constantCoeff (τ' l) = 0 := fun l => by rw [hτ']; exact hτ0 _
  refine ⟨τ', hτ'0, fun l u => by rw [hτ']; exact hτσ _ u, fun h => ?_⟩
  have hτs : HasSubst (Sum.elim τ' 0 : Fin n ⊕ Fin 1 → MvPowerSeries (Fin m) Z.E.Q) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (l | l)
    · exact hτ'0 l
    · simp
  have hA : HasSubst (fun i : Fin n ⊕ Fin 0 =>
      (X (Sum.elim Sum.inl (fun i => i.elim0) i) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hT : Z.taylor ⟨Z.E.i (η h), Z.i_mem_N (Y.T.map_mem_KK h)⟩ =
      subst (fun i : Fin n ⊕ Fin 0 => X (Sum.elim Sum.inl (fun i => i.elim0) i))
        (MvPowerSeries.map (Z.E.i : P →+* Z.E.Q) (Y.T.taylor ⟨η h, Y.T.map_mem_KK h⟩)) :=
    Z.taylor_KK ⟨η h, Y.T.map_mem_KK h⟩ _
  rw [hτ h, hT, subst_comp_subst_apply hA hτs]
  congr 1
  funext i
  rcases i with l | l
  · rw [subst_X hτs, Sum.elim_inl, Sum.elim_inl, hτ']
  · exact l.elim0

end StartData

end Model

end Singularity
