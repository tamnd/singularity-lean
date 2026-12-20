/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ArcDisplacement
import Singularity.Flows.Proof.Wound.LeafFibreLinear
import Singularity.Flows.Proof.Wound.LeafTransfer

/-!
# The leaf fibre is universal

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file proves the step `Singularity.Model.LeafFibreUniversal` of the leaf route: assuming
integral displacement on the model, the leaf fibre `Ψ₀` of a leaf disc `(u, A)` is a universal fibre
of the model field over the base field at level `j`.

The first two clauses, contractive and an invertible linear part, are in
`Proof/Wound/LeafFibreLinear.lean`. The remaining clause is the factorisation. Let `Ψ'` be a
contractive fibre of the model field over an isometric extension `i : P → Q` that moves `t_j` by at
most the speed `|λ|` of the line flow.

* `Ψ'` is `Φ(τ₀)` for integral `τ₀` without constant terms, by universality of the virtual
  coordinates, so on the base members `Ψ'(t_m) = β_m(W(a))` with `a = (τ₀_0, ..., τ₀_j)`.
* Put `f = λ⁻¹ (Ψ'(t_j) - η(t_j))`, integral by the displacement bound. Then
  `Ψ'(t_j) = η(t_j) + λ f` and `Ψ'(t_m) = η(t_m)` for `m < j`, which are the values `β_m(U(f))`
  on the orbit `U` of the line flow. As `β` separates discs without constant terms, `W(a) = U(f)`.
* The leaf disc gives an integral `θ` without constant term with `a_m = u_m(θ)`. With
  `τ = (θ, τ₀_(j+1), ..., τ₀_(n-1))`, the leaf substitution followed by `τ` is `τ₀`, so
  `Ψ' = Ψ₀(τ)`.

## Main results

* `Singularity.Model.LevelData.exists_subst_leafSubst`: a contractive fibre of the model field that
  moves `t_j` by at most `|λ|` factors through the leaf fibre.
* `Singularity.Model.leafFibreUniversal`: the step `LeafFibreUniversal` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Factor

variable {k K P Q : Type u} [Field k] [Field K] [Field P] [Field Q] [Algebra k K] [Algebra k P]
  [Algebra k Q] {p : ℕ} [CharP K p] [ExpChar P p] {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0}
  {w' : Valuation Q ℝ≥0} {η : K →ₐ[k] P} {n s j : ℕ} {t : Fin n → K}

/-- **Contractive fibres factor through the leaf fibre.** Over a state frame, let `(u, A)` be a
leaf disc over the orbit of a line flow `L`, and let `Ψ'` be a contractive fibre of the model field
over the base field at level `j`, over an isometric extension `i : P → Q`, that moves `t_j` by at
most `|λ|`. Then `Ψ'` is the leaf substitution of the virtual coordinates, mapped by `i`, followed
by a substitution `τ` of integral series without constant terms. -/
theorem LevelData.exists_subst_leafSubst (hS : StateFrame k p v t s) {hj : j + 1 ≤ n}
    (Y : LevelData p w η t (j + 1) hj .flat) (L : LineFlow Y) {u : Fin (j + 1) → PowerSeries P}
    {A : PowerSeries P}
    (hL : IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A)
    (i : P →ₐ[k] Q) (hi : ∀ x, w' (i x) = w x) {m' : ℕ}
    (Ψ' : Y.S.M →ₐ[k] MvPowerSeries (Fin m') Q)
    (hΨ' : IsContractiveFibre w' ((baseField k t j).comap Y.S.M.val) ((i.comp η).comp Y.S.M.val)
      Ψ')
    (hdisp : ∀ e, w' (coeff e (Ψ' ⟨lastBase t hj, Y.lastBase_mem⟩ -
      C (i (η (lastBase t hj))))) ≤ w' (i L.lam)) :
    ∃ τ : Fin (n - j) → MvPowerSeries (Fin m') Q,
      (∀ l, constantCoeff (τ l) = 0 ∧ ∀ e, w' (coeff e (τ l)) ≤ 1) ∧
      ∀ h, Ψ' h = subst τ (map (i : P →+* Q) (subst (leafSubst hj u) (Y.S.Φ h))) := by
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (f := η.toRingHom) η.toRingHom.injective p
  have : CharP Q p := charP_of_injective_ringHom (f := i.toRingHom) i.toRingHom.injective p
  obtain ⟨τ₀, hτ₀0, hτ₀I, hΨτ₀⟩ := Y.S.exists_subst_eq_of_contractive hS i hi Ψ'
    hΨ'.constantCoeff_eq hΨ'.valuation_coeff_le
  have hval := Y.subst_map_β_eq i Ψ' hτ₀0 hΨτ₀
  have hlam : (i : P →+* Q) L.lam ≠ 0 := (map_ne_zero _).2 L.lam_ne
  have hpos : 0 < w' ((i : P →+* Q) L.lam) :=
    lt_of_lt_of_eq (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 L.lam_ne)) (hi L.lam).symm
  obtain ⟨f, hf⟩ : ∃ f : MvPowerSeries (Fin m') Q, f = C ((i : P →+* Q) L.lam)⁻¹ *
      (Ψ' ⟨lastBase t hj, Y.lastBase_mem⟩ - C ((i : P →+* Q) (η (lastBase t hj)))) := ⟨_, rfl⟩
  have hfzero : constantCoeff f = 0 := by
    rw [hf, map_mul, map_sub, hΨ'.constantCoeff_eq, constantCoeff_C, constantCoeff_C]
    exact mul_eq_zero_of_right _ (sub_eq_zero_of_eq rfl)
  have hfint : HasIntegralCoeffs w' f := fun e => by
    rw [hf, coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hdisp e
  have hbase : ∀ m : Fin (j + 1), Ψ' ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ =
      C ((i : P →+* Q) (η (t (Fin.castLE hj m)))) +
        if m = Fin.last j then C ((i : P →+* Q) L.lam) * f else 0 := by
    intro m
    by_cases hm : m = Fin.last j
    · subst hm
      show Ψ' ⟨lastBase t hj, Y.lastBase_mem⟩ = C ((i : P →+* Q) (η (lastBase t hj))) + _
      rw [ite_eq_left_of_eq_true _ _ (eq_self _), hf, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hlam, map_one, one_mul, add_sub_cancel]
    · rw [ite_eq_right_iff.2 fun h => absurd h hm, add_zero]
      have hlt : ((Fin.castLE hj m : Fin n) : ℕ) < j := by
        have hne : (m : ℕ) ≠ j := fun h => hm (Fin.ext (by simpa using h))
        simpa using lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) hne
      have hmem : (⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ : Y.S.M) ∈
          (baseField k t j).comap Y.S.M.val :=
        IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, hlt, rfl⟩
      exact hΨ'.eq_C _ hmem
  have hWa : ∀ l, constantCoeff (subst (fun b => τ₀ (Fin.castLE hj b))
      (map (i : P →+* Q) (Y.W l))) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun b => hτ₀0 _)
      (fun b => hτ₀0 _) (by
        rw [constantCoeff_map, (Y.isQuotientCoordinates.isQuotientPolydisc.1 l).2, map_zero])
  have hX : constantCoeff (PowerSeries.X : PowerSeries P) = 0 := PowerSeries.constantCoeff_X
  have hUf : ∀ l, constantCoeff (PowerSeries.subst f (PowerSeries.map (i : P →+* Q)
      (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) l))) = 0 := fun l =>
    PowerSeries.constantCoeff_subst_eq_zero hfzero _ (by
      show constantCoeff (map (i : P →+* Q) _) = 0
      rw [constantCoeff_map, L.isLineFlow.constantCoeff_orbit hX l, map_zero])
  have hsame : ∀ m, subst (fun l => subst (fun b => τ₀ (Fin.castLE hj b))
      (map (i : P →+* Q) (Y.W l))) (map (i : P →+* Q) (Y.β m)) =
      subst (fun l => PowerSeries.subst f (PowerSeries.map (i : P →+* Q)
        (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) l))) (map (i : P →+* Q) (Y.β m)) :=
    fun m => by
      refine (hval m).symm.trans ?_
      rw [hbase m, ← baseSeries_eq_β Y m, L.isLineFlow.subst_map_orbit (i : P →+* Q) hfzero m,
        baseSeries, Y.constantCoeff_tay']
  have hdisc := Y.eq_of_subst_β_eq hS (i : P →+* Q) hWa hUf hsame
  obtain ⟨θ, hθ0, hθI, -, hθu⟩ := hL.factor Q w' (i : P →+* Q) hi m'
    (fun b => τ₀ (Fin.castLE hj b)) f (fun b => ⟨hτ₀0 _, hτ₀I _⟩) hfzero hfint
    (fun m => congrFun hdisc m)
  obtain ⟨τ, hτI, hτfirst, hτrest⟩ : ∃ τ : Fin (n - j) → MvPowerSeries (Fin m') Q,
      (∀ l, constantCoeff (τ l) = 0 ∧ ∀ e, w' (coeff e (τ l)) ≤ 1) ∧ τ ⟨0, by omega⟩ = θ ∧
      ∀ l : Fin (n - j), (l : ℕ) ≠ 0 → τ l = τ₀ ⟨j + l, by have := l.2; omega⟩ := by
    refine ⟨fun l => if (l : ℕ) = 0 then θ else τ₀ ⟨j + l, by have := l.2; omega⟩,
      fun l => ?_, by simp, fun l hl => by simp [hl]⟩
    dsimp only
    split_ifs
    exacts [⟨hθ0, hθI⟩, ⟨hτ₀0 _, hτ₀I _⟩]
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτI l).1
  have hLs : HasSubst (leafSubst hj u) := hasSubst_leafSubst hj fun l => (hL.u_integral l).1
  have hLi : HasSubst fun m => map (i : P →+* Q) (leafSubst hj u m) :=
    hasSubst_of_constantCoeff_zero fun m => by
      rw [constantCoeff_map, constantCoeff_leafSubst hj (fun l => (hL.u_integral l).1), map_zero]
  have hZ : HasSubst fun _ : Unit => (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hZi : HasSubst fun _ : Unit =>
      map (i : P →+* Q) (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) :=
    hasSubst_of_constantCoeff_zero fun _ => by rw [map_X, constantCoeff_X]
  have hentry : ∀ m, τ₀ m = subst τ (map (i : P →+* Q) (leafSubst hj u m)) := by
    intro m
    dsimp only [leafSubst]
    split_ifs with hm
    · refine (hθu ⟨(m : ℕ), Nat.lt_succ_of_le hm⟩).trans ?_
      simp only [PowerSeries.subst_def]
      rw [map_subst hZ, subst_comp_subst_apply hZi hτs]
      simp only [map_X, subst_X hτs, hτfirst]
      rfl
    · rw [map_X, subst_X hτs, hτrest ⟨(m : ℕ) - j, by have := m.2; omega⟩
        (show (m : ℕ) - j ≠ 0 by omega)]
      exact congrArg τ₀ (Fin.ext (show (m : ℕ) = j + ((m : ℕ) - j) by omega))
  refine ⟨τ, hτI, fun h => ?_⟩
  rw [hΨτ₀, map_subst hLs, subst_comp_subst_apply hLi hτs]
  exact congrArg (fun c => subst c (map (i : P →+* Q) (Y.S.Φ h))) (funext hentry)

end Factor

variable (k : Type u) [Field k] (p : ℕ)

/-- **The leaf fibre is universal.** The step `LeafFibreUniversal` holds: the leaf fibre is
contractive with an invertible linear part by `Proof/Wound/LeafFibreLinear.lean`, and every
contractive fibre factors through it by `Singularity.Model.LevelData.exists_subst_leafSubst`, with
the bound on the displacement of `t_j` given by integral displacement on the model. -/
theorem leafFibreUniversal : LeafFibreUniversal k p := by
  intro hD _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hY L u A hL Ψ₀ hΨ hfix y₀ hy₀ _ _ hdet
  refine ⟨Y.S.isContractiveFibre_leafSubst hj hL.u_integral Ψ₀ hΨ hfix,
    Y.det_leafFibre_ne_zero L hL Ψ₀ hΨ y₀ hy₀ hdet, ?_⟩
  intro Q _ _ w' i hi m' Ψ' hΨ'
  obtain ⟨τ, hτ, hΨτ⟩ := Y.exists_subst_leafSubst hS L hL i hi Ψ' hΨ'
    (hD K v t s j hj hS hsj P w η hη Y hY L Q w' i hi m' Ψ' hΨ')
  exact ⟨τ, hτ, fun h => by rw [hΨ]; exact hΨτ h⟩

end Model

end Singularity
