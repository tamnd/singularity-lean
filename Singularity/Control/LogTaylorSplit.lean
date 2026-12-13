/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Rename
import Singularity.Statements.Control

/-!
# A log Taylor map splits along one variable

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Proposition 7.11(a), used in Step 6 of the proof of Theorem 7.12). Let `τ : R → R⟦N⟧` be the log Taylor map of a log chart `C` of the local ring `R` and lifts `b` of a `p`-basis, and suppose that it is the only one, as when `R` has the lifting property (`LogChart.existsUnique_isLogTaylorMap`). For a variable `l` and an exponent `d`,

`coeff_d τ(f) = coeff_{d - d_l l} τ(coeff_{d_l l} τ(f))`,

so the full translation `τ` is the translation along `X_l` followed by the translation along the other variables. Iterating over the variables, if every translation along one variable is bounded at radius `m`, `|coeff_{e l} τ(g)| m^e ≤ |g|` for all `g`, then so is `τ`: `|coeff_d τ(f)| m^|d| ≤ |f|`.

## The proof

For a ring map `φ : R → R⟦N⟧` let `Ψ_φ : R⟦N⟧ → R⟦N⟧` keep the variable `X_l`, set the others to `0`, and apply `φ` with `X_l` set to `0` to the coefficients of the result; let `ζ` set `X_l` to `0`. Through `R⟦N⟧ ≅ R⟦N \ l⟧⟦X_l⟧` these are ring maps, with `Ψ_φ(r) = ζ(φ r)` for a constant `r` and `Ψ_φ(X_v) + ζ(X_v) = X_v`, one of the two being `0`. Then `Ψ_τ ∘ τ` is a log Taylor map for `C` and `b`: on `y_l` it is `ζ(y + Y) + Ψ_τ(Y) = y + Y`, and on `e^a` the relation `τ(e^a) P⁻ = e^a P⁺` of the products `P^± = ∏ (1 + X_i)^(a_i^±)` gives the same relation for `Ψ_τ ∘ τ`, since `P^± = Ψ_τ(P^±) ζ(P^±)`. By uniqueness it is `τ`, and its coefficient at `d` is the right hand side above.

## Main results

* `Singularity.TaylorSplit.isLogTaylorMap_comp`: `Ψ_τ ∘ τ` is a log Taylor map.
* `Singularity.TaylorSplit.coeff_eq_coeff_coeff`: the splitting formula above.
* `Singularity.TaylorSplit.le_of_forall_single`: a log Taylor map that is bounded along every single variable is bounded.
-/

open MvPowerSeries

namespace Singularity.TaylorSplit

section Ring

variable {σ : Type*} [DecidableEq σ] {R : Type*} [CommRing R]

/-- Keep the variable `X_l` of a power series and set the others to `0`. -/
noncomputable def keepVar (l : σ) : MvPowerSeries σ R →+* PowerSeries R :=
  (killCompl (R := R) ⟨fun _ : Unit => l, fun _ _ _ => rfl⟩).toRingHom

/-- Set the variable `X_l` of a power series to `0`, as a series in the other variables. -/
private noncomputable def dropVar (l : σ) : MvPowerSeries σ R →+* MvPowerSeries {j // j ≠ l} R :=
  (killCompl (R := R) (Function.Embedding.subtype _)).toRingHom

/-- The isomorphism `R⟦N \ l⟧⟦T⟧ ≅ R⟦N⟧` with `T ↦ X_l`. -/
private noncomputable def mergeVar (l : σ) :
    PowerSeries (MvPowerSeries {j // j ≠ l} R) →+* MvPowerSeries σ R :=
  ((renameEquiv R (Equiv.optionSubtypeNe l)).toAlgHom.comp
    (optionEquivLeft {j // j ≠ l} R).symm.toAlgHom).toRingHom

/-- `Ψ_φ`: keep the variable `X_l` and apply `φ`, with `X_l` set to `0`, to the coefficients. -/
noncomputable def splitVar (φ : R →+* MvPowerSeries σ R) (l : σ) :
    MvPowerSeries σ R →+* MvPowerSeries σ R :=
  (mergeVar l).comp ((PowerSeries.map ((dropVar l).comp φ)).comp (keepVar l))

/-- `ζ`: set the variable `X_l` to `0`. -/
noncomputable def zeroVar (l : σ) : MvPowerSeries σ R →+* MvPowerSeries σ R :=
  (mergeVar l).comp ((PowerSeries.C (R := MvPowerSeries {j // j ≠ l} R)).comp (dropVar l))

omit [DecidableEq σ] in
theorem coeff_keepVar (l : σ) (F : MvPowerSeries σ R) (n : ℕ) :
    PowerSeries.coeff n (keepVar l F) = coeff (Finsupp.single l n) F := by
  change coeff (Finsupp.single () n) (killCompl _ F) = _
  rw [coeff_killCompl, Finsupp.embDomain_single]
  rfl

omit [DecidableEq σ] in
theorem keepVar_C (l : σ) (r : R) : keepVar l (C r) = PowerSeries.C r :=
  killCompl_C r

theorem keepVar_X (l v : σ) : keepVar (R := R) l (X v) = if v = l then PowerSeries.X else 0 := by
  split_ifs with h
  · subst h
    exact killCompl_X (R := R) (e := ⟨fun _ : Unit => v, fun _ _ _ => rfl⟩) ()
  · exact killCompl_X_eq_zero fun ⟨_, h'⟩ => h h'.symm

omit [DecidableEq σ] in
private theorem dropVar_C (l : σ) (r : R) : dropVar l (C r) = C r :=
  killCompl_C r

omit [DecidableEq σ] in
private theorem dropVar_X_self (l : σ) : dropVar (R := R) l (X l) = 0 :=
  killCompl_X_eq_zero fun ⟨j, hj⟩ => j.2 hj

omit [DecidableEq σ] in
private theorem dropVar_X_of_ne {l v : σ} (h : v ≠ l) : dropVar (R := R) l (X v) = X ⟨v, h⟩ :=
  killCompl_X (R := R) (e := Function.Embedding.subtype _) ⟨v, h⟩

private theorem mergeVar_X (l : σ) : mergeVar (R := R) l PowerSeries.X = X l := by
  change rename _ ((optionEquivLeft {j // j ≠ l} R).symm PowerSeries.X) = _
  rw [(AlgEquiv.symm_apply_eq _).2 (optionEquivLeft_X_none ..).symm, rename_X]
  rfl

private theorem mergeVar_C_X {l : σ} (j : {j // j ≠ l}) :
    mergeVar (R := R) l (PowerSeries.C (X j)) = X j.1 := by
  change rename _ ((optionEquivLeft {j // j ≠ l} R).symm (PowerSeries.C (X j))) = _
  rw [(AlgEquiv.symm_apply_eq _).2 (optionEquivLeft_X_some ..).symm, rename_X]
  rfl

private theorem mergeVar_C_C (l : σ) (r : R) : mergeVar l (PowerSeries.C (C r)) = C r := by
  change rename _ ((optionEquivLeft {j // j ≠ l} R).symm (PowerSeries.C (C r))) = _
  rw [(AlgEquiv.symm_apply_eq _).2 (optionEquivLeft_C ..).symm, rename_C]

/-- The coefficient of `Ψ_φ(F)` at `d` is the coefficient at `d - d_l l` of `φ` of the coefficient of `F` at `d_l l`. -/
theorem coeff_splitVar (φ : R →+* MvPowerSeries σ R) (l : σ) (F : MvPowerSeries σ R)
    (d : σ →₀ ℕ) :
    coeff d (splitVar φ l F) = coeff (d.erase l) (φ (coeff (Finsupp.single l (d l)) F)) := by
  set e := Equiv.optionSubtypeNe l
  set x := Finsupp.equivMapDomain e.symm d
  have hd : Finsupp.embDomain e.toEmbedding x = d := by
    ext a
    obtain ⟨a, rfl⟩ := e.surjective a
    have h' : e a = e.toEmbedding a := rfl
    rw [h', Finsupp.embDomain_apply_self, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    rfl
  have hx : Finsupp.embDomain (Function.Embedding.subtype (· ≠ l)) x.some = d.erase l := by
    ext a
    by_cases ha : a = l
    · subst ha
      rw [Finsupp.erase_same, Finsupp.embDomain_of_notMem_range]
      exact fun ⟨j, hj⟩ => j.2 hj
    · have h' : a = Function.Embedding.subtype (· ≠ l) ⟨a, ha⟩ := rfl
      rw [Finsupp.erase_ne ha, h', Finsupp.embDomain_apply_self, Finsupp.some_apply,
        Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      rfl
  have hn : x none = d l := by
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    rfl
  have key := coeff_embDomain_rename (R := R) e.toEmbedding ((optionEquivLeft {j // j ≠ l} R).symm
    (((PowerSeries.map ((dropVar l).comp φ)).comp (keepVar l)) F)) x
  rw [hd] at key
  refine key.trans ?_
  rw [← Finsupp.optionElim_some x, ← coeff_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply,
    RingHom.comp_apply, PowerSeries.coeff_map, RingHom.comp_apply, coeff_keepVar, hn, ← hx]
  exact coeff_killCompl ..

theorem splitVar_C (φ : R →+* MvPowerSeries σ R) (l : σ) (r : R) :
    splitVar φ l (C r) = zeroVar l (φ r) := by
  simp only [splitVar, zeroVar, RingHom.comp_apply, keepVar_C, PowerSeries.map_C]

theorem splitVar_X (φ : R →+* MvPowerSeries σ R) (l v : σ) :
    splitVar φ l (X v) = if v = l then X l else 0 := by
  simp only [splitVar, RingHom.comp_apply, keepVar_X]
  split_ifs
  · rw [PowerSeries.map_X, mergeVar_X]
  · rw [map_zero, map_zero]

theorem zeroVar_C (l : σ) (r : R) : zeroVar l (C r) = C r := by
  simp only [zeroVar, RingHom.comp_apply, dropVar_C, mergeVar_C_C]

theorem zeroVar_X (l v : σ) : zeroVar (R := R) l (X v) = if v = l then 0 else X v := by
  simp only [zeroVar, RingHom.comp_apply]
  split_ifs with h
  · rw [h, dropVar_X_self, map_zero, map_zero]
  · rw [dropVar_X_of_ne h, mergeVar_C_X]

/-- `1 + X_v = (1 + Ψ_φ(X_v)) (1 + ζ(X_v))`: one of `Ψ_φ(X_v)` and `ζ(X_v)` is `X_v`, the other `0`. -/
private theorem one_add_X_eq (φ : R →+* MvPowerSeries σ R) (l v : σ) :
    1 + X v = (1 + splitVar φ l (X v)) * (1 + zeroVar l (X v)) := by
  rw [splitVar_X, zeroVar_X]
  split_ifs with h
  · rw [h]; ring
  · ring

/-- A product `∏ (1 + X_(f i))^(n i)` is the product of its images under `Ψ_φ` and `ζ`. -/
private theorem prod_eq_splitVar_mul_zeroVar (φ : R →+* MvPowerSeries σ R) (l : σ) {ι : Type*}
    (t : Finset ι) (f : ι → σ) (n : ι → ℕ) :
    ∏ i ∈ t, (1 + X (f i)) ^ n i = splitVar φ l (∏ i ∈ t, (1 + X (f i)) ^ n i) *
      zeroVar l (∏ i ∈ t, (1 + X (f i)) ^ n i) := by
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, ← mul_pow, map_add, map_add, map_one, map_one, ← one_add_X_eq]

private theorem splitVar_add_zeroVar (φ : R →+* MvPowerSeries σ R) (l v : σ) (r : R) :
    zeroVar l (C r + X v) + splitVar φ l (X v) = C r + X v := by
  rw [map_add, zeroVar_C, add_assoc, add_right_inj, zeroVar_X, splitVar_X]
  split_ifs with h
  · rw [h, zero_add]
  · rw [add_zero]

end Ring

section LogTaylor

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} {C : LogChart R P} {s : ℕ}
  {b : Fin s → R} {τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R}

/-- `Ψ_τ ∘ τ` is a log Taylor map for `C` and `b`. -/
theorem isLogTaylorMap_comp (hτ : IsLogTaylorMap C b τ) (l : Fin C.rank ⊕ Fin C.dim ⊕ Fin s) :
    IsLogTaylorMap C b ((splitVar τ l).comp τ) where
  constantCoeff_eq f := by
    rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_splitVar,
      Finsupp.erase_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply, hτ.constantCoeff_eq, coeff_zero_eq_constantCoeff_apply,
      hτ.constantCoeff_eq]
  map_mono a := by
    have h₁ := congrArg (splitVar τ l) (hτ.map_mono a)
    have h₂ := congrArg (zeroVar l) (hτ.map_mono a)
    rw [map_mul, map_mul, splitVar_C] at h₁
    rw [map_mul, map_mul, zeroVar_C] at h₂
    rw [RingHom.comp_apply, prod_eq_splitVar_mul_zeroVar τ l,
      prod_eq_splitVar_mul_zeroVar τ l Finset.univ _ fun i => ((a : Fin C.rank → ℤ) i).toNat]
    linear_combination (zeroVar l (∏ i, (1 + X (Sum.inl i)) ^
      (-(a : Fin C.rank → ℤ) i).toNat)) * h₁ + (splitVar τ l (∏ i, (1 + X (Sum.inl i)) ^
      ((a : Fin C.rank → ℤ) i).toNat)) * h₂
  map_param m := by
    rw [RingHom.comp_apply, hτ.map_param, map_add, splitVar_C, hτ.map_param,
      splitVar_add_zeroVar]
  map_pBasis m := by
    rw [RingHom.comp_apply, hτ.map_pBasis, map_add, splitVar_C, hτ.map_pBasis,
      splitVar_add_zeroVar]

/-- **Proposition 7.11(a)**, one variable: if `τ` is the only log Taylor map for `C` and `b`, the translation `τ` is the translation along `X_l` followed by the translation along the other variables, `coeff_d τ(f) = coeff_{d - d_l l} τ(coeff_{d_l l} τ(f))`. -/
theorem coeff_eq_coeff_coeff (hτ : IsLogTaylorMap C b τ)
    (huniq : ∀ τ', IsLogTaylorMap C b τ' → τ' = τ) (l : Fin C.rank ⊕ Fin C.dim ⊕ Fin s) (f : R)
    (d : Fin C.rank ⊕ Fin C.dim ⊕ Fin s →₀ ℕ) :
    coeff d (τ f) = coeff (d.erase l) (τ (coeff (Finsupp.single l (d l)) (τ f))) := by
  have h := huniq _ (isLogTaylorMap_comp hτ l)
  calc coeff d (τ f) = coeff d (((splitVar τ l).comp τ) f) := by rw [h]
    _ = _ := coeff_splitVar τ l (τ f) d

/-- **Proposition 7.11(a)**: if `τ` is the only log Taylor map for `C` and `b`, and every translation along a single variable is bounded at radius `m` for a function `v`, `v(coeff_{e l} τ(g)) m^e ≤ v(g)` for `e > 0`, then so is `τ`: `v(coeff_d τ(f)) m^|d| ≤ v(f)`. -/
theorem le_of_forall_single (hτ : IsLogTaylorMap C b τ)
    (huniq : ∀ τ', IsLogTaylorMap C b τ' → τ' = τ) (v : R → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ l (e : ℕ) g, 0 < e → v (coeff (Finsupp.single l e) (τ g)) * m ^ e ≤ v g) :
    ∀ (d : Fin C.rank ⊕ Fin C.dim ⊕ Fin s →₀ ℕ) f, v (coeff d (τ f)) * m ^ d.degree ≤ v f := by
  intro d
  induction hn : d.support.card using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    intro f
    obtain h0 | ⟨l, hl⟩ := d.support.eq_empty_or_nonempty
    · rw [Finsupp.support_eq_empty.1 h0, coeff_zero_eq_constantCoeff_apply, hτ.constantCoeff_eq,
        map_zero, pow_zero, mul_one]
    · have hlt : (d.erase l).support.card < n := by
        rw [Finsupp.support_erase, ← hn]
        exact Finset.card_erase_lt_of_mem hl
      have hdeg : d.degree = (d.erase l).degree + d l := by
        conv_lhs => rw [← Finsupp.erase_add_single l d]
        rw [map_add, Finsupp.degree_single]
      rw [coeff_eq_coeff_coeff hτ huniq l f d, hdeg, pow_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ih _ hlt (d.erase l) rfl _) (pow_nonneg hm _)).trans
        (h l (d l) f (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)))

end LogTaylor

end Singularity.TaylorSplit
