/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRegular
import Singularity.Control.PowerSeriesAdic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# The lifting property and log Taylor maps

Theorem 9.1.4 of Volume 10 of the handbook says that a log regular local ring `R` of a normal integral scheme of finite type over an F-finite field has exactly one log Taylor map for given data. Step 3 of its proof is the lifting property: a ring map from `R` to a complete separated `𝔽_p`-algebra `S` is determined by its values on the `e^a`, the `y_l` and the `b_m` and by its reduction modulo the defining ideal of `S`, and any compatible choice of these values is realized. Step 4 applies it to `S = R[[N]]`.

The lifting property rests on Step 2 of the proof, that the `e^a`, `y_l` and `b_m` form a log `p`-basis. Step 3 itself, the lifting property from a log `p`-basis, is `LogChart.hasLogLifting_of_isLogPBasis` in `Singularity.Control.LogPBasis`, and Step 2 is `LogChart.isLogPBasis_of_essFiniteType` in `Singularity.Control.LogPBasisStalk`. This file proves Step 4 from the lifting property.

The hypothesis `LogChart.HasLogLifting p C b` is the lifting property of the ring `R` for the data `C` and `b`. A ring map `A = 𝔽_p[Q][Y, B] → S` is the same as a map `e : Q → S` with `e 0 = 1` and `e (a + a') = e a e a'` together with elements `y_l` and `z_m` of `S`, so the property is stated with these values. Completeness and separatedness of `S` for the ideal `𝔫` is `IsAdicComplete 𝔫 S`, and `S` is an `𝔽_p`-algebra when `p = 0` in `S`.

## Main definitions

* `onePlusX i`: the unit `1 + X_i` of `R[[N]]`.
* `monoUnit f a`: the unit `∏ (1 + X_(f i))^(a_i)` of `R[[N]]` for `a ∈ ℤ^r`.
* `LogChart.HasLogLifting p C b`: the lifting property of `R` for the data `C` and `b`.

## Main results

* `LogChart.isLogTaylorMap_iff`: a log Taylor map is a lift in the sense of Step 3 for `S = R[[N]]`.
* `IsLogTaylorMap.map_mono_eq`: `τ(e^a) = e^a ∏ (1 + X_i)^(a_i)`, with negative exponents allowed.
* `LogChart.existsUnique_isLogTaylorMap`: Theorem 9.1.4, Step 4, from the lifting property.
* `natCast_eq_zero_stalk`: `p = 0` in the local rings of a scheme over a field of characteristic `p`.
* `natCast_stalk_eq_zero_of_hom`: `p = 0` in the local rings of a scheme over `X` when it holds on `X`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries

universe u

namespace Singularity

section Units

variable {σ : Type*} {R : Type*} [CommRing R]

/-- The unit `1 + X_i` of `R[[N]]`. -/
noncomputable def onePlusX (i : σ) : (MvPowerSeries σ R)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + X i : MvPowerSeries σ R)).unit

@[simp]
theorem coe_onePlusX (i : σ) : ((onePlusX i : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) = 1 + X i :=
  IsUnit.unit_spec _

/-- The unit `∏ (1 + X_(f i))^(a_i)` of `R[[N]]`, for `a ∈ ℤ^r`. -/
noncomputable def monoUnit {r : ℕ} (f : Fin r → σ) (a : Fin r → ℤ) : (MvPowerSeries σ R)ˣ :=
  ∏ i, onePlusX (f i) ^ a i

variable {r : ℕ} (f : Fin r → σ)

theorem monoUnit_zero : monoUnit (R := R) f 0 = 1 := by
  simp [monoUnit]

theorem monoUnit_add (a a' : Fin r → ℤ) :
    monoUnit (R := R) f (a + a') = monoUnit f a * monoUnit f a' := by
  simp only [monoUnit, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- The constant coefficient of `∏ (1 + X_(f i))^(a_i)` is `1`. -/
theorem constantCoeff_monoUnit (a : Fin r → ℤ) :
    constantCoeff (monoUnit (R := R) f a : MvPowerSeries σ R) = 1 := by
  have h : Units.map (constantCoeff (σ := σ) (R := R) : MvPowerSeries σ R →* R) (monoUnit f a) = 1 := by
    simp only [monoUnit, map_prod, map_zpow]
    refine Finset.prod_eq_one fun i _ => ?_
    have : Units.map (constantCoeff (σ := σ) (R := R) : MvPowerSeries σ R →* R) (onePlusX (f i)) =
        1 := Units.ext (by simp)
    rw [this, one_zpow]
  have := congrArg Units.val h
  simpa using this

/-- `∏ (1 + X_(f i))^(a_i)` times `∏ (1 + X_(f i))^(-a_i)` over the negative `a_i` is `∏ (1 + X_(f i))^(a_i)` over the positive `a_i`. -/
theorem coe_monoUnit_mul (a : Fin r → ℤ) :
    (monoUnit (R := R) f a : MvPowerSeries σ R) * ∏ i, (1 + X (f i)) ^ (-a i).toNat =
      ∏ i, (1 + X (f i)) ^ (a i).toNat := by
  have key : monoUnit (R := R) f a * ∏ i, onePlusX (R := R) (f i) ^ (((-a i).toNat : ℕ) : ℤ) =
      ∏ i, onePlusX (R := R) (f i) ^ (((a i).toNat : ℕ) : ℤ) := by
    rw [monoUnit, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add]
    congr 1
    omega
  have := congrArg Units.val key
  simpa only [Units.val_mul, Units.coe_prod, zpow_natCast, Units.val_pow_eq_pow_val,
    coe_onePlusX] using this

end Units

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R}

/-- The variables `X_1, …, X_r`, `Y_1, …, Y_c` and `Z_1, …, Z_s` of a log Taylor map for the chart `C` and `s` lifts of a `p`-basis. -/
abbrev LogChart.TaylorVars (C : LogChart R P) (s : ℕ) : Type := Fin C.rank ⊕ Fin C.dim ⊕ Fin s

/-- The lifting property of the local ring `R` for the chart `C` and the elements `b` (Theorem 9.1.4, Step 3). Let `S` be an `𝔽_p`-algebra, complete and separated for the `𝔫`-adic topology of an ideal `𝔫`, and `u : R → S/𝔫` a ring map. Let `e : Q → S` be multiplicative and `y_l`, `z_m` elements of `S` that reduce to `u(e^a)`, `u(y_l)` and `u(b_m)` modulo `𝔫`. Then there is exactly one ring map `ũ : R → S` that reduces to `u` modulo `𝔫` and sends `e^a`, `y_l` and `b_m` to `e a`, `y_l` and `z_m`. -/
def LogChart.HasLogLifting (p : ℕ) (C : LogChart R P) {s : ℕ} (b : Fin s → R) : Prop :=
  ∀ (S : Type u) [CommRing S] (𝔫 : Ideal S), IsAdicComplete 𝔫 S → (p : S) = 0 →
  ∀ (u : R →+* S ⧸ 𝔫) (e : C.monoid → S) (y : Fin C.dim → S) (z : Fin s → S),
    e 0 = 1 → (∀ a a', e (a + a') = e a * e a') →
    (∀ a, Ideal.Quotient.mk 𝔫 (e a) = u (C.mono a)) →
    (∀ l, Ideal.Quotient.mk 𝔫 (y l) = u (C.param l)) →
    (∀ m, Ideal.Quotient.mk 𝔫 (z m) = u (b m)) →
    ∃! v : R →+* S, (Ideal.Quotient.mk 𝔫).comp v = u ∧ (∀ a, v (C.mono a) = e a) ∧
      (∀ l, v (C.param l) = y l) ∧ ∀ m, v (b m) = z m

variable {C : LogChart R P} {s : ℕ} {b : Fin s → R}

/-- A ring map `τ : R → R[[N]]` is a log Taylor map exactly when it reduces to the identity modulo `(N)` and sends `e^a`, `y_l` and `b_m` to `e^a ∏ (1 + X_i)^(a_i)`, `y_l + Y_l` and `b_m + Z_m`: a log Taylor map is a lift in the sense of Step 3 for `S = R[[N]]`. -/
theorem LogChart.isLogTaylorMap_iff {τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R} :
    IsLogTaylorMap C b τ ↔
      (Ideal.Quotient.mk (varIdeal _ R)).comp τ =
        (Ideal.Quotient.mk (varIdeal _ R)).comp MvPowerSeries.C ∧
      (∀ a, τ (C.mono a) = MvPowerSeries.C (C.mono a) * ((monoUnit Sum.inl (a : Fin C.rank → ℤ) :
        (MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R)ˣ) : MvPowerSeries _ R)) ∧
      (∀ l, τ (C.param l) = MvPowerSeries.C (C.param l) + X (Sum.inr (Sum.inl l))) ∧
      ∀ m, τ (b m) = MvPowerSeries.C (b m) + X (Sum.inr (Sum.inr m)) := by
  constructor
  · intro hτ
    refine ⟨RingHom.ext fun f => ?_, fun a => ?_, hτ.map_param, hτ.map_pBasis⟩
    · simp only [RingHom.comp_apply]
      exact Ideal.Quotient.eq.mpr
        (sub_mem_varIdeal_iff.mpr (by rw [constantCoeff_C, hτ.constantCoeff_eq]))
    · let U : (MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R)ˣ :=
        ∏ i, onePlusX (Sum.inl i) ^ (-(a : Fin C.rank → ℤ) i).toNat
      have hu : (U : MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R) =
          ∏ i, (1 + X (Sum.inl i)) ^ (-(a : Fin C.rank → ℤ) i).toNat := by
        simp only [U, Units.coe_prod, Units.val_pow_eq_pow_val, coe_onePlusX]
      refine (Units.mul_left_inj U).mp ?_
      rw [hu, hτ.map_mono, mul_assoc, coe_monoUnit_mul]
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun f => ?_, fun a => ?_, h2, h3⟩
    · have := congrArg (fun φ => φ f) h0
      simp only [RingHom.comp_apply] at this
      rw [← constantCoeff_C (σ := Fin C.rank ⊕ Fin C.dim ⊕ Fin s) f]
      exact sub_mem_varIdeal_iff.mp (Ideal.Quotient.eq.mp this)
    · rw [h1, mul_assoc, coe_monoUnit_mul]

/-- `τ(e^a) = e^a ∏ (1 + X_i)^(a_i)` for a log Taylor map `τ`, with negative exponents allowed. -/
theorem IsLogTaylorMap.map_mono_eq {τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R}
    (hτ : IsLogTaylorMap C b τ) (a : C.monoid) :
    τ (C.mono a) = MvPowerSeries.C (C.mono a) * ((monoUnit Sum.inl (a : Fin C.rank → ℤ) :
        (MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R)ˣ) : MvPowerSeries _ R) :=
  (LogChart.isLogTaylorMap_iff.mp hτ).2.1 a

/-- Theorem 9.1.4, Step 4: if `R` has the lifting property, there is exactly one log Taylor map for the chart `C` and the elements `b`. -/
theorem LogChart.existsUnique_isLogTaylorMap {p : ℕ} (hL : C.HasLogLifting p b)
    (hp : (p : R) = 0) :
    ∃! τ : R →+* MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R, IsLogTaylorMap C b τ := by
  have hS : (p : MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R) = 0 := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin C.rank ⊕ Fin C.dim ⊕ Fin s) (R := R)), hp,
      map_zero]
  obtain ⟨τ, hτ, huniq⟩ := hL _ (varIdeal _ R) isAdicComplete_varIdeal hS
    ((Ideal.Quotient.mk _).comp MvPowerSeries.C)
    (fun a => MvPowerSeries.C (C.mono a) * ((monoUnit Sum.inl (a : Fin C.rank → ℤ) :
        (MvPowerSeries (Fin C.rank ⊕ Fin C.dim ⊕ Fin s) R)ˣ) : MvPowerSeries _ R))
    (fun l => MvPowerSeries.C (C.param l) + X (Sum.inr (Sum.inl l)))
    (fun m => MvPowerSeries.C (b m) + X (Sum.inr (Sum.inr m)))
    (by simp [C.mono_zero, monoUnit_zero])
    (fun a a' => by
      simp only [C.mono_add, AddSubmonoid.coe_add, monoUnit_add, map_mul, Units.val_mul]
      ring)
    (fun a => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr
      (by rw [map_mul, constantCoeff_monoUnit, mul_one])))
    (fun l => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr
      (by rw [map_add, constantCoeff_X, add_zero])))
    (fun m => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr
      (by rw [map_add, constantCoeff_X, add_zero])))
  exact ⟨τ, LogChart.isLogTaylorMap_iff.mpr hτ,
    fun τ' h' => huniq τ' (LogChart.isLogTaylorMap_iff.mp h')⟩

/-- `p = 0` in the local rings of a scheme over a field of characteristic `p`. -/
theorem natCast_eq_zero_stalk {p : ℕ} (k : Type u) [Field k] [CharP k p] {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) (x : W) : (p : W.presheaf.stalk x) = 0 := by
  let φ : k →+* W.presheaf.stalk x :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ W.presheaf.germ ⊤ x trivial).hom
  rw [← map_natCast φ, CharP.cast_eq_zero, map_zero]

/-- `p = 0` in the local rings of `Y` when it holds in the local rings of `X` and `Y` maps to `X`. -/
theorem natCast_stalk_eq_zero_of_hom {X Y : Scheme.{u}} (f : Y ⟶ X) {p : ℕ}
    (hp : ∀ x : X, (p : X.presheaf.stalk x) = 0) (y : Y) : (p : Y.presheaf.stalk y) = 0 := by
  rw [← map_natCast (f.stalkMap y).hom, hp, map_zero]

end Singularity
