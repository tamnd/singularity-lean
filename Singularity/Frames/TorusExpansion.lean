/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Singularity.Frames.ChainConditions
import Singularity.Frames.GradedPair

/-!
# The torus expansion of a link frame

This file proves that every link frame has a torus expansion: a ring map `τ : K → K⟦X_1, ..., X_r⟧` with `τ(f) = f ∏ (1 + X_i)^(ℓ_i)` for `f ∈ K_ℓ` (`LinkFrame.IsTorusExpansion`). So every link frame has codimension at most `trdeg_k K = n(A) + j(A)` at every point of its link. This is item PC.2 of the route change for Statement P on issue #1432.

## Main results

* `IsWeightFamily.exists_ringHom`: for an independent weight family `W` of a field `L` whose sum `B` has `L` as its field of fractions, there is a ring map `τ : L → L⟦X⟧` with `τ(f) = f ∏ (1 + X_i)^(ℓ_i)` for `f ∈ W_ℓ`.
* `LinkFrame.exists_isTorusExpansion`: every link frame has a torus expansion.
* `LinkFrame.codimLE_n_add_j`: every link frame has codimension at most `n(A) + j(A)` at every point of its link.

## The proof

Write `E_ℓ = ∏ (1 + X_i)^(ℓ_i)`, a unit of `L⟦X⟧`, so `E_{ℓ+m} = E_ℓ E_m`. The sum `B` of the `W_ℓ` is direct, so there is an additive map `T : B → L⟦X⟧` with `T(f) = f E_ℓ` for `f ∈ W_ℓ`. It is multiplicative, since it is on homogeneous elements, and the constant coefficient of `T(b)` is `b`. So `T(b)` is a unit for `b ≠ 0`. For `y ∈ L` choose `s ≠ 0` in `B` with `y s ∈ B` and set `τ(y) = T(y s) T(s)⁻¹`. It does not depend on `s`, since `T(y s) T(t) = T(y s t) = T(y t) T(s)`, and with a common `s` for two elements one sees that `τ` is a ring map. For `f ∈ W_ℓ` take `s = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace IsWeightFamily

variable {L : Type u} [Field L] {r : ℕ}

/-- The unit `1 + X_i` of `L⟦X_1, ..., X_r⟧`. -/
noncomputable def torusUnit (i : Fin r) : (MvPowerSeries (Fin r) L)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit (1 + MvPowerSeries.X i : MvPowerSeries (Fin r) L)).unit

/-- The unit `E_ℓ = ∏ (1 + X_i)^(ℓ_i)` of `L⟦X_1, ..., X_r⟧`. -/
noncomputable def torusChar (ℓ : Fin r → ℤ) : (MvPowerSeries (Fin r) L)ˣ :=
  ∏ i, torusUnit i ^ ℓ i

theorem torusChar_add (ℓ m : Fin r → ℤ) :
    (torusChar (ℓ + m) : (MvPowerSeries (Fin r) L)ˣ) = torusChar ℓ * torusChar m := by
  simp only [torusChar, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem torusChar_zero : (torusChar 0 : (MvPowerSeries (Fin r) L)ˣ) = 1 := by
  simp [torusChar]

theorem constantCoeff_torusChar (ℓ : Fin r → ℤ) :
    MvPowerSeries.constantCoeff ((torusChar ℓ : (MvPowerSeries (Fin r) L)ˣ) :
      MvPowerSeries (Fin r) L) = 1 := by
  have h : Units.map (MvPowerSeries.constantCoeff (σ := Fin r) (R := L)).toMonoidHom
      (torusChar ℓ) = 1 := by
    simp only [torusChar, map_prod, map_zpow]
    refine Finset.prod_eq_one fun i _ => ?_
    have : Units.map (MvPowerSeries.constantCoeff (σ := Fin r) (R := L)).toMonoidHom
        (torusUnit i) = 1 := Units.ext (by simp [torusUnit])
    rw [this, one_zpow]
  simpa using congrArg Units.val h

/-- `E_ℓ ∏ (1 + X_i)^((-ℓ_i)⁺) = ∏ (1 + X_i)^((ℓ_i)⁺)`, the form without negative powers used in `LinkFrame.IsTorusExpansion`. -/
theorem torusChar_mul_prod (ℓ : Fin r → ℤ) :
    ((torusChar ℓ : (MvPowerSeries (Fin r) L)ˣ) : MvPowerSeries (Fin r) L) *
        ∏ i, (1 + MvPowerSeries.X i) ^ (-ℓ i).toNat =
      ∏ i, (1 + MvPowerSeries.X i) ^ (ℓ i).toNat := by
  have h1 : ∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin r) L) ^ (-ℓ i).toNat =
      ((∏ i, torusUnit i ^ ((-ℓ i).toNat : ℤ) : (MvPowerSeries (Fin r) L)ˣ) :
        MvPowerSeries (Fin r) L) := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_natCast, Units.val_pow_eq_pow_val, torusUnit, IsUnit.unit_spec]
  have h2 : ∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin r) L) ^ (ℓ i).toNat =
      ((∏ i, torusUnit i ^ ((ℓ i).toNat : ℤ) : (MvPowerSeries (Fin r) L)ˣ) :
        MvPowerSeries (Fin r) L) := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_natCast, Units.val_pow_eq_pow_val, torusUnit, IsUnit.unit_spec]
  rw [h1, h2, torusChar, ← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_add]
  congr 1
  omega

variable {W : (Fin r → ℤ) → AddSubgroup L}

/-- The sum `B` of the `W_ℓ` is closed under multiplication. -/
theorem mul_mem_iSup (hW : IsWeightFamily W) {x y : L} (hx : x ∈ ⨆ ℓ, W ℓ)
    (hy : y ∈ ⨆ ℓ, W ℓ) : x * y ∈ ⨆ ℓ, W ℓ := by
  refine AddSubgroup.iSup_induction (C := fun x => x * y ∈ ⨆ ℓ, W ℓ) _ hx (fun ℓ x hx => ?_)
    (by simp) fun a b ha hb => by rw [add_mul]; exact add_mem ha hb
  refine AddSubgroup.iSup_induction (C := fun y => x * y ∈ ⨆ ℓ, W ℓ) _ hy (fun m y hy => ?_)
    (by simp) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
  exact AddSubgroup.mem_iSup_of_mem (ℓ + m) (hW.mul_mem hx hy)

variable [DecidableEq (Fin r → ℤ)]

/-- The map from the direct sum of the `W_ℓ` to `L`. -/
noncomputable abbrev sumMap (W : (Fin r → ℤ) → AddSubgroup L) :
    (Π₀ ℓ, W ℓ) →+ L :=
  DFinsupp.sumAddHom fun ℓ => (W ℓ).subtype

/-- The map from the direct sum of the `W_ℓ` to `L⟦X⟧` that sends `f ∈ W_ℓ` to `f E_ℓ`. -/
noncomputable abbrev expandMap (W : (Fin r → ℤ) → AddSubgroup L) :
    (Π₀ ℓ, W ℓ) →+ MvPowerSeries (Fin r) L :=
  DFinsupp.sumAddHom fun ℓ => (AddMonoidHom.mulRight ((torusChar ℓ : (MvPowerSeries (Fin r) L)ˣ) :
    MvPowerSeries (Fin r) L)).comp ((MvPowerSeries.C (σ := Fin r)).toAddMonoidHom.comp (W ℓ).subtype)

/-- The map `T : B → L⟦X⟧` on the sum `B` of the `W_ℓ`, extended by an arbitrary choice off `B`. -/
noncomputable def expand (W : (Fin r → ℤ) → AddSubgroup L) (y : L) : MvPowerSeries (Fin r) L :=
  expandMap W (Function.invFun (sumMap W) y)

theorem expand_sumMap (hind : iSupIndep W) (d : Π₀ ℓ, W ℓ) :
    expand W (sumMap W d) = expandMap W d := by
  rw [expand, Function.leftInverse_invFun hind.dfinsuppSumAddHom_injective d]

theorem exists_sumMap_eq {y : L} (hy : y ∈ ⨆ ℓ, W ℓ) : ∃ d, sumMap W d = y :=
  AddSubgroup.iSup_induction (C := fun y => ∃ d, sumMap W d = y) _ hy
    (fun ℓ x hx => ⟨DFinsupp.single ℓ ⟨x, hx⟩, by simp⟩) ⟨0, map_zero _⟩
    fun _ _ ⟨d, hd⟩ ⟨d', hd'⟩ => ⟨d + d', by rw [map_add, hd, hd']⟩

theorem expand_of_mem (hind : iSupIndep W) {ℓ : Fin r → ℤ} {x : L} (hx : x ∈ W ℓ) :
    expand W x = MvPowerSeries.C x *
      ((torusChar ℓ : (MvPowerSeries (Fin r) L)ˣ) : MvPowerSeries (Fin r) L) := by
  have h := expand_sumMap hind (DFinsupp.single ℓ ⟨x, hx⟩)
  simpa using h

theorem expand_add (hind : iSupIndep W) {x y : L} (hx : x ∈ ⨆ ℓ, W ℓ) (hy : y ∈ ⨆ ℓ, W ℓ) :
    expand W (x + y) = expand W x + expand W y := by
  obtain ⟨d, rfl⟩ := exists_sumMap_eq hx
  obtain ⟨d', rfl⟩ := exists_sumMap_eq hy
  rw [← map_add, expand_sumMap hind, expand_sumMap hind, expand_sumMap hind, map_add]

theorem expand_zero (hind : iSupIndep W) : expand W 0 = 0 := by
  rw [← map_zero (sumMap W), expand_sumMap hind, map_zero]

theorem expand_one (hW : IsWeightFamily W) (hind : iSupIndep W) : expand W 1 = 1 := by
  rw [expand_of_mem hind hW.one_mem, torusChar_zero]
  simp

theorem expand_mul (hW : IsWeightFamily W) (hind : iSupIndep W) {x y : L}
    (hx : x ∈ ⨆ ℓ, W ℓ) (hy : y ∈ ⨆ ℓ, W ℓ) : expand W (x * y) = expand W x * expand W y := by
  refine AddSubgroup.iSup_induction' (C := fun x _ => expand W (x * y) = expand W x * expand W y)
    _ (fun ℓ x hx => ?_) (by simp [expand_zero hind]) (fun a b ha hb iha ihb => ?_) hx
  · refine AddSubgroup.iSup_induction' (C := fun y _ => expand W (x * y) = expand W x * expand W y)
      _ (fun m y hy => ?_) (by simp [expand_zero hind]) (fun a b ha hb iha ihb => ?_) hy
    · rw [expand_of_mem hind (hW.mul_mem hx hy), expand_of_mem hind hx, expand_of_mem hind hy,
        torusChar_add, Units.val_mul, map_mul]
      ring
    · have hx' : x ∈ ⨆ ℓ, W ℓ := AddSubgroup.mem_iSup_of_mem ℓ hx
      rw [mul_add, expand_add hind (hW.mul_mem_iSup hx' ha) (hW.mul_mem_iSup hx' hb),
        expand_add hind ha hb, iha, ihb, mul_add]
  · rw [add_mul, expand_add hind (hW.mul_mem_iSup ha hy) (hW.mul_mem_iSup hb hy),
      expand_add hind ha hb, iha, ihb, add_mul]

theorem constantCoeff_expand (hind : iSupIndep W) {x : L} (hx : x ∈ ⨆ ℓ, W ℓ) :
    MvPowerSeries.constantCoeff (expand W x) = x := by
  refine AddSubgroup.iSup_induction' (C := fun x _ => MvPowerSeries.constantCoeff (expand W x) = x)
    _ (fun ℓ x hx => ?_) (by simp [expand_zero hind]) (fun a b ha hb iha ihb => ?_) hx
  · rw [expand_of_mem hind hx, map_mul, constantCoeff_torusChar, MvPowerSeries.constantCoeff_C,
      mul_one]
  · rw [expand_add hind ha hb, map_add, iha, ihb]

/-- `T(s) T(s)⁻¹ = 1` for a nonzero `s` in the sum of the `W_ℓ`. -/
theorem expand_mul_inv (hind : iSupIndep W) {s : L} (hs : s ∈ ⨆ ℓ, W ℓ) (hs0 : s ≠ 0) :
    expand W s * (expand W s)⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by rwa [constantCoeff_expand hind hs])

/-- `a s⁻¹ = b t⁻¹` when `a t = b s` and `s`, `t` have inverses. -/
private theorem mul_inv_eq_mul_inv {M : Type*} [CommRing M] [Inv M] {a b s t : M}
    (hs : s * s⁻¹ = 1) (ht : t * t⁻¹ = 1) (h : a * t = b * s) : a * s⁻¹ = b * t⁻¹ :=
  calc a * s⁻¹ = a * s⁻¹ * (t * t⁻¹) := by rw [ht, mul_one]
    _ = a * t * (s⁻¹ * t⁻¹) := by ring
    _ = b * s * (s⁻¹ * t⁻¹) := by rw [h]
    _ = b * t⁻¹ * (s * s⁻¹) := by ring
    _ = b * t⁻¹ := by rw [hs, mul_one]

/-- The fraction condition: every `y ∈ L` has `y s` in the sum of the `W_ℓ` for a nonzero `s` in it. -/
def HasFractions (W : (Fin r → ℤ) → AddSubgroup L) : Prop :=
  ∀ y : L, ∃ s ∈ ⨆ ℓ, W ℓ, s ≠ 0 ∧ y * s ∈ ⨆ ℓ, W ℓ

/-- The value `τ(y) = T(y s) T(s)⁻¹` for the chosen denominator `s` of `y`. -/
noncomputable def expandFrac (hfrac : HasFractions W) (y : L) : MvPowerSeries (Fin r) L :=
  expand W (y * (hfrac y).choose) * (expand W (hfrac y).choose)⁻¹

/-- `τ(y) = T(y t) T(t)⁻¹` for every nonzero `t` in the sum of the `W_ℓ` with `y t` in it. -/
theorem expandFrac_eq (hW : IsWeightFamily W) (hind : iSupIndep W) (hfrac : HasFractions W)
    {y t : L} (ht : t ∈ ⨆ ℓ, W ℓ) (ht0 : t ≠ 0) (hyt : y * t ∈ ⨆ ℓ, W ℓ) :
    expandFrac hfrac y = expand W (y * t) * (expand W t)⁻¹ := by
  obtain ⟨hs, hs0, hys⟩ := (hfrac y).choose_spec
  refine mul_inv_eq_mul_inv (expand_mul_inv hind hs hs0) (expand_mul_inv hind ht ht0) ?_
  rw [← expand_mul hW hind hys ht, ← expand_mul hW hind hyt hs]
  congr 1
  ring

/-- The ring map `τ : L → L⟦X⟧`, `τ(y) = T(y s) T(s)⁻¹`. -/
noncomputable def expandRingHom (hW : IsWeightFamily W) (hind : iSupIndep W)
    (hfrac : HasFractions W) : L →+* MvPowerSeries (Fin r) L where
  toFun := expandFrac hfrac
  map_one' := by
    have h1 : (1 : L) ∈ ⨆ ℓ, W ℓ := AddSubgroup.mem_iSup_of_mem 0 hW.one_mem
    rw [expandFrac_eq hW hind hfrac h1 one_ne_zero (by rwa [one_mul]), one_mul]
    exact expand_mul_inv hind h1 one_ne_zero
  map_mul' y z := by
    obtain ⟨s, hs, hs0, hys⟩ := hfrac y
    obtain ⟨t, ht, ht0, hzt⟩ := hfrac z
    have hst := hW.mul_mem_iSup hs ht
    have hst0 : s * t ≠ 0 := mul_ne_zero hs0 ht0
    have hyzst : y * z * (s * t) = y * s * (z * t) := by ring
    rw [expandFrac_eq hW hind hfrac hs hs0 hys, expandFrac_eq hW hind hfrac ht ht0 hzt,
      expandFrac_eq hW hind hfrac hst hst0 (by rw [hyzst]; exact hW.mul_mem_iSup hys hzt),
      hyzst, expand_mul hW hind hys hzt, expand_mul hW hind hs ht]
    have h1 := expand_mul_inv hind hs hs0
    have h2 := expand_mul_inv hind ht ht0
    have h3 := expand_mul_inv hind hst hst0
    rw [expand_mul hW hind hs ht] at h3
    calc expand W (y * s) * expand W (z * t) * (expand W s * expand W t)⁻¹
        = expand W (y * s) * expand W (z * t) * (expand W s * expand W t)⁻¹ *
            ((expand W s * (expand W s)⁻¹) * (expand W t * (expand W t)⁻¹)) := by
          rw [h1, h2, mul_one, mul_one]
      _ = expand W (y * s) * (expand W s)⁻¹ * (expand W (z * t) * (expand W t)⁻¹) *
            ((expand W s * expand W t) * (expand W s * expand W t)⁻¹) := by ring
      _ = _ := by rw [h3, mul_one]
  map_zero' := by
    have h1 : (1 : L) ∈ ⨆ ℓ, W ℓ := AddSubgroup.mem_iSup_of_mem 0 hW.one_mem
    rw [expandFrac_eq hW hind hfrac h1 one_ne_zero (by rw [zero_mul]; exact zero_mem _), zero_mul,
      expand_zero hind, zero_mul]
  map_add' y z := by
    obtain ⟨s, hs, hs0, hys⟩ := hfrac y
    obtain ⟨t, ht, ht0, hzt⟩ := hfrac z
    have hst := hW.mul_mem_iSup hs ht
    have hst0 : s * t ≠ 0 := mul_ne_zero hs0 ht0
    have hy : y * (s * t) ∈ ⨆ ℓ, W ℓ := by rw [← mul_assoc]; exact hW.mul_mem_iSup hys ht
    have hz : z * (s * t) ∈ ⨆ ℓ, W ℓ := by
      rw [show z * (s * t) = z * t * s by ring]
      exact hW.mul_mem_iSup hzt hs
    rw [expandFrac_eq hW hind hfrac hst hst0 hy, expandFrac_eq hW hind hfrac hst hst0 hz,
      expandFrac_eq hW hind hfrac hst hst0 (by rw [add_mul]; exact add_mem hy hz), add_mul,
      expand_add hind hy hz, add_mul]

/-- For an independent weight family `W` of `L` whose sum has `L` as its field of fractions, there is a ring map `τ : L → L⟦X_1, ..., X_r⟧` with `τ(f) = f E_ℓ`, `E_ℓ = ∏ (1 + X_i)^(ℓ_i)`, for every `f ∈ W_ℓ`. -/
theorem exists_ringHom (hW : IsWeightFamily W) (hind : iSupIndep W) (hfrac : HasFractions W) :
    ∃ τ : L →+* MvPowerSeries (Fin r) L, ∀ ℓ, ∀ f ∈ W ℓ,
      τ f = MvPowerSeries.C f *
        ((torusChar ℓ : (MvPowerSeries (Fin r) L)ˣ) : MvPowerSeries (Fin r) L) := by
  refine ⟨expandRingHom hW hind hfrac, fun ℓ f hf => ?_⟩
  have h1 : (1 : L) ∈ ⨆ ℓ, W ℓ := AddSubgroup.mem_iSup_of_mem 0 hW.one_mem
  change expandFrac hfrac f = _
  rw [expandFrac_eq hW hind hfrac h1 one_ne_zero
      (by rw [mul_one]; exact AddSubgroup.mem_iSup_of_mem ℓ hf), mul_one, expand_one hW hind,
    expand_of_mem hind hf]
  have h := MvPowerSeries.mul_inv_cancel (1 : MvPowerSeries (Fin r) L) (by simp)
  rw [one_mul] at h
  rw [h, mul_one]

end IsWeightFamily

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- Every link frame has a torus expansion (`IsTorusExpansion`): `K` is the field of fractions of the sum of the `K_ℓ`, which is direct. -/
theorem exists_isTorusExpansion : ∃ τ, A.IsTorusExpansion τ := by
  classical
  obtain ⟨τ, hτ⟩ := A.isWeightFamily.exists_ringHom A.independent A.exists_mul_mem_iSup_weight
  refine ⟨τ, fun ℓ f hf => ?_⟩
  rw [hτ ℓ f hf, mul_assoc, IsWeightFamily.torusChar_mul_prod]

/-- Every link frame has codimension at most `trdeg_k K` at every point of its link. -/
theorem codimLE_trdeg' :
    A.CodimLE (letI := A.algebraFunctionField; (Algebra.trdeg k A.X.functionField).toNat) :=
  A.codimLE_trdeg A.exists_isTorusExpansion.choose_spec

/-- Every link frame has codimension at most `n(A) + j(A)` at every point of its link (Lemma 11.1.2(4), `trdeg_k K = n(A) + j(A)`). -/
theorem codimLE_n_add_j : A.CodimLE (A.n + A.j) := by
  have h := A.codimLE_trdeg'
  rwa [A.trdeg_eq, ← Nat.cast_add, Cardinal.toNat_natCast] at h

end LinkFrame

end Singularity
