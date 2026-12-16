/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Lift
import Singularity.Flows.Proof.Level.GenericBase

/-!
# The approximation condition of a level from the tensor norm condition of its model

This file is a step of item F41 of the plan for Statement F (issue #1434). The curve setting of a level (`Singularity.Arc.CurveSetting.ofLevel`) asks for the approximation condition: if `η(h)` is close to `Z^(p^e)` for some `Z` in the closed field `KK` of the hull setting, then it is as close to `η(b)^(p^e)` for some `b ∈ K`. This file reduces that condition to the tensor norm condition for the image `η(M)` of the subfield `M` of the model `S` of the level inside the closed field `KKj` of the level.

## The proof

Let `a` be the exponent of the model, so that `g^(p^a) ∈ M` for every `g ∈ K`, and let `q = e + a`.

1. *The model inside `KKj`.* For `h ∈ M` the element `η(h)` is the value `ξ(Φ₀(h))` of the generic point at the series of the model over the second large field, so it lies in `KKj`. The coefficients of `Φ(h)` are the values of `ξ` at the divided derivatives of `Φ₀(h)`, and by the Taylor formula at the generic point these are the coefficients of the Taylor series `tayj(η(h))`. So `Φ(h) = tayj(η(h))`.
2. *The Frobenius shift.* Raise `η(h) - Z^(p^e)` to the power `p^a`. This gives `α - y` with `α = η(h)^(p^a) = η(h^(p^a))` in `F = η(M)` and `y = Z^(p^q)`. Since `KK = KKj ⊔ η(K)`, the element `y` lies in `L ⊔ KKj^(p^q)` with `L = η(K)^(p^q)`. The fields satisfy `L ⊆ F ⊆ KKj` and `F^(p^q) ⊆ L`, because `M` contains `K^(p^a)` and lies in `K`. The tensor norm step (`Singularity.Arc.exists_mem_sub_lt_of_hasTensorNorm`) gives `x = η(b)^(p^q)` in `L` as close to `α` as `y`. Then `α - x = η(h - b^(p^e))^(p^a)`, and taking `p^a`-th roots of absolute values gives the approximation condition.

## Main results

* `Singularity.Model.LevelData.map_mem_KKj`: `η(h)` lies in `KKj` for `h` in the subfield of the model.
* `Singularity.Model.LevelData.Φ_eq_tayj`: the series of the model is the Taylor series in `KKj`, `Φ(h) = tayj(η(h))`.
* `Singularity.Model.LevelData.happrox_of_hasTensorNorm`: the approximation condition of `Singularity.Arc.CurveSetting.ofLevel` from the tensor norm condition for `η(M)` inside `KKj`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull Arc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ)

/-- A member of the subfield of the model `S` as a member of the subfield of `S₀`. -/
def toM₀ (h : Y.S.M) : Y.S₀.M :=
  ⟨h, Y.M_eq ▸ h.2⟩

/-- For `h` in the subfield of the model, `η(h) = ξ(Φ₀(h))` lies in the closed field `KKj`. -/
theorem map_mem_KKj (h : Y.S.M) : η h ∈ Y.KKj := by
  have e : Y.ξ ⟨Y.S₀.Φ (Y.toM₀ h), Y.S₀.isVirtualCoordinates.isGaussBounded _⟩ = η h :=
    Y.ξ_Φ (Y.toM₀ h) _ rfl
  exact e ▸ Y.ξ_mem_KKj _

/-- **The model is the Taylor series in `KKj`.** For `h` in the subfield of the model,
`Φ(h) = tayj(η(h))`: both have the coefficient `ξ(D^(I) Φ₀(h))` at `I`. -/
theorem Φ_eq_tayj [Fact p.Prime] [CharP Y.P₀ p] [PerfectRing Y.P₀ p] (h : Y.S.M) :
    Y.S.Φ h = Y.tayj ⟨η h, Y.map_mem_KKj h⟩ := by
  ext I
  have hb := Y.S₀.isVirtualCoordinates.isGaussBounded (Y.toM₀ h)
  let f : {f : MvPowerSeries (Fin n) Y.P₀ // IsUnitBounded Y.w₀ f} := ⟨Y.S₀.Φ (Y.toM₀ h), hb⟩
  let g : {f : MvPowerSeries (Fin n) Y.P₀ // IsUnitBounded Y.w₀ f} :=
    ⟨_, isUnitBounded_hasseDeriv hb I⟩
  rw [Y.coeff_Φ (Y.toM₀ h) h I g rfl rfl,
    Y.coeff_tayj_ξ f g I rfl ⟨η h, Y.map_mem_KKj h⟩ (Y.ξ_Φ (Y.toM₀ h) f rfl).symm]

/-- The image `η(M)` of the subfield of the model, as a subfield of `P`. -/
def modelField : Subfield P :=
  Y.S.M.toSubfield.map (η : K →+* P)

theorem mem_modelField {x : P} : x ∈ Y.modelField ↔ ∃ h ∈ Y.S.M, η h = x :=
  Subfield.mem_map

/-- The image `η(M)` of the subfield of the model lies in `KKj`. -/
theorem modelField_le_KKj : Y.modelField ≤ Y.KKj := fun _ hx => by
  obtain ⟨h, hh, rfl⟩ := Y.mem_modelField.1 hx
  exact Y.map_mem_KKj ⟨h, hh⟩

/-- **The approximation condition of a level.** If for every `N` the Frobenius images
`η(M)^(p^N) ⊆ η(M)` and `KKj^(p^N)` satisfy the tensor norm condition, then every `η(h)` within
`s` of `Z^(p^e)` for some `Z ∈ KK` is within `s` of `η(b)^(p^e)` for some `b ∈ K`. This is the
condition `happrox` of `Singularity.Arc.CurveSetting.ofLevel`. -/
theorem happrox_of_hasTensorNorm [hp : Fact p.Prime]
    (htens : ∀ N, HasTensorNorm w (iterateFrobeniusImage p N Y.modelField) Y.modelField
      (iterateFrobeniusImage p N Y.KKj))
    (h : K) (e : ℕ) (Z : P) (hZ : Z ∈ Y.T.KK) (s : ℝ≥0) (hs : w (η h - Z ^ p ^ e) < s) :
    ∃ b : K, w (η (h - b ^ p ^ e)) < s := by
  have : CharP P p := (expChar_prime_iff (R := P) hp.out).mp inferInstance
  set a := Y.S.a
  set L := iterateFrobeniusImage p (e + a) η.fieldRange.toSubfield with hL
  have hpow : ∀ x : P, x ^ p ^ (e + a) = (x ^ p ^ e) ^ p ^ a := fun x => by
    rw [pow_add, pow_mul]
  have hLF : L ≤ Y.modelField := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨b, rfl⟩ := (AlgHom.mem_fieldRange (f := η)).1 hz
    refine Y.mem_modelField.2 ⟨(b ^ p ^ e) ^ p ^ a, Y.S.pow_mem _, ?_⟩
    rw [iterateFrobenius_def, hpow, map_pow, map_pow]
  have hFa : iterateFrobeniusImage p (e + a) Y.modelField ≤ L := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨g, -, rfl⟩ := Y.mem_modelField.1 hz
    exact Subfield.mem_map.2 ⟨η g, (AlgHom.mem_fieldRange (f := η)).2 ⟨g, rfl⟩, rfl⟩
  have hα : (η h ^ p ^ a) ^ p ^ 0 ∈ Y.modelField := by
    rw [pow_zero, pow_one, ← map_pow η]
    exact Y.mem_modelField.2 ⟨_, Y.S.pow_mem h, rfl⟩
  have hy : Z ^ p ^ (e + a) ∈ L ⊔ iterateFrobeniusImage p (e + a) Y.KKj := by
    have hZ' : Z ^ p ^ (e + a) ∈ (Y.KKj ⊔ η.fieldRange.toSubfield).map
        (iterateFrobenius P p (e + a)) :=
      Subfield.mem_map.2 ⟨Z, Y.KK_eq ▸ hZ, by rw [iterateFrobenius_def]⟩
    rw [Subfield.map_sup, sup_comm] at hZ'
    exact hZ'
  have hr : w (η h ^ p ^ a - Z ^ p ^ (e + a)) < s ^ p ^ a := by
    rw [hpow, ← sub_pow_char_pow, Valuation.map_pow]
    exact pow_lt_pow_left₀ hs zero_le (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨x, hx, hlt⟩ := exists_mem_sub_lt_of_hasTensorNorm (w := w) hLF Y.modelField_le_KKj
    hFa htens hα hy hr
  obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hx
  obtain ⟨b, rfl⟩ := (AlgHom.mem_fieldRange (f := η)).1 hz
  refine ⟨b, lt_of_pow_lt_pow_left₀ (p ^ a) zero_le ?_⟩
  have e1 : η h ^ p ^ a - iterateFrobenius P p (e + a) (η b) = η (h - b ^ p ^ e) ^ p ^ a := by
    rw [iterateFrobenius_def, hpow, map_sub, map_pow, sub_pow_char_pow]
  rwa [e1, Valuation.map_pow] at hlt

end LevelData

end Model

end Singularity
