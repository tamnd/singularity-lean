/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorCoeffDegree
import Singularity.Link.IdealNorm
import Singularity.Statements.CubeFrame

/-!
# Control in bounded Taylor order

This file is PR5 (the order bound, first part) of the plan for P7 (family principalization) for the patching system `G(A)` of a link frame `A` (item PC.11 of issue #1432). It defines the order condition used by pointwise order reduction (Definition 10.7 of the notes on resolution of varieties).

The model `f : Y ⟶ X` controls `J` at `w` in order at most `ν` if the condition of `Controls` holds with a log Taylor map `τ` for which the coefficients of degree at most `ν` already give the norm of the whole Taylor coefficient ideal: `|Tc_τ(J R)|_w' ≤ |Tc^{≤ν}_τ(J R)|_w'`. Since `Tc^{≤ν}_τ(J R) ⊆ Tc_τ(J R)`, this is an equality. In order `0` it is `Controls` itself, because `Tc^{≤0}_τ(J R) = J R` (`taylorCoeffIdealLE_zero`). The condition grows with `ν`, because `Tc^{≤ν}_τ(J R)` does (`taylorCoeffIdealLE_mono`).

## Main definitions

* `Singularity.OrderLEOn`: `f` controls `J` at `w` in order at most `ν`.
* `Singularity.OrderLE`: the normalized blowup along `s` controls `J` at `w` in order at most `ν`.
* `Singularity.LinkFrame.CubeFrame.OrderLE`: the same on a cube frame, at the rescaled point.

## Main results

* `Singularity.orderLEOn_zero_iff`, `Singularity.orderLE_zero_iff`, `Singularity.LinkFrame.CubeFrame.orderLE_zero_iff`: order at most `0` is control.
* `Singularity.OrderLEOn.mono`, `Singularity.OrderLE.mono`, `Singularity.LinkFrame.CubeFrame.OrderLE.mono`: the condition is monotone in `ν`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries

universe u

namespace Singularity

section Order

variable {p : ℕ} {X : Scheme.{u}}

/-- The model `f : Y ⟶ X` controls `J` at `w` in order at most `ν`, for the boundary `π`: there is a point `w'` of `Y` over `w` such that, with `R` the local ring at its centre, `R` has a log chart `C` for `π R`, elements `b` of `R` that lift an absolute `p`-basis of the residue field, and a log Taylor map `τ` for `C` and `b` with `|Tc_τ(J R)|_w' ≤ |Tc^{≤ν}_τ(J R)|_w'`. -/
def OrderLEOn (p : ℕ) {Y : Scheme.{u}} (f : Y ⟶ X) (π J : X.IdealSheafData) (ν : ℕ)
    (w : BethPoint X) : Prop :=
  ∃ w' : BethPoint Y, w'.LiesOver f w ∧
    ∃ (C : LogChart (Y.presheaf.stalk w'.centre) (pullbackIdealAt f π w'.centre))
      (s : ℕ) (b : Fin s → Y.presheaf.stalk w'.centre),
      (∃ _ : ExpChar (ResidueField (Y.presheaf.stalk w'.centre)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) ∧
      ∃ τ, IsLogTaylorMap C b τ ∧
        w'.norm (taylorCoeffIdeal τ (pullbackIdealAt f J w'.centre)) ≤
          w'.norm (taylorCoeffIdealLE τ (pullbackIdealAt f J w'.centre) ν)

/-- The normalized blowup of `X` along `s` controls `J` at `w` in order at most `ν`, for the boundary `π`. -/
def OrderLE (p : ℕ) (π s J : X.IdealSheafData) (ν : ℕ) (w : BethPoint X) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsNormalizedBlowup f s ∧ OrderLEOn p f π J ν w

variable {Y : Scheme.{u}} {f : Y ⟶ X} {π s J : X.IdealSheafData} {ν ν' : ℕ} {w : BethPoint X}

/-- Control in order at most `0` is control: `Tc^{≤0}_τ(J R) = J R`. -/
theorem orderLEOn_zero_iff : OrderLEOn p f π J 0 w ↔ Controls p f π J w := by
  constructor
  · rintro ⟨w', hw', C, n, b, hb, τ, hτ, hle⟩
    refine ⟨w', hw', C, n, b, hb, τ, hτ, ?_⟩
    rwa [taylorCoeffIdealLE_zero τ _ hτ.constantCoeff_eq] at hle
  · rintro ⟨w', hw', C, n, b, hb, τ, hτ, hle⟩
    refine ⟨w', hw', C, n, b, hb, τ, hτ, ?_⟩
    rwa [taylorCoeffIdealLE_zero τ _ hτ.constantCoeff_eq]

/-- Control in order at most `ν` gives control in order at most `ν'` for `ν ≤ ν'`. -/
theorem OrderLEOn.mono (h : ν ≤ ν') (hf : OrderLEOn p f π J ν w) : OrderLEOn p f π J ν' w := by
  obtain ⟨w', hw', C, n, b, hb, τ, hτ, hle⟩ := hf
  exact ⟨w', hw', C, n, b, hb, τ, hτ,
    hle.trans (seminormIdeal_mono w'.le_one (taylorCoeffIdealLE_mono τ _ h))⟩

/-- `s` controls `J` at `w` in order at most `0` exactly when `s ▷_w J`. -/
theorem orderLE_zero_iff : OrderLE p π s J 0 w ↔ ControlsAt p π s J w := by
  constructor
  · rintro ⟨Y, f, hf, h⟩
    exact ⟨Y, f, hf, orderLEOn_zero_iff.1 h⟩
  · rintro ⟨Y, f, hf, h⟩
    exact ⟨Y, f, hf, orderLEOn_zero_iff.2 h⟩

/-- The order condition is monotone in `ν`. -/
theorem OrderLE.mono (h : ν ≤ ν') (hs : OrderLE p π s J ν w) : OrderLE p π s J ν' w := by
  obtain ⟨Y, f, hf, h'⟩ := hs
  exact ⟨Y, f, hf, h'.mono h⟩

end Order

namespace LinkFrame

namespace CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- `s` controls `J` at `z` in order at most `ν` on the cube frame `A_S` (the convention of Section 11.3): the condition `OrderLE` for the pair `(X_S, π_S)` at the rescaled point `ẑ`. -/
def OrderLE (p : ℕ) (C : A.CubeFrame S) (s J : C.frame.X.IdealSheafData) (ν : ℕ)
    (z : C.frame.Link) : Prop :=
  Singularity.OrderLE p C.cubeBoundary s J ν (C.rescale z)

variable {C : A.CubeFrame S} {s J : C.frame.X.IdealSheafData} {ν ν' : ℕ} {z : C.frame.Link}

/-- On a cube frame, order at most `0` is control. -/
theorem orderLE_zero_iff : C.OrderLE p s J 0 z ↔ C.ControlsAt p s J z :=
  Singularity.orderLE_zero_iff

/-- On a cube frame, the order condition is monotone in `ν`. -/
theorem OrderLE.mono (h : ν ≤ ν') (hs : C.OrderLE p s J ν z) : C.OrderLE p s J ν' z :=
  Singularity.OrderLE.mono h hs

end CubeFrame

end LinkFrame

end Singularity
