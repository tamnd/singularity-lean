/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting
import Singularity.Monomialization.Valuation.Extension

/-!
# Dependent and independent Artin-Schreier defect

Definition 16.1.1 of Volume 10 of the handbook. Let `F ⊆ Ω` be henselian and `F(ϑ) / F` an Artin-Schreier extension with defect, `℘(ϑ) = ϑ^p - ϑ ∈ F` and `ϑ ∉ F`. The extension is independent if `sup ν(ϑ - F) = 0`, and dependent if `sup ν(ϑ - F) < 0`.

## Main definitions

* `IsArtinSchreierDefect p F ϑ`: `F` is henselian and `F(ϑ) / F` is an Artin-Schreier extension with defect.
* `IsIndependentDefect p F ϑ`: Definition 16.1.1, the extension is independent.
* `IsDependentDefect p F ϑ`: Definition 16.1.1, the extension is dependent.

## Choices

The valuation of a subfield of `Ω` is the restriction of the valuation ring of the absolute value of `Ω`. `F` is henselian in the sense of `IsHenselian`, Definition 4.5.1. Over a henselian field the fundamental equality reads `p = d e f`, so the extension has defect exactly when it is immediate (Section 16.1), and the defect is stated as `IsImmediate`, Definition 4.4.2. With `ν = -log |·|`, `sup ν(ϑ - F) = -log dist(ϑ, F)`, where `dist(ϑ, F) = inf_{c ∈ F} |ϑ - c|` is `distance F ϑ`. So the extension is independent if `dist(ϑ, F) = 1` and dependent if `dist(ϑ, F) > 1`. The characteristic `p` is a parameter, as in `OneVariable/Witness.lean`.
-/

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `F ⊆ Ω` is henselian and `F(ϑ) / F` is an Artin-Schreier extension with defect (Section 16.1): `ϑ ∉ F`, `℘(ϑ) = ϑ^p - ϑ ∈ F`, and the extension `F(ϑ) / F` is immediate for the restrictions of the absolute value of `Ω`. -/
structure IsArtinSchreierDefect (p : ℕ) (F : IntermediateField k (HahnSeries ℝ κ))
    (ϑ : HahnSeries ℝ κ) : Prop where
  isHenselian : IsHenselian (Charts.absVal.valuationSubring.comap (algebraMap F (HahnSeries ℝ κ)))
  not_mem : ϑ ∉ F
  sub_mem : ϑ ^ p - ϑ ∈ F
  isImmediate : IsImmediate F
    (Charts.absVal.valuationSubring.comap (IntermediateField.adjoin F {ϑ}).val.toRingHom)

/-- Definition 16.1.1, an independent Artin-Schreier defect extension: `F(ϑ) / F` is an Artin-Schreier extension with defect of the henselian field `F` and `sup ν(ϑ - F) = 0`, that is, `dist(ϑ, F) = 1`. -/
def IsIndependentDefect (p : ℕ) (F : IntermediateField k (HahnSeries ℝ κ)) (ϑ : HahnSeries ℝ κ) :
    Prop :=
  IsArtinSchreierDefect p F ϑ ∧ distance F ϑ = 1

/-- Definition 16.1.1, a dependent Artin-Schreier defect extension: `F(ϑ) / F` is an Artin-Schreier extension with defect of the henselian field `F` and `sup ν(ϑ - F) < 0`, that is, `dist(ϑ, F) > 1`. -/
def IsDependentDefect (p : ℕ) (F : IntermediateField k (HahnSeries ℝ κ)) (ϑ : HahnSeries ℝ κ) :
    Prop :=
  IsArtinSchreierDefect p F ϑ ∧ 1 < distance F ϑ

end Singularity.Monomialization
