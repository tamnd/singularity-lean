/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.IsometricEmbedding
import Singularity.Flows.Proof.Large.Hahn
import Singularity.Flows.Proof.Level.Isometric.Embed
import Singularity.Flows.Proof.Level.Isometric.Immediate
import Singularity.Flows.Proof.Wound.EtaleDefs

/-!
# Maximal immediate extensions in characteristic `p`

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step ET
(the frame over an étale extension). It proves the input ET3
`Singularity.Wound.ExistsMaximalImmediateExtension`: every valued field `(C, v)` of
characteristic `p` has an isometric immediate extension that is spherically complete.

No ultrapower is needed. Let `k` be the prime field of `C`; every valuation is trivial on it,
since `x ^ p = x` there. Choose an algebraically closed field `κ ⊇ k` whose transcendence degree
over `k` is at least the cardinality of `C`. Then `C` has an isometric `k`-embedding `σ` into the
Hahn field `Ω = κ((t^ℝ))` (`Singularity.Charts.exists_algHom_absVal_eq_of_trdeg_le_trdeg`), so
`|σ a| = v a` for every `a` in `C`. The field `Ω` is algebraically closed and spherically
complete, so the image of `σ` lies in a subfield `K'` of `Ω` that is spherically complete and
immediate over it (`Singularity.exists_isSphericallyComplete_isImmediateSubfield`). The extension
is `K'` with the restriction of `|·|`, and `σ` with its values in `K'`.

## Main results

* `Singularity.valuation_eq_one_of_mem_bot`: in characteristic `p` a valuation is `1` on the
  nonzero elements of the prime field.
* `Singularity.Charts.exists_isAlgClosed_le_trdeg`: over every field there are algebraically
  closed fields of transcendence degree at least any given cardinal.
* `Singularity.Wound.exists_maximalImmediateExtension`: the input
  `Singularity.Wound.ExistsMaximalImmediateExtension`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity

/-- In characteristic `p` a valuation is `1` on the nonzero elements of the prime field: they
satisfy `x ^ p = x`, so `v x ^ (p - 1) = 1`. -/
theorem valuation_eq_one_of_mem_bot {C : Type*} [Field C] (p : ℕ) [hp : Fact p.Prime]
    [CharP C p] (v : Valuation C ℝ≥0) {x : C} (hx : x ∈ (⊥ : Subfield C)) (hx0 : x ≠ 0) :
    v x = 1 := by
  have hfix : x ^ p = x := by
    have h : frobenius C p x = RingHom.id C x :=
      (bot_le : (⊥ : Subfield C) ≤ (frobenius C p).eqLocusField (RingHom.id C)) hx
    rwa [frobenius_def, RingHom.id_apply] at h
  have hv0 : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hp1 : p - 1 ≠ 0 := by
    have := hp.out.two_le
    omega
  have h : v x ^ (p - 1) * v x = 1 * v x := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, one_mul, ← map_pow, hfix]
  exact (pow_eq_one_iff.1 (mul_right_cancel₀ hv0 h)).resolve_right hp1

namespace Charts

/-- Over every field `k` and every cardinal `c` there is an algebraically closed field `κ ⊇ k`
with `c ≤ trdeg_k κ`: an algebraic closure of a field of rational functions over `k` in `c`
variables. -/
theorem exists_isAlgClosed_le_trdeg (k : Type u) [Field k] (c : Cardinal.{u}) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), IsAlgClosed κ ∧ c ≤ Algebra.trdeg k κ := by
  let F := FractionRing (MvPolynomial c.out k)
  let f : MvPolynomial c.out k →ₐ[k] AlgebraicClosure F :=
    (IsScalarTower.toAlgHom k F (AlgebraicClosure F)).comp
      (IsScalarTower.toAlgHom k (MvPolynomial c.out k) F)
  have hf : Function.Injective f :=
    (algebraMap F (AlgebraicClosure F)).injective.comp
      (IsFractionRing.injective (MvPolynomial c.out k) F)
  have hle : #c.out ≤ Algebra.trdeg k (AlgebraicClosure F) := by
    simpa using ((MvPolynomial.algebraicIndependent_X c.out k).map' hf).lift_cardinalMk_le_trdeg
  exact ⟨AlgebraicClosure F, inferInstance, inferInstance, AlgebraicClosure.isAlgClosed F,
    by rwa [mk_out] at hle⟩

end Charts

namespace Wound

/-- **Maximal immediate extensions** (`Singularity.Wound.ExistsMaximalImmediateExtension`).
Every valued field `(C, v)` of characteristic `p` has an isometric immediate extension that is
spherically complete: a spherically complete subfield of a Hahn field `κ((t^ℝ))`, immediate over
an isometric image of `C`. -/
theorem exists_maximalImmediateExtension (p : ℕ) [Fact p.Prime] :
    ExistsMaximalImmediateExtension.{u} p := by
  intro C _ _ v
  -- `v` is trivial on the prime field `k` of `C`
  let k : Subfield C := ⊥
  have : CharP k p := (RingHom.charP_iff_charP (algebraMap k C) p).2 inferInstance
  have hv : ∀ c : k, c ≠ 0 → v (algebraMap k C c) = 1 := fun c hc =>
    valuation_eq_one_of_mem_bot p v c.2 fun h => hc (Subtype.ext h)
  -- an isometric `k`-embedding `σ` of `C` into `κ((t^ℝ))`
  obtain ⟨κ, _, _, hκ, hCκ⟩ := Charts.exists_isAlgClosed_le_trdeg k #C
  have := hκ
  have : IsAlgClosed (HahnSeries ℝ κ) := Charts.isAlgClosed_model.1
  obtain ⟨σ, hσ⟩ := Charts.exists_algHom_absVal_eq_of_trdeg_le_trdeg p
    ((LargeField.trdeg_le_cardinalMk' k C).trans hCκ) v hv
  -- a spherically complete subfield `K'` immediate over the image of `σ`
  obtain ⟨K', hFK, hK', himm⟩ := exists_isSphericallyComplete_isImmediateSubfield
    (Charts.isSphericallyComplete_absVal (κ := κ)) (σ : C →+* HahnSeries ℝ κ).fieldRange
  have hmem : ∀ c : C, σ c ∈ K' := fun c => hFK (RingHom.mem_fieldRange.2 ⟨c, rfl⟩)
  refine ⟨K', inferInstance, Charts.absVal.comap K'.subtype,
    (σ : C →+* HahnSeries ℝ κ).codRestrict K' hmem, fun c => hσ c, hK', fun x hx => ?_⟩
  obtain ⟨y, hy, hlt⟩ := himm x x.2 fun h => hx (Subtype.ext h)
  obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hy
  exact ⟨c, hlt⟩

end Wound

end Singularity
