/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussEmbedding
import Singularity.Link.SkeletonFace
import Singularity.Link.ValuationRing

/-!
# A point of the link as a map into the Hahn field

This file is part of item PC.9 of Statement P on issue #1432. It is the entry of the push at a point that need not be valuative. Let `w` be a point of the link of a frame `A` over a field `k` of characteristic `p`, with centre `z`, and let `κ ⊇ k` be algebraically closed of infinite transcendence degree. Write `Ω = κ((t^ℝ))` with the absolute value `Charts.absVal`, `|f| = exp (-ord f)`, so that `|t| = e^(-1)`. There is a `k`-algebra map `π : 𝒪_{X,z} → Ω` with `|π f| = |f|_w` (`LinkFrame.exists_algHom_absVal_eq_seminorm`). Its kernel is the kernel `𝔭` of `w`, which is not zero when `w` is not valuative, so `π` is a map and not an embedding.

The push of a coordinate ball (`Charts.exists_isBallPushOf`) takes as base a `k`-algebra map `R → Ω` on a subalgebra `R` of `Ω`. `LinkFrame.exists_algHom_range_absVal_eq_seminorm` gives the base in that form: `R` is the image of `𝒪_{X,z}` under an injective `k`-algebra map `ι : 𝒪_{X,z} → Ω`, and the map `R → Ω` has `|·| ≤ 1` and is smaller than `1` on the maximal ideal.

## The proof

The seminorm of `w` is the valuation of `w` on the field `κ(ξ_w) = Frac(𝒪_{X,z} / 𝔭)` (`BethPoint.seminorm_eq_valuation`), and it is `1` on the constants, which are units. The field `κ(ξ_w)` has finite transcendence degree over `k`: it is algebraic over `𝒪_{X,z} / 𝔭`, a quotient of `𝒪_{X,z}`, which embeds in the function field `K`. Proposition 20.2.2(c) (`Charts.exists_algHom_absVal_eq`) embeds `κ(ξ_w)` isometrically into `Ω`, and `π` is this embedding composed with `𝒪_{X,z} → κ(ξ_w)`.

## An example

Take `k = F_p`, `X = A^2 = Spec k[x, y]` with boundary `V(x)`, and `w` centred at the origin with `|f|_w = e^(-ord_x f(x, 0))`. Then `|x|_w = e^(-1)` and `|y|_w = 0`, so `𝔭 = (y)` and `w` is not valuative. Here `κ(ξ_w) = k(x)` with the `x`-adic valuation, and `π(f) = f(t, 0)`, with `|π f| = exp (-ord_x f(x, 0)) = |f|_w`. For the second form take `ι(x) = t` and `ι(y) = s` with `s ∈ κ` transcendental over `k`, which is injective; then `π(ι f) = f(t, 0)`.

## Main results

* `LinkFrame.exists_algHom_absVal_eq_seminorm`: a point of the link as a `k`-algebra map `π : 𝒪_{X,z} → Ω` with `|π f| = |f|_w`.
* `LinkFrame.exists_algHom_range_absVal_eq_seminorm`: the same on the image of an injective `ι : 𝒪_{X,z} → Ω`, in the form of the base of the push.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry Cardinal IsLocalRing

open scoped NNReal

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- **A point of the link as a map into the Hahn field.** Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed of infinite transcendence degree. For a point `w` of the link with centre `z` there is a `k`-algebra map `π : 𝒪_{X,z} → κ((t^ℝ))` with `|π f| = |f|_w`. Its kernel is the kernel of `w`: `w` need not be valuative. -/
theorem exists_algHom_absVal_eq_seminorm (p : ℕ) [Fact p.Prime] [CharP k p]
    {κ : Type u} [Field κ] [Algebra k κ] [IsAlgClosed κ] (hκ : ℵ₀ ≤ Algebra.trdeg k κ)
    (w : A.Link) :
    letI := (A.toStalk w.centre).toAlgebra
    ∃ π : A.X.presheaf.stalk w.centre →ₐ[k] HahnSeries ℝ κ,
      ∀ f, (Charts.absVal (π f) : ℝ) = w.seminorm f := by
  let _ : Algebra k (A.X.presheaf.stalk w.centre) := (A.toStalk w.centre).toAlgebra
  let _ := A.algebraFunctionField
  let φ : A.X.presheaf.stalk w.centre →ₐ[k] A.X.functionField :=
    { algebraMap (A.X.presheaf.stalk w.centre) A.X.functionField with
      commutes' := fun c => RingHom.congr_fun (A.algebraMap_comp_toStalk w.centre) c }
  have hφ := trdeg_le_of_injective φ (IsFractionRing.injective _ _)
  let v := w.toBethPoint
  let S := A.X.presheaf.stalk w.centre
  let D := S ⧸ v.stalkValuation.supp
  have hD : Algebra.trdeg k D ≤ Algebra.trdeg k S :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have : FaithfulSMul k D :=
    (faithfulSMul_iff_algebraMap_injective k D).mpr (algebraMap k D).injective
  have : FaithfulSMul D v.ValuationField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have : Algebra.IsAlgebraic D v.ValuationField :=
    IsLocalization.isAlgebraic (R := D) (S := v.ValuationField) (M := nonZeroDivisors D)
  have h := lift_trdeg_add_eq k D v.ValuationField
  rw [trdeg_eq_zero (R := D) (A := v.ValuationField), Cardinal.lift_zero, add_zero,
    Cardinal.lift_inj] at h
  have ht : Algebra.trdeg k v.ValuationField ≤ ℵ₀ :=
    h ▸ (hD.trans hφ).trans A.trdeg_lt_aleph0.le
  have htoField : ∀ f : S, algebraMap D v.ValuationField (Ideal.Quotient.mkₐ k _ f) =
      v.toField f := fun f => rfl
  have hv : ∀ c : k, c ≠ 0 → v.valuation (algebraMap k v.ValuationField c) = 1 := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply k D, ← AlgHom.commutes (Ideal.Quotient.mkₐ k _),
      htoField, v.valuation_toField]
    refine NNReal.eq ?_
    rw [BethPoint.coe_stalkValuation, NNReal.coe_one]
    exact v.seminorm_eq_one_of_isUnit ((IsUnit.mk0 c hc).map (A.toStalk w.centre))
  obtain ⟨σ, hσ⟩ := Charts.exists_algHom_absVal_eq p hκ ht v.valuation hv
  refine ⟨σ.comp ((IsScalarTower.toAlgHom k D v.ValuationField).comp
    (Ideal.Quotient.mkₐ k _)), fun f => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', htoField, hσ,
    v.seminorm_eq_valuation]

/-- **The base of the push.** For an injective `k`-algebra map `ι : 𝒪_{X,z} → κ((t^ℝ))` with image `R`, there is a `k`-algebra map `π : R → κ((t^ℝ))` with `|π(ι f)| = |f|_w`, `|π| ≤ 1` on `R`, and `|π(ι f)| < 1` for `f` in the maximal ideal. This is the base that `Charts.exists_isBallPushOf` takes. -/
theorem exists_algHom_range_absVal_eq_seminorm (p : ℕ) [Fact p.Prime] [CharP k p]
    {κ : Type u} [Field κ] [Algebra k κ] [IsAlgClosed κ] (hκ : ℵ₀ ≤ Algebra.trdeg k κ)
    (w : A.Link) :
    letI := (A.toStalk w.centre).toAlgebra
    ∀ ι : A.X.presheaf.stalk w.centre →ₐ[k] HahnSeries ℝ κ, Function.Injective ι →
    ∃ π : ι.range →ₐ[k] HahnSeries ℝ κ,
      (∀ f, (Charts.absVal (π ⟨ι f, ι.mem_range_self f⟩) : ℝ) = w.seminorm f) ∧
      (∀ g, Charts.absVal (π g) ≤ 1) ∧
      ∀ f ∈ maximalIdeal (A.X.presheaf.stalk w.centre), Charts.absVal (π ⟨ι f, ι.mem_range_self f⟩) < 1 := by
  let _ : Algebra k (A.X.presheaf.stalk w.centre) := (A.toStalk w.centre).toAlgebra
  intro ι hι
  obtain ⟨π, hπ⟩ := A.exists_algHom_absVal_eq_seminorm p hκ w
  let e := AlgEquiv.ofInjective ι hι
  have he : ∀ f, e.symm ⟨ι f, ι.mem_range_self f⟩ = f := fun f => e.symm_apply_apply f
  have h : ∀ f, (Charts.absVal (π.comp e.symm.toAlgHom ⟨ι f, ι.mem_range_self f⟩) : ℝ) = w.seminorm f :=
    fun f => by
      change (Charts.absVal (π (e.symm ⟨ι f, ι.mem_range_self f⟩)) : ℝ) = _
      rw [he, hπ]
  refine ⟨π.comp e.symm.toAlgHom, h, fun g => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf⟩ := (AlgHom.mem_range ι).1 g.2
    rw [show g = ⟨ι f, ι.mem_range_self f⟩ from Subtype.ext hf.symm, ← NNReal.coe_le_coe, h,
      NNReal.coe_one]
    exact w.le_one f
  · rw [← NNReal.coe_lt_coe, h, NNReal.coe_one]
    exact w.lt_one f hf

end LinkFrame

end Singularity
