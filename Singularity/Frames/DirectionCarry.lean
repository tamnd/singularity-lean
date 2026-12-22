/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ValuedFieldPush
import Singularity.Charts.ValuedFieldHahn
import Singularity.Charts.Proof.TightFlat

/-!
# Clauses (3a), (3b) and (3c) of a solution read on an abstract field

This file is step FG-3 of item PC.7g of the plan for Statement P (issue #1432). Let `S` be a candidate solution of a datum `D` of Statement C, with field `K(u) ⊆ Ω`, and let `ι' : K' → Ω` be a `k`-embedding of a field `K'` onto `K(u)` with `|ι' a| = v(a)` for an absolute value `v` of `K'`. Each translation `α'_l` of `S` is read on `K'` through `ι'` (`pullbackα`), and its rescaling by the new variable `u_{ℓ(l)}` is read as the rescaling by `pullbackU`.

* `IsFlatSolution.isPushCarried_pullbackα`: clause (3b) of a solution of `C♭` gives `ValuedField.IsPushCarried` at the chart `S.C` read through `ι'`.
* `IsTightFlatSolution.isPushVisible_pullbackα`: clause (3c) of a tight-flat solution, at a marked translation below its cap, gives `ValuedField.IsPushVisible` there.
* `IsSolution.isPushVisible_pullbackα`: the same for a solution of Statement C, at any translation below its cap.
* `IsSolution.c_lt_of_not_isNormNonincreasingAt`: the strict bound of clause (3a) of a solution of Statement C, with the translation `α_l` read on an abstract field `K₀` through an isometric embedding `ι₀` onto `K`. The two notions of norm-nonincreasing agree through `ι₀` (`Charts.isNormNonincreasingAt_iff_of_coeff`).

The rescaled map is `rescale (pullbackU l) ∘ pullbackα l`, the shape of `β` in `PushVisibleAt` (`Frames/PushVisible.lean`). Both proofs move each coefficient through `ι'` (`apply_coeff_rescale_pullbackα`) and the ring of the chart through `mem_chartRing_toValuedField_iff`.

Example: `K' = k(x, y)` with the Gauss absolute value of `|x| = e^{-1}`, `|y| = 1`, and `ι'(x) = t`, `ι'(y) = w` with `u = t w` Gauss of radius `e^{-1}` over `k(t)`. Take `K = k(t)`, `α(f) = f(t + X)`, `α'` fixing `u`, cap `1/2`, and the chart `(k[t, w]_(t); t; ; w)` of `K(u) = k(t, w)`. Read on `K'`, `pullbackU = x y`, and the rescaled map sends `x` to `x (1 + y X)` and `y` to `y / (1 + y X)`. It is carried by `k[x, y]_(x)`, and it is visible at `e = 1` through `coeff_1 / x = y`, `|y| = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open NNReal

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {K₀ : Type u} [Field K₀]
  [Algebra k K₀] {v₀ : ValuedField.AbsValue k K₀}

/-- Norm-nonincreasing read on an abstract field: let `ι₀ : K₀ → Ω` be a `k`-embedding onto `L ⊆ Ω` with `|ι₀ a| = v₀(a)`, and let `β : K₀ → K₀⟦X⟧` have the coefficients of `α : L → L⟦X⟧` through `ι₀`. Then `β` is norm-nonincreasing at `s` for `v₀` if and only if `α` is norm-nonincreasing at `s`. -/
theorem isNormNonincreasingAt_iff_of_coeff {L : IntermediateField k (HahnSeries ℝ κ)}
    (ι₀ : K₀ →ₐ[k] HahnSeries ℝ κ) (hrange₀ : ι₀.fieldRange = L)
    (hι₀ : ∀ a, absVal (ι₀ a) = v₀.val a) {α : L → PowerSeries L} {β : K₀ → PowerSeries K₀}
    (hβ : ∀ f e, ι₀ (PowerSeries.coeff e (β f)) = seriesCoeff L α e (ι₀ f)) (s : ℝ≥0) :
    ValuedField.IsNormNonincreasingAt v₀ β s ↔ IsNormNonincreasingAt L α s := by
  have hmem : ∀ a, ι₀ a ∈ L := fun a => by
    rw [← hrange₀]
    exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
  refine ⟨fun h f e => ?_, fun h a e => ?_⟩
  · obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1
      (by rw [hrange₀]; exact f.2 : (f : HahnSeries ℝ κ) ∈ ι₀.fieldRange)
    rw [← ha, ← hβ, hι₀, hι₀]
    exact h a e
  · have := h ⟨ι₀ a, hmem a⟩ e
    change absVal (seriesCoeff L α e (ι₀ a)) * s ^ e ≤ absVal (ι₀ a) at this
    rwa [← hβ, hι₀, hι₀] at this

end Singularity.Charts

namespace Singularity.Charts.Datum.Solution

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {K' : Type u} [Field K']
  [Algebra k K'] {D : Datum k κ} (S : D.Solution) (ι' : K' →ₐ[k] HahnSeries ℝ κ)
  (hrange : ι'.fieldRange = S.field)

/-- The new variable `u_b` lies in `K(u)`. -/
theorem u_mem_field (b : Fin S.d) : S.u b ∈ S.field :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

/-- `K' ≅ K(u)` through `ι'`. -/
noncomputable def fieldEquiv : K' ≃+* S.field :=
  RingEquiv.ofBijective
    (ι'.toRingHom.codRestrict S.field fun a => by
      rw [← hrange]
      exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)
    ⟨fun _ _ h => ι'.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1
        (by rw [hrange]; exact y.2 : (y : HahnSeries ℝ κ) ∈ ι'.fieldRange)
      exact ⟨a, Subtype.ext ha⟩⟩

/-- `ι'` sends the inverse image of `y ∈ K(u)` back to `y`. -/
theorem apply_fieldEquiv_symm (y : S.field) : ι' ((S.fieldEquiv ι' hrange).symm y) = y :=
  congrArg Subtype.val ((S.fieldEquiv ι' hrange).apply_symm_apply y)

/-- The translation `α'_l` of `S` read on `K'` through `ι'`. -/
noncomputable def pullbackα (l : Fin D.m) : K' →+* PowerSeries K' :=
  (PowerSeries.map (S.fieldEquiv ι' hrange).symm.toRingHom).comp
    ((S.α' l).comp (S.fieldEquiv ι' hrange).toRingHom)

/-- The new variable `u_{ℓ(l)}` that rescales `α'_l`, read on `K'`. -/
noncomputable def pullbackU (l : Fin D.m) : K' :=
  (S.fieldEquiv ι' hrange).symm ⟨S.u (S.ℓ l), S.u_mem_field _⟩

/-- The coefficients of the rescaled translation read on `K'` are those of clause (3b): `ι'` sends the coefficient `e` of `rescale (pullbackU l) (pullbackα l f)` to `u_{ℓ(l)}^e coeff_e α'_l(ι' f)`. -/
theorem apply_coeff_rescale_pullbackα (l : Fin D.m) (e : ℕ) (f : K') :
    ι' (PowerSeries.coeff e
        ((PowerSeries.rescale (S.pullbackU ι' hrange l)).comp (S.pullbackα ι' hrange l) f)) =
      S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (ι' f) := by
  have hf : ofAmbient S.field (ι' f) = S.fieldEquiv ι' hrange f :=
    (ofAmbient_of_mem (L := S.field) (x := ι' f) (S.fieldEquiv ι' hrange f).2).trans
      (Subtype.ext rfl)
  have hc : PowerSeries.coeff e (S.pullbackα ι' hrange l f) = (S.fieldEquiv ι' hrange).symm
      (PowerSeries.coeff e (S.α' l (S.fieldEquiv ι' hrange f))) := by
    change PowerSeries.coeff e (PowerSeries.map (S.fieldEquiv ι' hrange).symm.toRingHom
      (S.α' l (S.fieldEquiv ι' hrange f))) = _
    exact PowerSeries.coeff_map _ _ _
  rw [RingHom.comp_apply, PowerSeries.coeff_rescale, map_mul, map_pow, pullbackU,
    apply_fieldEquiv_symm, hc, apply_fieldEquiv_symm]
  change _ = _ * ((PowerSeries.coeff e (S.α' l (ofAmbient S.field (ι' f))) : S.field) :
    HahnSeries ℝ κ)
  rw [hf]

variable {v : ValuedField.AbsValue k K'} (hι : ∀ a, absVal (ι' a) = v.val a)
include hι

/-- Clause (3b) read on `K'`: for a solution of `C♭`, the translation `α'_l`, rescaled by its new variable and read on `K'`, is carried by the chart `S.C` read through `ι'`. -/
theorem IsFlatSolution.isPushCarried_pullbackα {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hS : S.IsFlatSolution G) (l : Fin D.m) :
    ValuedField.IsPushCarried v (S.C.toValuedField ι')
      ((PowerSeries.rescale (S.pullbackU ι' hrange l)).comp (S.pullbackα ι' hrange l)) := by
  have hC : IsRegularLocalChart ι'.fieldRange S.C := by
    rw [hrange]
    exact hS.chart.toIsRegularLocalChart
  have hR : ∀ f, _ ↔ _ := fun f =>
    mem_chartRing_toValuedField_iff hι hC.model.2.1 hC.model.2.2.2 (C := S.C) (f := f)
  refine ⟨fun f hf e => (hR _).2 ?_, fun i e => (hR _).2 ?_⟩
  · rw [apply_coeff_rescale_pullbackα]
    exact hS.integral l _ ((hR f).1 hf) e
  · rw [map_div₀, apply_coeff_rescale_pullbackα, (apply_toValuedField_coord hC).1 i]
    exact hS.integral_z l i e

/-- Clause (3c) read on `K'`: for a tight-flat solution and a marked translation `α_l` below its cap, the translation `α'_l`, rescaled by its new variable and read on `K'`, is visible at the chart `S.C` read through `ι'`. -/
theorem IsTightFlatSolution.isPushVisible_pullbackα
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {M : D.Marking}
    (hS : S.IsTightFlatSolution G M) {l : Fin D.m} (hl : l ∈ M.Λ) (hc : S.c (S.ℓ l) < D.cap l) :
    ValuedField.IsPushVisible v (S.C.toValuedField ι')
      ((PowerSeries.rescale (S.pullbackU ι' hrange l)).comp (S.pullbackα ι' hrange l)) := by
  have hC : IsRegularLocalChart ι'.fieldRange S.C := by
    rw [hrange]
    exact hS.flat.chart.toIsRegularLocalChart
  obtain ⟨e, he, ⟨f', hf', h1⟩ | ⟨i, h1⟩⟩ := hS.visible l hl hc
  · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 (localRing_le_fieldRange hC.model.2.1 hf')
    refine ⟨e, he, Or.inl ⟨f, ?_, ?_⟩⟩
    · exact (mem_chartRing_toValuedField_iff hι hC.model.2.1 hC.model.2.2.2).2 hf'
    · rw [← hι, apply_coeff_rescale_pullbackα, h1]
  · refine ⟨e, he, Or.inr ⟨i, ?_⟩⟩
    rw [← hι, map_div₀, apply_coeff_rescale_pullbackα, (apply_toValuedField_coord hC).1 i, h1]

/-- Clause (3c) read on `K'`: for a solution of Statement C and a translation `α_l` below its cap, the translation `α'_l`, rescaled by its new variable and read on `K'`, is visible at the chart `S.C` read through `ι'`. -/
theorem IsSolution.isPushVisible_pullbackα {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hS : S.IsSolution G) {l : Fin D.m} (hc : S.c (S.ℓ l) < D.cap l) :
    ValuedField.IsPushVisible v (S.C.toValuedField ι')
      ((PowerSeries.rescale (S.pullbackU ι' hrange l)).comp (S.pullbackα ι' hrange l)) := by
  have hC : IsRegularLocalChart ι'.fieldRange S.C := by
    rw [hrange]
    exact hS.chart.toIsRegularLocalChart
  obtain ⟨e, he, ⟨f', hf', h1⟩ | ⟨i, h1⟩⟩ := hS.visible l hc
  · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 (localRing_le_fieldRange hC.model.2.1 hf')
    refine ⟨e, he, Or.inl ⟨f, ?_, ?_⟩⟩
    · exact (mem_chartRing_toValuedField_iff hι hC.model.2.1 hC.model.2.2.2).2 hf'
    · rw [← hι, apply_coeff_rescale_pullbackα, h1]
  · refine ⟨e, he, Or.inr ⟨i, ?_⟩⟩
    rw [← hι, map_div₀, apply_coeff_rescale_pullbackα, (apply_toValuedField_coord hC).1 i, h1]

end Singularity.Charts.Datum.Solution

namespace Singularity.Charts.Datum.Solution

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {K₀ : Type u} [Field K₀]
  [Algebra k K₀] {v₀ : ValuedField.AbsValue k K₀} {D : Datum k κ} {S : D.Solution}

/-- Clause (3a) read on an abstract field: for a solution of Statement C, let `ι₀ : K₀ → Ω` be a `k`-embedding onto `K` with `|ι₀ a| = v₀(a)` and `β` the translation `α_l` read on `K₀` through `ι₀`. If `β` is not norm-nonincreasing at `s > 0` for `v₀`, the radius `c_{ℓ(l)}` is less than `γ s`. -/
theorem IsSolution.c_lt_of_not_isNormNonincreasingAt
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hS : S.IsSolution G)
    (ι₀ : K₀ →ₐ[k] HahnSeries ℝ κ) (hrange₀ : ι₀.fieldRange = D.field)
    (hι₀ : ∀ a, absVal (ι₀ a) = v₀.val a) {l : Fin D.m} {β : K₀ → PowerSeries K₀}
    (hβ : ∀ f e, ι₀ (PowerSeries.coeff e (β f)) = seriesCoeff D.field (D.α l) e (ι₀ f))
    {s : ℝ≥0} (hs : 0 < s) (hn : ¬ ValuedField.IsNormNonincreasingAt v₀ β s) :
    S.c (S.ℓ l) < D.γ * s :=
  hS.radius l s hs fun h => hn ((isNormNonincreasingAt_iff_of_coeff ι₀ hrange₀ hι₀ hβ s).2 h)

end Singularity.Charts.Datum.Solution
