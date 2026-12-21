/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Spectrum.Closure

/-!
# The separable locus and the limits of the algebraic closure

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. It reduces the input `Singularity.Wound.ClopenContainsSeparableLocus` to the
preconnectedness of one subset of the tensor spectrum, and it sets up the larger base field over
which that subset is an image of a spectrum.

Let `N` be a field over `C` with a valuation `w`. The separable locus is the set of points `x` of
the tensor spectrum of `N` over `C` with `x (a ⊗ 1 - 1 ⊗ a) = 0` for every `a ∈ N` separable over
`C`. It contains the diagonal point `z ↦ w (m z)`, for the multiplication map `m`. Let `U` be
clopen in the spectrum and contain a point of the locus. If the locus is preconnected, it lies in
`U`. The points of the spectrum outside `U` form a compact set
(`Singularity.Spectrum.isCompact_pairSpectrum`), disjoint from the intersection of the closed
sets `{x | x (a ⊗ 1 - 1 ⊗ a) = 0}`, so finitely many of these sets already have an intersection
disjoint from it. This gives the finite set of separable elements that the input asks for.

For the second part let `Nh` be a field over `C` with a valuation `v`. The limits for `v` of the
points of `Nh` algebraic over `C` form an intermediate field `Kc`
(`Singularity.Spectrum.limitField`). It is algebraically closed when `Nh` is, and complete when
`Nh` is. For a map `j : N → Nh` over `C`, the map `a ⊗ b ↦ j a ⊗ j b` from `N ⊗[C] N` to
`Nh ⊗[Kc] Nh` kills `a ⊗ 1 - 1 ⊗ a` for every `a` algebraic over `C`, as then `j a ∈ Kc`. So when
`v (j a) = w a`, every point of the tensor spectrum of `Nh` over `Kc` pulls back to a point of the
separable locus, and the pullback is continuous.

## Main definitions

* `Singularity.Spectrum.separableLocus`: the separable locus.
* `Singularity.Spectrum.algClosureLimit`: the limits of the algebraic closure.
* `Singularity.Spectrum.baseChangeMap`: the map `a ⊗ b ↦ j a ⊗ j b`.

## Main results

* `Singularity.Spectrum.diagonal_mem_separableLocus`: the diagonal point lies in the locus.
* `Singularity.Spectrum.exists_finset_of_isClopen_separableLocus`: a clopen set containing a
  point of a preconnected locus contains the points vanishing on a finite separable set.
* `Singularity.Spectrum.clopenContainsSeparableLocus_of_isPreconnected`: the input
  `Singularity.Wound.ClopenContainsSeparableLocus` from preconnectedness of the locus.
* `Singularity.Spectrum.isAlgClosed_algClosureLimit`,
  `Singularity.Spectrum.isSequentiallyComplete_algClosureLimit`,
  `Singularity.Spectrum.charP_algClosureLimit`, `Singularity.Spectrum.exists_ne_algClosureLimit`:
  the limits of the algebraic closure keep the hypotheses on the base field.
* `Singularity.Spectrum.comp_baseChangeMap_mem`: pullbacks of points over `Kc` lie in the locus.
* `Singularity.Spectrum.continuous_comp_baseChangeMap`: the pullback is continuous.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity.Spectrum

section Locus

variable (C N : Type u) [Field C] [Field N] [Algebra C N] (w : Valuation N ℝ≥0)

/-- **The separable locus.** The points `x` of the tensor spectrum of `N` over `C` with
`x (a ⊗ 1 - 1 ⊗ a) = 0` for every `a ∈ N` separable over `C`. -/
def separableLocus : Set (N ⊗[C] N → ℝ≥0) :=
  {x | x ∈ pairSpectrum C N N w w ∧ ∀ a : N, IsSeparable C a → x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0}

/-- The diagonal point `z ↦ w (m z)`, for the multiplication map `m`, lies in the separable
locus. -/
theorem diagonal_mem_separableLocus :
    (fun z => w (Algebra.TensorProduct.lmul' C z)) ∈ separableLocus C N w := by
  refine ⟨comp_mem_pairSpectrum w (Algebra.TensorProduct.lmul' C).toRingHom fun a b => ?_,
    fun a _ => ?_⟩
  · simp [Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
  · simp [Algebra.TensorProduct.lmul'_apply_tmul]

variable {C N w}

/-- **Clopen sets and the separable locus.** If the separable locus is preconnected, a set `U`
clopen in the tensor spectrum that contains a point of the locus contains every point of the
spectrum vanishing at `a ⊗ 1 - 1 ⊗ a` for the members `a` of some finite set of separable
elements. -/
theorem exists_finset_of_isClopen_separableLocus {U : Set (N ⊗[C] N → ℝ≥0)}
    (hU : IsClopen ((↑) ⁻¹' U : Set (pairSpectrum C N N w w)))
    (hpc : IsPreconnected (separableLocus C N w)) {x₀ : N ⊗[C] N → ℝ≥0}
    (hx₀ : x₀ ∈ separableLocus C N w) (hx₀U : x₀ ∈ U) :
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ pairSpectrum C N N w w, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U := by
  have hL : IsPreconnected ((↑) ⁻¹' separableLocus C N w : Set (pairSpectrum C N N w w)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 fun x hx => hx.1]
    exact hpc
  have hsub : ∀ x : pairSpectrum C N N w w, (x : N ⊗[C] N → ℝ≥0) ∈ separableLocus C N w →
      (x : N ⊗[C] N → ℝ≥0) ∈ U :=
    fun x hx => hL.subset_isClopen hU ⟨⟨x₀, hx₀.1⟩, hx₀, hx₀U⟩ hx
  have : CompactSpace (pairSpectrum C N N w w) :=
    isCompact_iff_compactSpace.1 (isCompact_pairSpectrum C N N w w)
  let t : {a : N // IsSeparable C a} → Set (pairSpectrum C N N w w) :=
    fun a => {x | (x : N ⊗[C] N → ℝ≥0) (a.1 ⊗ₜ 1 - 1 ⊗ₜ a.1) = 0}
  have htc : ∀ a, IsClosed (t a) := fun a =>
    isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const
  have hdisj : Disjoint ((↑) ⁻¹' U : Set (pairSpectrum C N N w w))ᶜ (⋂ a, t a) :=
    Set.disjoint_left.2 fun x hxU hx =>
      hxU (hsub x ⟨x.2, fun a ha => Set.mem_iInter.1 hx ⟨a, ha⟩⟩)
  obtain ⟨u, hu⟩ :=
    hU.isOpen.isClosed_compl.isCompact.elim_finite_subfamily_closed t htc hdisj
  refine ⟨u.map (Function.Embedding.subtype _), fun a ha => ?_, fun x hx hs => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2
  · by_contra hxU
    have hx' : (⟨x, hx⟩ : pairSpectrum C N N w w) ∈ ((↑) ⁻¹' U : Set (pairSpectrum C N N w w))ᶜ :=
      hxU
    exact Set.disjoint_left.1 hu hx'
      (Set.mem_iInter₂.2 fun a ha => hs a.1 (Finset.mem_map_of_mem _ ha))

/-- **The input on clopen sets from preconnectedness.** If the separable locus of `N` over its
subfield `C` is preconnected, then `Singularity.Wound.ClopenContainsSeparableLocus w C` holds. -/
theorem clopenContainsSeparableLocus_of_isPreconnected {N : Type u} [Field N]
    {w : Valuation N ℝ≥0} {C : Subfield N} (h : IsPreconnected (separableLocus C N w)) :
    Wound.ClopenContainsSeparableLocus w C := fun _ hU hdiag =>
  exists_finset_of_isClopen_separableLocus hU h (diagonal_mem_separableLocus C N w) hdiag

end Locus

section Closure

variable (C : Type u) {Nh : Type u} [Field C] [Field Nh] [Algebra C Nh] (v : Valuation Nh ℝ≥0)

/-- **The limits of the algebraic closure.** The limits for `v` of the points of `Nh` algebraic
over `C`, as an intermediate field. -/
def algClosureLimit : IntermediateField C Nh :=
  limitField v (algebraicClosure C Nh)

variable {C v}

/-- The limits of the algebraic closure in an algebraically closed field are algebraically
closed. -/
instance isAlgClosed_algClosureLimit [IsAlgClosed Nh] : IsAlgClosed (algClosureLimit C v) :=
  have : IsAlgClosed (algebraicClosure C Nh) := IsAlgClosure.isAlgClosed C
  isAlgClosed_limitField (w := v) _

/-- The limits of the algebraic closure form a complete field when `Nh` is complete. -/
theorem isSequentiallyComplete_algClosureLimit (hv : IsSequentiallyComplete v) :
    IsSequentiallyComplete (v.comap (algebraMap (algClosureLimit C v) Nh)) :=
  isSequentiallyComplete_limitField hv _

/-- The limits of the algebraic closure have the characteristic of `C`. -/
theorem charP_algClosureLimit (p : ℕ) [CharP C p] : CharP (algClosureLimit C v) p :=
  charP_of_injective_algebraMap (algebraMap C (algClosureLimit C v)).injective p

end Closure

section BaseChange

variable {C N Nh : Type u} [Field C] [Field N] [Field Nh] [Algebra C N] [Algebra C Nh]
  {w : Valuation N ℝ≥0} (v : Valuation Nh ℝ≥0) (j : N →ₐ[C] Nh)

/-- **The base change map.** The ring map `a ⊗ b ↦ j a ⊗ j b` from `N ⊗[C] N` to
`Nh ⊗[Kc] Nh`, for `Kc` the limits of the algebraic closure of `C` in `Nh`. -/
def baseChangeMap : N ⊗[C] N →+* Nh ⊗[algClosureLimit C v] Nh :=
  (Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft (S := C)).comp j)
    ((Algebra.TensorProduct.includeRight.restrictScalars C).comp j)
    fun _ _ => Commute.all _ _).toRingHom

theorem baseChangeMap_tmul (a b : N) : baseChangeMap v j (a ⊗ₜ b) = j a ⊗ₜ j b := by
  simp [baseChangeMap]

/-- The base change map kills `a ⊗ 1 - 1 ⊗ a` for `a` algebraic over `C`. -/
theorem baseChangeMap_tmul_sub_of_isAlgebraic {a : N} (ha : IsAlgebraic C a) :
    baseChangeMap v j (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0 := by
  have hm : j a ∈ algClosureLimit C v :=
    le_limitField (w := v) _ (mem_algebraicClosure_iff.2 (ha.algHom j))
  rw [map_sub, baseChangeMap_tmul, baseChangeMap_tmul, map_one, sub_eq_zero]
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul (⟨j a, hm⟩ : algClosureLimit C v)

variable {v j}

/-- A value of `C` different from `0` and `1` for `w` gives one for `v` on the limits of the
algebraic closure, when `j` keeps the values. -/
theorem exists_ne_algClosureLimit (hj : ∀ a, v (j a) = w a)
    (hnt : ∃ c : C, w (algebraMap C N c) ≠ 0 ∧ w (algebraMap C N c) ≠ 1) :
    ∃ c : algClosureLimit C v, v (algebraMap _ Nh c) ≠ 0 ∧ v (algebraMap _ Nh c) ≠ 1 := by
  obtain ⟨c, h0, h1⟩ := hnt
  have hc : algebraMap (algClosureLimit C v) Nh (algebraMap C _ c) = j (algebraMap C N c) := by
    rw [← IsScalarTower.algebraMap_apply, j.commutes]
  exact ⟨algebraMap C _ c, by rwa [hc, hj], by rwa [hc, hj]⟩

/-- **Pullbacks lie in the separable locus.** If `j` keeps the values, then for a point `y` of
the tensor spectrum of `Nh` over the limits of the algebraic closure, `z ↦ y (j z)` lies in the
separable locus of `N` over `C`. -/
theorem comp_baseChangeMap_mem (hj : ∀ a, v (j a) = w a)
    {y : Nh ⊗[algClosureLimit C v] Nh → ℝ≥0}
    (hy : y ∈ pairSpectrum (algClosureLimit C v) Nh Nh v v) :
    (fun z => y (baseChangeMap v j z)) ∈ separableLocus C N w := by
  refine ⟨comp_mem_pairSpectrum (toValuation hy) (baseChangeMap v j) fun a b => ?_,
    fun a ha => ?_⟩
  · rw [baseChangeMap_tmul, toValuation_apply, hy.2.2, hj, hj]
  · show y (baseChangeMap v j (a ⊗ₜ 1 - 1 ⊗ₜ a)) = 0
    rw [baseChangeMap_tmul_sub_of_isAlgebraic v j ha.isIntegral.isAlgebraic]
    exact map_zero_of_mem hy

variable (v j)

/-- The pullback `y ↦ (z ↦ y (j z))` is continuous for the topologies of pointwise
convergence. -/
theorem continuous_comp_baseChangeMap :
    Continuous fun (y : Nh ⊗[algClosureLimit C v] Nh → ℝ≥0) (z : N ⊗[C] N) =>
      y (baseChangeMap v j z) :=
  continuous_pi fun _ => continuous_apply _

end BaseChange

end Singularity.Spectrum
