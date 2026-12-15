/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Topology.Algebra.Valued.NormedValued
import Singularity.Flows.Proof.Large.Defs

/-!
# Norm-one retractions onto spherically complete subfields

Let `E` be an ultrametric normed field and `K'` a subfield of `E` that is spherically complete for
the restriction of the norm valuation of `E`. Then there is a `K'`-linear map `π : E → K'` that is
the identity on `K'` and satisfies `‖π x‖ ≤ ‖x‖` for every `x`. This is the Hahn-Banach theorem
for spherically complete fields, in the case of the one-dimensional target `K'`. It is one of the
four results of the power-series layer of Statement F (issue #1434).

## Main definitions

* `Singularity.NormField.IsContractive f`: the partial `K'`-linear map `f : E →ₗ.[K'] K'` satisfies
  `‖f y‖ ≤ ‖y‖` on its domain.
* `Singularity.NormField.basePMap K'`: the partial map defined on `K'`, inverse to the inclusion.

## Main results

* `Singularity.NormField.exists_isContractive_supSpanSingleton`: a contractive partial map extends
  contractively to any point outside its domain.
* `Singularity.NormField.exists_retraction_norm_le`: the retraction.

## Proof

Zorn's lemma, applied to the contractive partial maps ordered by extension and started at
`basePMap K'`, gives a maximal one: the supremum of a chain is contractive, since each point of its
domain lies in the domain of a member of the chain. The maximal map is defined everywhere. If a
point `x` were missing, the closed balls of `K'` with centre `f u` and radius `‖x - u‖`, for `u` in
the domain, would meet pairwise, because `‖f u - f u'‖ ≤ ‖u - u'‖ ≤ max ‖x - u‖ ‖x - u'‖`. A common
point `t` lets us send `x` to `t`: for `c ≠ 0`, `f z + c t = c (t - f (-c⁻¹ z))` has norm at most
`‖c‖ ‖x + c⁻¹ z‖ = ‖z + c x‖`. This is a strictly larger contractive map, a contradiction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity.NormField

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {K' : Subfield E}

/-- A partial `K'`-linear map `f` from `E` to `K'` is **contractive** when `‖f y‖ ≤ ‖y‖` for every
`y` of its domain, both norms taken in `E`. -/
def IsContractive (f : E →ₗ.[K'] K') : Prop :=
  ∀ y : f.domain, ‖((f y : K') : E)‖ ≤ ‖(y : E)‖

variable (K') in
/-- The partial map from `E` to `K'` defined on the image of `K'`, inverse to the inclusion. -/
noncomputable def basePMap : E →ₗ.[K'] K' :=
  ⟨LinearMap.range (Algebra.linearMap K' E),
    (LinearEquiv.ofInjective (Algebra.linearMap K' E) (algebraMap K' E).injective).symm.toLinearMap⟩

variable (K') in
/-- The partial map `basePMap K'` sends each point of its domain to itself. -/
theorem basePMap_apply (y : (basePMap K').domain) : ((basePMap K' y : K') : E) = y :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (Algebra.linearMap K' E)
    (algebraMap K' E).injective).apply_symm_apply y)

variable (K') in
/-- The partial map `basePMap K'` is contractive. -/
theorem isContractive_basePMap : IsContractive (basePMap K') := fun y => by
  rw [basePMap_apply]

/-- The supremum of a nonempty directed family of contractive partial maps is contractive. -/
theorem isContractive_sSup {c : Set (E →ₗ.[K'] K')} (hne : c.Nonempty)
    (hc : DirectedOn (· ≤ ·) c) (h : ∀ f ∈ c, IsContractive f) :
    IsContractive (LinearPMap.sSup c hc) := by
  intro y
  obtain ⟨f, hf, hy⟩ := (LinearPMap.mem_domain_sSup_iff hne hc).1 y.2
  calc ‖((LinearPMap.sSup c hc y : K') : E)‖ = ‖((f ⟨y, hy⟩ : K') : E)‖ := by
        rw [← LinearPMap.sSup_apply hc hf ⟨y, hy⟩]
    _ ≤ ‖((⟨y, hy⟩ : f.domain) : E)‖ := h f hf _

/-- **The extension step.** If `K'` is spherically complete, a contractive partial map `f` extends
to a contractive partial map on `f.domain ⊔ K' ∙ x`, for any `x` outside the domain of `f`. -/
theorem exists_isContractive_supSpanSingleton
    (hK : IsSphericallyComplete ((NormedField.valuation (K := E)).comap K'.subtype))
    {f : E →ₗ.[K'] K'} (hf : IsContractive f) {x : E} (hx : x ∉ f.domain) :
    ∃ t : K', IsContractive (f.supSpanSingleton x t hx) := by
  have key : ∀ u u' : f.domain,
      ‖((f u : K') : E) - (f u' : K')‖ ≤ max ‖x - (u : E)‖ ‖x - (u' : E)‖ := by
    intro u u'
    have h1 : ((f u : K') : E) - (f u' : K') = ((f (u - u') : K') : E) := by
      rw [LinearPMap.map_sub, Subfield.coe_sub]
    calc ‖((f u : K') : E) - (f u' : K')‖ = ‖((f (u - u') : K') : E)‖ := by rw [h1]
      _ ≤ ‖((u - u' : f.domain) : E)‖ := hf _
      _ = ‖((u : E) - x) + (x - (u' : E))‖ := by
        rw [sub_add_sub_cancel, Submodule.coe_sub]
      _ ≤ max ‖(u : E) - x‖ ‖x - (u' : E)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖x - (u : E)‖ ‖x - (u' : E)‖ := by rw [norm_sub_rev]
  obtain ⟨t, ht⟩ := hK (Set.range fun u : f.domain => (f u, ‖x - (u : E)‖₊)) (by
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩
    simp only [Valuation.comap_apply, Subfield.coe_subtype, NormedField.valuation_apply,
      ← NNReal.coe_le_coe, NNReal.coe_max, coe_nnnorm, Subfield.coe_sub]
    exact key u u')
  have ht' : ∀ u : f.domain, ‖(t : E) - (f u : K')‖ ≤ ‖x - (u : E)‖ := fun u => by
    have h := ht _ ⟨u, rfl⟩
    simp only [Valuation.comap_apply, Subfield.coe_subtype, NormedField.valuation_apply,
      ← NNReal.coe_le_coe, coe_nnnorm, Subfield.coe_sub] at h
    exact h
  refine ⟨t, fun y => ?_⟩
  obtain ⟨z, hz, w, hw, hy⟩ :=
    Submodule.mem_sup.1 (show (y : E) ∈ f.domain ⊔ K' ∙ x from y.2)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hyeq : y = ⟨z + c • x, Submodule.mem_sup.2
      ⟨z, hz, _, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, rfl⟩⟩ := Subtype.ext hy.symm
  have hgoal : ‖((f ⟨z, hz⟩ : K') : E) + (c : E) * t‖ ≤ ‖z + (c : E) * x‖ := by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using hf ⟨z, hz⟩
    have hc' : (c : E) ≠ 0 := by exact_mod_cast hc
    have hw' : -c⁻¹ • z ∈ f.domain := f.domain.smul_mem _ hz
    have hfw : ((f ⟨-c⁻¹ • z, hw'⟩ : K') : E) = -(c : E)⁻¹ * (f ⟨z, hz⟩ : K') := by
      rw [show (⟨-c⁻¹ • z, hw'⟩ : f.domain) = -c⁻¹ • ⟨z, hz⟩ from rfl, LinearPMap.map_smul,
        smul_eq_mul, Subfield.coe_mul, Subfield.coe_neg, Subfield.coe_inv]
    have hwz : ((⟨-c⁻¹ • z, hw'⟩ : f.domain) : E) = -(c : E)⁻¹ * z := by
      rw [Submodule.coe_mk, Subfield.smul_def, smul_eq_mul, Subfield.coe_neg, Subfield.coe_inv]
    have e1 : ((f ⟨z, hz⟩ : K') : E) + (c : E) * t =
        c * ((t : E) - -(c : E)⁻¹ * (f ⟨z, hz⟩ : K')) := by
      linear_combination (-((f ⟨z, hz⟩ : K') : E)) * mul_inv_cancel₀ hc'
    have e2 : z + (c : E) * x = c * (x - -(c : E)⁻¹ * z) := by
      linear_combination (-z) * mul_inv_cancel₀ hc'
    calc ‖((f ⟨z, hz⟩ : K') : E) + (c : E) * t‖
        = ‖(c : E)‖ * ‖(t : E) - (f ⟨-c⁻¹ • z, hw'⟩ : K')‖ := by rw [e1, norm_mul, hfw]
      _ ≤ ‖(c : E)‖ * ‖x - ((⟨-c⁻¹ • z, hw'⟩ : f.domain) : E)‖ :=
        mul_le_mul_of_nonneg_left (ht' _) (norm_nonneg _)
      _ = ‖z + (c : E) * x‖ := by rw [hwz, e2, norm_mul]
  rw [hyeq, LinearPMap.supSpanSingleton_apply_mk]; simpa [Subfield.smul_def] using hgoal

/-- **Norm-one retraction.** If the subfield `K'` of the ultrametric field `E` is spherically
complete, there is a `K'`-linear map `π : E → K'` that is the identity on `K'` and satisfies
`‖π x‖ ≤ ‖x‖` for every `x`. -/
theorem exists_retraction_norm_le (K' : Subfield E)
    (hK : IsSphericallyComplete ((NormedField.valuation (K := E)).comap K'.subtype)) :
    ∃ π : E →ₗ[K'] K', (∀ c : K', π c = c) ∧ ∀ x, ‖(π x : E)‖ ≤ ‖x‖ := by
  obtain ⟨m, hbm, hm⟩ := zorn_le_nonempty₀ {f : E →ₗ.[K'] K' | IsContractive f}
    (fun c hcS hc y hy => ⟨LinearPMap.sSup c hc.directedOn,
      isContractive_sSup ⟨y, hy⟩ hc.directedOn fun f hf => hcS hf,
      fun _ hz => LinearPMap.le_sSup hc.directedOn hz⟩)
    (basePMap K') (isContractive_basePMap K')
  have htop : m.domain = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    by_contra hx; obtain ⟨t, ht⟩ := exists_isContractive_supSpanSingleton hK hm.1 hx
    have hle : m ≤ m.supSpanSingleton x t hx := by
      refine ⟨by rw [LinearPMap.domain_supSpanSingleton]; exact le_sup_left, fun y z hyz => ?_⟩
      rw [LinearPMap.supSpanSingleton_apply_of_mem m t hx z (hyz ▸ y.2)]
      congr 1; exact Subtype.ext hyz
    have hx' : x ∈ (m.supSpanSingleton x t hx).domain := by
      rw [LinearPMap.domain_supSpanSingleton]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    exact hx ((hm.2 ht hle).1 hx')
  refine ⟨m.toFun ∘ₗ (LinearEquiv.ofTop _ htop).symm.toLinearMap, fun c => ?_, fun x => hm.1 _⟩
  apply Subtype.ext
  have h := hbm.2 (x := ⟨(c : E), LinearMap.mem_range.2 ⟨c, rfl⟩⟩)
    (y := (LinearEquiv.ofTop _ htop).symm c) rfl
  exact (congrArg (fun a : K' => (a : E)) h.symm).trans (basePMap_apply K' _)

end Singularity.NormField
