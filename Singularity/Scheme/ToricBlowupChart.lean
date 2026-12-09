/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricNormalChart
import Singularity.Scheme.ToricNormal
import Singularity.Surface.Blowup.IdealChart

/-!
# The charts of the blowup of a monomial ideal with integrally closed powers

Part of the last claim of Proposition 6.4.6(2) of Volume 10 of the handbook, on rings. Let `A` be a ring, `σ = ⟨s⟩` a rational polyhedral cone, `I = (χ^{a_1}, ..., χ^{a_q}) ⊆ A[S_σ]` a monomial ideal (`Singularity.Toric.monomialIdeal`) and `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}` (`Singularity.Toric.normalCone`). If every power `I^n` is integrally closed, then the chart `A[S_σ][I/χ^{a_j}]` of the blowup of `U_σ` along `I` (`Singularity.idealChart`) is `A[S_{τ_j}]`, compatibly with the maps from `A[S_σ]` (`Singularity.Toric.idealChartEquivMonoidAlgebra`, `Singularity.Toric.idealChartEquivMonoidAlgebra_algebraMap`).

## The proof

Both rings embed in the Laurent ring `A[M]`. The chart, a subring of `A[S_σ]_{χ^{a_j}}`, maps there by the lift of the inclusion `A[S_σ] → A[M]`, which sends `χ^{a_j}` to a unit, and the lift is injective since the inclusion is. The ring `A[S_{τ_j}]` maps there by the inclusion of exponents. The two images agree.

* The chart is generated over `A[S_σ]` by the `g/χ^{a_j}` with `g ∈ I`, and `I` is spanned over `A[S_σ]` by the `χ^{a_i}`. The image of `χ^{a_i}/χ^{a_j}` is `χ^{a_i - a_j}`, and `a_i - a_j ∈ S_{τ_j}`. Since `S_σ ⊆ S_{τ_j}`, the image of the chart lies in `A[S_{τ_j}]`.
* Conversely, for `m ∈ S_{τ_j}`, Step 2 of the proof of part 2 (`Singularity.Toric.exists_isNewtonPoint_of_mem_monoid_normalCone`) gives `n` with `χ^{m + n a_j}` integral over `I^n` (`Singularity.Toric.single_mem_integralClosurePow_of_isNewtonPoint`), hence in `I^n` by hypothesis. Then `χ^{m + n a_j}/χ^{n a_j}` lies in the chart (`Singularity.Toric.algebraMap_mul_invSelf_pow_mem_idealChart`), and its image is `χ^m`.

No normalization and no domain hypothesis is needed here: with all powers integrally closed, the chart is already `A[S_{τ_j}]`.

## What is not proved

The gluing of these charts into `Bl_I U_σ ≅ X_{Σ_I}` (Step 3 of the proof of part 2) is not in this file.
-/

open scoped Matrix

universe u

namespace Singularity

namespace Toric

variable {r q : ℕ}

section Chart

variable {R : Type*} [CommRing R]

/-- For `g ∈ I^n`, the fraction `g/f^n` lies in the chart `R[I/f]`. -/
theorem algebraMap_mul_invSelf_pow_mem_idealChart {I : Ideal R} {f : R} :
    ∀ (n : ℕ) {g : R}, g ∈ I ^ n →
      algebraMap R (Localization.Away f) g * IsLocalization.Away.invSelf f ^ n ∈ idealChart I f
  | 0, g, _ => by
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ g
  | n + 1, g, hg => by
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have e : algebraMap R (Localization.Away f) (x * y) * IsLocalization.Away.invSelf f ^ (n + 1) =
          (algebraMap R (Localization.Away f) x * IsLocalization.Away.invSelf f ^ n) *
            (algebraMap R (Localization.Away f) y * IsLocalization.Away.invSelf f) := by
        rw [map_mul, pow_succ]
        ring
      rw [e]
      exact mul_mem (algebraMap_mul_invSelf_pow_mem_idealChart n hx) (div_mem_idealChart hy)
    · rw [map_add, add_mul]
      exact add_mem hx hy

end Chart

section MonomialIdeal

variable {A : Type u} [CommRing A] {s : Finset (Fin r → ℤ)} (a : Fin q → monoid (cone s)) (j : Fin q)

/-- The exponent `a_i - a_j` lies in `S_{τ_j}`. -/
theorem sub_mem_monoid_normalCone (i : Fin q) :
    (a i : Fin r → ℤ) - a j ∈ monoid (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j) :=
  mem_dual.mpr fun u hu => by
    have h := (mem_normalCone.mp hu).2 i
    rw [toReal_sub', sub_dotProduct, sub_nonneg]
    exact h

/-- `S_σ ⊆ S_{τ_j}`, since `τ_j ⊆ σ`. -/
theorem monoid_le_monoid_normalCone :
    monoid (cone s) ≤ monoid (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j) :=
  monoid_anti (normalCone_le j)

variable (A)

/-- The map `A[S_σ] → A[S_{τ_j}]` induced by `S_σ ⊆ S_{τ_j}`. -/
noncomputable abbrev normalConeHom :
    AddMonoidAlgebra A (monoid (cone s)) →+*
      AddMonoidAlgebra A (monoid (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)) :=
  AddMonoidAlgebra.mapDomainRingHom A (AddSubmonoid.inclusion (monoid_le_monoid_normalCone a j))

theorem monoidIncl_comp_normalConeHom :
    (monoidIncl A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)).comp
      (normalConeHom A a j) = monoidIncl A (cone s) := by
  apply AddMonoidAlgebra.ringHom_ext <;> intro <;>
    simp only [RingHom.comp_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single] <;> rfl

/-- The image of `χ^{a_j}` in `A[M]` is a unit. -/
theorem isUnit_monoidIncl_single :
    IsUnit (monoidIncl A (cone s) (AddMonoidAlgebra.single (a j) (1 : A))) := by
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-(a j : Fin r → ℤ)) 1, ?_⟩
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  simp

/-- The map `A[S_σ]_{χ^{a_j}} → A[M]`, the lift of the inclusion `A[S_σ] → A[M]`. -/
noncomputable def awayLaurent :
    Localization.Away (AddMonoidAlgebra.single (a j) (1 : A)) →+* AddMonoidAlgebra A (Fin r → ℤ) :=
  IsLocalization.Away.lift _ (isUnit_monoidIncl_single A a j)

theorem awayLaurent_algebraMap (g : AddMonoidAlgebra A (monoid (cone s))) :
    awayLaurent A a j (algebraMap _ _ g) = monoidIncl A (cone s) g :=
  IsLocalization.Away.lift_eq _ _ g

theorem awayLaurent_injective : Function.Injective (awayLaurent A a j) := by
  refine (IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg (monoidIncl A (cone s)) (show x = y from by
      have := congrArg (awayLaurent A a j) h
      rw [awayLaurent_algebraMap, awayLaurent_algebraMap] at this
      exact AddMonoidAlgebra.mapDomain_injective Subtype.val_injective this)
  · rw [AddMonoidAlgebra.mapDomain_injective Subtype.val_injective h]

theorem awayLaurent_invSelf :
    awayLaurent A a j (IsLocalization.Away.invSelf (AddMonoidAlgebra.single (a j) (1 : A))) =
      AddMonoidAlgebra.single (-(a j : Fin r → ℤ)) 1 := by
  have h1 : monoidIncl A (cone s) (AddMonoidAlgebra.single (a j) (1 : A)) *
      awayLaurent A a j (IsLocalization.Away.invSelf (AddMonoidAlgebra.single (a j) (1 : A))) = 1 := by
    rw [← awayLaurent_algebraMap, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h2 : monoidIncl A (cone s) (AddMonoidAlgebra.single (a j) (1 : A)) *
      AddMonoidAlgebra.single (-(a j : Fin r → ℤ)) 1 = 1 := by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
    simp
  exact (isUnit_monoidIncl_single A a j).mul_left_cancel (h1.trans h2.symm)

/-- The chart `A[S_σ][I/χ^{a_j}]` maps to `A[M]` injectively. -/
noncomputable abbrev chartLaurent :
    idealChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A)) →+*
      AddMonoidAlgebra A (Fin r → ℤ) :=
  (awayLaurent A a j).comp (Subalgebra.val _).toRingHom

theorem chartLaurent_injective : Function.Injective (chartLaurent A a j) :=
  (awayLaurent_injective A a j).comp Subtype.val_injective

/-- If every power of `I` is integrally closed, then the images of the chart `A[S_σ][I/χ^{a_j}]` and of `A[S_{τ_j}]` in `A[M]` agree. -/
theorem range_chartLaurent (hI : ∀ n, Algebra.integralClosurePow (monomialIdeal A a) n =
    monomialIdeal A a ^ n) :
    (chartLaurent A a j).range =
      (monoidIncl A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)).range := by
  set ρ := monoidIncl A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)
  have hσ : ∀ g, monoidIncl A (cone s) g ∈ ρ.range := fun g =>
    ⟨normalConeHom A a j g, by rw [← RingHom.comp_apply, monoidIncl_comp_normalConeHom]⟩
  have hgen : ∀ g ∈ monomialIdeal A a,
      monoidIncl A (cone s) g * AddMonoidAlgebra.single (-(a j : Fin r → ℤ)) 1 ∈ ρ.range := by
    intro g hg
    refine Submodule.span_induction (fun x hx => ?_) (by rw [map_zero, zero_mul]; exact zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add, add_mul]; exact add_mem hx hy)
      (fun c x _ hx => by
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (hσ c) hx) hg
    obtain ⟨i, rfl⟩ := hx
    refine ⟨AddMonoidAlgebra.single ⟨_, sub_mem_monoid_normalCone a j i⟩ 1, ?_⟩
    simp only [ρ, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one, AddSubmonoid.coe_subtype, sub_eq_add_neg]
  apply le_antisymm
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    change awayLaurent A a j z ∈ ρ.range
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [map_mul, awayLaurent_algebraMap, awayLaurent_invSelf]
      exact hgen g hg
    | algebraMap g =>
      rw [awayLaurent_algebraMap]
      exact hσ g
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · rintro _ ⟨b, rfl⟩
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single m c =>
      obtain ⟨n, hn⟩ := exists_isNewtonPoint_of_mem_monoid_normalCone m.2
      have hy := mem_monoid_of_isNewtonPoint (fun i => nsmul_mem (a i).2 n) hn
      have hmem : AddMonoidAlgebra.single (⟨_, hy⟩ : monoid (cone s)) (1 : A) ∈
          monomialIdeal A a ^ n := by
        rw [← hI n]
        exact single_mem_integralClosurePow_of_isNewtonPoint a n hn
      have hc : algebraMap _ (Localization.Away (AddMonoidAlgebra.single (a j) (1 : A)))
          (AddMonoidAlgebra.single (0 : monoid (cone s)) c) ∈
          idealChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A)) :=
        Subalgebra.algebraMap_mem _ _
      refine ⟨⟨_, mul_mem hc (algebraMap_mul_invSelf_pow_mem_idealChart n hmem)⟩, ?_⟩
      simp only [chartLaurent, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Subalgebra.coe_val, map_mul, map_pow, awayLaurent_algebraMap, awayLaurent_invSelf, ρ,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one,
        AddSubmonoid.coe_subtype, ZeroMemClass.coe_zero, zero_add]
      congr 1
      rw [smul_neg, add_neg_cancel_right]

/-- `A[S_σ]` is isomorphic to its image in `A[M]`. -/
noncomputable abbrev monoidInclRangeEquiv (σ : PointedCone ℝ (Fin r → ℝ)) :
    AddMonoidAlgebra A (monoid σ) ≃+* (monoidIncl A σ).range :=
  RingEquiv.ofBijective (monoidIncl A σ).rangeRestrict
    ⟨fun _ _ h => AddMonoidAlgebra.mapDomain_injective Subtype.val_injective (congrArg Subtype.val h),
      (monoidIncl A σ).rangeRestrict_surjective⟩

/-- **Proposition 6.4.6(2)**, the charts: if every power of the monomial ideal `I` is integrally closed, then the chart `A[S_σ][I/χ^{a_j}]` of the blowup of `U_σ` along `I` is `A[S_{τ_j}]`. -/
noncomputable def idealChartEquivMonoidAlgebra (hI : ∀ n, Algebra.integralClosurePow
    (monomialIdeal A a) n = monomialIdeal A a ^ n) :
    idealChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A)) ≃+*
      AddMonoidAlgebra A (monoid (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)) :=
  (RingEquiv.ofBijective (chartLaurent A a j).rangeRestrict
      ⟨fun _ _ h => chartLaurent_injective A a j (congrArg Subtype.val h),
        (chartLaurent A a j).rangeRestrict_surjective⟩).trans
    ((RingEquiv.subringCongr (range_chartLaurent A a j hI)).trans
      (monoidInclRangeEquiv A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)).symm)

/-- The iso `Singularity.Toric.idealChartEquivMonoidAlgebra` commutes with the embeddings in `A[M]`. -/
theorem monoidIncl_idealChartEquivMonoidAlgebra (hI : ∀ n, Algebra.integralClosurePow
    (monomialIdeal A a) n = monomialIdeal A a ^ n)
    (z : idealChart (monomialIdeal A a) (AddMonoidAlgebra.single (a j) (1 : A))) :
    monoidIncl A (normalCone (cone s) (fun k => (a k : Fin r → ℤ)) j)
      (idealChartEquivMonoidAlgebra A a j hI z) = chartLaurent A a j z :=
  congrArg Subtype.val ((monoidInclRangeEquiv A _).apply_symm_apply
    (RingEquiv.subringCongr (range_chartLaurent A a j hI) ((chartLaurent A a j).rangeRestrict z)))

/-- The iso `Singularity.Toric.idealChartEquivMonoidAlgebra` is compatible with the maps from `A[S_σ]`: it sends the image of `g ∈ A[S_σ]` in the chart to the image of `g` under `S_σ ⊆ S_{τ_j}`. -/
theorem idealChartEquivMonoidAlgebra_algebraMap (hI : ∀ n, Algebra.integralClosurePow
    (monomialIdeal A a) n = monomialIdeal A a ^ n) (g : AddMonoidAlgebra A (monoid (cone s))) :
    idealChartEquivMonoidAlgebra A a j hI (algebraMap _ _ g) = normalConeHom A a j g := by
  apply AddMonoidAlgebra.mapDomain_injective (R := A) Subtype.val_injective
  change monoidIncl A _ _ = monoidIncl A _ _
  rw [monoidIncl_idealChartEquivMonoidAlgebra, ← RingHom.comp_apply (monoidIncl A _),
    monoidIncl_comp_normalConeHom]
  exact awayLaurent_algebraMap A a j g

end MonomialIdeal

end Toric

end Singularity
