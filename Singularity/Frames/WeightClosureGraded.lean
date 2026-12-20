/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.InvariantIntegralClosure
import Singularity.Frames.WeightClosure

/-!
# Integrally closed subrings over graded subrings are graded

Let `W` be an independent weight family of a field `L` whose sum `B` has `L` as its field of
fractions, `R ⊆ S` subrings of `L` with `R` graded by the `W_ℓ`, `S` integral over `R` and
integrally closed in `L`. This file proves that `S` is graded
(`IsWeightFamily.isGradedBy_of_isIntegral`). It is step L6b of item P8 of Statement P on issue
#1432, for the rings of sections of the charts of the normalization of a torus stable closed subset.

## Main results

* `Singularity.Algebra.isIntegral_coarseProj`: in a graded domain `A`, if `x` is integral over a
  ring `R` whose image is stable under a coarsening `ρ` of the grading, so is every coarse
  component of `x`.
* `Singularity.Algebra.isIntegral_decompose`: for a grading by `ℤ^r`, every homogeneous component
  of `x` is integral over `R`.
* `Singularity.IsWeightFamily.isGradedBy_of_isIntegral`: `S` is graded.

## The proof

The ring map `coarseLaurent` sends `a ∈ A_ℓ` to `a t^(ρ ℓ)`. It is injective, and the image `D` of
`R` is graded in the sense of `WallQuotient.IsGraded` when `R` is stable under the coarse
components. If `x` is integral over `R`, its image is integral over `D`, so each component
`x_n t^n` of the image is integral over `D` (`WallQuotient.IsGraded.isIntegral_component`). This
component is the image of the coarse component `x_n`, so `x_n` is integral over `R`. A coarsening
injective on the weights of `x` makes the coarse components the homogeneous components.

For `S`: every `s ∈ S` is integral over `R ⊆ B`, so `s ∈ B`
(`IsWeightFamily.mem_iSup_of_isIntegral`). The sum `B` is graded by `B_ℓ = B ∩ W_ℓ`, and `R` is
stable under its components. So the components of `s` are integral over `R`, hence over `S`, hence
lie in `S`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open LaurentPolynomial
open scoped Polynomial

universe u

namespace Singularity

namespace Algebra

section Coarse

variable {A : Type*} [CommRing A] [IsDomain A] {ι : Type*} [AddCommMonoid ι] [DecidableEq ι]
  (𝒜 : ι → AddSubgroup A) [GradedRing 𝒜] (ρ : ι →+ ℤ)

omit [IsDomain A] in
theorem eval_one_coarseLaurent (a : A) :
    LaurentPolynomial.eval₂ (RingHom.id (FractionRing A[X])) 1 (coarseLaurent 𝒜 ρ a) =
      algebraMap A[X] (FractionRing A[X]) (Polynomial.C a) := by
  have h := evalOne_coarseRees 𝒜 ρ (Polynomial.C a)
  rwa [coarseRees, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at h

omit [IsDomain A] in
theorem coarseLaurent_injective : Function.Injective (coarseLaurent 𝒜 ρ) := fun a b h => by
  have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id (FractionRing A[X])) 1) h
  rw [eval_one_coarseLaurent, eval_one_coarseLaurent] at h'
  exact Polynomial.C_injective (IsFractionRing.injective A[X] (FractionRing A[X]) h')

omit [IsDomain A] in
theorem C_coeff_coarseLaurent_mul_T (n : ℤ) (a : A) :
    C ((coarseLaurent 𝒜 ρ a).coeff n) * T n = coarseLaurent 𝒜 ρ (coarseProj 𝒜 ρ n a) := by
  have h := C_coeff_coarseRees_monomial_mul_T 𝒜 ρ 0 n a
  rwa [Polynomial.monomial_zero_left, Polynomial.monomial_zero_left, coarseRees,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_C] at h

/-- **Coarse components of integral elements are integral.** Let `R → A` be injective with image
stable under the coarse components along `ρ`. If `x ∈ A` is integral over `R`, so is each coarse
component of `x`. -/
theorem isIntegral_coarseProj {R : Type*} [CommRing R] [_root_.Algebra R A]
    (hinj : Function.Injective (algebraMap R A))
    (hR : ∀ a n, coarseProj 𝒜 ρ n (algebraMap R A a) ∈ (algebraMap R A).range) {x : A}
    (hx : IsIntegral R x) (n : ℤ) : IsIntegral R (coarseProj 𝒜 ρ n x) := by
  set Φ := coarseLaurent 𝒜 ρ
  let κ := Φ.comp (algebraMap R A)
  have hD : WallQuotient.IsGraded κ.range := by
    rintro _ ⟨a, rfl⟩ k
    obtain ⟨b, hb⟩ := hR a k
    refine ⟨b, ?_⟩
    change Φ (algebraMap R A b) = C ((Φ (algebraMap R A a)).coeff k) * T k
    rw [hb, C_coeff_coarseLaurent_mul_T]
  have h1 : IsIntegral κ.range (Φ x) :=
    IsIntegral.map_of_comp_eq κ.rangeRestrict Φ (RingHom.ext fun _ => rfl) hx
  have h2 := hD.isIntegral_component h1 n
  rw [C_coeff_coarseLaurent_mul_T] at h2
  let e : R ≃+* κ.range := RingEquiv.ofBijective κ.rangeRestrict
    ⟨fun a b h => hinj (coarseLaurent_injective 𝒜 ρ (congrArg Subtype.val h)),
      κ.rangeRestrict_surjective⟩
  let _ : _root_.Algebra R (FractionRing A[X])[T;T⁻¹] := κ.toAlgebra
  have h3 : IsIntegral R (Φ (coarseProj 𝒜 ρ n x)) :=
    IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id _) (RingHom.ext fun d => by
      obtain ⟨a, rfl⟩ := e.surjective d
      change κ (e.symm (e a)) = (e a : (FractionRing A[X])[T;T⁻¹])
      rw [RingEquiv.symm_apply_apply]
      rfl) h2
  let Φ' : A →ₐ[R] (FractionRing A[X])[T;T⁻¹] := { Φ with commutes' := fun _ => rfl }
  exact (isIntegral_algHom_iff Φ' (coarseLaurent_injective 𝒜 ρ)).1 h3

end Coarse

/-- **Homogeneous components of integral elements are integral.** Let `A` be a domain graded by
`ℤ^r` and `R → A` injective with image stable under the homogeneous components. If `x ∈ A` is
integral over `R`, so is each homogeneous component of `x`. -/
theorem isIntegral_decompose {A : Type*} [CommRing A] [IsDomain A] {r : ℕ}
    (𝒜 : (Fin r → ℤ) → AddSubgroup A) [GradedRing 𝒜] {R : Type*} [CommRing R]
    [_root_.Algebra R A] (hinj : Function.Injective (algebraMap R A))
    (hR : ∀ a ℓ, (DirectSum.decompose 𝒜 (algebraMap R A a) ℓ : A) ∈ (algebraMap R A).range)
    {x : A} (hx : IsIntegral R x) (ℓ : Fin r → ℤ) :
    IsIntegral R (DirectSum.decompose 𝒜 x ℓ : A) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_addMonoidHom_injOn (insert ℓ (DirectSum.decompose 𝒜 x).support)
  have key := isIntegral_coarseProj 𝒜 ρ hinj (fun a n => by
    rw [coarseProj_eq_sum]
    exact (algebraMap R A).range.sum_mem fun μ _ => by
      split_ifs
      exacts [hR a μ, (algebraMap R A).range.zero_mem]) hx (ρ ℓ)
  rw [coarseProj_eq_sum] at key
  by_cases hℓ : ℓ ∈ (DirectSum.decompose 𝒜 x).support
  · rwa [Finset.sum_eq_single ℓ (fun ℓ' h' hne => ite_eq_right fun h => hne
      (hρ (Finset.mem_insert_of_mem h') (Finset.mem_insert_self _ _) h))
      (fun h => absurd hℓ h), ite_eq_left rfl] at key
  · rw [DFinsupp.notMem_support_iff.1 hℓ, ZeroMemClass.coe_zero]
    exact isIntegral_zero

end Algebra

namespace IsWeightFamily

variable {L : Type u} [Field L] {r : ℕ} {W : (Fin r → ℤ) → AddSubgroup L}

theorem isGradedBy_range_subtype (hW : IsWeightFamily W) :
    IsGradedBy W hW.sumSubring.subtype.range.toAddSubgroup := by
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  rw [Subring.range_subtype]
  exact iSup_le fun ℓ => le_iSup_of_le ℓ (le_inf (le_iSup W ℓ) le_rfl)

/-- The grading of the sum `B` of the `W_ℓ` by `B ∩ W_ℓ`. -/
@[instance_reducible]
noncomputable def sumGradedRing (hW : IsWeightFamily W) (hind : iSupIndep W) :
    GradedRing (weightComap W hW.sumSubring.subtype) :=
  gradedRingWeightComap hW.one_mem (fun _ _ _ _ => hW.mul_mem) hind Subtype.val_injective
    hW.isGradedBy_range_subtype

/-- The components in `B` of an element of a graded subring `R ⊆ B` lie in `R`. -/
theorem decompose_mem (hW : IsWeightFamily W) [GradedRing (weightComap W hW.sumSubring.subtype)]
    {R : Subring L} (hR : IsGradedBy W R.toAddSubgroup) (b : hW.sumSubring) (hb : (b : L) ∈ R)
    (ℓ : Fin r → ℤ) :
    ((DirectSum.decompose (weightComap W hW.sumSubring.subtype) b ℓ : hW.sumSubring) : L) ∈ R := by
  let T : AddSubgroup hW.sumSubring := R.toAddSubgroup.comap
    ((AddSubmonoidClass.subtype hW.sumSubring).comp
      (GradedRing.proj (weightComap W hW.sumSubring.subtype) ℓ))
  have hb' : (b : L) ∈ ⨆ μ, R.toAddSubgroup ⊓ W μ := by rw [← hR]; exact hb
  have hle : (⨆ μ, R.toAddSubgroup ⊓ W μ) ≤ T.map (AddSubmonoidClass.subtype hW.sumSubring) := by
    refine iSup_le fun μ z hz => ?_
    have hzB : z ∈ hW.sumSubring := AddSubgroup.mem_iSup_of_mem μ (AddSubgroup.mem_inf.1 hz).2
    have hz𝒜 : (⟨z, hzB⟩ : hW.sumSubring) ∈ weightComap W hW.sumSubring.subtype μ :=
      (AddSubgroup.mem_inf.1 hz).2
    refine ⟨⟨z, hzB⟩, ?_, rfl⟩
    change ((GradedRing.proj (weightComap W hW.sumSubring.subtype) ℓ _ : hW.sumSubring) : L) ∈ R
    rw [GradedRing.proj_apply]
    by_cases hμ : μ = ℓ
    · subst hμ
      rw [DirectSum.decompose_of_mem_same _ hz𝒜]
      exact (AddSubgroup.mem_inf.1 hz).1
    · rw [DirectSum.decompose_of_mem_ne _ hz𝒜 hμ]
      exact R.zero_mem
  obtain ⟨c, hc, hcb⟩ := hle hb'
  obtain rfl : c = b := Subtype.ext hcb
  change ((GradedRing.proj (weightComap W hW.sumSubring.subtype) ℓ c : hW.sumSubring) : L) ∈ R
    at hc
  rwa [GradedRing.proj_apply] at hc

/-- **An integrally closed subring integral over a graded subring is graded.** Let `W` be an
independent weight family of `L` whose sum has `L` as its field of fractions, and `R ⊆ S` subrings
of `L` with `R` graded, `S` integral over `R` and integrally closed in `L`. Then `S` is graded. -/
theorem isGradedBy_of_isIntegral (hW : IsWeightFamily W) (hind : iSupIndep W)
    (hfrac : HasFractions W) {R S : Subring L} (hRS : R ≤ S) (hR : IsGradedBy W R.toAddSubgroup)
    (hint : ∀ s ∈ S, IsIntegral R s) (hcl : ∀ x : L, IsIntegral S x → x ∈ S) :
    IsGradedBy W S.toAddSubgroup := by
  classical
  let _ := hW.sumGradedRing hind
  set B := hW.sumSubring
  set 𝒜 := weightComap W B.subtype
  have hRB : R ≤ B := fun a ha => by
    have h : a ∈ ⨆ μ, R.toAddSubgroup ⊓ W μ := by rw [← hR]; exact ha
    exact (iSup_mono fun _ => inf_le_right : (⨆ μ, R.toAddSubgroup ⊓ W μ) ≤ ⨆ μ, W μ) h
  let _ : _root_.Algebra R B := (Subring.inclusion hRB).toAlgebra
  have hinj : Function.Injective (algebraMap R B) := Subring.inclusion_injective hRB
  refine le_antisymm (fun s hs => ?_) (iSup_le fun _ => inf_le_left)
  have hsB : s ∈ ⨆ ℓ, W ℓ := hW.mem_iSup_of_isIntegral hind hfrac
    (IsIntegral.map_of_comp_eq (Subring.inclusion hRB) (RingHom.id L) (RingHom.ext fun _ => rfl)
      (hint s hs))
  set b : B := ⟨s, hsB⟩
  let f : B →ₐ[R] L := { B.subtype with commutes' := fun _ => rfl }
  have hb : IsIntegral R b := (isIntegral_algHom_iff f Subtype.val_injective).1 (hint s hs)
  have hcomp : ∀ ℓ, ((DirectSum.decompose 𝒜 b ℓ : B) : L) ∈ S := fun ℓ => by
    have h := Algebra.isIntegral_decompose 𝒜 hinj
      (fun a μ => by
        set c := algebraMap R B a
        obtain ⟨d, hd⟩ : ∃ d : R, (d : L) = ((DirectSum.decompose 𝒜 c μ : B) : L) :=
          ⟨⟨_, hW.decompose_mem hR c a.2 μ⟩, rfl⟩
        exact ⟨d, Subtype.ext hd⟩) hb ℓ
    exact hcl _ (IsIntegral.map_of_comp_eq (Subring.inclusion hRS) B.subtype
      (RingHom.ext fun _ => rfl) h)
  have hsum : (b : L) = ∑ ℓ ∈ (DirectSum.decompose 𝒜 b).support,
      ((DirectSum.decompose 𝒜 b ℓ : B) : L) := by
    rw [← AddSubmonoidClass.coe_finsetSum, DirectSum.sum_support_decompose]
  change (b : L) ∈ _
  rw [hsum]
  exact AddSubgroup.sum_mem _ fun ℓ _ => AddSubgroup.mem_iSup_of_mem ℓ
    (AddSubgroup.mem_inf.2 ⟨hcomp ℓ, (DirectSum.decompose 𝒜 b ℓ).2⟩)

end IsWeightFamily

end Singularity
