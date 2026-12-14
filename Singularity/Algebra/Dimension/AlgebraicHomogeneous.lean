/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.LinIndepCoeffs

/-!
# The automorphism group of an algebraically closed field acts homogeneously

The last file of the field theory track of the dimension theory of connected subgroups (issue #1435). Let `κ` be an algebraically closed field over a field `κ₀`, of infinite transcendence degree. The group `κ ≃ₐ[κ₀] κ` acts homogeneously on the algebraic matroid of `κ / κ₀` (`Singularity.Dimension.isHomogeneousAction_algebraicMatroid`): it keeps rank and closure, and it satisfies the three axioms of `Singularity.Dimension.IsHomogeneousAction`.

* Free (`exists_algEquiv_indepOver`): over the closure field of `A`, a basis of `C` can be sent into a transcendence basis outside a basis of `B` (`exists_algEquiv_eRk_image_union_eq_add`).
* Stationary (`exists_algEquiv_eqOn_of_indepOver`): over the closure field of a flat `A`, two copies of `C` with rank additive against `B` are related by an automorphism fixing `B`, through the injectivity of the product map out of the tensor product (`exists_algEquiv_eqOn_of_eRk_union_eq_add`).
* Canonical (`indepOver_inter_of_isFinFlat`): the monomials in a basis of `C` over the closure field of `A ∩ B` have no relations over the closure fields of `A` and `B`, so none over the closure field of `D` (`LinIndepCoeffs.of_inter`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Algebra Matroid Pointwise
open scoped Cardinal TensorProduct

/-- A ring with an injective algebra map into a field, whose image has finite rank in the algebraic matroid, has finite transcendence degree. -/
theorem trdeg_lt_aleph0_of_isRkFinite {K κ R : Type*} [Field K] [Field κ] [Algebra K κ] [CommRing R]
    [Algebra K R] (φ : R →ₐ[K] κ) (hφ : Function.Injective φ)
    (h : (AlgebraicIndependent.matroid K κ).IsRkFinite (range φ)) : trdeg K R < ℵ₀ := by
  have : IsDomain R := hφ.isDomain φ.toRingHom
  rw [← AlgebraicIndependent.matroid_cRank_eq, ← Matroid.rankFinite_iff_cRank_lt_aleph0]
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K R).exists_isBase
  have h1 := indep_image_algebraicMatroid φ hφ hI.indep
  have h2 : (φ '' I).Finite := h.finite_of_indep_subset h1 (image_subset_range _ _)
  exact hI.rankFinite_of_finite (h2.of_finite_image hφ.injOn)

universe v

section General

variable {K κ : Type v} [Field K] [Field κ] [Algebra K κ]

local notation "𝕂" => AlgebraicIndependent.matroid K κ

/-- **Free, over a field.** If `κ` is algebraically closed of infinite rank over `K`, an automorphism over `K` moves a set `C` of finite rank so that its rank adds up with that of a set `B` of finite rank. -/
theorem exists_algEquiv_eRk_image_union_eq_add [IsAlgClosed κ] (hinf : ¬ (𝕂).IsRkFinite univ)
    {B C : Set κ} (hB : (𝕂).IsRkFinite B) (hC : (𝕂).IsRkFinite C) :
    ∃ τ : κ ≃ₐ[K] κ, (𝕂).eRk (τ '' C ∪ B) = (𝕂).eRk (τ '' C) + (𝕂).eRk B := by
  obtain ⟨u, hu⟩ := (𝕂).exists_isBasis B
  obtain ⟨w, hw⟩ := (𝕂).exists_isBasis C
  have fu := hB.finite_of_isBasis hu
  have fw := hC.finite_of_isBasis hw
  obtain ⟨β, hβ, huβ⟩ := hu.indep.subset_isBasis_of_subset (subset_univ u)
  have hβi : (β \ u).Infinite :=
    (show β.Infinite from fun h => hinf (hβ.isRkFinite_of_finite h)).sdiff fu
  -- Send `w` injectively into `β \ u`.
  have : Countable w := fw.countable.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat w
  let e : w → κ := fun x => (hβi.natEmbedding _ (g x) : κ)
  have he : Function.Injective e := fun x y hxy =>
    hg ((hβi.natEmbedding _).injective (Subtype.ext hxy))
  have heβ : range e ⊆ β \ u := by
    rintro _ ⟨x, rfl⟩
    exact (hβi.natEmbedding _ (g x)).2
  have hind : (𝕂).Indep (range e ∪ u) :=
    hβ.indep.subset (union_subset (heβ.trans fun _ hx => hx.1) huβ)
  have hfi : AlgebraicIndependent K e := (algebraicIndependent_subtype_range he).1
    (AlgebraicIndependent.matroid_indep_iff.1 (hind.subset subset_union_left))
  have hwi : AlgebraicIndependent K ((↑) : w → κ) :=
    AlgebraicIndependent.matroid_indep_iff.1 hw.indep
  have hR : trdeg K (MvPolynomial w K) < ℵ₀ := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_lt_aleph0]
    exact Cardinal.lt_aleph0_iff_set_finite.2 fw
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective hR
    (MvPolynomial.aeval ((↑) : w → κ)) (MvPolynomial.aeval e) hwi hfi
  have himg : τ '' w = range e := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simpa using (hτ (MvPolynomial.X ⟨x, hx⟩)).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, by simpa using hτ (MvPolynomial.X x)⟩
  refine ⟨τ, eRk_union_eq_add_of_closure_eq_closure (B := range e) (C := u) ?_
    hu.closure_eq_closure.symm ?_⟩
  · rw [← himg, closure_image_algEquiv, closure_image_algEquiv, hw.closure_eq_closure]
  · rw [hind.eRk_eq_encard, (hind.subset subset_union_left).eRk_eq_encard,
      (hind.subset subset_union_right).eRk_eq_encard,
      encard_union_eq (disjoint_of_subset_left heβ disjoint_sdiff_left)]

/-- **Stationary, over a field.** Over an algebraically closed `K`, if the rank of `B` adds up with that of `C` and with that of `σ(C)`, an automorphism over `K` fixes `B` and agrees with `σ` on `C`. -/
theorem exists_algEquiv_eqOn_of_eRk_union_eq_add [IsAlgClosed K] [IsAlgClosed κ]
    (σ : κ ≃ₐ[K] κ) {B C : Set κ} (hB : (𝕂).IsRkFinite B) (hC : (𝕂).IsRkFinite C)
    (h₁ : (𝕂).eRk (B ∪ C) = (𝕂).eRk B + (𝕂).eRk C)
    (h₂ : (𝕂).eRk (B ∪ σ '' C) = (𝕂).eRk B + (𝕂).eRk (σ '' C)) :
    ∃ τ : κ ≃ₐ[K] κ, (∀ x ∈ B, τ x = x) ∧ ∀ x ∈ C, τ x = σ x := by
  set P := Algebra.adjoin K B
  set Q := Algebra.adjoin K C
  have fin : ∀ s : Set κ, (𝕂).IsRkFinite s → (𝕂).IsRkFinite (adjoin K s : Set κ) := fun s hs =>
    hs.closure.subset (adjoin_subset_closure_algebraicMatroid s)
  have eσ : ∀ s : Set κ, (𝕂).eRk (σ '' s) = (𝕂).eRk s := fun s =>
    eRk_image_of_injective (σ : κ →ₐ[K] κ) σ.injective s
  have hσQ : (𝕂).IsRkFinite (σ '' (Q : Set κ)) := by
    rw [← eRk_lt_top_iff, eσ, eRk_lt_top_iff]
    exact fin C hC
  have r1 : range P.val = (P : Set κ) := Subtype.range_coe
  have r2 : range Q.val = (Q : Set κ) := Subtype.range_coe
  have r3 : range ((σ : κ →ₐ[K] κ).comp Q.val) = σ '' (Q : Set κ) := by
    rw [AlgHom.coe_comp, range_comp, r2]
    rfl
  have cP : (𝕂).closure (P : Set κ) = (𝕂).closure B := closure_adjoin_algebraicMatroid B
  have cQ : (𝕂).closure (σ '' (Q : Set κ)) = (𝕂).closure (σ '' C) := by
    rw [closure_image_algEquiv, closure_image_algEquiv, closure_adjoin_algebraicMatroid]
  have e1 : (𝕂).eRk (range P.val ∪ range Q.val) =
      (𝕂).eRk (range P.val) + (𝕂).eRk (range Q.val) := by
    rw [r1, r2]
    exact eRk_union_eq_add_of_closure_eq_closure cP (closure_adjoin_algebraicMatroid C) h₁
  have e2 : (𝕂).eRk (range P.val ∪ range ((σ : κ →ₐ[K] κ).comp Q.val)) =
      (𝕂).eRk (range P.val) + (𝕂).eRk (range ((σ : κ →ₐ[K] κ).comp Q.val)) := by
    rw [r1, r3]
    exact eRk_union_eq_add_of_closure_eq_closure cP cQ h₂
  have fP : (𝕂).IsRkFinite (range P.val) := by
    rw [r1]
    exact fin B hB
  have i1 := productMap_injective_of_eRk_union_eq_add P.val Q.val Subtype.val_injective
    Subtype.val_injective fP (by rw [r2]; exact fin C hC) e1
  have i2 := productMap_injective_of_eRk_union_eq_add P.val ((σ : κ →ₐ[K] κ).comp Q.val)
    Subtype.val_injective (σ.injective.comp Subtype.val_injective) fP (by rw [r3]; exact hσQ) e2
  have hR : trdeg K (P ⊗[K] Q) < ℵ₀ := by
    refine trdeg_lt_aleph0_of_isRkFinite _ i1 ((fin _ (hB.union hC)).subset ?_)
    rintro _ ⟨r, rfl⟩
    have : Algebra.TensorProduct.productMap P.val Q.val r ∈
        (Algebra.TensorProduct.productMap P.val Q.val).range := ⟨r, rfl⟩
    rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val, Subalgebra.range_val] at this
    exact sup_le (adjoin_mono subset_union_left) (adjoin_mono subset_union_right) this
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective hR _ _ i1 i2
  refine ⟨τ, fun x hx => ?_, fun x hx => ?_⟩
  · simpa [Algebra.TensorProduct.productMap_apply_tmul] using
      hτ ((⟨x, subset_adjoin hx⟩ : P) ⊗ₜ (1 : Q))
  · simpa [Algebra.TensorProduct.productMap_apply_tmul] using
      hτ ((1 : P) ⊗ₜ (⟨x, subset_adjoin hx⟩ : Q))

end General

variable {κ₀ : Type*} {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]

local notation "𝔸" => AlgebraicIndependent.matroid κ₀ κ

theorem smul_set_algEquiv (σ : κ ≃ₐ[κ₀] κ) (S : Set κ) : σ • S = σ '' S := rfl

/-- An automorphism over the closure field of `A` fixes `A`. -/
theorem restrictScalars_mem_fixingSubgroup (A : Set κ) (τ : κ ≃ₐ[closureField κ₀ A] κ) :
    τ.restrictScalars κ₀ ∈ fixingSubgroup (κ ≃ₐ[κ₀] κ) A := by
  refine (mem_fixingSubgroup_iff _).2 fun y hy => ?_
  have hy' : y ∈ closureField κ₀ A := by
    rw [← SetLike.mem_coe, coe_closureField]
    exact (𝔸).subset_closure A (subset_univ _) hy
  exact τ.commutes ⟨y, hy'⟩

/-- **Free.** If `κ` is algebraically closed of infinite rank over `κ₀`, a set of finite rank can be moved over `A` to be independent of `B` over `A`. -/
theorem exists_algEquiv_indepOver [IsAlgClosed κ] (hinf : ¬ (𝔸).IsRkFinite univ) {A B C : Set κ}
    (hA : (𝔸).IsRkFinite A) (hB : (𝔸).IsRkFinite B) (hC : (𝔸).IsRkFinite C) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[κ₀] κ) A, IndepOver 𝔸 (σ • C) A B := by
  have fin : ∀ s : Set κ, _ ↔ (𝔸).IsRkFinite (A ∪ s) := fun s => isRkFinite_closureField_iff hA
  obtain ⟨τ, hτ⟩ := exists_algEquiv_eRk_image_union_eq_add (K := closureField κ₀ A)
    (by rwa [fin univ, union_univ]) ((fin B).2 (hA.union hB)) ((fin C).2 (hA.union hC))
  exact ⟨τ.restrictScalars κ₀, restrictScalars_mem_fixingSubgroup A τ,
    (indepOver_iff_eRk_union_eq_add hA).2 hτ⟩

/-- **Stationary.** Over a flat `A` of finite rank, two copies of `C` that are both independent of `B` over `A` are moved into each other by an automorphism fixing `A ∪ B`. -/
theorem exists_algEquiv_eqOn_of_indepOver [IsAlgClosed κ] {A B C : Set κ} (hA : IsFinFlat 𝔸 A)
    (hB : (𝔸).IsRkFinite B) (hC : (𝔸).IsRkFinite C) (σ : κ ≃ₐ[κ₀] κ)
    (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[κ₀] κ) A) (h₁ : IndepOver 𝔸 C A B)
    (h₂ : IndepOver 𝔸 (σ • C) A B) :
    ∃ τ ∈ fixingSubgroup (κ ≃ₐ[κ₀] κ) (A ∪ B), ∀ x ∈ C, τ x = σ x := by
  let σ' : κ ≃ₐ[closureField κ₀ A] κ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun f => by
    have h : (f : κ) ∈ (𝔸).closure A := by
      rw [← coe_closureField]
      exact f.2
    rw [hA.1.closure] at h
    exact (mem_fixingSubgroup_iff _).1 hσ _ h
  have fin : ∀ s : Set κ, _ ↔ (𝔸).IsRkFinite (A ∪ s) := fun s =>
    isRkFinite_closureField_iff hA.2
  rw [indepOver_iff_eRk_union_eq_add hA.2, union_comm, add_comm] at h₁ h₂
  obtain ⟨τ, hτB, hτC⟩ := exists_algEquiv_eqOn_of_eRk_union_eq_add σ' ((fin B).2 (hA.2.union hB))
    ((fin C).2 (hA.2.union hC)) h₁ h₂
  refine ⟨τ.restrictScalars κ₀, (mem_fixingSubgroup_iff _).2 fun y hy => ?_, hτC⟩
  rcases hy with hy | hy
  · exact (mem_fixingSubgroup_iff _).1 (restrictScalars_mem_fixingSubgroup A τ) y hy
  · exact hτB y hy

/-- The monomials in a set `w ⊆ C`, as a family indexed by exponents. -/
private abbrev monomials (w : Set κ) : (w →₀ ℕ) → κ := fun s => s.prod fun i n => (i : κ) ^ n

/-- If `C` is independent of `D ⊇ A` over `A`, the monomials in `w ⊆ C` without relations over the closure of `A` have none over the closure of `D`. -/
private theorem linIndepCoeffs_closure_of_indepOver [IsAlgClosed κ] {A C D w : Set κ}
    (hA : (𝔸).IsRkFinite A) (hD : (𝔸).IsRkFinite D) (hC : (𝔸).IsRkFinite C) (hwC : w ⊆ C)
    (h : IndepOver 𝔸 C A D) (J : Set (w →₀ ℕ))
    (hJ : LinIndepCoeffs ((𝔸).closure A) (monomials w) J) :
    LinIndepCoeffs ((𝔸).closure D) (monomials w) J := by
  have fin : ∀ s : Set κ, _ ↔ (𝔸).IsRkFinite (A ∪ s) := fun s => isRkFinite_closureField_iff hA
  rw [indepOver_iff_eRk_union_eq_add hA, union_comm, add_comm] at h
  have h' := eRk_union_eq_add_of_closure_eq_closure (B' := (𝔸).closure D) (C' := C)
    (by rw [closure_closureField, closure_closureField, closure_union_closure_right_eq]) rfl h
  refine LinIndepCoeffs.of_eRk_union_eq_add (K := closureField κ₀ A) ((fin C).2 (hA.union hC))
    ((fin _).2 (hA.union hD.closure)) h' (fun s => ?_) (by rwa [range_algebraMap_closureField])
  show (∏ i ∈ s.support, (i : κ) ^ s i) ∈ _
  exact prod_mem fun i _ => pow_mem (subset_adjoin (hwC i.2)) _

/-- **Canonical.** Independence over two flats of finite rank inside `D` gives independence over their intersection. -/
theorem indepOver_inter_of_isFinFlat [IsAlgClosed κ] {A B C D : Set κ} (hA : IsFinFlat 𝔸 A)
    (hB : IsFinFlat 𝔸 B) (hAD : A ⊆ D) (hBD : B ⊆ D) (hD : (𝔸).IsRkFinite D)
    (hC : (𝔸).IsRkFinite C) (iA : IndepOver 𝔸 C A D) (iB : IndepOver 𝔸 C B D) :
    IndepOver 𝔸 C (A ∩ B) D := by
  have hX : (𝔸).IsRkFinite (A ∩ B) := hA.2.subset inter_subset_left
  have hXD : A ∩ B ⊆ D := inter_subset_left.trans hAD
  obtain ⟨w, hw⟩ := (AlgebraicIndependent.matroid (closureField κ₀ (A ∩ B)) κ).exists_isBasis C
  have cs : ∀ Y : Set κ, ((closureField κ₀ Y).toSubfield : Set κ) = (𝔸).closure Y :=
    fun Y => coe_closureField Y
  have le : ∀ {Y Z : Set κ}, Y ⊆ Z → (closureField κ₀ Y).toSubfield ≤ (closureField κ₀ Z).toSubfield :=
    fun hYZ x hx => by
      rw [← SetLike.mem_coe, cs] at hx ⊢
      exact (𝔸).closure_subset_closure hYZ hx
  -- The basis `w` stays independent over the closure field of `D`.
  have key := LinIndepCoeffs.of_inter (le hAD) (le hBD) (monomials w)
    (fun J hJ => by
      rw [cs] at hJ ⊢
      exact linIndepCoeffs_closure_of_indepOver hA.2 hD hC hw.subset iA J hJ)
    (fun J hJ => by
      rw [cs] at hJ ⊢
      exact linIndepCoeffs_closure_of_indepOver hB.2 hD hC hw.subset iB J hJ)
    (by
      rw [cs, cs, hA.1.closure, hB.1.closure]
      have := (algebraicIndependent_iff_linIndepCoeffs (K := closureField κ₀ (A ∩ B))
        ((↑) : w → κ)).1 (AlgebraicIndependent.matroid_indep_iff.1 hw.indep)
      rw [range_algebraMap_closureField] at this
      exact this.mono ((𝔸).subset_closure _ (subset_univ _)) subset_rfl)
  rw [cs, ← range_algebraMap_closureField] at key
  have hwD : (AlgebraicIndependent.matroid (closureField κ₀ D) κ).Indep w :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_iff_linIndepCoeffs _).2 key)
  have hle : (AlgebraicIndependent.matroid (closureField κ₀ (A ∩ B)) κ).eRk C ≤
      (AlgebraicIndependent.matroid (closureField κ₀ D) κ).eRk C := by
    rw [← hw.encard_eq_eRk]
    exact hwD.encard_le_eRk_of_subset hw.subset
  rw [indepOver_iff_le, union_eq_self_of_subset_left hXD, union_assoc,
    union_eq_self_of_subset_left hXD, union_comm C, union_comm C,
    eRk_union_eq_add_closureField, eRk_union_eq_add_closureField]
  calc _ = (𝔸).eRk (A ∩ B) + (𝔸).eRk D +
        (AlgebraicIndependent.matroid (closureField κ₀ (A ∩ B)) κ).eRk C := by ac_rfl
    _ ≤ (𝔸).eRk (A ∩ B) + (𝔸).eRk D +
        (AlgebraicIndependent.matroid (closureField κ₀ D) κ).eRk C := by gcongr
    _ = _ := by ac_rfl

/-- **Homogeneity.** If `κ` is algebraically closed of infinite rank over `κ₀`, the automorphisms of `κ` over `κ₀` act homogeneously on the algebraic matroid. -/
theorem isHomogeneousAction_algebraicMatroid [IsAlgClosed κ] (hinf : ¬ (𝔸).IsRkFinite univ) :
    IsHomogeneousAction (κ ≃ₐ[κ₀] κ) 𝔸 where
  ground_eq := rfl
  eRk_smul σ S := eRk_image_of_injective (σ : κ →ₐ[κ₀] κ) σ.injective S
  closure_smul σ S := closure_image_algEquiv σ S
  exists_indepOver _ _ _ hA hB hC := exists_algEquiv_indepOver hinf hA hB hC
  stationary _ _ _ σ hA hB hC hσ h₁ h₂ := by
    obtain ⟨τ, hτ, h⟩ := exists_algEquiv_eqOn_of_indepOver hA hB hC σ hσ h₁ h₂
    exact ⟨τ, hτ, h⟩
  indepOver_inter _ _ _ _ hA hB hAD hBD hD hC iA iB :=
    indepOver_inter_of_isFinFlat hA hB hAD hBD hD hC iA iB

end Singularity.Dimension
