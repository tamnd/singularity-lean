/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableBasicOpen
import Singularity.Scheme.IdealSheafColon

/-!
# Walls of two invariant ideals

For Statement P (node SG0V10110G), item PC.9, on issue #1432. Let `A` be a link frame, `O` a torus stable open set and `I₁`, `I₂` invariant ideal sheaves. The wall of `I₁` and `I₂` in `O` is the set of points of `O` at which the two ideals have the same stalk. It is a torus stable open set: at a point `y` of the wall the colon ideals `(I₁ : I₂)` and `(I₂ : I₁)` on the chart of `O` at `y` are graded and contain sections that are units at `y`, so they contain homogeneous sections `t₁` and `t₂` that are units at `y`, and the basic open set of `t₁ t₂` lies in the wall. On the frame restricted to the wall, the two ideals have the same norm at every point. The tube of the round frame is such a wall, of the ideals `T^M b` and `a` on the normalized blowup.

## Main definitions

* `LinkFrame.wallLocus`: the points of a torus stable open set at which two ideal sheaves have the same stalk.
* `LinkFrame.StableOpen.wall`: the wall as a torus stable open set.

## Main results

* `Singularity.isGradedBy_colon`: the colon of two ideals with graded images has graded image.
* `LinkFrame.exists_basicOpen_subset_wallLocus`: each point of the wall has a basic open neighbourhood of a homogeneous section inside the wall.
* `LinkFrame.StableOpen.idealNorm_wall`: the two ideals have the same norm on the wall.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Finset

universe u

namespace Singularity

section Graded

variable {R : Type*} [CommRing R] {L : Type*} [Field L] {r : ℕ}
  {W : (Fin r → ℤ) → AddSubgroup L} (hW : IsWeightFamily W) {ψ : R →+* L}
  (hψ : Function.Injective ψ)

include hW hψ in
/-- **The colon of graded ideals is graded** (item PC.9). Let `ψ : R → L` be injective with graded image, and `I`, `J` ideals with graded images. Then `(I : J)` has graded image. For `s = ∑ b_ℓ` in `(I : J)` with homogeneous parts `b_ℓ` and a homogeneous `d` of `J` of weight `μ`, the element `s d = ∑ b_ℓ d` of `I` has its parts in the distinct weights `ℓ + μ`, so each `b_ℓ d` lies in `I`, and `J` is spanned by such `d`. -/
theorem isGradedBy_colon (hR : IsGradedBy W ψ.range.toAddSubgroup) (hind : iSupIndep W)
    {I J : Ideal R} (hI : IsGradedBy W (I.toAddSubgroup.map ψ.toAddMonoidHom))
    (hJ : IsGradedBy W (J.toAddSubgroup.map ψ.toAddMonoidHom)) :
    IsGradedBy W ((I.colon (J : Set R)).toAddSubgroup.map ψ.toAddMonoidHom) := by
  classical
  have hdec : ∀ (S : AddSubgroup R), IsGradedBy W (S.map ψ.toAddMonoidHom) → ∀ s ∈ S,
      ∃ (F : Finset (Fin r → ℤ)) (b : (Fin r → ℤ) → R), (∀ ℓ, b ℓ ∈ S ∧ ψ (b ℓ) ∈ W ℓ) ∧
        s = ∑ ℓ ∈ F, b ℓ := fun S hS s hs => by
    have h : ψ s ∈ ⨆ ℓ, S.map ψ.toAddMonoidHom ⊓ W ℓ := by
      rw [← hS]
      exact ⟨s, hs, rfl⟩
    obtain ⟨F, v, hv, hsv⟩ := exists_finset_sum_of_mem_iSup h
    choose b hbS hbv using fun ℓ => (AddSubgroup.mem_inf.1 (hv ℓ)).1
    refine ⟨F, b, fun ℓ => ⟨hbS ℓ, ?_⟩, hψ ?_⟩
    · have := (AddSubgroup.mem_inf.1 (hv ℓ)).2
      rw [← hbv ℓ] at this
      exact this
    · rw [map_sum, hsv]
      exact sum_congr rfl fun ℓ _ => (hbv ℓ).symm
  have hdecR : ∀ s, ∃ (F : Finset (Fin r → ℤ)) (b : (Fin r → ℤ) → R), (∀ ℓ, ψ (b ℓ) ∈ W ℓ) ∧
      s = ∑ ℓ ∈ F, b ℓ := fun s => by
    have hs : ψ s ∈ ⨆ ℓ, ψ.range.toAddSubgroup ⊓ W ℓ := by
      rw [← hR]
      exact ⟨s, rfl⟩
    obtain ⟨F, v, hv, hsv⟩ := exists_finset_sum_of_mem_iSup hs
    choose b hb using fun ℓ => RingHom.mem_range.1 (AddSubgroup.mem_inf.1 (hv ℓ)).1
    refine ⟨F, b, fun ℓ => (hb ℓ) ▸ (AddSubgroup.mem_inf.1 (hv ℓ)).2, hψ ?_⟩
    rw [map_sum, hsv]
    exact sum_congr rfl fun ℓ _ => (hb ℓ).symm
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ I.colon (J : Set R) := hs
  obtain ⟨F, b, hb, rfl⟩ := hdecR s
  change ψ (∑ ℓ ∈ F, b ℓ) ∈ _
  rw [map_sum]
  refine sum_mem fun ℓ hℓ => AddSubgroup.mem_iSup_of_mem ℓ (AddSubgroup.mem_inf.2
    ⟨⟨b ℓ, (show b ℓ ∈ I.colon (J : Set R) from Submodule.mem_colon.2 fun h hh => ?_), rfl⟩,
      hb ℓ⟩)
  obtain ⟨G, d, hd, rfl⟩ := hdec J.toAddSubgroup hJ h hh
  rw [smul_eq_mul, mul_sum]
  refine sum_mem fun μ _ => ?_
  have hsd := Submodule.mem_colon.1 hs' (d μ) (hd μ).1
  rw [smul_eq_mul, sum_mul, ← add_sum_erase F (fun ℓ' => b ℓ' * d μ) hℓ] at hsd
  have hmem : ∀ ℓ', ψ (b ℓ' * d μ) ∈ W (ℓ' + μ) := fun ℓ' => by
    rw [map_mul]
    exact hW.mul_mem (hb ℓ') (hd μ).2
  have hv : -ψ (∑ ℓ' ∈ F.erase ℓ, b ℓ' * d μ) ∈ ⨆ (ν) (_ : ν ≠ ℓ + μ), W ν := by
    rw [map_sum]
    exact neg_mem (sum_mem fun ℓ' hℓ' => AddSubgroup.mem_iSup_of_mem _
      (AddSubgroup.mem_iSup_of_mem (fun h => ne_of_mem_erase hℓ' (add_right_cancel h))
        (hmem ℓ')))
  have huv : ψ (b ℓ * d μ) - -ψ (∑ ℓ' ∈ F.erase ℓ, b ℓ' * d μ) ∈
      I.toAddSubgroup.map ψ.toAddMonoidHom := by
    refine ⟨_, hsd, ?_⟩
    change ψ _ = _
    rw [sub_neg_eq_add, map_add]
  obtain ⟨q, hq, hqe⟩ := IsWeightFamily.mem_of_isGradedBy hind hI (hmem ℓ) hv huv
  rwa [← hψ hqe]

end Graded

/-- An ideal of sections on `V` whose image in the stalk at `y` is everything contains a section that is a unit at `y`. -/
theorem exists_mem_isUnit_germ_of_map_eq_top {X : Scheme.{u}} {V : X.Opens} {y : X} (hy : y ∈ V)
    {I : Ideal Γ(X, V)} (h : I.map (X.presheaf.germ V y hy).hom = ⊤) :
    ∃ a ∈ I, IsUnit ((X.presheaf.germ V y hy).hom a) := by
  by_contra hne
  push Not at hne
  have hle : I.map (X.presheaf.germ V y hy).hom ≤ IsLocalRing.maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.2 fun a ha => (IsLocalRing.mem_maximalIdeal _).2 (hne a ha)
  rw [h] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle)

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The wall of two ideal sheaves `I₁` and `I₂` in a torus stable open set `O`: the points of `O` at which they have the same stalk. -/
def wallLocus (O : A.StableOpen) (I₁ I₂ : A.X.IdealSheafData) : Set A.X :=
  {y | y ∈ O.U ∧ stalkIdeal I₁ y = stalkIdeal I₂ y}

variable (O : A.StableOpen) {I₁ I₂ : A.X.IdealSheafData}

/-- At a point `y` of the wall, the colon `(I₁ : I₂)` on the chart of `O` at `y` has a homogeneous section that is a unit at `y`. -/
theorem exists_homogeneous_mem_colon (h₁ : A.IsInvariant I₁) (h₂ : A.IsInvariant I₂) {y : A.X}
    (hy : y ∈ wallLocus O I₁ I₂) :
    ∃ t ∈ (I₁.ideal (O.chart y hy.1)).colon (I₂.ideal (O.chart y hy.1) : Set _),
      (∃ m, sectionsToFunctionField (O.chart y hy.1 : A.X.Opens) y (O.mem_chart y hy.1) t ∈
        A.weight m) ∧ y ∈ A.X.basicOpen t := by
  have := A.isVariety
  have : IsNoetherian A.X := Reduction.isNoetherian_of_isVariety A.toBase
  set V := O.chart y hy.1
  have hyV : y ∈ (V : A.X.Opens) := O.mem_chart y hy.1
  have htop : ((I₁.colon I₂).ideal V).map (A.X.presheaf.germ (V : A.X.Opens) y hyV).hom = ⊤ := by
    rw [← stalkIdeal_eq_map_germ _ V hyV, stalkIdeal_colon, hy.2, eq_top_iff]
    exact fun g _ => Submodule.mem_colon.2 fun h hh => by
      rw [smul_eq_mul]
      exact Ideal.mul_mem_left _ g hh
  obtain ⟨a, ha, hau⟩ := exists_mem_isUnit_germ_of_map_eq_top hyV htop
  have ha' : a ∈ (I₁.ideal V).colon (I₂.ideal V : Set _) := ha
  refine exists_homogeneous_mem_basicOpen V hyV ?_ ha' ((Scheme.mem_basicOpen _ _ _ hyV).2 hau)
  exact isGradedBy_colon A.isWeightFamily (sectionsToFunctionField_injective _ y hyV)
    (O.graded y hy.1) A.independent (O.graded_of_isInvariant I₁ h₁ y hy.1)
    (O.graded_of_isInvariant I₂ h₂ y hy.1)

/-- The stalks at `z` of two ideal sheaves are equal when a section that is a unit at `z` multiplies the sections of each on `V` into the other. -/
theorem stalkIdeal_eq_of_mem_colon (V : A.X.affineOpens) {z : A.X} (hz : z ∈ (V : A.X.Opens))
    {t₁ t₂ : Γ(A.X, V)} (ht₁ : t₁ ∈ (I₁.ideal V).colon (I₂.ideal V : Set _))
    (ht₂ : t₂ ∈ (I₂.ideal V).colon (I₁.ideal V : Set _))
    (hz₁ : z ∈ A.X.basicOpen t₁) (hz₂ : z ∈ A.X.basicOpen t₂) :
    stalkIdeal I₁ z = stalkIdeal I₂ z := by
  have key : ∀ {J₁ J₂ : A.X.IdealSheafData} {t : Γ(A.X, V)},
      t ∈ (J₁.ideal V).colon (J₂.ideal V : Set _) → z ∈ A.X.basicOpen t →
        (J₂.ideal V).map (A.X.presheaf.germ (V : A.X.Opens) z hz).hom ≤
          (J₁.ideal V).map (A.X.presheaf.germ (V : A.X.Opens) z hz).hom := fun ht hzt =>
    Ideal.map_le_iff_le_comap.2 fun b hb => Ideal.mem_comap.2 <| by
      have htb := Submodule.mem_colon.1 ht b hb
      rw [smul_eq_mul] at htb
      refine (Ideal.unit_mul_mem_iff_mem _ ((Scheme.mem_basicOpen _ _ _ hz).1 hzt)).1 ?_
      rw [← map_mul]
      exact Ideal.mem_map_of_mem _ htb
  rw [stalkIdeal_eq_map_germ _ V hz, stalkIdeal_eq_map_germ _ V hz]
  exact le_antisymm (key ht₂ hz₂) (key ht₁ hz₁)

/-- **A basic open neighbourhood inside the wall** (item PC.9). Each point `y` of the wall of two invariant ideal sheaves in `O` lies in the basic open set of a homogeneous section `t` on the chart of `O` at `y`, and this basic open set lies in the wall. The section is `t₁ t₂` for homogeneous sections `t₁` of `(I₁ : I₂)` and `t₂` of `(I₂ : I₁)` that are units at `y` (`exists_homogeneous_mem_colon`). -/
theorem exists_basicOpen_subset_wallLocus (h₁ : A.IsInvariant I₁) (h₂ : A.IsInvariant I₂)
    {y : A.X} (hy : y ∈ wallLocus O I₁ I₂) :
    ∃ t : Γ(A.X, O.chart y hy.1),
      (∃ m, sectionsToFunctionField (O.chart y hy.1 : A.X.Opens) y (O.mem_chart y hy.1) t ∈
        A.weight m) ∧ y ∈ A.X.basicOpen t ∧ (A.X.basicOpen t : Set A.X) ⊆ wallLocus O I₁ I₂ := by
  obtain ⟨t₁, ht₁, ⟨m₁, hm₁⟩, hy₁⟩ := exists_homogeneous_mem_colon O h₁ h₂ hy
  obtain ⟨t₂, ht₂, ⟨m₂, hm₂⟩, hy₂⟩ := exists_homogeneous_mem_colon O h₂ h₁
    (show y ∈ wallLocus O I₂ I₁ from ⟨hy.1, hy.2.symm⟩)
  refine ⟨t₁ * t₂, ⟨m₁ + m₂, ?_⟩, ?_, fun z hz => ?_⟩
  · rw [map_mul]
    exact A.isWeightFamily.mul_mem hm₁ hm₂
  · rw [Scheme.basicOpen_mul, TopologicalSpace.Opens.mem_inf]
    exact ⟨hy₁, hy₂⟩
  · rw [SetLike.mem_coe, Scheme.basicOpen_mul, TopologicalSpace.Opens.mem_inf] at hz
    have hzV : z ∈ (O.chart y hy.1 : A.X.Opens) := A.X.basicOpen_le t₁ hz.1
    exact ⟨O.chart_le y hy.1 hzV, stalkIdeal_eq_of_mem_colon _ hzV ht₁ ht₂ hz.1 hz.2⟩

/-- The wall of two invariant ideal sheaves is open. -/
theorem isOpen_wallLocus (h₁ : A.IsInvariant I₁) (h₂ : A.IsInvariant I₂) :
    IsOpen (wallLocus O I₁ I₂) :=
  isOpen_iff_forall_mem_open.2 fun _ hy => by
    obtain ⟨t, -, hyt, hsub⟩ := exists_basicOpen_subset_wallLocus O h₁ h₂ hy
    exact ⟨_, hsub, (A.X.basicOpen t).isOpen, hyt⟩

/-- **The wall as a torus stable open set** (item PC.9). The wall of two invariant ideal sheaves in `O`, when it is nonempty, with the basic open sets of `exists_basicOpen_subset_wallLocus` as charts. -/
noncomputable def StableOpen.wall (h₁ : A.IsInvariant I₁) (h₂ : A.IsInvariant I₂)
    (hne : (wallLocus O I₁ I₂).Nonempty) : A.StableOpen :=
  StableOpen.ofGraded ⟨wallLocus O I₁ I₂, isOpen_wallLocus O h₁ h₂⟩ hne
    (fun _ hy => A.X.affineBasicOpen (exists_basicOpen_subset_wallLocus O h₁ h₂ hy).choose)
    (fun _ hy => (exists_basicOpen_subset_wallLocus O h₁ h₂ hy).choose_spec.2.2)
    (fun _ hy => (exists_basicOpen_subset_wallLocus O h₁ h₂ hy).choose_spec.2.1)
    fun _ hy => isGradedBy_basicOpen (O.chart _ hy.1) (O.mem_chart _ hy.1) (O.graded _ hy.1)
      (exists_basicOpen_subset_wallLocus O h₁ h₂ hy).choose_spec.1.choose_spec
      (exists_basicOpen_subset_wallLocus O h₁ h₂ hy).choose_spec.2.1

section Wall

variable (h₁ : A.IsInvariant I₁) (h₂ : A.IsInvariant I₂) (hne : (wallLocus O I₁ I₂).Nonempty)

@[simp]
theorem StableOpen.coe_wall_U : ((O.wall h₁ h₂ hne).U : Set A.X) = wallLocus O I₁ I₂ :=
  rfl

/-- The wall lies in `O`. -/
theorem StableOpen.wall_le : (O.wall h₁ h₂ hne).U ≤ O.U :=
  fun _ hy => hy.1

/-- On the wall, the pullbacks of the two ideal sheaves have the same stalks. -/
theorem StableOpen.stalkIdeal_comap_wall (z : (O.wall h₁ h₂ hne).U.toScheme) :
    stalkIdeal (I₁.comap (O.wall h₁ h₂ hne).U.ι) z =
      stalkIdeal (I₂.comap (O.wall h₁ h₂ hne).U.ι) z := by
  rw [stalkIdeal_comap, stalkIdeal_comap, pullbackIdealAt, pullbackIdealAt,
    ((O.wall h₁ h₂ hne).ι_mem z).2]

/-- **The two ideals have the same norm on the wall** (item PC.9). At every point `w` of the wall, the pullbacks of `I₁` and `I₂` have the same norm. -/
theorem StableOpen.idealNorm_wall (w : BethPoint (O.wall h₁ h₂ hne).U.toScheme) :
    w.idealNorm (I₁.comap (O.wall h₁ h₂ hne).U.ι) =
      w.idealNorm (I₂.comap (O.wall h₁ h₂ hne).U.ι) := by
  rw [BethPoint.idealNorm, BethPoint.idealNorm, O.stalkIdeal_comap_wall h₁ h₂ hne]

end Wall

end LinkFrame

end Singularity
