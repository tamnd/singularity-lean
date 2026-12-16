/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.InvariantGraded

/-!
# Torus stable basic open sets

For Statement P (node SG0V10110G), item PC.9, on issue #1432. Let `A` be a link frame and `V` an affine open set of `X` whose ring of sections is graded. For a homogeneous section `t` on `V`, the basic open set `D(t)` again has graded sections: a section on `D(t)` is `a / t^n` with `a` a section on `V`, and the homogeneous parts of `a` divided by `t^n` are sections on `D(t)` and homogeneous. So `D(t)` is a torus stable open set (`StableOpen.basicOpen`), and these sets shrink a torus stable open set around a point to a smaller one.

A graded ideal `I` of the sections on `V` with a section that is a unit at a point `y` has a homogeneous section that is a unit at `y`: otherwise the germs at `y` of all homogeneous parts lie in the maximal ideal, and so does their sum.

## Main definitions

* `LinkFrame.StableOpen.top`: the whole of `X`, with the charts of `A`.
* `LinkFrame.StableOpen.basicOpen`: the basic open set of a homogeneous section on a chart of a torus stable open set.

## Main results

* `Singularity.sectionsToFunctionField_map_homOfLE`: restricting a section does not change its image in the function field.
* `LinkFrame.isGradedBy_basicOpen`: the basic open set of a homogeneous section on a graded affine open set has graded sections.
* `LinkFrame.exists_homogeneous_mem_basicOpen`: a graded ideal with a section that is a unit at `y` has a homogeneous one.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Restricting a section from `V` to an open set `D ⊆ V` does not change its image in the function field. -/
theorem sectionsToFunctionField_map_homOfLE {X : Scheme.{u}} [IsIntegral X] {V D : X.Opens}
    (h : D ≤ V) {x y : X} (hx : x ∈ V) (hy : y ∈ D) (s : Γ(X, V)) :
    sectionsToFunctionField D y hy ((X.presheaf.map (homOfLE h).op).hom s) =
      sectionsToFunctionField V x hx s := by
  rw [sectionsToFunctionField_eq_of_mem V hx (h hy)]
  change algebraMap _ _ ((X.presheaf.germ D y hy).hom _) =
    algebraMap _ _ ((X.presheaf.germ V y (h hy)).hom s)
  rw [X.presheaf.germ_res_apply]

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **Basic open sets of homogeneous sections are graded** (item PC.9). Let `V` be an affine open set whose ring of sections is graded and `t` a homogeneous section on `V`. Then the sections on `D(t)` are graded: a section is `a / t^n`, and the homogeneous parts of `a` divided by `t^n` are homogeneous sections on `D(t)`. -/
theorem isGradedBy_basicOpen (V : A.X.affineOpens) {x : A.X} (hx : x ∈ (V : A.X.Opens))
    (hV : IsGradedBy A.weight
      (sectionsToFunctionField (V : A.X.Opens) x hx).range.toAddSubgroup)
    {t : Γ(A.X, V)} {m : Fin A.rank → ℤ}
    (ht : sectionsToFunctionField (V : A.X.Opens) x hx t ∈ A.weight m)
    {y : A.X} (hy : y ∈ A.X.basicOpen t) :
    IsGradedBy A.weight (sectionsToFunctionField (A.X.basicOpen t) y hy).range.toAddSubgroup := by
  set ψ := sectionsToFunctionField (V : A.X.Opens) x hx
  set φ := sectionsToFunctionField (A.X.basicOpen t) y hy
  have := V.2.isLocalization_basicOpen t
  have hres : ∀ s, φ (algebraMap Γ(A.X, V) Γ(A.X, A.X.basicOpen t) s) = ψ s :=
    sectionsToFunctionField_map_homOfLE (A.X.basicOpen_le t) hx hy
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Γ(A.X, A.X.basicOpen t)) t
  have ht0 : ψ t ≠ 0 := by
    rw [← hres, ← hu]
    exact (u.isUnit.map φ).ne_zero
  have hR : ∀ s, ψ s ∈ ⨆ ℓ, ψ.range.toAddSubgroup ⊓ A.weight ℓ := fun s => by
    rw [← hV]
    exact ⟨s, rfl⟩
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  rintro _ ⟨c, rfl⟩
  obtain ⟨n, a, hca⟩ := IsLocalization.Away.surj t c
  have hc : φ c = ψ a * (ψ t)⁻¹ ^ n := by
    have h := congrArg φ hca
    rw [map_mul, map_pow, hres, hres] at h
    rw [← h, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n ht0), mul_one]
  rw [hc]
  refine AddSubgroup.iSup_induction _ (hR a)
    (C := fun q => q * (ψ t)⁻¹ ^ n ∈ ⨆ ℓ, φ.range.toAddSubgroup ⊓ A.weight ℓ)
    (fun ℓ q hq => ?_) (by rw [zero_mul]; exact zero_mem _)
    fun q q' hq hq' => by rw [add_mul]; exact add_mem hq hq'
  obtain ⟨⟨b, rfl⟩, hb⟩ := AddSubgroup.mem_inf.1 hq
  refine AddSubgroup.mem_iSup_of_mem _ (AddSubgroup.mem_inf.2 ⟨⟨algebraMap _ _ b * ↑u⁻¹ ^ n, ?_⟩,
    A.isWeightFamily.mul_mem hb (A.isWeightFamily.pow_mem (A.isWeightFamily.inv_mem ht) n)⟩)
  rw [map_mul, map_pow, hres, map_units_inv, hu, hres]

/-- **A homogeneous section of a graded ideal that is a unit at a point** (item PC.9). Let `V` be an affine open set and `I` an ideal of its ring of sections with graded image in the function field. If a section of `I` is a unit at `y`, so is a homogeneous section of `I`: otherwise the germs at `y` of the homogeneous parts lie in the maximal ideal, and so does their sum. -/
theorem exists_homogeneous_mem_basicOpen (V : A.X.affineOpens) {x : A.X}
    (hx : x ∈ (V : A.X.Opens)) {I : Ideal Γ(A.X, V)}
    (hI : IsGradedBy A.weight
      (I.toAddSubgroup.map (sectionsToFunctionField (V : A.X.Opens) x hx).toAddMonoidHom))
    {y : A.X} {a : Γ(A.X, V)} (ha : a ∈ I) (hy : y ∈ A.X.basicOpen a) :
    ∃ t ∈ I, (∃ m, sectionsToFunctionField (V : A.X.Opens) x hx t ∈ A.weight m) ∧
      y ∈ A.X.basicOpen t := by
  classical
  set ψ := sectionsToFunctionField (V : A.X.Opens) x hx
  have hyV : y ∈ (V : A.X.Opens) := A.X.basicOpen_le a hy
  have h : ψ a ∈ ⨆ ℓ, I.toAddSubgroup.map ψ.toAddMonoidHom ⊓ A.weight ℓ := by
    rw [← hI]
    exact ⟨a, ha, rfl⟩
  obtain ⟨F, v, hv, hav⟩ := exists_finset_sum_of_mem_iSup h
  choose b hbI hbv using fun ℓ => (AddSubgroup.mem_inf.1 (hv ℓ)).1
  have hbW : ∀ ℓ, ψ (b ℓ) ∈ A.weight ℓ := fun ℓ => by
    have := (AddSubgroup.mem_inf.1 (hv ℓ)).2
    rw [← hbv ℓ] at this
    exact this
  have hab : a = ∑ ℓ ∈ F, b ℓ := by
    refine sectionsToFunctionField_injective _ x hx ?_
    rw [map_sum, hav]
    exact Finset.sum_congr rfl fun ℓ _ => (hbv ℓ).symm
  by_contra hne
  push Not at hne
  have hmax : (A.X.presheaf.germ _ y hyV).hom (∑ ℓ ∈ F, b ℓ) ∈
      IsLocalRing.maximalIdeal (A.X.presheaf.stalk y) := by
    rw [map_sum]
    exact Ideal.sum_mem _ fun ℓ _ => (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
      hne (b ℓ) (hbI ℓ) ⟨ℓ, hbW ℓ⟩ ((Scheme.mem_basicOpen _ _ _ hyV).2 hu)
  rw [Scheme.mem_basicOpen _ _ _ hyV, hab] at hy
  exact (IsLocalRing.mem_maximalIdeal _).1 hmax hy

variable (A) in
/-- The whole of `X` as a torus stable open set, with the charts `U_x` of `A`. -/
def StableOpen.top : A.StableOpen where
  U := ⊤
  nonempty := ⟨genericPoint A.X, trivial⟩
  chart x _ := A.stableOpen x
  chart_le _ _ := le_top
  mem_chart x _ := A.mem_stableOpen x
  graded x _ := A.graded x
  graded_of_isInvariant _ hJ x _ := hJ x

@[simp]
theorem StableOpen.top_U : (StableOpen.top A).U = ⊤ :=
  rfl

/-- **The basic open set of a homogeneous section on a chart** (item PC.9). Let `W` be a torus stable open set, `x ∈ W`, and `t` a homogeneous section on the chart of `W` at `x` that is a unit at `x`. The basic open set `D(t)` is a torus stable open set containing `x`, with itself as chart at each of its points (`isGradedBy_basicOpen`). -/
noncomputable def StableOpen.basicOpen (W : A.StableOpen) {x : A.X} (hx : x ∈ W.U)
    (t : Γ(A.X, W.chart x hx))
    (ht : ∃ m, sectionsToFunctionField (W.chart x hx : A.X.Opens) x (W.mem_chart x hx) t ∈
      A.weight m)
    (hxt : x ∈ A.X.basicOpen t) : A.StableOpen :=
  StableOpen.ofGraded (A.X.basicOpen t) ⟨x, hxt⟩ (fun _ _ => A.X.affineBasicOpen t)
    (fun _ _ => le_rfl) (fun _ hy => hy) fun _ hy =>
      isGradedBy_basicOpen (W.chart x hx) (W.mem_chart x hx) (W.graded x hx) ht.choose_spec hy

section BasicOpen

variable (W : A.StableOpen) {x : A.X} (hx : x ∈ W.U) (t : Γ(A.X, W.chart x hx))
  (ht : ∃ m, sectionsToFunctionField (W.chart x hx : A.X.Opens) x (W.mem_chart x hx) t ∈
    A.weight m)
  (hxt : x ∈ A.X.basicOpen t)

@[simp]
theorem StableOpen.basicOpen_U : (W.basicOpen hx t ht hxt).U = A.X.basicOpen t :=
  rfl

@[simp]
theorem StableOpen.basicOpen_chart (y : A.X) (hy : y ∈ (W.basicOpen hx t ht hxt).U) :
    (W.basicOpen hx t ht hxt).chart y hy = A.X.affineBasicOpen t :=
  rfl

/-- The basic open set of a homogeneous section on the chart at `x` lies in `W`. -/
theorem StableOpen.basicOpen_le : (W.basicOpen hx t ht hxt).U ≤ W.U :=
  (A.X.basicOpen_le t).trans (W.chart_le x hx)

end BasicOpen

end LinkFrame

end Singularity
