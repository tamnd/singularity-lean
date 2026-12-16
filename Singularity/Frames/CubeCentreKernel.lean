/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCentreGenerators
import Singularity.Frames.CubeKernelValue
import Singularity.Frames.StableCentreKept
import Singularity.Link.ModelRatio

/-!
# Norms at the lifted Gauss points without a valuative hypothesis

This file is part of item PC.9 of Statement P on issue #1432, towards Lemma 7.10 of Volume 10 for a point `w` of the link that need not be valuative. Let `C` be a cube frame, `f : Y ⟶ X_S` the normalized blowup along a stable ideal `Ξ` and `e : K(X_S) ≅ K(Y)`. For log radii `ρ` in the box write `ζ_ρ = γ(w, ρ)` and `ζ̂_ρ` for its lift to the link of `Y`.

A germ `g` at the centre of a point `v` of `Y^beth` whose restriction to `X` has kernel point off the support of `Ξ` is `a / b` with `|b| > 0` (`BethPoint.exists_mul_stalkMap_eq_of_isNormalizedBlowup`). So `e⁻¹ g` lies in the ring of quotients of the restriction, with seminorm `|g|_v`. At `v = ζ̂_ρ` this gives the norm of a section at `ζ̂_ρ` as the seminorm of `ζ_ρ` on the ring of quotients (`BethPoint.ratSeminorm`), in place of the valuation used in `CubeCentreGenerators`. The step for sums of homogeneous elements then follows from the Gauss formula of `CubeKernelValue`.

## Main results

* `Singularity.LinkFrame.kernelPoint_notMem_support`: the kernel point of a point of the link is off the support of a stable ideal.
* `Singularity.LinkFrame.ratSeminorm_of_blowupFieldEquiv_eq`: `|e⁻¹ g| = |g|_v` on the ring of quotients of the restriction of `v`.
* `Singularity.LinkFrame.CubeFrame.sectionValue_lift_gaussExtOf_eq_ratSeminorm`: norms of sections at the lifts.
* `Singularity.LinkFrame.CubeFrame.ratSeminorm_sum_eq_one`: the step for sums of homogeneous elements.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J : A.X.IdealSheafData}

/-- The kernel point of a point of the link of `A` is off the support of a stable ideal: its support lies in that of `π`, and `|π| = e⁻¹ ≠ 0`. -/
theorem kernelPoint_notMem_support (hJ : A.IsStable J) (u : A.Link) :
    u.kernelPoint ∉ (J.support : Set A.X) := fun h => by
  have h0 : u.idealNorm A.boundary = 0 := (u.idealNorm_eq_zero_iff_kernelPoint_mem _).2 (hJ.2.1 h)
  rw [u.idealNorm_boundary] at h0
  exact (Real.exp_pos _).ne' h0

variable {Y : Scheme.{u}} {f : Y ⟶ A.X} [IsIntegral Y] (hJ : A.IsStable J)
  (hf : IsNormalizedBlowup f J) (v : BethPoint Y)
  (hξ : (v.comap f).kernelPoint ∉ (J.support : Set A.X))

include hξ

/-- If `e q` is a germ `g` at the centre of `v`, then `q = a / b` with `|b| > 0` and `|a| = |g|_v |b|`. -/
private theorem exists_ratio_of_blowupFieldEquiv_eq {q : A.X.functionField}
    (g : Y.presheaf.stalk v.centre)
    (hg : algebraMap _ Y.functionField g = blowupFieldEquiv hJ hf q) :
    ∃ a b : A.X.presheaf.stalk (f v.centre), 0 < (v.comap f).seminorm b ∧
      q * algebraMap _ _ b = algebraMap _ _ a ∧
        (v.comap f).seminorm a = v.seminorm g * (v.comap f).seminorm b := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  obtain ⟨a, b, hb, hab⟩ :=
    BethPoint.exists_mul_stalkMap_eq_of_isNormalizedBlowup A.isIntegrallyClosed hf v hξ g
  refine ⟨a, b, lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hb),
    (blowupFieldEquiv hJ hf).injective ?_, ?_⟩
  · rw [map_mul, blowupFieldEquiv_algebraMap, blowupFieldEquiv_algebraMap, ← hg, ← map_mul, hab]
  · change v.seminorm ((f.stalkMap v.centre).hom a) =
      v.seminorm g * v.seminorm ((f.stalkMap v.centre).hom b)
    rw [← hab, map_mul]

/-- If `e q` is a germ at the centre of `v`, then `q` lies in the ring of quotients of the restriction of `v` to `X`. -/
theorem mem_ratSubring_of_blowupFieldEquiv_eq {q : A.X.functionField}
    (g : Y.presheaf.stalk v.centre)
    (hg : algebraMap _ Y.functionField g = blowupFieldEquiv hJ hf q) :
    q ∈ (v.comap f).ratSubring := by
  obtain ⟨a, b, hb, hab, -⟩ := exists_ratio_of_blowupFieldEquiv_eq hJ hf v hξ g hg
  exact ⟨a, b, hb, hab⟩

/-- If `e q` is a germ `g` at the centre of `v`, then the seminorm of the restriction of `v` at `q` is `|g|_v`. -/
theorem ratSeminorm_of_blowupFieldEquiv_eq {q : A.X.functionField}
    (g : Y.presheaf.stalk v.centre) (hg : algebraMap _ Y.functionField g = blowupFieldEquiv hJ hf q)
    (hq : q ∈ (v.comap f).ratSubring) :
    (v.comap f).ratSeminorm ⟨q, hq⟩ = v.seminorm g := by
  obtain ⟨a, b, hb, hab, ha⟩ := exists_ratio_of_blowupFieldEquiv_eq hJ hf v hξ g hg
  change (v.comap f).ratValue _ = _
  rw [(v.comap f).ratValue_eq (q := ⟨q, hq⟩) hb hab, ha, mul_div_cancel_right₀ _ hb.ne']

end LinkFrame

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)
  {w : A.Link} {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X} {Ξ : C.frame.X.IdealSheafData}
  (hΞ : C.frame.IsStable Ξ) (hf : IsNormalizedBlowup f Ξ)

/-- The image of a section in `K(Y)` is the image of its germ at any point of its open set. -/
private theorem sectionsToFunctionField_eq_algebraMap_germ {V : Y.Opens} {y₀ y : Y} (hy₀ : y₀ ∈ V)
    (hy : y ∈ V) (g : Γ(Y, V)) :
    sectionsToFunctionField V y₀ hy₀ g =
      algebraMap _ Y.functionField (Y.presheaf.germ V y hy g) := by
  have : Nonempty V := ⟨⟨y₀, hy₀⟩⟩
  rw [sectionsToFunctionField_apply, ← sectionsToFunctionField_apply V y hy]
  rfl

/-- `e⁻¹ g` lies in the ring of quotients of `ζ_ρ` for a section `g` over an open set `V` that contains the centre of `ζ̂_ρ`. -/
theorem mem_ratSubring_lift_gaussExtOf {V : Y.Opens} {y₀ : Y} (hy₀ : y₀ ∈ V) (g : Γ(Y, V))
    {ρ : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (hc : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre ∈ V) :
    (blowupFieldEquiv hΞ hf).symm (sectionsToFunctionField V y₀ hy₀ g) ∈
      (C.gaussExtOf w ρ hρ).toBethPoint.ratSubring := by
  have hu : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf)
      (C.gaussExtOf w ρ hρ)).toBethPoint.comap f = (C.gaussExtOf w ρ hρ).toBethPoint :=
    congrArg LinkPoint.toBethPoint (LinkPoint.comap_lift _ _)
  rw [← hu]
  exact mem_ratSubring_of_blowupFieldEquiv_eq hΞ hf
    (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).toBethPoint
    (kernelPoint_notMem_support hΞ (LinkPoint.comap f
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ))))
    (Y.presheaf.germ V _ hc g)
    (by rw [RingEquiv.apply_symm_apply, sectionsToFunctionField_eq_algebraMap_germ hy₀ hc])

/-- The norm at `ζ̂_ρ` of a section `g` over an open set `V` that contains its centre is the seminorm of `ζ_ρ` at `e⁻¹ g`. -/
theorem sectionValue_lift_gaussExtOf_eq_ratSeminorm {V : Y.Opens} {y₀ : Y} (hy₀ : y₀ ∈ V)
    (g : Γ(Y, V)) {ρ : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (hc : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre ∈ V) :
    BethPoint.sectionValue V
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).toBethPoint g =
      (C.gaussExtOf w ρ hρ).toBethPoint.ratSeminorm
        ⟨_, C.mem_ratSubring_lift_gaussExtOf hΞ hf hy₀ g hρ hc⟩ := by
  have key : ∀ z : BethPoint C.frame.X, (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf)
      (C.gaussExtOf w ρ hρ)).toBethPoint.comap f = z →
      ∀ hz : (blowupFieldEquiv hΞ hf).symm (sectionsToFunctionField V y₀ hy₀ g) ∈ z.ratSubring,
        z.ratSeminorm ⟨_, hz⟩ = (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf)
          (C.gaussExtOf w ρ hρ)).toBethPoint.seminorm (Y.presheaf.germ V _ hc g) := by
    rintro z rfl hz
    exact ratSeminorm_of_blowupFieldEquiv_eq hΞ hf
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).toBethPoint
      (kernelPoint_notMem_support hΞ (LinkPoint.comap f
        (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ))))
      (Y.presheaf.germ V _ hc g)
      (by rw [RingEquiv.apply_symm_apply, sectionsToFunctionField_eq_algebraMap_germ hy₀ hc]) hz
  rw [BethPoint.sectionValue_of_mem hc,
    key _ (congrArg LinkPoint.toBethPoint (LinkPoint.comap_lift _ _))]

/-- Let `z_i = ι(g_i) t^(n_i)` with `g_i` in the ring of quotients of `w`, `|z_i| ≤ 1` at `ρ`, and `|z_i| = 1` at `ρ'` if `|z_i| = 1` at `ρ`. If `|∑ z_i| = 1` at `ρ` and `|∑ z_i| ≤ 1` at `ρ'`, then `|∑ z_i| = 1` at `ρ'`. -/
theorem ratSeminorm_sum_eq_one {ρ ρ' : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (hρ' : ρ' ∈ cubeBox S) {m : ℕ} (g : Fin m → w.toBethPoint.ratSubring) (n : Fin m → S → ℤ)
    (hle : ∀ i, (C.gaussExtOf w ρ hρ).toBethPoint.ratSeminorm
      ⟨_, C.monomial_mem_ratSubring_gaussExtOf hρ (g i) (n i)⟩ ≤ 1)
    (himp : ∀ i, (C.gaussExtOf w ρ hρ).toBethPoint.ratSeminorm
      ⟨_, C.monomial_mem_ratSubring_gaussExtOf hρ (g i) (n i)⟩ = 1 →
        (C.gaussExtOf w ρ' hρ').toBethPoint.ratSeminorm
          ⟨_, C.monomial_mem_ratSubring_gaussExtOf hρ' (g i) (n i)⟩ = 1)
    (hle' : (C.gaussExtOf w ρ' hρ').toBethPoint.ratSeminorm
      ⟨_, C.sum_mem_ratSubring_gaussExtOf hρ' Finset.univ n g⟩ ≤ 1)
    (h : (C.gaussExtOf w ρ hρ).toBethPoint.ratSeminorm
      ⟨_, C.sum_mem_ratSubring_gaussExtOf hρ Finset.univ n g⟩ = 1) :
    (C.gaussExtOf w ρ' hρ').toBethPoint.ratSeminorm
      ⟨_, C.sum_mem_ratSubring_gaussExtOf hρ' Finset.univ n g⟩ = 1 := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : (S → ℤ) → w.toBethPoint.ratSubring,
      ∀ a, G a = ∑ i with n i = a, g i := ⟨_, fun _ => rfl⟩
  have hsum : ∑ i, C.ι (g i) * ∏ v, C.coordFn v ^ n i v =
      ∑ a ∈ Finset.univ.image n, C.ι (G a) * ∏ v, C.coordFn v ^ a v := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image n)
      fun i _ => Finset.mem_image_of_mem n (Finset.mem_univ i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hG, AddSubmonoidClass.coe_finset_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hne : (Finset.univ.image n).Nonempty := by
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with he | he
    · have h0 : (⟨_, C.sum_mem_ratSubring_gaussExtOf hρ Finset.univ n g⟩ :
          (C.gaussExtOf w ρ hρ).toBethPoint.ratSubring) = 0 := Subtype.ext (by simp [he])
      rw [h0, map_zero] at h
      exact absurd h zero_ne_one
    · exact he.image n
  have hval : ∀ r (hr : r ∈ cubeBox S), (C.gaussExtOf w r hr).toBethPoint.ratSeminorm
      ⟨_, C.sum_mem_ratSubring_gaussExtOf hr Finset.univ n g⟩ = (Finset.univ.image n).sup' hne
        fun a => w.toBethPoint.ratSeminorm (G a) * Real.exp (∑ v, (a v : ℝ) * r v) := by
    intro r hr
    refine Eq.trans ?_ (C.ratSeminorm_gaussExtOf_sum hr _ hne id (Set.injOn_id _) G)
    exact congrArg _ (Subtype.ext hsum)
  rw [hval ρ hρ] at h
  rw [hval ρ' hρ'] at hle' ⊢
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hne fun a =>
    w.toBethPoint.ratSeminorm (G a) * Real.exp (∑ v, (a v : ℝ) * ρ v)
  rw [hmax] at h
  obtain ⟨i₁, -, hi₁⟩ := Finset.mem_image.1 ha
  obtain ⟨i₀, hi₀, hmaxi⟩ := Finset.exists_max_image (Finset.univ.filter fun i => n i = a)
    (fun i => w.toBethPoint.ratSeminorm (g i)) ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁⟩⟩
  have hn₀ : n i₀ = a := (Finset.mem_filter.1 hi₀).2
  have hGle : w.toBethPoint.ratSeminorm (G a) ≤ w.toBethPoint.ratSeminorm (g i₀) := by
    rw [hG]
    exact BethPoint.ratSeminorm_sum_le _ _ _ (apply_nonneg _ _) hmaxi
  have hle₀ := hle i₀
  rw [C.ratSeminorm_gaussExtOf_monomial hρ, hn₀] at hle₀
  have hi₀1 : w.toBethPoint.ratSeminorm (g i₀) * Real.exp (∑ v, (a v : ℝ) * ρ v) = 1 :=
    le_antisymm hle₀ (h.symm.trans_le (mul_le_mul_of_nonneg_right hGle (Real.exp_pos _).le))
  have heq : w.toBethPoint.ratSeminorm (g i₀) = w.toBethPoint.ratSeminorm (G a) :=
    mul_right_cancel₀ (Real.exp_pos _).ne' (hi₀1.trans h.symm)
  have h' := himp i₀ (by rw [C.ratSeminorm_gaussExtOf_monomial hρ, hn₀]; exact hi₀1)
  rw [C.ratSeminorm_gaussExtOf_monomial hρ', hn₀, heq] at h'
  exact le_antisymm hle' (h'.symm.trans_le (Finset.le_sup' (fun a =>
    w.toBethPoint.ratSeminorm (G a) * Real.exp (∑ v, (a v : ℝ) * ρ' v)) ha))

end LinkFrame.CubeFrame

end Singularity
