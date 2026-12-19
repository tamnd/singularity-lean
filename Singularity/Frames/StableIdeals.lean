/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Step
import Singularity.Frames.FlowDomain
import Singularity.Statements.Frame

/-!
# Stable ideals

This file proves Proposition 11.1.5 of Volume 10: the ideals `π` and `𝒪_X` of a link frame are stable, and sums, products and powers of stable ideals are stable.

## The proof

Write `θ = θ_i` and `Λ = Λ_i`. For a germ `g` of a stable ideal `J` at the centre of `w`, `|θ_a(g)|_w Λ^a ≤ |J|_w` for every `a ≥ 0`: for `a = 0` because `θ_0(g) = g` and `|g|_w ≤ |J|_w`, and for `a ≥ 1` by stability (`LinkFrame.IsStable.normLE_coeff`). The ideal `π` is stable by condition (C3) of the frame and `𝒪_X` by condition (C2). Condition (C2) follows from (C3), because `π` is invertible with `|π|_w = e^(-1) > 0` (`LinkFrame.flow_bounded`). For a sum, `θ_m(g + h) = θ_m(g) + θ_m(h)`, and `|J + J'|_w = max(|J|_w, |J'|_w)` (Proposition 7.1.6). For a product, `θ_m(gh) = Σ_{a + b = m} θ_a(g) θ_b(h)` has norm at most `|J|_w |J'|_w Λ^(-m) = |JJ'|_w Λ^(-m)`, and a germ of `JJ'` is a finite sum of such products. The bounds are stated with `BethPoint.NormLE`, and the non-archimedean inequality for it is `BethPoint.NormLE.add`.

The sections of `J + J'` and `JJ'` on a torus stable affine open set are the sum and the product of the sections of `J` and `J'`. A sum of graded subgroups is graded, and so is the product of two graded ideals, since `K_ℓ K_m ⊆ K_{ℓ+m}` (`IsGradedBy.sup`, `isGradedBy_map_mul`).

## Main results

* `BethPoint.NormLE.add`, `BethPoint.NormLE.mul`, `BethPoint.NormLE.sum`: the bound `|q|_w ≤ c` for sums and products of rational functions.
* `IsGradedBy.sup`, `isGradedBy_map_mul`: sums of graded subgroups and products of graded ideals are graded.
* `LinkFrame.flow_bounded`: condition (C2) of Definition 11.1.4 follows from (C3).
* `LinkFrame.isStable_top`, `LinkFrame.isStable_boundary`: Proposition 11.1.5(2), `𝒪_X` and `π` are stable.
* `LinkFrame.IsStable.sup`, `LinkFrame.IsStable.mul`, `LinkFrame.IsStable.pow`: Proposition 11.1.5(3).
* `LinkFrame.chainAt_bounded`, `LinkFrame.IsStable.chainAt_bound`: (C2) and the bound of a stable ideal along the chain read at the centre, at every point of the link.

Proposition 11.1.5(1), that a stable ideal is admissible for `(X, π)`, is the condition `π ⊆ √J` in the definition of a stable ideal (`LinkFrame.IsStable`): the library states the results of Chapter 9 for every ideal sheaf, so there is nothing more to prove.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}} {w : BethPoint X}

/-- The value of a germ of `J` at `w` is at most `|J|_w`. -/
theorem seminorm_le_idealNorm (w : BethPoint X) {J : X.IdealSheafData} {f : X.presheaf.stalk w.centre}
    (hf : f ∈ stalkIdeal J w.centre) : w.seminorm f ≤ w.idealNorm J :=
  le_seminormIdeal w.le_one hf

variable [IsIntegral X]

/-- An element `g` of the local ring at the centre has `|g|_w ≤ |g|_w` as a rational function. -/
theorem normLE_algebraMap (w : BethPoint X) (g : X.presheaf.stalk w.centre) :
    w.NormLE (algebraMap _ X.functionField g) (w.seminorm g) :=
  ⟨g, 1, by simp, by simp, by simp⟩

theorem normLE_zero {c : ℝ} (hc : 0 ≤ c) : w.NormLE 0 c :=
  ⟨0, 1, by simp, by simp, by simpa using hc⟩

theorem NormLE.nonneg {q : X.functionField} {c : ℝ} (h : w.NormLE q c) : 0 ≤ c := by
  obtain ⟨a, b, hb, -, ha⟩ := h
  exact le_of_mul_le_mul_right (by rw [zero_mul]; exact (apply_nonneg _ a).trans ha) hb

theorem NormLE.mono {q : X.functionField} {c c' : ℝ} (h : w.NormLE q c) (hc : c ≤ c') :
    w.NormLE q c' := by
  obtain ⟨a, b, hb, hq, ha⟩ := h
  exact ⟨a, b, hb, hq, ha.trans (mul_le_mul_of_nonneg_right hc hb.le)⟩

/-- The non-archimedean inequality: `|q + q'|_w ≤ c` if `|q|_w ≤ c` and `|q'|_w ≤ c`. -/
theorem NormLE.add {q q' : X.functionField} {c : ℝ} (h : w.NormLE q c) (h' : w.NormLE q' c) :
    w.NormLE (q + q') c := by
  obtain ⟨a, b, hb, hq, ha⟩ := h
  obtain ⟨a', b', hb', hq', ha'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_pos hb hb', ?_, ?_⟩
  · simp only [map_add, map_mul]
    rw [← hq, ← hq']
    ring
  · refine (seminorm_add_le_max _ w.le_one _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_mul]
    · calc w.seminorm a * w.seminorm b' ≤ c * w.seminorm b * w.seminorm b' :=
            mul_le_mul_of_nonneg_right ha (apply_nonneg _ _)
        _ = c * (w.seminorm b * w.seminorm b') := by ring
    · calc w.seminorm a' * w.seminorm b ≤ c * w.seminorm b' * w.seminorm b :=
            mul_le_mul_of_nonneg_right ha' (apply_nonneg _ _)
        _ = c * (w.seminorm b * w.seminorm b') := by ring

theorem NormLE.mul {q q' : X.functionField} {c c' : ℝ} (h : w.NormLE q c) (h' : w.NormLE q' c') :
    w.NormLE (q * q') (c * c') := by
  have hc := h.nonneg
  obtain ⟨a, b, hb, hq, ha⟩ := h
  obtain ⟨a', b', hb', hq', ha'⟩ := h'
  refine ⟨a * a', b * b', by rw [map_mul]; exact mul_pos hb hb', ?_, ?_⟩
  · simp only [map_mul]
    rw [← hq, ← hq']
    ring
  · rw [map_mul, map_mul]
    calc w.seminorm a * w.seminorm a' ≤ (c * w.seminorm b) * (c' * w.seminorm b') :=
          mul_le_mul ha ha' (apply_nonneg _ _) (mul_nonneg hc hb.le)
      _ = c * c' * (w.seminorm b * w.seminorm b') := by ring

theorem NormLE.neg {q : X.functionField} {c : ℝ} (h : w.NormLE q c) : w.NormLE (-q) c := by
  obtain ⟨a, b, hb, hq, ha⟩ := h
  exact ⟨-a, b, hb, by rw [map_neg, ← hq, neg_mul], by rwa [map_neg_eq_map]⟩

/-- Division by a germ `a` with `|a|_w > 0`: `|q|_w ≤ c` if `|a q|_w ≤ |a|_w c`. -/
theorem NormLE.of_algebraMap_mul {a : X.presheaf.stalk w.centre} (ha : 0 < w.seminorm a)
    {q : X.functionField} {c : ℝ} (h : w.NormLE (algebraMap _ _ a * q) (w.seminorm a * c)) :
    w.NormLE q c := by
  obtain ⟨a', b', hb', hq, ha'⟩ := h
  refine ⟨a', a * b', by rw [map_mul]; exact mul_pos ha hb', ?_, ?_⟩
  · rw [map_mul, ← hq]
    ring
  · rw [map_mul]
    calc w.seminorm a' ≤ w.seminorm a * c * w.seminorm b' := ha'
      _ = c * (w.seminorm a * w.seminorm b') := by ring

theorem NormLE.sum {ι : Type*} {s : Finset ι} {q : ι → X.functionField} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, w.NormLE (q i) c) : w.NormLE (∑ i ∈ s, q i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using normLE_zero hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end BethPoint

section Graded

variable {Λ K : Type*} [AddCommGroup K] {weight : Λ → AddSubgroup K}

/-- The sum of two graded subgroups is graded. -/
theorem IsGradedBy.sup {S T : AddSubgroup K} (hS : IsGradedBy weight S) (hT : IsGradedBy weight T) :
    IsGradedBy weight (S ⊔ T) := by
  unfold IsGradedBy at hS hT ⊢
  exact le_antisymm (sup_le (hS.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (hT.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right))) (iSup_le fun _ => inf_le_left)

end Graded

/-- The image of the product of two ideals with graded images is graded, when `K_ℓ K_m ⊆ K_{ℓ+m}`. A product `xy` of `x ∈ φ(I) ∩ K_ℓ` and `y ∈ φ(J) ∩ K_m` lies in `φ(IJ) ∩ K_{ℓ+m}`, and the image of `IJ` is spanned by such products. -/
theorem isGradedBy_map_mul {Λ R K : Type*} [Add Λ] [CommRing R] [CommRing K]
    {weight : Λ → AddSubgroup K}
    (hw : ∀ ℓ m a b, a ∈ weight ℓ → b ∈ weight m → a * b ∈ weight (ℓ + m)) (φ : R →+* K)
    {I J : Ideal R} (hI : IsGradedBy weight (I.toAddSubgroup.map φ.toAddMonoidHom))
    (hJ : IsGradedBy weight (J.toAddSubgroup.map φ.toAddMonoidHom)) :
    IsGradedBy weight ((I * J).toAddSubgroup.map φ.toAddMonoidHom) := by
  unfold IsGradedBy at hI hJ ⊢
  set T := ⨆ ℓ, (I * J).toAddSubgroup.map φ.toAddMonoidHom ⊓ weight ℓ
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  have key : ∀ ℓ, ∀ x ∈ I.toAddSubgroup.map φ.toAddMonoidHom ⊓ weight ℓ,
      ∀ m, ∀ y ∈ J.toAddSubgroup.map φ.toAddMonoidHom ⊓ weight m, x * y ∈ T := by
    rintro ℓ _ ⟨⟨a, ha, rfl⟩, hxℓ⟩ m _ ⟨⟨b, hb, rfl⟩, hym⟩
    exact AddSubgroup.mem_iSup_of_mem (ℓ + m)
      ⟨⟨a * b, Ideal.mul_mem_mul ha hb, by simp⟩, hw ℓ m _ _ hxℓ hym⟩
  have hprod : ∀ x ∈ I.toAddSubgroup.map φ.toAddMonoidHom,
      ∀ y ∈ J.toAddSubgroup.map φ.toAddMonoidHom, x * y ∈ T := by
    intro x hx y hy
    rw [hI] at hx
    rw [hJ] at hy
    refine AddSubgroup.iSup_induction _ hx (C := fun x => x * y ∈ T) (fun ℓ x hx => ?_)
      (by simp) (fun x x' h h' => by simpa [add_mul] using T.add_mem h h')
    exact AddSubgroup.iSup_induction _ hy (C := fun y => x * y ∈ T) (fun m y hy => key ℓ x hx m y hy)
      (by simp) (fun y y' h h' => by simpa [mul_add] using T.add_mem h h')
  rintro _ ⟨r, hr, rfl⟩
  refine Submodule.mul_induction_on hr (C := fun r => φ.toAddMonoidHom r ∈ T)
    (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · change φ (a * b) ∈ T
    rw [map_mul]
    exact hprod _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  · simpa using T.add_mem hx hy

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The bound of a stable ideal holds in every degree: `|θ_{i,a}(f)|_w Λ_i^a ≤ |J|_w` for every germ `f` of `J` at the centre of a point `w` of the link at which `θ_i` is read and every `a ≥ 0`. For `a = 0` it is `|f|_w ≤ |J|_w`, since `θ_{i,0}(f) = f`. -/
theorem IsStable.normLE_coeff {J : A.X.IdealSheafData} (hJ : A.IsStable J) (i : Fin A.chainLength)
    (w : A.Link) (hw : w.centre ∈ A.Dom i) {f : A.X.presheaf.stalk w.centre}
    (hf : f ∈ stalkIdeal J w.centre) (m : ℕ) :
    w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [coeff_zero_eq_constantCoeff_apply, A.constantCoeff_flow, pow_zero, div_one]
    exact (w.normLE_algebraMap f).mono (w.seminorm_le_idealNorm hf)
  · exact hJ.bound hw hf hm

variable (A) in
/-- Proposition 11.1.5(2): the boundary `π` is stable. This is condition (C3) of the frame. -/
theorem isStable_boundary : A.IsStable A.boundary :=
  ⟨A.boundary_graded, subset_rfl, A.flow_boundary⟩

/-- Condition (C2) of Definition 11.1.4 follows from (C3), because `π` is invertible and `|π|_w = e^(-1) > 0` on the link: `|θ_{i,m}(g)|_w Λ_i^m ≤ 1` for every germ `g` at the centre of a point `w` of the link at which `θ_i` is read and every `m ≥ 0`. Let `a` generate `π` at the centre, so that `|a|_w = |π|_w > 0`. Then `a θ_m(g) = θ_m(a g) - ∑ θ_b(a) θ_{m-b}(g)`, the sum over `1 ≤ b ≤ m`. By (C3) for `a g` and for `a`, and by induction on `m`, every term has norm at most `|a|_w Λ_i^(-m)`. -/
theorem flow_bounded (i : Fin A.chainLength) (w : A.Link) (hw : w.centre ∈ A.Dom i)
    (g : A.X.presheaf.stalk w.centre) (m : ℕ) :
    w.NormLE (coeff m (A.flow i (algebraMap _ _ g))) (1 / A.radius i ^ m) := by
  obtain ⟨a, -, ha⟩ := A.boundary_invertible w.centre
  have hΛ := A.radius_pos i
  have hmem : a ∈ stalkIdeal A.boundary w.centre := by
    rw [ha]
    exact Ideal.mem_span_singleton_self a
  have hna : w.idealNorm A.boundary = w.seminorm a := by
    rw [BethPoint.idealNorm, BethPoint.norm, ha, seminormIdeal_span_singleton w.le_one]
  have hpos : 0 < w.seminorm a := by
    rw [← hna, w.idealNorm_boundary]
    exact Real.exp_pos _
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  refine BethPoint.NormLE.of_algebraMap_mul hpos ?_
  have hsplit : algebraMap _ A.X.functionField a * coeff m (A.flow i (algebraMap _ _ g)) =
      coeff m (A.flow i (algebraMap _ _ (a * g))) - ∑ p ∈ (Finset.antidiagonal m).erase (0, m),
        coeff p.1 (A.flow i (algebraMap _ _ a)) * coeff p.2 (A.flow i (algebraMap _ _ g)) := by
    rw [map_mul, map_mul, coeff_mul,
      ← Finset.add_sum_erase _ _ (show ((0, m) : ℕ × ℕ) ∈ Finset.antidiagonal m by simp)]
    dsimp only
    rw [coeff_zero_eq_constantCoeff_apply, A.constantCoeff_flow]
    ring
  have hc : 0 ≤ w.seminorm a * (1 / A.radius i ^ m) := by positivity
  rw [hsplit, sub_eq_add_neg]
  refine BethPoint.NormLE.add (((A.isStable_boundary.normLE_coeff i w hw
    (Ideal.mul_mem_right g _ hmem) m).mono (le_of_eq (by rw [hna]; ring)))) ?_
  refine (BethPoint.NormLE.sum hc fun p hp => ?_).neg
  rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
  have hlt : p.2 < m := by
    have h1 : p.1 ≠ 0 := fun h0 => hp.1 (Prod.ext h0 (by simp only; omega))
    omega
  convert (A.isStable_boundary.normLE_coeff i w hw hmem p.1).mul (ih p.2 hlt) using 1
  rw [hna, ← hp.2, pow_add]
  field_simp

variable (A) in
/-- Proposition 11.1.5(2): the unit ideal is stable. This is condition (C2) of the frame. -/
theorem isStable_top : A.IsStable ⊤ := by
  refine ⟨fun x => ?_, by simp, OnDomain.of_mem fun i w hw f _ m _ => ?_⟩
  · have h : ((⊤ : A.X.IdealSheafData).ideal (A.stableOpen x)).toAddSubgroup.map
        (sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).toAddMonoidHom =
        (sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x)).range.toAddSubgroup := by
      ext y
      simp
    change IsGradedBy _ _
    rw [h]
    exact A.graded x
  · rw [BethPoint.idealNorm_top]
    exact A.flow_bounded i w hw f m

/-- Proposition 11.1.5(3): the sum of two stable ideals is stable. -/
theorem IsStable.sup {I J : A.X.IdealSheafData} (hI : A.IsStable I) (hJ : A.IsStable J) :
    A.IsStable (I ⊔ J) := by
  refine ⟨fun x => ?_, fun y hy => hI.2.1 (Scheme.IdealSheafData.support_antitone le_sup_left hy),
    OnDomain.of_mem fun i w hw f hf m _ => ?_⟩
  · change IsGradedBy _ ((I.ideal _ ⊔ J.ideal _).toAddSubgroup.map _)
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.map_sup]
    exact (hI.1 x).sup (hJ.1 x)
  · rw [stalkIdeal_sup, Submodule.mem_sup] at hf
    obtain ⟨g, hg, h, hh, rfl⟩ := hf
    simp only [map_add]
    have hle : ∀ K : A.X.IdealSheafData, K ≤ I ⊔ J →
        w.idealNorm K / A.radius i ^ m ≤ w.idealNorm (I ⊔ J) / A.radius i ^ m := fun K hK =>
      (div_le_div_iff_of_pos_right (pow_pos (A.radius_pos i) m)).2 (w.idealNorm_mono hK)
    exact ((hI.normLE_coeff i w hw hg m).mono (hle I le_sup_left)).add
      ((hJ.normLE_coeff i w hw hh m).mono (hle J le_sup_right))

/-- Proposition 11.1.5(3): the product of two stable ideals is stable. -/
theorem IsStable.mul {I J : A.X.IdealSheafData} (hI : A.IsStable I) (hJ : A.IsStable J) :
    A.IsStable (I * J) := by
  refine ⟨fun x => ?_, ?_, OnDomain.of_mem fun i w hw f hf m _ => ?_⟩
  · change IsGradedBy _ ((I.ideal _ * J.ideal _).toAddSubgroup.map _)
    exact isGradedBy_map_mul A.mul_mem_weight _ (hI.1 x) (hJ.1 x)
  · simp only [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      Set.union_subset_iff]
    exact ⟨hI.2.1, hJ.2.1⟩
  · rw [stalkIdeal_mul] at hf
    have hΛ := A.radius_pos i
    refine Submodule.mul_induction_on hf
      (C := fun f => w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm (I * J) / A.radius i ^ m))
      (fun g hg h hh => ?_) (fun x y hx hy => ?_)
    · simp only [map_mul]
      rw [coeff_mul, w.idealNorm_mul]
      refine BethPoint.NormLE.sum
        (div_nonneg (mul_nonneg (w.idealNorm_nonneg _) (w.idealNorm_nonneg _)) (pow_nonneg hΛ.le _))
        fun p hp => ?_
      convert (hI.normLE_coeff i w hw hg p.1).mul (hJ.normLE_coeff i w hw hh p.2) using 1
      rw [← Finset.mem_antidiagonal.1 hp, pow_add]
      ring
    · simpa only [map_add] using hx.add hy

/-- Proposition 11.1.5(3): every power of a stable ideal is stable. -/
theorem IsStable.pow {J : A.X.IdealSheafData} (hJ : A.IsStable J) : ∀ n : ℕ, A.IsStable (J ^ n)
  | 0 => by
    rw [pow_zero]
    exact A.isStable_top
  | n + 1 => by
    rw [pow_succ]
    exact (hJ.pow n).mul hJ

/-- Condition (C2) along `chainAt w.centre` at every point `w` of the link, in every degree. -/
theorem chainAt_bounded (i : Fin A.chainLength) (w : A.Link) (g : A.X.presheaf.stalk w.centre)
    (m : ℕ) : w.NormLE (coeff m (A.chainAt w.centre i (algebraMap _ _ g))) (1 / A.radius i ^ m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_chainAt, pow_zero, div_one]
    exact (w.normLE_algebraMap g).mono (w.le_one g)
  by_cases h : InDom A.flowDomain i w.centre
  · rw [chainAt_apply_of_inDom h]
    exact A.flow_bounded i w h g m
  · rw [chainAt_apply_of_not_inDom h, coeff_C, ite_eq_right hm.ne']
    exact BethPoint.normLE_zero (div_nonneg zero_le_one (pow_nonneg (A.radius_pos i).le _))

/-- The bound of a stable ideal along `chainAt w.centre` at every point `w` of the link, `m ≥ 1`. -/
theorem IsStable.chainAt_bound {J : A.X.IdealSheafData} (hJ : A.IsStable J)
    (i : Fin A.chainLength) (w : A.Link) {f : A.X.presheaf.stalk w.centre}
    (hf : f ∈ stalkIdeal J w.centre) {m : ℕ} (hm : 0 < m) :
    w.NormLE (coeff m (A.chainAt w.centre i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m) := by
  by_cases h : InDom A.flowDomain i w.centre
  · rw [chainAt_apply_of_inDom h]
    exact hJ.bound h hf hm
  · rw [chainAt_apply_of_not_inDom h, coeff_C, ite_eq_right hm.ne']
    exact BethPoint.normLE_zero (div_nonneg (w.idealNorm_nonneg _) (pow_nonneg (A.radius_pos i).le _))

/-- Condition (C3) along `chainAt w.centre` at every point `w` of the link, in every degree `m ≥ 1`. -/
theorem chainAt_boundary (i : Fin A.chainLength) (w : A.Link) {g : A.X.presheaf.stalk w.centre}
    (hg : g ∈ stalkIdeal A.boundary w.centre) {m : ℕ} (hm : 0 < m) :
    w.NormLE (coeff m (A.chainAt w.centre i (algebraMap _ _ g)))
      (w.idealNorm A.boundary / A.radius i ^ m) :=
  A.isStable_boundary.chainAt_bound i w hg hm

end LinkFrame

end Singularity
