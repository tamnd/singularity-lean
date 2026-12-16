/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedDenominator
import Singularity.Frames.PreScale
import Singularity.Frames.StableBasicOpen
import Singularity.Frames.FrameSliceStable
import Singularity.Frames.CubeRestrict

/-!
# Pre-scaling charts exist

This file is part of step 5 of item P6 of Statement P on issue #1432. Let `A` be a link frame that fixes the powers of its boundary and has the chain conditions. Every point `z` of `X` lies in a pre-scaling chart, and the pre-scaled frame again fixes the powers of its boundary. A pre-scaling chart restricts to every smaller torus stable open set, and around a point where `φ_z ≤ σ_z` for two invariant ideal sheaves it shrinks to a chart on which `φ_y ≤ σ_y` holds everywhere.

## The proof

Fix a level `N ≥ 1` and let `T` be a homogeneous germ at `z` that generates `π^N` and is fixed by the flows of radius `e^(-N)`. On the chart of `X` at `z`, `T` has a homogeneous denominator `t` that is a unit at `z`, with `t T = b` a section. The chart ideals `π^N` and `(b)` are graded and have the same stalk at `z`, so their two colons have homogeneous sections `u` and `v` that are units at `z`. On the basic open set of `t u v`, `b / t` is a section with image `T` in the function field, and it generates `π^N` at every point. The chart is the basic open set of the product of these sections over the levels of the chain.

## Main results

* `LinkFrame.FixesBoundaryPow.exists_preScaleChart`: every point lies in a pre-scaling chart.
* `LinkFrame.fixesBoundaryPow_preScale`: the pre-scaled frame fixes the powers of its boundary.
* `LinkFrame.PreScaleChart.restrict`: the restriction of a pre-scaling chart.
* `LinkFrame.PreScaleChart.exists_restrict_stalkIdeal_le`: a localized pre-scaling chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Singularity

/-- A section that is a unit at `y` and multiplies `J` into `I` gives `J_y ≤ I_y`. -/
theorem map_germ_le_of_mem_colon {X : Scheme.{u}} {V : X.Opens} {y : X} (hy : y ∈ V)
    {I J : Ideal Γ(X, V)} {t : Γ(X, V)} (ht : t ∈ I.colon (J : Set Γ(X, V)))
    (hyt : y ∈ X.basicOpen t) :
    J.map (X.presheaf.germ V y hy).hom ≤ I.map (X.presheaf.germ V y hy).hom :=
  Ideal.map_le_iff_le_comap.2 fun b hb => Ideal.mem_comap.2 <| by
    have htb := Submodule.mem_colon.1 ht b hb
    rw [smul_eq_mul] at htb
    refine (Ideal.unit_mul_mem_iff_mem _ ((Scheme.mem_basicOpen _ _ _ hy).1 hyt)).1 ?_
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ htb

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- Restricting a section to a smaller torus stable open set does not change its image in the function field. -/
theorem StableOpen.toFunctionField_res (V W : A.StableOpen) (h : W.U ≤ V.U) (s : Γ(A.X, V.U)) :
    W.toFunctionField ((A.X.presheaf.map (homOfLE h).op).hom s) = V.toFunctionField s := by
  obtain ⟨y, hy⟩ := W.nonempty
  rw [← W.sectionsToFunctionField_eq y hy, ← V.sectionsToFunctionField_eq y (h hy)]
  exact sectionsToFunctionField_map_homOfLE h (h hy) hy s

namespace PreScaleChart

variable (P : A.PreScaleChart)

/-- **Restriction of a pre-scaling chart** to a smaller torus stable open set `W`: the sections `T_i` restricted to `W`. -/
noncomputable def restrict (W : A.StableOpen) (hW : W.U ≤ P.V.U) : A.PreScaleChart where
  V := W
  level := P.level
  radius_eq := P.radius_eq
  T i := (A.X.presheaf.map (homOfLE hW).op).hom (P.T i)
  T_congr i j h := congrArg _ (P.T_congr i j h)
  T_of_level_eq_zero i h := by simp only [P.T_of_level_eq_zero i h, map_one]
  homogeneous i := by simpa only [StableOpen.toFunctionField_res P.V W hW] using P.homogeneous i
  span_eq i z hz := by simpa only [TopCat.Presheaf.germ_res_apply] using P.span_eq i z (hW hz)
  flow_T i := by simpa only [StableOpen.toFunctionField_res P.V W hW] using P.flow_T i

theorem restrict_V (W : A.StableOpen) (hW : W.U ≤ P.V.U) : (P.restrict W hW).V = W :=
  rfl

theorem restrict_level (W : A.StableOpen) (hW : W.U ≤ P.V.U) :
    (P.restrict W hW).level = P.level :=
  rfl

/-- **The localized chart.** At a point `z` of `P.V` with `φ_z ≤ σ_z` for invariant ideal sheaves `φ` and `σ`, there is a pre-scaling chart inside `P.V` around `z`, with the same levels, on which `φ_y ≤ σ_y`. It is the restriction of `P` to a basic open set inside the wall of `φ + σ` and `σ`. -/
theorem exists_restrict_stalkIdeal_le {φ σ : A.X.IdealSheafData} (hφ : A.IsInvariant φ)
    (hσ : A.IsInvariant σ) {z : A.X} (hz : z ∈ P.V.U)
    (hle : stalkIdeal φ z ≤ stalkIdeal σ z) :
    ∃ P' : A.PreScaleChart, P'.level = P.level ∧ P'.V.U ≤ P.V.U ∧ z ∈ P'.V.U ∧
      ∀ y ∈ P'.V.U, stalkIdeal φ y ≤ stalkIdeal σ y := by
  have hw : z ∈ wallLocus P.V (φ ⊔ σ) σ :=
    ⟨hz, by rw [stalkIdeal_sup, sup_eq_right.2 hle]⟩
  obtain ⟨t, ht, hzt, hsub⟩ := exists_basicOpen_subset_wallLocus P.V (hφ.sup hσ) hσ hw
  refine ⟨P.restrict _ (StableOpen.basicOpen_le P.V hz t ht hzt), rfl,
    StableOpen.basicOpen_le P.V hz t ht hzt, hzt, fun y hy => ?_⟩
  have h := (hsub hy).2
  rw [stalkIdeal_sup] at h
  exact sup_eq_right.1 h

end PreScaleChart

/-- **A section at one level.** Let `A` fix the powers of its boundary, `O` a torus stable open set and `z ∈ O`. For each `N` there are a homogeneous section `c` on the chart of `O` at `z`, a unit at `z`, and a homogeneous rational function `f` fixed by the flows of radius `e^(-N)`, such that on every torus stable open set `W` inside the basic open set of `c` some section `T` with image `f` generates `π^N` at every point of `W`, with `T = 1` if `N = 0`. -/
theorem FixesBoundaryPow.exists_basicOpen_level (hA : A.FixesBoundaryPow) (O : A.StableOpen)
    {z : A.X} (hz : z ∈ O.U) (N : ℕ) :
    ∃ (c : Γ(A.X, O.chart z hz)) (f : A.X.functionField),
      (∃ m, sectionsToFunctionField (O.chart z hz : A.X.Opens) z (O.mem_chart z hz) c ∈
        A.weight m) ∧ z ∈ A.X.basicOpen c ∧ (∃ ℓ, f ∈ A.weight ℓ) ∧
      (∀ i, A.radius i = Real.exp (-(N : ℝ)) → A.flow i f = PowerSeries.C f) ∧
      ∀ W : A.StableOpen, W.U ≤ A.X.basicOpen c → ∃ T : Γ(A.X, W.U), (N = 0 → T = 1) ∧
        W.toFunctionField T = f ∧ ∀ y (hy : y ∈ W.U),
          stalkIdeal A.boundary y ^ N = Ideal.span {A.X.presheaf.germ W.U y hy T} := by
  have hzC := O.mem_chart z hz
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : z ∈ A.X.basicOpen (1 : Γ(A.X, O.chart z hz)) := by
      rw [Scheme.basicOpen_one]
      exact hzC
    refine ⟨1, 1, ⟨0, by rw [map_one]; exact A.one_mem_weight⟩, h1, ⟨0, A.one_mem_weight⟩,
      fun i _ => by rw [map_one, map_one], fun W _ =>
      ⟨1, fun _ => rfl, map_one _, fun y hy => by
        rw [pow_zero, map_one, Ideal.span_singleton_one, Ideal.one_eq_top]⟩⟩
  have := A.isVariety
  have : IsNoetherian A.X := Reduction.isNoetherian_of_isVariety A.toBase
  have := IsLocallyNoetherian.component_noetherian (X := A.X) (O.chart z hz)
  obtain ⟨T0, ⟨ℓ, hℓ⟩, hspan, hfix⟩ := hA z N hN
  obtain ⟨t, ht, ⟨mt, hmt⟩, hzt⟩ :=
    O.exists_homogeneous_mem_denomIdeal hz hℓ ⟨T0, rfl⟩
  obtain ⟨b, hb⟩ := mem_denomIdeal.1 ht
  have hut : IsUnit ((A.X.presheaf.germ _ z hzC).hom t) := (A.X.mem_basicOpen t z hzC).1 hzt
  have hgerm : (A.X.presheaf.germ _ z hzC).hom b = (A.X.presheaf.germ _ z hzC).hom t * T0 :=
    IsFractionRing.injective _ A.X.functionField (by rw [map_mul]; exact hb)
  have hmb : sectionsToFunctionField _ z hzC b ∈ A.weight (mt + ℓ) := by
    rw [hb]
    exact A.isWeightFamily.mul_mem hmt hℓ
  have hπ : A.IsInvariant A.boundary := fun x => A.boundary_graded x
  have hI := O.graded_of_isInvariant _ (hπ.pow N) z hz
  have hJ : IsGradedBy A.weight ((Ideal.span {b}).toAddSubgroup.map
      (sectionsToFunctionField (O.chart z hz : A.X.Opens) z hzC).toAddMonoidHom) :=
    isGradedBy_map_span (fun _ _ _ _ ha hb => A.isWeightFamily.mul_mem ha hb) _ (O.graded z hz)
      (by
        rintro g rfl
        exact AddSubgroup.mem_iSup_of_mem _
          ⟨⟨g, Ideal.subset_span (Set.mem_singleton _), rfl⟩, hmb⟩)
  have hIJ : ((A.boundary ^ N).ideal (O.chart z hz)).map (A.X.presheaf.germ _ z hzC).hom =
      (Ideal.span {b}).map (A.X.presheaf.germ _ z hzC).hom := by
    rw [← stalkIdeal_eq_map_germ (A.boundary ^ N) (O.chart z hz) hzC, stalkIdeal_pow, hspan,
      Ideal.map_span, Set.image_singleton, hgerm, Ideal.span_singleton_mul_left_unit hut]
  obtain ⟨u, hu, ⟨mu, hmu⟩, hzu⟩ :=
    O.exists_homogeneous_mem_colon_of_map_eq hz hI hJ (Submodule.fg_span_singleton b) hIJ
  obtain ⟨v, hv, ⟨mv, hmv⟩, hzv⟩ :=
    O.exists_homogeneous_mem_colon_of_map_eq hz hJ hI (IsNoetherian.noetherian _) hIJ.symm
  refine ⟨t * u * v, algebraMap _ _ T0, ⟨mt + mu + mv, ?_⟩, ?_, ⟨ℓ, hℓ⟩, hfix,
    fun W hW => ?_⟩
  · rw [map_mul, map_mul]
    exact A.isWeightFamily.mul_mem (A.isWeightFamily.mul_mem hmt hmu) hmv
  · simp only [Scheme.basicOpen_mul, TopologicalSpace.Opens.mem_inf]
    exact ⟨⟨hzt, hzu⟩, hzv⟩
  have hWC : W.U ≤ (O.chart z hz : A.X.Opens) := hW.trans (A.X.basicOpen_le _)
  have hmemW : ∀ y ∈ W.U,
      y ∈ A.X.basicOpen t ∧ y ∈ A.X.basicOpen u ∧ y ∈ A.X.basicOpen v := fun y hy => by
    have h := hW hy
    simp only [Scheme.basicOpen_mul, TopologicalSpace.Opens.mem_inf] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  set r := (A.X.presheaf.map (homOfLE hWC).op).hom
  have hunit : IsUnit (r t) := RingedSpace.isUnit_of_isUnit_germ A.X.toRingedSpace W.U (r t)
    fun y hy => by
      have h := (A.X.mem_basicOpen t y (hWC hy)).1 (hmemW y hy).1
      rwa [← A.X.presheaf.germ_res_apply (homOfLE hWC) y hy] at h
  refine ⟨r b * ↑hunit.unit⁻¹, fun h => absurd h hN.ne', ?_, fun y hy => ?_⟩
  · have hK : ∀ s, W.toFunctionField (r s) = sectionsToFunctionField _ z hzC s := fun s => by
      obtain ⟨y, hy⟩ := W.nonempty
      rw [← W.sectionsToFunctionField_eq y hy]
      exact sectionsToFunctionField_map_homOfLE hWC hzC hy s
    have ht0 : sectionsToFunctionField _ z hzC t ≠ 0 := fun h0 => by
      have h1 : algebraMap _ A.X.functionField ((A.X.presheaf.germ _ z hzC).hom t) = 0 := h0
      exact hut.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h1)
    have hmul : W.toFunctionField (r t) * W.toFunctionField (r b * ↑hunit.unit⁻¹) =
        W.toFunctionField (r b) := by
      rw [← map_mul, mul_left_comm, hunit.mul_val_inv, mul_one]
    rw [hK, hK, hb] at hmul
    exact mul_left_cancel₀ ht0 hmul
  obtain ⟨hyt, hyu, hyv⟩ := hmemW y hy
  have hyC := hWC hy
  have hIJy : ((A.boundary ^ N).ideal (O.chart z hz)).map (A.X.presheaf.germ _ y hyC).hom =
      (Ideal.span {b}).map (A.X.presheaf.germ _ y hyC).hom :=
    le_antisymm (map_germ_le_of_mem_colon hyC hv hyv) (map_germ_le_of_mem_colon hyC hu hyu)
  have hu' : IsUnit (A.X.presheaf.germ W.U y hy ↑hunit.unit⁻¹) := (Units.isUnit _).map _
  have hR : Ideal.span {A.X.presheaf.germ W.U y hy (r b * ↑hunit.unit⁻¹)} =
      Ideal.span {(A.X.presheaf.germ _ y hyC).hom b} := by
    rw [map_mul, Ideal.span_singleton_mul_right_unit hu']
    exact congrArg (fun x => Ideal.span {x}) (A.X.presheaf.germ_res_apply (homOfLE hWC) y hy b)
  rw [hR, ← stalkIdeal_pow, stalkIdeal_eq_map_germ _ (O.chart z hz) hyC, hIJy, Ideal.map_span,
    Set.image_singleton]

/-- **Pre-scaling charts exist** (localization). If `A` fixes the powers of its boundary and has the chain conditions, every point `z` lies in a pre-scaling chart. The level of the flow `i` is the level `N_i` of the chain conditions, and the chart is the basic open set of the product over `i` of the sections of `exists_basicOpen_level` at the level `N_i`. -/
theorem FixesBoundaryPow.exists_preScaleChart (hA : A.FixesBoundaryPow) (hc : A.ChainConditions)
    (z : A.X) : ∃ P : A.PreScaleChart, z ∈ P.V.U := by
  classical
  have hz : z ∈ (StableOpen.top A).U := trivial
  have hzC := (StableOpen.top A).mem_chart z hz
  choose N hN using hc.integral
  choose c f hcm hzc hf hfix hT using
    fun n : ℕ => hA.exists_basicOpen_level (StableOpen.top A) hz n
  have hsm : ∃ m, sectionsToFunctionField _ z hzC (∏ i, c (N i)) ∈ A.weight m :=
    Finset.prod_induction _ (fun x => ∃ m, sectionsToFunctionField _ z hzC x ∈ A.weight m)
      (fun _ _ ⟨ma, ha⟩ ⟨mb, hb⟩ =>
        ⟨ma + mb, by rw [map_mul]; exact A.isWeightFamily.mul_mem ha hb⟩)
      ⟨0, by rw [map_one]; exact A.one_mem_weight⟩ fun i _ => hcm (N i)
  have hzs : z ∈ A.X.basicOpen (∏ i, c (N i)) :=
    Finset.prod_induction _ (fun x => z ∈ A.X.basicOpen x)
      (fun _ _ ha hb => by
        rw [Scheme.basicOpen_mul, TopologicalSpace.Opens.mem_inf]
        exact ⟨ha, hb⟩)
      (by rw [Scheme.basicOpen_one]; exact hzC) fun i _ => hzc (N i)
  let V := (StableOpen.top A).basicOpen hz _ hsm hzs
  have hle : ∀ i, V.U ≤ A.X.basicOpen (c (N i)) := fun i => by
    change A.X.basicOpen _ ≤ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Scheme.basicOpen_mul]
    exact inf_le_left
  have key : ∀ n m, n = m →
      ∀ (a : V.U ≤ A.X.basicOpen (c n)) (b : V.U ≤ A.X.basicOpen (c m)),
      (hT n V a).choose = (hT m V b).choose := by
    rintro n _ rfl a b
    rfl
  exact ⟨{ V := V
           level := N
           radius_eq := fun i => (hN i).1
           T := fun i => (hT (N i) V (hle i)).choose
           T_congr := fun i j h => key _ _ h (hle i) (hle j)
           T_of_level_eq_zero := fun i h => (hT (N i) V (hle i)).choose_spec.1 h
           homogeneous := fun i => by
             rw [(hT (N i) V (hle i)).choose_spec.2.1]
             exact hf (N i)
           span_eq := fun i y hy => (hT (N i) V (hle i)).choose_spec.2.2 y hy
           flow_T := fun i => by
             rw [(hT (N i) V (hle i)).choose_spec.2.1]
             exact hfix (N i) i (hN i).1 }, hzs⟩

/-- **The pre-scaled frame fixes the powers of its boundary.** Every radius of `A^T` is `1`, which is not `e^(-N)` for `N ≥ 1`. -/
theorem fixesBoundaryPow_preScale (P : A.PreScaleChart) : (A.preScale P).FixesBoundaryPow :=
  fixesBoundaryPow_of_forall_radius fun i _ hN h =>
    exp_neg_natCast_ne_one hN (h.symm.trans (preScale_radius P i))

end LinkFrame

end Singularity
