/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCentreGenerators
import Singularity.Frames.CubeCentreKernel
import Singularity.Frames.CubeInvariants

/-!
# A finite label for the centres of the Gauss extensions on a normalized blowup

This file is the finiteness half of Lemma 7.10 of Volume 10, a step of item PC.7a.4 of Statement P. Let `C` be a cube frame for the variables `S`, `w` a point of the link of `A`, and `f : Y ⟶ X_S` the normalized blowup along a stable ideal `Ξ`, with a graded chart cover `G` of `Y`. For log radii `ρ` in the box write `ζ_ρ` for the Gauss extension of `w` and `ζ̂_ρ` for its lift to the link of `Y`. We give a label with finitely many values that determines the centre of `ζ̂_ρ`.

* Cover `Y` by finitely many charts `V` of `G`. The ring `Γ(V)` is generated over `k` by finitely many sections, and each of them is a sum of homogeneous sections. So `Γ(V)` is generated as a ring by the constants and a finite set `H` of homogeneous sections (`exists_finset_homogeneous_closure`).
* The label of `ρ` is a chart `V` that contains the centre of `ζ̂_ρ`, together with the set of `h ∈ H` with `|h|_{ζ̂_ρ} = 1`, for every chart.
* If two radii `ρ`, `ρ'` have the same label, then `|x|_{ζ̂_ρ} = 1` if and only if `|x|_{ζ̂_ρ'} = 1` for every `x ∈ Γ(V)`. A product of constants and elements of `H` is `ι(g) t^n` in `K(X_S)` with `g` in the ring of quotients of `w`, and it has norm `1` at `ρ` exactly when each factor does. A sum of such products is grouped by the exponent `n`, and the norm of the sum is the largest of the norms of the groups (`ratSeminorm_sum_eq_one`). A group of norm `1` at `ρ` contains a product of norm `1` at `ρ`, which then has norm `1` at `ρ'`.
* So the two centres give the same prime of `Γ(V)`, and they are equal.

Stability of `Ξ` is used only as a hypothesis, and only through its support clause `hΞ.2.1`, through `isModel_of_isStable` and the isomorphism `e : K(X_S) ≅ K(Y)`. The invariance and the flow bound of `IsStable` are not used.

## Main results

* `Singularity.LinkFrame.CubeFrame.exists_finset_centre_lift_eq`: the label on one chart.
* `Singularity.LinkFrame.CubeFrame.exists_centreLabel`: Lemma 7.10, finiteness.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)

variable {w : A.Link}

variable {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X} {Ξ : C.frame.X.IdealSheafData}
  (hΞ : C.frame.IsStable Ξ) (hf : IsNormalizedBlowup f Ξ)

/-- On a chart `V` of `Y` with the generators `H` of `exists_finset_homogeneous_closure`, let the centres of `ζ̂_ρ` and `ζ̂_ρ'` lie in `V`. If every `h ∈ H` with `|h|_{ζ̂_ρ} = 1` has `|h|_{ζ̂_ρ'} = 1`, then so does every section `x` over `V`. The elements `q` of `K(Y)` with `e⁻¹ q = ι(a) t^n` for `a` in the ring of quotients of `w`, of norm at most `1` at `ρ`, and of norm `1` at `ρ'` if of norm `1` at `ρ`, contain the generators and are closed under products and negation, so `ratSeminorm_sum_eq_one` applies. -/
theorem sectionValue_eq_one_of_closure (V : Y.affineOpens) {y₀ : Y} (hy₀ : y₀ ∈ (V : Y.Opens))
    {H : Finset Γ(Y, V)} (hH : ∀ h ∈ H, ∃ l,
      sectionsToFunctionField (V : Y.Opens) y₀ hy₀ h ∈ blowupWeight hΞ hf l)
    (hgen : ∀ x : Γ(Y, V), sectionsToFunctionField (V : Y.Opens) y₀ hy₀ x ∈
      Subring.closure (Set.range (toFunctionField (f ≫ C.frame.toBase)) ∪
        sectionsToFunctionField (V : Y.Opens) y₀ hy₀ '' H))
    {ρ ρ' : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S) (hρ' : ρ' ∈ cubeBox S)
    (hc : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre ∈
      (V : Y.Opens))
    (hc' : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ' hρ')).centre ∈
      (V : Y.Opens))
    (h1 : ∀ h ∈ H, BethPoint.sectionValue (V : Y.Opens)
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).toBethPoint h = 1 →
        BethPoint.sectionValue (V : Y.Opens) (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf)
          (C.gaussExtOf w ρ' hρ')).toBethPoint h = 1)
    (x : Γ(Y, V)) (hx : BethPoint.sectionValue (V : Y.Opens)
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).toBethPoint x = 1) :
    BethPoint.sectionValue (V : Y.Opens)
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ' hρ')).toBethPoint x = 1 := by
  set e := blowupFieldEquiv hΞ hf
  set σ := sectionsToFunctionField (V : Y.Opens) y₀ hy₀
  have hbr : ∀ r (hr : r ∈ cubeBox S),
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w r hr)).centre ∈
        (V : Y.Opens) → ∀ (x : Γ(Y, V)) q (hq : q ∈ (C.gaussExtOf w r hr).toBethPoint.ratSubring),
          e.symm (σ x) = q → BethPoint.sectionValue (V : Y.Opens) (LinkPoint.lift
            (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w r hr)).toBethPoint x =
              (C.gaussExtOf w r hr).toBethPoint.ratSeminorm ⟨q, hq⟩ := by
    rintro r hr hcr x q hq rfl
    exact C.sectionValue_lift_gaussExtOf_eq_ratSeminorm hΞ hf hy₀ x hr hcr
  have hsec : ∀ r (hr : r ∈ cubeBox S),
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w r hr)).centre ∈
        (V : Y.Opens) → ∀ x : Γ(Y, V), BethPoint.sectionValue (V : Y.Opens) (LinkPoint.lift
          (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w r hr)).toBethPoint x ≤ 1 :=
    fun r hr hcr x => by
      rw [BethPoint.sectionValue_of_mem hcr]
      exact BethPoint.le_one _ _
  have hcne : ∀ v, C.coordFn v ≠ 0 := fun v => C.coordGerm_ne_zero v
  let P : Y.functionField → Prop := fun q => ∃ (a : w.toBethPoint.ratSubring) (n : S → ℤ),
    e.symm q = C.ι a * ∏ v, C.coordFn v ^ n v ∧
      w.toBethPoint.ratSeminorm a * Real.exp (∑ v, (n v : ℝ) * ρ v) ≤ 1 ∧
        (w.toBethPoint.ratSeminorm a * Real.exp (∑ v, (n v : ℝ) * ρ v) = 1 →
          w.toBethPoint.ratSeminorm a * Real.exp (∑ v, (n v : ℝ) * ρ' v) = 1)
  have hgens : ∀ q ∈ Set.range (toFunctionField (f ≫ C.frame.toBase)) ∪ σ '' H, P q := by
    rintro _ (⟨c, rfl⟩ | ⟨h, hh, rfl⟩)
    · have hc0 : e.symm (toFunctionField (f ≫ C.frame.toBase) c) =
          toFunctionField C.frame.toBase c := by
        rw [RingEquiv.symm_apply_eq, blowupFieldEquiv_toFunctionField]
      have hz0 : ∀ r : Patching.Var → ℝ, Real.exp (∑ v, ((0 : S → ℤ) v : ℝ) * r v) = 1 :=
        fun r => by simp
      refine ⟨⟨_, w.toBethPoint.algebraMap_mem_ratSubring (A.toStalk w.centre c)⟩, 0, ?_,
        by rw [hz0, mul_one, BethPoint.ratSeminorm_algebraMap]; exact BethPoint.le_one _ _,
        fun h => by rw [hz0] at h ⊢ <;> assumption⟩
      rw [hc0, ← C.ι_toFunctionField, ← A.algebraMap_comp_toStalk w.centre]
      simp
    · obtain ⟨l, a, ha, hae⟩ := hH h hh
      have hea : e.symm (σ h) = a := e.symm_apply_eq.2 hae.symm
      obtain ⟨g, n, hg⟩ := C.exists_eq_ι_mul_of_mem_weight ha
      have hg' : g ∈ w.toBethPoint.ratSubring := C.mem_ratSubring_of_monomial_mem_gaussExtOf hρ n
        (by rw [← hg, ← hea]; exact C.mem_ratSubring_lift_gaussExtOf hΞ hf hy₀ h hρ hc)
      have hval : ∀ r (hr : r ∈ cubeBox S),
          (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w r hr)).centre ∈
            (V : Y.Opens) → BethPoint.sectionValue (V : Y.Opens) (LinkPoint.lift
              (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w r hr)).toBethPoint h =
                w.toBethPoint.ratSeminorm ⟨g, hg'⟩ * Real.exp (∑ v, (n v : ℝ) * r v) :=
        fun r hr hcr => (hbr r hr hcr h _ (C.monomial_mem_ratSubring_gaussExtOf hr ⟨g, hg'⟩ n)
          (hea.trans hg)).trans (C.ratSeminorm_gaussExtOf_monomial hr _ n)
      refine ⟨⟨g, hg'⟩, n, hea.trans hg, by rw [← hval ρ hρ hc]; exact hsec ρ hρ hc h,
        fun h1' => ?_⟩
      rw [← hval ρ' hρ' hc']
      exact h1 h hh (by rw [hval ρ hρ hc]; exact h1')
  have hone : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 → b ≤ 1 → a * b = 1 → a = 1 ∧ b = 1 :=
    fun a b ha hb ha1 hb1 hab => ⟨le_antisymm ha1 (by nlinarith), le_antisymm hb1 (by nlinarith)⟩
  have hP1 : P 1 := ⟨1, 0, by simp, by simp, fun _ => by simp⟩
  have hPmul : ∀ a b, P a → P b → P (a * b) := by
    rintro a b ⟨x, n, hx, hxle, hximp⟩ ⟨y, m, hy, hyle, hyimp⟩
    have hv : ∀ r : Patching.Var → ℝ, w.toBethPoint.ratSeminorm (x * y) *
        Real.exp (∑ v, ((n + m) v : ℝ) * r v) =
          w.toBethPoint.ratSeminorm x * Real.exp (∑ v, (n v : ℝ) * r v) *
            (w.toBethPoint.ratSeminorm y * Real.exp (∑ v, (m v : ℝ) * r v)) := fun r => by
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, Real.exp_add, map_mul]
      ring
    have h0 : ∀ (z : w.toBethPoint.ratSubring) (k : S → ℤ) (r : Patching.Var → ℝ),
        0 ≤ w.toBethPoint.ratSeminorm z * Real.exp (∑ v, (k v : ℝ) * r v) :=
      fun z k r => mul_nonneg (apply_nonneg _ _) (Real.exp_pos _).le
    refine ⟨x * y, n + m, ?_, by
      rw [hv]
      exact (mul_le_of_le_one_left (h0 y m ρ) hxle).trans hyle, fun h => ?_⟩
    · have hz : ∀ v, C.coordFn v ^ (n + m) v = C.coordFn v ^ n v * C.coordFn v ^ m v :=
        fun v => by rw [Pi.add_apply, zpow_add₀ (hcne v)]
      rw [map_mul, hx, hy, Subring.coe_mul, map_mul]
      simp only [hz, Finset.prod_mul_distrib]
      ring
    · rw [hv] at h ⊢
      obtain ⟨h₁, h₂⟩ := hone _ _ (h0 x n ρ) (h0 y m ρ) hxle hyle h
      rw [hximp h₁, hyimp h₂, one_mul]
  have hPneg : ∀ a, P a → P (-a) := by
    rintro a ⟨x, n, hx, hxle, hximp⟩
    refine ⟨-x, n, by rw [map_neg, hx, Subring.coe_neg, map_neg, neg_mul], ?_, ?_⟩ <;>
      simpa only [map_neg_eq_map]
  have hsum : ∀ q ∈ AddSubgroup.closure (Submonoid.closure
      (Set.range (toFunctionField (f ≫ C.frame.toBase)) ∪ σ '' H) : Set Y.functionField),
      ∃ (m : ℕ) (z : Fin m → Y.functionField), (∀ i, P (z i)) ∧ q = ∑ i, z i := by
    intro q hq
    induction hq using AddSubgroup.closure_induction with
    | mem q hq => exact ⟨1, fun _ => q, fun _ => Submonoid.closure_induction hgens hP1
        (fun a b _ _ => hPmul a b) hq, by simp⟩
    | zero => exact ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
    | add q q' _ _ hq hq' =>
      obtain ⟨m, z, hz, rfl⟩ := hq
      obtain ⟨m', z', hz', rfl⟩ := hq'
      refine ⟨m + m', Fin.append z z', fun i => ?_, by rw [Fin.sum_univ_add]; simp⟩
      refine Fin.addCases (motive := fun i => P (Fin.append z z' i)) (fun i => ?_) (fun i => ?_) i
      · simpa only [Fin.append_left] using hz i
      · simpa only [Fin.append_right] using hz' i
    | neg q _ hq =>
      obtain ⟨m, z, hz, rfl⟩ := hq
      exact ⟨m, fun i => -z i, fun i => hPneg _ (hz i), by simp⟩
  obtain ⟨m, z, hz, hxz⟩ := hsum (σ x) (Subring.mem_closure_iff.1 (hgen x))
  simp only [P] at hz
  choose a n hzn hle himp using hz
  have hsx : e.symm (σ x) = ∑ i, C.ι (a i) * ∏ v, C.coordFn v ^ n i v := by
    rw [hxz, map_sum]
    exact Finset.sum_congr rfl fun i _ => hzn i
  have key := C.ratSeminorm_sum_eq_one hρ hρ' a n
    (fun i => by rw [C.ratSeminorm_gaussExtOf_monomial]; exact hle i)
    (fun i => by
      rw [C.ratSeminorm_gaussExtOf_monomial, C.ratSeminorm_gaussExtOf_monomial]; exact himp i)
    (by
      rw [← hbr ρ' hρ' hc' x _ (C.sum_mem_ratSubring_gaussExtOf hρ' Finset.univ n a) hsx]
      exact hsec ρ' hρ' hc' x)
    (by rw [← hbr ρ hρ hc x _ (C.sum_mem_ratSubring_gaussExtOf hρ Finset.univ n a) hsx]; exact hx)
  rw [hbr ρ' hρ' hc' x _ (C.sum_mem_ratSubring_gaussExtOf hρ' Finset.univ n a) hsx]
  exact key

/-- The label on one chart: on a chart `V ∋ y₀` of `Y` with graded sections there is a finite set `H` of sections such that two radii whose lifts are centred in `V`, and at which the same elements of `H` have norm `1`, give the same centre. They give the same prime ideal of `Γ(V)`. -/
theorem exists_finset_centre_lift_eq (V : Y.affineOpens) {y₀ : Y} (hy₀ : y₀ ∈ (V : Y.Opens))
    (hgr : IsGradedBy (blowupWeight hΞ hf)
      (sectionsToFunctionField (V : Y.Opens) y₀ hy₀).range.toAddSubgroup) :
    ∃ H : Finset Γ(Y, V), ∀ ρ (hρ : ρ ∈ cubeBox S) ρ' (hρ' : ρ' ∈ cubeBox S),
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre ∈
        (V : Y.Opens) →
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ' hρ')).centre ∈
        (V : Y.Opens) →
      (∀ h ∈ H, BethPoint.sectionValue (V : Y.Opens) (LinkPoint.lift
        (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).toBethPoint h = 1 ↔
          BethPoint.sectionValue (V : Y.Opens) (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf)
            (C.gaussExtOf w ρ' hρ')).toBethPoint h = 1) →
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre =
        (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ' hρ')).centre := by
  obtain ⟨H, hH, hgen⟩ := C.exists_finset_homogeneous_closure hΞ hf V hy₀ hgr
  refine ⟨H, fun ρ hρ ρ' hρ' hc hc' h1 => ?_⟩
  have hiff : ∀ x : Γ(Y, V), x ∈ (V.2.primeIdealOf ⟨_, hc⟩).asIdeal ↔
      x ∈ (V.2.primeIdealOf ⟨_, hc'⟩).asIdeal := by
    intro x
    rw [BethPoint.mem_primeIdealOf_iff V.2 hc, BethPoint.mem_primeIdealOf_iff V.2 hc']
    have hle : ∀ (u : BethPoint Y) (hu : u.centre ∈ (V : Y.Opens)),
        BethPoint.sectionValue (V : Y.Opens) u x ≤ 1 := fun u hu => by
      rw [BethPoint.sectionValue_of_mem hu]
      exact u.le_one _
    rw [(hle _ hc).lt_iff_ne, (hle _ hc').lt_iff_ne]
    exact not_congr ⟨C.sectionValue_eq_one_of_closure hΞ hf V hy₀ hH hgen hρ hρ' hc hc'
      (fun h hh => (h1 h hh).1) x, C.sectionValue_eq_one_of_closure hΞ hf V hy₀ hH hgen hρ' hρ
        hc' hc (fun h hh => (h1 h hh).2) x⟩
  have := congrArg V.2.fromSpec (PrimeSpectrum.ext (Ideal.ext hiff))
  exact (V.2.fromSpec_primeIdealOf ⟨_, hc⟩).symm.trans (this.trans (V.2.fromSpec_primeIdealOf ⟨_, hc'⟩))

/-- **Lemma 7.10, finiteness.** Let `f : Y ⟶ X_S` be the normalized blowup along a stable ideal, with a graded chart cover `G`. There is a label `ρ ↦ lab ρ` with finitely many values such that two radii in the box with the same label give lifts `ζ̂_ρ` with the same centre on `Y`. The label is a chart of a finite subcover that contains the centre, together with the set of generators of norm `1` on each chart. -/
theorem exists_centreLabel (G : GradedChartCover (blowupWeight hΞ hf) (C.frame.boundary.comap f)) :
    ∃ (κ : Type u) (_ : Finite κ) (lab : (Patching.Var → ℝ) → κ),
      ∀ ρ (hρ : ρ ∈ cubeBox S) ρ' (hρ' : ρ' ∈ cubeBox S), lab ρ = lab ρ' →
        (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre =
          (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ' hρ')).centre := by
  classical
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have := (C.frame.isModel_of_isStable hΞ hf).isProper
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((G.V y : Y.Opens) : Set Y))
    (fun y => (G.V y : Y.Opens).isOpen) fun z _ => Set.mem_iUnion.2 ⟨z, G.mem z⟩
  have hcov : ∀ z : Y, ∃ y : t, z ∈ (G.V y : Y.Opens) := fun z => by
    obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
    exact ⟨⟨y, hy⟩, hz⟩
  choose H hH using fun y : t => C.exists_finset_centre_lift_eq hΞ hf (G.V y) (G.mem y) (G.graded y)
  let u := fun ρ (hρ : ρ ∈ cubeBox S) =>
    LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)
  refine ⟨Option (t × ∀ y : t, Set (H y)), inferInstance, fun ρ => if hρ : ρ ∈ cubeBox S then
    some ((hcov (u ρ hρ).centre).choose, fun y => {h | BethPoint.sectionValue (G.V y : Y.Opens)
      (u ρ hρ).toBethPoint h = 1}) else none, fun ρ hρ ρ' hρ' hlab => ?_⟩
  simp only [hρ, hρ', ↓reduceDIte] at hlab
  obtain ⟨hy, hs⟩ := Prod.mk.inj (Option.some.inj hlab)
  have hc := (hcov (u ρ hρ).centre).choose_spec
  have hc' := (hcov (u ρ' hρ').centre).choose_spec
  rw [← hy] at hc'
  exact hH _ ρ hρ ρ' hρ' hc hc' fun h hh =>
    Iff.of_eq (congrArg (fun F => (⟨h, hh⟩ : H _) ∈ F (hcov (u ρ hρ).centre).choose) hs)

end LinkFrame.CubeFrame

end Singularity