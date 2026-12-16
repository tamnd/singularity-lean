/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCentreGenerators

/-!
# A finite label for the centres of the Gauss extensions on a normalized blowup

This file is the finiteness half of Lemma 7.10 of Volume 10, a step of item PC.7a.4 of Statement P. Let `C` be a cube frame for the variables `S`, `w` a valuative point of the link of `A`, and `f : Y ⟶ X_S` the normalized blowup along a stable ideal `Ξ`, with a graded chart cover `G` of `Y`. For log radii `ρ` in the box write `ζ_ρ` for the Gauss extension of `w` and `ζ̂_ρ` for its lift to the link of `Y`. We give a label with finitely many values that determines the centre of `ζ̂_ρ`.

* Cover `Y` by finitely many charts `V` of `G`. The ring `Γ(V)` is generated over `k` by finitely many sections, and each of them is a sum of homogeneous sections. So `Γ(V)` is generated as a ring by the constants and a finite set `H` of homogeneous sections (`exists_finset_homogeneous_closure`).
* The label of `ρ` is a chart `V` that contains the centre of `ζ̂_ρ`, together with the set of `h ∈ H` with `|h|_{ζ̂_ρ} = 1`, for every chart.
* If two radii `ρ`, `ρ'` have the same label, then `|x|_{ζ̂_ρ} = 1` if and only if `|x|_{ζ̂_ρ'} = 1` for every `x ∈ Γ(V)`. A product of constants and elements of `H` is homogeneous, so it is `ι(g) t^n` in `K(X_S)`, and it has norm `1` at `ρ` exactly when each factor does. A sum of such products is grouped by the exponent `n`, and the norm of the sum is the largest of the norms of the groups (`functionFieldValuation_gaussExtOf_sum`). A group of norm `1` at `ρ` contains a product of norm `1` at `ρ`, which then has norm `1` at `ρ'`.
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

variable {w : A.Link} (hw : w.IsValuative)

variable {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X} {Ξ : C.frame.X.IdealSheafData}
  (hΞ : C.frame.IsStable Ξ) (hf : IsNormalizedBlowup f Ξ)

include hw in
/-- On a chart `V` of `Y` with the generators `H` of `exists_finset_homogeneous_closure`, let the centres of `ζ̂_ρ` and `ζ̂_ρ'` lie in `V`. If every `h ∈ H` with `|h|_{ζ̂_ρ} = 1` has `|h|_{ζ̂_ρ'} = 1`, then so does every section `x` over `V`. The elements `q` of `K(Y)` with `e⁻¹ q` homogeneous, of norm at most `1` at `ρ` and `ρ'`, and of norm `1` at `ρ'` if of norm `1` at `ρ`, contain the generators and are closed under products and negation. So `x` is a sum of such elements, and `functionFieldValuation_sum_eq_one` applies. -/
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
  set v := (C.gaussExtOf w ρ hρ).functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
  set v' := (C.gaussExtOf w ρ' hρ').functionFieldValuation (C.isValuative_gaussExtOf hw ρ' hρ')
  have hb := fun x => C.sectionValue_lift_gaussExtOf hw hΞ hf hy₀ x hρ hc
  have hb' := fun x => C.sectionValue_lift_gaussExtOf hw hΞ hf hy₀ x hρ' hc'
  have hsec : ∀ x : Γ(Y, V), v (e.symm (σ x)) ≤ 1 := fun x => NNReal.coe_le_one.1 (by
    rw [← hb x, BethPoint.sectionValue_of_mem hc]
    exact BethPoint.le_one _ _)
  have hsec' : ∀ x : Γ(Y, V), v' (e.symm (σ x)) ≤ 1 := fun x => NNReal.coe_le_one.1 (by
    rw [← hb' x, BethPoint.sectionValue_of_mem hc']
    exact BethPoint.le_one _ _)
  let P : Y.functionField → Prop := fun q => (∃ l, e.symm q ∈ C.frame.weight l) ∧
    v (e.symm q) ≤ 1 ∧ v' (e.symm q) ≤ 1 ∧ (v (e.symm q) = 1 → v' (e.symm q) = 1)
  have hgens : ∀ q ∈ Set.range (toFunctionField (f ≫ C.frame.toBase)) ∪ σ '' H, P q := by
    rintro _ (⟨c, rfl⟩ | ⟨h, hh, rfl⟩)
    · have hc0 : e.symm (toFunctionField (f ≫ C.frame.toBase) c) =
          toFunctionField C.frame.toBase c := by
        rw [RingEquiv.symm_apply_eq, blowupFieldEquiv_toFunctionField]
      show (∃ l, _) ∧ _
      rw [hc0]
      by_cases hc : c = 0
      · subst hc
        simp only [map_zero]
        exact ⟨⟨0, zero_mem _⟩, zero_le_one, zero_le_one, fun h => absurd h zero_ne_one⟩
      · rw [C.frame.functionFieldValuation_toFunctionField _ _ hc,
          C.frame.functionFieldValuation_toFunctionField _ _ hc]
        exact ⟨⟨0, C.frame.base_mem_weight c⟩, le_rfl, le_rfl, fun _ => rfl⟩
    · obtain ⟨l, a, ha, hae⟩ := hH h hh
      have hea : e.symm (σ h) = a := e.symm_apply_eq.2 hae.symm
      refine ⟨⟨l, hea ▸ ha⟩, hsec h, hsec' h, fun h1' => ?_⟩
      have := h1 h hh (by rw [hb h, h1', NNReal.coe_one])
      rw [hb' h] at this
      exact_mod_cast this
  have hone : ∀ a b : NNReal, a ≤ 1 → b ≤ 1 → a * b = 1 → a = 1 ∧ b = 1 := fun a b ha hb hab =>
    ⟨le_antisymm ha (hab ▸ mul_le_of_le_one_right zero_le hb),
      le_antisymm hb (hab ▸ mul_le_of_le_one_left zero_le ha)⟩
  have hP1 : P 1 := ⟨⟨0, by simpa using C.frame.base_mem_weight 1⟩, by simp, by simp, fun _ => by simp⟩
  have hPmul : ∀ a b, P a → P b → P (a * b) := by
    rintro a b ⟨⟨l, hl⟩, ha, ha', hai⟩ ⟨⟨m, hm⟩, hb, hb', hbi⟩
    refine ⟨⟨l + m, by rw [map_mul]; exact C.frame.mul_mem_weight _ _ _ _ hl hm⟩,
      by rw [map_mul, map_mul]; exact mul_le_one' ha hb,
      by rw [map_mul, map_mul]; exact mul_le_one' ha' hb', fun h => ?_⟩
    rw [map_mul, map_mul] at h ⊢
    obtain ⟨h₁, h₂⟩ := hone _ _ ha hb h
    rw [hai h₁, hbi h₂, one_mul]
  have hPneg : ∀ a, P a → P (-a) := by
    rintro a ⟨⟨l, hl⟩, ha, ha', hai⟩
    refine ⟨⟨l, by rw [map_neg]; exact neg_mem hl⟩, ?_, ?_, ?_⟩ <;>
      simpa only [map_neg, Valuation.map_neg]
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
  have hsx : e.symm (σ x) = ∑ i, e.symm (z i) := by rw [hxz, map_sum]
  have key := C.functionFieldValuation_sum_eq_one hw hρ hρ' (fun i => e.symm (z i))
    (fun i => (hz i).1) (fun i => (hz i).2.1) (fun i => (hz i).2.2.2)
    (by rw [← hsx]; exact hsec' x)
    (by rw [← hsx]; exact NNReal.coe_eq_one.1 ((hb x).symm.trans hx))
  rw [hb' x, hsx, key, NNReal.coe_one]

include hw in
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
    exact not_congr ⟨C.sectionValue_eq_one_of_closure hw hΞ hf V hy₀ hH hgen hρ hρ' hc hc'
      (fun h hh => (h1 h hh).1) x, C.sectionValue_eq_one_of_closure hw hΞ hf V hy₀ hH hgen hρ' hρ
        hc' hc (fun h hh => (h1 h hh).2) x⟩
  have := congrArg V.2.fromSpec (PrimeSpectrum.ext (Ideal.ext hiff))
  exact (V.2.fromSpec_primeIdealOf ⟨_, hc⟩).symm.trans (this.trans (V.2.fromSpec_primeIdealOf ⟨_, hc'⟩))

include hw in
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
  choose H hH using fun y : t => C.exists_finset_centre_lift_eq hw hΞ hf (G.V y) (G.mem y) (G.graded y)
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