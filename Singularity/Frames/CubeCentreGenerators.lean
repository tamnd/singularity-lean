/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCentreContinuity
import Singularity.Frames.GaussEmbedding

/-!
# Homogeneous generators of the charts of a normalized blowup

This file is a step of item PC.7a.4 of Statement P, towards the finiteness half of Lemma 7.10 of Volume 10. Let `C` be a cube frame for the variables `S`, `w` a valuative point of the link of `A`, and `f : Y ⟶ X_S` the normalized blowup along a stable ideal `Ξ`. For log radii `ρ` in the box write `ζ_ρ` for the Gauss extension of `w` and `ζ̂_ρ` for its lift to the link of `Y`.

* A homogeneous element of `K(X_S)` is `ι(g) t^n` (`exists_eq_ι_mul_of_mem_weight`).
* A sum of homogeneous elements is grouped by the exponent `n`, and the norm of the sum is the largest of the norms of the groups (`functionFieldValuation_gaussExtOf_sum`). So if each term of norm `1` at `ρ` has norm `1` at `ρ'`, the same holds for the sum (`functionFieldValuation_sum_eq_one`).
* A chart `V` of `Y` whose sections are graded is generated as a ring by the constants and a finite set of homogeneous sections (`exists_finset_homogeneous_closure`). The ring `Γ(V)` is of finite type over `k`, and each generator is a sum of homogeneous sections.
* The norm at `ζ̂_ρ` of a section over a chart that contains its centre is a valuation at `ζ_ρ` (`sectionValue_lift_gaussExtOf`).

Stability of `Ξ` is used only as a hypothesis, and only through its support clause `hΞ.2.1`, through `isModel_of_isStable` and the isomorphism `e : K(X_S) ≅ K(Y)`. The invariance and the flow bound of `IsStable` are not used.

## Main results

* `Singularity.LinkFrame.CubeFrame.functionFieldValuation_sum_eq_one`: the step for sums of homogeneous elements.
* `Singularity.LinkFrame.CubeFrame.exists_finset_homogeneous_closure`: finitely many homogeneous generators of a chart.
* `Singularity.LinkFrame.CubeFrame.sectionValue_lift_gaussExtOf`: norms of sections at the lifts.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/


open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)

/-- A homogeneous element of `K(X_S)` is `ι(g) t^n` for some `g ∈ K` and `n ∈ ℤ^S`. -/
theorem exists_eq_ι_mul_of_mem_weight {l : Fin C.frame.rank → ℤ} {q : C.frame.X.functionField}
    (hq : q ∈ C.frame.weight l) :
    ∃ (g : A.X.functionField) (n : S → ℤ), q = C.ι g * ∏ v, C.coordFn v ^ n v := by
  obtain ⟨g, -, hg⟩ := (C.mem_weight_iff (C.weightEquiv l).1 (C.weightEquiv l).2 q).1
    (by rwa [Prod.mk.eta, AddEquiv.symm_apply_apply])
  exact ⟨g, _, hg⟩

variable {w : A.Link} (hw : w.IsValuative)

/-- Let `z_i` be homogeneous elements of `K(X_S)` with `|z_i| ≤ 1` at `ρ`, such that `|z_i| = 1` at `ρ` implies `|z_i| = 1` at `ρ'`. If `|∑ z_i| = 1` at `ρ` and `|∑ z_i| ≤ 1` at `ρ'`, then `|∑ z_i| = 1` at `ρ'`. Group the `z_i = ι(g_i) t^{n_i}` by `n_i`: the norm of the sum is the largest norm of a group, and a group of norm `1` at `ρ` has a term of norm `1` at `ρ`, by the ultrametric inequality. -/
theorem functionFieldValuation_sum_eq_one {ρ ρ' : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (hρ' : ρ' ∈ cubeBox S) {m : ℕ} (z : Fin m → C.frame.X.functionField)
    (hz : ∀ i, ∃ l, z i ∈ C.frame.weight l)
    (hle : ∀ i, (C.gaussExtOf w ρ hρ).functionFieldValuation
      (C.isValuative_gaussExtOf hw ρ hρ) (z i) ≤ 1)
    (himp : ∀ i, (C.gaussExtOf w ρ hρ).functionFieldValuation
      (C.isValuative_gaussExtOf hw ρ hρ) (z i) = 1 →
        (C.gaussExtOf w ρ' hρ').functionFieldValuation (C.isValuative_gaussExtOf hw ρ' hρ') (z i) = 1)
    (hle' : (C.gaussExtOf w ρ' hρ').functionFieldValuation (C.isValuative_gaussExtOf hw ρ' hρ')
      (∑ i, z i) ≤ 1)
    (h : (C.gaussExtOf w ρ hρ).functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      (∑ i, z i) = 1) :
    (C.gaussExtOf w ρ' hρ').functionFieldValuation (C.isValuative_gaussExtOf hw ρ' hρ')
      (∑ i, z i) = 1 := by
  classical
  choose l hl using hz
  choose g n hgn using fun i => C.exists_eq_ι_mul_of_mem_weight (hl i)
  set G : (S → ℤ) → A.X.functionField := fun a => ∑ i with n i = a, g i
  have hsum : ∑ i, z i = ∑ a ∈ Finset.univ.image n, C.ι (G a) * ∏ v, C.coordFn v ^ a v := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image n)
      fun i _ => Finset.mem_image_of_mem n (Finset.mem_univ i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hgn i, (Finset.mem_filter.1 hi).2]
  have hmono : ∀ r (hr : r ∈ cubeBox S) i, (C.gaussExtOf w r hr).functionFieldValuation
      (C.isValuative_gaussExtOf hw r hr) (z i) = w.functionFieldValuation hw (g i) *
        Real.toNNReal (Real.exp (∑ v, (n i v : ℝ) * r v)) := by
    intro r hr i
    have := C.functionFieldValuation_gaussExtOf_sum hw hr {n i} fun _ => g i
    rwa [Finset.sum_singleton, Finset.sup_singleton, ← hgn i] at this
  rw [hsum, C.functionFieldValuation_gaussExtOf_sum hw hρ] at h
  rw [hsum] at hle' ⊢
  rw [C.functionFieldValuation_gaussExtOf_sum hw hρ'] at hle' ⊢
  have hne : (Finset.univ.image n).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => by
    rw [he, Finset.sup_empty] at h
    simp at h
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup _ hne fun a =>
    w.functionFieldValuation hw (G a) * Real.toNNReal (Real.exp (∑ v, (a v : ℝ) * ρ v))
  rw [hmax] at h
  have hfib : (Finset.univ.filter fun i => n i = a).Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun he => by simp [G, he] at h
  obtain ⟨i₀, hi₀, hmaxi⟩ := Finset.exists_max_image _ (fun i => w.functionFieldValuation hw (g i))
    hfib
  have hn₀ : n i₀ = a := (Finset.mem_filter.1 hi₀).2
  have hGle : w.functionFieldValuation hw (G a) ≤ w.functionFieldValuation hw (g i₀) :=
    Valuation.map_sum_le _ hmaxi
  have hE : Real.toNNReal (Real.exp (∑ v, (a v : ℝ) * ρ v)) ≠ 0 :=
    (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
  have hi₀1 := le_antisymm (hle i₀) (by
    rw [hmono ρ hρ, hn₀, ← h]
    exact mul_le_mul_of_nonneg_right hGle zero_le)
  have heq : w.functionFieldValuation hw (g i₀) = w.functionFieldValuation hw (G a) :=
    mul_right_cancel₀ hE (by rw [h, ← hn₀, ← hmono ρ hρ]; exact hi₀1)
  have h' := himp i₀ hi₀1
  rw [hmono ρ' hρ', hn₀, heq] at h'
  exact le_antisymm hle' (h' ▸ Finset.le_sup (f := fun a => w.functionFieldValuation hw (G a) *
    Real.toNNReal (Real.exp (∑ v, (a v : ℝ) * ρ' v))) ha)

variable {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X} {Ξ : C.frame.X.IdealSheafData}
  (hΞ : C.frame.IsStable Ξ) (hf : IsNormalizedBlowup f Ξ)

/-- The image in `K(Y)` of a constant `c ∈ k` under the map `k → Γ(V)` is the constant of `K(Y)`. -/
theorem sectionsToFunctionField_appLE_ΓSpecIso {V : Y.Opens} {y₀ : Y} (hy₀ : y₀ ∈ V) (c : k) :
    sectionsToFunctionField V y₀ hy₀ (((f ≫ C.frame.toBase).appLE ⊤ V le_top).hom
      ((Scheme.ΓSpecIso (.of k)).inv.hom c)) = toFunctionField (f ≫ C.frame.toBase) c := by
  have : Nonempty V := ⟨⟨y₀, hy₀⟩⟩
  rw [sectionsToFunctionField_apply]
  show (Y.presheaf.germ V (genericPoint Y) _).hom _ = _
  rw [← CommRingCat.comp_apply]
  simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  rfl

/-- The ring of sections of a chart `V ∋ y₀` of `Y` that is graded for the weights carried to `K(Y)` is generated as a ring by the constants and a finite set `H` of homogeneous sections. It is of finite type over `k`, and each generator is a sum of homogeneous sections. -/
theorem exists_finset_homogeneous_closure (V : Y.affineOpens) {y₀ : Y} (hy₀ : y₀ ∈ (V : Y.Opens))
    (hgr : IsGradedBy (blowupWeight hΞ hf)
      (sectionsToFunctionField (V : Y.Opens) y₀ hy₀).range.toAddSubgroup) :
    ∃ H : Finset Γ(Y, V), (∀ h ∈ H, ∃ l,
      sectionsToFunctionField (V : Y.Opens) y₀ hy₀ h ∈ blowupWeight hΞ hf l) ∧
      ∀ x : Γ(Y, V), sectionsToFunctionField (V : Y.Opens) y₀ hy₀ x ∈
        Subring.closure (Set.range (toFunctionField (f ≫ C.frame.toBase)) ∪
          sectionsToFunctionField (V : Y.Opens) y₀ hy₀ '' H) := by
  classical
  set σ := sectionsToFunctionField (V : Y.Opens) y₀ hy₀
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have := (C.frame.isModel_of_isStable hΞ hf).isProper
  let φ : k →+* Γ(Y, V) :=
    ((f ≫ C.frame.toBase).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType)
      (f ≫ C.frame.toBase) inferInstance ⟨⊤, isAffineOpen_top _⟩ V le_top) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  let _ : Algebra k Γ(Y, V) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(Y, V) := hφ
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := Γ(Y, V))
  have hdec : ∀ t : Γ(Y, V), ∃ H : Finset Γ(Y, V), (∀ h ∈ H, ∃ l, σ h ∈ blowupWeight hΞ hf l) ∧
      σ t ∈ AddSubgroup.closure (σ '' H) := by
    intro t
    have hgr' : σ.range.toAddSubgroup = _ := hgr
    have ht : σ t ∈ σ.range.toAddSubgroup := ⟨t, rfl⟩
    rw [hgr'] at ht
    refine AddSubgroup.iSup_induction _ (C := fun q => ∃ H : Finset Γ(Y, V),
      (∀ h ∈ H, ∃ l, σ h ∈ blowupWeight hΞ hf l) ∧ q ∈ AddSubgroup.closure (σ '' H)) ht
      (fun l q hq => ?_) ⟨∅, by simp, zero_mem _⟩ fun q q' ⟨H, hH, hq⟩ ⟨H', hH', hq'⟩ => ?_
    · obtain ⟨⟨h, rfl⟩, hl⟩ := AddSubgroup.mem_inf.1 hq
      exact ⟨{h}, by simpa using ⟨l, hl⟩, AddSubgroup.subset_closure ⟨h, by simp, rfl⟩⟩
    · refine ⟨H ∪ H', fun h hh => (Finset.mem_union.1 hh).elim (hH h) (hH' h), add_mem
        (AddSubgroup.closure_mono (Set.image_mono (by simp)) hq)
        (AddSubgroup.closure_mono (Set.image_mono (by simp)) hq')⟩
  choose Ht hHt hσt using hdec
  refine ⟨s.biUnion Ht, fun h hh => ?_, fun x => ?_⟩
  · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hh
    exact hHt t h ht
  have hx : x ∈ (Algebra.adjoin k (s : Set Γ(Y, V))).toSubring := by
    rw [hs]
    trivial
  rw [Algebra.adjoin_eq_ring_closure] at hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | hx
    · exact Subring.subset_closure (Or.inl ⟨c, (C.sectionsToFunctionField_appLE_ΓSpecIso hy₀ c).symm⟩)
    · refine (AddSubgroup.closure_le (Subring.closure _).toAddSubgroup).2 ?_ (hσt x)
      rintro _ ⟨h, hh, rfl⟩
      exact Subring.subset_closure (Or.inr ⟨h, Finset.mem_biUnion.2 ⟨x, hx, hh⟩, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The norm at `ζ̂_ρ` of a section `g` over an open set `V` that contains its centre is the valuation of `e⁻¹ g` at `ζ_ρ`. -/
theorem sectionValue_lift_gaussExtOf {V : Y.Opens} {y₀ : Y} (hy₀ : y₀ ∈ V) (g : Γ(Y, V))
    {ρ : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (hc : (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).centre ∈ V) :
    BethPoint.sectionValue V
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ hf) (C.gaussExtOf w ρ hρ)).toBethPoint g =
      ((C.gaussExtOf w ρ hρ).functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
        ((blowupFieldEquiv hΞ hf).symm (sectionsToFunctionField V y₀ hy₀ g)) : ℝ) := by
  rw [BethPoint.sectionValue_of_mem hc, C.seminorm_germ_lift_gaussExtOf hw hΞ hf hy₀ g hρ hc,
    C.gaussValue_of_mem (hw := hw) (hρ := hρ)]
end LinkFrame.CubeFrame

end Singularity
