/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Singularity.Statements.FramePatching
import Singularity.Statements.GlobalR
import Singularity.Patching.Main

/-!
# Global property (R) from the patching system of a frame

This file proves Proposition 11.3.6 (global property (R) from P1 to P8 and the abstract patching theorem) and the P8 part of Proposition 11.4.1 (P8 at a point where (R1) holds; P4 is in `Singularity.Frames.LocalBox`) for the patching system of a link frame.

## Main results

* `BethPoint.le_norm` and `BethPoint.norm_le`: the norm of an ideal bounds the seminorm of its elements, and is the least such bound.
* `LinkFrame.stalkIdeal_boundary_le_radical`: the boundary lies in the radical of every stable ideal, at every point.
* `LinkFrame.idealNorm_pos`: a stable ideal has positive norm at every point of the link.
* `LinkFrame.FrameSystem.link_mem_levelFibre`: the level fibres of `L_∅` lie in the level fibres of the link.
* `LinkFrame.FrameSystem.chartsNearFibreAt`: (R1) at a point gives P8 there (Proposition 11.4.1).
* `LinkFrame.FrameSystem.hasGlobalR`: P1 to P8 and the abstract patching theorem give global property (R) (Proposition 11.3.6).

## The proofs

A stable ideal `J` has support inside the support of `π`, so `π` lies in the radical of `J`. At a point `w` of the link `|π|_w = e⁻¹ > 0`, so some germ `f` of `π` has `|f|_w > 0`, a power of `f` lies in `J`, and `|J|_w > 0`. So `log |a|_w - log |b|_w ≤ log x` is `|a|_w ≤ x |b|_w`, which turns the region of Definition 11.1.9 into the region of Theorem 10.2.1. Proposition 11.3.6 then applies the abstract patching theorem, Theorem 10.2.1, which is `Patching.abstractPatchingTheorem`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry Topology

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}}

/-- An element of an ideal has seminorm at most the norm of the ideal. -/
theorem le_norm (w : BethPoint X) {I : Ideal (X.presheaf.stalk w.centre)} {f} (hf : f ∈ I) :
    w.seminorm f ≤ w.norm I :=
  le_ciSup (f := fun g : I => w.seminorm g) ⟨1, by rintro _ ⟨g, rfl⟩; exact w.le_one g⟩ ⟨f, hf⟩

/-- The norm of an ideal is at most every bound of the seminorm on the ideal. -/
theorem norm_le (w : BethPoint X) {I : Ideal (X.presheaf.stalk w.centre)} {c : ℝ}
    (h : ∀ f ∈ I, w.seminorm f ≤ c) : w.norm I ≤ c :=
  ciSup_le fun g => h g g.2

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {md : DomMode} {A : LinkFrame.{u} k md}

/-- The boundary lies in the radical of a stable ideal, at every point: the support of a stable ideal lies in the support of the boundary. -/
theorem stalkIdeal_boundary_le_radical {J : A.X.IdealSheafData} (hJ : A.IsStable J) (z : A.X) :
    stalkIdeal A.boundary z ≤ (stalkIdeal J z).radical := by
  have hle : A.boundary ≤ J.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl).trans
      (Scheme.IdealSheafData.vanishingIdeal_antimono hJ.2.1)
  refine iSup₂_le fun U hU => Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  obtain ⟨m, hm⟩ : a ∈ (J.ideal U).radical := hle U ha
  refine ⟨m, ?_⟩
  rw [← map_pow]
  exact map_ideal_le_stalkIdeal J U hU (Ideal.mem_map_of_mem _ hm)

/-- A stable ideal has positive norm at every point of the link. -/
theorem idealNorm_pos {J : A.X.IdealSheafData} (hJ : A.IsStable J) (w : A.Link) :
    0 < w.idealNorm J := by
  obtain ⟨f, hf, hpos⟩ : ∃ f ∈ stalkIdeal A.boundary w.centre, 0 < w.seminorm f := by
    by_contra! h
    have h1 := w.idealNorm_boundary
    have h2 : w.idealNorm A.boundary ≤ 0 := w.toBethPoint.norm_le h
    linarith [Real.exp_pos (-1)]
  obtain ⟨m, hm⟩ := stalkIdeal_boundary_le_radical hJ w.centre hf
  calc 0 < w.seminorm f ^ m := pow_pos hpos m
    _ = w.seminorm (f ^ m) := (map_pow _ _ _).symm
    _ ≤ w.idealNorm J := w.toBethPoint.le_norm hm

namespace FrameSystem

variable {p : ℕ} (G : A.FrameSystem p)

/-- The function `log |J|` on `L_∅` is a log function for a stable ideal `J`. -/
theorem log_mem_Φ {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    (fun z => Real.log ((G.link z).idealNorm J)) ∈ G.sys.Φ ∅ :=
  (G.mem_Φ_iff _).mpr ⟨1, J, one_pos, hJ, by simp⟩

/-- A point in the level fibre of `z` in `L_∅` lies in the level fibre of the image of `z` in the link: the functions `log |J|` are log functions, and the norms of stable ideals are positive. -/
theorem link_mem_levelFibre {z z' : G.sys.L ∅} (h : z' ∈ G.sys.levelFibre z) :
    G.link z' ∈ A.levelFibre (G.link z) := fun _ hJ =>
  Real.log_injOn_pos (idealNorm_pos hJ _) (idealNorm_pos hJ _) (h _ (G.log_mem_Φ hJ))

/-- A model `I` sees `q log |J|` at `z` if and only if `I ▷ J` at the image of `z`. -/
theorem vis_smul_eq (s : G.sys.M ∅) (q : ℚ) (hq : 0 < q) {J : A.X.IdealSheafData}
    (hJ : A.IsStable J) :
    G.sys.Vis s (fun z => (q : ℝ) * Real.log ((G.link z).idealNorm J)) =
      {z | ControlsAt p A.boundary (G.ideal s) J (G.link z).toBethPoint} :=
  (G.sys.vis_smul s q hq (G.log_mem_Φ hJ)).trans (G.vis_eq s J hJ)

/-- Proposition 11.4.1, P8: (R1) at the image of `z` in the link gives P8 at `z`. For `f = q log |J|`, (R1) gives a stable ideal `I` and an open set `N` around the level fibre with `I ▷ J` on `N`, and `I` sees `f` on `N` by (V2). -/
theorem chartsNearFibreAt {z : G.sys.L ∅}
    (h : ∀ J : A.X.IdealSheafData, A.IsStable J →
      ∃ I : A.X.IdealSheafData, A.IsStable I ∧ ∃ N : Set A.Link, IsOpen N ∧
        A.levelFibre (G.link z) ⊆ N ∧ ∀ w' ∈ N, ControlsAt p A.boundary I J w'.toBethPoint) :
    G.sys.ChartsNearFibreAt z := by
  intro f hf
  obtain ⟨q, J, hq, hJ, rfl⟩ := (G.mem_Φ_iff f).mp hf
  obtain ⟨I, hI, N, hN, hfib, hctl⟩ := h J hJ
  obtain ⟨s, rfl⟩ := G.exists_ideal I hI
  refine ⟨s, fun z' hz' => interior_mono (s := G.link ⁻¹' N) (fun y hy => ?_) ?_⟩
  · rw [G.vis_smul_eq s q hq hJ]
    exact hctl _ hy
  · rw [(hN.preimage G.link.continuous).interior_eq]
    exact hfib (G.link_mem_levelFibre hz')

/-- Proposition 11.4.1, P8: property (R) at the image of `z` in the link gives P8 at `z`. Only (R1) is used. -/
theorem chartsNearFibreAt_of_hasPropertyRAt {z : G.sys.L ∅} (h : A.HasPropertyRAt p (G.link z)) :
    G.sys.ChartsNearFibreAt z :=
  G.chartsNearFibreAt h.chartNearFibre

/-- At a point of `L_∅`, `log |a| - log |b| ≤ log y` if and only if `|a| ≤ y |b|`, for stable ideals `a`, `b` and `y > 0`. -/
theorem log_sub_log_le_iff {a b : A.X.IdealSheafData} (ha : A.IsStable a) (hb : A.IsStable b)
    {y : ℝ} (hy : 0 < y) (w : A.Link) :
    Real.log (w.idealNorm a) - Real.log (w.idealNorm b) ≤ Real.log y ↔
      w.idealNorm a ≤ y * w.idealNorm b := by
  have hpa := idealNorm_pos ha w
  have hpb := idealNorm_pos hb w
  rw [sub_le_iff_le_add, ← Real.log_mul hy.ne' hpb.ne',
    Real.log_le_log_iff hpa (mul_pos hy hpb)]

/-- Proposition 11.3.6: if the patching system of `A` satisfies P1 to P8, then `A` has global property (R), by the abstract patching theorem (Theorem 10.2.1). Take `λ = log |J|`, `α = log |a|`, `β = log |b|`, the model `I₀` and the thresholds `log x' < log x`. The theorem gives a model `I` that sees `λ` everywhere, that is `I ▷ J` everywhere, and that matches `I₀` on a neighbourhood of `{α - β ≤ log x'}`, that is `I ∼ I₀` there. -/
theorem hasGlobalR {D : ℕ} (hG : G.sys.Hypotheses D) : A.HasGlobalR p := by
  intro J a b I₀ hJ ha hb hI₀ x' x hx' hxx' hcov
  obtain ⟨s₀, rfl⟩ := G.exists_ideal I₀ hI₀
  have hreg : ∀ y : ℝ, 0 < y → {z | Real.log ((G.link z).idealNorm a) -
      Real.log ((G.link z).idealNorm b) ≤ Real.log y} =
        G.link ⁻¹' {w | w.idealNorm a ≤ y * w.idealNorm b} := fun y hy => by
    ext z
    exact log_sub_log_le_iff ha hb hy (G.link z)
  have hsub : {z | Real.log ((G.link z).idealNorm a) - Real.log ((G.link z).idealNorm b) ≤
      Real.log x} ⊆ interior (G.sys.Vis s₀ fun z => Real.log ((G.link z).idealNorm J)) ∩
        interior (G.sys.Vis s₀ fun z => Real.log ((G.link z).idealNorm a)) ∩
        interior (G.sys.Vis s₀ fun z => Real.log ((G.link z).idealNorm b)) := by
    rw [hreg x (hx'.trans hxx')]
    intro z hz
    have hN : G.link ⁻¹' {w' | ControlsAt p A.boundary (G.ideal s₀) J w'.toBethPoint ∧
        ControlsAt p A.boundary (G.ideal s₀) a w'.toBethPoint ∧
          ControlsAt p A.boundary (G.ideal s₀) b w'.toBethPoint} ∈ 𝓝 z :=
      G.link.continuous.continuousAt.preimage_mem_nhds (hcov _ hz)
    rw [G.vis_eq s₀ J hJ, G.vis_eq s₀ a ha, G.vis_eq s₀ b hb]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hN ?_)
    exacts [fun y hy => hy.1, fun y hy => hy.2.1, fun y hy => hy.2.2]
  obtain ⟨s, hs, hmt⟩ := Patching.abstractPatchingTheorem.{u, u} G.sys D hG _ _ _ (G.log_mem_Φ hJ) (G.log_mem_Φ ha) (G.log_mem_Φ hb)
    (Real.log x') (Real.log x) (Real.log_lt_log hx' hxx') s₀ hsub
  rw [hreg x' hx'] at hmt
  refine ⟨G.ideal s, G.isStable_ideal s, fun w => ?_, G.link.symm ⁻¹' interior (G.sys.Mt s s₀),
    isOpen_interior.preimage G.link.symm.continuous, fun w hw => ?_, fun w hw => ?_⟩
  · have h := Set.mem_univ (G.link.symm w)
    rw [← hs, G.vis_eq s J hJ] at h
    simpa [IsEquivalentAt] using h
  · exact hmt (by simpa using hw)
  · have h := interior_subset hw
    have hl : ∀ t : G.sys.M ∅, G.sys.logFn t = fun z => Real.log ((G.link z).idealNorm (G.ideal t)) :=
      fun t => funext (G.logFn_eq t)
    rw [Patching.PatchingSystem.Mt, hl, hl, G.vis_eq s _ (G.isStable_ideal s₀),
      G.vis_eq s₀ _ (G.isStable_ideal s)] at h
    simpa [IsEquivalentAt] using h

end FrameSystem

namespace CubeFrame

variable {S : Finset Patching.Var}

/-- The cube frame reads an old flow at `z` only if `A` reads it at the projection of `z`. -/
theorem inDom_old (C : A.CubeFrame S) (i : Fin A.chainLength) {z : C.frame.X}
    (h : InDom C.frame.flowDomain (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i)) z md) :
    InDom A.flowDomain i (C.proj z) md := by
  cases md
  · trivial
  · exact (Set.ext_iff.1 (C.domain_map rfl i) z).1 h

/-- The cube frame reads an old flow at `z` if `A` reads it at the projection of `z`. -/
theorem inDom_old' (C : A.CubeFrame S) (i : Fin A.chainLength) {z : C.frame.X}
    (h : InDom A.flowDomain i (C.proj z) md) :
    InDom C.frame.flowDomain (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i)) z md := by
  cases md
  · trivial
  · exact (Set.ext_iff.1 (C.domain_map rfl i) z).2 h

end CubeFrame

end LinkFrame

end Singularity
