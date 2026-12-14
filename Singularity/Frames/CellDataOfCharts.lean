/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrameCharts
import Singularity.Frames.CubeCells
import Singularity.Frames.CubeCentreLabel
import Singularity.Frames.StableCentreKept
import Singularity.Link.ModelRatio

/-!
# Cell data from charts at the centres

This file is part of item PC.9 of Statement P on issue #1432, for Step 4 of the proof of Theorem 7.12 (the cell decomposition) of Volume 10. Let `C` be a cube frame, `w` a valuative point of the link of its link frame, `Ξ₁` a stable ideal of `C` and `f : Y ⟶ X_S` the normalized blowup along `Ξ₁`. For a log radius `ρ` in the box write `ζ_ρ = γ(w, ρ)` for the Gauss point and `ζ̂_ρ` for its lift to the link of `Y`.

The point `ζ_ρ` is centred on the local ring at the centre of `ζ̂_ρ`, carried to `K(X_S)` along `e : K(X_S) ≅ K(Y)` (`CubeFrame.isCentredOn_centre_lift`). A germ `g` at the centre is `a / b` with `|b|_ζ ≠ 0` by `BethPoint.exists_mul_stalkMap_eq_of_isNormalizedBlowup` (Link/ModelRatio.lean), since the kernel point of `ζ_ρ` is off the support of `Ξ₁`: `|π|_ζ = e⁻¹ ≠ 0`. This local ring dominates the local ring at the centre of `ζ_ρ` (`CubeFrame.stalkRing_centre_le_map`).

Then `CubeFrame.exists_cellData_of_centreCharts` assembles cell data. The cells are a finite net of the box cut by the finite centre label of `exists_centreLabel` (Lemma 7.10), with the weights of the charts on the finitely many centres. Two inputs stay hypotheses: `hchart`, a kept chart on the local ring at each centre, with weights and one translation per coordinate, one of which moves `ζ_ρ` at radius `m` (supplied by the homogeneous chart step, T8b-hom), and `hcomp`, the decomposition `Σ_d J_d t^d = Ξ₁ (∏_v t_v)^n` (supplied by step T9).

## Main results

* `Singularity.LinkFrame.CubeFrame.isCentredOn_centre_lift`: `ζ_ρ` is centred on the carried local ring at the centre of its lift.
* `Singularity.LinkFrame.CubeFrame.stalkRing_centre_le_map`: that ring dominates the local ring at the centre of `ζ_ρ`.
* `Singularity.LinkFrame.CubeFrame.exists_cellData_of_centreCharts`: cell data from charts at the centres.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J : A.X.IdealSheafData} {Y : Scheme.{u}}
  {f : Y ⟶ A.X} [IsIntegral Y]

/-- A point `v` of `Y^beth` whose restriction to `X` has kernel point off the support of `J` restricts to a point centred on the carried local ring at the centre of `v`. -/
private theorem isCentredOn_map_stalkRing (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (v : BethPoint Y) (hξ : (v.comap f).kernelPoint ∉ (J.support : Set A.X)) :
    (v.comap f).IsCentredOn ((stalkRing v.centre).map (blowupFieldEquiv hJ hf).symm.toRingHom) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have key : ∀ q ∈ ((stalkRing v.centre).map (blowupFieldEquiv hJ hf).symm.toRingHom).toSubring,
      ∃ (g : Y.presheaf.stalk v.centre) (a b : A.X.presheaf.stalk (f v.centre)),
        0 < (v.comap f).seminorm b ∧ q * algebraMap _ _ b = algebraMap _ _ a ∧
          (v.comap f).seminorm a = v.seminorm g * (v.comap f).seminorm b ∧
            algebraMap _ Y.functionField g = blowupFieldEquiv hJ hf q := by
    intro q hq
    obtain ⟨g, hg⟩ := (mem_map_stalkRing_iff hJ hf _ q).1 hq
    obtain ⟨a, b, hb, hab⟩ :=
      BethPoint.exists_mul_stalkMap_eq_of_isNormalizedBlowup A.isIntegrallyClosed hf v hξ g
    refine ⟨g, a, b, lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hb),
      (blowupFieldEquiv hJ hf).injective ?_, ?_, hg⟩
    · rw [map_mul, blowupFieldEquiv_algebraMap, blowupFieldEquiv_algebraMap, ← hg, ← map_mul, hab]
    · change v.seminorm ((f.stalkMap v.centre).hom a) =
        v.seminorm g * v.seminorm ((f.stalkMap v.centre).hom b)
      rw [← hab, map_mul]
  refine ⟨fun q hq => ?_, fun q hq hu => ?_⟩
  · obtain ⟨g, a, b, hb, hqab, ha, -⟩ := key q hq
    exact ⟨a, b, hb, hqab, by rw [ha]; exact mul_le_mul_of_nonneg_right (v.le_one g) hb.le⟩
  obtain ⟨g, a, b, hb, hqab, ha, hg⟩ := key q hq
  refine ⟨v.seminorm g, (v.seminorm_lt_one_iff g).2 fun hgu => hu ?_, a, b, hb, hqab, ha.le⟩
  obtain ⟨g', hg'⟩ := hgu.exists_right_inv
  have hq' : (blowupFieldEquiv hJ hf).symm (algebraMap _ _ g') ∈
      ((stalkRing v.centre).map (blowupFieldEquiv hJ hf).symm.toRingHom).toSubring := by
    rw [mem_map_stalkRing_iff, RingEquiv.apply_symm_apply]
    exact ⟨g', rfl⟩
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hq'⟩, Subtype.ext ((blowupFieldEquiv hJ hf).injective ?_)⟩
  change blowupFieldEquiv hJ hf (q * _) = blowupFieldEquiv hJ hf 1
  rw [map_mul, RingEquiv.apply_symm_apply, ← hg, ← map_mul, hg', map_one, map_one]

end LinkFrame

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)
  {w : A.Link} {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X} {Ξ₁ : C.frame.X.IdealSheafData}
  (hΞ₁ : C.frame.IsStable Ξ₁) (hf : IsNormalizedBlowup f Ξ₁)

include hΞ₁ in
/-- The kernel point of a point of the link of `C` is off the support of a stable ideal: its support lies in that of `π`, and `|π| = e⁻¹ ≠ 0` (`LinkPoint.idealNorm_boundary`). -/
private theorem kernelPoint_notMem_support (u : C.frame.Link) :
    u.kernelPoint ∉ (Ξ₁.support : Set C.frame.X) := fun h => by
  have h0 : u.idealNorm C.frame.boundary = 0 :=
    (u.idealNorm_eq_zero_iff_kernelPoint_mem _).2 (hΞ₁.2.1 h)
  rw [u.idealNorm_boundary] at h0
  exact (Real.exp_pos _).ne' h0

/-- The Gauss point `γ(w, ρ)` depends only on the radii `ρ_v` for `v ∈ S`. -/
private theorem gaussExtOf_congr {ρ ρ' : Patching.Var → ℝ} (hρ : ρ ∈ cubeBox S)
    (hρ' : ρ' ∈ cubeBox S) (h : ∀ v ∈ S, ρ v = ρ' v) :
    C.gaussExtOf w ρ hρ = C.gaussExtOf w ρ' hρ' := by
  unfold gaussExtOf
  congr 1
  exact funext fun v => h v v.2

/-- **The Gauss point is centred on the local ring at the centre of its lift.** Let `ζ̂_ρ` be the lift of `ζ_ρ = γ(w, ρ)` to the normalized blowup `Y` along the stable ideal `Ξ₁`. Then `ζ_ρ` is centred on the local ring at the centre of `ζ̂_ρ`, carried to `K(X_S)`. -/
theorem isCentredOn_centre_lift (ρ : Patching.Var → ℝ) (hρ : ρ ∈ cubeBox S) :
    (C.gaussExtOf w ρ hρ).toBethPoint.IsCentredOn
      ((stalkRing (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf)
        (C.gaussExtOf w ρ hρ)).centre).map (blowupFieldEquiv hΞ₁ hf).symm.toRingHom) := by
  have key := isCentredOn_map_stalkRing hΞ₁ hf
    (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w ρ hρ)).toBethPoint
    (C.kernelPoint_notMem_support hΞ₁ (LinkPoint.comap f
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w ρ hρ))))
  rwa [← LinkPoint.comap_toBethPoint, LinkPoint.comap_lift] at key

/-- **The carried local ring at the centre of the lift dominates the local ring at the centre of `ζ_ρ`.** -/
theorem stalkRing_centre_le_map (ρ : Patching.Var → ℝ) (hρ : ρ ∈ cubeBox S) :
    stalkRing (C.gaussExtOf w ρ hρ).centre ≤
      (stalkRing (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf)
        (C.gaussExtOf w ρ hρ)).centre).map (blowupFieldEquiv hΞ₁ hf).symm.toRingHom := by
  have h := LinkPoint.comap_lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w ρ hρ)
  exact le_trans (congrArg (fun u : C.frame.Link => stalkRing u.centre) h).symm.le
    (stalkRing_le_map_blowupFieldEquiv hΞ₁ hf
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w ρ hρ)).centre)

/-- **Cell data from charts at the centres** (Step 4 of the proof of Theorem 7.12). Let `w` be valuative, `Q` a set of log radii in the box and `Ξ₁` a stable log refinement of `Ξ` on the region with normalized blowup `f : Y ⟶ X_S`. Let `hchart` give, at each `r ∈ Q`, a kept chart on the carried local ring at the centre of `ζ̂_r` with weights `e`, coordinates `ι(g) ∏_v t_v^(e_l)`, coordinates in weight spaces if the ring is homogeneous, and a translation `α_l` for each coordinate `l` such that at each `r' ∈ Q` with the same centre some `α_l` moves `ζ_r'` at radius `m`. Let `hcomp` give `Σ_d J_d t^d = Ξ₁ (∏_v t_v)^n`. Then there is cell data for `w` over `Q` with refined ideal `Ξ₁`, whose chart at each cell `γ` has as ring the carried local ring at the centre of `ζ̂_{r_γ}` on `Y`, together with the translations `α_{γ,l}` of the chart at `γ`, one of which moves `ζ_{r_γ}` at radius `m`. The cells are a finite net of `Q` cut by the centre label of `exists_centreLabel`, with `D = m^(-1/6)`. -/
theorem exists_cellData_of_centreCharts (hw : w.IsValuative) {Q : Set (Patching.Var → ℝ)}
    (hQ : Q ⊆ cubeBox S) {Ξ : C.frame.X.IdealSheafData}
    (hlog : IsLogRefinementOn C.cubeBoundary Ξ Ξ₁ C.Region) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hchart : ∀ r (hr : r ∈ Q), ∃ (Ch : RingChart C.frame.X.functionField) (e : Fin Ch.d → S → ℤ),
      Ch.ring = (stalkRing (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf)
        (C.gaussExtOf w r (hQ hr))).centre).map (blowupFieldEquiv hΞ₁ hf).symm.toRingHom ∧
      C.IsKeptChart Ch ∧ (∀ l, Ch.monomial l → e l = 0) ∧
      (∀ l, ¬ Ch.monomial l → ∃ g, Ch.coord l = C.ι g * ∏ v, C.coordFn v ^ e l v) ∧
      (C.IsHomogeneousRing Ch.ring → ∀ l, ∃ l', Ch.coord l ∈ C.frame.weight l') ∧
      ∃ α : Fin Ch.d → (C.frame.X.functionField →+* PowerSeries C.frame.X.functionField),
        (∀ l, Ch.IsTranslation l (α l)) ∧ ∀ r' (hr' : r' ∈ Q),
        (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w r' (hQ hr'))).centre =
          (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w r (hQ hr))).centre →
        ∃ l, (C.gaussExtOf w r' (hQ hr')).toBethPoint.MovesAt (α l) m)
    (hcomp : ∃ (E : Finset (S → ℕ)) (J : (S → ℕ) → A.X.IdealSheafData) (n : ℕ), E.Nonempty ∧
      (∀ d ∈ E, A.IsInvariant (J d)) ∧ (∀ d ∈ E, ((J d).support : Set A.X) ⊆ A.boundary.support) ∧
      (⨆ d ∈ E, (J d).comap C.proj *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v ^ d v})) =
        Ξ₁ * Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v}) ^ n) :
    ∃ CD : C.CellData w Q Ξ, CD.Ξ₁ = Ξ₁ ∧ (∀ γ, (CD.chart γ).ring =
      (stalkRing (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf)
        (C.gaussExtOf w (CD.r γ) (CD.r_bound γ))).centre).map
        (blowupFieldEquiv hΞ₁ hf).symm.toRingHom) ∧
      ∃ α : ∀ γ, Fin (CD.chart γ).d →
          (C.frame.X.functionField →+* PowerSeries C.frame.X.functionField),
        (∀ γ l, (CD.chart γ).IsTranslation l (α γ l)) ∧
        ∀ γ, ∃ l, (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt (α γ l) CD.m := by
  classical
  obtain ⟨Jset, J, n, hJne, hJinv, hJsupp, hsup⟩ := hcomp
  obtain ⟨κ, _, lab, hlab⟩ := C.exists_centreLabel hw hΞ₁ hf (LinkFrame.blowupChartCover hΞ₁ hf)
  -- Restrict radii to `S` and extend them by `0`.
  let res : (Patching.Var → ℝ) → S → ℝ := fun r v => r v
  let lab' : (S → ℝ) → κ := fun x => lab fun v => if h : v ∈ S then x ⟨v, h⟩ else 0
  have hcen : ∀ r (hr : r ∈ Q) r' (hr' : r' ∈ Q), lab' (res r) = lab' (res r') →
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w r (hQ hr))).centre =
        (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w r' (hQ hr'))).centre := by
    intro r hr r' hr' h
    have hext : ∀ r : Patching.Var → ℝ, ∀ v ∈ S, (if h : v ∈ S then res r ⟨v, h⟩ else 0) = r v :=
      fun r v hv => dite_eq_left hv
    have hb : ∀ r ∈ Q, (fun v => if h : v ∈ S then res r ⟨v, h⟩ else 0) ∈ cubeBox S :=
      fun r hr v hv => by simp only [hext r v hv]; exact hQ hr v hv
    have := hlab _ (hb r hr) _ (hb r' hr') h
    rwa [C.gaussExtOf_congr (hb r hr) (hQ hr) (hext r),
      C.gaussExtOf_congr (hb r' hr') (hQ hr') (hext r')] at this
  -- The finitely many labels of `Q`, each with a radius and a chart.
  let T := {x : κ // ∃ r ∈ Q, lab' (res r) = x}
  choose rT hrT using fun x : T => x.2
  choose Ch e hring hkept hmono hcoord hhom α hα hmove using fun x : T => hchart (rT x) (hrT x).1
  let E := (Set.finite_range fun p : Σ x : T, Fin (Ch x).d => e p.1 p.2).toFinset
  -- The constants `D = exp a` and `m D^3 = exp (log m / 2) < 1`.
  have hlogm := Real.log_neg hm0 hm1
  have ha : 0 < -Real.log m / 6 := by linarith
  have hbdd : Bornology.IsBounded (res '' Q) :=
    (Metric.isBounded_Icc (fun v : S => -(v : Patching.Var).bound) 0).subset (by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨fun v => (hQ hr v v.2).1, fun v => (hQ hr v v.2).2.le⟩)
  obtain ⟨Γ, hΓQ, hΓ⟩ := exists_finite_labelNet hbdd lab' (Set.toFinite _) E ha
  choose rc hrcQ hrc using fun γ : Γ => (Set.mem_image _ _ _).1 (hΓQ γ.2)
  have hxcγ : ∀ γ : Γ, lab' (res (rc γ)) = lab' γ := fun γ => congrArg lab' (hrc γ)
  let xc : Γ → T := fun γ => ⟨lab' γ, rc γ, hrcQ γ, hxcγ γ⟩
  have hxc : ∀ r (hr : r ∈ Q) (γ : Γ), lab' (res r) = lab' γ →
      (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf) (C.gaussExtOf w r (hQ hr))).centre =
        (LinkPoint.lift (C.frame.isModel_of_isStable hΞ₁ hf)
          (C.gaussExtOf w (rT (xc γ)) (hQ (hrT (xc γ)).1))).centre :=
    fun r hr γ h => hcen r hr _ (hrT (xc γ)).1 (h.trans (hrT (xc γ)).2.symm)
  refine ⟨{
    Ξ₁ := Ξ₁, isStable_Ξ₁ := hΞ₁, isLogRefinement := hlog, Cell := Γ, r := rc,
    r_bound := fun γ => hQ (hrcQ γ), r_mem := hrcQ, chart := fun γ => Ch (xc γ),
    chart_kept := fun γ => hkept _, chart_le := fun γ => ?_, chart_centre := fun γ => ?_,
    weight := fun γ => e (xc γ), weight_monomial := fun γ => hmono _,
    coord_eq := fun γ => hcoord _, coord_mem_weight := fun γ => hhom _,
    D := Real.exp (-Real.log m / 6), one_le_D := Real.one_le_exp ha.le, m := m, m_pos := hm0,
    m_mul_lt_one := ?_, witness := fun γ => (hmove _ _ (hrcQ γ) (hxc _ (hrcQ γ) γ (hxcγ γ))).imp
      fun l h => ⟨α _ l, hα _ l, h⟩,
    cover := fun r' hr' _ => ?_, Jset := Jset, Jset_nonempty := hJne, J := J,
    isInvariant_J := hJinv, support_J := hJsupp, n := n, sup_eq := hsup }, rfl, fun γ => ?_,
    fun γ => α (xc γ), fun γ => hα _, fun γ => hmove _ _ (hrcQ γ) (hxc _ (hrcQ γ) γ (hxcγ γ))⟩
  · rw [hring, ← hxc _ (hrcQ γ) γ (hxcγ γ)]
    exact C.stalkRing_centre_le_map hΞ₁ hf _ _
  · refine ⟨Y, inferInstance, f, hf, _, hring _, ?_⟩
    rw [hring, ← hxc _ (hrcQ γ) γ (hxcγ γ)]
    exact C.isCentredOn_centre_lift hΞ₁ hf _ _
  · calc m * Real.exp (-Real.log m / 6) ^ 3
        = Real.exp (Real.log m) * Real.exp (3 * (-Real.log m / 6)) := by
          rw [Real.exp_log hm0, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (Real.log m / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  · obtain ⟨γ, hγ, hlabγ, hsum⟩ := hΓ (res r') ⟨r', hr', rfl⟩
    refine ⟨⟨γ, hγ⟩, ?_, fun l => ?_⟩
    · rw [hring, ← hxc r' hr' ⟨γ, hγ⟩ hlabγ]
      exact C.isCentredOn_centre_lift hΞ₁ hf _ _
    have hs := hsum (e (xc ⟨γ, hγ⟩) l) ((Set.Finite.mem_toFinset _).2 ⟨⟨xc ⟨γ, hγ⟩, l⟩, rfl⟩)
    have h2 : ∀ v : S, rc ⟨γ, hγ⟩ v = γ v := fun v => congrFun (hrc ⟨γ, hγ⟩) v
    obtain ⟨hs1, hs2⟩ := abs_le.1 (by simpa only [h2] using hs :
      |∑ v, (e (xc ⟨γ, hγ⟩) l v : ℝ) * (r' v - rc ⟨γ, hγ⟩ v)| ≤ -Real.log m / 6)
    exact ⟨by rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith),
      Real.exp_le_exp.2 hs2⟩
  · exact (hring _).trans (congrArg (fun y => (stalkRing y).map _)
      (hxc _ (hrcQ γ) γ (hxcγ γ)).symm)

end LinkFrame.CubeFrame

end Singularity
