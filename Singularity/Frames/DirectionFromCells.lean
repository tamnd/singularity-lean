/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CellCopies
import Singularity.Frames.CellDataOfCharts
import Singularity.Frames.CubeNormalizedBlowup
import Singularity.Frames.DirectionCells
import Singularity.Valuation.SchemeCenter

/-!
# Direction data from cell data

This file is part of item PC.9 of Statement P on issue #1432 (Theorem 7.12 of Volume 10, the cell decomposition, Step 4). From cell data whose charts are the local rings at the centres of the lifts of the points `ζ_γ` to the normalized blowup along `Ξ₁`, it builds the cell charts `σ_γ` on the cube frame `C₁` of `CellData.exists_cellCopies` and the direction data of `CellData.exists_directionData`.

## Main results

* `LinkFrame.CubeFrame.CellData.exists_directionData_of_cells`: the direction data at `η₁ = γ(w, ρ₁)` with the cells and directions of the cell data.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S₁ : Finset Patching.Var} {C : A.CubeFrame S}
  {w : A.Link} {Q : Set (Patching.Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}

/-- On a separated integral scheme two points whose local rings are dominated by the same local subring of the function field are equal: a valuation ring over that subring is centred at both. -/
private theorem eq_of_stalkRing_le {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated] {x x' : X}
    {R : LocalSubring X.functionField} (hx : stalkRing x ≤ R) (hx' : stalkRing x' ≤ R) : x = x' := by
  obtain ⟨V, hV⟩ := R.exists_le_valuationSubring
  have key (z : X) (hz : stalkRing z ≤ R) : Scheme.IsCenter V z := by
    obtain ⟨h, _⟩ := hz.trans hV
    refine ⟨fun a => h ⟨a, rfl⟩, fun a ha => (V.valuation_lt_one_iff ⟨_, h ⟨a, rfl⟩⟩).1
      ((IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 ha ?_)⟩
    obtain ⟨⟨_, b, rfl⟩, hb⟩ := (isUnit_of_map_unit (Subring.inclusion h) ⟨_, a, rfl⟩ hu).exists_right_inv
    exact IsUnit.of_mul_eq_one (a := a) b (IsFractionRing.injective _ X.functionField
      (by simpa using congrArg Subtype.val hb))
  exact Scheme.eq_of_isCenter (key x hx) (key x' hx')

/-- `ι(g) ∏_i t_{e_i}^{n_i}` for an injective `e` is homogeneous, with exponent `n` extended by `0`. -/
private theorem exists_homogeneous {ι : Type*} [Fintype ι] (C₁ : A.CubeFrame S₁) {e : ι → S₁}
    (he : Function.Injective e) (g : A.X.functionField) (n : ι → ℤ) :
    ∃ (g' : A.X.functionField) (n' : S₁ → ℤ), C₁.ι g * ∏ i, C₁.coordFn (e i) ^ n i = C₁.ι g' *
      ∏ v, (C₁.frame.X.presheaf.germ ⊤ (genericPoint _) trivial (C₁.coord v) : _) ^ n' v :=
  ⟨g, Function.extend e n 0, congrArg (C₁.ι g * ·) (Fintype.prod_of_injective e he _ _
    (fun v hv => by rw [Function.extend_apply' _ _ _ hv, Pi.zero_apply, zpow_zero])
    fun i => by rw [he.extend_apply]; rfl)⟩

/-- The cell chart `σ` on `C₁` of a kept chart `Ch` of `C` whose ring is the local ring at the centre `y` of the lift of `ζ = p(u)`: its ring is the local ring at the centre `y₁` of the lift of `u` to the pullback `P` of the blowup along `q`, with coordinates `κ(ξ_j)`, flags of `Ch`, and the new coordinates `t_{ν_i}`, flag `false`. The projection to `Y` maps `y₁` to `y` (`LinkPoint.mem_tubeOver_iff`), so `κ` maps the ring of `Ch` into that of `σ`, by writing an element as `a/d` at the image of `y` in `X`. -/
private theorem exists_cellChart {T : Finset Patching.Var} {e : T ≃ S}
    {hbd : ∀ v, ((e v : S) : Patching.Var).bound = (v : Patching.Var).bound}
    {C₁ : A.CubeFrame S₁}
    {q : C₁.frame.X ⟶ C.frame.X} (hq : C₁.Restricts (C.relabel e hbd) q)
    {κ : C.frame.X.functionField →+* C₁.frame.X.functionField}
    (hκ : ∀ z (b : C.frame.X.presheaf.stalk (q z)),
      κ (algebraMap _ _ b) = algebraMap _ _ ((q.stalkMap z).hom b))
    (hκι : ∀ g, κ (C.ι g) = C₁.ι g) {cp : S → S₁} (hcp : Function.Injective cp)
    (hκt : ∀ b, κ (C.frame.X.presheaf.germ ⊤ (genericPoint _) trivial (C.coord b)) =
      C₁.coordFn (cp b)) {s : ℕ} (ν : Fin s → S₁) {J : C.frame.X.IdealSheafData}
    (hJ : C.frame.IsStable J) {Y : Scheme.{u}} [IsIntegral Y] {f : Y ⟶ C.frame.X}
    (hf : IsNormalizedBlowup f J) {Ch : RingChart C.frame.X.functionField} (hCh : C.IsKeptChart Ch)
    {u : C₁.frame.Link} {ζ : C.frame.Link} (hζ : restrictLink hq u = ζ)
    (hring : Ch.ring = (stalkRing (LinkPoint.lift (C.frame.isModel_of_isStable hJ hf) ζ).centre).map
      (blowupFieldEquiv hJ hf).symm.toRingHom) :
    ∃ (σ : RingChart C₁.frame.X.functionField) (eσ : Fin Ch.d → Fin σ.d),
      (∀ j, σ.coord (eσ j) = κ (Ch.coord j)) ∧ (∀ j, σ.monomial (eσ j) = Ch.monomial j) ∧
      (∀ j, j ∉ Set.range eσ → ∃ i, σ.coord j = C₁.coordFn (ν i)) ∧
      stalkRing u.centre ≤ σ.ring ∧ C₁.IsKeptChart σ := by
  have hJ₁ : C₁.frame.IsStable (J.comap q) := hq.isStable (stalkIdeal_comap J q) hJ
  have hf₁ : IsNormalizedBlowup (pullback.snd f q) (J.comap q) := isNormalizedBlowup_pullback_snd hq hf
  have := isIntegral_of_isNormalizedBlowup hJ₁ hf₁
  have := IsVariety.separated (f := C₁.frame.toBase)
  have : C₁.frame.X.IsSeparated := ⟨by rw [← terminal.comp_from C₁.frame.toBase]; infer_instance⟩
  have hP₁ := C₁.frame.isModel_of_isStable hJ₁ hf₁
  have hu : pullback.snd f q (LinkPoint.lift hP₁ u).centre = u.centre :=
    congrArg (·.centre) (LinkPoint.comap_lift hP₁ u)
  have h : ζ.toBethPoint =
      ((LinkPoint.lift hP₁ u).toBethPoint.comap (pullback.fst f q)).comap f := by
    rw [← BethPoint.comap_comp, pullback.condition, BethPoint.comap_comp, ← hζ]
    exact congrArg (fun v => (restrictLink hq v).toBethPoint) (LinkPoint.comap_lift hP₁ u).symm
  have h2 : LinkPoint.reduction (C.frame.isModel_of_isStable hJ hf) ζ =
      pullback.fst f q (LinkPoint.lift hP₁ u).centre := (LinkPoint.mem_tubeOver_iff _).1
    ⟨(LinkPoint.lift hP₁ u).toBethPoint.comap (pullback.fst f q), h ▸ BethPoint.liesOver_comap _ _, rfl⟩
  rw [← LinkPoint.reduction_eq_centre_lift, h2] at hring
  generalize (LinkPoint.lift hP₁ u).centre = y₁ at hu hring
  have hpt : f (pullback.fst f q y₁) = q (pullback.snd f q y₁) :=
    congrArg (fun φ : pullback f q ⟶ C.frame.X => φ y₁) pullback.condition
  have hle0 : stalkRing (q (pullback.snd f q y₁)) ≤ Ch.ring := by
    rw [hring, ← hpt]
    exact stalkRing_le_map_blowupFieldEquiv hJ hf _
  have hle := stalkRing_le_map_blowupFieldEquiv hJ₁ hf₁ y₁
  have hA : ∀ a : C.frame.X.presheaf.stalk ((pullback.fst f q ≫ f) y₁), blowupFieldEquiv hJ₁ hf₁
      (κ (algebraMap _ _ a)) = algebraMap _ _ (((pullback.fst f q).stalkMap y₁).hom
        ((f.stalkMap (pullback.fst f q y₁)).hom a)) := fun a => by
    suffices ∀ ρ, ρ = pullback.snd f q ≫ q → ∀ a : C.frame.X.presheaf.stalk (ρ y₁),
        blowupFieldEquiv hJ₁ hf₁ (κ (algebraMap _ _ a)) = algebraMap _ _ ((ρ.stalkMap y₁).hom a) from
      (this _ pullback.condition a).trans (by rw [Scheme.Hom.stalkMap_comp]; rfl)
    rintro ρ rfl a
    rw [Scheme.Hom.stalkMap_comp]
    exact (congrArg (blowupFieldEquiv hJ₁ hf₁) (hκ (pullback.snd f q y₁) a)).trans
      (blowupFieldEquiv_algebraMap hJ₁ hf₁ y₁ _)
  have hP3 : ∀ g ∈ Ch.ring.toSubring,
      κ g ∈ ((stalkRing y₁).map (blowupFieldEquiv hJ₁ hf₁).symm.toRingHom).toSubring := by
    intro g hg
    rw [hring, mem_map_stalkRing_iff] at hg
    obtain ⟨b, hb⟩ := hg
    obtain ⟨c, d, hd, rfl⟩ :=
      IsFractionRing.div_surjective (A := C.frame.X.presheaf.stalk (f (pullback.fst f q y₁))) g
    have hd0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := C.frame.X.functionField) hd
    have h1 : b * (f.stalkMap _).hom d = (f.stalkMap _).hom c := IsFractionRing.injective _ Y.functionField
      (by rw [map_mul, hb, ← blowupFieldEquiv_algebraMap hJ hf, ← blowupFieldEquiv_algebraMap hJ hf,
        ← map_mul, div_mul_cancel₀ _ hd0])
    rw [mem_map_stalkRing_iff]
    refine ⟨((pullback.fst f q).stalkMap y₁).hom b, mul_right_cancel₀
      ((map_ne_zero (blowupFieldEquiv hJ₁ hf₁)).2 ((map_ne_zero κ).2 hd0)) ?_⟩
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hd0]
    erw [hA, hA]
    rw [← map_mul, ← map_mul, h1]
  refine ⟨⟨(stalkRing y₁).map (blowupFieldEquiv hJ₁ hf₁).symm.toRingHom, Ch.d + s,
    Fin.append (κ ∘ Ch.coord) (C₁.coordFn ∘ ν), Fin.append Ch.monomial fun _ => false, fun i =>
      Fin.addCases (fun j => by rw [Fin.append_left]; exact hP3 _ (Ch.coord_mem j)) (fun i => by
        rw [Fin.append_right, Function.comp_apply, ← C₁.algebraMap_germ_coord (pullback.snd f q y₁)]
        exact LocalSubring.toSubring_mono hle ⟨_, rfl⟩) i⟩, Fin.castAdd s,
    fun j => Fin.append_left (κ ∘ Ch.coord) _ j,
    fun j => Fin.append_left Ch.monomial (fun _ => false) j, fun j hj => ?_, hu ▸ hle,
    ⟨_, hJ₁, _, inferInstance, _, hf₁, y₁, rfl⟩, fun i => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun j hj => absurd ⟨j, rfl⟩ hj) (fun i _ => ⟨i, Fin.append_right (κ ∘ Ch.coord) (C₁.coordFn ∘ ν) i⟩) j hj
  · refine Fin.addCases (fun j hj => ?_) (fun i hi => by simp at hi) i
    simp only [Fin.append_left, Function.comp_apply] at hj ⊢
    obtain ⟨h0, hk⟩ := hCh.2.1 j hj
    refine ⟨(map_ne_zero κ).2 h0, fun x hx a ha => ?_⟩
    obtain rfl := eq_of_stalkRing_le hx hle
    obtain ⟨b, -, hb'⟩ := C.frame.boundary_invertible (q (pullback.snd f q y₁))
    erw [hq.stalkIdeal_boundary, pullbackIdealAt, hb', Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨n, h, hh, hn⟩ := hk _ hle0 b (hb' ▸ Ideal.mem_span_singleton_self b)
    refine ⟨n, algebraMap _ _ c ^ n * κ h,
      mul_mem (pow_mem (LocalSubring.toSubring_mono hle ⟨c, rfl⟩) n) (hP3 h hh), ?_⟩
    erw [map_mul, mul_pow, ← hκ]
    rw [← map_pow κ, hn, map_mul, mul_assoc]
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
    · obtain ⟨g, n, hg⟩ := hCh.2.2 j
      rw [hg, map_mul, hκι, map_prod]
      simp only [map_zpow₀, hκt]
      exact exists_homogeneous C₁ hcp g n
    · simpa using exists_homogeneous C₁ (Function.injective_of_subsingleton fun _ : Unit => ν i) 1 1

/-- **Direction data from cell data** (Theorem 7.12 of Volume 10, Step 4). Let `CD` be cell data for `C` and `f : Y ⟶ X_S` the normalized blowup along its stable ideal `Ξ₁`, such that the chart of each cell `γ` has as ring the local ring at the centre of the lift of `ζ_γ = γ(w, r_γ)` to `Y`. Let `α_{γ,l}` be translations of the cell charts, one of which moves `ζ_γ` at radius `m` for each `γ`, and let `γ₀` be a cell. Then there are a cube frame `C₁` on `S₁`, injective copies `cp_γ : S → S₁` with log radii `ρ₁(cp_γ b) = r_γ(b)`, maps `κ_γ` of function fields with `κ_γ ∘ ι = ι₁` and `κ_γ(t_b) = t_{cp_γ b}`, and direction data at `η₁ = γ(w, ρ₁)` with the cells and directions of `CD`, whose translations extend `κ_γ* α_{γ,l}` and fix the coordinates outside the copies, with `D` of `CD`, the genuine directions moving `ζ_γ` at radius `m`, and chart `C♯` the cell chart of `γ₀`. The cell chart `σ_γ` has as ring the local ring at the centre of the lift of `η₁` to the pullback of `Y` along the restriction `q_γ`, and coordinates `κ_γ(ξ_j)` with the flags of the cell chart and the new variables `t_ν` with flag `false`: a monomial coordinate of a kept chart must divide a power of the frame boundary `π`, which `t_ν` does not, since the frame boundary is that of the base and not the cube boundary. The data come from `CellData.exists_cellCopies` and `CellData.exists_directionData`. -/
theorem CellData.exists_directionData_of_cells (CD : C.CellData w Q Ξ) {Y : Scheme.{u}}
    [IsIntegral Y] {f : Y ⟶ C.frame.X} (hf : IsNormalizedBlowup f CD.Ξ₁)
    (hlift : ∀ γ, (CD.chart γ).ring = (stalkRing (LinkPoint.lift (C.frame.isModel_of_isStable
      CD.isStable_Ξ₁ hf) (C.gaussExtOf w (CD.r γ) (CD.r_bound γ))).centre).map
      (blowupFieldEquiv CD.isStable_Ξ₁ hf).symm.toRingHom)
    (α : ∀ γ, Fin (CD.chart γ).d →
      (C.frame.X.functionField →+* PowerSeries C.frame.X.functionField))
    (hα : ∀ γ l, (CD.chart γ).IsTranslation l (α γ l))
    (hmove : ∀ γ, ∃ l,
      (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt (α γ l) CD.m) (γ₀ : CD.Cell) :
    ∃ (S₁ : Finset Patching.Var) (C₁ : A.CubeFrame S₁) (cp : CD.Cell → S → S₁) (ρ₁ : Patching.Var → ℝ)
      (hρ₁ : ∀ v ∈ S₁, -v.bound ≤ ρ₁ v ∧ ρ₁ v < 0)
      (κ : CD.Cell → (C.frame.X.functionField →+* C₁.frame.X.functionField))
      (DD : C₁.DirectionData w ρ₁ hρ₁) (eC : CD.Cell ≃ DD.Cell)
      (eD : ∀ γ, Fin (CD.chart γ).d ≃ DD.Dir (eC γ)),
      (∀ γ, Function.Injective (cp γ)) ∧ (∀ γ b, ρ₁ (cp γ b) = CD.r γ b) ∧
      (∀ γ, (κ γ).comp C.ι = C₁.ι) ∧ (∀ γ b, κ γ (C.coordFn b) = C₁.coordFn (cp γ b)) ∧
      (∀ γ l g, DD.α (eC γ) (eD γ l) (κ γ g) = PowerSeries.map (κ γ) (α γ l g)) ∧
      (∀ γ l v, v ∉ Set.range (cp γ) →
        DD.α (eC γ) (eD γ l) (C₁.coordFn v) = PowerSeries.C (C₁.coordFn v)) ∧
      DD.D = CD.D ∧
      (∀ γ l, DD.genuine (eC γ) (eD γ l) → ∃ β, (CD.chart γ).IsTranslation l β ∧
        (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt β CD.m) ∧
      DD.sharp = DD.cell (eC γ₀) := by
  obtain ⟨S₁, C₁, cp, ρ₁, T, e, hb, q, κ, s, ν, hρ₁, hq, hκ, hκι, hκt, hcp, hρcp, hρ, hν, hνS, hS',
    hcpν⟩ := CD.exists_cellCopies
  have hres (γ) : restrictLink (hq γ) (C₁.gaussExtOf w ρ₁ hρ₁) =
      C.gaussExtOf w (CD.r γ) (CD.r_bound γ) := by
    obtain ⟨hTS, -⟩ := id (hq γ)
    exact ((hq γ).restrictLink_gaussExtOf w hρ₁ (fun v hv => hρ₁ v (hTS hv))
      fun _ _ => rfl).trans (relabel_gaussExtOf (e γ) (hb γ) w _ (CD.r_bound γ) (hρ γ))
  have h (γ) := exists_cellChart (hq γ) (fun z b => DFunLike.congr_fun (hκ γ z) b)
    (fun g => DFunLike.congr_fun (hκι γ) g) (hcp γ) (hκt γ) (ν γ) CD.isStable_Ξ₁ hf
    (CD.chart_kept γ) (hres γ) (hlift γ)
  choose σ eσ hcoord hmono hσν hσ_le hσ_kept using h
  obtain ⟨ϖ, -, hϖ⟩ := C₁.cubeBoundary_invertible (C₁.gaussExtOf w ρ₁ hρ₁).centre
  obtain ⟨DD, eC, eD, h1, h2, h3, h4⟩ := CD.exists_directionData T e hb q hq κ hκ s ν hν hνS hS'
    hρ σ eσ hcoord hmono hσν hσ_le hσ_kept ϖ (by rw [hϖ]) (σ γ₀) (hσ_le γ₀) (hσ_kept γ₀) α hα
    hmove cp hcpν
  exact ⟨S₁, C₁, cp, ρ₁, hρ₁, κ,
    { DD with sharp := DD.cell (eC γ₀), sharp_le := DD.cell_le _, sharp_kept := DD.cell_kept _ },
    eC, eD, hcp, hρcp, hκι, hκt, h1, h2, h3, h4, rfl⟩

end LinkFrame.CubeFrame

end Singularity
