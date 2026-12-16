/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeModelCentre
import Singularity.Frames.CellDataOfCharts
import Singularity.Frames.DirectionConclusion

/-!
# Cube models from the direction conclusion

This file is part of item PC.7e of Statement P on issue #1432 (Volume 10, Steps 3 and 4 of Proposition 14.19). Let `C` be a cube frame of `A` for `S` with cell data `CD`, and let `DD` be direction data at `η₁ = C₁.gaussExtOf w ρ₁` on a copy cube `C₁` for `S₁`, with a direction conclusion `DC`. Let `C'` be a cube frame for `S'`, with `κ₁ : K_{C₁} → K'` keeping the coordinates, new variables `ν` and log radii `ρ'`.

* `CellData.copyModelIdeal`: the ideal `s' = J₀ ∏_{d ∈ Jset} K_d ∏_γ q_γ^* Ξ₁ ∏_v ((u_v) + π^(N_v)) · ∏_{b ∈ B0} ((u_b) + (h))` of Step 3 on `C'`, stable when its factors are (`CellData.isStable_copyModelIdeal`).
* `DirectionConclusion.Step4Output`: the output of Step 4, an open input. It asks for a stable ideal `I` of `C'` and the centre `y` of `η' = C'.gaussExtOf w ρ'` on a normalized blowup along `I`, at which `s'` is invertible, `𝒪_y` is log regular, and the rescaled flows of the direction conclusion preserve `𝒪_y`, act on the boundary sections of `p = ϖ ∏ u` by unit multiples, and move `𝒪_y` visibly on the visible set. The direction conclusion of the frames (`DirectionConclusion.chart`) gives these at the Gauss centre of `η'` rather than at `y`, without regularity and without a power of `p` among the generators, so this step is left as a hypothesis here.
* `CubeFrame.flow_comp_eq_map`: the chain of `C'` keeps the image of `K_C` under a map sending `t_b` to `u_{cp b}` with `cp` injective.
* `CellData.exists_isCubeModel`: Step 4 output gives a cube model (Definition 14.13).

Joint model (all hypotheses of `CellData.exists_isCubeModel` at once). Let `k = ℚ`, `A = 𝔸⁶` on `z₁, z₂, u₀, u₁, u₂, y` with boundary `z₁` and `w` centred at the origin, `S = {a}` with `N_a = 2` and one cell with `r_a = -1/2`, chart `(z₁, y)` with `z₁` monomial, `α` the translations `z₁ ↦ z₁ + z₁ X` and `y ↦ y + X`. Take `S₁ = {a₁}` with `cp a = a₁`, `ρ₁ a₁ = -1/2`, `DD` with the one cell chart `(z₁, y, t_{a₁})` and `DD.α` the same translations fixing `t_{a₁}`, `DC` with `s = 1`, `c₁ = e^(-1/4)`, `ℓ = b₁`, `F` the direction `y`. Let `S' = {a₁, b₁}` with `N_{b₁} = 3`, `ρ' b₁ = -1/4`, `ϖ = z₁`, `J₀ = Ξ₁ = K_0 = (z₁)`. The ideal `I = s' (y, t_{b₁}, z₁³)` is stable, `s'` is invertible on its normalized blowup, the centre of `η'` has local ring the localization at the origin of `ℚ[z₂, u₀, u₁, u₂, y/t_{b₁}]` tensored with the toric ring `ℚ[z₁, t_{a₁}, t_{b₁}, z₁²/t_{a₁}, z₁³/t_{b₁}]`, which is log regular for `z₁ t_{a₁} t_{b₁}`, and the rescaled flow `y/t_{b₁} ↦ y/t_{b₁} + X` fixes the boundary sections and moves the ring visibly. The same data work over `𝔽_p` for every prime `p`, `p = 2` included.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S₁ S' : Finset Patching.Var}
  {C : A.CubeFrame S} {w : A.Link} {Q : Set (Patching.Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}

/-- The ideal `s' = s · ∏_{b ∈ B0} ((u_b) + (h))` of Step 3 of Proposition 14.19 on the cube frame `C'`, with `s` the ideal of Step 1 (`CellData.modelIdeal`) along the maps `q γ`. -/
noncomputable def CellData.copyModelIdeal (CD : C.CellData w Q Ξ) (J₀ : A.X.IdealSheafData)
    (C' : A.CubeFrame S') (q : CD.Cell → (C'.frame.X ⟶ C.frame.X)) (a : ℕ) (e : S' → ℕ)
    (B0 : Finset S') : C'.frame.X.IdealSheafData :=
  CD.modelIdeal J₀ C' q * C'.copyBallIdeal a e B0

/-- The ideal `s'` is stable when `J₀`, the closure pieces and the ideals `q_γ^* Ξ₁` are. -/
theorem CellData.isStable_copyModelIdeal (CD : C.CellData w Q Ξ) {J₀ : A.X.IdealSheafData}
    {C' : A.CubeFrame S'} {q : CD.Cell → (C'.frame.X ⟶ C.frame.X)} (a : ℕ) (e : S' → ℕ)
    (B0 : Finset S') (hJ₀ : A.IsStable J₀) (hK : ∀ d ∈ CD.Jset, A.IsStable (CD.piece d))
    (hq : ∀ γ, C'.frame.IsStable (CD.Ξ₁.comap (q γ))) :
    C'.frame.IsStable (CD.copyModelIdeal J₀ C' q a e B0) :=
  (CD.isStable_modelIdeal J₀ C' q hJ₀ hK hq).mul (C'.isStable_copyBallIdeal a e B0)

/-- **The chain of `C'` keeps `κ(K_C)`.** Let `κ : K_C → K'` extend `ι` and send each `t_b` to `u_{cp b}`, with `cp` injective. Every flow of the chain of `C'` restricts along `κ` to a map `K_C → K_C⟦X⟧`: a flow of `A` extended to `C` for the flows of `A`, the translation of `t_b` for the translation of `u_{cp b}`, and the constant map for the other translations. -/
theorem flow_comp_eq_map (C : A.CubeFrame S) (C' : A.CubeFrame S')
    {κ : C.frame.X.functionField →+* C'.frame.X.functionField} {cp : S → S'}
    (hcp : Function.Injective cp) (hι : κ.comp C.ι = C'.ι)
    (ht : ∀ b, κ (C.coordFn b) = C'.coordFn (cp b)) (j : Fin C'.frame.chainLength) :
    ∃ φ : C.frame.X.functionField →+* PowerSeries C.frame.X.functionField,
      (C'.frame.flow j).comp κ = (PowerSeries.map κ).comp φ := by
  have hιg (g : A.X.functionField) : κ (C.ι g) = C'.ι g := DFunLike.congr_fun hι g
  have ht' : ∀ b, κ (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord b)) =
      C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord (cp b)) := ht
  obtain ⟨j, rfl⟩ : ∃ j', Fin.cast C'.chainLength_eq.symm j' = j :=
    ⟨Fin.cast C'.chainLength_eq j, by simp⟩
  induction j using Fin.addCases with
  | left i =>
    refine ⟨C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i)),
      RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top ?_⟩
    rintro _ (⟨g, rfl⟩ | ⟨b, rfl⟩) <;> simp only [RingHom.comp_apply]
    · rw [hιg, C'.flow_map, C.flow_map, ← RingHom.comp_apply (PowerSeries.map κ),
        ← PowerSeries.map_comp, hι]
    · rw [ht', C'.flow_coord, C.flow_coord, PowerSeries.map_C, ht']
  | right m =>
    obtain ⟨v, rfl⟩ := C'.order.surjective m
    by_cases hv : v ∈ Set.range cp
    · obtain ⟨b, rfl⟩ := hv
      refine ⟨C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order b))),
        RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top ?_⟩
      rintro _ (⟨g, rfl⟩ | ⟨b', rfl⟩) <;> simp only [RingHom.comp_apply]
      · rw [hιg, C'.translation_map, C.translation_map, PowerSeries.map_C, hιg]
      · rw [ht', C'.translation_coord, C.translation_coord, map_add, PowerSeries.map_C, ht']
        by_cases h : b' = b
        · simp [h]
        · simp [h, hcp.ne h]
    · refine ⟨PowerSeries.C, RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top ?_⟩
      rintro _ (⟨g, rfl⟩ | ⟨b, rfl⟩) <;> simp only [RingHom.comp_apply]
      · rw [hιg, C'.translation_map, PowerSeries.map_C, hιg]
      · rw [ht', C'.translation_coord, PowerSeries.map_C, ht']
        split_ifs with h
        · exact absurd ⟨b, h⟩ hv
        · rw [add_zero]

variable {ρ₁ : Patching.Var → ℝ} {hρ₁ : ∀ v ∈ S₁, -v.bound ≤ ρ₁ v ∧ ρ₁ v < 0}
  {C₁ : A.CubeFrame S₁} {DD : C₁.DirectionData w ρ₁ hρ₁}

/-- **The output of Step 4 of Proposition 14.19**, an open input of item PC.7e. Let `DC` be a direction conclusion for the direction data `DD` on the copy cube `C₁`, `C'` a cube frame for `S'` with `κ₁ : K_{C₁} → K'`, new variables `ν`, log radii `ρ'`, a boundary section `ϖ` of `A` at the centre of `w`, and `s'` an ideal of `C'`. There are a stable ideal `I` of `C'` and a normalized blowup `f` along `I`, with `y` the centre of the lift of `η' = C'.gaussExtOf w ρ'`, such that:
* the inverse image of `s'` at `y` is principal and nonzero;
* `𝒪_y` is log regular for the boundary of `C'`;
* for every direction `l` and every `α_U : K' → K'⟦X⟧` extending `κ₁* α_l` and fixing the new variables, the rescaled flow `β = α_U(u_{ν(ℓ l)} X)` preserves `𝒪_y`, sends each boundary section `b` of `p = ϖ ∏ u` to `b U` with `U` over `𝒪_y` and `U(0) = 1`, and moves `𝒪_y` visibly relative to these sections when `l ∈ F`.

Inhabitant: the joint model of this file, with `I = s' (y, t_{b₁}, z₁³)`. The visibility clause binds: for `I = s'` the coefficient of `X` in `β(y)` is `t_{b₁}`, not a unit, and no boundary section moves. -/
def DirectionConclusion.Step4Output (DC : DirectionConclusion DD) (C' : A.CubeFrame S')
    (κ₁ : C₁.frame.X.functionField →+* C'.frame.X.functionField) (ν : Fin DC.s → S')
    (ρ' : Patching.Var → ℝ) (hρ' : ∀ v ∈ S', -v.bound ≤ ρ' v ∧ ρ' v < 0)
    (ϖ : A.X.presheaf.stalk w.centre) (s' : C'.frame.X.IdealSheafData) : Prop :=
  ∃ (I : C'.frame.X.IdealSheafData) (hI : C'.frame.IsStable I) (Y : Scheme.{u}) (_ : IsIntegral Y)
    (f : Y ⟶ C'.frame.X) (hf : IsNormalizedBlowup f I),
    let y := (LinkPoint.lift (C'.frame.isModel_of_isStable hI hf) (C'.gaussExtOf w ρ' hρ')).centre
    let Oz := (stalkRing y).map (blowupFieldEquiv hI hf).symm.toRingHom
    let p := C'.ι (algebraMap (A.X.presheaf.stalk w.centre) A.X.functionField ϖ) *
      ∏ v, C'.coordFn v
    (pullbackIdealAt f s' y).IsPrincipal ∧ pullbackIdealAt f s' y ≠ ⊥ ∧
    IsLogRegular (Y.presheaf.stalk y) (pullbackIdealAt f C'.cubeBoundary y) ∧
    ∀ (l : Σ γ, DD.Dir γ) (αU : C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField),
      (∀ g, αU (κ₁ g) = PowerSeries.map κ₁ (DD.α l.1 l.2 g)) →
      (∀ i, αU (C'.coordFn (ν i)) = PowerSeries.C (C'.coordFn (ν i))) →
      let β := (PowerSeries.rescale (C'.coordFn (ν (DC.ℓ l)))).comp αU
      PreservesRing β Oz.toSubring ∧
      (∀ b, Hartogs.IsBoundarySection Oz.toSubring p b →
        ∃ U : PowerSeries C'.frame.X.functionField,
          (∀ e, PowerSeries.coeff e U ∈ Oz.toSubring) ∧ PowerSeries.coeff 0 U = 1 ∧
            β b = PowerSeries.C b * U) ∧
      (l ∈ DC.F → MovesVisiblyIn β Oz.toSubring {b | Hartogs.IsBoundarySection Oz.toSubring p b})

/-- **Step 4 output gives a cube model** (Proposition 14.19, Steps 3 and 4, Definition 14.13). Let `cp γ` copy the variables of `C` into `S₁` with `ρ₁ (cp γ b) = r_{γ,b}`, `κ_γ : K_C → K_{C₁}` send `t_b` to `t_{cp γ b}`, and `α_{γ,l}` be the coordinate translations of the cell charts, fixing `k`. Let the cells and directions of `DD` be those of `CD` through `eC` and `eD`, with `DD.α` extending `κ_γ* α_{γ,l}` and fixing the other copies, `DD.D = CD.D`, and the genuine directions moving `ζ_γ` at radius `m`. If Step 4 holds for `s'` (`CellData.copyModelIdeal`), then `C'` carries a cube model at `η' = C'.gaussExtOf w ρ'`. The ideal `J₀` and the pieces `K_d` are factors of `s'`, hence principal at `y`. The directions are `ℓ γ l = ν (DC.ℓ (γ, l))`, with radii `e^{ρ'} = c` and (D1) from `DC`. The extensions `α_U` of `κ* α_{γ,l}` extend `κ₁* DD.α`, since `κ = κ₁ κ_γ` and the fields are generated by `K` and the coordinates. -/
theorem CellData.exists_isCubeModel (CD : C.CellData w Q Ξ) (J₀ : A.X.IdealSheafData)
    (DC : DirectionConclusion DD) (cp : CD.Cell → S → S₁) (hcp : ∀ γ, Function.Injective (cp γ))
    (hρ₁cp : ∀ γ b, ρ₁ (cp γ b) = CD.r γ b)
    (κγ : CD.Cell → (C.frame.X.functionField →+* C₁.frame.X.functionField))
    (hκγι : ∀ γ, (κγ γ).comp C.ι = C₁.ι)
    (hκγt : ∀ γ b, κγ γ (C.coordFn b) = C₁.coordFn (cp γ b))
    (α : ∀ γ, Fin (CD.chart γ).d →
      (C.frame.X.functionField →+* PowerSeries C.frame.X.functionField))
    (hα : ∀ γ l, (CD.chart γ).IsTranslation l (α γ l))
    (hαk : ∀ γ l (a : k), α γ l (toFunctionField C.frame.toBase a) =
      PowerSeries.C (toFunctionField C.frame.toBase a))
    (eC : CD.Cell ≃ DD.Cell) (eD : ∀ γ, Fin (CD.chart γ).d ≃ DD.Dir (eC γ))
    (hDα : ∀ γ l g, DD.α (eC γ) (eD γ l) (κγ γ g) = PowerSeries.map (κγ γ) (α γ l g))
    (hDfix : ∀ γ l v, v ∉ Set.range (cp γ) →
      DD.α (eC γ) (eD γ l) (C₁.coordFn v) = PowerSeries.C (C₁.coordFn v))
    (hDD : DD.D = CD.D) (hgen : ∀ γ l, DD.genuine (eC γ) (eD γ l) → ∃ β,
      (CD.chart γ).IsTranslation l β ∧
        (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt β CD.m)
    (C' : A.CubeFrame S') (hS : S₁ ⊆ S')
    (κ₁ : C₁.frame.X.functionField →+* C'.frame.X.functionField) (hκ₁ι : κ₁.comp C₁.ι = C'.ι)
    (hκ₁t : ∀ v, κ₁ (C₁.coordFn v) = C'.coordFn ⟨v, hS v.2⟩)
    (ν : Fin DC.s → S') (hν : ∀ i, (ν i : Patching.Var) ∉ S₁) (ρ' : Patching.Var → ℝ)
    (hρ' : ∀ v ∈ S', -v.bound ≤ ρ' v ∧ ρ' v < 0) (hρ'₁ : ∀ v ∈ S₁, ρ' v = ρ₁ v)
    (hρ'ν : ∀ i, ρ' (ν i) = Real.log (DC.c i)) (ϖ : A.X.presheaf.stalk w.centre)
    (hϖ : (Ideal.span {ϖ}).radical = (stalkIdeal A.boundary w.centre).radical)
    (q : CD.Cell → (C'.frame.X ⟶ C.frame.X)) (a : ℕ) (e : S' → ℕ) (B0 : Finset S')
    (h4 : DC.Step4Output C' κ₁ ν ρ' hρ' ϖ (CD.copyModelIdeal J₀ C' q a e B0)) :
    ∃ I, C.IsCubeModel CD J₀ C' ρ' hρ' I := by
  obtain ⟨I, hI, Y, hY, f, hf, hs, hs0, hlog, hflow⟩ := h4
  set y := (LinkPoint.lift (C'.frame.isModel_of_isStable hI hf) (C'.gaussExtOf w ρ' hρ')).centre
  have hfac (J : A.X.IdealSheafData) (hJ : J.comap C'.proj ∣ CD.copyModelIdeal J₀ C' q a e B0) :
      (pullbackIdealAt (f ≫ C'.proj) J y).IsPrincipal := by
    obtain ⟨K, hK⟩ := hJ
    rw [hK, pullbackIdealAt_mul] at hs hs0
    have hc : pullbackIdealAt (f ≫ C'.proj) J y = pullbackIdealAt f (J.comap C'.proj) y :=
      (pullbackIdealAt_comp f C'.proj J y).trans (by rw [← stalkIdeal_comap]; rfl)
    rw [hc]
    exact isPrincipal_of_mul_isPrincipal hs hs0
  have hexp (i : Fin DC.s) : Real.exp (ρ' (ν i)) = DC.c i := by
    rw [hρ'ν, Real.exp_log (DC.c_pos i)]
  let cp' : CD.Cell → S → S' := fun γ b => ⟨cp γ b, hS (cp γ b).2⟩
  have hcp' (γ) : Function.Injective (cp' γ) := fun b b' h =>
    hcp γ (Subtype.ext (congrArg Subtype.val h :))
  refine ⟨I, hI, Y, hY, f, hf, y, ϖ, cp', fun γ l => ν (DC.ℓ ⟨eC γ, eD γ l⟩),
    {l | ⟨eC l.1, eD l.1 l.2⟩ ∈ DC.F}, α, isCentredOn_centre_lift C' hI hf ρ' hρ', rfl, hϖ, hlog,
    hfac J₀ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right _ _) _) _) _), fun d hd => hfac _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
        (fun d => (CD.piece d).comap C'.proj) hd) _) _) _) _), hcp',
    fun γ b => (hρ'₁ _ (cp γ b).2).trans (hρ₁cp γ b),
    fun γ l ⟨b, hb⟩ => hν _ (by rw [← congrArg Subtype.val hb]; exact (cp γ b).2), fun γ => ?_, hα, hαk, fun γ κ hκι hκt => ?_⟩
  · obtain ⟨l, hgl, hF, h1, h2⟩ := DC.D1 (eC γ)
    refine ⟨(eD γ).symm l, ?_, hgen γ _ (by rwa [Equiv.apply_symm_apply]), ?_⟩ <;>
      simp only [Set.mem_ofPred_eq, Equiv.apply_symm_apply, hexp, ← hDD]
    · exact hF
    · exact ⟨h1, fun l' hl' => h2 _ hl'⟩
  have hκ : κ₁.comp (κγ γ) = κ := RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top (by
    rintro _ (⟨g, rfl⟩ | ⟨b, rfl⟩)
    · change κ₁ (κγ γ (C.ι g)) = κ (C.ι g)
      rw [← RingHom.comp_apply (κγ γ), hκγι, ← RingHom.comp_apply κ₁, hκ₁ι, ← hκι,
        RingHom.comp_apply]
    · exact (congrArg κ₁ (hκγt γ b)).trans ((hκ₁t _).trans (hκt b).symm))
  refine ⟨fun i g e' => ?_, fun l αU hαU hfix => hflow ⟨eC γ, eD γ l⟩ αU ?_ fun i => hfix _ ?_⟩
  · obtain ⟨φ, hφ⟩ := flow_comp_eq_map C C' (hcp' γ) hκι hκt i
    exact ⟨PowerSeries.coeff e' (φ g), by
      rw [← PowerSeries.coeff_map, ← RingHom.comp_apply (PowerSeries.map κ), ← hφ,
        RingHom.comp_apply]⟩
  · have hr (x : C.frame.X.functionField) : αU (κ₁ (κγ γ x)) =
        PowerSeries.map κ₁ (DD.α (eC γ) (eD γ l) (κγ γ x)) := by
      rw [hDα, ← RingHom.comp_apply (PowerSeries.map κ₁), ← PowerSeries.map_comp, hκ,
        ← RingHom.comp_apply κ₁, hκ, hαU]
    refine DFunLike.congr_fun (RingHom.eq_of_eqOn_of_field_closure_eq_top C₁.closure_eq_top
      (f := αU.comp κ₁) (g := (PowerSeries.map κ₁).comp (DD.α (eC γ) (eD γ l))) ?_)
    rintro _ (⟨g, rfl⟩ | ⟨v, rfl⟩)
    · rw [← hκγι γ]
      exact hr (C.ι g)
    · by_cases hv : v ∈ Set.range (cp γ)
      · obtain ⟨b, rfl⟩ := hv
        change αU (κ₁ (C₁.coordFn (cp γ b))) = PowerSeries.map κ₁ (DD.α _ _ (C₁.coordFn (cp γ b)))
        rw [← hκγt]
        exact hr _
      · change αU (κ₁ (C₁.coordFn v)) = PowerSeries.map κ₁ (DD.α _ _ (C₁.coordFn v))
        rw [hDfix γ l v hv, PowerSeries.map_C, hκ₁t, hfix]
        rintro ⟨b, hb⟩
        exact hv ⟨b, Subtype.ext (congrArg Subtype.val hb :)⟩
  · rintro ⟨b, hb⟩
    exact hν i (by rw [← congrArg Subtype.val hb]; exact (cp γ b).2)

end LinkFrame.CubeFrame

end Singularity
