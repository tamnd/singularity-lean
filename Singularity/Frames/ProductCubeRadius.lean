/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ProductCubeGood

/-!
# The radius step and the principal refined ideal

This file is part of item PC.7e of Statement P on issue #1432 (Volume 10, the radius formula and the end of the proof of Proposition 14.14). Let `B` be the product cube for `S ∪ U`, `W = W₀ L O` the product ideal (`CellData.productIdeal`), stable on `B`, and `ρ : Z ⟶ X_B` a normalized blowup along `W`. Let `w'` be a point of `Z` over the rescaled point `ζ̂` of a point `ζ` of the cube link of `B`, with centre `x'`.

* `seminorm_stalkMono`: `|t^e|_{w'} = exp(Σ_v e_v ℓ_v(ζ) / (1 + c(ζ)))`.
* `exists_visible_min`: the minimum of the radii `|v_l|` is attained in the visible set `F`, and it is at most `1`.
* `CellData.stalkMono_dvd_radius` (the radius formula): if `ζ` restricts to the Gauss extension `η'` of log radii `ρ'` on `U` with `ρ'(cp γ b) = r_{γ,b}`, and has log radii `r' ∈ Q` on `S`, then for the cell `γ` of `r'` there is `l₀ ∈ F` with `v_{γ,l₀} ∈ 𝒪_{x'}` and `v_{γ,l₀} / v_{γ,l} ∈ 𝒪_{x'}` for every `l`, in the divisibility form of `CellData.stalkMono_dvd_of_isPrincipal`.
* `CellData.J_le_piece`: each component `J_d` lies in its closure piece `K_d`.
* `CellData.isPrincipal_Ξ₁`: for every `q : X_B ⟶ X_C` restricting `B` to `C`, `Ξ₁ 𝒪_{x'}` is principal.

## The proof

At `w'`, `|t^e| = |t^e|_ζ^(1/(1 + c(ζ)))` and `|t_v|_ζ = exp ℓ_v(ζ)`. By the radius formula in log form (`CellData.sum_radiusExp_mul`), `log |v_{γ,l}|_ζ = ρ'(ℓ γ l) + Σ_b e_{γ,l,b} (r'_b - r_{γ,b})`, so the cover gives `D⁻¹ c_l ≤ |v_{γ,l}|_ζ ≤ D c_l` with `c_l = exp ρ'(ℓ γ l)`. If the minimiser `l'` is not visible, the visible `l₁` of the cube model has `|v_{l₁}| ≤ D c_{l₁} ≤ D⁻¹ c_{l'} ≤ |v_{l'}|`, and `|v_{l₁}| ≤ D c_{l₁} ≤ 1`. Then `CellData.stalkMono_dvd_of_isPrincipal` applies, since `W` is invertible at `x'`.

For `Ξ₁`: `L` is a factor of `W`, so `L 𝒪_{x'} = (a)` with `a ≠ 0`. At `x'` the stable monomial ideals are the monomials, so `Ξ₁ (∏_v t_v)^n 𝒪_{x'} = Σ_d J_d µ^d ⊆ Σ_d K_d µ^d = L 𝒪_{x'}`, and `K_d t^d` lies in the integral closure of `Ξ₁ (∏_v t_v)^n`. So `(a)` lies between `Ξ₁ (∏_v t_v)^n 𝒪_{x'}` and its integral closure, and the two are equal (`Algebra.pow_eq_span_singleton_of_mem_integralClosurePow`). A factor of a nonzero principal ideal of a local domain is principal.

## Example

In the joint model of `Singularity.Frames.ProductCubeGood` (`A = (𝔸¹_x, (x))`, `S = {b}`, `U = {a₁, a₂}`, `r_{γ,b} = -1/2`, `ρ' = (-1/2, -1/4)`, `cp γ b = a₁`, `ℓ γ l = a₂`, `F = {(γ, l)}`, `D = 1`), take `r' = -1/2`. Then `log |v|_ζ = -1/4 + (-1/2 + 1/2) = -1/4 ≤ 0`, `l₀ = l` and `v = µ u₂ / u₁ ∈ 𝒪_{x'}`. Here `Ξ₁ = J_0 = K_0 = (x)` and `n = 0`, so `Ξ₁ 𝒪_{x'} = L 𝒪_{x'} = (x)`. The visible `l₁ = l` has `D c_l = e^(-1/4) ≤ 1`, and `ρ'(cp γ b) = -1/2 = r_{γ,b}`. For `D = 1` the cover forces `Q = {r_γ}`: at `r' = -1` the radius `|v|_ζ = e^(-3/4)` is not `c_l = e^(-1/4)`. Every hypothesis is met, and no conclusion is vacuous.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The visible minimum (Proposition 14.14, radius formula). Let `exp(s_l) ∈ [D⁻¹, D]` for every `l`, and let `l₁ ∈ P` have `D exp(a_{l₁}) ≤ 1` and `D² exp(a_{l₁}) ≤ exp(a_l)` for `l ∉ P`. Then `a + s` attains its minimum at some `l₀ ∈ P`, and the minimum is `≤ 0`. -/
theorem exists_visible_min {ι : Type*} [Fintype ι] {P : ι → Prop} {a s : ι → ℝ} {D : ℝ}
    (hs : ∀ l, D⁻¹ ≤ Real.exp (s l) ∧ Real.exp (s l) ≤ D) {l₁ : ι} (hl₁ : P l₁)
    (h₁ : D * Real.exp (a l₁) ≤ 1) (h₂ : ∀ l, ¬ P l → D ^ 2 * Real.exp (a l₁) ≤ Real.exp (a l)) :
    ∃ l₀, P l₀ ∧ a l₀ + s l₀ ≤ 0 ∧ ∀ l, a l₀ + s l₀ ≤ a l + s l := by
  obtain ⟨δ, rfl⟩ : ∃ δ, Real.exp δ = D :=
    ⟨_, Real.exp_log ((Real.exp_pos _).trans_le (hs l₁).2)⟩
  have hs' : ∀ l, -δ ≤ s l ∧ s l ≤ δ := fun l => by
    have h := hs l
    rwa [← Real.exp_neg, Real.exp_le_exp, Real.exp_le_exp] at h
  rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp] at h₁
  have h₂' : ∀ l, ¬ P l → 2 * δ + a l₁ ≤ a l := fun l hl => by
    have h := h₂ l hl
    rwa [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_ofNat] at h
  obtain ⟨l', -, hl'⟩ := Finset.exists_min_image Finset.univ (fun l => a l + s l)
    ⟨l₁, Finset.mem_univ _⟩
  have hmin : ∀ l, a l' + s l' ≤ a l + s l := fun l => hl' l (Finset.mem_univ _)
  by_cases hP : P l'
  · exact ⟨l', hP, by linarith [hmin l₁, (hs' l₁).2], hmin⟩
  · have h := h₂' l' hP
    exact ⟨l₁, hl₁, by linarith [(hs' l₁).2], fun l => by
      linarith [(hs' l₁).2, (hs' l').1, hmin l]⟩

/-- The value of a stalk monomial at a point over the rescaled point of a point `u` of the cube link: `|t^e|_{w'} = exp(Σ_v e_v ℓ_v(u) / (1 + c(u)))`. -/
theorem seminorm_stalkMono {T : Finset Patching.Var} {B : A.CubeFrame T} {u : B.frame.Link}
    {Z : Scheme.{u}} {ρ : Z ⟶ B.frame.X} {w' : BethPoint Z} (hu : u ∈ B.cubeLink)
    (hw' : w'.LiesOver ρ (B.rescale u)) (e : T → ℕ) :
    w'.seminorm (B.stalkMono ρ w'.centre e) =
      Real.exp ((∑ v, (e v : ℝ) * B.logCoord v u) / (1 + B.shift u)) := by
  obtain ⟨_, h₁⟩ := hw'
  have h : ∀ v, u.seminorm (B.frame.X.presheaf.germ ⊤ u.centre trivial (B.coord v ^ e v)) =
      Real.exp ((e v : ℝ) * B.logCoord v u) := fun v => by
    rw [Real.exp_nat_mul, logCoord, Real.exp_log ((Real.exp_pos _).trans_le (hu v)), coordNorm,
      map_pow, map_pow]
  refine (congrArg w'.seminorm (Scheme.Hom.germ_stalkMap_apply ρ ⊤ w'.centre trivial _)).trans
    ((h₁ ⊤ trivial _).trans ?_)
  change u.seminorm (B.frame.X.presheaf.germ ⊤ u.centre trivial (∏ v, B.coord v ^ e v)) ^
    (1 / (1 + B.shift u)) = _
  rw [map_prod, map_prod]
  simp only [h]
  rw [← Real.exp_sum, ← Real.exp_mul, mul_one_div]

variable {S U : Finset Patching.Var} {C : A.CubeFrame S} {w : A.Link}
  {Q : Set (Patching.Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}

/-- **The radius formula** (Proposition 14.14). Let `ζ` restrict to the Gauss extension `η'` of log radii `ρ'` on `U`, with `ρ'(cp γ b) = r_{γ,b}` and a visible `l₁` for each cell as in a cube model, and let `ζ` have log radii `r' ∈ Q` on `S`. At the centre of a point over `ζ̂` on a normalized blowup along the stable product ideal `W`, for the cell `γ` of `r'` there is `l₀ ∈ F` with `β ∣ β v_{γ,l₀}` and `β v_{γ,l} ∣ β v_{γ,l₀}` for every `l`, that is `v_{γ,l₀} ∈ 𝒪_{x'}` and `v_{γ,l₀} / v_{γ,l} ∈ 𝒪_{x'}`. -/
theorem CellData.stalkMono_dvd_radius (CD : C.CellData w Q Ξ) (cp : CD.Cell → S → U)
    (ℓ : ∀ γ, Fin (CD.chart γ).d → U) (F : Set (Σ γ, Fin (CD.chart γ).d))
    {C' : A.CubeFrame U} {ρ' : Patching.Var → ℝ} (hρ' : ∀ v ∈ U, -v.bound ≤ ρ' v ∧ ρ' v < 0)
    {I : C'.frame.X.IdealSheafData} (hcp : ∀ γ b, ρ' (cp γ b) = CD.r γ b)
    (hvis : ∀ γ, ∃ l₁, (⟨γ, l₁⟩ : Σ γ, Fin (CD.chart γ).d) ∈ F ∧
      CD.D * Real.exp (ρ' (ℓ γ l₁)) ≤ 1 ∧
      ∀ l' ∉ F, CD.D ^ 2 * Real.exp (ρ' (ℓ γ l₁)) ≤ Real.exp (ρ' (ℓ l'.1 l'.2)))
    {B : A.CubeFrame (S ∪ U)} (hW : B.frame.IsStable (CD.productIdeal cp ℓ B C' I))
    {ζ : B.frame.Link} (hζ : ζ ∈ B.cubeLink)
    (hζ' : restrictLink (restricts_restrictMap B C' Finset.subset_union_right) ζ =
      C'.gaussExtOf w ρ' hρ')
    {r' : Patching.Var → ℝ} (hr'Q : r' ∈ Q) (hr' : ∀ v ∈ S, -v.bound ≤ r' v ∧ r' v < 0)
    (hζr : ∀ v ∈ S, B.logCoordOf v ζ = r' v) {Z : Scheme.{u}} [IsIntegral Z]
    {ρ : Z ⟶ B.frame.X} (hρ : IsNormalizedBlowup ρ (CD.productIdeal cp ℓ B C' I))
    {w' : BethPoint Z} (hw' : w'.LiesOver ρ (B.rescale ζ)) :
    ∃ γ, (C.gaussExtOf w r' hr').toBethPoint.IsCentredOn (CD.chart γ).ring ∧
      ∃ l₀, (⟨γ, l₀⟩ : Σ γ, Fin (CD.chart γ).d) ∈ F ∧
        B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ none) ∣
          B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ (some ⟨γ, l₀⟩)) ∧
        ∀ l, B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ (some ⟨γ, l⟩)) ∣
          B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ (some ⟨γ, l₀⟩)) := by
  have : LocallyOfFiniteType B.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian B.frame.X := LocallyOfFiniteType.isLocallyNoetherian B.frame.toBase
  obtain ⟨g, hg, hgW⟩ :=
    hρ.isInvertibleInverseImage (isNowhereDense_support_of_isStable hW) w'.centre
  change pullbackIdealAt ρ _ w'.centre = _ at hgW
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hU : ∀ v : U, B.logCoordOf v ζ = ρ' v := fun v => by
    have hv : (v : Patching.Var) ∈ S ∪ U := Finset.mem_union_right S v.2
    rw [← logCoordOf_gaussExtOf C' w ρ' hρ' v.2, ← hζ', logCoordOf, logCoordOf, dif_pos hv,
      dif_pos v.2, logCoord, logCoord, coordNorm_restrictLink _ ζ v hv]
  have hlc : ∀ v : ↥(S ∪ U), B.logCoordOf v ζ = B.logCoord v ζ := fun v => dif_pos v.2
  have hle : ∀ o o' : CD.RadiusIndex,
      ∑ v, (CD.radiusExp cp ℓ o v : ℝ) * B.logCoordOf v ζ ≤
        ∑ v, (CD.radiusExp cp ℓ o' v : ℝ) * B.logCoordOf v ζ →
      w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o)) ≤
        w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o')) := fun o o' h => by
    have hs : ∀ o, ∑ v, (CD.ratioExp cp ℓ o v : ℝ) * B.logCoord v ζ =
        ∑ v, (CD.clearExp cp ℓ v : ℝ) * B.logCoordOf v ζ +
          ∑ v, (CD.radiusExp cp ℓ o v : ℝ) * B.logCoordOf v ζ := fun o => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hlc, ← add_mul]
      congr 1
      exact_mod_cast CD.ratioExp_eq cp ℓ o v
    rw [seminorm_stalkMono hζ hw', seminorm_stalkMono hζ hw', Real.exp_le_exp, hs, hs]
    exact div_le_div_of_nonneg_right (by linarith) (B.one_add_shift_pos ζ).le
  have hpos : ∀ o, 0 < w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o)) := fun o => by
    rw [seminorm_stalkMono hζ hw']
    exact Real.exp_pos _
  obtain ⟨γ, hcen, hcov⟩ := CD.cover r' hr'Q hr'
  have hR : ∀ l, ∑ v, (CD.radiusExp cp ℓ (some ⟨γ, l⟩) v : ℝ) * B.logCoordOf v ζ =
      ρ' (ℓ γ l) + ∑ b, (CD.weight γ l b : ℝ) * (r' b - CD.r γ b) := fun l => by
    refine (CD.sum_radiusExp_mul cp ℓ γ l (B.logCoordOf · ζ)).trans ?_
    simp only [hU, hcp, fun b : S => hζr b b.2]
  have h0 : ∑ v, (CD.radiusExp cp ℓ none v : ℝ) * B.logCoordOf v ζ = 0 := by
    simp [CellData.radiusExp]
  obtain ⟨l₁, hl₁, h₁, h₂⟩ := hvis γ
  obtain ⟨l₀, hl₀, hl₀0, hl₀min⟩ :=
    exists_visible_min (P := fun l => (⟨γ, l⟩ : Σ γ, Fin (CD.chart γ).d) ∈ F)
      (a := fun l => ρ' (ℓ γ l)) (s := fun l => ∑ v, (CD.weight γ l v : ℝ) * (r' v - CD.r γ v))
      hcov hl₁ h₁ fun l hl => h₂ ⟨γ, l⟩ hl
  refine ⟨γ, hcen, l₀, hl₀, CD.stalkMono_dvd_of_isPrincipal cp ℓ hζ hw' hg0 hgW
    (hle _ _ (by rw [hR, h0]; exact hl₀0)) (hpos _), fun l => ?_⟩
  exact CD.stalkMono_dvd_of_isPrincipal cp ℓ hζ hw' hg0 hgW
    (hle _ _ (by rw [hR, hR]; exact hl₀min l)) (hpos _)

/-- Each component `J_d` of `Ξ₁ (∏_v t_v)^n = Σ_d J_d t^d` lies in its closure piece `K_d`. -/
theorem CellData.J_le_piece (CD : C.CellData w Q Ξ) {d : S → ℕ} (hd : d ∈ CD.Jset) :
    CD.J d ≤ CD.piece d := by
  have h : (CD.J d).comap C.proj *
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coordMonomial d}) ≤ CD.closure :=
    ((le_iSup₂ (f := fun d (_ : d ∈ CD.Jset) => (CD.J d).comap C.proj *
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v ^ d v})) d hd).trans
        CD.sup_eq.le).trans (Scheme.IdealSheafData.le_def.2 fun U =>
          Algebra.le_integralClosurePow_one _)
  rw [CellData.piece, coeffIdeal, Scheme.IdealSheafData.le_map_iff_comap_le, pow_one]
  refine Scheme.IdealSheafData.le_def.2 fun U g hg =>
    mem_colonIdeal.2 (Scheme.IdealSheafData.le_def.1 h U ?_)
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mul_mem_mul hg (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))

/-- **The refined ideal is principal** (Proposition 14.14, end of the proof). At the centre of a point over `ζ̂` on a normalized blowup along the stable product ideal `W`, `Ξ₁ 𝒪_{x'}` is principal for every map `q` restricting `B` to `C`: `L 𝒪_{x'}` is principal and lies between `Ξ₁ (∏_v t_v)^n 𝒪_{x'}` and its integral closure. -/
theorem CellData.isPrincipal_Ξ₁ (CD : C.CellData w Q Ξ) (cp : CD.Cell → S → U)
    (ℓ : ∀ γ, Fin (CD.chart γ).d → U) {C' : A.CubeFrame U} {I : C'.frame.X.IdealSheafData}
    {B : A.CubeFrame (S ∪ U)} (hW : B.frame.IsStable (CD.productIdeal cp ℓ B C' I))
    {q : B.frame.X ⟶ C.frame.X} (hq : B.Restricts C q) {ζ : B.frame.Link} (hζ : ζ ∈ B.cubeLink)
    {Z : Scheme.{u}} [IsIntegral Z] {ρ : Z ⟶ B.frame.X}
    (hρ : IsNormalizedBlowup ρ (CD.productIdeal cp ℓ B C' I)) {w' : BethPoint Z}
    (hw' : w'.LiesOver ρ (B.rescale ζ)) :
    (pullbackIdealAt (ρ ≫ q) CD.Ξ₁ w'.centre).IsPrincipal := by
  obtain ⟨hSU, hproj, hc, -⟩ := hq
  have : LocallyOfFiniteType B.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian B.frame.X := LocallyOfFiniteType.isLocallyNoetherian B.frame.toBase
  obtain ⟨g, hg, hgW⟩ :=
    hρ.isInvertibleInverseImage (isNowhereDense_support_of_isStable hW) w'.centre
  change pullbackIdealAt ρ _ w'.centre = _ at hgW
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hmono : ∀ d : S → ℕ, pullbackIdealAt (ρ ≫ q)
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v ^ d v})) w'.centre =
        pullbackIdealAt ρ (B.ballDenominatorIdeal 0
          fun v => if h : (v : Patching.Var) ∈ S then d ⟨v, h⟩ else 0) w'.centre := fun d => by
    have happ : q.appTop (∏ v, C.coord v ^ d v) =
        ∏ v, B.coord v ^ (if h : (v : Patching.Var) ∈ S then d ⟨v, h⟩ else 0) := by
      rw [map_prod]
      simp only [map_pow, hc]
      refine Fintype.prod_of_injective (fun v : S => (⟨v, hSU v.2⟩ : ↥(S ∪ U)))
        (fun a b h => Subtype.ext (congrArg (fun x : ↥(S ∪ U) => (x : Patching.Var)) h)) _ _
        (fun v hv => ?_) fun v => ?_
      · rw [dif_neg fun h => hv (Set.mem_range.2 ⟨⟨v, h⟩, rfl⟩), pow_zero]
      · dsimp only
        rw [dif_pos v.2]
    rw [pullbackIdealAt_ballDenominatorIdeal_zero hζ hw'
      (CD.coordIdeal_dvd_productIdeal cp ℓ B C' I) hg0 hgW, pullbackIdealAt_comp, pullbackIdealAt,
      stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton]
    refine congrArg (fun a => Ideal.span {a}) ?_
    rw [stalkMono, ← happ]
    exact congrArg (ρ.stalkMap w'.centre).hom
      (Scheme.Hom.germ_stalkMap_apply q ⊤ (ρ w'.centre) trivial _)
  have hWx := hgW
  rw [CellData.productIdeal, mul_assoc, mul_left_comm, pullbackIdealAt_mul] at hWx
  have hL0 : pullbackIdealAt ρ (CD.pieceIdeal B) w'.centre * pullbackIdealAt ρ
      (I.comap (restrictMap B C' Finset.subset_union_right) * CD.ratioIdeal cp ℓ B) w'.centre ≠
        ⊥ := by
    rw [hWx]
    exact fun h => hg0 (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨a, ha⟩ := (isPrincipal_of_mul_isPrincipal ⟨⟨g, hWx⟩⟩ hL0).principal
  change _ = Ideal.span {a} at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hL0 (by rw [ha, Ideal.span_singleton_eq_bot.2 rfl, Ideal.bot_mul])
  have hle₁ : pullbackIdealAt (ρ ≫ q) (CD.Ξ₁ *
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v}) ^ CD.n) w'.centre ≤
        Ideal.span {a} := by
    rw [← CD.sup_eq, ← ha]
    change (stalkIdeal _ ((ρ ≫ q) w'.centre)).map _ ≤ _
    rw [stalkIdeal_iSup, Ideal.map_iSup]
    refine iSup_le fun d => ?_
    rw [stalkIdeal_iSup, Ideal.map_iSup]
    refine iSup_le fun hd => le_trans ?_ (pullbackIdealAt_mono (Finset.le_sup' (fun d =>
      (CD.piece d).comap B.proj * B.ballDenominatorIdeal 0
        fun v => if h : (v : Patching.Var) ∈ S then d ⟨v, h⟩ else 0) hd) ρ w'.centre)
    change pullbackIdealAt (ρ ≫ q) ((CD.J d).comap C.proj * _) w'.centre ≤
      pullbackIdealAt ρ ((CD.piece d).comap B.proj * _) w'.centre
    rw [pullbackIdealAt_mul, pullbackIdealAt_mul, hmono d, pullbackIdealAt_comap,
      pullbackIdealAt_comap, Category.assoc, hproj]
    exact Ideal.mul_mono_left (pullbackIdealAt_mono (CD.J_le_piece hd) _ _)
  have hle₂ : pullbackIdealAt ρ (CD.pieceIdeal B) w'.centre ≤
      pullbackIdealAt (ρ ≫ q) CD.closure w'.centre := by
    rw [CellData.pieceIdeal]
    refine Finset.sup'_induction _ _
      (p := fun K => pullbackIdealAt ρ K w'.centre ≤ pullbackIdealAt (ρ ≫ q) CD.closure w'.centre)
      (fun _ h₁ _ h₂ => (pullbackIdealAt_sup _ _ _ _).trans_le (sup_le h₁ h₂)) fun d _ => ?_
    rw [pullbackIdealAt_mul, ← hmono d, pullbackIdealAt_comap, ← hproj, ← Category.assoc,
      ← pullbackIdealAt_comap (ρ ≫ q) C.proj, ← pullbackIdealAt_mul]
    have h := comap_coeffIdeal_mul_le C.proj (C.coordMonomial d) CD.closure 1
    rw [pow_one] at h
    exact pullbackIdealAt_mono h _ _
  have hle₃ : pullbackIdealAt (ρ ≫ q) CD.closure w'.centre ≤
      Algebra.integralClosurePow (pullbackIdealAt (ρ ≫ q) (CD.Ξ₁ *
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v}) ^ CD.n) w'.centre) 1 := by
    obtain ⟨V, hV⟩ := exists_affineOpens_mem ((ρ ≫ q) w'.centre)
    rw [pullbackIdealAt_eq_map (ρ ≫ q) CD.closure w'.centre V hV,
      pullbackIdealAt_eq_map (ρ ≫ q) _ w'.centre V hV, CellData.closure,
      integralClosurePowSheaf_ideal, Ideal.map_le_iff_le_comap]
    exact fun f hf => Ideal.mem_comap.2 (Algebra.map_mem_integralClosurePow _ hf)
  have hI := Algebra.pow_eq_span_singleton_of_mem_integralClosurePow (d := 1) ha0
    (by rw [pow_one]; exact hle₁)
    (hle₃ (hle₂ (by rw [ha]; exact Ideal.mem_span_singleton_self a)))
  rw [pow_one, pullbackIdealAt_mul] at hI
  exact isPrincipal_of_mul_isPrincipal ⟨⟨a, hI⟩⟩
    (by rw [hI]; exact fun h => ha0 (Ideal.span_singleton_eq_bot.1 h))

end LinkFrame.CubeFrame

end Singularity
