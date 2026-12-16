/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeModel
import Singularity.Frames.BallDenominator
import Singularity.Frames.CoordIdealCentre
import Singularity.Frames.CubeMaps
import Singularity.Frames.CubeRestrict
import Singularity.Frames.LocalBox
import Singularity.Frames.FrameGluingStep
import Singularity.Control.StepConstruction
import Singularity.Control.CommonRefinement

/-!
# The ideal of the product cube and its ratios

This file is part of item PC.7e of Statement P on issue #1432 (Volume 10, Definition 14.13 and the model step of Proposition 14.14). Let `C` be a cube frame of `A` for `S`, `CD` cell data of `C`, `C'` a cube frame of `A` for the new variables `U` with an ideal `I`, and `B` the product cube for `S ∪ U`. The copies `cp γ b ∈ U` and the directions `ℓ γ l ∈ U` are raw data here.

* The radius monomial `v_{γ,l} = u_{ℓ γ l} ∏_b (µ_b / u_{cp γ b})^(e_{γ,l,b})` is the exponent vector `CellData.radiusExp`, and `CellData.sum_radiusExp_mul` is the radius formula in log form.
* `β = ∏_v t_v^(clearExp v)` clears every `v_o`, so `β v_o` has the exponents `CellData.ratioExp o`.
* `W = W₀ L O` (`CellData.productIdeal`), with `W₀ = I 𝒪_B`, `L = Σ_d K_d µ^d` the closure-piece ideal and `O = ∏_{o, o'} ((β v_o) + (β v_{o'}))`. The book takes the ideals `(u_a)` and `(µ_b)` stable. They are not stable on our frames, since the flows move the coordinates, so every monomial ideal is read in the stable form `ballDenominatorIdeal 0 e`, a product of the coordinate ideals `(t_v) + π^(N_v)`. Then `W` is stable (`CellData.isStable_productIdeal`).
* `CellData.stalkMono_dvd_of_isPrincipal`: at the centre `x'` of a point over the rescaled point of the cube link where `W` is nonzero principal, `|β v_o| ≤ |β v_{o'}|` and `|β v_{o'}| > 0` give `β v_{o'} ∣ β v_o` in `𝒪_{x'}`, that is `v_o / v_{o'} ∈ 𝒪_{x'}`.

## The proof

The factor `(β v_o) + (β v_{o'})` of `W` is principal at `x'` (`isPrincipal_of_mul_isPrincipal`). Since every `coordIdeal v` divides `W`, its stalk is `(β v_o, β v_{o'})` (`pullbackIdealAt_coordIdeal_eq_span`). In a local domain, if `(a, b)` is principal, then `b ∣ a` or `b = m a` with `m` in the maximal ideal (`Singularity.dvd_or_eq_mul_of_span_pair_isPrincipal`). The second case gives `|b| ≤ |m| |b| < |b|`.

## Example

Let `A` be `𝔸¹_x` with boundary `(x)` and `w` the point `|x| = e^(-1)`; `S = {b}` with `µ = t_b`, `U = {a₁, a₂}`. Take `Ξ₁ = (x)`, `n = 0`, `Jset = {0}`, `K_0 = (x)`, one cell with one coordinate `l` of weight `1`, `cp γ b = a₁`, `ℓ γ l = a₂`, and `I = (x)`. Then `v = µ u₂ / u₁`, `β = µ u₁² u₂`, `β v = µ² u₁ u₂²` and `W = (x)(x) O`. At `u` with `|µ| = |u₁| = e^(-1/2)`, `|u₂| = e^(-1/4)`, on the normalized blowup along `W`, `|v| = e^(-1/4) ≤ 1` and the theorem gives `v ∈ 𝒪_{x'}`. At `|u₁| = e^(-1)`, `|µ| = |u₂| = e^(-1/4)`, `|v| = e^(1/2)`, the norm hypothesis fails, and indeed `v ∉ 𝒪_{x'}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Lemma 5.3(c) for two generators: in a local domain, if `(a, b)` is principal, then `b ∣ a` or `b = m a` with `m` in the maximal ideal. -/
theorem dvd_or_eq_mul_of_span_pair_isPrincipal {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] {a b : R} (h : (Ideal.span {a, b}).IsPrincipal) :
    b ∣ a ∨ ∃ m ∈ IsLocalRing.maximalIdeal R, b = m * a := by
  obtain ⟨g, hg⟩ := h.principal
  change Ideal.span {a, b} = Ideal.span {g} at hg
  have hgab : g ∈ Ideal.span {a, b} := hg ▸ Ideal.mem_span_singleton_self g
  have ha : a ∈ Ideal.span {g} := by rw [← hg]; exact Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span {g} := by rw [← hg]; exact Ideal.subset_span (by simp)
  obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨s₁, s₂, hs⟩ := Ideal.mem_span_pair.1 hgab
  rcases eq_or_ne g 0 with rfl | hg0
  · exact Or.inl (by simp)
  have h1 : s₁ * r₁ + s₂ * r₂ = 1 := mul_right_cancel₀ hg0 (by linear_combination hs)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with hu | hu
  · have hr₁ : IsUnit r₁ := isUnit_of_mul_isUnit_right hu
    by_cases hm : r₂ * ↑hr₁.unit⁻¹ ∈ IsLocalRing.maximalIdeal R
    · exact Or.inr ⟨_, hm, by linear_combination (-(r₂ * g)) * hr₁.val_inv_mul⟩
    · have hr₂ : IsUnit r₂ := isUnit_of_mul_isUnit_left
        (not_not.1 fun h => hm ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)))
      exact Or.inl ⟨↑hr₂.unit⁻¹ * r₁, by linear_combination (-(r₁ * g)) * hr₂.mul_val_inv⟩
  · have hr₂ : IsUnit r₂ := isUnit_of_mul_isUnit_right hu
    exact Or.inl ⟨↑hr₂.unit⁻¹ * r₁, by linear_combination (-(r₁ * g)) * hr₂.mul_val_inv⟩

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S U : Finset Patching.Var}
  {C : A.CubeFrame S} {w : A.Link} {Q : Set (Patching.Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}

/-- The Laurent monomial `∏_v t_v^(a_v)` of a cube frame, in its function field. -/
noncomputable def laurent {T : Finset Patching.Var} (B : A.CubeFrame T) (a : T → ℤ) :
    B.frame.X.functionField :=
  ∏ v, B.coordFn v ^ a v

/-- The index set `{1} ∪ {v_{γ,l}}` of the radius monomials. -/
abbrev CellData.RadiusIndex (CD : C.CellData w Q Ξ) : Type :=
  Option (Σ γ, Fin (CD.chart γ).d)

variable (CD : C.CellData w Q Ξ) (cp : CD.Cell → S → U) (ℓ : ∀ γ, Fin (CD.chart γ).d → U)

/-- The exponent vector on `S ∪ U` of `v_{γ,l} = u_{ℓ γ l} ∏_b (µ_b / u_{cp γ b})^(e_{γ,l,b})`; `none` is `1`. -/
noncomputable def CellData.radiusExp : CD.RadiusIndex → ↥(S ∪ U) → ℤ
  | none, _ => 0
  | some ⟨γ, l⟩, v => (if (v : Patching.Var) = ((ℓ γ l : U) : Patching.Var) then 1 else 0) +
      (if hv : (v : Patching.Var) ∈ S then CD.weight γ l ⟨v, hv⟩ else 0) -
      ∑ b, if ((cp γ b : U) : Patching.Var) = v then CD.weight γ l b else 0

/-- The radius formula in log form: `Σ_v E_{γ,l}(v) x_v = x_{ℓ γ l} + Σ_b e_{γ,l,b} (x_b - x_{cp γ b})`. -/
theorem CellData.sum_radiusExp_mul (γ : CD.Cell) (l : Fin (CD.chart γ).d)
    (x : Patching.Var → ℝ) :
    ∑ v : ↥(S ∪ U), (CD.radiusExp cp ℓ (some ⟨γ, l⟩) v : ℝ) * x v =
      x (ℓ γ l) + ∑ b, (CD.weight γ l b : ℝ) * (x b - x (cp γ b)) := by
  have hmem : ∀ u : U, (u : Patching.Var) ∈ S ∪ U := fun u => Finset.mem_union_right _ u.2
  have h₁ := (Finset.sum_coe_sort (S ∪ U) fun v : Patching.Var =>
    if v = ((ℓ γ l : U) : Patching.Var) then x v else 0).trans
      (by rw [Finset.sum_ite_eq', ite_eq_left (hmem _)])
  have h₂ : ∑ v : ↥(S ∪ U), (if hv : (v : Patching.Var) ∈ S then
      (CD.weight γ l ⟨v, hv⟩ : ℝ) * x v else 0) = ∑ b, (CD.weight γ l b : ℝ) * x b := by
    refine (Finset.sum_coe_sort (S ∪ U) fun v : Patching.Var =>
      if hv : v ∈ S then (CD.weight γ l ⟨v, hv⟩ : ℝ) * x v else 0).trans ?_
    rw [← Finset.sum_subset Finset.subset_union_left fun v _ hv => dite_eq_right hv,
      ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun b _ => dite_eq_left b.2
  have h₃ : ∑ v : ↥(S ∪ U), ∑ b, (if ((cp γ b : U) : Patching.Var) = v then
      (CD.weight γ l b : ℝ) * x v else 0) = ∑ b, (CD.weight γ l b : ℝ) * x (cp γ b) := by
    refine (Finset.sum_coe_sort (S ∪ U) fun v : Patching.Var => ∑ b,
      if ((cp γ b : U) : Patching.Var) = v then (CD.weight γ l b : ℝ) * x v else 0).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_ite_eq, ite_eq_left (hmem _)]
  simp only [CellData.radiusExp, Int.cast_add, Int.cast_sub, Int.cast_sum, apply_ite Int.cast,
    apply_dite Int.cast, Int.cast_one, Int.cast_zero, add_mul, sub_mul, Finset.sum_mul, ite_mul,
    dite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h₁, h₂, h₃, add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- The exponents of the clearing monomial `β = ∏_v t_v^(1 + Σ_o max(-E_o(v), 0))`. -/
noncomputable def CellData.clearExp (v : ↥(S ∪ U)) : ℕ :=
  1 + ∑ o, (-CD.radiusExp cp ℓ o v).toNat

/-- The exponents of `β v_o`, nonnegative by the choice of `β`. -/
noncomputable def CellData.ratioExp (o : CD.RadiusIndex) (v : ↥(S ∪ U)) : ℕ :=
  ((CD.clearExp cp ℓ v : ℤ) + CD.radiusExp cp ℓ o v).toNat

theorem CellData.ratioExp_eq (o : CD.RadiusIndex) (v : ↥(S ∪ U)) :
    (CD.ratioExp cp ℓ o v : ℤ) = CD.clearExp cp ℓ v + CD.radiusExp cp ℓ o v := by
  refine Int.toNat_of_nonneg ?_
  have h : (-CD.radiusExp cp ℓ o v).toNat ≤ ∑ o', (-CD.radiusExp cp ℓ o' v).toNat :=
    Finset.single_le_sum (f := fun o' => (-CD.radiusExp cp ℓ o' v).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have h' := Int.self_le_toNat (-CD.radiusExp cp ℓ o v)
  unfold CellData.clearExp
  omega

theorem CellData.one_le_ratioExp_none (v : ↥(S ∪ U)) : 1 ≤ CD.ratioExp cp ℓ none v := by
  have h := CD.ratioExp_eq cp ℓ none v
  simp only [CellData.radiusExp, add_zero] at h
  unfold CellData.clearExp at h
  omega

/-- `O = ∏_{o, o'} ((β v_o) + (β v_{o'}))`, each monomial ideal in stable form. -/
noncomputable def CellData.ratioIdeal (B : A.CubeFrame (S ∪ U)) : B.frame.X.IdealSheafData :=
  ∏ p : CD.RadiusIndex × CD.RadiusIndex,
    (B.ballDenominatorIdeal 0 (CD.ratioExp cp ℓ p.1) ⊔
      B.ballDenominatorIdeal 0 (CD.ratioExp cp ℓ p.2))

theorem CellData.isStable_ratioIdeal (B : A.CubeFrame (S ∪ U)) :
    B.frame.IsStable (CD.ratioIdeal cp ℓ B) :=
  IsStable.prod _ fun _ _ =>
    (B.isStable_ballDenominatorIdeal 0 _).sup (B.isStable_ballDenominatorIdeal 0 _)

/-- The closure-piece ideal `L = Σ_{d ∈ Jset} K_d µ^d` on the product cube, in stable form. -/
noncomputable def CellData.pieceIdeal (B : A.CubeFrame (S ∪ U)) : B.frame.X.IdealSheafData :=
  CD.Jset.sup' CD.Jset_nonempty fun d => (CD.piece d).comap B.proj *
    B.ballDenominatorIdeal 0 fun v => if h : (v : Patching.Var) ∈ S then d ⟨v, h⟩ else 0

theorem CellData.isStable_pieceIdeal (B : A.CubeFrame (S ∪ U))
    (hK : ∀ d ∈ CD.Jset, A.IsStable (CD.piece d)) : B.frame.IsStable (CD.pieceIdeal B) :=
  Finset.sup'_induction _ _ (p := B.frame.IsStable) (fun _ h₁ _ h₂ => h₁.sup h₂) fun d hd =>
    (isStable_comap_proj B (hK d hd)).mul (B.isStable_ballDenominatorIdeal 0 _)

/-- `W = W₀ L O` on the product cube `B`, with `W₀ = I 𝒪_B` along the restriction to the cube frame `C'` of the new variables. -/
noncomputable def CellData.productIdeal (B : A.CubeFrame (S ∪ U)) (C' : A.CubeFrame U)
    (I : C'.frame.X.IdealSheafData) : B.frame.X.IdealSheafData :=
  I.comap (restrictMap B C' Finset.subset_union_right) * CD.pieceIdeal B * CD.ratioIdeal cp ℓ B

theorem CellData.isStable_productIdeal (B : A.CubeFrame (S ∪ U)) {C' : A.CubeFrame U}
    {I : C'.frame.X.IdealSheafData} (hI : C'.frame.IsStable I)
    (hK : ∀ d ∈ CD.Jset, A.IsStable (CD.piece d)) :
    B.frame.IsStable (CD.productIdeal cp ℓ B C' I) :=
  (((restricts_restrictMap B C' _).isStable (stalkIdeal_comap I _) hI).mul
    (CD.isStable_pieceIdeal B hK)).mul (CD.isStable_ratioIdeal cp ℓ B)

theorem CellData.coordIdeal_dvd_productIdeal (B : A.CubeFrame (S ∪ U)) (C' : A.CubeFrame U)
    (I : C'.frame.X.IdealSheafData) (v : ↥(S ∪ U)) :
    B.coordIdeal v ∣ CD.productIdeal cp ℓ B C' I := by
  have h₁ : B.coordIdeal v ∣ B.ballDenominatorIdeal 0 (CD.ratioExp cp ℓ none) := by
    rw [ballDenominatorIdeal, pow_zero, one_mul]
    exact (dvd_pow_self _ (by have := CD.one_le_ratioExp_none cp ℓ v; omega)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  have h₂ := Finset.dvd_prod_of_mem (fun p : CD.RadiusIndex × CD.RadiusIndex =>
    B.ballDenominatorIdeal 0 (CD.ratioExp cp ℓ p.1) ⊔
      B.ballDenominatorIdeal 0 (CD.ratioExp cp ℓ p.2)) (Finset.mem_univ (none, none))
  simp only [sup_idem] at h₂
  exact (h₁.trans h₂).mul_left _

/-- The germ at `x` of the monomial `∏_v t_v^(e_v)` pulled back along `ρ`. -/
noncomputable def stalkMono {T : Finset Patching.Var} (B : A.CubeFrame T) {Z : Scheme.{u}}
    (ρ : Z ⟶ B.frame.X) (x : Z) (e : T → ℕ) : Z.presheaf.stalk x :=
  (ρ.stalkMap x).hom (B.frame.X.presheaf.germ ⊤ (ρ x) trivial (∏ v, B.coord v ^ e v))

variable {T : Finset Patching.Var} {Z : Scheme.{u}} [IsIntegral Z] {w' : BethPoint Z}

/-- At the centre of a point over the rescaled point of a point of the cube link, where an ideal divisible by every `coordIdeal v` is nonzero principal, the stable monomial ideal is the monomial: `ballDenominatorIdeal 0 e 𝒪_z = (t^e)`. -/
theorem pullbackIdealAt_ballDenominatorIdeal_zero {B : A.CubeFrame T} {u : B.frame.Link}
    {ρ : Z ⟶ B.frame.X} (hu : u ∈ B.cubeLink) (hw' : w'.LiesOver ρ (B.rescale u))
    {W : B.frame.X.IdealSheafData} (hW : ∀ v, B.coordIdeal v ∣ W)
    {a : Z.presheaf.stalk w'.centre} (ha : a ≠ 0)
    (haW : pullbackIdealAt ρ W w'.centre = Ideal.span {a}) (e : T → ℕ) :
    pullbackIdealAt ρ (B.ballDenominatorIdeal 0 e) w'.centre =
      Ideal.span {B.stalkMono ρ w'.centre e} := by
  have hv : ∀ v, pullbackIdealAt ρ (B.coordIdeal v) w'.centre = Ideal.span
      {(ρ.stalkMap w'.centre).hom (B.frame.X.presheaf.germ ⊤ _ trivial (B.coord v))} := by
    intro v
    obtain ⟨𝔟, h𝔟⟩ := hW v
    exact B.pullbackIdealAt_coordIdeal_eq_span v hu hw' (𝔟 := 𝔟) ha (by rw [mul_comm, ← h𝔟, haW])
  have hprod : pullbackIdealAt ρ (∏ v, B.coordIdeal v ^ e v) w'.centre =
      ∏ v, pullbackIdealAt ρ (B.coordIdeal v ^ e v) w'.centre := by
    simp only [pullbackIdealAt, stalkIdeal_prod, ideal_map_prod]
  rw [ballDenominatorIdeal, pow_zero, one_mul, hprod]
  simp only [pullbackIdealAt_pow, hv, Ideal.span_singleton_pow, Ideal.prod_span_singleton,
    stalkMono, map_prod, map_pow]

/-- **Ratios at the centre** (Proposition 14.14, the model step). If `W` is nonzero principal at the centre of `w'`, `|β v_o| ≤ |β v_{o'}|` and `|β v_{o'}| > 0` at `w'`, then `β v_{o'} ∣ β v_o` in the stalk, that is `v_o / v_{o'} ∈ 𝒪_{x'}`. -/
theorem CellData.stalkMono_dvd_of_isPrincipal {B : A.CubeFrame (S ∪ U)} {u : B.frame.Link}
    {ρ : Z ⟶ B.frame.X} (hu : u ∈ B.cubeLink) (hw' : w'.LiesOver ρ (B.rescale u))
    {C' : A.CubeFrame U} {I : C'.frame.X.IdealSheafData} {a : Z.presheaf.stalk w'.centre}
    (ha : a ≠ 0) (haW : pullbackIdealAt ρ (CD.productIdeal cp ℓ B C' I) w'.centre = Ideal.span {a})
    {o o' : CD.RadiusIndex}
    (hle : w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o)) ≤
      w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o')))
    (hpos : 0 < w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o'))) :
    B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o') ∣ B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o) := by
  have hW := CD.coordIdeal_dvd_productIdeal cp ℓ B C' I
  obtain ⟨𝔠, h𝔠⟩ := (Finset.dvd_prod_of_mem (fun p : CD.RadiusIndex × CD.RadiusIndex =>
    B.ballDenominatorIdeal 0 (CD.ratioExp cp ℓ p.1) ⊔
      B.ballDenominatorIdeal 0 (CD.ratioExp cp ℓ p.2)) (Finset.mem_univ (o, o'))).mul_left
    (I.comap (restrictMap B C' Finset.subset_union_right) * CD.pieceIdeal B)
  have h2 := haW
  rw [show CD.productIdeal cp ℓ B C' I = _ from h𝔠, pullbackIdealAt_mul] at h2
  have hpr := isPrincipal_of_mul_isPrincipal ⟨⟨a, h2⟩⟩
    (by rw [h2]; exact fun h => ha (Ideal.span_singleton_eq_bot.1 h))
  rw [pullbackIdealAt_sup, pullbackIdealAt_ballDenominatorIdeal_zero hu hw' hW ha haW,
    pullbackIdealAt_ballDenominatorIdeal_zero hu hw' hW ha haW, ← Ideal.span_insert] at hpr
  rcases dvd_or_eq_mul_of_span_pair_isPrincipal hpr with h | ⟨m, hm, hmo⟩
  · exact h
  have h₁ := mul_le_mul_of_nonneg_left hle (apply_nonneg w'.seminorm m)
  have h₂ := mul_lt_mul_of_pos_right (w'.lt_one m hm) hpos
  have h₃ : w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o')) =
      w'.seminorm m * w'.seminorm (B.stalkMono ρ w'.centre (CD.ratioExp cp ℓ o)) := by
    rw [hmo, map_mul]
  linarith

end LinkFrame.CubeFrame

end Singularity
