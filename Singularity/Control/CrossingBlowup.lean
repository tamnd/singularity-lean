/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingSegment
import Singularity.Frames.Toric.StarFan
import Singularity.Frames.Toric.StarSequence
import Singularity.Link.ToricOrbitBlowup
import Singularity.Link.ToricResolutionProof
import Singularity.Scheme.ToricNormal

/-!
# E6 under the blowup of the origin

This file proves Example 7.6.7(1) of Volume 10, the first part: for `X = 𝔸²_k = U_{σ₀}`, `σ₀` the positive quadrant, and `π = (xy) = (χ^{(1,1)})`, the blowup `W = Bl_0 𝔸²` is the toric variety of the star subdivision of `σ₀` at `(1, 1)`, which is a regular fan with support `σ₀`. By Proposition 7.5.4(3) (`Singularity.toricResolution`), `W` is a model of `(X, π)`, `(W, π 𝒪_W)` is an snc pair, and its skeleton is the image of the polytope `P_{σ₀} = {(a, 1 - a) : 0 ≤ a ≤ 1}`. The toric point of `(a, 1 - a)` is the point `w_a` of E6, so the skeleton of `W` is the segment `{w_a : 0 ≤ a ≤ 1}`, as for `X`.

The regularity of the fan holds on any regular chart: for `σ = ⟨b_i, i ∈ t⟩` and `i₀ ∈ U ⊆ t`, the normal cone `⟨∑_{i ∈ U} b_i, b_l : l ∈ t, l ≠ i₀⟩` of Theorem 6.4.5(3) is regular, since replacing `b_{i₀}` by `∑_{i ∈ U} b_i` is a unimodular change of basis.

## Main results

* `Singularity.Toric.isRegular_normalCone_dualGen`, `Singularity.Toric.isRegularFan_normalFan_dualGen`: the normal fan of Theorem 6.4.5(3) on a regular chart is regular.
* `Singularity.CrossingBlowup.fan`: the fan of `Bl_0 𝔸²`, the cones of the star subdivision of `σ₀` at `(1, 1)`, as a regular fan with support `σ₀`.
* `Singularity.CrossingBlowup.isBlowup_toricMorphism`: its toric morphism is the blowup of `𝔸²` at the origin.
* `Singularity.CrossingBlowup.toricNorm_eq_segmentSeminorm`: the toric point of `(a, 1 - a)` is the point `w_a` of E6.
* `Singularity.CrossingBlowup.skeleton_blowup`: Example 7.6.7(1), `Bl_0 𝔸²` is a model of `(𝔸², (xy))`, the pair it gives is snc, and its skeleton is the segment `{w_a : 0 ≤ a ≤ 1}`.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData Singularity.Algebra
open scoped Matrix NNReal

universe u

namespace Singularity

namespace Toric

variable {r : ℕ} (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) {t U : Finset (Fin r)}

/-- **Theorem 6.4.5(3)**, regularity: on the regular chart `σ = ⟨b_i, i ∈ t⟩`, for `i₀ ∈ U ⊆ t`, the normal cone `⟨∑_{i ∈ U} b_i, b_l : l ∈ t, l ≠ i₀⟩` is regular. The basis `b'` with `b'_{i₀} = ∑_{i ∈ U} b_i` and `b'_l = b_l` for `l ≠ i₀` is the image of `b` under the unimodular map `x ↦ x + x_{i₀} v`, `v = ∑_{i ∈ U, i ≠ i₀} b_i`, whose inverse is `x ↦ x - x_{i₀} v`. -/
theorem isRegular_normalCone_dualGen (hUt : U ⊆ t) {i₀ : Fin r} (hi₀ : i₀ ∈ U) :
    IsRegular (normalCone (cone (t.image b)) (fun l => (dualGen b t U l : Fin r → ℤ))
      (U.equivFin ⟨i₀, hi₀⟩)) := by
  classical
  rw [normalCone_dualGen b hUt hi₀]
  set v := ∑ i ∈ U.erase i₀, b i with hv
  have hcoord : ∀ i, b.coord i₀ (b i) = if i = i₀ then 1 else 0 := fun i => by
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  have hcv : b.coord i₀ v = 0 := by
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [hcoord, ite_eq_right (Finset.ne_of_mem_erase hi)]
  let L : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
    LinearEquiv.ofLinearMap (LinearMap.id + (b.coord i₀).smulRight v)
      (LinearMap.id - (b.coord i₀).smulRight v)
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.smulRight_apply, map_sub, map_smul, hcv]
        abel_nf)
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.smulRight_apply, map_add, map_smul, hcv]
        abel_nf)
  have hL : ∀ i, b.map L i = b i + b.coord i₀ (b i) • v := fun i => by
    rw [Module.Basis.map_apply]
    rfl
  have himage : t.image (b.map L) = insert (∑ i ∈ U, b i) ((t.erase i₀).image b) := by
    calc t.image (b.map L) = (insert i₀ (t.erase i₀)).image (b.map L) := by
          rw [Finset.insert_erase (hUt hi₀)]
      _ = _ := by
          rw [Finset.image_insert, hL, hcoord, ite_eq_left rfl, one_smul, hv,
            Finset.add_sum_erase _ _ hi₀]
          refine congrArg _ (Finset.image_congr fun i hi => ?_)
          rw [hL, hcoord, ite_eq_right (Finset.ne_of_mem_erase hi), zero_smul, add_zero]
  exact ⟨b.map L, t, ((hull_basis_eq_cone _ t).trans (congrArg cone himage)).symm⟩

/-- **Theorem 6.4.5(3)**, regularity: on the regular chart `σ = ⟨b_i, i ∈ t⟩`, for `U ⊆ t`, the normal fan of the `ε_i`, `i ∈ U`, is regular. Its cones are faces of the regular normal cones (`Singularity.Toric.isRegular_normalCone_dualGen`). -/
theorem isRegularFan_normalFan_dualGen (hUt : U ⊆ t) :
    IsRegularFan (normalFan (cone (t.image b)) (fun l => (dualGen b t U l : Fin r → ℤ))) := by
  rintro τ ⟨j, hj⟩
  obtain ⟨⟨i, hi⟩, rfl⟩ := U.equivFin.surjective j
  exact (isRegular_normalCone_dualGen b hUt hi).of_isFace hj

/-- **Theorem 6.4.5(3)**, regularity: for `σ = ⟨b_i, i ∈ t⟩` in a fan `F` and `U ⊆ t`, the cones of `F^*(v)` inside `σ`, `v = ∑_{i ∈ U} b_i`, are regular. -/
theorem isRegularFan_setOf_starSubdivision_le {F : Set (PointedCone ℝ (Fin r → ℝ))}
    (hF : IsFan F) (hσ : cone (t.image b) ∈ F) (hUt : U ⊆ t) :
    IsRegularFan {ρ | ρ ∈ starSubdivision F (∑ i ∈ U, b i) ∧ ρ ≤ cone (t.image b)} := by
  rw [setOf_starSubdivision_le_eq_normalFan b hF hσ hUt]
  exact isRegularFan_normalFan_dualGen b hUt

end Toric

namespace CrossingBlowup

open Toric

/-- The positive quadrant `σ₀ = ⟨e₁, e₂⟩` of `ℝ²`, with `U_{σ₀} = 𝔸²`. -/
noncomputable abbrev quadrant : PointedCone ℝ (Fin 2 → ℝ) :=
  cone (Finset.univ.image (basisVec (r := 2)))

theorem coe_basisFun : ⇑(Pi.basisFun ℤ (Fin 2)) = basisVec := by
  funext i j
  simp only [Pi.basisFun_apply, Pi.single_apply, basisVec]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem cone_basisFun : cone (Finset.univ.image (Pi.basisFun ℤ (Fin 2))) = quadrant := by
  rw [coe_basisFun]

theorem sum_basisFun : ∑ i, Pi.basisFun ℤ (Fin 2) i = ![1, 1] := by
  funext j
  fin_cases j <;> simp

theorem sum_basisVec : ∑ w ∈ Finset.univ.image (basisVec (r := 2)), w = ![1, 1] := by
  have hinj : Function.Injective (basisVec (r := 2)) := by
    rw [← coe_basisFun]
    exact (Pi.basisFun ℤ (Fin 2)).injective
  rw [Finset.sum_image fun x _ y _ h => hinj h, ← coe_basisFun, sum_basisFun]

theorem isPrimitive_one_one : IsPrimitive (![1, 1] : Fin 2 → ℤ) := fun n w h => by
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg n) h0.symm

theorem mem_quadrant {n : Fin 2 → ℝ} : n ∈ quadrant ↔ 0 ≤ n 0 ∧ 0 ≤ n 1 := by
  rw [mem_cone_basisVec_iff]
  refine ⟨fun h => ⟨(h 0).1, (h 1).1⟩, fun h i => ⟨?_, fun hi => absurd (Finset.mem_univ i) hi⟩⟩
  fin_cases i
  exacts [h.1, h.2]

theorem support_faces_quadrant : support {τ | IsFace τ quadrant} = (quadrant : Set (Fin 2 → ℝ)) :=
  le_antisymm (Set.iUnion₂_subset fun _ hτ => hτ.le) fun _ hu =>
    Set.mem_biUnion (show quadrant ∈ {τ | IsFace τ quadrant} from isFace_refl _) hu

/-- The cones of the fan of `Bl_0 𝔸²`: the cones of the star subdivision of `σ₀` at `(1, 1)`. -/
noncomputable def fanCones : Set (PointedCone ℝ (Fin 2 → ℝ)) :=
  {ρ | ρ ∈ starSubdivision {τ | IsFace τ quadrant}
    (∑ w ∈ Finset.univ.image (basisVec (r := 2)), w) ∧ ρ ≤ quadrant}

theorem fanCones_eq : fanCones = starSubdivision {τ | IsFace τ quadrant} ![1, 1] ∧
    IsFan (starSubdivision {τ | IsFace τ quadrant} ![1, 1]) ∧
    support (starSubdivision {τ | IsFace τ quadrant} ![1, 1]) = quadrant := by
  have hv : toReal (![1, 1] : Fin 2 → ℤ) ∈ support {τ | IsFace τ quadrant} := by
    rw [support_faces_quadrant, SetLike.mem_coe, mem_quadrant]
    simp [toReal]
  obtain ⟨hfan, hle, hsupp⟩ := starSubdivisionIsFan 2 _ _ (isFan_faces isToricCone_orthant)
    isPrimitive_one_one hv
  refine ⟨Set.ext fun ρ => ?_, hfan, hsupp.trans support_faces_quadrant⟩
  rw [fanCones, sum_basisVec]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨τ, hτ, hρτ⟩ := hle ρ h
  exact hρτ.trans hτ.le

theorem isRegularFan_fanCones : IsRegularFan fanCones := by
  have h := isRegularFan_setOf_starSubdivision_le (Pi.basisFun ℤ (Fin 2))
    (F := {τ | IsFace τ (cone (Finset.univ.image (Pi.basisFun ℤ (Fin 2))))})
    (isFan_faces (by rw [cone_basisFun]; exact isToricCone_orthant)) (isFace_refl _)
    (Finset.Subset.refl Finset.univ)
  rwa [cone_basisFun, sum_basisFun, ← sum_basisVec] at h

/-- The fan of `Bl_0 𝔸²`, the star subdivision of the quadrant `σ₀` at `(1, 1)`: a regular fan with support `σ₀`. -/
def fan : RegularFan 2 where
  cones := fanCones
  isFan := fanCones_eq.1 ▸ fanCones_eq.2.1
  isRegular := isRegularFan_fanCones

theorem support_fan : support fan.cones = quadrant := by
  change support fanCones = quadrant
  rw [fanCones_eq.1]
  exact fanCones_eq.2.2

theorem isPrimGens_quadrant : IsPrimGens (Finset.univ.image (basisVec (r := 2))) quadrant := by
  refine ⟨fun w hw => ?_, ?_, rfl⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rw [← coe_basisFun]
    exact isPrimitive_basis _ i
  · rw [← coe_basisFun]
    exact linearIndepOn_image_basis _ _

theorem isRegular_quadrant : Toric.IsRegular quadrant :=
  ⟨Pi.basisFun ℤ (Fin 2), Finset.univ, by rw [hull_basis_eq_cone, cone_basisFun]⟩

/-- Example 7.6.7(1): the toric morphism `X_Σ → 𝔸²` of the star subdivision `Σ` of `σ₀` at `(1, 1)` is the blowup `Bl_0 𝔸²` of `𝔸²` at the origin, the orbit closure of `σ₀` (Theorem 6.4.5(3)). -/
theorem isBlowup_toricMorphism (k : Type u) [Field k] :
    IsBlowup (fan.toricMorphism k quadrant (fan.le_of_support_eq support_fan))
      (specIdealSheaf (orbitIdeal k quadrant quadrant)) :=
  isBlowup_toricMorphism_orbitIdeal k (isFan_faces isToricCone_orthant) (isFace_refl _)
    (isFace_refl _) le_rfl isPrimGens_quadrant isRegular_quadrant fan.toFan rfl _

/-- The character `xy = χ^{(1, 1)}` of `𝔸² = U_{σ₀}`. -/
def charXY : monoid quadrant :=
  ⟨![1, 1], (SetLike.ext_iff.1 (monoid_cone_basisVec Finset.univ) _).2 fun i _ => by
    fin_cases i <;> simp⟩

theorem span_quadrant : Submodule.span ℝ (quadrant : Set (Fin 2 → ℝ)) = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [SetLike.mem_coe, mem_quadrant]
  constructor <;> split_ifs <;> norm_num

theorem interior_charXY :
    toReal (charXY : Fin 2 → ℤ) ∈ interior (dual quadrant : Set (Fin 2 → ℝ)) := by
  have hsub : {y : Fin 2 → ℝ | ∀ i, 0 < y i} ⊆ dual quadrant := fun y hy =>
    mem_dual.2 fun u hu => by
      rw [mem_quadrant] at hu
      simp only [dotProduct, Fin.sum_univ_two]
      exact add_nonneg (mul_nonneg (hy 0).le hu.1) (mul_nonneg (hy 1).le hu.2)
  have hopen : IsOpen {y : Fin 2 → ℝ | ∀ i, 0 < y i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact interior_maximal hsub hopen fun i => by fin_cases i <;> simp [charXY, toReal]

/-- The polytope `P_{σ₀} = {n ∈ σ₀ : ⟨(1, 1), n⟩ = 1}` is the segment `{(a, 1 - a) : 0 ≤ a ≤ 1}`. -/
theorem mem_toricPolytope {n : Fin 2 → ℝ} :
    n ∈ toricPolytope quadrant charXY ↔ ∃ a ∈ Set.Icc (0 : ℝ) 1, n = ![a, 1 - a] := by
  have hdot : ∀ n : Fin 2 → ℝ, toReal (charXY : Fin 2 → ℤ) ⬝ᵥ n = n 0 + n 1 := fun n => by
    simp [charXY, toReal, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨hn, h1⟩
    rw [hdot] at h1
    rw [mem_quadrant] at hn
    refine ⟨n 0, ⟨hn.1, by linarith⟩, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · change n 1 = 1 - n 0
      linarith
  · rintro ⟨a, ⟨h0, h1⟩, rfl⟩
    refine ⟨mem_quadrant.2 ⟨h0, ?_⟩, ?_⟩
    · change 0 ≤ 1 - a
      linarith
    · rw [hdot]
      change a + (1 - a) = 1
      ring

/-- The isomorphism `S_{σ₀} ≅ ℕ²` behind `k[S_{σ₀}] ≅ k[x, y]` (`Singularity.Toric.orthantAlgEquiv`). -/
noncomputable def orthantEquiv : monoid quadrant ≃+ (Fin 2 →₀ ℕ) :=
  ((AddEquiv.addSubmonoidCongr ((monoid_cone_basisVec Finset.univ).trans
    (AddSubmonoid.ext fun _ => ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩ :
      coordMonoid Finset.univ = orthantMonoid 2))).trans (orthantMonoidEquiv 2)).trans
    Finsupp.addEquivFunOnFinite.symm

theorem orthantAlgEquiv_eq (k : Type u) [Field k] :
    orthantAlgEquiv k = AddMonoidAlgebra.domCongr k k orthantEquiv :=
  rfl

theorem cast_orthantEquiv_apply (m : monoid quadrant) (i : Fin 2) :
    ((orthantEquiv m i : ℕ) : ℝ) = ((m : Fin 2 → ℤ) i : ℝ) := by
  have h0 : 0 ≤ (m : Fin 2 → ℤ) i :=
    (SetLike.ext_iff.1 (monoid_cone_basisVec (r := 2) Finset.univ) (m : Fin 2 → ℤ)).1 m.2 i
      (Finset.mem_univ i)
  have h : ((orthantEquiv m i : ℕ) : ℤ) = (m : Fin 2 → ℤ) i := Int.toNat_of_nonneg h0
  exact_mod_cast h

variable {k : Type u} [Field k]

theorem support_orthantAlgEquiv (f : toricRing k quadrant) :
    (orthantAlgEquiv k f).support = f.coeff.support.map orthantEquiv.toEquiv.toEmbedding :=
  AddMonoidAlgebra.domCongr_support _ _

/-- The weight of a monomial `m ∈ S_{σ₀}` at `(a, 1 - a)` is the weight `a m_1 + (1 - a) m_2` of E6. -/
theorem weight_eq_segmentWeight (a : ℝ) (m : monoid quadrant) :
    weight ![a, 1 - a] m = segmentWeight a (orthantEquiv m) := by
  rw [weight, segmentWeight, cast_orthantEquiv_apply, cast_orthantEquiv_apply]
  simp only [toReal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The toric point of `(a, 1 - a) ∈ P_{σ₀}` is the point `w_a` of E6: under `k[S_{σ₀}] ≅ k[x, y]`, the toric norm `|∑ c_m χ^m| = max_{c_m ≠ 0} e^{-⟨m, (a, 1 - a)⟩}` is the Gauss norm with radii `e^{-a}`, `e^{-(1 - a)}`. -/
theorem toricNorm_eq_segmentSeminorm (a : ℝ) (f : toricRing k quadrant) :
    toricNorm ![a, 1 - a] f = segmentSeminorm k a (orthantAlgEquiv k f) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · rw [toricNorm_zero, map_zero, map_zero]
  have hne : orthantAlgEquiv k f ≠ 0 :=
    (map_ne_zero_iff _ (orthantAlgEquiv k).injective).2 hf
  have hq : (orthantAlgEquiv k f).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hne)
  rw [segmentSeminorm_eq_sup' a hq]
  refine le_antisymm (toricNorm_le _ ?_ fun m hm => ?_) (Finset.sup'_le hq _ fun t ht => ?_)
  · exact (Real.exp_pos _).le.trans
      (Finset.le_sup' (fun t => Real.exp (-segmentWeight a t)) hq.choose_spec)
  · rw [weight_eq_segmentWeight]
    refine Finset.le_sup' (fun t => Real.exp (-segmentWeight a t)) ?_
    rw [support_orthantAlgEquiv]
    exact Finset.mem_map_of_mem _ hm
  · rw [support_orthantAlgEquiv] at ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ht
    refine le_trans (le_of_eq ?_) (le_toricNorm _ hm)
    rw [weight_eq_segmentWeight]
    rfl

variable (k) in
/-- **Example 7.6.7(1)** of Volume 10 (E6 under the blowup of the origin). Let `X = 𝔸²_k = U_{σ₀}`, `π = (xy)`, and `p : W = X_Σ → X` the toric morphism of the star subdivision `Σ` of the quadrant `σ₀` at `(1, 1)`. Then `p` is the blowup `Bl_0 𝔸² → 𝔸²` of the origin, it is a model of `(X, π)`, the pair `(W, π 𝒪_W)` is snc, and the skeleton of `W` is the segment `{w_a : 0 ≤ a ≤ 1}`: a point `u` of `L(W, π 𝒪_W)` lies on the skeleton exactly when, as a point of `L(X, π)`, it is the point `w_a` of E6 for some `a ∈ [0, 1]`.

This is Proposition 7.5.4(3) (`Singularity.toricResolution`) for the regular fan `Σ`, whose skeleton is the image of `P_{σ₀} = {(a, 1 - a)}` (`Singularity.CrossingBlowup.mem_toricPolytope`), and the toric point of `(a, 1 - a)` is `w_a` (`Singularity.CrossingBlowup.toricNorm_eq_segmentSeminorm`). -/
theorem skeleton_blowup :
    let p := fan.toricMorphism k quadrant (fan.le_of_support_eq support_fan)
    let π := (toricBoundary k quadrant charXY).comap p
    IsBlowup p (specIdealSheaf (orbitIdeal k quadrant quadrant)) ∧
      IsModel p (toricBoundary k quadrant charXY) ∧ IsSncPair π ∧
      ∀ u : LinkPoint (fan.toricVariety k) π, u ∈ skeleton π ↔
        ∃ a ∈ Set.Icc (0 : ℝ) 1, ∀ f : toricRing k quadrant,
          BethPoint.sectionValue ⊤ (LinkPoint.comap p u).toBethPoint (toricSection k quadrant f) =
            segmentSeminorm k a (orthantAlgEquiv k f) := by
  intro p π
  obtain ⟨hmod, hsnc, v, -, -, -, -, -, hskel, -⟩ := toricResolution k 2 quadrant
    isToricCone_orthant span_quadrant charXY interior_charXY fan support_fan
  refine ⟨isBlowup_toricMorphism k, hmod, hsnc, fun u => (hskel u).trans ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn, h⟩
    obtain ⟨a, ha, rfl⟩ := mem_toricPolytope.1 hn
    exact ⟨a, ha, fun f => (h f).trans (toricNorm_eq_segmentSeminorm a f)⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, mem_toricPolytope.2 ⟨a, ha, rfl⟩,
      fun f => (h f).trans (toricNorm_eq_segmentSeminorm a f).symm⟩

end CrossingBlowup

end Singularity
