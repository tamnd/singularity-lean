/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Transitivity
import Singularity.Frames.StableIdeals
import Singularity.Statements.CubeFrame

/-!
# Restriction of link points to a smaller cube

This file proves Proposition 11.3.2(2) of Volume 10 of the handbook. Let `S ⊆ T` be finite sets of variables and `q : X_T ⟶ X_S` a map of cube frames of a link frame `A`. A point `u` of the link of `A_T` restricts to a point `p_{ST}(u)` of the link of `A_S`, which lies in the cube `L_S` when `u` lies in `L_T`, and `|J 𝒪_{X_T}|_u = |J|_{p_{ST}(u)}` for every ideal sheaf `J` on `X_S`. If `J` is stable on `A_S`, then `J 𝒪_{X_T}` is stable on `A_T`; the invariance part is the named hypothesis `PullbackIsInvariant`.

## The proof

The restriction of a point `w` of `Y^beth` along `f : Y ⟶ X` has the centre `f(c)`, where `c` is the centre of `w`, and the seminorm `g ↦ |f^* g|_w` on the local ring at `f(c)` (the functoriality paragraph after Proposition 7.1.5). It is a point of `X^beth` because the map of local rings is local, and `w` lies over it. So `|J 𝒪_Y|_w` is the value of `J` at the restriction (`BethPoint.LiesOver.norm_pullbackIdealAt`, Proposition 7.1.6). The boundary of `A_T` is the pullback of the boundary of `A` along `X_T ⟶ X`, which factors through `q`, so it is the pullback of the boundary of `A_S` along `q`. Hence the restriction of `u` has `|π|` equal to `e^(-1)`, and it is a point of the link of `A_S`. The map `q` pulls back `t_v` to `t_v` for `v ∈ S`, so `|t_v|` is the same at `u` and at its restriction, and the cube `L_T` maps into `L_S`.

For stability, the map `κ : K_S → K_T` of function fields induced by `q` restricts to the maps from `K` and sends `t_v` to `t_v`. Since `K_S = K(t_v : v ∈ S)`, each flow of `A_T` is, on the image of `K_S`, a flow of `A_S` with the same radius, or the identity (for the translations of `t_v` with `v ∈ T \ S`). The bound of `J 𝒪_{X_T}` at `u` holds on the generators `q^* g` by the bound of `J` at `p_{ST}(u)`, and it extends to all germs by condition (C2) for `A_T`.

## Main definitions

* `BethPoint.comap f w`: the restriction of the point `w` of `Y^beth` along `f : Y ⟶ X`.
* `LinkFrame.CubeFrame.restrictLink hq u`: the point `p_{ST}(u)` of the link of `A_S`.
* `LinkFrame.CubeFrame.PullbackIsInvariant C' C q`: the invariance part of Proposition 11.3.2(2), a named hypothesis.

## Main results

* `BethPoint.liesOver_comap`: `w` lies over its restriction.
* `pullbackIdealAt_comp`: the inverse image along `f ≫ g` is the inverse image along `g`, then along `f`.
* `LinkFrame.CubeFrame.Restricts.stalkIdeal_boundary`: the boundary of `A_T` is the pullback of the boundary of `A_S`.
* `LinkFrame.CubeFrame.Restricts.support_subset`: `J 𝒪_{X_T}` has its support in the boundary of `A_T` if `J` has its support in the boundary of `A_S`.
* `LinkFrame.CubeFrame.coordNorm_restrictLink`, `LinkFrame.CubeFrame.restrictLink_mem_cubeLink`: `|t_v|` is preserved and `p_{ST}` maps `L_T` into `L_S`.
* `LinkFrame.CubeFrame.idealNorm_restrictLink`: `|J 𝒪_{X_T}|_u = |J|_{p_{ST}(u)}`, the norm part of Proposition 11.3.2(2).
* `BethPoint.NormLE.comap`: a bound at the restriction of a point gives a bound at the point.
* `LinkFrame.CubeFrame.Restricts.flow_cases`: the flows of `A_T` on `K_S`.
* `LinkFrame.CubeFrame.Restricts.isStable`: `J 𝒪_{X_T}` is stable on `A_T` if `J` is stable on `A_S`, given `PullbackIsInvariant`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace BethPoint

variable {X Y Z : Scheme.{u}}

/-- The restriction of the point `w` of `Y^beth` along `f : Y ⟶ X` (the functoriality paragraph after Proposition 7.1.5): the centre is the image `f(c)` of the centre `c` of `w`, and the seminorm is `g ↦ |f^* g|_w` on the local ring at `f(c)`. It is smaller than `1` on the maximal ideal because the map of local rings is local. -/
noncomputable def comap (f : Y ⟶ X) (w : BethPoint Y) : BethPoint X where
  centre := f w.centre
  seminorm :=
    { toFun := fun g => w.seminorm ((f.stalkMap w.centre).hom g)
      map_zero' := by simp
      add_le' := fun g h => by simpa only [map_add] using map_add_le_add w.seminorm _ _
      neg' := fun g => by simp
      map_one' := by simp
      map_mul' := fun g h => by simp }
  le_one _ := w.le_one _
  lt_one g hg := w.lt_one _ ((mem_maximalIdeal _).2 fun hu =>
    (mem_maximalIdeal _).1 hg (isUnit_of_map_unit _ _ hu))

/-- The point `w` lies over its restriction along `f`. -/
theorem liesOver_comap (f : Y ⟶ X) (w : BethPoint Y) : w.LiesOver f (w.comap f) :=
  ⟨rfl, fun U hU s => congrArg w.seminorm (Scheme.Hom.germ_stalkMap_apply f U w.centre hU s).symm⟩

/-- A bound `|y| ≤ c` at the restriction of `w` along `f : Y ⟶ X` gives `|κ y|_w ≤ c`, for a map `κ` of function fields that extends the map of local rings at the centre of `w`. -/
theorem NormLE.comap [IsIntegral X] [IsIntegral Y] {f : Y ⟶ X} {w : BethPoint Y}
    {κ : X.functionField →+* Y.functionField}
    (hκ : κ.comp (algebraMap (X.presheaf.stalk (f w.centre)) X.functionField) =
      (algebraMap (Y.presheaf.stalk w.centre) Y.functionField).comp (f.stalkMap w.centre).hom)
    {y : X.functionField} {c : ℝ} (h : (w.comap f).NormLE y c) : w.NormLE (κ y) c := by
  obtain ⟨a, b, hb, hab, ha⟩ := h
  have hκ' (x : X.presheaf.stalk (f w.centre)) : algebraMap _ Y.functionField
      ((f.stalkMap w.centre).hom x) = κ (algebraMap _ _ x) := (DFunLike.congr_fun hκ x).symm
  refine ⟨(f.stalkMap w.centre).hom a, (f.stalkMap w.centre).hom b, hb, ?_, ha⟩
  rw [hκ' a, hκ' b, ← map_mul]
  exact congrArg κ hab

end BethPoint

/-- The inverse image of `J` along `f ≫ g` at `z` is the inverse image along `f` of the inverse image along `g` at `f(z)`. -/
theorem pullbackIdealAt_comp {X Y Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X) (J : X.IdealSheafData)
    (z : Z) : pullbackIdealAt (f ≫ g) J z = (pullbackIdealAt g J (f z)).map (f.stalkMap z).hom := by
  rw [pullbackIdealAt, pullbackIdealAt, Ideal.map_map, Scheme.Hom.stalkMap_comp]
  rfl

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

/-- The boundary of `A_T` is the pullback along `q` of the boundary of `A_S`: both are pullbacks of the boundary of `A`, and the projection of `X_T` factors through `q`. -/
theorem Restricts.stalkIdeal_boundary (hq : C'.Restricts C q) (z : C'.frame.X) :
    stalkIdeal C'.frame.boundary z = pullbackIdealAt q C.frame.boundary z := by
  obtain ⟨-, hproj, -, -⟩ := hq
  rw [C'.stalkIdeal_boundary, ← hproj, pullbackIdealAt_comp, ← C.stalkIdeal_boundary]
  rfl

/-- The support of `J 𝒪_{X_T}` lies in the support of the boundary of `A_T` if the support of `J` lies in the support of the boundary of `A_S`, as in the definition of a stable ideal: at a point of `X_T` outside the boundary the stalk of the boundary of `A_S` below it is the unit ideal, and so is that of `J`. -/
theorem Restricts.support_subset (hq : C'.Restricts C q) {J : C.frame.X.IdealSheafData}
    {J' : C'.frame.X.IdealSheafData} (hJ' : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z)
    (hJ : (J.support : Set C.frame.X) ⊆ C.frame.boundary.support) :
    (J'.support : Set C'.frame.X) ⊆ C'.frame.boundary.support := fun z hz => by
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff, hJ'] at hz
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff, hq.stalkIdeal_boundary]
  have hJz : stalkIdeal J (q z) ≠ ⊤ := fun h => hz (by rw [pullbackIdealAt, h, Ideal.map_top])
  have hB := stalkIdeal_ne_top_iff.2 (hJ (stalkIdeal_ne_top_iff.1 hJz))
  exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    ((Ideal.map_mono (le_maximalIdeal hB)).trans (map_maximalIdeal_le _))

/-- The point `p_{ST}(u)` of the link of `A_S`: the restriction of the point `u` of the link of `A_T` along `q` (Definition 11.1.7). -/
noncomputable def restrictLink (hq : C'.Restricts C q) (u : C'.frame.Link) : C.frame.Link where
  toBethPoint := u.toBethPoint.comap q
  idealNorm_boundary := by
    rw [← (u.toBethPoint.liesOver_comap q).norm_pullbackIdealAt, ← hq.stalkIdeal_boundary]
    exact u.idealNorm_boundary

/-- The value of `J 𝒪_{X_T}` at `u` is the value of `J` at `p_{ST}(u)`, the norm part of Proposition 11.3.2(2). The ideal sheaf `J'` on `X_T` is any ideal sheaf with the stalks of `J 𝒪_{X_T}`. -/
theorem idealNorm_restrictLink (hq : C'.Restricts C q) (u : C'.frame.Link)
    {J : C.frame.X.IdealSheafData} {J' : C'.frame.X.IdealSheafData}
    (hJ' : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z) :
    u.idealNorm J' = (restrictLink hq u).idealNorm J := by
  rw [BethPoint.idealNorm, hJ']
  exact (u.toBethPoint.liesOver_comap q).norm_pullbackIdealAt J

/-- The value `|t_v|` is the same at `u` and at `p_{ST}(u)` for `v ∈ S`, since `q` pulls back `t_v` to `t_v`. -/
theorem coordNorm_restrictLink (hq : C'.Restricts C q) (u : C'.frame.Link) (v : S)
    (hv : (v : Patching.Var) ∈ T) :
    C.coordNorm v (restrictLink hq u) = C'.coordNorm ⟨v, hv⟩ u := by
  obtain ⟨-, -, hc, -⟩ := hq
  rw [coordNorm, coordNorm, ← hc v]
  exact congrArg u.seminorm (Scheme.Hom.germ_stalkMap_apply q ⊤ u.centre trivial (C.coord v))

/-- The map `p_{ST}` maps the cube `L_T` into the cube `L_S`. -/
theorem restrictLink_mem_cubeLink (hq : C'.Restricts C q) {u : C'.frame.Link}
    (hu : u ∈ C'.cubeLink) : restrictLink hq u ∈ C.cubeLink := fun v => by
  obtain ⟨h, -⟩ := id hq
  rw [coordNorm_restrictLink hq u v (h v.2)]
  exact hu ⟨v, h v.2⟩

variable {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- The map `κ : K_S → K_T` of function fields extends the map `ι : K → K_S` to the map `ι : K → K_T`: both extend the maps of local rings along the projections to `X`, and `K` is the fraction field of each local ring of `X`. -/
theorem Restricts.comp_ι (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField).comp (q.stalkMap z).hom) :
    κ.comp C.ι = C'.ι := by
  obtain ⟨-, hproj, -, -⟩ := hq
  obtain ⟨z⟩ := (inferInstance : Nonempty C'.frame.X)
  have h : C'.ι.comp (algebraMap (A.X.presheaf.stalk (C.proj (q z))) A.X.functionField) =
      (algebraMap _ _).comp ((q.stalkMap z).hom.comp (C.proj.stalkMap (q z)).hom) := by
    have h := C'.ι_comp_algebraMap z
    rw [← hproj, Scheme.Hom.stalkMap_comp] at h
    exact h
  refine IsLocalization.ringHom_ext (nonZeroDivisors (A.X.presheaf.stalk (C.proj (q z)))) ?_
  rw [RingHom.comp_assoc, C.ι_comp_algebraMap, ← RingHom.comp_assoc, hκ, RingHom.comp_assoc]
  exact h.symm

/-- The map `κ : K_S → K_T` sends the coordinate `t_v` of `A_S` to the coordinate `t_v` of `A_T`, since `q` pulls back `t_v` to `t_v`. -/
theorem Restricts.map_coord (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField).comp (q.stalkMap z).hom)
    (v : S) (hv : (v : Patching.Var) ∈ T) :
    κ (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)) =
      C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord ⟨v, hv⟩) := by
  obtain ⟨h, -, hc, -⟩ := hq
  obtain ⟨z⟩ := (inferInstance : Nonempty C'.frame.X)
  have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨q z, trivial⟩⟩
  have : Nonempty (⊤ : C'.frame.X.Opens) := ⟨⟨z, trivial⟩⟩
  have h1 : algebraMap (C.frame.X.presheaf.stalk (q z)) C.frame.X.functionField
      (C.frame.X.presheaf.germ ⊤ (q z) trivial (C.coord v)) =
        C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :=
    Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  have h2 : (q.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (q z) trivial (C.coord v)) =
      C'.frame.X.presheaf.germ ⊤ z trivial (q.appTop (C.coord v)) :=
    Scheme.Hom.germ_stalkMap_apply q ⊤ z trivial _
  have h3 : algebraMap (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField
      (C'.frame.X.presheaf.germ ⊤ z trivial (q.appTop (C.coord v))) =
        C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (q.appTop (C.coord v)) :=
    Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  calc κ (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v))
      = κ (algebraMap _ _ (C.frame.X.presheaf.germ ⊤ (q z) trivial (C.coord v))) :=
        congrArg κ h1.symm
    _ = algebraMap _ _ ((q.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (q z) trivial (C.coord v))) :=
        DFunLike.congr_fun (hκ z) (C.frame.X.presheaf.germ ⊤ (q z) trivial (C.coord v))
    _ = C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (q.appTop (C.coord v)) := by
        rw [h2, h3]
    _ = C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord ⟨v, hv⟩) :=
        congrArg _ (hc v)

/-- Step 3 of the proof of Proposition 11.3.2(2): on the image of `K_S`, each flow of `A_T` is a flow of `A_S` with the same radius, or the identity. The flows of the chain of `A` and the translations `t_v ↦ t_v + T` for `v ∈ S` restrict to the same flows of `A_S`, and the translations for `v ∈ T \ S` fix `K_S`. Two maps of fields that agree on `K` and the `t_v` agree on `K_S = K(t_v : v ∈ S)`. -/
theorem Restricts.flow_cases (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField).comp (q.stalkMap z).hom)
    (j : Fin C'.frame.chainLength) :
    (∃ j', C.frame.radius j' = C'.frame.radius j ∧
      ∀ x, C'.frame.flow j (κ x) = PowerSeries.map κ (C.frame.flow j' x)) ∨
    ∀ x, C'.frame.flow j (κ x) = PowerSeries.C (κ x) := by
  have hι := hq.comp_ι hκ
  have hιg (g : A.X.functionField) : κ (C.ι g) = C'.ι g := DFunLike.congr_fun hι g
  have hcoord := hq.map_coord hκ
  obtain ⟨h, -, -, -⟩ := hq
  obtain ⟨j, rfl⟩ : ∃ j', Fin.cast C'.chainLength_eq.symm j' = j :=
    ⟨Fin.cast C'.chainLength_eq j, by simp⟩
  induction j using Fin.addCases with
  | left i =>
    refine .inl ⟨Fin.cast C.chainLength_eq.symm (Fin.castAdd S.card i), by
      rw [C.radius_eq, C'.radius_eq], fun x => DFunLike.congr_fun
        (RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top
          (f := (C'.frame.flow _).comp κ) (g := (PowerSeries.map κ).comp (C.frame.flow _)) ?_) x⟩
    rintro _ (⟨g, rfl⟩ | ⟨v, rfl⟩) <;> simp only [RingHom.comp_apply]
    · rw [hιg, C'.flow_map, C.flow_map, ← RingHom.comp_apply (PowerSeries.map κ),
        ← PowerSeries.map_comp, hι]
    · rw [hcoord v (h v.2), C'.flow_coord i ⟨v, h v.2⟩, C.flow_coord, PowerSeries.map_C,
        hcoord v (h v.2)]
  | right k =>
    obtain ⟨v, rfl⟩ := C'.order.surjective k
    by_cases hv : (v : Patching.Var) ∈ S
    · refine .inl ⟨Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order ⟨v, hv⟩)),
        by rw [C.translation_radius, C'.translation_radius], fun x => DFunLike.congr_fun
          (RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top
            (f := (C'.frame.flow _).comp κ) (g := (PowerSeries.map κ).comp (C.frame.flow _)) ?_) x⟩
      rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) <;> simp only [RingHom.comp_apply]
      · rw [hιg, C'.translation_map, C.translation_map, PowerSeries.map_C, hιg]
      · rw [hcoord u (h u.2), C'.translation_coord, C.translation_coord, map_add,
          PowerSeries.map_C, hcoord u (h u.2)]
        by_cases huv : (u : Patching.Var) = v
        · simp [Subtype.ext_iff, huv]
        · simp [Subtype.ext_iff, huv]
    · refine .inr fun x => DFunLike.congr_fun
        (RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top
          (f := (C'.frame.flow _).comp κ) (g := PowerSeries.C.comp κ) ?_) x
      rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) <;> simp only [RingHom.comp_apply]
      · rw [hιg, C'.translation_map]
      · rw [hcoord u (h u.2), C'.translation_coord,
          ite_eq_right fun huv => hv (by rw [← huv]; exact u.2), add_zero]

/-- The invariance part of Proposition 11.3.2(2) for `q`, as a named hypothesis: for every ideal sheaf `J` on `X_S` that is invariant under the torus of `A_S`, every ideal sheaf `J'` on `X_T` with the stalks of `J 𝒪_{X_T}` is invariant under the torus of `A_T`. The book's reason is that the pullbacks of homogeneous generators of `J` are homogeneous. Lean cannot follow it yet. Invariance is a grading of the sections over the torus stable affine open sets that each frame chooses, and `CubeFrame` relates neither these open sets nor the weights of `K_S` and `K_T` beyond `K` and the `t_v`. Mathlib has no torus actions on schemes, and no pullback of quasi-coherent ideal sheaves that computes the sections of `J 𝒪_{X_T}` over an affine open set from those of `J`. -/
def PullbackIsInvariant (C' : A.CubeFrame T) (C : A.CubeFrame S) (q : C'.frame.X ⟶ C.frame.X) :
    Prop :=
  ∀ (J : C.frame.X.IdealSheafData) (J' : C'.frame.X.IdealSheafData), C.frame.IsInvariant J →
    (∀ z, stalkIdeal J' z = pullbackIdealAt q J z) → C'.frame.IsInvariant J'

/-- Proposition 11.3.2(2): if `J` is stable on `A_S`, then `J 𝒪_{X_T}` is stable on `A_T`, with the invariance part as the named hypothesis `PullbackIsInvariant`. The ideal sheaf `J'` on `X_T` is any ideal sheaf with the stalks of `J 𝒪_{X_T}`. The bound is checked on the generators `f^* g` of `J'` at the centre of `u` and extended to `J'` by (C2) for `A_T`: `θ_m(r g) = ∑_{a + b = m} θ_a(r) θ_b(g)` with `|θ_a(r)|_u Λ^a ≤ 1`. On a generator, a flow of `A_T` is a flow of `A_S` with the same radius, and the bound is the bound of `J` at `p_{ST}(u)`, since `|J 𝒪_{X_T}|_u = |J|_{p_{ST}(u)}`; or it is the identity, and the bound is `|f^* g|_u ≤ |J 𝒪_{X_T}|_u`. -/
theorem Restricts.isStable (hq : C'.Restricts C q) (hinv : PullbackIsInvariant C' C q)
    {J : C.frame.X.IdealSheafData} {J' : C'.frame.X.IdealSheafData}
    (hJ' : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z) (hJ : C.frame.IsStable J) :
    C'.frame.IsStable J' := by
  obtain ⟨-, -, -, κ, hκ⟩ := id hq
  refine ⟨hinv J J' hJ.1 hJ', hq.support_subset hJ' hJ.2.1, fun j u f hf m _ => ?_⟩
  have hc : ∀ m : ℕ, 0 ≤ u.idealNorm J' / C'.frame.radius j ^ m := fun m =>
    div_nonneg (u.idealNorm_nonneg _) (pow_nonneg (C'.frame.radius_pos j).le _)
  rw [hJ', pullbackIdealAt, Ideal.map] at hf
  refine Submodule.span_induction (p := fun f _ => ∀ m : ℕ, u.NormLE
      (PowerSeries.coeff m (C'.frame.flow j (algebraMap _ _ f))) (u.idealNorm J' / C'.frame.radius j ^ m))
    ?_ (fun m => by simpa using BethPoint.normLE_zero (hc m))
    (fun x y _ _ hx hy m => by simpa only [map_add] using (hx m).add (hy m)) ?_ hf m
  · rintro _ ⟨g, hg, rfl⟩ m
    have hg' : algebraMap _ C'.frame.X.functionField ((q.stalkMap u.centre).hom g) =
        κ (algebraMap _ _ g) := (DFunLike.congr_fun (hκ u.centre) g).symm
    rw [hg']
    rcases hq.flow_cases hκ j with ⟨j', hr, hj'⟩ | hj
    · rw [hj', PowerSeries.coeff_map, idealNorm_restrictLink hq u hJ', ← hr]
      exact BethPoint.NormLE.comap (hκ u.centre) (hJ.normLE_coeff j' (restrictLink hq u) hg m)
    · rw [hj, PowerSeries.coeff_C]
      split_ifs with hm
      · rw [hm, pow_zero, div_one, ← hg']
        exact (u.normLE_algebraMap _).mono
          (u.seminorm_le_idealNorm (by rw [hJ']; exact Ideal.mem_map_of_mem _ hg))
      · exact BethPoint.normLE_zero (hc m)
  · intro a x _ hx m
    rw [smul_eq_mul, map_mul, map_mul, PowerSeries.coeff_mul]
    refine BethPoint.NormLE.sum (hc m) fun p hp => ?_
    convert (C'.frame.isStable_top.normLE_coeff j u (f := a) (by rw [stalkIdeal_top]; trivial)
      p.1).mul (hx p.2) using 1
    rw [BethPoint.idealNorm_top, ← Finset.mem_antidiagonal.1 hp, pow_add]
    ring

end CubeFrame

end LinkFrame

end Singularity
