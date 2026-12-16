/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis

/-!
# Level towers along an isometric embedding

This file is part 1 of step F26-4 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.ExistsSmoothModelHull` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3). A level tower in a big extension `E` of `P` is carried
along an isometric `k`-embedding `φ : E → E₂` over `P` into another big extension `E₂`: every
subfield goes to its image, every element to its image, and the evaluation `ζ` of bounded series
over `Kj` is conjugated by the isometric isomorphism `Kj ≃ φ(Kj)`.

Three fields are not a rewriting.

* Closedness. `E` is spherically complete, so the image of a closed set under an isometric
  embedding is closed (`Singularity.Hull.isValuedClosed_image`). If `x` is a limit of points
  `φ(y)` with `y ∈ C`, the balls of `E` with centre `y ∈ C` and radius at least `|x - φ(y)|` meet
  pairwise, so they have a common point `z`. Then `z` is a limit of points of `C`, so `z ∈ C`, and
  `φ(z) = x`.
* Smallness. An isometric embedding embeds the residue fields, so a small set has a small image
  (`Singularity.Hull.IsSmallSet.image`).
* Spherical completeness and orthonormal `p`-bases of subfields depend only on the valued field,
  and `F ≃ φ(F)` is an isometric isomorphism (`Singularity.Hull.isSphericallyComplete_subfieldMap`
  and `Singularity.IsOrthonormalPBasis.subfieldMap`).

## Main results

* `Singularity.Hull.subfieldMapEquiv`: the isomorphism of a subfield with its image.
* `Singularity.Hull.isValuedClosed_image` and `Singularity.Hull.IsSmallSet.image`.
* `Singularity.Model.LevelTower.map`: the level tower carried along an isometric embedding of big
  extensions over `P`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Cardinal IsLocalRing

universe u

noncomputable section

namespace Singularity

namespace Hull

open Polydisc

section Generic

variable {Q Q' : Type u} [Field Q] [Field Q'] {v : Valuation Q ℝ≥0} {v' : Valuation Q' ℝ≥0}
  (φ : Q →+* Q')

/-- The isomorphism of a subfield `F` with its image under a ring map `φ` of fields: the
isomorphism of the underlying subrings (`Subring.equivMapOfInjective`). -/
def subfieldMapEquiv (F : Subfield Q) : F ≃+* F.map φ :=
  F.toSubring.equivMapOfInjective φ φ.injective

@[simp]
theorem coe_subfieldMapEquiv (F : Subfield Q) (x : F) :
    (subfieldMapEquiv φ F x : Q') = φ x :=
  rfl

@[simp]
theorem map_subfieldMapEquiv_symm (F : Subfield Q) (y : F.map φ) :
    φ ((subfieldMapEquiv φ F).symm y : Q) = y :=
  congrArg Subtype.val ((subfieldMapEquiv φ F).apply_symm_apply y)

/-- The preimage of `φ(x)` in `F` is `x`. -/
theorem coe_subfieldMapEquiv_symm_apply (F : Subfield Q) {x : Q} (hx : φ x ∈ F.map φ) :
    ((subfieldMapEquiv φ F).symm ⟨φ x, hx⟩ : Q) = x :=
  φ.injective (map_subfieldMapEquiv_symm φ F _)

/-- The preimage in `F` of an element `x` of the image is any `y ∈ F` with `φ(y) = x`. -/
theorem subfieldMapEquiv_symm_eq (F : Subfield Q) {x : Q'} (hx : x ∈ F.map φ) {y : Q}
    (hy : y ∈ F) (h : φ y = x) : (subfieldMapEquiv φ F).symm ⟨x, hx⟩ = ⟨y, hy⟩ :=
  Subtype.ext (φ.injective ((map_subfieldMapEquiv_symm φ F _).trans h.symm))

variable {φ} (hφ : ∀ x, v' (φ x) = v x)
include hφ

/-- The isomorphism of a subfield with its image is isometric. -/
theorem valuation_subfieldMapEquiv (F : Subfield Q) (x : F) :
    v'.comap (F.map φ).subtype (subfieldMapEquiv φ F x) = v.comap F.subtype x :=
  hφ x

/-- The inverse of the isomorphism of a subfield with its image is isometric. -/
theorem valuation_subfieldMapEquiv_symm (F : Subfield Q) (y : F.map φ) :
    v.comap F.subtype ((subfieldMapEquiv φ F).symm y) = v'.comap (F.map φ).subtype y := by
  rw [← valuation_subfieldMapEquiv hφ, RingEquiv.apply_symm_apply]

/-- Spherical completeness of a subfield passes to its image under an isometric embedding. -/
theorem isSphericallyComplete_subfieldMap {F : Subfield Q}
    (h : IsSphericallyComplete (v.comap F.subtype)) :
    IsSphericallyComplete (v'.comap (F.map φ).subtype) := by
  intro B hB
  have hv := valuation_subfieldMapEquiv hφ F
  set e := subfieldMapEquiv φ F
  obtain ⟨z, hz⟩ := h {b | (e b.1, b.2) ∈ B} fun b hb b' hb' => by
    have := hB _ hb _ hb'
    rwa [← map_sub, hv] at this
  refine ⟨e z, fun b hb => ?_⟩
  have := hz (e.symm b.1, b.2) (by simpa using hb)
  rwa [← hv, map_sub, RingEquiv.apply_symm_apply] at this

/-- Over a spherically complete field, the image of a closed set under an isometric embedding is
closed. -/
theorem isValuedClosed_image (hQ : IsSphericallyComplete v) {C : Set Q}
    (hC : IsValuedClosed v C) : IsValuedClosed v' (φ '' C) := by
  intro x hx
  obtain ⟨z, hz⟩ := hQ {b | b.1 ∈ C ∧ v' (x - φ b.1) ≤ b.2} fun b hb b' hb' => by
    rw [← hφ, map_sub, show φ b.1 - φ b'.1 = (x - φ b'.1) - (x - φ b.1) by ring, max_comm]
    exact (Valuation.map_sub _ _ _).trans (max_le_max hb'.2 hb.2)
  have key : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ C, v' (x - φ y) < ε ∧ v (z - y) < ε := fun ε hε => by
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hx ε hε
    exact ⟨y, hy, hlt, (hz (y, _) ⟨hy, le_rfl⟩).trans_lt hlt⟩
  refine ⟨z, hC fun ε hε => ?_, ?_⟩
  · obtain ⟨y, hy, -, h⟩ := key ε hε
    exact ⟨y, hy, h⟩
  by_contra hne
  have hpos : 0 < v' (φ z - x) := (Valuation.pos_iff _).2 (sub_ne_zero.2 hne)
  obtain ⟨y, -, h1, h2⟩ := key _ hpos
  have h3 : v' (φ z - x) ≤ max (v (z - y)) (v' (x - φ y)) := by
    have := Valuation.map_sub v' (φ (z - y)) (x - φ y)
    rwa [show φ (z - y) - (x - φ y) = φ z - x by rw [φ.map_sub]; ring, hφ] at this
  exact absurd (h3.trans_lt (max_lt h2 h1)) (lt_irrefl _)

/-- An isometric embedding embeds the residue fields. -/
theorem cardinalMk_residueField_le :
    #(ResidueField v.valuationSubring) ≤ #(ResidueField v'.valuationSubring) := by
  have hφ' : ∀ x, v' (φ x) = v x ^ 1 := fun x => by rw [hφ, pow_one]
  have := isLocalHom_valuationSubringMap φ one_ne_zero hφ'
  exact mk_le_of_injective (ResidueField.map (valuationSubringMap φ hφ')).injective

/-- The image of a small set under an isometric embedding is small. -/
theorem IsSmallSet.image {C : Set Q} (hC : IsSmallSet v C) : IsSmallSet v' (φ '' C) :=
  ⟨mk_image_le.trans_lt (hC.1.trans_le (cardinalMk_residueField_le hφ)),
    hC.2.trans_le (cardinalMk_residueField_le hφ)⟩

/-- An orthonormal `p`-basis of a subfield goes to an orthonormal `p`-basis of its image under an
isometric embedding. -/
theorem _root_.Singularity.IsOrthonormalPBasis.subfieldMap {p : ℕ} [ExpChar Q p] [ExpChar Q' p] {F : Subfield Q}
    {σ : Type*} [Fintype σ] [DecidableEq σ] {τ : σ → F}
    (h : IsOrthonormalPBasis p (v.comap F.subtype) τ) :
    IsOrthonormalPBasis p (v'.comap (F.map φ).subtype) fun i => subfieldMapEquiv φ F (τ i) := by
  have hv := valuation_subfieldMapEquiv hφ F
  set e := subfieldMapEquiv φ F
  refine ⟨⟨h.1.1.map e, fun a => ?_⟩, fun i => by rw [hv]; exact h.2 i⟩
  have hs : ∀ α : σ → Fin p, a α ^ p * ∏ i, e (τ i) ^ (α i : ℕ) =
      e (e.symm (a α) ^ p * ∏ i, τ i ^ (α i : ℕ)) := fun α => by
    simp only [map_mul, map_pow, map_prod, RingEquiv.apply_symm_apply]
  simp only [hs, ← map_sum, hv]
  exact h.1.2 _

end Generic

end Hull

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p]

namespace LevelTower

variable (L : LevelTower S hj W E) {E₂ : BigIsometricExtension k w} [ExpChar E₂.Q p]
  (φ : E.Q →ₐ[k] E₂.Q) (hφ : ∀ x, E₂.val (φ x) = E.val x) (hi : ∀ c, φ (E.i c) = E₂.i c)

include hφ in
/-- The isometry of `φ` as a ring map. -/
theorem isometry_toRingHom : ∀ x, E₂.val ((φ : E.Q →+* E₂.Q) x) = E.val x :=
  hφ

omit [ExpChar E₂.Q p] in
include hφ in
/-- A bounded series over `φ(Kj)` mapped back to `Kj`. -/
def mapBack {σ : Type*} (f : {f : MvPowerSeries σ (L.Kj.map (φ : E.Q →+* E₂.Q)) //
    IsUnitBounded (E₂.val.comap (L.Kj.map (φ : E.Q →+* E₂.Q)).subtype) f}) :
    {f : MvPowerSeries σ L.Kj // IsUnitBounded (E.val.comap L.Kj.subtype) f} :=
  ⟨MvPowerSeries.map ((subfieldMapEquiv (φ : E.Q →+* E₂.Q) L.Kj).symm : _ →+* L.Kj) f.1,
    f.2.map_of_isometry _ (valuation_subfieldMapEquiv_symm (isometry_toRingHom φ hφ) L.Kj)⟩

omit [ExpChar E₂.Q p] in
include hφ in
/-- A bounded series over `Kj` mapped to `φ(Kj)`. -/
def mapForth {σ : Type*}
    (f : {f : MvPowerSeries σ L.Kj // IsUnitBounded (E.val.comap L.Kj.subtype) f}) :
    {f : MvPowerSeries σ (L.Kj.map (φ : E.Q →+* E₂.Q)) //
      IsUnitBounded (E₂.val.comap (L.Kj.map (φ : E.Q →+* E₂.Q)).subtype) f} :=
  ⟨MvPowerSeries.map ((subfieldMapEquiv (φ : E.Q →+* E₂.Q) L.Kj : L.Kj →+* _)) f.1,
    f.2.map_of_isometry _ (valuation_subfieldMapEquiv (isometry_toRingHom φ hφ) L.Kj)⟩

omit [ExpChar E₂.Q p] in
theorem mapBack_mapForth {σ : Type*}
    (f : {f : MvPowerSeries σ L.Kj // IsUnitBounded (E.val.comap L.Kj.subtype) f}) :
    L.mapBack φ hφ (L.mapForth φ hφ f) = f := by
  refine Subtype.ext (MvPowerSeries.ext fun u => ?_)
  simp [mapBack, mapForth]

include hφ hi in
/-- **The level tower along an isometric embedding.** A level tower in `E` gives a level tower in
`E₂` along an isometric `k`-embedding `φ : E → E₂` over `P`: the images of the fields, of the
generic embedding, of the bases and of the evaluations. -/
def map : LevelTower S hj W E₂ where
  η' := φ.comp L.η'
  valuation_η' h := by rw [AlgHom.comp_apply, hφ, L.valuation_η']
  K' := L.K'.map (φ : E.Q →+* E₂.Q)
  KK := L.KK.map (φ : E.Q →+* E₂.Q)
  i_mem_K' c := Subfield.mem_map.2 ⟨_, L.i_mem_K' c, hi c⟩
  K'_le := (Subfield.gc_map_comap _).monotone_l L.K'_le
  map_mem_K' h hh := Subfield.mem_map.2 ⟨_, L.map_mem_K' h hh, rfl⟩
  map_mem_KK h := Subfield.mem_map.2 ⟨_, L.map_mem_KK h, rfl⟩
  isSphericallyComplete :=
    isSphericallyComplete_subfieldMap (isometry_toRingHom φ hφ) L.isSphericallyComplete
  isValuedClosed := by
    rw [Subfield.coe_map]
    exact isValuedClosed_image (isometry_toRingHom φ hφ) E.isLarge.isSphericallyComplete
      L.isValuedClosed
  isSmallSet := by
    rw [Subfield.coe_map]
    exact L.isSmallSet.image (isometry_toRingHom φ hφ)
  u i := subfieldMapEquiv _ L.K' (L.u i)
  isOrthonormalPBasis_u := L.isOrthonormalPBasis_u.subfieldMap (isometry_toRingHom φ hφ)
  ξ f := φ (L.ξ f)
  ξ_add f g h hh := by rw [L.ξ_add f g h hh, map_add]
  ξ_mul f g h hh := by rw [L.ξ_mul f g h hh, map_mul]
  valuation_ξ f := by rw [hφ]; exact L.valuation_ξ f
  ξ_C c f hf := by rw [L.ξ_C c f hf, hi]
  ξ_Φ h f hf := by rw [L.ξ_Φ h f hf]; rfl
  ξ_mem_K' f g hg hf := Subfield.mem_map.2 ⟨_, L.ξ_mem_K' f g hg hf, rfl⟩
  exists_div_K' x hx hx0 := by
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ :=
      L.exists_div_K' y hy fun h => hx0 (by rw [h, map_zero])
    refine ⟨a, b, g, g', hg, hg', ha, hb, ?_⟩
    change E₂.val (φ y - φ (L.ξ a) / φ (L.ξ b)) < E₂.val (φ y)
    rw [← map_div₀, ← map_sub, hφ, hφ]
    exact hlt
  u_eq i f hf := by
    show φ (L.u i : E.Q) = φ (L.ξ f)
    rw [L.u_eq i f hf]
  Kj := L.Kj.map (φ : E.Q →+* E₂.Q)
  KKj := L.KKj.map (φ : E.Q →+* E₂.Q)
  Kj_eq := by
    rw [L.Kj_eq, Subfield.map_sup, RingHom.map_field_closure]
    congr 2
    ext x
    constructor
    · rintro ⟨_, ⟨f, g, hfg, rfl⟩, rfl⟩
      exact ⟨f, g, hfg, rfl⟩
    · rintro ⟨f, g, hfg, rfl⟩
      exact ⟨_, ⟨f, g, hfg, rfl⟩, rfl⟩
  isSphericallyComplete_Kj :=
    isSphericallyComplete_subfieldMap (isometry_toRingHom φ hφ) L.isSphericallyComplete_Kj
  uj i := subfieldMapEquiv _ L.Kj (L.uj i)
  uj_eq i f hf := by
    show φ (L.uj i : E.Q) = φ (L.ξ f)
    rw [L.uj_eq i f hf]
  isOrthonormalPBasis_uj := L.isOrthonormalPBasis_uj.subfieldMap (isometry_toRingHom φ hφ)
  isValuedClosed_KKj := by
    rw [Subfield.coe_map]
    exact isValuedClosed_image (isometry_toRingHom φ hφ) E.isLarge.isSphericallyComplete
      L.isValuedClosed_KKj
  Kj_le_KKj := (Subfield.gc_map_comap _).monotone_l L.Kj_le_KKj
  ξ_mem_KKj f := Subfield.mem_map.2 ⟨_, L.ξ_mem_KKj f, rfl⟩
  KK_eq := by
    rw [L.KK_eq, Subfield.map_sup]
    congr 1
    ext x
    constructor
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact AlgHom.mem_fieldRange.2 ⟨h, rfl⟩
    · intro hx
      obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      exact ⟨_, AlgHom.mem_fieldRange.2 ⟨h, rfl⟩, rfl⟩
  εj i := subfieldMapEquiv _ L.KKj (L.εj i)
  εj_eq i f hf := by
    show φ (L.εj i : E.Q) = φ (L.ξ f)
    rw [L.εj_eq i f hf]
  isOrthonormalPBasis_εj := L.isOrthonormalPBasis_εj.subfieldMap (isometry_toRingHom φ hφ)
  ζ f := subfieldMapEquiv _ L.KKj (L.ζ (L.mapBack φ hφ f))
  ζ_add f g h hh := by
    rw [L.ζ_add (L.mapBack φ hφ f) (L.mapBack φ hφ g) (L.mapBack φ hφ h)
      (by simp only [mapBack, hh, map_add]), map_add]
  ζ_mul f g h hh := by
    rw [L.ζ_mul (L.mapBack φ hφ f) (L.mapBack φ hφ g) (L.mapBack φ hφ h)
      (by simp only [mapBack, hh, map_mul]), map_mul]
  valuation_ζ f := by
    show (E₂.val (φ (L.ζ (L.mapBack φ hφ f) : E.Q)) : ℝ) = _
    rw [hφ, L.valuation_ζ, mapBack,
      unitNorm_map _ (valuation_subfieldMapEquiv_symm (isometry_toRingHom φ hφ) L.Kj)]
  ζ_C c f hf := by
    show φ (L.ζ (L.mapBack φ hφ f) : E.Q) = c
    rw [L.ζ_C ((subfieldMapEquiv _ L.Kj).symm c) (L.mapBack φ hφ f)
      (by show MvPowerSeries.map _ f.1 = _; rw [hf, map_C]; rfl)]
    exact map_subfieldMapEquiv_symm _ L.Kj c
  ζ_eq_ξ g f hf := by
    show φ (L.ζ (L.mapBack φ hφ f) : E.Q) = φ (L.ξ g)
    exact congrArg φ (L.ζ_eq_ξ g _ fun I a ha => (φ : E.Q →+* E₂.Q).injective
      ((map_subfieldMapEquiv_symm _ L.Kj _).trans (hf I a ha)))
  exists_div_ζ x ε hε := by
    obtain ⟨f, g, h⟩ := L.exists_div_ζ ((subfieldMapEquiv _ L.KKj).symm x) ε hε
    refine ⟨L.mapForth φ hφ f, L.mapForth φ hφ g, ?_⟩
    rw [mapBack_mapForth, mapBack_mapForth, coe_subfieldMapEquiv, coe_subfieldMapEquiv,
      ← map_subfieldMapEquiv_symm (φ : E.Q →+* E₂.Q) L.KKj x]
    change E₂.val (φ _ - φ _ / φ _) < ε
    rw [← map_div₀, ← map_sub, hφ]
    exact h
  exists_basis := by
    obtain ⟨d, e, b, hb, hspan, horth⟩ := L.exists_basis
    refine ⟨d, e, fun i => φ (b i), fun i => ?_, fun x hx => ?_, fun c hc i => ?_⟩
    · obtain ⟨hbi, hb1, c, hc, hlt⟩ := hb i
      refine ⟨Subfield.mem_map.2 ⟨_, hbi, rfl⟩, by rw [hφ]; exact hb1,
        φ c, Subfield.mem_map.2 ⟨_, hc, rfl⟩, ?_⟩
      rw [← map_pow, ← map_sub, hφ]
      exact hlt
    · obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      obtain ⟨c, hc, rfl⟩ := hspan y hy
      refine ⟨fun i => φ (c i), fun i => Subfield.mem_map.2 ⟨_, hc i, rfl⟩, ?_⟩
      simp only [map_sum, map_mul]
      rfl
    · choose c₀ hc₀ hc₀' using fun i => Subfield.mem_map.1 (hc i)
      have hc' : ∀ i, φ (c₀ i) = c i := hc₀'
      have h := horth c₀ hc₀ i
      rw [← hφ, ← hφ, map_sum] at h
      simpa only [map_mul, hc'] using h

variable {L φ hφ hi}

@[simp]
theorem map_η' : (L.map φ hφ hi).η' = φ.comp L.η' :=
  rfl

@[simp]
theorem map_K' : (L.map φ hφ hi).K' = L.K'.map (φ : E.Q →+* E₂.Q) :=
  rfl

@[simp]
theorem map_KK : (L.map φ hφ hi).KK = L.KK.map (φ : E.Q →+* E₂.Q) :=
  rfl

@[simp]
theorem map_KKj : (L.map φ hφ hi).KKj = L.KKj.map (φ : E.Q →+* E₂.Q) :=
  rfl

@[simp]
theorem coe_map_u (i : Fin j) : ((L.map φ hφ hi).u i : E₂.Q) = φ (L.u i) :=
  rfl

@[simp]
theorem map_ξ (f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f}) :
    (L.map φ hφ hi).ξ f = φ (L.ξ f) :=
  rfl

@[simp]
theorem coe_map_εj (i : Fin n) : ((L.map φ hφ hi).εj i : E₂.Q) = φ (L.εj i) :=
  rfl

end LevelTower

end Model

end Singularity
