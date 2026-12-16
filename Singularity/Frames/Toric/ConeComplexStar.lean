/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.ConeComplex
import Singularity.Frames.Toric.ProjectiveTrans
import Singularity.Frames.Toric.ProjectiveFan
import Singularity.Frames.Toric.StarSequence

/-!
# Star subdivisions of a complex of toric monoids

The toric step of Theorem 12.1.3 of Volume 10 of the handbook needs a regular subdivision of a finite complex of toric monoids (`ConeComplex`) that is projective: given by a support function that is compatible with the face maps. This file sets up such subdivisions (`ConeComplex.Subdivision`) and shows that one star subdivision keeps them (`ConeComplex.Subdivision.exists_starFan`). It ports the star subdivisions of fans (Theorems 6.4.5(1) and 6.5.3(1), (2)) from one lattice to a complex, where each cell has its own lattice.

A subdivision of the complex `K` is a fan `Σ_t` in `ℝ^{r_t}` for each cell `t`, subdividing the fan of faces of the cone `σ_t`, such that for `s ≤ t` a cone `τ` lies in `Σ_s` exactly when its image under the face map `incl : ℝ^{r_s} → ℝ^{r_t}` lies in `Σ_t`. It has support functions `φ_t` of `Σ_t` over the faces of `σ_t` with `φ_s = φ_t ∘ incl` on `σ_s`.

## The proof

Let `ρ` be a cone of `Σ_c` that lies in no image `incl(σ_w)` with `w < c`, and `v` a primitive vector in its relative interior. The new fans are `Σ_t^*(incl v)` for `c ≤ t` and `Σ_t` otherwise (`ConeComplex.Subdivision.starFan`).

* A cone of `Σ_t` meets each face `G` of `σ_t` in a face of itself, hence in a cone of `Σ_t`; inside `G = incl(σ_s)` it is the image of a cone of `Σ_s` (`ConeComplex.Subdivision.exists_inf_eq_map`).
* The point `incl v` lies in `incl(σ_s) ⊆ σ_t` only when `c ≤ s` (`ConeComplex.le_of_incl_mem`). The two faces `incl(σ_c)` and `incl(σ_s)` of `σ_t` meet in a face `incl(σ_w)` with `w ≤ c` and `w ≤ s`, and `v ∈ incl(σ_w)` forces `w = c`, since a face of `ρ` through a point of its relative interior is `ρ`.
* So the star subdivisions commute with the face maps (`ConeComplex.Subdivision.mem_starSubdivision_iff`): for `c ≤ s ≤ t` the face map carries `Σ_s^*(incl v)` onto the cones of `Σ_t^*(incl v)` inside `incl(σ_s)`, and for `c ≰ s` the cones of `Σ_t^*(incl v)` inside `incl(σ_s)` are the images of the cones of `Σ_s`, untouched.
* The height `h_t = starHeight Σ_t (incl v)` is a support function of `Σ_t^*(incl v)` over `Σ_t` (`Toric.isSupportFunction_starHeight`). It is compatible with the face maps (`ConeComplex.Subdivision.starHeight_incl`), and it vanishes on `incl(σ_s)` for `c ≰ s`. As in Theorem 6.5.3(2), `φ_t + ε h_t` is a support function of the new fan over the faces of `σ_t` for all small rationals `ε > 0` (`Toric.exists_eps_isSupportFunction`). There are finitely many cells, so one `ε` works for all of them.

## Main results

* `Toric.exists_eps_isSupportFunction`: Theorem 6.5.3(2) with the support function `φ₁ + ε φ₂` for all small `ε`.
* `ConeComplex.isFan_faces`: the faces of `σ_t` form a fan.
* `ConeComplex.Subdivision`: a projective subdivision of a complex, and `ConeComplex.faceSubdivision`, the trivial one.
* `ConeComplex.Subdivision.exists_starFan`: one star subdivision of a projective subdivision is a projective subdivision.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- If `φ₁` is a support function of `F₁` over `F` and `φ₂` one of `F₂` over `F₁`, then `φ₁ + ε φ₂` is a support function of `F₂` over `F` for all small rationals `ε > 0`. -/
theorem exists_eps_isSupportFunction {F F₁ F₂ : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F)
    (hF₁ : IsFan F₁) (hF₂ : IsFan F₂) (h₁ : Subdivides F₁ F) (h₂ : Subdivides F₂ F₁)
    {φ₁ φ₂ : (Fin r → ℝ) → ℝ} (hφ₁ : IsSupportFunction F₁ F φ₁)
    (hφ₂ : IsSupportFunction F₂ F₁ φ₂) :
    ∃ ε₀ : ℚ, 0 < ε₀ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ →
      IsSupportFunction F₂ F (fun u => φ₁ u + ε * φ₂ u) := by
  classical
  obtain ⟨ε₀, hε₀, hfin⟩ := exists_pos_rat_forall (hF.1.prod hF₂.1).toFinset
    (P := fun p ε => p.2 ≤ p.1 → ∃ m : Fin r → ℚ, ∀ u ∈ p.1,
      φ₁ u + ε * φ₂ u ≤ ratToReal m ⬝ᵥ u ∧ (ratToReal m ⬝ᵥ u = φ₁ u + ε * φ₂ u ↔ u ∈ p.2))
    fun p hp => by
      rw [Set.Finite.mem_toFinset, Set.mem_prod] at hp
      by_cases hle : p.2 ≤ p.1
      · obtain ⟨e, he, hfn⟩ := exists_eps_pair hF hF₁ hF₂ h₁ h₂ hφ₁ hφ₂ hp.1 hp.2 hle
        exact ⟨e, he, fun ε hε hεe _ => hfn ε hε hεe⟩
      · exact ⟨1, one_pos, fun _ _ _ h => absurd h hle⟩
  refine ⟨ε₀, hε₀, fun ε hε hle => ⟨fun u hu => ?_, fun σ hσ σ₂ hσ₂ hσle => ?_⟩⟩
  · have h1 := hφ₁.1 u hu
    have h2 := hφ₂.1 u (by rw [h₁.2]; exact hu)
    have hε' : (0 : ℝ) ≤ ε := by exact_mod_cast hε.le
    exact add_nonneg h1 (mul_nonneg hε' h2)
  · exact hfin ε hε hle (σ, σ₂) ((hF.1.prod hF₂.1).mem_toFinset.mpr ⟨hσ, hσ₂⟩) hσle

end Toric

open Toric

namespace ConeComplex

variable {K : ConeComplex.{u}}

/-! ### The face maps on cones -/

section Map

variable {s t : K.Cell}

theorem incl_mem_map_iff (h : s ≤ t) {τ : PointedCone ℝ (Fin (K.rank s) → ℝ)}
    {u : Fin (K.rank s) → ℝ} : incl h u ∈ τ.map (incl h) ↔ u ∈ τ :=
  ⟨fun ⟨_, hy, e⟩ => incl_injective h e ▸ hy, fun hu => ⟨u, hu, rfl⟩⟩

theorem map_le_map_iff (h : s ≤ t) {τ τ' : PointedCone ℝ (Fin (K.rank s) → ℝ)} :
    τ.map (incl h) ≤ τ'.map (incl h) ↔ τ ≤ τ' :=
  ⟨fun hle u hu => (incl_mem_map_iff h).1 (hle ⟨u, hu, rfl⟩),
    fun hle _ ⟨u, hu, e⟩ => ⟨u, hle hu, e⟩⟩

theorem map_incl_injective (h : s ≤ t) {τ τ' : PointedCone ℝ (Fin (K.rank s) → ℝ)}
    (e : τ.map (incl h) = τ'.map (incl h)) : τ = τ' :=
  le_antisymm ((map_le_map_iff h).1 e.le) ((map_le_map_iff h).1 e.ge)

theorem map_incl_trans {w : K.Cell} (hws : w ≤ s) (hst : s ≤ t)
    (τ : PointedCone ℝ (Fin (K.rank w) → ℝ)) :
    (τ.map (incl hws)).map (incl hst) = τ.map (incl (hws.trans hst)) := by
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, incl_trans hws hst u⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, (incl_trans hws hst u).symm⟩

theorem map_incl_sup_hull (h : s ≤ t) (τ : PointedCone ℝ (Fin (K.rank s) → ℝ))
    (x : Fin (K.rank s) → ℝ) :
    (τ ⊔ PointedCone.hull ℝ {x}).map (incl h) =
      τ.map (incl h) ⊔ PointedCone.hull ℝ {incl h x} := by
  ext y
  rw [mem_sup_hull]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨z, hz, a, ha, rfl⟩ := mem_sup_hull.1 hu
    exact ⟨incl h z, ⟨z, hz, rfl⟩, a, ha,
      show incl h (z + a • x) = incl h z + a • incl h x by rw [map_add, map_smul]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, a, ha, rfl⟩
    exact ⟨z + a • x, mem_sup_hull.2 ⟨z, hz, a, ha, rfl⟩,
      show incl h (z + a • x) = incl h z + a • incl h x by rw [map_add, map_smul]⟩

theorem inclZ_trans {w : K.Cell} (hws : w ≤ s) (hst : s ≤ t) (v : Fin (K.rank w) → ℤ) :
    inclZ (hws.trans hst) v = inclZ hst (inclZ hws v) :=
  toReal_injective (by rw [toReal_inclZ, toReal_inclZ, toReal_inclZ, incl_trans])

/-- The face map keeps primitive vectors primitive. -/
theorem isPrimitive_inclZ (h : s ≤ t) {v : Fin (K.rank s) → ℤ} (hv : IsPrimitive v) :
    IsPrimitive (inclZ h v) := by
  intro k w hw
  have hkw : incl h (toReal v) = (k : ℝ) • toReal w := by
    rw [← toReal_inclZ, hw, toReal_zsmul, Int.cast_natCast]
  by_cases hk : k = 0
  · subst hk
    have hv0 : v = 0 := toReal_injective (incl_injective h (by
      have h0 : toReal (0 : Fin (K.rank s) → ℤ) = 0 := funext fun i => by simp [toReal]
      rw [hkw, Nat.cast_zero, zero_smul, h0, map_zero]))
    exact hv 0 v (by rw [hv0, smul_zero])
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    obtain ⟨w', hw', -⟩ := exists_inclZ_eq h (u := (k : ℝ)⁻¹ • toReal v) (w := w)
      (by rw [map_smul, hkw, smul_smul, inv_mul_cancel₀ hk', one_smul])
    refine hv k w' (toReal_injective ?_)
    rw [toReal_zsmul, Int.cast_natCast, hw', smul_smul, mul_inv_cancel₀ hk', one_smul]

/-- A face of `σ_s` maps to a face of `σ_t`, and a cone that maps to a face of `σ_t` is a face of `σ_s`. -/
theorem isFace_map_incl_iff (h : s ≤ t) {τ : PointedCone ℝ (Fin (K.rank s) → ℝ)} :
    IsFace (τ.map (incl h)) (K.cone t) ↔ IsFace τ (K.cone s) := by
  constructor
  · intro hτ
    obtain ⟨w, hwt, e⟩ := exists_eq_map_incl hτ
    have hτs : τ ≤ K.cone s := fun u hu => (mem_cone_iff h).2 (IsFace.le hτ ⟨u, hu, rfl⟩)
    have hws : w ≤ s := le_of_map_incl_le hwt h (by rw [← e]; exact (map_le_map_iff h).2 hτs)
    have e' : τ.map (incl h) = ((K.cone w).map (incl hws)).map (incl h) := by
      rw [map_incl_trans]
      exact e
    rw [map_incl_injective h e']
    exact isFace_map_incl hws
  · intro hτ
    obtain ⟨w, hws, rfl⟩ := exists_eq_map_incl hτ
    rw [map_incl_trans]
    exact isFace_map_incl _

/-- If `x ∈ σ_c` lies in no image `incl(σ_w)` with `w < c`, and `incl x` lies in the face `incl(σ_s)` of `σ_t`, then `c ≤ s`. -/
theorem le_of_incl_mem {c : K.Cell} {x : Fin (K.rank c) → ℝ} (hx : x ∈ K.cone c)
    (hcar : ∀ w (h : w ≤ c), x ∈ (K.cone w).map (incl h) → w = c) (hct : c ≤ t) (hst : s ≤ t)
    (hmem : incl hct x ∈ (K.cone s).map (incl hst)) : c ≤ s := by
  obtain ⟨w, hw, e⟩ := exists_eq_map_incl ((isFace_map_incl hct).inf (isFace_map_incl hst))
  have hwc : w ≤ c := le_of_map_incl_le hw hct (by rw [← e]; exact inf_le_left)
  have hws : w ≤ s := le_of_map_incl_le hw hst (by rw [← e]; exact inf_le_right)
  have hm : incl hct x ∈ (K.cone w).map (incl hw) := by
    rw [← e]
    exact Submodule.mem_inf.2 ⟨⟨x, hx, rfl⟩, hmem⟩
  obtain ⟨y, hy, hyx⟩ := hm
  have hxw : x ∈ (K.cone w).map (incl hwc) :=
    ⟨y, hy, incl_injective hct (show incl hct (incl hwc y) = incl hct x by
      rw [← incl_trans]; exact hyx)⟩
  rw [← hcar w hwc hxw]
  exact hws

end Map

/-! ### The fan of faces of a cell -/

variable (K) in
/-- The fan of the faces of the cone `σ_t` of a cell. -/
def faces (t : K.Cell) : Set (PointedCone ℝ (Fin (K.rank t) → ℝ)) :=
  {τ | IsFace τ (K.cone t)}

/-- The faces of `σ_t` form a fan: it is the normal fan of the ideal `(χ^0)`. -/
theorem isFan_faces (t : K.Cell) : IsFan (K.faces t) := by
  have hσ : normalCone (K.cone t) (fun _ : Fin 1 => 0) 0 = K.cone t :=
    le_antisymm (normalCone_le 0) fun u hu => mem_normalCone.2 ⟨hu, fun _ => le_rfl⟩
  have e : normalFan (K.cone t) (fun _ : Fin 1 => 0) = K.faces t := by
    ext τ
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨0, hσ.symm ▸ h⟩⟩
    rw [Subsingleton.elim j 0, hσ] at hj
    exact hj
  exact e ▸ isFan_normalFan (K.isToricCone_cone t) _

theorem support_faces (t : K.Cell) : support (K.faces t) = K.cone t := by
  ext u
  refine ⟨fun hu => ?_, fun hu => Set.mem_iUnion₂.2 ⟨_, isFace_refl _, hu⟩⟩
  obtain ⟨τ, hτ, huτ⟩ := Set.mem_iUnion₂.1 hu
  exact IsFace.le hτ huτ

/-- The fan of faces of `σ_t` is projective over itself, with support function `0`. -/
theorem isSupportFunction_faces (t : K.Cell) :
    IsSupportFunction (K.faces t) (K.faces t) fun _ => 0 := by
  refine ⟨fun _ _ => le_rfl, fun σ hσ σ' hσ' hle => ?_⟩
  have hface : IsFace σ' σ := by
    have := ((isFan_faces t).2.2.2 σ hσ σ' hσ').1
    rwa [inf_eq_right.mpr hle] at this
  obtain ⟨m, hdual, hm⟩ := exists_rat_face_functional ((isFan_faces t).2.1 σ hσ).1 hface
  exact ⟨m, fun u hu => ⟨mem_dual.mp hdual u hu, fun h => (hm u).mpr ⟨hu, h⟩,
    fun h => ((hm u).mp h).2⟩⟩

/-! ### Projective subdivisions of a complex -/

/-- A projective subdivision of a complex: for each cell `t` a fan `Σ_t` that subdivides the fan of faces of `σ_t`, such that for `s ≤ t` a cone lies in `Σ_s` exactly when its image under `incl` lies in `Σ_t`, with support functions `φ_t` of `Σ_t` over the faces of `σ_t` such that `φ_s = φ_t ∘ incl` on `σ_s`. -/
structure Subdivision (K : ConeComplex.{u}) where
  /-- The fan `Σ_t` of a cell. -/
  fan : ∀ t, Set (PointedCone ℝ (Fin (K.rank t) → ℝ))
  isFan : ∀ t, IsFan (fan t)
  subdivides : ∀ t, Subdivides (fan t) (K.faces t)
  mem_iff : ∀ {s t : K.Cell} (h : s ≤ t) τ, τ ∈ fan s ↔ τ.map (incl h) ∈ fan t
  exists_support : ∃ φ : ∀ t, (Fin (K.rank t) → ℝ) → ℝ,
    (∀ t, IsSupportFunction (fan t) (K.faces t) (φ t)) ∧
      ∀ {s t : K.Cell} (h : s ≤ t), ∀ u ∈ K.cone s, φ s u = φ t (incl h u)

variable (K) in
/-- The trivial subdivision: `Σ_t` is the fan of faces of `σ_t`, with support function `0`. -/
def faceSubdivision : K.Subdivision where
  fan := K.faces
  isFan := isFan_faces
  subdivides _ := Subdivides.refl _
  mem_iff h _ := (isFace_map_incl_iff h).symm
  exists_support := ⟨fun _ _ => 0, isSupportFunction_faces, fun _ _ _ => rfl⟩

namespace Subdivision

variable (S : K.Subdivision)

theorem le_cone {t : K.Cell} {τ : PointedCone ℝ (Fin (K.rank t) → ℝ)} (hτ : τ ∈ S.fan t) :
    τ ≤ K.cone t := by
  obtain ⟨σ, hσ, hle⟩ := (S.subdivides t).1 τ hτ
  exact hle.trans (IsFace.le hσ)

theorem support_fan (t : K.Cell) : support (S.fan t) = K.cone t :=
  (S.subdivides t).2.trans (support_faces t)

theorem exists_mem {t : K.Cell} {u : Fin (K.rank t) → ℝ} (hu : u ∈ K.cone t) :
    ∃ σ ∈ S.fan t, u ∈ σ := by
  have hu' : u ∈ support (S.fan t) := by
    rw [S.support_fan]
    exact hu
  obtain ⟨σ, hσ, huσ⟩ := Set.mem_iUnion₂.1 hu'
  exact ⟨σ, hσ, huσ⟩

/-- A cone of `Σ_t` meets a face of `σ_t` in a cone of `Σ_t`. -/
theorem inf_mem {t : K.Cell} {σ G : PointedCone ℝ (Fin (K.rank t) → ℝ)} (hσ : σ ∈ S.fan t)
    (hG : IsFace G (K.cone t)) : σ ⊓ G ∈ S.fan t :=
  (S.isFan t).2.2.1 σ hσ _ (isFace_inf_of_le (isFan_faces t) hG (isFace_refl _) (S.le_cone hσ))

/-- A cone of `Σ_t` inside `incl(σ_s)` is the image of a cone of `Σ_s`. -/
theorem exists_eq_map {s t : K.Cell} (h : s ≤ t) {τ : PointedCone ℝ (Fin (K.rank t) → ℝ)}
    (hτ : τ ∈ S.fan t) (hle : τ ≤ (K.cone s).map (incl h)) :
    ∃ τ' ∈ S.fan s, τ = τ'.map (incl h) := by
  have e : τ = (τ.comap (incl h)).map (incl h) := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨y, hy, hyx⟩ => hyx ▸ PointedCone.mem_comap.1 hy⟩
    obtain ⟨y, -, rfl⟩ := hle hx
    exact ⟨y, hx, rfl⟩
  exact ⟨_, (S.mem_iff h (τ.comap (incl h))).2 (by rw [← e]; exact hτ), e⟩

/-- A cone of `Σ_t` meets `incl(σ_s)` in the image of a cone of `Σ_s`. -/
theorem exists_inf_eq_map {s t : K.Cell} (h : s ≤ t) {σ : PointedCone ℝ (Fin (K.rank t) → ℝ)}
    (hσ : σ ∈ S.fan t) : ∃ σ' ∈ S.fan s, σ ⊓ (K.cone s).map (incl h) = σ'.map (incl h) :=
  S.exists_eq_map h (S.inf_mem hσ (isFace_map_incl h)) inf_le_right

/-- The height of a star subdivision is compatible with the face maps. -/
theorem starHeight_incl {s t : K.Cell} (h : s ≤ t) (x u : Fin (K.rank s) → ℝ) :
    starHeight (S.fan s) x u = starHeight (S.fan t) (incl h x) (incl h u) := by
  unfold starHeight
  congr 1
  ext a
  constructor
  · rintro ⟨ha, σ, hσ, hxσ, huσ, hm⟩
    refine ⟨ha, σ.map (incl h), (S.mem_iff h σ).1 hσ, ⟨x, hxσ, rfl⟩, ⟨u, huσ, rfl⟩,
      ⟨_, hm, ?_⟩⟩
    show incl h (u - a • x) = incl h u - a • incl h x
    rw [map_sub, map_smul]
  · rintro ⟨ha, σ, hσ, hxσ, huσ, hm⟩
    obtain ⟨σ', hσ', e⟩ := S.exists_inf_eq_map h hσ
    have hin : ∀ y, incl h y ∈ σ → y ∈ σ' := fun y hy => by
      rw [← incl_mem_map_iff h, ← e]
      exact Submodule.mem_inf.2 ⟨hy, ⟨y, (mem_cone_iff h).2 (S.le_cone hσ hy), rfl⟩⟩
    refine ⟨ha, σ', hσ', hin x hxσ, hin u huσ, hin _ ?_⟩
    rw [map_sub, map_smul]
    exact hm

/-- A point of the relative interior of a cone `ρ` of `Σ_c` that lies in no `incl(σ_w)` with `w < c` lies in no such image either. -/
theorem carried {c : K.Cell} {ρ : PointedCone ℝ (Fin (K.rank c) → ℝ)} (hρ : ρ ∈ S.fan c)
    {x : Fin (K.rank c) → ℝ} (hx : x ∈ intrinsicInterior ℝ (ρ : Set (Fin (K.rank c) → ℝ)))
    (hcar : ∀ w (h : w ≤ c), ρ ≤ (K.cone w).map (incl h) → w = c) :
    ∀ w (h : w ≤ c), x ∈ (K.cone w).map (incl h) → w = c := by
  intro w h hxw
  refine hcar w h ?_
  have hface := isFace_inf_of_le (isFan_faces c) (isFace_map_incl h) (isFace_refl _)
    (S.le_cone hρ)
  rw [← hface.eq_of_mem_intrinsicInterior hx
    (Submodule.mem_inf.2 ⟨intrinsicInterior_subset hx, hxw⟩)]
  exact inf_le_right

/-- For `c ≤ s ≤ t`, the face map carries the star subdivision of `Σ_s` at `x` onto the cones of the star subdivision of `Σ_t` at `incl x` inside `incl(σ_s)`. -/
theorem mem_starSubdivision_iff {s t : K.Cell} (h : s ≤ t) (x : Fin (K.rank s) → ℤ)
    (τ : PointedCone ℝ (Fin (K.rank s) → ℝ)) :
    τ ∈ starSubdivision (S.fan s) x ↔
      τ.map (incl h) ∈ starSubdivision (S.fan t) (inclZ h x) := by
  simp only [starSubdivision, Set.mem_union, Set.mem_ofPred_eq]
  rw [toReal_inclZ]
  constructor
  · rintro (⟨hτ, hx⟩ | ⟨τ₀, hτ₀, hx, ⟨σ₀, hσ₀, hle, hxσ⟩, rfl⟩)
    · exact Or.inl ⟨(S.mem_iff h τ).1 hτ, fun hm => hx ((incl_mem_map_iff h).1 hm)⟩
    · exact Or.inr ⟨τ₀.map (incl h), (S.mem_iff h τ₀).1 hτ₀,
        fun hm => hx ((incl_mem_map_iff h).1 hm),
        ⟨σ₀.map (incl h), (S.mem_iff h σ₀).1 hσ₀, (map_le_map_iff h).2 hle, ⟨_, hxσ, rfl⟩⟩,
        map_incl_sup_hull h τ₀ _⟩
  · rintro (⟨hτ, hx⟩ | ⟨τ₀', hτ₀', hx, ⟨σ₀', hσ₀', hle, hxσ⟩, e⟩)
    · exact Or.inl ⟨(S.mem_iff h τ).2 hτ, fun hm => hx ⟨_, hm, rfl⟩⟩
    · right
      have hτσ : τ.map (incl h) ≤ σ₀' := by
        rw [e]
        exact sup_le hle (hull_singleton_le hxσ)
      have hτs : τ.map (incl h) ≤ (K.cone s).map (incl h) :=
        (map_le_map_iff h).2 fun u hu => (mem_cone_iff h).2 (S.le_cone hσ₀' (hτσ ⟨u, hu, rfl⟩))
      have hτ₀τ : τ₀' ≤ τ.map (incl h) := by
        rw [e]
        exact le_sup_left
      have hxτ : incl h (toReal x) ∈ τ.map (incl h) := by
        rw [e]
        exact Submodule.mem_sup_right (mem_hull_singleton_self _)
      obtain ⟨τ₀, hτ₀, rfl⟩ := S.exists_eq_map h hτ₀' (hτ₀τ.trans hτs)
      obtain ⟨σ₀, hσ₀, e₀⟩ := S.exists_inf_eq_map h hσ₀'
      refine ⟨τ₀, hτ₀, fun hm => hx ⟨_, hm, rfl⟩, ⟨σ₀, hσ₀, ?_, ?_⟩, map_incl_injective h ?_⟩
      · rw [← map_le_map_iff h, ← e₀]
        exact le_inf hle (hτ₀τ.trans hτs)
      · rw [← incl_mem_map_iff h, ← e₀]
        exact Submodule.mem_inf.2 ⟨hxσ, hτs hxτ⟩
      · rw [e, map_incl_sup_hull]

/-- If `x ∉ incl(σ_s)`, the cones of the star subdivision of `Σ_t` at `x` inside `incl(σ_s)` are the images of the cones of `Σ_s`. -/
theorem mem_starSubdivision_iff_of_notMem {s t : K.Cell} (h : s ≤ t) {x : Fin (K.rank t) → ℤ}
    (hx : toReal x ∉ (K.cone s).map (incl h)) (τ : PointedCone ℝ (Fin (K.rank s) → ℝ)) :
    τ ∈ S.fan s ↔ τ.map (incl h) ∈ starSubdivision (S.fan t) x := by
  simp only [starSubdivision, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hτ
    exact Or.inl ⟨(S.mem_iff h τ).1 hτ, fun hm => hx ((map_le_map_iff h).2 (S.le_cone hτ) hm)⟩
  · rintro (⟨hτ, -⟩ | ⟨τ₀, -, -, ⟨σ₀, hσ₀, hle, hxσ⟩, e⟩)
    · exact (S.mem_iff h τ).2 hτ
    · exfalso
      have hτσ : τ.map (incl h) ≤ σ₀ := by
        rw [e]
        exact sup_le hle (hull_singleton_le hxσ)
      have hxτ : toReal x ∈ τ.map (incl h) := by
        rw [e]
        exact Submodule.mem_sup_right (mem_hull_singleton_self _)
      obtain ⟨u, hu, hux⟩ := hxτ
      exact hx ⟨u, (mem_cone_iff h).2 (S.le_cone hσ₀ (hτσ ⟨u, hu, rfl⟩)), hux⟩

/-! ### One star subdivision of the complex -/

open Classical in
/-- The star subdivision of the complex at an integer vector `v` of a cell `c`: the fan `Σ_t^*(incl v)` for `c ≤ t`, and `Σ_t` otherwise. -/
noncomputable def starFan {c : K.Cell} (v : Fin (K.rank c) → ℤ) (t : K.Cell) :
    Set (PointedCone ℝ (Fin (K.rank t) → ℝ)) :=
  if h : c ≤ t then starSubdivision (S.fan t) (inclZ h v) else S.fan t

open Classical in
/-- The height of the star subdivision of the complex at `v`: `starHeight Σ_t (incl v)` for `c ≤ t`, and `0` otherwise. -/
noncomputable def starHt {c : K.Cell} (v : Fin (K.rank c) → ℤ) (t : K.Cell) :
    (Fin (K.rank t) → ℝ) → ℝ :=
  if h : c ≤ t then starHeight (S.fan t) (toReal (inclZ h v)) else fun _ => 0

theorem starFan_of_le {c t : K.Cell} (v : Fin (K.rank c) → ℤ) (h : c ≤ t) :
    S.starFan v t = starSubdivision (S.fan t) (inclZ h v) := by
  rw [starFan, dite_eq_left h]

theorem starFan_of_not_le {c t : K.Cell} (v : Fin (K.rank c) → ℤ) (h : ¬c ≤ t) :
    S.starFan v t = S.fan t := by
  rw [starFan, dite_eq_right h]

theorem starHt_of_le {c t : K.Cell} (v : Fin (K.rank c) → ℤ) (h : c ≤ t) :
    S.starHt v t = starHeight (S.fan t) (toReal (inclZ h v)) := by
  rw [starHt, dite_eq_left h]

theorem starHt_of_not_le {c t : K.Cell} (v : Fin (K.rank c) → ℤ) (h : ¬c ≤ t) :
    S.starHt v t = fun _ => 0 := by
  rw [starHt, dite_eq_right h]

/-- One star subdivision of a projective subdivision of the complex, at a primitive vector `v` in the relative interior of a cone `ρ` of `Σ_c` that lies in no image `incl(σ_w)` with `w < c`, is a projective subdivision. -/
theorem exists_starFan {c : K.Cell} {ρ : PointedCone ℝ (Fin (K.rank c) → ℝ)}
    (hρ : ρ ∈ S.fan c) {v : Fin (K.rank c) → ℤ} (hv : IsPrimitive v)
    (hvρ : toReal v ∈ intrinsicInterior ℝ (ρ : Set (Fin (K.rank c) → ℝ)))
    (hcar : ∀ w (h : w ≤ c), ρ ≤ (K.cone w).map (incl h) → w = c) :
    ∃ S' : K.Subdivision, S'.fan = S.starFan v := by
  classical
  have hvc : toReal v ∈ K.cone c := S.le_cone hρ (intrinsicInterior_subset hvρ)
  have hxcar := S.carried hρ hvρ hcar
  have hnot : ∀ {s t : K.Cell} (hst : s ≤ t) (hct : c ≤ t), ¬c ≤ s →
      toReal (inclZ hct v) ∉ (K.cone s).map (incl hst) := fun hst hct hcs hm =>
    hcs (le_of_incl_mem hvc hxcar hct hst (by rwa [toReal_inclZ] at hm))
  have hstar : ∀ t (hct : c ≤ t), IsFan (starSubdivision (S.fan t) (inclZ hct v)) ∧
      Subdivides (starSubdivision (S.fan t) (inclZ hct v)) (S.fan t) := fun t hct => by
    refine starSubdivisionIsFan _ _ _ (S.isFan t) (isPrimitive_inclZ hct hv) ?_
    rw [S.support_fan, toReal_inclZ]
    exact (mem_cone_iff hct).1 hvc
  have hfan : ∀ t, IsFan (S.starFan v t) ∧ Subdivides (S.starFan v t) (K.faces t) := fun t => by
    by_cases hct : c ≤ t
    · rw [S.starFan_of_le v hct]
      exact ⟨(hstar t hct).1, (hstar t hct).2.trans (S.subdivides t)⟩
    · rw [S.starFan_of_not_le v hct]
      exact ⟨S.isFan t, S.subdivides t⟩
  have hmem : ∀ {s t : K.Cell} (h : s ≤ t) τ,
      τ ∈ S.starFan v s ↔ τ.map (incl h) ∈ S.starFan v t := by
    intro s t h τ
    by_cases hcs : c ≤ s
    · rw [S.starFan_of_le v hcs, S.starFan_of_le v (hcs.trans h), inclZ_trans hcs h]
      exact S.mem_starSubdivision_iff h (inclZ hcs v) τ
    · by_cases hct : c ≤ t
      · rw [S.starFan_of_not_le v hcs, S.starFan_of_le v hct]
        exact S.mem_starSubdivision_iff_of_notMem h (hnot h hct hcs) τ
      · rw [S.starFan_of_not_le v hcs, S.starFan_of_not_le v hct]
        exact S.mem_iff h τ
  obtain ⟨φ, hφ, hφc⟩ := S.exists_support
  have hht : ∀ t, ∃ ε₀ : ℚ, 0 < ε₀ ∧ ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ →
      IsSupportFunction (S.starFan v t) (K.faces t) (fun u => φ t u + ε * S.starHt v t u) :=
    fun t => by
      by_cases hct : c ≤ t
      · rw [S.starFan_of_le v hct, S.starHt_of_le v hct]
        exact exists_eps_isSupportFunction (isFan_faces t) (S.isFan t) (hstar t hct).1
          (S.subdivides t) (hstar t hct).2 (hφ t)
          (isSupportFunction_starHeight (S.isFan t) (isPrimitive_inclZ hct hv))
      · rw [S.starFan_of_not_le v hct, S.starHt_of_not_le v hct]
        refine ⟨1, one_pos, fun ε _ _ => ?_⟩
        simp only [mul_zero, add_zero]
        exact hφ t
  have := Fintype.ofFinite K.Cell
  obtain ⟨ε, hε, hεall⟩ := exists_pos_rat_forall (Finset.univ : Finset K.Cell)
    (P := fun t ε => IsSupportFunction (S.starFan v t) (K.faces t)
      (fun u => φ t u + ε * S.starHt v t u)) fun t _ => hht t
  have hhc : ∀ {s t : K.Cell} (h : s ≤ t), ∀ u ∈ K.cone s,
      S.starHt v s u = S.starHt v t (incl h u) := by
    intro s t h u hu
    by_cases hcs : c ≤ s
    · rw [S.starHt_of_le v hcs, S.starHt_of_le v (hcs.trans h), inclZ_trans hcs h,
        toReal_inclZ h]
      exact S.starHeight_incl h _ u
    · rw [S.starHt_of_not_le v hcs]
      by_cases hct : c ≤ t
      · rw [S.starHt_of_le v hct]
        obtain ⟨σ, hσ, huσ⟩ := S.exists_mem ((mem_cone_iff h).1 hu)
        exact (starHeight_eq_zero (S.isFan t) (S.inf_mem hσ (isFace_map_incl h))
          (fun hm => hnot h hct hcs (Submodule.mem_inf.1 hm).2)
          (Submodule.mem_inf.2 ⟨huσ, u, hu, rfl⟩)).symm
      · rw [S.starHt_of_not_le v hct]
  refine ⟨⟨S.starFan v, fun t => (hfan t).1, fun t => (hfan t).2, hmem,
    ⟨fun t u => φ t u + ε * S.starHt v t u, fun t => hεall ε hε le_rfl t (Finset.mem_univ t),
      fun h u hu => ?_⟩⟩, rfl⟩
  show φ _ u + ε * S.starHt v _ u = φ _ (incl h u) + ε * S.starHt v _ (incl h u)
  rw [hφc h u hu, hhc h u hu]

end Subdivision

end ConeComplex

end Singularity
