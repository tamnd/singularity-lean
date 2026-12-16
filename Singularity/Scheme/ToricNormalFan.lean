/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricDual

/-!
# The normal fan of a monomial ideal

Step 1 of the proof of Proposition 6.4.6(2) of Volume 10 of the handbook. Let `σ` be a cone and
`a_1, ..., a_q` the exponents of a monomial ideal `I = (χ^{a_1}, ..., χ^{a_q})` of `A[S_σ]`. The
cone `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}` is where `χ^{a_j}` has the smallest order, and
the normal fan `Σ_I` is the set of faces of the cones `τ_1, ..., τ_q`. Then `Σ_I` is a fan, and
for `q ≥ 1` it subdivides the fan of faces of `σ`.

## The proof

The cone `τ_j` is the cut of `σ` by the rational half spaces `a_i - a_j ≥ 0`, so it is rational
polyhedral by duality (C1), `Singularity.Toric.IsRationalPolyhedral.inf_dual_cone`. Since
`a_k - a_j ≥ 0` on `τ_j`, the intersection `E = τ_j ∩ τ_k = τ_j ∩ (a_k - a_j)^⊥` is a face of
`τ_j`, and likewise of `τ_k`. For faces `D` of `τ_j` and `D'` of `τ_k` this gives the face
`D ∩ D'` of `D`, by the argument of Step 3 of the proof of Theorem 6.4.5(1): `D' ∩ E` is a face of
`E`, hence of `τ_j`, so `D ∩ D' = D ∩ (D' ∩ E)` is a face of `τ_j` inside `D`. It uses three facts
on faces: two faces of a cone meet in a face, a face of `σ` inside a cone `τ ≤ σ` is a face of
`τ`, and a face of a face of a rational polyhedral cone is a face of it. For the last, let
`τ = σ ∩ m^⊥` and `ρ = τ ∩ ℓ^⊥` with `σ = ⟨s⟩`. For `c` large, `ℓ + c m` is positive at the
`g ∈ s` with `m(g) > 0`, and `ℓ(g) ≥ 0` at the others, which lie in `τ`; so `ℓ + c m ∈ σ^∨`, and
it vanishes at `∑ c_g g` exactly when every `g` with `c_g > 0` has `m(g) = 0` and `ℓ(∑ c_g g) = 0`.

The faces of `τ_j = ⟨G_j⟩` are cones on subsets of `G_j`, so `Σ_I` is finite. Every `u ∈ σ` lies
in the `τ_j` for which `a_j(u)` is smallest, so the support of `Σ_I` is `σ`.

## Main results

* `Singularity.Toric.IsFace.inf`: two faces of a cone meet in a face.
* `Singularity.Toric.IsFace.of_le`: a face of `σ` inside a cone `τ ≤ σ` is a face of `τ`.
* `Singularity.Toric.IsFace.trans`: a face of a face of a rational polyhedral cone is a face.
* `Singularity.Toric.normalCone`: the cone `τ_j`, and `Singularity.Toric.normalFan`: the fan
  `Σ_I`.
* `Singularity.Toric.isFan_normalFan`: `Σ_I` is a fan.
* `Singularity.Toric.subdivides_normalFan`: for `q ≥ 1`, `Σ_I` subdivides the faces of `σ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

section Face

/-- Two faces of a cone meet in a face: if `τ_i = σ ∩ m_i^⊥`, then
`τ_1 ∩ τ_2 = σ ∩ (m_1 + m_2)^⊥`. -/
theorem IsFace.inf {τ₁ τ₂ σ : PointedCone ℝ (Fin r → ℝ)} (h₁ : IsFace τ₁ σ)
    (h₂ : IsFace τ₂ σ) : IsFace (τ₁ ⊓ τ₂) σ := by
  obtain ⟨m₁, hm₁, h₁⟩ := h₁
  obtain ⟨m₂, hm₂, h₂⟩ := h₂
  refine ⟨m₁ + m₂, add_mem hm₁ hm₂, fun u => ?_⟩
  rw [Submodule.mem_inf, h₁, h₂, add_dotProduct]
  constructor
  · rintro ⟨⟨hu, h1⟩, -, h2⟩
    exact ⟨hu, by rw [h1, h2, add_zero]⟩
  · rintro ⟨hu, h⟩
    have a1 := mem_dual.mp hm₁ u hu
    have a2 := mem_dual.mp hm₂ u hu
    exact ⟨⟨hu, by linarith⟩, hu, by linarith⟩

/-- A face of `σ` that lies in a cone `τ ≤ σ` is a face of `τ`. -/
theorem IsFace.of_le {ρ τ σ : PointedCone ℝ (Fin r → ℝ)} (h : IsFace ρ σ) (hρτ : ρ ≤ τ)
    (hτσ : τ ≤ σ) : IsFace ρ τ := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, mem_dual.mpr fun u hu => mem_dual.mp hm u (hτσ hu), fun u => ?_⟩
  exact ⟨fun hu => ⟨hρτ hu, ((h u).mp hu).2⟩, fun ⟨hu, h0⟩ => (h u).mpr ⟨hτσ hu, h0⟩⟩

/-- A face of a face of a rational polyhedral cone `σ = ⟨s⟩` is a face of `σ`: if
`τ = σ ∩ m^⊥` and `ρ = τ ∩ ℓ^⊥`, then `ρ = σ ∩ (ℓ + c m)^⊥` for `c` large. -/
theorem IsFace.trans {ρ τ σ : PointedCone ℝ (Fin r → ℝ)} (hρ : IsFace ρ τ) (hτ : IsFace τ σ)
    (hσ : IsRationalPolyhedral σ) : IsFace ρ σ := by
  obtain ⟨s, rfl⟩ := hσ
  obtain ⟨ℓ, hℓ, hρ⟩ := hρ
  obtain ⟨m, hm, hτ⟩ := hτ
  set c : ℝ := ∑ g ∈ s, |ℓ ⬝ᵥ toReal g / m ⬝ᵥ toReal g| + 1
  have hpos : ∀ g ∈ s, 0 < m ⬝ᵥ toReal g → 0 < ℓ ⬝ᵥ toReal g + c * m ⬝ᵥ toReal g := by
    intro g hg hmg
    have h1 : |ℓ ⬝ᵥ toReal g / m ⬝ᵥ toReal g| < c :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun g => |ℓ ⬝ᵥ toReal g / m ⬝ᵥ toReal g|)
        (fun _ _ => abs_nonneg _) hg) (lt_add_one _)
    have h2 := (lt_div_iff₀ hmg).mp (abs_lt.mp h1).1
    linarith
  have hgen : ∀ g ∈ s, 0 ≤ ℓ ⬝ᵥ toReal g + c * m ⬝ᵥ toReal g := by
    intro g hg
    rcases (mem_dual_cone_iff.mp hm g hg).lt_or_eq with hmg | hmg
    · exact (hpos g hg hmg).le
    · have hgτ : toReal g ∈ τ := (hτ _).mpr ⟨toReal_mem_cone hg, hmg.symm⟩
      rw [← hmg, mul_zero, add_zero]
      exact mem_dual.mp hℓ _ hgτ
  have hdual : ℓ + c • m ∈ dual (cone s) := mem_dual_cone_iff.mpr fun g hg => by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact hgen g hg
  refine ⟨ℓ + c • m, hdual, fun u => ?_⟩
  rw [hρ, hτ, add_dotProduct, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨⟨hu, hmu⟩, hℓu⟩
    exact ⟨hu, by rw [hmu, hℓu, mul_zero, add_zero]⟩
  · rintro ⟨hu, h0⟩
    obtain ⟨w, hw, rfl⟩ := mem_cone_iff_exists_sum.mp hu
    have hsum : ∑ g ∈ s, w g * (ℓ ⬝ᵥ toReal g + c * m ⬝ᵥ toReal g) = 0 := by
      rw [← h0]
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun g hg =>
      mul_nonneg (hw g) (hgen g hg)).mp hsum
    have hm0 : m ⬝ᵥ ∑ g ∈ s, w g • toReal g = 0 := by
      rw [dotProduct_sum]
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [dotProduct_smul, smul_eq_mul]
      rcases (mem_dual_cone_iff.mp hm g hg).lt_or_eq with hmg | hmg
      · rcases mul_eq_zero.mp (hterm g hg) with h | h
        · rw [h, zero_mul]
        · exact absurd h (hpos g hg hmg).ne'
      · rw [← hmg, mul_zero]
    rw [hm0, mul_zero, add_zero] at h0
    exact ⟨⟨hu, hm0⟩, h0⟩

/-- If two cones `C` and `C'` meet in a face of each, then a face `D` of `C` and a face `D'` of
`C'` meet in a face of `D`, when `C` is rational polyhedral. -/
theorem IsFace.inf_of_isFace_inf {D D' C C' : PointedCone ℝ (Fin r → ℝ)}
    (hC : IsRationalPolyhedral C) (hD : IsFace D C) (hD' : IsFace D' C')
    (hE : IsFace (C ⊓ C') C) (hE' : IsFace (C ⊓ C') C') : IsFace (D ⊓ D') D := by
  have hG : IsFace (D' ⊓ (C ⊓ C')) C :=
    ((hD'.inf hE').of_le inf_le_right inf_le_right).trans hE hC
  have e : D ⊓ (D' ⊓ (C ⊓ C')) = D ⊓ D' :=
    le_antisymm (inf_le_inf_left _ inf_le_left) (le_inf inf_le_left (le_inf inf_le_right
      (le_inf (inf_le_left.trans hD.le) (inf_le_right.trans hD'.le))))
  rw [← e]
  exact (hD.inf hG).of_le inf_le_left hD.le

end Face

section NormalFan

variable {q : ℕ}

/-- The cone `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}` where the monomial `χ^{a_j}` has the
smallest order, written as the cut `σ ∩ ⟨a_i - a_j⟩^∨` of `σ` by rational half spaces. -/
noncomputable def normalCone (σ : PointedCone ℝ (Fin r → ℝ)) (a : Fin q → Fin r → ℤ)
    (j : Fin q) : PointedCone ℝ (Fin r → ℝ) :=
  σ ⊓ dual (cone (Finset.univ.image fun i => a i - a j))

/-- The normal fan `Σ_I` of the Newton polyhedron of `I = (χ^{a_1}, ..., χ^{a_q})`: the faces
of the cones `τ_1, ..., τ_q`. -/
def normalFan (σ : PointedCone ℝ (Fin r → ℝ)) (a : Fin q → Fin r → ℤ) :
    Set (PointedCone ℝ (Fin r → ℝ)) :=
  {τ | ∃ j, IsFace τ (normalCone σ a j)}

variable {σ : PointedCone ℝ (Fin r → ℝ)} {a : Fin q → Fin r → ℤ}

/-- A point lies in `τ_j` exactly when it lies in `σ` and `a_j(u) ≤ a_i(u)` for all `i`. -/
theorem mem_normalCone {j : Fin q} {u : Fin r → ℝ} :
    u ∈ normalCone σ a j ↔ u ∈ σ ∧ ∀ i, toReal (a j) ⬝ᵥ u ≤ toReal (a i) ⬝ᵥ u := by
  simp only [normalCone, Submodule.mem_inf, mem_dual_cone_iff, Finset.mem_image,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, toReal_sub',
    sub_dotProduct, sub_nonneg, dotProduct_comm u]

/-- The cone `τ_j` lies in `σ`. -/
theorem normalCone_le (j : Fin q) : normalCone σ a j ≤ σ :=
  inf_le_left

/-- The cone `τ_j` of a rational polyhedral cone `σ` is rational polyhedral, by (C1). -/
theorem IsRationalPolyhedral.normalCone (hσ : IsRationalPolyhedral σ) (a : Fin q → Fin r → ℤ)
    (j : Fin q) : IsRationalPolyhedral (Toric.normalCone σ a j) :=
  hσ.inf_dual_cone _

/-- The cones `τ_j` and `τ_k` meet in the face `τ_j ∩ (a_k - a_j)^⊥` of `τ_j`. -/
theorem isFace_normalCone_inf (j k : Fin q) :
    IsFace (normalCone σ a j ⊓ normalCone σ a k) (normalCone σ a j) := by
  refine ⟨toReal (a k) - toReal (a j), mem_dual.mpr fun u hu => ?_, fun u => ?_⟩
  · rw [sub_dotProduct, sub_nonneg]
    exact (mem_normalCone.mp hu).2 k
  · rw [Submodule.mem_inf, sub_dotProduct, sub_eq_zero, mem_normalCone, mem_normalCone]
    constructor
    · rintro ⟨⟨hu, hj⟩, -, hk⟩
      exact ⟨⟨hu, hj⟩, le_antisymm (hk j) (hj k)⟩
    · rintro ⟨⟨hu, hj⟩, h⟩
      exact ⟨⟨hu, hj⟩, hu, fun i => h ▸ hj i⟩

/-- **Proposition 6.4.6(2), Step 1, first half.** For a cone `σ` (rational polyhedral, with no
line), the normal fan `Σ_I` is a fan. -/
theorem isFan_normalFan (hσ : IsToricCone σ) (a : Fin q → Fin r → ℤ) :
    IsFan (normalFan σ a) := by
  classical
  have hrp := hσ.1.normalCone a
  choose G hG using hrp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Set.finite_iUnion fun j => ((G j).powerset.image cone).finite_toSet).subset ?_
    rintro τ ⟨j, hj⟩
    rw [hG j] at hj
    obtain ⟨t, ht, rfl⟩ := hj.exists_subset
    exact Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨t, Finset.mem_powerset.mpr ht, rfl⟩)⟩
  · rintro τ ⟨j, hj⟩
    have hle : τ ≤ σ := hj.le.trans (normalCone_le j)
    have hj' := hj
    rw [hG j] at hj'
    obtain ⟨t, -, ht⟩ := hj'.exists_subset
    exact ⟨⟨t, ht⟩, fun u hu hnu => hσ.2 u (hle hu) (hle hnu)⟩
  · rintro τ ⟨j, hj⟩ ρ hρ
    exact ⟨j, hρ.trans hj (hσ.1.normalCone a j)⟩
  · rintro D ⟨j, hD⟩ D' ⟨k, hD'⟩
    have hkj : IsFace (normalCone σ a j ⊓ normalCone σ a k) (normalCone σ a k) := by
      rw [inf_comm]
      exact isFace_normalCone_inf k j
    refine ⟨IsFace.inf_of_isFace_inf (hσ.1.normalCone a j) hD hD'
      (isFace_normalCone_inf j k) hkj, ?_⟩
    rw [inf_comm]
    refine IsFace.inf_of_isFace_inf (hσ.1.normalCone a k) hD' hD
      (isFace_normalCone_inf k j) ?_
    rw [inf_comm]
    exact isFace_normalCone_inf j k

/-- A cone is a face of itself, cut out by `m = 0`. -/
theorem isFace_refl (σ : PointedCone ℝ (Fin r → ℝ)) : IsFace σ σ :=
  ⟨0, mem_dual.mpr fun _ _ => by rw [zero_dotProduct], fun _ => by
    rw [zero_dotProduct]
    exact (and_iff_left rfl).symm⟩

/-- **Proposition 6.4.6(2), Step 1, second half.** For `q ≥ 1` the normal fan `Σ_I` subdivides
the fan of faces of `σ`: its cones lie in `σ`, and its support is `σ`. -/
theorem subdivides_normalFan [Nonempty (Fin q)] (σ : PointedCone ℝ (Fin r → ℝ))
    (a : Fin q → Fin r → ℤ) : Subdivides (normalFan σ a) {τ | IsFace τ σ} := by
  refine ⟨fun τ ⟨j, hj⟩ => ⟨σ, isFace_refl σ, hj.le.trans (normalCone_le j)⟩, ?_⟩
  ext u
  simp only [support, Set.mem_iUnion, SetLike.mem_coe, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨τ, ⟨j, hj⟩, hu⟩
    exact ⟨σ, isFace_refl σ, normalCone_le j (hj.le hu)⟩
  · rintro ⟨τ, hτ, hu⟩
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image (fun i => toReal (a i) ⬝ᵥ u)
      Finset.univ_nonempty
    exact ⟨normalCone σ a j, ⟨j, isFace_refl _⟩,
      mem_normalCone.mpr ⟨hτ.le hu, fun i => hj i (Finset.mem_univ i)⟩⟩

end NormalFan

end Toric

end Singularity
