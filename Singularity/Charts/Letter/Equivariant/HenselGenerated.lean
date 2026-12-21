/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.Letter.Equivariant.Family
import Singularity.Charts.Letter.Equivariant.SimpleRoot
import Singularity.Charts.Letter.Equivariant.SimpleUnitRoot
import Singularity.Monomialization.Chart.HenselRootExists

/-!
# The Gauss family of an isometric family is Henselian generated

Let `κ` be algebraically closed, `K` a subfield of `Ω = κ((t^ℝ))`, `a` a Gauss tuple of radius
`1` over `K` and `Φ` an isometric family over `(K, a)`. Every element `x` of the closed unit ball
of the henselization `E` of `F = K(a)` is `P₁(Z) / P₂(Z)` with `|P₂(Z)| = 1`, where `Z ∈ E` is a
simple root of its minimal polynomial `M` over `F`, `|M'(Z)| = 1` and `|Z + 1| < 1`, and `M`,
`P₁`, `P₂` have coefficients in `F` of absolute value at most `1`.

## Main results

* `Singularity.Charts.Bridge.IsometricFamily.mem_toGaussFamily_baseField`: the base field of the
  Gauss family of `Φ` is `K(a)`.
* `Singularity.Charts.Bridge.IsometricFamily.toGaussFamily_isHenselianGenerated`: the Gauss
  family of `Φ` is Henselian generated.

## The proof

`x` lies in `F(θ) ⊆ F(Z)` for a Hensel root `θ ∈ E` and a simple unit root `Z ∈ E`. The
simple-root quotient at `θ₀ = -1` writes `x` as `P₁(Z) / P₂(Z)`, and `M`, `P₁`, `P₂` lift to `E[X]`.
-/

open Polynomial

namespace Singularity.Charts

universe u

open Monomialization Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

namespace Bridge.IsometricFamily

/-- The base field `k(ι(K), a)` of the Gauss family of `Φ` is `K(a)`, read in the henselization
`E` of `K(a)`. -/
theorem mem_toGaussFamily_baseField (Φ : IsometricFamily K a) (ha : IsGaussTuple K a 1)
    {x : henselizationField (adjoinTuple K a)} :
    x ∈ (Φ.toGaussFamily ha).baseField ↔ (x : HahnSeries ℝ κ) ∈ adjoinTuple K a := by
  have h : (Φ.toGaussFamily ha).baseField.map (henselizationField (adjoinTuple K a)).val =
      adjoinTuple K a := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · rw [Letter.GaussFamily.baseField, IntermediateField.adjoin_map]
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨_, ⟨f, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · exact IntermediateField.subset_adjoin k _ (Or.inl f.2)
      · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
    · rintro f (hf | ⟨i, rfl⟩)
      · exact (IntermediateField.mem_map _).2
          ⟨_, IntermediateField.subset_adjoin k _ (Or.inl ⟨⟨f, hf⟩, rfl⟩), rfl⟩
      · exact (IntermediateField.mem_map _).2
          ⟨_, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩), rfl⟩
  refine ⟨fun hx => h.le ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩), fun hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 (h.ge hx)
  exact (Subtype.ext hyx : y = x) ▸ hy

/-- A polynomial over `Ω` with coefficients in `K(a)` of absolute value at most `1` lifts to a
polynomial over `E` with coefficients in the base field, keeping values and derivatives. -/
private theorem exists_lift_of_coeff_mem (Φ : IsometricFamily K a) (ha : IsGaussTuple K a 1)
    {P : Polynomial (HahnSeries ℝ κ)} (hPF : ∀ i, P.coeff i ∈ adjoinTuple K a)
    (hP1 : Letter.CoeffsAbsLeOne P) :
    ∃ Q : Polynomial (henselizationField (adjoinTuple K a)),
      (∀ i, Q.coeff i ∈ (Φ.toGaussFamily ha).baseField ∧
        absVal (Q.coeff i : HahnSeries ℝ κ) ≤ 1) ∧
      ∀ θ : henselizationField (adjoinTuple K a), (↑(Q.eval θ) : HahnSeries ℝ κ) =
        P.eval (θ : HahnSeries ℝ κ) ∧
        (↑(Q.derivative.eval θ) : HahnSeries ℝ κ) = P.derivative.eval (θ : HahnSeries ℝ κ) := by
  have hl : P ∈ lifts (algebraMap (henselizationField (adjoinTuple K a)) (HahnSeries ℝ κ)) :=
    (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, le_henselizationField _ (hPF n)⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := (mem_lifts P).1 hl
  have heval (R : Polynomial (henselizationField (adjoinTuple K a))) (θ) :
      algebraMap _ (HahnSeries ℝ κ) (R.eval θ) =
        (R.map (algebraMap _ (HahnSeries ℝ κ))).eval (algebraMap _ (HahnSeries ℝ κ) θ) := by
    rw [eval_map, eval₂_at_apply]
  refine ⟨Q, fun i => ⟨(mem_toGaussFamily_baseField Φ ha).2 ?_, ?_⟩, fun θ => ⟨heval Q θ, ?_⟩⟩
  · simpa only [coeff_map, IntermediateField.algebraMap_apply] using hPF i
  · simpa only [coeff_map, IntermediateField.algebraMap_apply] using hP1 i
  · rw [derivative_map]
    exact heval _ θ

/-- **The Gauss family of an isometric family is Henselian generated.** Over an algebraically
closed `κ`, every element of the closed unit ball of the henselization of `K(a)` is a quotient of
values at a simple unit root, as in `GaussFamily.IsHenselianGenerated`. -/
theorem toGaussFamily_isHenselianGenerated [IsAlgClosed κ] (Φ : IsometricFamily K a)
    (ha : IsGaussTuple K a 1) : (Φ.toGaussFamily ha).IsHenselianGenerated := by
  have : IsAlgClosed (HahnSeries ℝ κ) := isAlgClosed_model.1
  intro x hx
  have hxh : (x : HahnSeries ℝ κ) ∈ Monomialization.henselizationIn (adjoinTuple K a) := by
    rw [← SetLike.mem_coe, ← Charts.henselization_eq_henselizationIn,
      ← coe_henselizationField]
    exact x.2
  -- A Hensel root `θ` with `x ∈ F(θ)`, and a simple unit root `Z` with `F(θ) ⊆ F(Z)`.
  obtain ⟨A, G, θ₀, θ, hA, ⟨hGc, hGm, hθ₀, hGs, hGθ, hθθ₀⟩, -, hS, hθ⟩ :=
    Monomialization.exists_isHenselRootNear_of_subset_henselizationIn (adjoinTuple K a)
      {(x : HahnSeries ℝ κ)} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hxh)
  obtain ⟨Z, hZ, hle, hM, hd, hZ1⟩ := Letter.exists_simpleUnitRoot_of_isHenselRoot hA.1 hA.2.2
    (G := G) (θ₀ := θ₀) (θ := θ) ⟨hGm, hGc, hθ₀, hGs, hGθ, hθθ₀⟩
    (by rw [Charts.henselization_eq_henselizationIn]; exact hθ)
  have hZE := (Set.ext_iff.1 (coe_henselizationField (adjoinTuple K a)) Z).2 hZ
  have hxθ : (x : HahnSeries ℝ κ) ∈ adjoinTuple K a ⊔ IntermediateField.adjoin k {θ} := by
    have h1 := (IntermediateField.mem_restrictScalars k).2
      (hS (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
    rw [IntermediateField.restrictScalars_adjoin] at h1
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rintro _ (hy | hy)
    · exact (le_sup_left : adjoinTuple K a ≤ _ ⊔ IntermediateField.adjoin k {θ}) hy
    · rw [Set.mem_singleton_iff.1 hy]
      exact (le_sup_right : IntermediateField.adjoin k {θ} ≤ adjoinTuple K a ⊔ _)
        (IntermediateField.mem_adjoin_simple_self k θ)
  -- The simple-root quotient at `θ₀ = -1`.
  obtain ⟨P₁, P₂, h1F, h1, h2F, h2, hP₂, hxP⟩ := Letter.exists_eq_eval_div_eval_of_minpoly
    (mem_henselizationField.1 hZE).1 (IsAlgClosed.splits _) hM hd (neg_mem (one_mem _))
    (by simp) (by rwa [sub_neg_eq_add]) (hle hxθ) hx
  -- The lifts of `M`, `P₁` and `P₂` to `E[X]`.
  obtain ⟨G', hG'c, hG'e⟩ := exists_lift_of_coeff_mem Φ ha (fun i => by
    rw [coeff_map]
    exact ((minpoly (adjoinTuple K a) Z).coeff i).2) hM
  obtain ⟨Q₁, hQ₁c, hQ₁e⟩ := exists_lift_of_coeff_mem Φ ha h1F h1
  obtain ⟨Q₂, hQ₂c, hQ₂e⟩ := exists_lift_of_coeff_mem Φ ha h2F h2
  refine ⟨⟨Z, hZE⟩, -1, G', Q₁, Q₂, hG'c, hQ₁c, hQ₂c, neg_mem (one_mem _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change absVal (-1 : HahnSeries ℝ κ) ≤ 1
    simp
  · change absVal (Z - -1) < 1
    rwa [sub_neg_eq_add]
  · exact Subtype.ext ((hG'e _).1.trans ((eval_map_algebraMap _ _).trans (minpoly.aeval _ _)))
  · rw [(hG'e _).2]
    exact hd
  · rw [(hQ₂e _).1]
    exact hP₂
  · apply Subtype.ext
    rw [IntermediateField.coe_div, (hQ₁e _).1, (hQ₂e _).1]
    exact hxP

end Bridge.IsometricFamily

end Singularity.Charts
