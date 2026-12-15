/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeNoBall

/-!
# The old witnesses on a ball tube

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` (`Singularity.LinkFrame.BallTube`) and `z` a point of `C` where the amount `T` of the ball and the boundary lie in the maximal ideal. A witness of `A` at the image of `z` gives a witness of `C` at `z`: its normalized expansion on `C` is a unit series, congruent modulo the maximal ideal to the image of the normalized expansion on `A`, with the variables renamed.

## Main results

* `Singularity.LinkFrame.BallTube.exists_coeff_mem_of_ball`: the coefficients with a positive ball entry lie in the maximal ideal.
* `Singularity.LinkFrame.BallTube.old_witness` (RED): the old witnesses on `C`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

section MvCoeffsIn

variable {R K σ : Type*} [CommRing R] [CommRing K] [Algebra R K]

private theorem mvCoeffsIn_map (S : MvPowerSeries σ R) :
    MvCoeffsIn (⊤ : Ideal R) (MvPowerSeries.map (algebraMap R K) S) :=
  fun d => ⟨MvPowerSeries.coeff d S, Submodule.mem_top, by rw [MvPowerSeries.coeff_map]⟩

private theorem mvCoeffsIn_C {I : Ideal R} {y : R} (hy : y ∈ I) :
    MvCoeffsIn I (MvPowerSeries.C (algebraMap R K y) : MvPowerSeries σ K) := by
  classical
  intro d
  refine ⟨if d = 0 then y else 0, by split_ifs <;> simp [hy], ?_⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs <;> simp

private theorem MvCoeffsIn.rename' {τ : Type*} {I : Ideal R} {S : MvPowerSeries σ K}
    (hS : MvCoeffsIn I S) (e : σ ↪ τ) : MvCoeffsIn I (MvPowerSeries.rename e S) := by
  classical
  intro d
  by_cases hd : ∃ d', Finsupp.embDomain e d' = d
  · obtain ⟨d', rfl⟩ := hd
    rw [MvPowerSeries.coeff_embDomain_rename]
    exact hS d'
  · refine ⟨0, I.zero_mem, ?_⟩
    rw [map_zero, MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨d', h⟩ =>
      hd ⟨d', (Finsupp.embDomain_eq_mapDomain _ _).trans h⟩]

private theorem MvCoeffsIn.map_top {R' K' : Type*} [CommRing R'] [CommRing K'] [Algebra R' K']
    (φ : R →+* R') (ι : K →+* K') (h : ∀ y, ι (algebraMap R K y) = algebraMap R' K' (φ y))
    {S : MvPowerSeries σ K} (hS : MvCoeffsIn (⊤ : Ideal R) S) :
    MvCoeffsIn (⊤ : Ideal R') (MvPowerSeries.map ι S) := fun d => by
  obtain ⟨y, -, e⟩ := hS d
  exact ⟨φ y, Submodule.mem_top, by rw [MvPowerSeries.coeff_map, ← e, h]⟩

end MvCoeffsIn

namespace LinkFrame

variable {k : Type u} [Field k]

/-- The coefficients of a normalized expansion. -/
private theorem coeff_normalizedExpansion (B : LinkFrame.{u} k)
    (τ : B.X.functionField →+* MvPowerSeries (Fin B.rank) B.X.functionField) {z : B.X}
    (a n u : B.X.presheaf.stalk z) (d : Fin B.rank ⊕ Fin B.chainLength →₀ ℕ) :
    MvPowerSeries.coeff d (B.normalizedExpansion τ a n u) =
      (algebraMap _ B.X.functionField n)⁻¹ * (algebraMap _ B.X.functionField a ^
        (∑ i, B.level i * (Finsupp.sumFinsuppEquivProdFinsupp d).2 i) *
        MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
          (τ (iterCoeff (B.chainAt z) (Finsupp.sumFinsuppEquivProdFinsupp d).2
            (algebraMap _ B.X.functionField (n * u))))) := by
  rw [normalizedExpansion, MvPowerSeries.coeff_C_mul]
  rfl

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- **RED, the ball part.** At an index with a positive ball entry, the coefficient of the normalized expansion on `C` of the image of a witness of `A` lies in the maximal ideal. The ball brings a factor `T^(E - s)` and the translation of `T` a factor `a^(N_T s)`, where `E ≥ 1` is the total ball exponent, `s` the exponent of the translation of `T` and `N_T ≥ 1`; the remaining factor is integral by S2.3 on `A`. -/
theorem exists_coeff_mem_of_ball (hA : A.ChainConditions)
    {τA : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    {τC : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτA : A.IsTorusExpansion τA) (hτC : C.IsTorusExpansion τC) {z : C.X}
    (hz : stalkIdeal C.boundary z ≤ maximalIdeal (C.X.presheaf.stalk z))
    (hT : Tb.TGerm z ∈ maximalIdeal (C.X.presheaf.stalk z))
    {a n : A.X.presheaf.stalk (Tb.base z)} (ha : stalkIdeal A.boundary (Tb.base z) = Ideal.span {a})
    (hn : A.IsBoundaryMonomialAt (Tb.base z) n) (u : A.X.presheaf.stalk (Tb.base z))
    (d₂ : Fin C.chainLength → ℕ) (hd₂ : ∃ j, d₂ (ballIdx Tb.hlen j) ≠ 0) (d₁ : Fin C.rank →₀ ℕ) :
    ∃ y ∈ maximalIdeal (C.X.presheaf.stalk z), algebraMap _ C.X.functionField y =
      (algebraMap _ C.X.functionField ((Tb.base.stalkMap z).hom n))⁻¹ *
        (algebraMap _ C.X.functionField ((Tb.base.stalkMap z).hom a) ^ (∑ i, C.level i * d₂ i) *
          MvPowerSeries.coeff d₁ (τC (iterCoeff (C.chainAt z) d₂ (algebraMap _ C.X.functionField
            ((Tb.base.stalkMap z).hom n * (Tb.base.stalkMap z).hom u))))) := by
  classical
  set φ := (Tb.base.stalkMap z).hom
  have hι : ∀ g, Tb.ι (algebraMap _ _ g) = algebraMap _ C.X.functionField (φ g) :=
    fun g => RingHom.congr_fun (Tb.hι z) g
  rw [iterCoeff_chainAt]
  split_ifs with hdom
  swap
  · exact ⟨0, zero_mem _, by simp⟩
  have hAc : ∀ f, iterCoeff (A.chainAt (Tb.base z)) (fun i => d₂ (oldIdx Tb.hlen i)) f =
      iterCoeff A.flow (fun i => d₂ (oldIdx Tb.hlen i)) f := fun f => by
    rw [iterCoeff_chainAt, ite_eq_left fun i hi => hdom _ (mt (Tb.dom_old i z).1 hi)]
  rw [← map_mul φ, ← hι (n * u), Tb.iterCoeff_ι]
  split_ifs with hcube
  swap
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨g, hg⟩ := Tb.exists_iterCoeff_baseBall z ha hn (fun j => d₂ (ballIdx Tb.hlen j)) u
  rw [← hg]
  set E := ∑ j, d₂ (ballIdx Tb.hlen j)
  set s := d₂ (cubeIdx Tb.hlen Tb.iT)
  have hSA : MvCoeffsIn (⊤ : Ideal (A.X.presheaf.stalk (Tb.base z)))
      (MvPowerSeries.C ((algebraMap _ A.X.functionField n)⁻¹ *
        algebraMap _ A.X.functionField a ^ (∑ i, A.level i * d₂ (oldIdx Tb.hlen i))) *
        τA (iterCoeff A.flow (fun i => d₂ (oldIdx Tb.hlen i))
          (algebraMap _ A.X.functionField (n * g)))) := fun d₁' => by
    obtain ⟨y, hy⟩ := hA.coeffsIn_normalizedExpansion hτA ha hn g
      (Finsupp.sumFinsuppEquivProdFinsupp.symm
        (d₁', Finsupp.equivFunOnFinite.symm fun i => d₂ (oldIdx Tb.hlen i)))
    refine ⟨y, Submodule.mem_top, ?_⟩
    rw [hy, coeff_normalizedExpansion, MvPowerSeries.coeff_C_mul]
    simp only [Equiv.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm, mul_assoc, hAc]
  have hL : ∑ i, C.level i * d₂ i =
      ∑ i, A.level i * d₂ (oldIdx Tb.hlen i) + C.level (cubeIdx Tb.hlen Tb.iT) * s := by
    rw [sum_idx Tb.hlen]
    simp only [Tb.level_oldIdx, Tb.level_ballIdx, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single Tb.iT fun w hw => by rw [hcube w hw, mul_zero]]
  have key : MvPowerSeries.C ((algebraMap _ C.X.functionField (φ n))⁻¹ *
      algebraMap _ C.X.functionField (φ a) ^ (∑ i, C.level i * d₂ i)) *
      τC ((E.choose s : C.X.functionField) * Tb.t Tb.iT ^ (E - s) *
        Tb.ι (iterCoeff A.flow (fun i => d₂ (oldIdx Tb.hlen i))
          (algebraMap _ A.X.functionField (n * g)))) =
      MvPowerSeries.C (algebraMap _ C.X.functionField ((E.choose s : C.X.presheaf.stalk z) *
        Tb.TGerm z ^ (E - s) * φ a ^ (C.level (cubeIdx Tb.hlen Tb.iT) * s))) *
      ((1 + MvPowerSeries.X (Tb.eT Tb.iT)) ^ (E - s) *
        MvPowerSeries.rename Tb.eA (MvPowerSeries.map Tb.ι (MvPowerSeries.C
          ((algebraMap _ A.X.functionField n)⁻¹ *
            algebraMap _ A.X.functionField a ^ (∑ i, A.level i * d₂ (oldIdx Tb.hlen i))) *
          τA (iterCoeff A.flow (fun i => d₂ (oldIdx Tb.hlen i))
            (algebraMap _ A.X.functionField (n * g)))))) := by
    rw [hL, map_mul τC, map_mul τC, map_natCast τC, map_pow τC, Tb.torus_t hτC,
      Tb.torus_comp hτA hτC, map_mul (MvPowerSeries.map Tb.ι), MvPowerSeries.map_C,
      map_mul (MvPowerSeries.rename _), MvPowerSeries.rename_C, map_mul Tb.ι, map_inv₀, map_pow,
      hι, hι, TGerm]
    simp only [map_mul, map_pow, map_natCast, Tb.algebraMap_tGerm, pow_add, pow_mul, mul_pow]
    ring
  have h1X : MvCoeffsIn (⊤ : Ideal (C.X.presheaf.stalk z))
      ((1 + MvPowerSeries.X (Tb.eT Tb.iT) : MvPowerSeries (Fin C.rank) C.X.functionField) ^
        (E - s)) := by
    rw [show (1 + MvPowerSeries.X (Tb.eT Tb.iT) : MvPowerSeries (Fin C.rank) C.X.functionField) ^
        (E - s) = MvPowerSeries.map (algebraMap (C.X.presheaf.stalk z) C.X.functionField)
          ((1 + MvPowerSeries.X (Tb.eT Tb.iT)) ^ (E - s)) by
      rw [map_pow, map_add, map_one, MvPowerSeries.map_X]]
    exact mvCoeffsIn_map _
  have hE : 1 ≤ E := by
    obtain ⟨j, hj⟩ := hd₂
    exact (Nat.pos_of_ne_zero hj).trans_le (Finset.single_le_sum
      (f := fun j => d₂ (ballIdx Tb.hlen j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hφa : φ a ∈ maximalIdeal (C.X.presheaf.stalk z) := hz (by
    rw [Tb.boundary z, ha, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton_self _)
  have hm0 : (E.choose s : C.X.presheaf.stalk z) * Tb.TGerm z ^ (E - s) *
      φ a ^ (C.level (cubeIdx Tb.hlen Tb.iT) * s) ∈ maximalIdeal (C.X.presheaf.stalk z) := by
    by_cases hs : s = 0
    · rw [hs, mul_zero, pow_zero, mul_one]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hT _ (by omega))
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hφa _
        (Nat.mul_pos (Tb.cube_level Tb.iT) (Nat.pos_of_ne_zero hs)))
  obtain ⟨y, hy, hye⟩ :=
    ((mvCoeffsIn_C hm0).mul (h1X.mul ((hSA.map_top φ Tb.ι hι).rename' Tb.eA))) d₁
  rw [Ideal.top_mul, Ideal.mul_top] at hy
  refine ⟨y, hy, ?_⟩
  rw [hye, ← key, MvPowerSeries.coeff_C_mul, mul_assoc]

/-- **RED, the old witnesses on `C`.** Let `n u` be a witness of `A` at the image of `z`, where `T` and the boundary lie in the maximal ideal. Its image on `C` is a witness: the normalized expansion is a unit series, congruent modulo the maximal ideal to the image of the normalized expansion on `A`, with the variables renamed along `eOld`. Off the ball this is the witness map of `C` without its ball; on the ball it is `exists_coeff_mem_of_ball`. -/
theorem old_witness (hA : A.ChainConditions) (hC : C.ChainConditions)
    {τA : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    {τC : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτA : A.IsTorusExpansion τA) (hτC : C.IsTorusExpansion τC) {z : C.X}
    (hz : stalkIdeal C.boundary z ≤ maximalIdeal (C.X.presheaf.stalk z))
    (hT : Tb.TGerm z ∈ maximalIdeal (C.X.presheaf.stalk z))
    {a n u : A.X.presheaf.stalk (Tb.base z)} (ha : stalkIdeal A.boundary (Tb.base z) = Ideal.span {a})
    (hn : A.IsBoundaryMonomialAt (Tb.base z) n)
    (hu : A.IsUnitSeriesAt (Tb.base z) (A.normalizedExpansion τA a n u)) :
    C.IsUnitSeriesAt z (C.normalizedExpansion τC ((Tb.base.stalkMap z).hom a)
      ((Tb.base.stalkMap z).hom n) ((Tb.base.stalkMap z).hom u)) ∧
    ∀ d, ∃ y ∈ maximalIdeal (C.X.presheaf.stalk z), algebraMap _ C.X.functionField y =
      MvPowerSeries.coeff d (C.normalizedExpansion τC ((Tb.base.stalkMap z).hom a)
        ((Tb.base.stalkMap z).hom n) ((Tb.base.stalkMap z).hom u)) -
      MvPowerSeries.coeff d (MvPowerSeries.rename Tb.eOld
        (MvPowerSeries.map Tb.ι (A.normalizedExpansion τA a n u))) := by
  classical
  set φ := (Tb.base.stalkMap z).hom
  have hι : ∀ g, Tb.ι (algebraMap _ _ g) = algebraMap _ C.X.functionField (φ g) :=
    fun g => RingHom.congr_fun (Tb.hι z) g
  have hmap : Tb.noBall.normalizedExpansion τC (φ a) (φ n) (φ u) =
      MvPowerSeries.rename Tb.eOld (MvPowerSeries.map Tb.ι (A.normalizedExpansion τA a n u)) :=
    (Tb.witnessMap z).normalizedExpansion_map hτA hτC a n u
  have hdiff : ∀ d, ∃ y ∈ maximalIdeal (C.X.presheaf.stalk z), algebraMap _ C.X.functionField y =
      MvPowerSeries.coeff d (C.normalizedExpansion τC (φ a) (φ n) (φ u)) -
      MvPowerSeries.coeff d (MvPowerSeries.rename Tb.eOld
        (MvPowerSeries.map Tb.ι (A.normalizedExpansion τA a n u))) := by
    intro d
    rw [← hmap, coeff_normalizedExpansion C τC (φ a) (φ n) (φ u) d]
    erw [coeff_normalizedExpansion Tb.noBall τC (φ a) (φ n) (φ u) d]
    by_cases hb : ∃ j, (Finsupp.sumFinsuppEquivProdFinsupp d).2 (ballIdx Tb.hlen j) ≠ 0
    · obtain ⟨j, hj⟩ := hb
      have h0 : iterCoeff (Tb.noBall.chainAt z) (Finsupp.sumFinsuppEquivProdFinsupp d).2
          (algebraMap _ C.X.functionField (φ n * φ u)) = 0 :=
        iterCoeff_eq_zero_of_eq_C _ _ ((chainAt_apply_of_inDom (A := Tb.noBall)
          (Tb.ball_dom j z)).trans (Tb.noBall_flow_ballIdx j)) _ hj _
      erw [h0, map_zero, map_zero, mul_zero, mul_zero, sub_zero]
      exact Tb.exists_coeff_mem_of_ball hA hτA hτC hz hT ha hn u _ ⟨j, hj⟩ _
    · simp only [not_exists, ne_eq, not_not] at hb
      have hc : iterCoeff (C.chainAt z) (Finsupp.sumFinsuppEquivProdFinsupp d).2
          (algebraMap _ C.X.functionField (φ n * φ u)) = iterCoeff (Tb.noBall.chainAt z)
            (Finsupp.sumFinsuppEquivProdFinsupp d).2
            (algebraMap _ C.X.functionField (φ n * φ u)) := by
        rw [iterCoeff_chainAt]
        erw [iterCoeff_chainAt (A := Tb.noBall)]
        refine if_congr Iff.rfl (iterCoeff_congr (fun i => by
          rcases idx_cases Tb.hlen i with ⟨i, rfl⟩ | ⟨w, rfl⟩ | ⟨j, rfl⟩
          · exact Or.inl (Tb.noBall_flow_oldIdx i).symm
          · exact Or.inl (Tb.noBall_flow_cubeIdx w).symm
          · exact Or.inr ⟨hb j, C.constantCoeff_flow _, Tb.noBall.constantCoeff_flow _⟩) _) rfl
      rw [hc]
      exact ⟨0, zero_mem _, by rw [map_zero]; exact (sub_self _).symm⟩
  have ha' : stalkIdeal C.boundary z = Ideal.span {φ a} := by
    rw [Tb.boundary z, ha, Ideal.map_span, Set.image_singleton]
  refine ⟨⟨fun d => hC.coeffsIn_normalizedExpansion hτC ha' (Tb.monomial z n hn) (φ u) d, ?_⟩,
    hdiff⟩
  obtain ⟨dA, g, hgu, hg⟩ := hu.2
  obtain ⟨y, hy, hye⟩ := hdiff (Finsupp.embDomain Tb.eOld dA)
  refine ⟨Finsupp.embDomain Tb.eOld dA, φ g + y, ?_, ?_⟩
  · by_contra h
    have h' := sub_mem ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)) hy
    rw [add_sub_cancel_right] at h'
    exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h') (hgu.map φ)
  · rw [map_add, hye, MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_map, ← hg, hι]
    ring

end BallTube

end LinkFrame

end Singularity
