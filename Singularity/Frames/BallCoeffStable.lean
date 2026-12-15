/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallCoeffBase
import Singularity.Frames.BallFlowCommute
import Singularity.Frames.BoundaryMonomialIntegral
import Singularity.Frames.StableLiftFrame

/-!
# The coefficient ideals of a ball are stable

This file is part of item PC.9 of the route for Statement P on issue #1432, step (RD). Let `x` be a finite `p`-basis of the function field `K` of a link frame `E`, with some members marked as log coordinates, let `B` be the ball of amount one along `x` (`x_j ↦ x_j + X_j`, or `x_j ↦ x_j + x_j X_j` in a log direction), and let `D_n` be the ideal sheaf whose stalks are the coefficient ideals of degree at most `n` of a stable ideal `H` along `B` (`ballCoeffSheaf`). If the `x_j` are germs at every point, the log coordinates are boundary monomials, the `x_j` are homogeneous, and `H` is integrally closed at every point, then every `D_n` is stable (`LinkFrame.isStable_ballCoeffSheaf`).

Each flow `θ_i`, rescaled by a generator of the boundary, and each axis of the torus is a ring map `Θ : R → R⟦T⟧` on the local ring `R` at a point. Applying `B` to the coefficients of `Θ(f)` is applying `Θ` to the coefficients of `B(f)` followed by the substitution `X_j ↦ s_j` with `s_j = B(Θ(y_j)) - Θ(y_j)` for a germ `y_j` of `x_j`, or `s_j = B(U_j) U_j⁻¹ (1 + X_j) - 1` in a log direction where `Θ(y_j) = y_j U_j` (`exists_subst_swapMap`). Both sides are ring maps from `K`, so it suffices to compare them on the `p`-basis. So `Θ` preserves `D_n` (`coeff_flow_mem_taylorCoeffIdealLE`), and the stability bound follows as for the class parts.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.

-/

open AlgebraicGeometry MvPowerSeries

universe u

namespace Singularity

open LinkFrame

section Swap

variable {R σ : Type*} [CommRing R] (B : R →+* MvPowerSeries σ R)

theorem swapMap_C (a : R) : swapMap B (PowerSeries.C a) = MvPowerSeries.map PowerSeries.C (B a) := by
  ext e m
  rw [coeff_coeff_swapMap, coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem constantCoeff_swapMap (hB : ∀ f, constantCoeff (B f) = f) (F : PowerSeries R) :
    constantCoeff (swapMap B F) = F := by
  ext m
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_swapMap, coeff_zero_eq_constantCoeff_apply, hB]

theorem map_constantCoeff_swapMap (F : PowerSeries R) :
    MvPowerSeries.map PowerSeries.constantCoeff (swapMap B F) = B (PowerSeries.constantCoeff F) := by
  ext e
  rw [coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_swapMap, PowerSeries.coeff_zero_eq_constantCoeff_apply]

end Swap

/-- A series with constant term `a` whose coefficients are multiples of `a` is `a U` with `U` of constant term `1`. -/
theorem exists_eq_C_mul_of_dvd_coeff {R : Type*} [CommRing R] {F : PowerSeries R} {a : R}
    (h0 : PowerSeries.constantCoeff F = a) (h : ∀ m, ∃ u, PowerSeries.coeff m F = a * u) :
    ∃ U, PowerSeries.constantCoeff U = 1 ∧ F = PowerSeries.C a * U := by
  classical
  choose u hu using h
  refine ⟨PowerSeries.mk fun m => if m = 0 then 1 else u m, by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply], ?_⟩
  ext m
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  split_ifs with hm
  · rw [hm, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · exact hu m

/-- A ring map `K → K⟦T⟧` that maps `R` to series over `R`, along an injective `ι : R → K`, restricts to `R`. -/
theorem exists_map_eq_flow {R K : Type*} [CommRing R] [CommRing K] {ι : R →+* K}
    (hι : Function.Injective ι) (ΘK : K →+* PowerSeries K)
    (h : ∀ f m, PowerSeries.coeff m (ΘK (ι f)) ∈ ι.range) :
    ∃ Θ : R →+* PowerSeries R, ∀ f, PowerSeries.map ι (Θ f) = ΘK (ι f) :=
  ⟨descendRingHom (σ := Unit) (β := ΘK) (fun f d => by
    obtain ⟨m, rfl⟩ : ∃ m, d = Finsupp.single () m := ⟨d (), Finsupp.unique_single d⟩
    exact h f m) hι, map_descendRingHom _ hι⟩

section Ball

variable {R K : Type*} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {r : ℕ}
  {x : Fin r → K} {hx : IsRingPBasis p x} {b : Fin r → Bool} {ι : R →+* K}
  {B : R →+* MvPowerSeries (Fin r) R} {Θ : R →+* PowerSeries R} {ΘK : K →+* PowerSeries K}

/-- **A flow commutes with the ball up to a substitution.** Let `B` on `R` lift the ball of amount one along the `p`-basis `x` of `K`, let `Θ` on `R` lift `ΘK : K → K⟦T⟧` with constant term the identity, let `y_j ∈ R` lift `x_j`, and let `Θ(y_j) = y_j U_j` with `U_j` of constant term `1` in each log direction. Then `B` on the coefficients of `Θ(f)` is `Θ` on the coefficients of `B(f)` followed by a substitution `X_j ↦ s_j` with `s_j` of constant term `0` and `s_j ≡ X_j` modulo `T`. -/
theorem exists_subst_swapMap (hι : Function.Injective ι)
    (hB : ∀ f, MvPowerSeries.map ι (B f) = iterBall (fun j => pBasisBall hx 1 (b j) j) (ι f))
    (hΘ : ∀ f, PowerSeries.map ι (Θ f) = ΘK (ι f))
    (hΘ0 : ∀ q, PowerSeries.constantCoeff (ΘK q) = q) {y : Fin r → R} (hy : ∀ j, ι (y j) = x j)
    (hU : ∀ j, b j = true → ∃ U, PowerSeries.constantCoeff U = 1 ∧
      Θ (y j) = PowerSeries.C (y j) * U) :
    ∃ s : Fin r → MvPowerSeries (Fin r) (PowerSeries R), (∀ j, constantCoeff (s j) = 0) ∧
      (∀ j, MvPowerSeries.map PowerSeries.constantCoeff (s j) = X j) ∧
      ∀ f, swapMap B (Θ f) = subst s (MvPowerSeries.map Θ (B f)) := by
  classical
  have hβ0 := constantCoeff_iterBall (fun j => pBasisBall hx 1 (b j) j)
    (fun j g => constantCoeff_pBasisBall hx _ _ _ g)
  have hB0 : ∀ f, constantCoeff (B f) = f := fun f => hι (by rw [← constantCoeff_map, hB, hβ0])
  have hΘc : ∀ f, PowerSeries.constantCoeff (Θ f) = f := fun f => hι (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, hΘ,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hΘ0])
  have hBy : ∀ j, B (y j) = C (y j) + if b j then C (y j) * X j else X j := fun j =>
    injective_mvPowerSeriesMap hι (by
      rw [hB, hy, iterBall_pBasisBall_coord, unitBallVars]
      split_ifs <;> simp [hy])
  choose! U hU0 hUy using hU
  have hUV : ∀ j, b j = true → U j * PowerSeries.invOfUnit (U j) 1 = 1 := fun j hj =>
    PowerSeries.mul_invOfUnit _ _ (by rw [hU0 j hj, Units.val_one])
  set s : Fin r → MvPowerSeries (Fin r) (PowerSeries R) := fun j => if b j then
    swapMap B (U j) * C (PowerSeries.invOfUnit (U j) 1) * (1 + X j) - 1 else
    swapMap B (Θ (y j)) - C (Θ (y j)) with hs
  have hs0 : ∀ j, constantCoeff (s j) = 0 := fun j => by
    cases hj : b j <;> simp [hs, hj, constantCoeff_swapMap B hB0, hUV j]
  have hs1 : ∀ j, MvPowerSeries.map PowerSeries.constantCoeff (s j) = X j := fun j => by
    cases hj : b j <;> simp [hs, hj, map_constantCoeff_swapMap, hΘc, hBy j, hU0 j,
      PowerSeries.constantCoeff_invOfUnit]
  have ha : HasSubst s := hasSubst_of_constantCoeff_zero hs0
  have hsy : ∀ j, swapMap B (Θ (y j)) = subst s (MvPowerSeries.map Θ (B (y j))) := fun j => by
    rw [hBy j]
    cases hj : b j
    · simp only [Bool.false_eq_true, ↓reduceIte, map_add, MvPowerSeries.map_C,
        MvPowerSeries.map_X, subst_add ha, subst_C, subst_X ha]
      simp only [hs, hj, Bool.false_eq_true, ↓reduceIte]
      ring
    · have hPQ := congrArg (C (σ := Fin r)) (hUV j hj)
      rw [map_mul, map_one] at hPQ
      simp only [↓reduceIte, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X,
        subst_add ha, subst_mul ha, subst_C, subst_X ha, hUy j hj, swapMap_C, hBy j, hj]
      simp only [hs, hj, ↓reduceIte]
      linear_combination (-(C (PowerSeries.C (y j)) * swapMap B (U j) *
        (1 + X j : MvPowerSeries (Fin r) (PowerSeries R)))) * hPQ
  have hs' : ∀ j, constantCoeff (MvPowerSeries.map (PowerSeries.map ι) (s j)) = 0 := fun j => by
    rw [constantCoeff_map, hs0, map_zero]
  have ha' := hasSubst_of_constantCoeff_zero hs'
  have hT : ∀ f, MvPowerSeries.map (PowerSeries.map ι) (swapMap B (Θ f)) =
        swapMap (iterBall (fun j => pBasisBall hx 1 (b j) j)) (ΘK (ι f)) ∧
      MvPowerSeries.map (PowerSeries.map ι) (subst s (MvPowerSeries.map Θ (B f))) =
        subst (fun j => MvPowerSeries.map (PowerSeries.map ι) (s j))
          (MvPowerSeries.map ΘK (iterBall (fun j => pBasisBall hx 1 (b j) j) (ι f))) := fun f => by
    refine ⟨by rw [map_swapMap B (fun g => (hB g).symm), hΘ], ?_⟩
    rw [map_subst ha, ← hB]
    congr 1
    ext1 e
    simp only [coeff_map, hΘ]
  have : CharP (PowerSeries K) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have key : (swapMap (iterBall (fun j => pBasisBall hx 1 (b j) j))).comp ΘK =
      (substAlgHom ha').toRingHom.comp
        ((MvPowerSeries.map ΘK).comp (iterBall (fun j => pBasisBall hx 1 (b j) j))) := by
    refine hx.ringHom_mvPowerSeries_ext (fun g => ?_) fun j => ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, coe_substAlgHom, constantCoeff_subst_of_constantCoeff_zero ha' hs',
        constantCoeff_swapMap _ hβ0, constantCoeff_map, hβ0]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [← hy j, ← (hT (y j)).1, ← (hT (y j)).2, hsy j]
  refine ⟨s, hs0, hs1, fun f => injective_mvPowerSeriesMap (PowerSeries.map_injective ι hι) ?_⟩
  rw [(hT f).1, (hT f).2]
  simpa [coe_substAlgHom] using RingHom.congr_fun key (ι f)

end Ball

namespace LinkFrame

variable {k : Type u} [Field k] {E : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP E.X.functionField p] {r : ℕ} {x : Fin r → E.X.functionField} {hx : IsRingPBasis p x}
  {b : Fin r → Bool} (hint : ∀ z, IsBallIntegralAt (fun j => pBasisBall hx 1 (b j) j) z)

/-- **The rescaled flows preserve the coefficient ideals of the ball.** Let the `x_j` be germs at `z`, with the log coordinates boundary monomials, and let `H` be stable and integrally closed at every point. For a generator `g` of the boundary at `z` and `f ∈ Tc^{≤n}(H_z)`, the function `g^(N_i m) θ_{i,m}(f)` is the image of an element of `Tc^{≤n}(H_z)`, where `N_i` is the level of `θ_i`. -/
theorem exists_flow_coeff_mem_taylorCoeffIdealLE (hE : E.ChainConditions)
    (hreg : ∀ j z, x j ∈ (algebraMap (E.X.presheaf.stalk z) E.X.functionField).range)
    (hlog : ∀ j, b j = true → ∀ z g, algebraMap _ E.X.functionField g = x j →
      E.IsBoundaryMonomialAt z g)
    {H : E.X.IdealSheafData} (hH : E.IsStable H)
    (hHc : ∀ z (f : E.X.presheaf.stalk z), IsIntegralOverIdeal (stalkIdeal H z) f →
      f ∈ stalkIdeal H z)
    (i : Fin E.chainLength) {z : E.X} (hz : z ∈ E.Dom i) {g : E.X.presheaf.stalk z}
    (hg : stalkIdeal E.boundary z = Ideal.span {g}) (n : ℕ) {f : E.X.presheaf.stalk z}
    (hf : f ∈ taylorCoeffIdealLE (ballAt (hint z)) (stalkIdeal H z) n) (m : ℕ) :
    ∃ y ∈ taylorCoeffIdealLE (ballAt (hint z)) (stalkIdeal H z) n,
      algebraMap _ E.X.functionField y =
        algebraMap _ _ g ^ (E.level i * m) * PowerSeries.coeff m (E.flow i (algebraMap _ _ f)) := by
  have : LocallyOfFiniteType E.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian E.X := LocallyOfFiniteType.isLocallyNoetherian E.toBase
  have := E.isIntegrallyClosed z
  have hι := IsFractionRing.injective (E.X.presheaf.stalk z) E.X.functionField
  obtain ⟨N, hN⟩ := hE.integral i
  have hl := level_eq_of_isIntegralFlow hN
  set ΘK := (PowerSeries.rescale (algebraMap _ E.X.functionField g ^ E.level i)).comp (E.flow i) with hΘK
  have hc : ∀ q m, PowerSeries.coeff m (ΘK q) =
      algebraMap _ E.X.functionField g ^ (E.level i * m) * PowerSeries.coeff m (E.flow i q) :=
    fun q m => by rw [hΘK, RingHom.comp_apply, PowerSeries.coeff_rescale, ← pow_mul]
  have hΘK0 : ∀ q, PowerSeries.constantCoeff (ΘK q) = q := fun q => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, mul_zero, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, E.constantCoeff_flow]
  obtain ⟨Θ, hΘ⟩ := exists_map_eq_flow hι ΘK fun f m => by
    obtain ⟨y, hy⟩ := hN.2 z (mem_dom_iff.1 hz) g hg f m
    exact ⟨y, by rw [hy, hc, hl]⟩
  have hΘc : ∀ f m, algebraMap _ E.X.functionField (PowerSeries.coeff m (Θ f)) =
      PowerSeries.coeff m (ΘK (algebraMap _ _ f)) := fun f m => by
    rw [← PowerSeries.coeff_map, hΘ]
  have hΘc0 : ∀ f, PowerSeries.constantCoeff (Θ f) = f := fun f => hι (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hΘc, PowerSeries.coeff_zero_eq_constantCoeff_apply, hΘK0])
  choose y hy using fun j => RingHom.mem_range.1 (hreg j z)
  have hU : ∀ j, b j = true → ∃ U, PowerSeries.constantCoeff U = 1 ∧
      Θ (y j) = PowerSeries.C (y j) * U := fun j hj => by
    have hS := hE.coeffsIn_span_scaledFlow hg i
    rw [chainAt_apply_of_inDom (mem_dom_iff.1 hz)] at hS
    have h := coeffsIn_span_of_forall_mem_radical ΘK hΘK0
      (fun f m => ⟨_, Submodule.mem_top, hΘc f m⟩) (ne_zero_of_stalkIdeal_boundary_eq hg)
      hS (G := {y j})
      (fun μ hμ => by
        rw [Set.mem_singleton_iff.1 hμ]
        exact (hlog j hj z (y j) (hy j)).mem_radical hg) (Ideal.mem_span_singleton_self _)
    refine exists_eq_C_mul_of_dvd_coeff (hΘc0 _) fun m => ?_
    obtain ⟨w, hw, e⟩ := h m
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    exact ⟨u, hι (by rw [hΘc, ← e, mul_comm])⟩
  have hJ : ∀ f ∈ stalkIdeal H z, ∀ m, PowerSeries.coeff m (Θ f) ∈ stalkIdeal H z := fun f hf m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, hΘc0]
    · obtain ⟨w, hw, hwi⟩ := hN.exists_isIntegralOverIdeal_coeff hH hz hg hf hm
      rw [hι (show algebraMap _ E.X.functionField (PowerSeries.coeff m (Θ f)) =
        algebraMap _ _ w by rw [hΘc, hc, hl, hw])]
      exact hHc z w hwi
  obtain ⟨s, hs0, hs1, hcomm⟩ := exists_subst_swapMap hι (map_ballAt (hint z)) hΘ hΘK0 hy hU
  exact ⟨_, coeff_flow_mem_taylorCoeffIdealLE hs0 hs1 hcomm hJ n hf m, by rw [hΘc, hc]⟩

/-- **The axes preserve the coefficient ideals of the ball.** Let the `x_j` be homogeneous germs at `z` and let `H` be invariant. For every `F ∈ Tc^{≤n}(H_z)`, the axis `θ_i(F)` of a torus expansion has coefficients in `Tc^{≤n}(H_z)`. In a log direction `θ_i(x_j) = x_j (1 + T)^(ℓ⁺) (1 + T)^(-(-ℓ)⁺)` for `x_j` of weight `ℓ`. -/
theorem coeffsIn_axis_taylorCoeffIdealLE
    {τ : E.X.functionField →+* MvPowerSeries (Fin E.rank) E.X.functionField}
    (hτ : E.IsTorusExpansion τ)
    (hreg : ∀ j z, x j ∈ (algebraMap (E.X.presheaf.stalk z) E.X.functionField).range)
    (hhom : ∀ j, ∃ ℓ, x j ∈ E.weight ℓ) {H : E.X.IdealSheafData} (hH : E.IsInvariant H)
    (i : Fin E.rank) (z : E.X) (n : ℕ) {F : E.X.presheaf.stalk z}
    (hF : F ∈ taylorCoeffIdealLE (ballAt (hint z)) (stalkIdeal H z) n) :
    CoeffsIn (taylorCoeffIdealLE (ballAt (hint z)) (stalkIdeal H z) n)
      ((torusAxis i).comp τ (algebraMap _ E.X.functionField F)) := by
  have hι := IsFractionRing.injective (E.X.presheaf.stalk z) E.X.functionField
  obtain ⟨Θ, hΘ⟩ := exists_map_eq_flow hι ((torusAxis i).comp τ) fun f m => by
    obtain ⟨y, -, e⟩ := hτ.coeffsIn_top_stalk i z f m
    exact ⟨y, e⟩
  have hΘc : ∀ f m, algebraMap _ E.X.functionField (PowerSeries.coeff m (Θ f)) =
      PowerSeries.coeff m ((torusAxis i).comp τ (algebraMap _ _ f)) := fun f m => by
    rw [← PowerSeries.coeff_map, hΘ]
  choose y hy using fun j => RingHom.mem_range.1 (hreg j z)
  have hU : ∀ j, b j = true → ∃ U, PowerSeries.constantCoeff U = 1 ∧
      Θ (y j) = PowerSeries.C (y j) * U := fun j _ => by
    obtain ⟨ℓ, hℓ⟩ := hhom j
    have e := hτ.axis i ℓ (x j) hℓ
    set V := PowerSeries.invOfUnit
      ((1 + PowerSeries.X : PowerSeries (E.X.presheaf.stalk z)) ^ (-ℓ i).toNat) 1 with hV
    have hV1 : (1 + PowerSeries.X) ^ (-ℓ i).toNat * V = 1 := PowerSeries.mul_invOfUnit _ _ (by simp)
    have hV' := congrArg (PowerSeries.map (algebraMap _ E.X.functionField)) hV1
    simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] at hV'
    refine ⟨(1 + PowerSeries.X) ^ (ℓ i).toNat * V, by simp [hV,
      PowerSeries.constantCoeff_invOfUnit], PowerSeries.map_injective _ hι ?_⟩
    simp only [hΘ, hy, map_mul, map_pow, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C]
    calc (torusAxis i).comp τ (x j)
        = (torusAxis i).comp τ (x j) * ((1 + PowerSeries.X) ^ (-ℓ i).toNat *
            PowerSeries.map (algebraMap _ E.X.functionField) V) := by rw [hV', mul_one]
      _ = _ := by rw [← mul_assoc ((torusAxis i).comp τ (x j)), e]; ring
  have hJ : ∀ f ∈ stalkIdeal H z, ∀ m, PowerSeries.coeff m (Θ f) ∈ stalkIdeal H z := fun f hf m => by
    obtain ⟨w, hw, e⟩ := hτ.coeffsIn_stalkIdeal hH i z hf m
    rwa [hι ((hΘc f m).trans e.symm)]
  obtain ⟨s, hs0, hs1, hcomm⟩ := exists_subst_swapMap hι (map_ballAt (hint z)) hΘ (hτ.constantCoeff_axis i) hy hU
  exact fun m => ⟨_, coeff_flow_mem_taylorCoeffIdealLE hs0 hs1 hcomm hJ n hF m, hΘc F m⟩

/-- **The coefficient ideals of the ball are stable** (item PC.9, step RD). Let `x` be a `p`-basis of the function field of `E` whose members are homogeneous germs at every point, with the log coordinates boundary monomials at every point, and let the ball of amount one along `x` be integral at every point. For a stable ideal `H` that is integrally closed at every point, the ideal sheaf `D_n` of the coefficients of degree at most `n` of `H` along the ball is stable. -/
theorem isStable_ballCoeffSheaf [IsNoetherian E.X] (hE : E.ChainConditions)
    (hreg : ∀ j z, x j ∈ (algebraMap (E.X.presheaf.stalk z) E.X.functionField).range)
    (hhom : ∀ j, ∃ ℓ, x j ∈ E.weight ℓ)
    (hlog : ∀ j, b j = true → ∀ z g, algebraMap _ E.X.functionField g = x j →
      E.IsBoundaryMonomialAt z g)
    {H : E.X.IdealSheafData} (hH : E.IsStable H)
    (hHc : ∀ z (f : E.X.presheaf.stalk z), IsIntegralOverIdeal (stalkIdeal H z) f →
      f ∈ stalkIdeal H z) (n : ℕ) :
    E.IsStable (ballCoeffSheaf hint H n) := by
  obtain ⟨τ, hτ⟩ := hE.exists_torusExpansion
  refine (E.isStable_iff_isIntegralOverIdeal _).2 ⟨fun z => isGradedBy_ideal_of_coeffsIn
    (fun i => (torusAxis i).comp τ) (fun i => hτ.axis i) (fun i z F hF => ?_) (E.stableOpen z)
    (E.mem_stableOpen z) (E.graded z), fun z hz => hH.2.1 (Scheme.IdealSheafData.support_antitone
    ?_ hz), fun i z _ hz g hg f hf m _ a b' c _ habc => ?_⟩
  · rw [stalkIdeal_ballCoeffSheaf] at hF ⊢
    exact coeffsIn_axis_taylorCoeffIdealLE hint hτ hreg hhom hH.1 i z n hF
  · exact (ballCoeffSheaf_zero hint H fun j f => constantCoeff_pBasisBall hx _ _ _ f).symm.trans_le
      (ballCoeffSheaf_mono hint H (Nat.zero_le n))
  · obtain ⟨N, hN⟩ := hE.integral i
    rw [stalkIdeal_ballCoeffSheaf] at hf ⊢
    obtain ⟨y₀, hy₀, e⟩ :=
      exists_flow_coeff_mem_taylorCoeffIdealLE hint hE hreg hlog hH hHc i hz hg n hf m
    rw [level_eq_of_isIntegralFlow hN] at e
    have hle : N * m * b' + c ≤ a := by
      rw [hN.1, Real.log_exp] at habc
      exact_mod_cast (show ((N * m * b' + c : ℕ) : ℝ) ≤ a by push_cast; linarith)
    refine ⟨y₀ ^ b' * g ^ (a - N * m * b'), ?_, isIntegralOverIdeal_of_mem
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow hy₀ b') (Ideal.mem_span_singleton.2
        (pow_dvd_pow g (by omega))))⟩
    rw [map_mul, map_pow, map_pow, e, mul_pow, ← pow_mul, mul_comm (_ ^ (N * m * b')), mul_assoc,
      ← pow_add, Nat.add_sub_cancel' (by omega)]

end LinkFrame

end Singularity
