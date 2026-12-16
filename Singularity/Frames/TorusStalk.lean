/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitness
import Singularity.Frames.TorusLift

/-!
# The torus expansion at the stalks

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `τ` be a torus expansion of a link frame `A`. Here every coefficient of `τ(F)`, for a germ `F` at a point `x` of `X`, is a germ at `x` (`Singularity.LinkFrame.IsTorusExpansion.exists_coeff_stalk`). For a generator `a` of the boundary at `x`, the series `τ(a)` is `a` times a unit series with germ coefficients (`Singularity.LinkFrame.IsTorusExpansion.exists_isUnit_eq_C_mul_map`). The axes `torusAxis i ∘ τ` were treated in `Frames/TorusLift.lean`; here all the torus variables are treated at once.

* For `f ∈ K_ℓ`, `τ(f) = f ∏ (1 + X_i)^(ℓ_i)`, and `∏ (1 + X_i)^(ℓ_i)` has integer coefficients. So every additive subgroup of `K` graded by the `K_ℓ` is closed under the coefficients of `τ`. This applies to the sections on `U_x` and to the sections of the boundary on `U_x`.
* The stalk at `x` is a localization of the sections on `U_x`. A germ is `s / b` with `b` a unit at `x`, and `τ(b)` has constant term `b`, so `τ(b)` is a unit series with germ coefficients.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Series

variable {R K σ : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- **Division by a unit, for several variables.** Let `R → K` be injective and let `Φ : K → K⟦X⟧` have constant term the identity. If `c b = a` in `R` with `b` a unit, the coefficients of `Φ(a)` are images of elements of the ideal `I` and those of `Φ(b)` are images of elements of `R`, then the coefficients of `Φ(c)` are images of elements of `I`. -/
theorem exists_coeff_of_mul_unit (hinj : Function.Injective (algebraMap R K))
    (Φ : K →+* MvPowerSeries σ K) (hΦ0 : ∀ q, MvPowerSeries.constantCoeff (Φ q) = q)
    {I : Ideal R} {a b c : R} (hb : IsUnit b) (hcb : c * b = a)
    (ha : ∀ d, ∃ y ∈ I, algebraMap R K y = MvPowerSeries.coeff d (Φ (algebraMap R K a)))
    (hb' : ∀ d, ∃ y, algebraMap R K y = MvPowerSeries.coeff d (Φ (algebraMap R K b))) (d) :
    ∃ y ∈ I, algebraMap R K y = MvPowerSeries.coeff d (Φ (algebraMap R K c)) := by
  obtain ⟨Y, hYI, hY⟩ : ∃ Y : MvPowerSeries σ R, (∀ d, MvPowerSeries.coeff d Y ∈ I) ∧
      ∀ d, algebraMap R K (MvPowerSeries.coeff d Y) =
        MvPowerSeries.coeff d (Φ (algebraMap R K a)) := by
    choose Y hYI hY using ha
    exact ⟨Y, hYI, hY⟩
  obtain ⟨B, hB⟩ : ∃ B : MvPowerSeries σ R, ∀ d, algebraMap R K (MvPowerSeries.coeff d B) =
      MvPowerSeries.coeff d (Φ (algebraMap R K b)) := by
    choose B hB using hb'
    exact ⟨B, hB⟩
  have eY : Φ (algebraMap R K a) = MvPowerSeries.map (algebraMap R K) Y :=
    MvPowerSeries.ext fun d => by rw [MvPowerSeries.coeff_map, hY]
  have eB : Φ (algebraMap R K b) = MvPowerSeries.map (algebraMap R K) B :=
    MvPowerSeries.ext fun d => by rw [MvPowerSeries.coeff_map, hB]
  have hBu : IsUnit B := by
    refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
    have h0 : algebraMap R K (MvPowerSeries.constantCoeff B) =
        algebraMap R K b := by
      rw [← hΦ0 (algebraMap R K b), eB, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map]
    rw [hinj h0]
    exact hb
  have e : Φ (algebraMap R K c) =
      MvPowerSeries.map (algebraMap R K) (Y * (↑hBu.unit⁻¹ : MvPowerSeries σ R)) := by
    have h1 : Φ (algebraMap R K c) * Φ (algebraMap R K b) = Φ (algebraMap R K a) := by
      rw [← map_mul, ← map_mul, hcb]
    rw [map_mul, ← eY, ← h1, eB, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
  refine ⟨MvPowerSeries.coeff d (Y * (↑hBu.unit⁻¹ : MvPowerSeries σ R)), ?_,
    by rw [e, MvPowerSeries.coeff_map]⟩
  classical
  rw [MvPowerSeries.coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (hYI p.1)

end Series

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- **The torus expansion on a weight space.** For `f ∈ K_ℓ`, `τ(f)` is `f` times a series with integer coefficients, namely `∏ (1 + X_i)^(ℓ_i)`. -/
theorem IsTorusExpansion.exists_eq_C_mul_map_int (hτ : A.IsTorusExpansion τ)
    {ℓ : Fin A.rank → ℤ} {f : A.X.functionField} (hf : f ∈ A.weight ℓ) :
    ∃ V : MvPowerSeries (Fin A.rank) ℤ,
      τ f = MvPowerSeries.C f * MvPowerSeries.map (Int.castRingHom A.X.functionField) V := by
  have hP : IsUnit (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin A.rank) ℤ) ^ (-ℓ i).toNat) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have h : τ f * MvPowerSeries.map (Int.castRingHom A.X.functionField)
        (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin A.rank) ℤ) ^ (-ℓ i).toNat) =
      MvPowerSeries.C f * MvPowerSeries.map (Int.castRingHom A.X.functionField)
        (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin A.rank) ℤ) ^ (ℓ i).toNat) := by
    simpa [map_prod] using hτ ℓ f hf
  have hPW : MvPowerSeries.map (Int.castRingHom A.X.functionField)
        (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin A.rank) ℤ) ^ (-ℓ i).toNat) *
      MvPowerSeries.map (Int.castRingHom A.X.functionField) ↑hP.unit⁻¹ = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  refine ⟨(∏ i, (1 + MvPowerSeries.X i) ^ (ℓ i).toNat) * ↑hP.unit⁻¹, ?_⟩
  rw [map_mul, ← mul_assoc, ← h, mul_assoc, hPW, mul_one]

/-- **Graded subgroups are closed under the coefficients of `τ`.** If the additive subgroup `S` of `K` is graded by the `K_ℓ`, every coefficient of `τ(f)` for `f ∈ S` lies in `S`: on `S ∩ K_ℓ` the coefficients are integer multiples. -/
theorem IsTorusExpansion.coeff_mem_of_isGradedBy (hτ : A.IsTorusExpansion τ)
    {S : AddSubgroup A.X.functionField} (hS : IsGradedBy A.weight S) {f : A.X.functionField}
    (hf : f ∈ S) (d : Fin A.rank →₀ ℕ) : MvPowerSeries.coeff d (τ f) ∈ S := by
  rw [hS] at hf ⊢
  refine AddSubgroup.iSup_induction _ hf
    (C := fun f => MvPowerSeries.coeff d (τ f) ∈ ⨆ ℓ, S ⊓ A.weight ℓ) (fun ℓ g hg => ?_)
    (by simp) fun g g' h h' => by simpa using add_mem h h'
  obtain ⟨V, hV⟩ := hτ.exists_eq_C_mul_map_int (AddSubgroup.mem_inf.1 hg).2
  rw [hV, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, eq_intCast, mul_comm,
    ← zsmul_eq_mul]
  exact AddSubgroup.mem_iSup_of_mem ℓ (AddSubgroup.zsmul_mem _ hg _)

/-- Let `I` be an ideal of the sections on `U_x` such that the coefficients of `τ(s)` lie in the image `I_x` of `I` in `𝒪_{X,x}` for every `s ∈ I`. Then the coefficients of `τ(F)` lie in `I_x` for every `F ∈ I_x`: the stalk is a localization of the sections, so `F b = s` with `s ∈ I` and `b` a unit at `x`, and `exists_coeff_of_mul_unit` applies. -/
theorem IsTorusExpansion.exists_coeff_map_germ (hτ : A.IsTorusExpansion τ) (x : A.X)
    {I : Ideal Γ(A.X, A.stableOpen x)}
    (hI : ∀ s ∈ I, ∀ d, ∃ y ∈ I.map (A.X.presheaf.germ (A.stableOpen x) x (A.mem_stableOpen x)).hom,
      algebraMap _ A.X.functionField y = MvPowerSeries.coeff d (τ (algebraMap _ A.X.functionField
        ((A.X.presheaf.germ (A.stableOpen x) x (A.mem_stableOpen x)).hom s))))
    {F : A.X.presheaf.stalk x}
    (hF : F ∈ I.map (A.X.presheaf.germ (A.stableOpen x) x (A.mem_stableOpen x)).hom)
    (d : Fin A.rank →₀ ℕ) :
    ∃ y ∈ I.map (A.X.presheaf.germ (A.stableOpen x) x (A.mem_stableOpen x)).hom,
      algebraMap _ A.X.functionField y = MvPowerSeries.coeff d (τ (algebraMap _ _ F)) := by
  let _ := TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨x, A.mem_stableOpen x⟩
  have : Nonempty (A.stableOpen x : A.X.Opens) := ⟨⟨x, A.mem_stableOpen x⟩⟩
  have := (A.stableOpen x).2.isLocalization_stalk ⟨x, A.mem_stableOpen x⟩
  obtain ⟨⟨⟨s, hs⟩, ⟨b, hb⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := ((A.stableOpen x).2.primeIdealOf ⟨x, A.mem_stableOpen x⟩).asIdeal.primeCompl)
    (S := A.X.presheaf.stalk x)).1 hF
  refine exists_coeff_of_mul_unit (IsFractionRing.injective _ _) τ hτ.constantCoeff_eq
    (IsLocalization.map_units _ (⟨b, hb⟩ : ((A.stableOpen x).2.primeIdealOf
      ⟨x, A.mem_stableOpen x⟩).asIdeal.primeCompl)) e (hI s hs) (fun d => ?_) d
  obtain ⟨b', e'⟩ := hτ.coeff_mem_of_isGradedBy (A.graded x) ⟨b, rfl⟩ d
  exact ⟨_, e'⟩

/-- **The torus expansion at the stalks.** For every germ `F` at `x`, every coefficient of `τ(F)` is a germ at `x`. -/
theorem IsTorusExpansion.exists_coeff_stalk (hτ : A.IsTorusExpansion τ) {x : A.X}
    (F : A.X.presheaf.stalk x) (d : Fin A.rank →₀ ℕ) :
    ∃ y : A.X.presheaf.stalk x,
      algebraMap _ A.X.functionField y = MvPowerSeries.coeff d (τ (algebraMap _ _ F)) := by
  obtain ⟨y, -, e⟩ := hτ.exists_coeff_map_germ x (I := ⊤) (F := F) (fun s _ d => by
      obtain ⟨s', e'⟩ := hτ.coeff_mem_of_isGradedBy (A.graded x) ⟨s, rfl⟩ d
      exact ⟨_, Ideal.mem_map_of_mem _ Submodule.mem_top, e'⟩)
    (by rw [Ideal.map_top]; exact Submodule.mem_top) d
  exact ⟨y, e⟩

/-- **The torus expansion preserves the boundary at the stalks.** For every germ `F` of the boundary at `x`, every coefficient of `τ(F)` is the image of a germ of the boundary at `x`. -/
theorem IsTorusExpansion.exists_coeff_stalkIdeal_boundary (hτ : A.IsTorusExpansion τ) {x : A.X}
    {F : A.X.presheaf.stalk x} (hF : F ∈ stalkIdeal A.boundary x) (d : Fin A.rank →₀ ℕ) :
    ∃ y ∈ stalkIdeal A.boundary x,
      algebraMap _ A.X.functionField y = MvPowerSeries.coeff d (τ (algebraMap _ _ F)) := by
  rw [stalkIdeal_eq_map_germ A.boundary (A.stableOpen x) (A.mem_stableOpen x)] at hF ⊢
  refine hτ.exists_coeff_map_germ x (fun s hs d => ?_) hF d
  obtain ⟨s', hs', e'⟩ := hτ.coeff_mem_of_isGradedBy (A.boundary_graded x) ⟨s, hs, rfl⟩ d
  exact ⟨_, Ideal.mem_map_of_mem _ hs', e'⟩

/-- **The torus expansion of a boundary generator.** If `a` generates the boundary at `x`, then `τ(a)` is `a` times a unit series with germ coefficients. For `a ≠ 0` the coefficients of `τ(a)` lie in `a 𝒪_{X,x}`, and the quotient by `a` has constant term `1`. -/
theorem IsTorusExpansion.exists_isUnit_eq_C_mul_map (hτ : A.IsTorusExpansion τ) {x : A.X}
    {a : A.X.presheaf.stalk x} (ha : stalkIdeal A.boundary x = Ideal.span {a}) :
    ∃ V : MvPowerSeries (Fin A.rank) (A.X.presheaf.stalk x), IsUnit V ∧
      τ (algebraMap _ _ a) = MvPowerSeries.C (algebraMap _ A.X.functionField a) *
        MvPowerSeries.map (algebraMap _ A.X.functionField) V := by
  have hinj := IsFractionRing.injective (A.X.presheaf.stalk x) A.X.functionField
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨1, isUnit_one, by simp⟩
  have hK : algebraMap _ A.X.functionField a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha0
  have hc := fun d => hτ.exists_coeff_stalkIdeal_boundary (ha ▸ Ideal.mem_span_singleton_self a) d
  rw [ha] at hc
  choose y hy e using hc
  obtain ⟨U, hU⟩ : ∃ U : MvPowerSeries (Fin A.rank) (A.X.presheaf.stalk x),
      ∀ d, MvPowerSeries.coeff d U * a = y d := by
    choose u hu using fun d => Ideal.mem_span_singleton'.1 (hy d)
    exact ⟨u, hu⟩
  have hV : τ (algebraMap _ _ a) = MvPowerSeries.C (algebraMap _ A.X.functionField a) *
      MvPowerSeries.map (algebraMap _ A.X.functionField) U := by
    refine MvPowerSeries.ext fun d => ?_
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ← e, ← hU, map_mul, mul_comm]
  refine ⟨U, MvPowerSeries.isUnit_iff_constantCoeff.2 ?_, hV⟩
  have h0 := congrArg MvPowerSeries.constantCoeff hV
  rw [hτ.constantCoeff_eq, map_mul, MvPowerSeries.constantCoeff_C,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map] at h0
  have h1 : algebraMap _ A.X.functionField (MvPowerSeries.coeff 0 U) = 1 :=
    mul_left_cancel₀ hK (h0.symm.trans (mul_one _).symm)
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hinj (h1.trans (map_one _).symm)]
  exact isUnit_one

/-- A check of `exists_coeff_stalk`: the coefficient `0` of the torus expansion of a germ is a germ. -/
example (hτ : A.IsTorusExpansion τ) {x : A.X} (F : A.X.presheaf.stalk x) :
    ∃ y : A.X.presheaf.stalk x,
      algebraMap _ A.X.functionField y = MvPowerSeries.coeff 0 (τ (algebraMap _ _ F)) :=
  hτ.exists_coeff_stalk F 0

end LinkFrame

end Singularity
