/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitnessPER
import Singularity.Frames.CubeRegionUnit
import Singularity.Frames.CubeWitnessMap

/-!
# The new residues on the cube region frame

This file is part of item PC.9 of the route for Statement P on issue #1432 (step R3c). A witness of the codimension of `A` moves to the cube region frame along a witness map, and on the cube region frame each coordinate `t_v` adds one more quotient `n⁻¹ Θ♮(n) / 1` with `n = t_v`. This file collects the facts about these quotients.

* The quotient `1 / 1` is harmless: `1` is a boundary monomial and the normalized expansion of `1` is `1`, a unit series.
* Along a witness map the normalized expansions have no monomial in a variable outside the image of the variables.
* On the cube region frame the normalized expansion of `t_v` has coefficient `1` at the torus variable `X_v` of `v`, and no monomial in the torus variable of any other cube variable.
* When the torus of `A` and the cube variables sit on disjoint torus coordinates, the torus variable of `v` is not the image of a variable of `A` along the witness map from `A` to the cube region frame.

## Main results

* `Singularity.LinkFrame.normalizedExpansion_one_one`, `Singularity.LinkFrame.isUnitSeriesAt_one`, `Singularity.LinkFrame.isBoundaryMonomialAt_one`.
* `Singularity.LinkFrame.WitnessMap.coeff_normalizedExpansion_eq_zero`.
* `Singularity.LinkFrame.CubeFrame.coeff_single_normalizedExpansion_coord_regionFrame`, `Singularity.LinkFrame.CubeFrame.coeff_normalizedExpansion_coord_regionFrame_eq_zero`.
* `Singularity.LinkFrame.CubeFrame.regionVar_notMem_range`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

section One

variable {B : LinkFrame.{u} k}

/-- **The normalized expansion of `1`.** Every flow fixes `1`, so `1⁻¹ Θ♮(1 · 1) = 1`. -/
theorem normalizedExpansion_one_one
    (τ : B.X.functionField →+* MvPowerSeries (Fin B.rank) B.X.functionField) {z : B.X}
    (a : B.X.presheaf.stalk z) : B.normalizedExpansion τ a 1 1 = 1 := by
  classical
  unfold normalizedExpansion
  simp only [mul_one, map_one, inv_one, one_mul]
  set e := Finsupp.sumFinsuppEquivProdFinsupp (α := Fin B.rank) (β := Fin B.chainLength)
    (γ := ℕ) with he
  have hcoeff : ∀ d,
      MvPowerSeries.coeff d (B.scaledExpansion τ (algebraMap _ _ a) 1 (B.chainAt z)) =
      algebraMap _ B.X.functionField a ^ (∑ i, B.level i * (e d).2 i) *
        MvPowerSeries.coeff (e d).1 (τ (iterCoeff (B.chainAt z) (e d).2 1)) :=
    fun _ => rfl
  have hit : ∀ d₂ : Fin B.chainLength →₀ ℕ,
      iterCoeff (B.chainAt z) d₂ (1 : B.X.functionField) = if d₂ = 0 then 1 else 0 := by
    intro d₂
    rw [iterCoeff_of_forall_eq_C (B.chainAt z) (f := 1) (fun i => by rw [map_one, map_one])]
    exact if_congr Finsupp.coe_eq_zero rfl rfl
  have h00 : (0 : Fin B.rank ⊕ Fin B.chainLength →₀ ℕ) = e.symm (0, 0) := by
    ext (x | x) <;> simp [he]
  ext d
  obtain ⟨⟨d₁, d₂⟩, rfl⟩ := e.symm.surjective d
  rw [hcoeff, Equiv.apply_symm_apply, MvPowerSeries.coeff_one, h00]
  dsimp only
  rw [hit]
  simp only [e.symm.injective.eq_iff, Prod.mk.injEq]
  by_cases h0 : d₂ = 0
  · subst h0
    rw [ite_eq_left rfl, map_one, MvPowerSeries.coeff_one]
    simp
  · rw [ite_eq_right h0, map_zero, map_zero, mul_zero]
    simp [h0]

/-- The series `1` is a unit series at every point. -/
theorem isUnitSeriesAt_one (z : B.X) : B.IsUnitSeriesAt z 1 := by
  classical
  refine ⟨fun d => ⟨if d = 0 then 1 else 0, ?_⟩, 0, 1, isUnit_one, by simp⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

/-- The germ `1` is a boundary monomial at every point. -/
theorem isBoundaryMonomialAt_one (z : B.X) : B.IsBoundaryMonomialAt z 1 :=
  ⟨1, one_mem _, by rw [Units.val_one, map_one]⟩

end One

namespace WitnessMap

variable {B B' B'' : LinkFrame.{u} k} {z : B.X} {z' : B'.X} {z'' : B''.X}

/-- The variables of a composite witness map are renamed in two steps. -/
theorem eTC_comp (M' : B'.WitnessMap B'' z' z'') (M : B.WitnessMap B' z z')
    (x : Fin B.rank ⊕ Fin B.chainLength) : (M'.comp M).eTC x = M'.eTC (M.eTC x) := by
  rcases x with x | x <;> rfl

/-- **No new variables.** Along a witness map the normalized expansion of images of germs has no monomial in a variable outside the image of the variables of `B`. -/
theorem coeff_normalizedExpansion_eq_zero (M : B.WitnessMap B' z z')
    {τ : B.X.functionField →+* MvPowerSeries (Fin B.rank) B.X.functionField}
    {τ' : B'.X.functionField →+* MvPowerSeries (Fin B'.rank) B'.X.functionField}
    (hτ : B.IsTorusExpansion τ) (hτ' : B'.IsTorusExpansion τ') (a n u : B.X.presheaf.stalk z)
    {s : Fin B'.rank ⊕ Fin B'.chainLength} (hs : s ∉ Set.range M.eTC)
    {d : Fin B'.rank ⊕ Fin B'.chainLength →₀ ℕ} (hd : d s ≠ 0) :
    MvPowerSeries.coeff d (B'.normalizedExpansion τ' (M.φ a) (M.φ n) (M.φ u)) = 0 := by
  rw [M.normalizedExpansion_map hτ hτ']
  refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨d₀, hd₀⟩ => hd ?_
  rw [← hd₀]
  exact Finsupp.mapDomain_of_notMem_range d₀ s hs

end WitnessMap

/-- The coefficient of `1 + X_s + c X_r` at `X_s` is `1` when `s ≠ r`. -/
private theorem coeff_single_one_add_X {σ R : Type*} [CommRing R] {s r : σ} (c : R)
    (h : s ≠ r) :
    MvPowerSeries.coeff (Finsupp.single s 1)
      (1 + MvPowerSeries.X s + MvPowerSeries.C c * MvPowerSeries.X r) = 1 := by
  classical
  have hsr : Finsupp.single s 1 ≠ Finsupp.single r 1 := fun e =>
    h (Finsupp.single_left_injective one_ne_zero e)
  simp [MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul, hsr]

/-- The series `1 + X_s + c X_r` has no monomial in a variable `w` other than `s` and `r`. -/
private theorem coeff_one_add_X_eq_zero {σ R : Type*} [CommRing R] {s r w : σ} (c : R)
    {d : σ →₀ ℕ} (hd : d w ≠ 0) (hs : w ≠ s) (hr : w ≠ r) :
    MvPowerSeries.coeff d (1 + MvPowerSeries.X s + MvPowerSeries.C c * MvPowerSeries.X r) = 0 := by
  classical
  have h0 : d ≠ 0 := fun h => hd (by rw [h, Finsupp.coe_zero, Pi.zero_apply])
  have h1 : ∀ t, w ≠ t → d ≠ Finsupp.single t 1 := fun t ht h => hd (by
    subst h
    simp [ht.symm])
  rw [map_add, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_X, ite_eq_right h0, ite_eq_right (h1 s hs), ite_eq_right (h1 r hr),
    mul_zero, add_zero, add_zero]

variable {A : LinkFrame.{u} k} {S : Finset Patching.Var}

namespace CubeFrame

variable (C : A.CubeFrame S) {eS : S ↪ Fin C.frame.rank}
  (hS : ∀ a, C.weightEquiv.symm (0, a) = Function.extend eS a 0)
  {τ : C.frame.X.functionField →+* MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField}
  (hτ : C.frame.IsTorusExpansion τ)
  {Y : Scheme.{u}} {f : Y ⟶ C.frame.X} [IsIntegral Y]
  (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N) (hf : IsNormalizedBlowup f C.regionIdeal)
  {τ' : (C.regionFrame hint hf).X.functionField →+*
    MvPowerSeries (Fin (C.regionFrame hint hf).rank) (C.regionFrame hint hf).X.functionField}
  (hτ' : (C.regionFrame hint hf).IsTorusExpansion τ')

include hS hτ hτ' in
/-- **`X_v` appears in the residue.** On the cube region frame the normalized expansion of `t_v` has coefficient `1` at the torus variable of `v`. -/
theorem coeff_single_normalizedExpansion_coord_regionFrame (z : (C.regionFrame hint hf).X) (v : S)
    (a : C.frame.X.presheaf.stalk (f ((C.regionOpen hint hf).U.ι z))) :
    MvPowerSeries.coeff (Finsupp.single ((C.regionWitnessMap hint hf z).eTC (Sum.inl (eS v))) 1)
      ((C.regionFrame hint hf).normalizedExpansion τ' ((C.regionWitnessMap hint hf z).φ a)
        ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
          ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) 1) = 1 := by
  rw [← C.regionWitnessMap_φ_germ hint hf z v,
    C.normalizedExpansion_coord_map hS hτ (C.regionWitnessMap hint hf z) hτ' v a]
  exact coeff_single_one_add_X _ fun h =>
    Sum.inl_ne_inr ((C.regionWitnessMap hint hf z).eTC.injective h)

include hS hτ hτ' in
/-- On the cube region frame the normalized expansion of `t_v` has no monomial in the torus variable of another cube variable `w`. -/
theorem coeff_normalizedExpansion_coord_regionFrame_eq_zero (z : (C.regionFrame hint hf).X)
    {v w : S} (hvw : w ≠ v) (a : C.frame.X.presheaf.stalk (f ((C.regionOpen hint hf).U.ι z)))
    {d : Fin (C.regionFrame hint hf).rank ⊕ Fin (C.regionFrame hint hf).chainLength →₀ ℕ}
    (hd : d ((C.regionWitnessMap hint hf z).eTC (Sum.inl (eS w))) ≠ 0) :
    MvPowerSeries.coeff d
      ((C.regionFrame hint hf).normalizedExpansion τ' ((C.regionWitnessMap hint hf z).φ a)
        ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
          ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) 1) = 0 := by
  rw [← C.regionWitnessMap_φ_germ hint hf z v,
    C.normalizedExpansion_coord_map hS hτ (C.regionWitnessMap hint hf z) hτ' v a]
  exact coeff_one_add_X_eq_zero _ hd
    (fun h => hvw (eS.injective (Sum.inl_injective ((C.regionWitnessMap hint hf z).eTC.injective h))))
    fun h => Sum.inl_ne_inr ((C.regionWitnessMap hint hf z).eTC.injective h)

/-- **The torus variables of the cube variables are new.** If the torus of `A` sits on torus coordinates of the cube frame disjoint from those of the cube variables, the torus variable of `v` on the cube region frame is not the image of a variable of `A` along the witness map from `A` to the cube region frame. -/
theorem regionVar_notMem_range {eT : Fin A.rank ↪ Fin C.frame.rank}
    (heT : ∀ ℓ, C.weightEquiv.symm (ℓ, 0) = Function.extend eT ℓ 0)
    (hdisj : Disjoint (Set.range eT) (Set.range eS)) (z : (C.regionFrame hint hf).X) (w : S) :
    (C.regionWitnessMap hint hf z).eTC (Sum.inl (eS w)) ∉ Set.range
      ((C.regionWitnessMap hint hf z).comp
        (C.witnessMap eT heT (f ((C.regionOpen hint hf).U.ι z)))).eTC := by
  rintro ⟨x, hx⟩
  rw [WitnessMap.eTC_comp] at hx
  have hx' := (C.regionWitnessMap hint hf z).eTC.injective hx
  rcases x with i | j
  · have hi : eT i = eS w := Sum.inl_injective hx'
    exact Set.disjoint_left.1 hdisj ⟨i, rfl⟩ ⟨w, hi.symm⟩
  · exact Sum.inr_ne_inl hx'

end CubeFrame

end LinkFrame

end Singularity
