/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.DivisorialVertex
import Singularity.Link.StratumBlowupCells
import Singularity.Link.StratumBlowupComponents
import Singularity.Link.StratumBlowupRetraction
import Singularity.Link.Subdivision

/-!
# Proof of Proposition 7.6.5

This file proves Proposition 7.6.5 of Volume 10 (`Singularity.StratumBlowupSubdivides`). Let `(X, π)` be an snc pair with `X` separated and of finite type over a field `k`, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional divisor `E = ρ⁻¹(S)`. Part (1) is `Singularity.IsBlowup.stratumBlowup_part_one`, and part (2) is `Singularity.IsBlowup.isRetraction_iff_comap` with `Singularity.IsBlowup.image_comap_skeleton`.

Part (3): let `v` be a point of the link of `W` centred at the generic point `ξ` of `E`. The point `ξ` is the generic point of a stratum of `W` with `E` the only component through it, so `v` is the vertex `Φ_E(1/m_E)` of the skeleton of `W` (Example (2) after Definition 7.6.1). Then `v = r_W(v)`, and by part (2) its restriction `u = ρ(v)` is `r_X(u)`: it is the monomial point at the generic point of the stratum through its centre `ρ ξ = η`, with weights `α_D(u)`. These weights satisfy `∑_{D ∋ η} m_D α_D(u) = 1`, and each is at least `α_E(v) = 1/m_E`, since `I_D 𝒪_W ⊆ I_E`. As `m_E = ∑_{D ∋ η} m_D`, all the weights are `1/m_E`. The rest of part (3), the weight formula `α_D(ρ(v)) = α_{D'}(v) + [D ∋ η] α_E(v)` and the cells of `W`, is `Singularity.IsBlowup.componentWeight_comap`, `Singularity.IsBlowup.stratumCell_exceptional` and `Singularity.IsBlowup.stratumCell_strictTransform`.

## Main results

* `Singularity.componentsThrough_eq_of_isGenericPoint`, `Singularity.isStratumPoint_of_isGenericPoint`: the generic point of a component `Z` of the boundary lies on no other component, and it is the generic point of a stratum.
* `Singularity.IsBlowup.isMonomialAt_comap_of_isGenericPoint`: Proposition 7.6.5(3), the divisorial point `w_E` is the monomial point at `η` with all weights `1/m_E`.
* `Singularity.stratumBlowupSubdivides`: Proposition 7.6.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- The generic point `ξ` of a component `Z` of the boundary lies on no other component: a component through `ξ` contains the closure `Z` of `ξ`, so it is `Z`, by the maximality of `Z`. -/
theorem componentsThrough_eq_of_isGenericPoint {Z : Set X} (hZ : Z ∈ boundaryComponents π)
    {ξ : X} (hξ : IsGenericPoint ξ Z) : componentsThrough π ξ = {Z} := by
  ext Y
  constructor
  · rintro ⟨hY, hξY⟩
    have hZY : Z ⊆ Y := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hξY)
        (isClosed_of_mem_boundaryComponents hY)
    exact (hZ.2 hY.1 hZY).antisymm hZY
  · rintro rfl
    exact ⟨hZ, hξ.mem⟩

/-- The generic point of a component `Z` of the boundary is the generic point of a stratum: `Z` is the only component through it, and `Z`, being irreducible, is connected. -/
theorem isStratumPoint_of_isGenericPoint {Z : Set X} (hZ : Z ∈ boundaryComponents π) {ξ : X}
    (hξ : IsGenericPoint ξ Z) : IsStratumPoint π ξ := by
  have hc := componentsThrough_eq_of_isGenericPoint hZ hξ
  refine ⟨⟨Z, by rw [hc]; exact Set.mem_singleton Z⟩, ?_⟩
  rw [hc, Set.sInter_singleton, hξ.def,
    hZ.1.1.isPreirreducible.isPreconnected.connectedComponentIn hξ.mem]

variable {W : Scheme.{u}} {ρ : W ⟶ X}

/-- **Proposition 7.6.5(3) of Volume 10.** Let `(X, π)` be an snc pair over a field `k`, with `X` Noetherian, `η` the generic point of a stratum `S`, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional divisor `E = ρ⁻¹(S)`. A point `v` of the link of `W` centred at the generic point of `E`, that is the divisorial point `w_E`, restricts to the monomial point at `η` with all weights `1/m_E`, where `m_E = ∑_{D ∋ η} m_D`, in any local equations of the components through `η`. -/
theorem IsBlowup.isMonomialAt_comap_of_isGenericPoint {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [IsNoetherian X] (hπ : IsSncPair π) {η : X}
    (hη : IsStratumPoint π η) (hρ : IsBlowup ρ (componentIdeal {η}))
    {v : LinkPoint W (π.comap ρ)} (hv : IsGenericPoint v.centre (ρ.base ⁻¹' closure {η}))
    {T : Finset (Set X)} {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z) :
    (LinkPoint.comap ρ v).IsMonomialAt η z
      fun _ => 1 / ((∑ᶠ D ∈ componentsThrough π η, boundaryMultiplicity π η D : ℕ) : ℝ) := by
  classical
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have hE := hρ.preimage_closure_mem_boundaryComponents hπ hη
  have hmult := hρ.boundaryMultiplicity_preimage_closure hπ hη hv
  generalize hmE : (∑ᶠ D ∈ componentsThrough π η, boundaryMultiplicity π η D) = mE at hmult ⊢
  -- `ρ` maps the generic point of `E` to `η`
  have hcu : (LinkPoint.comap ρ v).centre = η :=
    (hρ.exists_chart_of_forall_specializes hπ hη hv.mem
      fun y hy hyξ => (hyξ.antisymm (hv.specializes hy)).eq).1
  -- `v` is the vertex `Φ_E(1/m_E)` of the skeleton of `W`, so `v = r_W(v)`
  have hsE := isStratumPoint_of_isGenericPoint hE hv
  obtain ⟨TW, zW, hzW⟩ := hπW.exists_isLocalEquations v.centre
  have hTW : TW = {ρ.base ⁻¹' closure {η}} := Finset.coe_injective (by
    rw [hzW.1, componentsThrough_eq_of_isGenericPoint hE hv, Finset.coe_singleton])
  subst hTW
  have hcard : Fintype.card ({ρ.base ⁻¹' closure {η}} : Finset (Set W)) = 1 := by
    rw [Fintype.card_coe, Finset.card_singleton]
  have hmon := LinkPoint.isMonomialAt_of_centre_eq (ρ ≫ f) hπW hsE hzW hcard rfl
  have hvv : v.IsRetraction v := (LinkPoint.mem_skeleton_iff_isRetraction (ρ ≫ f) hπW).mp
    ⟨v.centre, hsE, _, zW, hzW, _, LinkPoint.one_div_mem_stratumSimplex hπW hzW hcard, hmon⟩
  -- `α_E(v) = 1/m_E`
  let : Algebra k (W.presheaf.stalk v.centre) := RingHom.toAlgebra
    ((W.presheaf.germ ⊤ v.centre trivial).hom.comp
      ((ρ ≫ f).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hαE : v.componentWeight (ρ.base ⁻¹' closure {η}) = 1 / (mE : ℝ) := by
    refine (LinkPoint.componentWeight_eq_of_isMonomialAt hπW hsE hzW (k := k)
      (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) hmon
      ⟨_, Finset.mem_singleton_self _⟩).trans ?_
    show 1 / ((boundaryMultiplicity (π.comap ρ) v.centre (ρ.base ⁻¹' closure {η}) : ℕ) : ℝ) =
      1 / (mE : ℝ)
    rw [hmult]
  have hmE0 : (0 : ℝ) < mE := by
    rw [← hmult]
    exact Nat.cast_pos.mpr (hzW.one_le_boundaryMultiplicity hπW ⟨_, Finset.mem_singleton_self _⟩)
  -- by part (2), `u = ρ(v)` is `r_X(u)`, the monomial point at `η` with the weights `α_D(u)`
  obtain ⟨η', hη', hη'x, hcomp, T', z', hz', hmon'⟩ := hρ.isRetraction_comap f hπ hη hvv
  have hη'η : η' = η := hη'.eq_of_specializes hη (by rw [← hcu]; exact hη'x)
    (hcomp.trans (by rw [hcu]))
  subst η'
  have hT' : T' = T := Finset.coe_injective (hz'.1.trans hz.1.symm)
  subst T'
  obtain ⟨Tu, zu, hzu⟩ := hπ.exists_isLocalEquations (LinkPoint.comap ρ v).centre
  have hTu : Tu = T := Finset.coe_injective (by rw [hzu.1, hz.1, hcu])
  subst Tu
  -- `α_D(u) ≥ α_E(v)`, since `I_D 𝒪_W ⊆ I_E`
  have hle : ∀ i : T, (LinkPoint.comap ρ v).idealNorm (componentIdeal i.1) ≤
      v.idealNorm (componentIdeal (ρ.base ⁻¹' closure {η})) := fun i => by
    have hD : i.1 ∈ componentsThrough π η := by
      rw [← hz.1]
      exact Finset.mem_coe.mpr i.2
    have hsD : (((componentIdeal i.1).comap ρ).support : Set W) = ρ.base ⁻¹' closure i.1 := by
      rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, componentIdeal,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    rw [LinkPoint.idealNorm_comap]
    refine v.toBethPoint.idealNorm_mono
      (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp fun y hy => ?_)
    have hy' : y ∈ closure (ρ.base ⁻¹' closure {η}) := hy
    rw [(isClosed_closure.preimage ρ.base.hom.continuous).closure_eq] at hy'
    rw [← SetLike.mem_coe, hsD]
    exact subset_closure (closure_minimal (Set.singleton_subset_iff.mpr hD.2)
      (isClosed_of_mem_boundaryComponents hD.1) hy')
  have hpos : ∀ i : T, 0 < (LinkPoint.comap ρ v).idealNorm (componentIdeal i.1) := fun i => by
    rw [LinkPoint.idealNorm_componentIdeal (LinkPoint.comap ρ v).toBethPoint hzu i]
    exact LinkPoint.seminorm_pos hπ _ hzu i
  have hlow : ∀ i : T, 1 / (mE : ℝ) ≤ (LinkPoint.comap ρ v).componentWeight i.1 := fun i => by
    rw [← hαE, LinkPoint.componentWeight, LinkPoint.componentWeight]
    exact neg_le_neg (Real.log_le_log (hpos i) (hle i))
  -- `∑ m_D α_D(u) = 1` and `∑ m_D = m_E`, so all the weights are `1/m_E`
  have hsum : ∑ i : T, (boundaryMultiplicity π η i.1 : ℝ) *
      (LinkPoint.comap ρ v).componentWeight i.1 = 1 := by
    have h := (LinkPoint.componentWeight_mem_stratumSimplex hπ _ hzu).2.2
    rw [hcu] at h
    exact h
  have hmEsum : (mE : ℝ) = ∑ i : T, (boundaryMultiplicity π η i.1 : ℝ) := by
    rw [← hmE, ← hz.1, finsum_mem_coe_finset, ← Finset.sum_coe_sort T, Nat.cast_sum]
  have hzero : ∑ i : T, (boundaryMultiplicity π η i.1 : ℝ) *
      ((LinkPoint.comap ρ v).componentWeight i.1 - 1 / mE) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum, ← Finset.sum_mul, ← hmEsum, mul_one_div_cancel hmE0.ne', sub_self]
  have hall : (fun i : T => (LinkPoint.comap ρ v).componentWeight i.1) = fun _ => 1 / (mE : ℝ) :=
    funext fun i => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (hlow j))).mp hzero i (Finset.mem_univ i)
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr
          (Nat.one_le_iff_ne_zero.mp (hz.one_le_boundaryMultiplicity hπ i)))
      · exact sub_eq_zero.mp h
  rw [hall] at hmon'
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ η trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  exact LinkPoint.isMonomialAt_of_isLocalEquations hπ hη hz' hz (k := k)
    (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) hmon'

/-- **Proposition 7.6.5 of Volume 10** (blowing up a stratum subdivides the skeleton). Let `(X, π)` be an snc pair with `X` separated and of finite type over a field, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional divisor `E = ρ⁻¹(S)`. Then `(W, π 𝒪_W)` is an snc pair whose components are `E` and the strict transforms of the components of `X`, with `m_E = ∑_{D ∋ η} m_D`; the retractions of `W` and `X` agree under the identification of links, so the skeleta agree; the divisorial point `w_E` is the monomial point at `η` with all weights `1/m_E`; and the cells of `W` give the star subdivision of the cells of `X` through `S` at `w_E`: the cones `C_{D_0}` over the strata in `S` and the cells of the strata not in `S` are cells of `W`. -/
theorem stratumBlowupSubdivides : StratumBlowupSubdivides.{u} := by
  intro k _ X f _ _ _ π hπ η hη hη2 W ρ hρ E mE
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  exact ⟨hρ.stratumBlowup_part_one hπ hη hη2, hρ.isRetraction_iff_comap f hπ hη,
    hρ.image_comap_skeleton f hπ hη,
    fun v _ hv T z hz => hρ.isMonomialAt_comap_of_isGenericPoint f hπ hη hv hz,
    fun v D hD => hρ.componentWeight_comap hπ hη hη2 v hD,
    fun η'' h1 h2 D₀ h3 => hρ.stratumCell_exceptional f hπ hη hη2 h1 h2 h3,
    fun η'' h1 h2 => hρ.stratumCell_strictTransform f hπ hη hη2 h1 h2⟩

end Singularity
