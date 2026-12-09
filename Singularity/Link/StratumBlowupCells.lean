/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.StratumBlowupWeights
import Singularity.Link.Subdivision

/-!
# The cells of the blowup of a stratum

Let `(X, π)` be an snc pair over a field, with `X` Noetherian, `η` the generic point of a stratum `S` with at least two components through it, and `ρ : W ⟶ X` the blowup of `S`, with exceptional divisor `E`. This file proves the last claims of Proposition 7.6.5(3) of Volume 10 (node SG0V100712): `W` gives the star subdivision of the cells through `S`.

Under the identification of links, the weights satisfy `α_D(ρ(v)) = α_{D'}(v) + [D ∋ η] α_E(v)` (`Singularity.IsBlowup.componentWeight_comap`). The cell of a stratum with generic point `η''` is the set of points of the skeleton centred on a generization of `η''` (`Singularity.LinkPoint.mem_stratumCell_iff`), so the image of the cell of a stratum `η'` of `W` lies in the cell of `ρ(η')`.

* Lifting. A point `u` of the cell of `ρ(η')` whose weights are given by the formula above from nonnegative weights `A_Z` on the components `Z` through `η'` comes from a point of the cell of `η'`. The monomial point `v` at `η'` with the weights `A_Z / s`, `s = ∑ m_Z A_Z > 0`, has `α_D(ρ(v)) = α_D(u) / s`; both `ρ(v)` and `u` lie in the cell of `ρ(η')`, so `s = 1` and `ρ(v) = u`.
* Strata in `S`. Let `η''` be the generic point of a stratum `S'' ⊆ S` and `D_0` a component through `S`. The monomial point at `η''` with the weights `1/s` on `D_0` and `2/s` on the other components restricts from a point `v` of the link of `W` centred at the generic point `η'` of a stratum of `W`. At a point of `E` some strict transform `D'_1` with `D_1 ∋ η` is missing, so `α_E(v) = α_{D_1}(ρ(v)) ≥ 1/s ≥ α_E(v)`: then `α_E(v) = 1/s`, and the components through `η'` are `E` and the strict transforms of the components through `η''` other than `D_0`. The cell of `η'` is the cone `C_{D_0} = {α ∈ Δ_{S''} : α_{D_0} = min_{D ∋ η} α_D}`, with `α_E = α_{D_0}` and `α_{D'} = α_D - [D ∋ η] α_{D_0}`.
* Strata not in `S`. For the generic point `η''` of a stratum not contained in `S`, the same construction with all weights equal gives a stratum of `W` off `E` whose components are the strict transforms of the components through `η''`, with the same cell.

## Main results

* `Singularity.LinkPoint.mem_stratumCell_iff`: the cell of a stratum is the set of points of the skeleton centred on a generization of its generic point.
* `Singularity.IsBlowup.exists_mem_stratumCell_comap`: the lifting of points of a cell of `X` to a cell of `W`.
* `Singularity.IsBlowup.exists_lift_of_pos`: a point with positive weights of the cell of a stratum of `X` lifts to the generic point of a stratum of `W`.
* `Singularity.IsBlowup.stratumCell_exceptional`: the cones `C_{D_0}` are cells of `W`.
* `Singularity.IsBlowup.stratumCell_strictTransform`: the cells of the strata not contained in `S` are cells of `W`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- **The cell of a stratum.** For an snc pair over a field, with `X` a Noetherian space, the cell `Φ_S(Δ_S)` of the stratum with generic point `η` is the set of points of the skeleton whose centre is a generization of `η`. -/
theorem LinkPoint.mem_stratumCell_iff [IsLocallyNoetherian X] [TopologicalSpace.NoetherianSpace X]
    {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {η : X}
    (hη : IsStratumPoint π η) {u : LinkPoint X π} :
    u ∈ stratumCell π η ↔ u ∈ skeleton π ∧ u.centre ⤳ η := by
  constructor
  · rintro ⟨T, z, hz, α, hα, hu⟩
    exact ⟨⟨η, hη, T, z, hz, α, hα, hu⟩, hu.elim fun h _ => h⟩
  · rintro ⟨hu, hcη⟩
    obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations η
    exact ⟨T, z, hz, _, u.componentWeight_mem_stratumSimplex_of_mem_skeleton f hπ hu hη hcη hz,
      u.isMonomialAt_of_mem_skeleton f hπ hu hη hcη hz⟩

/-- A point of a cell is centred on a generization of the generic point of the stratum. -/
theorem LinkPoint.specializes_of_mem_stratumCell {η : X} {u : LinkPoint X π}
    (hu : u ∈ stratumCell π η) : u.centre ⤳ η := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hu
  exact h

/-- Positive weights `c_i` on the components through a stratum, divided by `s = ∑ m_i c_i > 0`, lie in the simplex of the stratum. -/
theorem IsLocalEquations.exists_pos_mem_stratumSimplex [IsLocallyNoetherian X] (hπ : IsSncPair π)
    {η'' : X} {T : Finset (Set X)} {z : T → X.presheaf.stalk η''}
    (hz : IsLocalEquations π η'' T z) (hT : T.Nonempty) (c : T → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ s : ℝ, 0 < s ∧ s = ∑ i : T, (boundaryMultiplicity π η'' i.1 : ℝ) * c i ∧
      (fun i => c i / s) ∈ stratumSimplex π η'' T := by
  have hs0 : 0 < ∑ i : T, (boundaryMultiplicity π η'' i.1 : ℝ) * c i := by
    obtain ⟨D, hD⟩ := hT
    exact Finset.sum_pos (fun i _ => mul_pos
      (Nat.cast_pos.mpr (hz.one_le_boundaryMultiplicity hπ i)) (hc i))
      ⟨⟨D, hD⟩, Finset.mem_univ _⟩
  refine ⟨_, hs0, rfl, fun i => div_nonneg (hc i).le hs0.le, ?_⟩
  simp only [mul_div_assoc']
  rw [← Finset.sum_div, div_self hs0.ne']

variable {W : Scheme.{u}} {ρ : W ⟶ X}

/-- The restriction of a point of the cell of a stratum `η'` of the blowup `W` lies in the cell of `ρ(η')`. -/
theorem IsBlowup.comap_mem_stratumCell {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsNoetherian X] (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hρ : IsBlowup ρ (componentIdeal {η})) {η' : W} (hη' : IsStratumPoint (π.comap ρ) η')
    {η'' : X} (hη'' : IsStratumPoint π η'') (hρη : ρ.base η' = η'') {w : LinkPoint W (π.comap ρ)}
    (hw : w ∈ stratumCell (π.comap ρ) η') : LinkPoint.comap ρ w ∈ stratumCell π η'' := by
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  rw [LinkPoint.mem_stratumCell_iff (ρ ≫ f) hπW hη'] at hw
  rw [LinkPoint.mem_stratumCell_iff f hπ hη'', ← hρη]
  exact ⟨(hρ.image_comap_skeleton f hπ hη).subset ⟨w, hw.1, rfl⟩,
    hw.2.map ρ.base.hom.continuous⟩

/-- **Lifting points of a cell.** Let `η'` be the generic point of a stratum of the blowup `W`, over the generic point `η''` of a stratum of `X`, and `u` a point of the cell of `η''`. If there are weights `A_Z ≥ 0` on the components `Z` through `η'`, extended by `0`, with `α_D(u) = A_{D'} + [D ∋ η] A_E` for every component `D` of the boundary of `X`, then `u` is the restriction of a point of the cell of `η'`.

Let `s = ∑ m_Z A_Z`. It is positive, since otherwise all the weights of `u` vanish, and the monomial point `v` at `η'` with the weights `A_Z / s` exists. By the formula for the weights, `α_D(ρ(v)) = α_D(u) / s`, and both `ρ(v)` and `u` lie in the cell of `η''`, so `∑ m_D α_D` is `1` for both: `s = 1`, and `ρ(v) = u` since both are the monomial point at `η''` with the same weights. -/
theorem IsBlowup.exists_mem_stratumCell_comap {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsNoetherian X] (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η}))
    {η' : W} (hη' : IsStratumPoint (π.comap ρ) η') {η'' : X} (hη'' : IsStratumPoint π η'')
    (hρη : ρ.base η' = η'') {u : LinkPoint X π} (hu : u ∈ stratumCell π η'') (A : Set W → ℝ)
    (hA : ∀ Z ∈ componentsThrough (π.comap ρ) η', 0 ≤ A Z)
    (hwt : ∀ D ∈ boundaryComponents π, u.componentWeight D =
      (componentsThrough (π.comap ρ) η').indicator A
          (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) +
        (componentsThrough π η).indicator
          (fun _ => (componentsThrough (π.comap ρ) η').indicator A (ρ.base ⁻¹' closure {η})) D) :
    ∃ v ∈ stratumCell (π.comap ρ) η', LinkPoint.comap ρ v = u := by
  classical
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have hE := hρ.preimage_closure_mem_boundaryComponents hπ hη
  rw [LinkPoint.mem_stratumCell_iff f hπ hη''] at hu
  obtain ⟨Tw, zw, hzw⟩ := hπW.exists_isLocalEquations η'
  obtain ⟨Tx, zx, hzx⟩ := hπ.exists_isLocalEquations η''
  have hTw : ∀ Z, Z ∈ Tw ↔ Z ∈ componentsThrough (π.comap ρ) η' := fun Z => by
    rw [← Finset.mem_coe, hzw.1]
  -- `∑ m_D α_D(u) = 1`
  have hsumu : ∑ i : Tx, (boundaryMultiplicity π η'' i.1 : ℝ) * u.componentWeight i.1 = 1 :=
    (u.componentWeight_mem_stratumSimplex_of_mem_skeleton f hπ hu.1 hη'' hu.2 hzx).2
  -- the total weight `s = ∑ m_Z A_Z` is positive
  obtain ⟨s, hs⟩ : ∃ s : ℝ,
      s = ∑ i : Tw, (boundaryMultiplicity (π.comap ρ) η' i.1 : ℝ) * A i.1 := ⟨_, rfl⟩
  have hm : ∀ i : Tw, (0 : ℝ) < boundaryMultiplicity (π.comap ρ) η' i.1 := fun i =>
    Nat.cast_pos.mpr (hzw.one_le_boundaryMultiplicity hπW i)
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne (hs ▸ Finset.sum_nonneg fun i _ =>
      mul_nonneg (hm i).le (hA _ (hzw.mem_componentsThrough i))) fun h0 => ?_
    have hA0 : ∀ Z, (componentsThrough (π.comap ρ) η').indicator A Z = 0 := fun Z =>
      Set.indicator_apply_eq_zero.mpr fun hZ => by
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hm i).le (hA _ (hzw.mem_componentsThrough i))).mp (hs ▸ h0).symm
          ⟨Z, (hTw Z).mpr hZ⟩ (Finset.mem_univ _)
        exact (mul_eq_zero.mp h).resolve_left (hm _).ne'
    have hu0 : ∀ i : Tx, u.componentWeight i.1 = 0 := fun i => by
      rw [hwt _ (hzx.mem_componentsThrough i).1, hA0, hA0]
      simp
    rw [Finset.sum_eq_zero fun i _ => by rw [hu0 i, mul_zero]] at hsumu
    exact zero_ne_one hsumu
  -- the monomial point `v` at `η'` with the weights `A_Z / s`
  let β : Tw → ℝ := fun i => A i.1 / s
  have hβ : β ∈ stratumSimplex (π.comap ρ) η' Tw := by
    refine ⟨fun i => div_nonneg (hA _ (hzw.mem_componentsThrough i)) hs0.le, ?_⟩
    simp only [β, mul_div_assoc']
    rw [← Finset.sum_div, ← hs, div_self hs0.ne']
  obtain ⟨v, hv⟩ := LinkPoint.exists_isMonomialAt_of_isStratumPoint_of_hom (ρ ≫ f) hπW hη' hzw hβ
  have hvη' : v.centre ⤳ η' := by
    obtain ⟨h, -⟩ := hv
    exact h
  let : Algebra k (W.presheaf.stalk η') := RingHom.toAlgebra
    ((W.presheaf.germ ⊤ η' trivial).hom.comp
      ((ρ ≫ f).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hwv : ∀ Z ∈ boundaryComponents (π.comap ρ),
      v.componentWeight Z = (componentsThrough (π.comap ρ) η').indicator A Z / s := by
    intro Z hZ
    by_cases hZη : Z ∈ componentsThrough (π.comap ρ) η'
    · rw [Set.indicator_of_mem hZη]
      exact LinkPoint.componentWeight_eq_of_isMonomialAt hπW hη' hzw (k := k) (fun i => hβ.1 i)
        hv ⟨Z, (hTw Z).mpr hZη⟩
    · rw [Set.indicator_of_notMem hZη, zero_div]
      exact v.componentWeight_eq_zero_of_notMem (isClosed_of_mem_boundaryComponents hZ)
        fun hvZ => hZη ⟨hZ, hvη'.mem_closed (isClosed_of_mem_boundaryComponents hZ) hvZ⟩
  -- `α_D(ρ(v)) = α_D(u) / s`
  have hwc : ∀ D ∈ boundaryComponents π,
      (LinkPoint.comap ρ v).componentWeight D = u.componentWeight D / s := by
    intro D hD
    rw [hρ.componentWeight_comap hπ hη hη2 v hD, hwt D hD, add_div,
      hwv _ (hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD)]
    congr 1
    by_cases hDη : D ∈ componentsThrough π η
    · rw [Set.indicator_of_mem hDη, Set.indicator_of_mem hDη, hwv _ hE]
    · rw [Set.indicator_of_notMem hDη, Set.indicator_of_notMem hDη, zero_div]
  -- `ρ(v)` lies in the cell of `η''`, so `s = 1`
  have hvs : LinkPoint.comap ρ v ∈ skeleton π :=
    (hρ.image_comap_skeleton f hπ hη).subset ⟨v, ⟨η', hη', Tw, zw, hzw, β, hβ, hv⟩, rfl⟩
  have hvc : (LinkPoint.comap ρ v).centre ⤳ η'' := by
    rw [← hρη]
    exact hvη'.map ρ.base.hom.continuous
  have hsumv : ∑ i : Tx, (boundaryMultiplicity π η'' i.1 : ℝ) *
      (LinkPoint.comap ρ v).componentWeight i.1 = 1 :=
    ((LinkPoint.comap ρ v).componentWeight_mem_stratumSimplex_of_mem_skeleton f hπ hvs hη''
      hvc hzx).2
  have hs1 : s = 1 := by
    have h : ∑ i : Tx, (boundaryMultiplicity π η'' i.1 : ℝ) *
        (LinkPoint.comap ρ v).componentWeight i.1 =
          (∑ i : Tx, (boundaryMultiplicity π η'' i.1 : ℝ) * u.componentWeight i.1) / s := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hwc _ (hzx.mem_componentsThrough i).1, mul_div_assoc']
    rw [hsumv, hsumu, eq_div_iff hs0.ne', one_mul] at h
    exact h
  -- `ρ(v)` and `u` are the monomial point at `η''` with the same weights
  have hmv := LinkPoint.isMonomialAt_of_mem_skeleton f hπ hvs hη'' hvc hzx
  have hmu := LinkPoint.isMonomialAt_of_mem_skeleton f hπ hu.1 hη'' hu.2 hzx
  have hweq : (fun i : Tx => (LinkPoint.comap ρ v).componentWeight i.1) =
      fun i => u.componentWeight i.1 :=
    funext fun i => by rw [hwc _ (hzx.mem_componentsThrough i).1, hs1, div_one]
  rw [hweq] at hmv
  exact ⟨v, ⟨Tw, zw, hzw, β, hβ, hv⟩, LinkPoint.eq_of_isMonomialAt hmv hmu⟩

/-- **Lifting a point with positive weights.** Let `η''` be the generic point of a stratum of `X`, `z` local equations at `η''`, and `α ∈ Δ_{S''}` with all weights positive. The monomial point at `η''` with the weights `α` is the restriction of a point `v` of the link of the blowup `W` centred at the generic point of a stratum of `W`, which lies over `η''`.

The monomial point lies in the skeleton of `X`, which is the image of the skeleton of `W` (Proposition 7.6.5(2)). So it is the restriction of a point `v` of the skeleton of `W`, and the centre of `v` is the generic point of a stratum (Theorem 7.5.3). The centre of the monomial point with positive weights at `η''` is `η''`. -/
theorem IsBlowup.exists_lift_of_pos {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsNoetherian X] (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hρ : IsBlowup ρ (componentIdeal {η})) {η'' : X} (hη'' : IsStratumPoint π η'')
    {T : Finset (Set X)} {z : T → X.presheaf.stalk η''} (hz : IsLocalEquations π η'' T z)
    {α : T → ℝ} (hα : α ∈ stratumSimplex π η'' T) (hpos : ∀ i, 0 < α i) :
    ∃ v : LinkPoint W (π.comap ρ), IsStratumPoint (π.comap ρ) v.centre ∧
      ρ.base v.centre = η'' ∧ (LinkPoint.comap ρ v).IsMonomialAt η'' z α := by
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  obtain ⟨u, hu⟩ := LinkPoint.exists_isMonomialAt_of_isStratumPoint_of_hom f hπ hη'' hz hα
  have hus : u ∈ skeleton π := ⟨η'', hη'', T, z, hz, α, hα, hu⟩
  rw [← hρ.image_comap_skeleton f hπ hη] at hus
  obtain ⟨v, ⟨η₀, hη₀, T₀, z₀, hz₀, α₀, hα₀, hv₀⟩, rfl⟩ := hus
  let : Algebra k (W.presheaf.stalk v.centre) := RingHom.toAlgebra
    ((W.presheaf.germ ⊤ v.centre trivial).hom.comp
      ((ρ ≫ f).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  let : Algebra k (W.presheaf.stalk η₀) := RingHom.toAlgebra
    ((W.presheaf.germ ⊤ η₀ trivial).hom.comp
      ((ρ ≫ f).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hvc := (LinkPoint.exists_isMonomialAt_centre hπW hη₀ hz₀ hα₀ hv₀ (k := k)).1
  have hcu : (LinkPoint.comap ρ v).centre = η'' := BethPoint.IsMonomialAt.centre_eq hu
    (hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη'').1 hpos
  exact ⟨v, hvc, hcu, hu⟩

/-- **The cones `C_{D_0}` are cells of `W`** (Proposition 7.6.5(3) of Volume 10). Let `η''` be the generic point of a stratum `S''` contained in the blown up stratum `S`, and `D_0` a component through `S`. There is a stratum of `W` over `S''` whose components are `E` and the strict transforms of the components through `S''` other than `D_0`, and its cell is the cone `C_{D_0} = {α ∈ Δ_{S''} : α_{D_0} = min_{D ∋ η} α_D}` under the identification of links.

The stratum is the centre of a lift `v` of the monomial point at `η''` with the weights `1/s` on `D_0` and `2/s` on the other components. As `ρ(v)` is centred at `η'' ∈ S`, the centre of `v` lies on `E`, so off the strict transform `D_1'` of some `D_1 ∋ η`; then `α_E(v) = α_{D_1}(ρ(v)) ≥ 1/s ≥ α_E(v)`. This gives the weights of `v` along the strict transforms, so the components through its centre. A point of the cell of `η''` in the cone has the weights `A_E = α_{D_0}` and `A_{D'} = α_D - [D ∋ η] α_{D_0}`, which are nonnegative on the cone. -/
theorem IsBlowup.stratumCell_exceptional {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsNoetherian X] (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η}))
    {η'' : X} (hη'' : IsStratumPoint π η'') (hηη : η ⤳ η'') {D₀ : Set X}
    (hD₀ : D₀ ∈ componentsThrough π η) :
    ∃ η' : W, IsStratumPoint (π.comap ρ) η' ∧ ρ.base η' = η'' ∧
      componentsThrough (π.comap ρ) η' = insert (ρ.base ⁻¹' closure {η})
        ((fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) ''
          (componentsThrough π η'' \ {D₀})) ∧
      LinkPoint.comap ρ '' stratumCell (π.comap ρ) η' =
        {u ∈ stratumCell π η'' |
          ∀ D ∈ componentsThrough π η, u.componentWeight D₀ ≤ u.componentWeight D} := by
  classical
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  have hE := hρ.preimage_closure_mem_boundaryComponents hπ hη
  have hcT : componentsThrough π η ⊆ componentsThrough π η'' :=
    componentsThrough_subset_of_mem_closure (specializes_iff_mem_closure.mp hηη)
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations η''
  have hT : T.Nonempty := by
    rw [← Finset.coe_nonempty, hz.1]
    exact hη''.1
  have hTη : ∀ D, D ∈ T ↔ D ∈ componentsThrough π η'' := fun D => by
    rw [← Finset.mem_coe, hz.1]
  -- the lift `v` of the monomial point with the weights `1/s` on `D_0` and `2/s` elsewhere
  obtain ⟨s, hs0, -, hα⟩ := hz.exists_pos_mem_stratumSimplex hπ hT
    (fun i => if i.1 = D₀ then 1 else 2) fun i => by split_ifs <;> norm_num
  obtain ⟨v, hvS, hvρ, hv⟩ := hρ.exists_lift_of_pos f hπ hη hη'' hz hα
    fun i => div_pos (by split_ifs <;> norm_num) hs0
  let : Algebra k (X.presheaf.stalk η'') := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ η'' trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hwx : ∀ D (hD : D ∈ T),
      (LinkPoint.comap ρ v).componentWeight D = (if D = D₀ then 1 else 2) / s := fun D hD =>
    LinkPoint.componentWeight_eq_of_isMonomialAt hπ hη'' hz (k := k) (fun i => hα.1 i) hv ⟨D, hD⟩
  have hs1 : 0 < 1 / s := one_div_pos.mpr hs0
  have hw0 : (LinkPoint.comap ρ v).componentWeight D₀ = 1 / s := by
    rw [hwx D₀ ((hTη D₀).mpr (hcT hD₀)), ite_eq_left rfl]
  have hw2 : ∀ D ∈ componentsThrough π η'', D ≠ D₀ →
      (LinkPoint.comap ρ v).componentWeight D = 2 * (1 / s) := fun D hD hD0 => by
    rw [hwx D ((hTη D).mpr hD), ite_eq_right hD0]
    ring
  -- the centre of `v` lies on `E`, and `α_E(v) = 1/s`
  have hvE : v.centre ∈ ρ.base ⁻¹' closure {η} := by
    change ρ.base v.centre ∈ closure {η}
    rw [hvρ]
    exact specializes_iff_mem_closure.mp hηη
  obtain ⟨D₁, hD₁, hvD₁⟩ := hρ.exists_notMem_strictTransform hπ hη hη2 hvE
  have h1 := hρ.componentWeight_comap hπ hη hη2 v hD₁.1
  rw [v.componentWeight_eq_zero_of_notMem isClosed_closure hvD₁, zero_add,
    Set.indicator_of_mem hD₁] at h1
  have h0 := hρ.componentWeight_comap hπ hη hη2 v hD₀.1
  rw [Set.indicator_of_mem hD₀, hw0] at h0
  have hD₁ge : 1 / s ≤ (LinkPoint.comap ρ v).componentWeight D₁ := by
    by_cases h : D₁ = D₀
    · rw [h, hw0]
    · rw [hw2 D₁ (hcT hD₁) h]
      linarith
  have hEs : v.componentWeight (ρ.base ⁻¹' closure {η}) = 1 / s := by
    have := v.componentWeight_nonneg (closure (ρ.base ⁻¹' D₀ \ ρ.base ⁻¹' closure {η}))
    linarith
  -- the strict transforms through the centre of `v`
  have hmemS : ∀ D ∈ boundaryComponents π,
      v.centre ∈ closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ↔
        D ∈ componentsThrough π η'' ∧ D ≠ D₀ := by
    intro D hD
    rw [← LinkPoint.componentWeight_pos_iff hπW v
      (hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD)]
    have h := hρ.componentWeight_comap hπ hη hη2 v hD
    by_cases hDη : D ∈ componentsThrough π η
    · rw [Set.indicator_of_mem hDη, hEs] at h
      by_cases hD0 : D = D₀
      · subst hD0
        rw [hw0] at h
        simp only [ne_eq, not_true_eq_false, and_false, iff_false, not_lt]
        linarith
      · rw [hw2 D (hcT hDη) hD0] at h
        simp only [hcT hDη, ne_eq, hD0, not_false_eq_true, and_self, iff_true]
        linarith
    · rw [Set.indicator_of_notMem hDη, add_zero] at h
      have hne : D ≠ D₀ := fun h' => hDη (h' ▸ hD₀)
      rw [← h, LinkPoint.componentWeight_pos_iff hπ _ hD]
      change ρ.base v.centre ∈ D ↔ _
      rw [hvρ]
      exact ⟨fun h' => ⟨⟨hD, h'⟩, hne⟩, fun h' => h'.1.2⟩
  have hmemS' : ∀ D ∈ boundaryComponents π,
      closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ∈ componentsThrough (π.comap ρ) v.centre ↔
        D ∈ componentsThrough π η'' ∧ D ≠ D₀ := fun D hD =>
    ⟨fun h => (hmemS D hD).mp h.2,
      fun h => ⟨hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD, (hmemS D hD).mpr h⟩⟩
  have hcTeq : componentsThrough (π.comap ρ) v.centre = insert (ρ.base ⁻¹' closure {η})
      ((fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) ''
        (componentsThrough π η'' \ {D₀})) := by
    ext Z
    constructor
    · intro hZ
      have hZb := hZ.1
      rw [hρ.boundaryComponents_comap hπ hη hη2] at hZb
      rcases hZb with hZE | ⟨D, hD, rfl⟩
      · exact Or.inl hZE
      · exact Or.inr ⟨D, (hmemS D hD).mp hZ.2, rfl⟩
    · rintro (rfl | ⟨D, ⟨hD, hD0⟩, rfl⟩)
      · exact ⟨hE, hvE⟩
      · exact (hmemS' D hD.1).mpr ⟨hD, hD0⟩
  refine ⟨v.centre, hvS, hvρ, hcTeq, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨hρ.comap_mem_stratumCell f hπ hη hvS hη'' hvρ hw, fun D hD => ?_⟩
    have hwD₀ : w.componentWeight (closure (ρ.base ⁻¹' D₀ \ ρ.base ⁻¹' closure {η})) = 0 :=
      w.componentWeight_eq_zero_of_notMem isClosed_closure fun h =>
        ((hmemS D₀ hD₀.1).mp ((LinkPoint.specializes_of_mem_stratumCell hw).mem_closed
          isClosed_closure h)).2 rfl
    rw [hρ.componentWeight_comap hπ hη hη2 w hD₀.1, hρ.componentWeight_comap hπ hη hη2 w hD.1,
      Set.indicator_of_mem hD₀, Set.indicator_of_mem hD, hwD₀, zero_add]
    exact le_add_of_nonneg_left (w.componentWeight_nonneg _)
  · rintro u ⟨hu, hmin⟩
    have hu0 : ∀ D ∈ boundaryComponents π, D ∉ componentsThrough π η'' →
        u.componentWeight D = 0 := fun D hD hDη =>
      u.componentWeight_eq_zero_of_notMem (isClosed_of_mem_boundaryComponents hD) fun h =>
        hDη ⟨hD, (LinkPoint.specializes_of_mem_stratumCell hu).mem_closed
          (isClosed_of_mem_boundaryComponents hD) h⟩
    have hsE : ∀ D ∈ boundaryComponents π,
        closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ≠ ρ.base ⁻¹' closure {η} :=
      fun D hD h => by
        obtain ⟨w, hw, hwE⟩ := hρ.exists_mem_strictTransform_notMem hπ hη hη2 hD
        exact hwE (by rw [← h]; exact hw)
    obtain ⟨g, hg⟩ : ∃ g : Set W → Set X, ∀ D ∈ boundaryComponents π,
        g (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) = D :=
      ⟨_, (hρ.injOn_strictTransform hπ hη hη2).leftInvOn_invFunOn⟩
    -- the weights `A_E = α_{D_0}` and `A_{D'} = α_D - [D ∋ η] α_{D_0}`
    obtain ⟨A, hAE, hAD⟩ : ∃ A : Set W → ℝ, A (ρ.base ⁻¹' closure {η}) = u.componentWeight D₀ ∧
        ∀ D ∈ boundaryComponents π, A (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) =
          u.componentWeight D -
            (componentsThrough π η).indicator (fun _ => u.componentWeight D₀) D :=
      ⟨fun Z => if Z = ρ.base ⁻¹' closure {η} then u.componentWeight D₀ else
          u.componentWeight (g Z) -
            (componentsThrough π η).indicator (fun _ => u.componentWeight D₀) (g Z),
        by simp, fun D hD => by simp only [hsE D hD, hg D hD, ↓reduceIte]⟩
    have hEη' : ρ.base ⁻¹' closure {η} ∈ componentsThrough (π.comap ρ) v.centre := ⟨hE, hvE⟩
    refine hρ.exists_mem_stratumCell_comap f hπ hη hη2 hvS hη'' hvρ hu A ?_ ?_
    · rw [hcTeq]
      rintro _ (rfl | ⟨D, ⟨hD, -⟩, rfl⟩)
      · rw [hAE]
        exact u.componentWeight_nonneg D₀
      · dsimp only
        rw [hAD D hD.1, sub_nonneg]
        by_cases hDη : D ∈ componentsThrough π η
        · rw [Set.indicator_of_mem hDη]
          exact hmin D hDη
        · rw [Set.indicator_of_notMem hDη]
          exact u.componentWeight_nonneg D
    · intro D hD
      rw [Set.indicator_of_mem hEη', hAE]
      by_cases hDS : D ∈ componentsThrough π η'' ∧ D ≠ D₀
      · rw [Set.indicator_of_mem ((hmemS' D hD).mpr hDS), hAD D hD, sub_add_cancel]
      · rw [Set.indicator_of_notMem fun h => hDS ((hmemS' D hD).mp h), zero_add]
        by_cases hD0 : D = D₀
        · subst hD0
          rw [Set.indicator_of_mem hD₀]
        · have hDη'' : D ∉ componentsThrough π η'' := fun h => hDS ⟨h, hD0⟩
          rw [Set.indicator_of_notMem fun h => hDη'' (hcT h), hu0 D hD hDη'']

/-- **The cells of the strata not contained in `S` are cells of `W`** (Proposition 7.6.5(3) of Volume 10). Let `η''` be the generic point of a stratum `S''` not contained in the blown up stratum `S`. There is a stratum of `W` over `S''` whose components are the strict transforms of the components through `S''`, and its cell is the cell of `S''` under the identification of links.

The stratum is the centre of a lift `v` of the monomial point at `η''` with all weights equal. Its centre lies off `E`, so `α_E(v) = 0` and `α_{D'}(v) = α_D(ρ(v))`, which is positive exactly for the components `D` through `η''`. A point of the cell of `η''` has the weights `A_{D'} = α_D`. -/
theorem IsBlowup.stratumCell_strictTransform {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsNoetherian X] (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η}))
    {η'' : X} (hη'' : IsStratumPoint π η'') (hηη : ¬η ⤳ η'') :
    ∃ η' : W, IsStratumPoint (π.comap ρ) η' ∧ ρ.base η' = η'' ∧
      componentsThrough (π.comap ρ) η' =
        (fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) ''
          componentsThrough π η'' ∧
      LinkPoint.comap ρ '' stratumCell (π.comap ρ) η' = stratumCell π η'' := by
  have := hρ.isProper
  have := hρ.locallyNoetherian
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := {}
  have hπW := hρ.isSncPair_comap_of_isStratumPoint hπ hη
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations η''
  have hT : T.Nonempty := by
    rw [← Finset.coe_nonempty, hz.1]
    exact hη''.1
  -- the lift `v` of the monomial point with all weights equal
  obtain ⟨s, hs0, -, hα⟩ := hz.exists_pos_mem_stratumSimplex hπ hT (fun _ => 1) fun _ => one_pos
  obtain ⟨v, hvS, hvρ, -⟩ := hρ.exists_lift_of_pos f hπ hη hη'' hz hα
    fun _ => div_pos one_pos hs0
  -- the centre of `v` lies off `E`
  have hvE : v.centre ∉ ρ.base ⁻¹' closure {η} := by
    change ρ.base v.centre ∉ closure {η}
    rw [hvρ]
    exact fun h => hηη (specializes_iff_mem_closure.mpr h)
  have hvE0 : v.componentWeight (ρ.base ⁻¹' closure {η}) = 0 :=
    v.componentWeight_eq_zero_of_notMem (isClosed_closure.preimage ρ.base.hom.continuous) hvE
  have hmemS : ∀ D ∈ boundaryComponents π,
      v.centre ∈ closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ↔
        D ∈ componentsThrough π η'' := by
    intro D hD
    rw [← LinkPoint.componentWeight_pos_iff hπW v
      (hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD)]
    have h := hρ.componentWeight_comap hπ hη hη2 v hD
    have hind : (componentsThrough π η).indicator
        (fun _ => v.componentWeight (ρ.base ⁻¹' closure {η})) D = 0 :=
      Set.indicator_apply_eq_zero.mpr fun _ => hvE0
    rw [hind, add_zero] at h
    rw [← h, LinkPoint.componentWeight_pos_iff hπ _ hD]
    change ρ.base v.centre ∈ D ↔ _
    rw [hvρ]
    exact ⟨fun h' => ⟨hD, h'⟩, fun h' => h'.2⟩
  have hcTeq : componentsThrough (π.comap ρ) v.centre =
      (fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) ''
        componentsThrough π η'' := by
    ext Z
    constructor
    · intro hZ
      have hZb := hZ.1
      rw [hρ.boundaryComponents_comap hπ hη hη2] at hZb
      rcases hZb with rfl | ⟨D, hD, rfl⟩
      · exact absurd hZ.2 hvE
      · exact ⟨D, (hmemS D hD).mp hZ.2, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD.1, (hmemS D hD.1).mpr hD⟩
  refine ⟨v.centre, hvS, hvρ, hcTeq, Set.Subset.antisymm ?_ fun u hu => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hρ.comap_mem_stratumCell f hπ hη hvS hη'' hvρ hw
  have hu0 : ∀ D ∈ boundaryComponents π, D ∉ componentsThrough π η'' →
      u.componentWeight D = 0 := fun D hD hDη =>
    u.componentWeight_eq_zero_of_notMem (isClosed_of_mem_boundaryComponents hD) fun h =>
      hDη ⟨hD, (LinkPoint.specializes_of_mem_stratumCell hu).mem_closed
        (isClosed_of_mem_boundaryComponents hD) h⟩
  obtain ⟨g, hg⟩ : ∃ g : Set W → Set X, ∀ D ∈ boundaryComponents π,
      g (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) = D :=
    ⟨_, (hρ.injOn_strictTransform hπ hη hη2).leftInvOn_invFunOn⟩
  have hEη' : ρ.base ⁻¹' closure {η} ∉ componentsThrough (π.comap ρ) v.centre :=
    fun h => hvE h.2
  refine hρ.exists_mem_stratumCell_comap f hπ hη hη2 hvS hη'' hvρ hu
    (fun Z => u.componentWeight (g Z)) ?_ ?_
  · rw [hcTeq]
    rintro _ ⟨D, -, rfl⟩
    exact u.componentWeight_nonneg _
  · intro D hD
    have h0 : (componentsThrough π η).indicator (fun _ =>
        (componentsThrough (π.comap ρ) v.centre).indicator (fun Z => u.componentWeight (g Z))
          (ρ.base ⁻¹' closure {η})) D = 0 :=
      Set.indicator_apply_eq_zero.mpr fun _ => Set.indicator_of_notMem hEη' _
    rw [h0, add_zero]
    by_cases hDη'' : D ∈ componentsThrough π η''
    · have hS : closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ∈
          componentsThrough (π.comap ρ) v.centre :=
        ⟨hρ.strictTransform_mem_boundaryComponents hπ hη hη2 hD, (hmemS D hD).mpr hDη''⟩
      rw [Set.indicator_of_mem hS, hg D hD]
    · have hS : closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) ∉
          componentsThrough (π.comap ρ) v.centre := fun h => hDη'' ((hmemS D hD).mp h.2)
      rw [Set.indicator_of_notMem hS, hu0 D hD hDη'']

end Singularity
