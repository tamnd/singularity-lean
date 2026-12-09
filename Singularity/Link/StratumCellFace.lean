/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.RetractionContinuous
import Singularity.Link.SkeletonCover
import Singularity.Link.StratumBlowupRetraction
import Singularity.Link.StratumCell

/-!
# Points of the skeleton centred near a stratum

Let `(X, π)` be an snc pair and `η` the generic point of a stratum `S`. This file collects the facts about the cell `Φ_S(Δ_S)` that the proof of the star subdivision in Proposition 7.6.5(3) of Volume 10 (node SG0V100712) uses.

* The multiplicity `m_Z` of `π` along a component `Z` does not depend on the point of `Z` where it is read. If `c ⤳ x`, the local equations at `x` map to local equations at `c` of the components through `c`, and to units for the other components, so `π_c = (∏ z_i^{m_i(x)})`.
* For distinct components `Z_1`, `Z_2`, the stalks satisfy `I_{Z_1} ∩ I_{Z_2} ⊆ I_{Z_1} I_{Z_2}`: their local equations are distinct primes of a regular system of parameters.
* A point of the link that is the monomial point at `η` with weights `β ≥ 0` in local equations has `∑ m_i β_i = 1`, since `|π|_u = e^{-1}` and `π_η = (∏ z_i^{m_i})`.
* A point `u` of the skeleton whose centre is a generization of `η` is the monomial point at `η` with the weights `α_i(u)`. The point `u` is `r(u)`, the monomial point at the stratum point `η_0` of its centre; the monomial point at `η` with the weights `α_i(u)` is also the monomial point at `η_0`, since the weights vanish exactly on the components through `η` that miss `η_0`.

## Main results

* `Singularity.boundaryMultiplicity_eq_of_specializes`: `m_Z(c) = m_Z(x)` when `c ⤳ x` and `Z` passes through `c`.
* `Singularity.stalkIdeal_componentIdeal_inf_le_mul`: `I_{Z_1} ∩ I_{Z_2} ⊆ I_{Z_1} I_{Z_2}` for distinct components.
* `Singularity.IsLocalEquations.mem_stratumSimplex_of_isMonomialAt`: the weights of a monomial point of the link lie in the simplex `Δ_S`.
* `Singularity.LinkPoint.isMonomialAt_of_mem_skeleton`: a point of the skeleton centred on a generization of `η` is the monomial point at `η` with the weights `α_i(u)`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData} [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
/-- The stalk of the ideal of a closed set `Z` at a point off `Z` is the unit ideal. -/
theorem stalkIdeal_componentIdeal_eq_top {Z : Set X} (hZ : IsClosed Z) {y : X} (hy : y ∉ Z) :
    stalkIdeal (componentIdeal Z) y = ⊤ := by
  refine stalkIdeal_eq_top_of_notMem ?_
  rw [← SetLike.mem_coe, componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  show y ∉ closure Z
  rwa [hZ.closure_eq]

/-- The multiplicity of the boundary of an snc pair along a component `Z` is the same at all points of `Z`: if `c ⤳ x` and `Z` passes through `c`, then `m_Z(c) = m_Z(x)`. The specialization map sends local equations at `x` of the components through `c` to local equations at `c`, and the other local equations at `x` to units, so `π_c = (∏ z_i^{m_i(x)})`. -/
theorem boundaryMultiplicity_eq_of_specializes (hπ : IsSncPair π) {c x : X} (h : c ⤳ x)
    {Z : Set X} (hZ : Z ∈ componentsThrough π c) :
    boundaryMultiplicity π c Z = boundaryMultiplicity π x Z := by
  classical
  obtain ⟨Tx, zx, hzx⟩ := hπ.exists_isLocalEquations x
  obtain ⟨Tc, zc, hzc⟩ := hπ.exists_isLocalEquations c
  have := hπ.isRegularScheme c
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk c)
  let φ := (X.presheaf.stalkSpecializes h).hom
  have hsub : Tc ⊆ Tx := fun D hD => by
    have hD' : D ∈ componentsThrough π c := by
      rw [← hzc.1]
      exact hD
    rw [← Finset.mem_coe, hzx.1]
    exact ⟨hD'.1, h.mem_closed (isClosed_of_mem_boundaryComponents hD'.1) hD'.2⟩
  have hmap : ∀ i : Tx, stalkIdeal (componentIdeal i.1) c = Ideal.span {φ (zx i)} := fun i => by
    rw [stalkIdeal_eq_map_stalkSpecializes _ h, hzx.2 i, Ideal.map_span, Set.image_singleton]
  let m : Set X → ℕ := fun D => boundaryMultiplicity π x D
  let G : Set X → X.presheaf.stalk c := fun D =>
    if hD : D ∈ Tx then φ (zx ⟨D, hD⟩) ^ m D else 1
  let H : Set X → X.presheaf.stalk c := fun D =>
    if hD : D ∈ Tc then zc ⟨D, hD⟩ ^ m D else 1
  have hGH : ∀ D ∈ Tx, Associated (G D) (H D) := fun D hD => by
    by_cases hDc : D ∈ Tc
    · simp only [G, H, dite_eq_left hD, dite_eq_left hDc]
      refine Associated.pow_pow ?_
      rw [← Ideal.span_singleton_eq_span_singleton, ← hmap ⟨D, hD⟩, hzc.2 ⟨D, hDc⟩]
    · simp only [G, H, dite_eq_left hD, dite_eq_right hDc]
      refine associated_one_iff_isUnit.mpr (IsUnit.pow _ ?_)
      rw [← Ideal.span_singleton_eq_top, ← hmap ⟨D, hD⟩]
      have hD' : D ∈ componentsThrough π x := by
        rw [← hzx.1]
        exact hD
      refine stalkIdeal_componentIdeal_eq_top (isClosed_of_mem_boundaryComponents hD'.1)
        fun hcD => hDc ?_
      rw [← Finset.mem_coe, hzc.1]
      exact ⟨hD'.1, hcD⟩
  have hπc : stalkIdeal π c = Ideal.span {∏ i : Tc, zc i ^ m i.1} := by
    rw [stalkIdeal_eq_map_stalkSpecializes _ h, hzx.stalkIdeal_eq_span_prod_pow hπ, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_eq_span_singleton]
    have h1 : φ (∏ i : Tx, zx i ^ boundaryMultiplicity π x i.1) = ∏ D ∈ Tx, G D := by
      rw [map_prod, ← Finset.prod_coe_sort Tx]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [G, dite_eq_left i.2, map_pow]
      rfl
    have h2 : ∏ i : Tc, zc i ^ m i.1 = ∏ D ∈ Tx, H D := by
      rw [← Finset.prod_subset hsub fun D _ hD => by simp only [H, dite_eq_right hD],
        ← Finset.prod_coe_sort Tc]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [H, dite_eq_left i.2]
    rw [h1, h2]
    exact Associated.prod _ _ _ hGH
  have hZT : Z ∈ Tc := by
    rw [← Finset.mem_coe, hzc.1]
    exact hZ
  exact hzc.boundaryMultiplicity_eq hπ hπc ⟨Z, hZT⟩

/-- For distinct components `Z_1` and `Z_2` of the boundary of an snc pair, the stalks of their ideals satisfy `I_{Z_1} ∩ I_{Z_2} ⊆ I_{Z_1} I_{Z_2}`. Off one of them the stalk of its ideal is the unit ideal. At a point of both, their local equations are, up to units, distinct members of a regular system of parameters, so they are primes and neither divides the other. -/
theorem stalkIdeal_componentIdeal_inf_le_mul (hπ : IsSncPair π) {Z₁ Z₂ : Set X}
    (h₁ : Z₁ ∈ boundaryComponents π) (h₂ : Z₂ ∈ boundaryComponents π) (hne : Z₁ ≠ Z₂)
    (y : X) :
    stalkIdeal (componentIdeal Z₁) y ⊓ stalkIdeal (componentIdeal Z₂) y ≤
      stalkIdeal (componentIdeal Z₁) y * stalkIdeal (componentIdeal Z₂) y := by
  by_cases hy₁ : y ∈ Z₁
  swap
  · rw [stalkIdeal_componentIdeal_eq_top (isClosed_of_mem_boundaryComponents h₁) hy₁,
      top_inf_eq,
      Ideal.top_mul]
  by_cases hy₂ : y ∈ Z₂
  swap
  · rw [stalkIdeal_componentIdeal_eq_top (isClosed_of_mem_boundaryComponents h₂) hy₂,
      inf_top_eq,
      Ideal.mul_top]
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations y
  have hT : ∀ Z ∈ boundaryComponents π, y ∈ Z → Z ∈ T := fun Z hZ hyZ => by
    rw [← Finset.mem_coe, hz.1]
    exact ⟨hZ, hyZ⟩
  obtain ⟨s, hs, σ, hinj, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk y)
  let i₁ : T := ⟨Z₁, hT Z₁ h₁ hy₁⟩
  let i₂ : T := ⟨Z₂, hT Z₂ h₂ hy₂⟩
  have hp₂ : Prime (z i₂) := (hassoc i₂).symm.prime (hs.prime (hσs i₂))
  have hnd : ¬ z i₂ ∣ z i₁ := fun hd =>
    hs.not_dvd_of_ne (hσs i₂) (hσs i₁) (hinj.ne fun h => hne (congrArg Subtype.val h).symm)
      ((hassoc i₁).dvd_iff_dvd_right.mp ((hassoc i₂).dvd_iff_dvd_left.mp hd))
  have e₁ : stalkIdeal (componentIdeal Z₁) y = Ideal.span {z i₁} := hz.2 i₁
  have e₂ : stalkIdeal (componentIdeal Z₂) y = Ideal.span {z i₂} := hz.2 i₂
  rw [e₁, e₂, Ideal.span_singleton_mul_span_singleton]
  rintro a ⟨ha₁, ha₂⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha₁
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at ha₂
  rw [Ideal.mem_span_singleton]
  obtain ⟨c, rfl⟩ := (hp₂.dvd_or_dvd ha₂).resolve_right hnd
  exact ⟨c, by ring⟩

namespace IsLocalEquations

/-- Let `η` be the generic point of a stratum of an snc pair, `z_i` local equations at `η`, and `u` a point of the link that is the monomial point at `η` with weights `β ≥ 0` in the `z_i`. Then `β` lies in the simplex `Δ_S`: `∑ m_i β_i = 1`. Indeed `π_η = (∏ z_i^{m_i})`, and `e^{-1} = |π|_u = |∏ z_i^{m_i}|_β = e^{-∑ m_i β_i}`. -/
theorem mem_stratumSimplex_of_isMonomialAt {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z) {β : T → ℝ}
    (hβ : 0 ≤ β)
    {u : LinkPoint X π} (hu : u.IsMonomialAt η z β) : β ∈ stratumSimplex π η T := by
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme η
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ η trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  refine ⟨hβ, ?_⟩
  obtain ⟨h, hmon⟩ := hu
  have h1 := u.idealNorm_boundary
  rw [BethPoint.idealNorm_eq_seminormIdeal_comapSeminorm u.toBethPoint h π,
    hz.stalkIdeal_eq_span_prod_pow hπ, seminormIdeal_span_singleton
      (v := comapSeminorm u.seminorm (X.presheaf.stalkSpecializes h).hom)
      (fun _ => u.le_one _)] at h1
  have h2 : u.seminorm ((X.presheaf.stalkSpecializes h).hom
      (∏ i, z i ^ boundaryMultiplicity π η i.1)) = Real.exp (-1) := h1
  rw [hmon, monomialNorm_prod_pow hβ hexp, Real.exp_eq_exp, neg_inj, exponentWeight] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end IsLocalEquations

namespace LinkPoint

/-- Let `(X, π)` be an snc pair over a field, with `X` a Noetherian space, and `η` the generic point of a stratum. A point `u` of the skeleton whose centre is a generization of `η` is the monomial point at `η` with the weights `α_i(u)`, in any local equations `z_i` at `η`.

The point `u` is `r(u)`: the monomial point at the stratum point `η_0` of its centre, with the weights `α_i(u)` (Theorem 7.5.3). The monomial point at `η` with the weights `α_i(u)` is also the monomial point at `η_0`, since the weight `α_i(u)` is positive exactly when the component `D_i` passes through the centre of `u`, that is through `η_0` (`Singularity.BethPoint.IsMonomialAt.isMonomialAt_of_specializes`). So it is `u`. -/
theorem isMonomialAt_of_mem_skeleton [NoetherianSpace X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {u : LinkPoint X π} (hu : u ∈ skeleton π)
    {η : X}
    (hη : IsStratumPoint π η) (hcη : u.centre ⤳ η) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z) :
    u.IsMonomialAt η z fun i => u.componentWeight i.1 := by
  classical
  obtain ⟨η₀, hη₀, h₀, hcomp₀, T₀, z₀, hz₀, hu₀⟩ :=
    (mem_skeleton_iff_isRetraction f hπ).mp hu
  have hη₀η : η₀ ⤳ η := h₀.trans hcη
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme η
  let : Algebra k (X.presheaf.stalk η) := RingHom.toAlgebra
    ((X.presheaf.germ ⊤ η trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  let β : T → ℝ := fun i => u.componentWeight i.1
  have hβ : 0 ≤ β := fun i => u.componentWeight_nonneg i.1
  have hsub : ∀ i : T₀, i.1 ∈ T := fun i => by
    have hi : i.1 ∈ componentsThrough π η₀ := hz₀.mem_componentsThrough i
    rw [← Finset.mem_coe, hz.1]
    exact ⟨hi.1, hη₀η.mem_closed (isClosed_of_mem_boundaryComponents hi.1) hi.2⟩
  let j : T₀ → T := fun i => ⟨i.1, hsub i⟩
  have hjinj : Function.Injective j := fun a b hab => by
    have hab' := congrArg Subtype.val hab
    exact Subtype.ext hab'
  have hj : ∀ b, 0 < β b ↔ b ∈ Set.range j := fun b => by
    have hb := hz.mem_componentsThrough b
    show 0 < u.componentWeight b.1 ↔ _
    rw [componentWeight_pos_iff hπ u hb.1]
    constructor
    · intro hbc
      have hb' : b.1 ∈ T₀ := by
        rw [← Finset.mem_coe, hz₀.1, hcomp₀]
        exact ⟨hb.1, hbc⟩
      exact ⟨⟨b.1, hb'⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi := hz₀.mem_componentsThrough i
      rw [hcomp₀] at hi
      exact hi.2
  have := hπ.isRegularScheme η₀
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk η₀)
  have hassoc : ∀ i, Associated (z₀ i) ((X.presheaf.stalkSpecializes hη₀η).hom (z (j i))) :=
    fun i => by
      rw [← Ideal.span_singleton_eq_span_singleton, ← hz₀.2 i,
        stalkIdeal_eq_map_stalkSpecializes _ hη₀η, show i.1 = (j i).1 from rfl, hz.2 (j i),
        Ideal.map_span, Set.image_singleton]
  have hu0 := BethPoint.isMonomialAt_monomialPoint η hβ hexp
  have hmon :=
    hu0.isMonomialAt_of_specializes f hπ hzm hd hβ hexp hη₀ hη₀η hz₀ hj hjinj hassoc
  have heq : BethPoint.monomialPoint η hβ hexp = u.toBethPoint :=
    BethPoint.IsMonomialAt.eq hmon hu₀
  rw [heq] at hu0
  exact hu0

/-- A point `u` of the skeleton whose centre is a generization of the generic point `η` of a stratum lies in the cell `Φ_S(Δ_S)`: it is the monomial point at `η` with the weights `α_i(u)`, and these lie in `Δ_S`. -/
theorem componentWeight_mem_stratumSimplex_of_mem_skeleton [NoetherianSpace X] {k : Type u}
    [Field k] (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {u : LinkPoint X π}
    (hu : u ∈ skeleton π)
    {η : X} (hη : IsStratumPoint π η) (hcη : u.centre ⤳ η) {T : Finset (Set X)}
    {z : T → X.presheaf.stalk η} (hz : IsLocalEquations π η T z) :
    (fun i : T => u.componentWeight i.1) ∈ stratumSimplex π η T :=
  hz.mem_stratumSimplex_of_isMonomialAt f hπ hη (fun i => u.componentWeight_nonneg i.1)
    (isMonomialAt_of_mem_skeleton f hπ hu hη hcη hz)

end LinkPoint

end Singularity
