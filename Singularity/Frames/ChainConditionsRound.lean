/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditionsOpen

/-!
# The chain conditions for appended ball families

Item PC.3b of the plan for the restated Statement P on issue #1432. A ball family of radius `T` on a chart with a finite `p`-basis `x` of the function field `K` has one flow per coordinate: the translation `x_j ↦ x_j + T X` of an ordinary coordinate, or `x_j ↦ x_j (1 + T X)` for a log coordinate, fixing the other coordinates. Appending such flows to the chain of a frame with the chain conditions (`LinkFrame.ChainConditions`, PC.1), for instance a cube frame (PC.3a), keeps the chain conditions on the chart where the flows are defined.

## The proof

The conditions are proved one field of `ChainConditions` at a time. The torus expansion exists for every link frame (PC.2, `LinkFrame.exists_isTorusExpansion`). For the group law field:

* A flow of the chain that is carried from the chain of `A` along an onto map of function fields is a coaction of the law carried along that map, and regular functions pull back. This is the argument of PC.3a.
* A ball flow is defined through Theorem 3.3.5(c) of Volume 10 of the handbook (`IsRingPBasis.existsUnique_ringHom_mvPowerSeries`): a ring map `K → K⟦X⟧` with constant term the identity is determined by its values on the `p`-basis. The same uniqueness in two variables reduces the coaction condition `θ^{(S)} ∘ θ^{(T)} = θ(S + T + c S T)` to the members of the `p`-basis (`LinkFrame.isGroupLawCoaction_of_isRingPBasis`). If the flow fixes `T`, both sides send `x_j + ...` to `x_j + T S + T T'` for a translation, a coaction of the additive law (`c = 0`), and to `x_j (1 + T S)(1 + T T') = x_j (1 + T (S + T' + T S T'))` for a log translation, a coaction of `X + Y + T X Y` (`c = T`). So a log translation needs `T` to be regular at every point of the chart.

For the integrality field (PC.1f), the carried flows keep the level of the flows of `A` (`LinkFrame.isScaledIntegralAt_of_map`). The ball flows are integral when the `p`-basis is a local `p`-basis of the chart (`LinkFrame.IsLocalPBasis`), which also makes `T` regular. That a `p`-basis of the stalk at one point is a local `p`-basis on a neighbourhood is left to item PC.9.

## Main definitions

* `LinkFrame.ballFlow hx P`: the ring map `K → K⟦X⟧` with constant term the identity and `x_i ↦ P_i`.
* `LinkFrame.translationFlow hx T j`, `LinkFrame.logFlow hx T j`: the two kinds of ball flows.

## Main results

* `LinkFrame.isGroupLawCoaction_of_isRingPBasis`: the coaction condition holds once it holds on a `p`-basis.
* `LinkFrame.isGroupLawCoaction_translationFlow`, `LinkFrame.isGroupLawCoaction_logFlow`: the ball flows are coactions of `X + Y` and of `X + Y + T X Y`.
* `LinkFrame.groupLaw_of_append`, `LinkFrame.integral_of_append`: the group law field and the integrality field for a carried chain followed by coactions.
* `LinkFrame.ChainConditions.of_append`, `LinkFrame.ChainConditions.of_ballFamily`: the chain conditions for a carried chain followed by coactions, and for a chain followed by a ball family on a chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry MvPowerSeries

universe u

namespace Singularity

namespace LinkFrame

section Coaction

variable {K : Type*} [Field K]

theorem iterFlow_apply (θ : K →+* PowerSeries K) (f : K) :
    iterFlow θ f = extendCoeffwise (σ := Unit) θ (θ f) :=
  rfl

theorem lawFlow_apply (θ : K →+* PowerSeries K) (c f : K) :
    lawFlow θ c f = PowerSeries.substAlgHom (hasSubst_groupLawSeries c) (θ f) :=
  rfl

theorem substAlgHom_groupLawSeries_C (c a : K) :
    PowerSeries.substAlgHom (hasSubst_groupLawSeries c) (PowerSeries.C a) = C a := by
  rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_C]

theorem substAlgHom_groupLawSeries_X (c : K) :
    PowerSeries.substAlgHom (hasSubst_groupLawSeries c) (PowerSeries.X : PowerSeries K) =
      groupLawSeries c := by
  rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_X (hasSubst_groupLawSeries c)]

theorem extendCoeffwise_powerSeries_C (θ : K →+* PowerSeries K) (a : K) :
    extendCoeffwise (σ := Unit) θ (PowerSeries.C a) = (sumFlatten.comp C) (θ a) := by
  change sumFlatten (map θ (C a)) = _
  rw [map_C]
  rfl

theorem extendCoeffwise_powerSeries_X (θ : K →+* PowerSeries K) :
    extendCoeffwise (σ := Unit) θ (PowerSeries.X : PowerSeries K) =
      (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) K) := by
  change sumFlatten (map θ (MvPowerSeries.X ())) = _
  rw [map_X, sumFlatten_X]

theorem sumFlatten_comp_C_powerSeries_C (a : K) :
    (sumFlatten.comp C) (PowerSeries.C a) = (C a : MvPowerSeries (Unit ⊕ Unit) K) :=
  sumFlatten_C_C a

theorem sumFlatten_comp_C_powerSeries_X :
    (sumFlatten.comp C) (PowerSeries.X : PowerSeries K) =
      (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K) :=
  sumFlatten_C_X ()

theorem constantCoeff_iterFlow {θ : K →+* PowerSeries K}
    (hθ : ∀ f, PowerSeries.constantCoeff (θ f) = f) (f : K) : constantCoeff (iterFlow θ f) = f := by
  have h := coeff_iterFlow θ f 0 0
  rw [groupLawIndex_eq, Finsupp.single_zero, Finsupp.single_zero, add_zero,
    coeff_zero_eq_constantCoeff_apply] at h
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ]

theorem constantCoeff_lawFlow {θ : K →+* PowerSeries K}
    (hθ : ∀ f, PowerSeries.constantCoeff (θ f) = f) (c f : K) :
    constantCoeff (lawFlow θ c f) = f := by
  have h := coeff_lawFlow θ c f 0 0
  rw [groupLawIndex_eq, Finsupp.single_zero, Finsupp.single_zero, add_zero,
    coeff_zero_eq_constantCoeff_apply] at h
  rw [h, Finset.sum_range_one, pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ,
    Finsupp.single_zero, Finsupp.single_zero, add_zero]
  simp

/-- A translation `t ↦ t + T X` with `T` fixed satisfies the coaction condition for the additive law at `t`. -/
theorem iterFlow_eq_lawFlow_of_eq_C_add_C_mul_X {θ : K →+* PowerSeries K} {t T : K}
    (ht : θ t = PowerSeries.C t + PowerSeries.C T * PowerSeries.X)
    (hT : θ T = PowerSeries.C T) : iterFlow θ t = lawFlow θ 0 t := by
  simp only [iterFlow_apply, lawFlow_apply, ht, hT, map_add, map_mul, extendCoeffwise_powerSeries_C,
    extendCoeffwise_powerSeries_X, sumFlatten_comp_C_powerSeries_C, sumFlatten_comp_C_powerSeries_X,
    substAlgHom_groupLawSeries_C, substAlgHom_groupLawSeries_X]
  simp only [groupLawSeries, map_zero, zero_mul, add_zero]
  ring

/-- A log translation `t ↦ t (1 + T X)` with `T` fixed satisfies the coaction condition for the law `X + Y + T X Y` at `t`. -/
theorem iterFlow_eq_lawFlow_of_eq_C_mul {θ : K →+* PowerSeries K} {t T : K}
    (ht : θ t = PowerSeries.C t * (1 + PowerSeries.C T * PowerSeries.X))
    (hT : θ T = PowerSeries.C T) : iterFlow θ t = lawFlow θ T t := by
  simp only [iterFlow_apply, lawFlow_apply, ht, hT, map_add, map_mul, map_one,
    extendCoeffwise_powerSeries_C, extendCoeffwise_powerSeries_X, sumFlatten_comp_C_powerSeries_C,
    sumFlatten_comp_C_powerSeries_X, substAlgHom_groupLawSeries_C, substAlgHom_groupLawSeries_X]
  simp only [groupLawSeries]
  ring

variable {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- **The coaction condition on a `p`-basis.** A ring map `θ : K → K⟦X⟧` with constant term the identity is a coaction of `X + Y + c X Y` once the condition holds on the members of a finite `p`-basis of `K`: both sides are ring maps `K → K⟦S, T⟧` with constant term the identity, so they agree by Theorem 3.3.5(c). -/
theorem isGroupLawCoaction_of_isRingPBasis (hx : IsRingPBasis p x) {θ : K →+* PowerSeries K}
    (hθ : ∀ f, PowerSeries.constantCoeff (θ f) = f) (c : K)
    (h : ∀ i, iterFlow θ (x i) = lawFlow θ c (x i)) : IsGroupLawCoaction θ c := by
  rw [isGroupLawCoaction_iff]
  have hu := hx.existsUnique_ringHom_mvPowerSeries (σ := Unit ⊕ Unit)
    (fun i => iterFlow θ (x i)) fun i => constantCoeff_iterFlow hθ _
  have he := hu.unique ⟨constantCoeff_iterFlow hθ, fun _ => rfl⟩
    ⟨constantCoeff_lawFlow hθ c, fun i => (h i).symm⟩
  exact fun f => RingHom.congr_fun he f

variable (hx : IsRingPBasis p x)

/-- The ring map `K → K⟦X⟧` with constant term the identity that sends the member `x_i` of the `p`-basis to `P_i` (Theorem 3.3.5(c)). -/
noncomputable def ballFlow (P : ι → PowerSeries K)
    (hP : ∀ i, PowerSeries.constantCoeff (P i) = x i) : K →+* PowerSeries K :=
  (hx.existsUnique_ringHom_mvPowerSeries P hP).exists.choose

theorem constantCoeff_ballFlow (P : ι → PowerSeries K)
    (hP : ∀ i, PowerSeries.constantCoeff (P i) = x i) (f : K) :
    PowerSeries.constantCoeff (ballFlow hx P hP f) = f :=
  (hx.existsUnique_ringHom_mvPowerSeries P hP).exists.choose_spec.1 f

theorem ballFlow_coord (P : ι → PowerSeries K)
    (hP : ∀ i, PowerSeries.constantCoeff (P i) = x i) (i : ι) : ballFlow hx P hP (x i) = P i :=
  (hx.existsUnique_ringHom_mvPowerSeries P hP).exists.choose_spec.2 i

/-- The values of the translation of radius `T` along `x_j`: `x_j ↦ x_j + T X`, and the other members are fixed. -/
noncomputable def translationVal (x : ι → K) (T : K) (j : ι) (i : ι) : PowerSeries K :=
  if i = j then PowerSeries.C (x i) + PowerSeries.C T * PowerSeries.X else PowerSeries.C (x i)

/-- The values of the log translation of radius `T` along `x_j`: `x_j ↦ x_j (1 + T X)`, and the other members are fixed. -/
noncomputable def logVal (x : ι → K) (T : K) (j : ι) (i : ι) : PowerSeries K :=
  if i = j then PowerSeries.C (x i) * (1 + PowerSeries.C T * PowerSeries.X) else PowerSeries.C (x i)

omit [Fintype ι] in
theorem constantCoeff_translationVal (T : K) (j i : ι) :
    PowerSeries.constantCoeff (translationVal x T j i) = x i := by
  unfold translationVal
  split_ifs <;> simp

omit [Fintype ι] in
theorem constantCoeff_logVal (T : K) (j i : ι) :
    PowerSeries.constantCoeff (logVal x T j i) = x i := by
  unfold logVal
  split_ifs <;> simp

/-- The translation flow of radius `T` along the coordinate `x_j`: `x_j ↦ x_j + T X`, fixing the other members of the `p`-basis. -/
noncomputable def translationFlow (T : K) (j : ι) : K →+* PowerSeries K :=
  ballFlow hx (translationVal x T j) (constantCoeff_translationVal T j)

/-- The log translation flow of radius `T` along the log coordinate `x_j`: `x_j ↦ x_j (1 + T X)`, fixing the other members of the `p`-basis. -/
noncomputable def logFlow (T : K) (j : ι) : K →+* PowerSeries K :=
  ballFlow hx (logVal x T j) (constantCoeff_logVal T j)

theorem constantCoeff_translationFlow (T : K) (j : ι) (f : K) :
    PowerSeries.constantCoeff (translationFlow hx T j f) = f :=
  constantCoeff_ballFlow hx _ _ f

theorem constantCoeff_logFlow (T : K) (j : ι) (f : K) :
    PowerSeries.constantCoeff (logFlow hx T j f) = f :=
  constantCoeff_ballFlow hx _ _ f

theorem translationFlow_coord_self (T : K) (j : ι) :
    translationFlow hx T j (x j) = PowerSeries.C (x j) + PowerSeries.C T * PowerSeries.X := by
  simp [translationFlow, ballFlow_coord, translationVal]

theorem translationFlow_coord_of_ne (T : K) {i j : ι} (hij : i ≠ j) :
    translationFlow hx T j (x i) = PowerSeries.C (x i) := by
  simp only [translationFlow, ballFlow_coord, translationVal, hij, ↓reduceIte]

theorem logFlow_coord_self (T : K) (j : ι) :
    logFlow hx T j (x j) = PowerSeries.C (x j) * (1 + PowerSeries.C T * PowerSeries.X) := by
  simp [logFlow, ballFlow_coord, logVal]

theorem logFlow_coord_of_ne (T : K) {i j : ι} (hij : i ≠ j) :
    logFlow hx T j (x i) = PowerSeries.C (x i) := by
  simp only [logFlow, ballFlow_coord, logVal, hij, ↓reduceIte]

/-- A translation flow that fixes its radius `T` is a coaction of the additive law `X + Y`. -/
theorem isGroupLawCoaction_translationFlow {T : K} {j : ι}
    (hT : translationFlow hx T j T = PowerSeries.C T) :
    IsGroupLawCoaction (translationFlow hx T j) 0 := by
  refine isGroupLawCoaction_of_isRingPBasis hx (constantCoeff_translationFlow hx T j) 0 fun i => ?_
  by_cases hij : i = j
  · subst hij
    exact iterFlow_eq_lawFlow_of_eq_C_add_C_mul_X (translationFlow_coord_self hx T i) hT
  · exact iterFlow_eq_lawFlow_of_eq_C 0 (translationFlow_coord_of_ne hx T hij)

/-- A log translation flow that fixes its radius `T` is a coaction of the law `X + Y + T X Y`. -/
theorem isGroupLawCoaction_logFlow {T : K} {j : ι} (hT : logFlow hx T j T = PowerSeries.C T) :
    IsGroupLawCoaction (logFlow hx T j) T := by
  refine isGroupLawCoaction_of_isRingPBasis hx (constantCoeff_logFlow hx T j) T fun i => ?_
  by_cases hij : i = j
  · subst hij
    exact iterFlow_eq_lawFlow_of_eq_C_mul (logFlow_coord_self hx T i) hT
  · exact iterFlow_eq_lawFlow_of_eq_C T (logFlow_coord_of_ne hx T hij)

/-- If the members of the `p`-basis are the images of `y` under `φ : R → K`, a translation of radius `x_{j₀}` sends each `x_i` to a series with coefficients in `φ(R)`. -/
theorem translationFlow_mem_range {R : Type*} [CommRing R] (φ : R →+* K) {y : ι → R}
    (hy : ∀ i, φ (y i) = x i) (j₀ j i : ι) :
    translationFlow hx (x j₀) j (x i) ∈ (PowerSeries.map φ).range := by
  by_cases hij : i = j
  · subst hij
    rw [translationFlow_coord_self]
    exact ⟨PowerSeries.C (y i) + PowerSeries.C (y j₀) * PowerSeries.X, by simp [hy]⟩
  · rw [translationFlow_coord_of_ne hx _ hij]
    exact ⟨PowerSeries.C (y i), by simp [hy]⟩

/-- If the members of the `p`-basis are the images of `y` under `φ : R → K`, a log translation of radius `x_{j₀}` sends each `x_i` to a series with coefficients in `φ(R)`. -/
theorem logFlow_mem_range {R : Type*} [CommRing R] (φ : R →+* K) {y : ι → R}
    (hy : ∀ i, φ (y i) = x i) (j₀ j i : ι) :
    logFlow hx (x j₀) j (x i) ∈ (PowerSeries.map φ).range := by
  by_cases hij : i = j
  · subst hij
    rw [logFlow_coord_self]
    exact ⟨PowerSeries.C (y i) * (1 + PowerSeries.C (y j₀) * PowerSeries.X), by simp [hy]⟩
  · rw [logFlow_coord_of_ne hx _ hij]
    exact ⟨PowerSeries.C (y i), by simp [hy]⟩

end Coaction

variable {k : Type u} [Field k]

/-- **The group law field for an appended chain.** Let `B` be a frame with a morphism `h : X_B ⟶ X_A` and a map `ι : K_A → K_B` onto `K_B` that extends the maps of local rings along `h`, If the chain of `B` is the chain of `A` carried along `ι`, followed by `r` flows that are coactions of laws `X + Y + c X Y` with `c` regular at every point, and `A` has the chain conditions, then every flow of `B` is such a coaction. -/
theorem groupLaw_of_append {A B : LinkFrame.{u} k} (hA : A.ChainConditions)
    (h : B.X ⟶ A.X) (ι : A.X.functionField →+* B.X.functionField)
    (hι : ∀ z, ι.comp (algebraMap (A.X.presheaf.stalk (h z)) A.X.functionField) =
      (algebraMap (B.X.presheaf.stalk z) B.X.functionField).comp (h.stalkMap z).hom)
    (hsurj : Function.Surjective ι) {r : ℕ} (hlen : B.chainLength = A.chainLength + r)
    (hflow : ∀ i g, B.flow (Fin.cast hlen.symm (Fin.castAdd r i)) (ι g) =
      PowerSeries.map ι (A.flow i g))
    (hnew : ∀ j : Fin r, ∃ c, (∀ z, B.IsRegularRatAt z c) ∧
      IsGroupLawCoaction (B.flow (Fin.cast hlen.symm (Fin.natAdd A.chainLength j))) c) :
    ∀ i, ∃ c, (∀ z, B.IsRegularRatAt z c) ∧ IsGroupLawCoaction (B.flow i) c := by
  intro j
  obtain ⟨j, rfl⟩ : ∃ j', Fin.cast hlen.symm j' = j := ⟨Fin.cast hlen j, by simp⟩
  cases j using Fin.addCases with
  | left i =>
    obtain ⟨c, hc, hθ⟩ := hA.groupLaw i
    have hgen : Subfield.closure (Set.range ι) = ⊤ := by
      rw [hsurj.range_eq, Subfield.closure_univ]
    refine ⟨ι c, fun z => isRegularRatAt_map h ι z (hι z) (hc (h z)),
      isGroupLawCoaction_of_closure hgen ?_⟩
    rintro f ⟨g, rfl⟩
    exact iterFlow_map ι hθ (hflow i) g
  | right j => exact hnew j

/-- **The integrality field for an appended chain.** Let `B` be a frame with a morphism `h : X_B ⟶ X_A` whose maps of local rings are onto, a map `ι : K_A → K_B` that extends them, and the boundary of `B` in the ideal generated by the boundary of `A`. If the chain of `B` is the chain of `A` carried along `ι` with the same radii, followed by `r` integral flows, and `A` has the chain conditions, then every flow of `B` is integral. -/
theorem integral_of_append {A B : LinkFrame.{u} k} (hA : A.ChainConditions)
    (h : B.X ⟶ A.X) (ι : A.X.functionField →+* B.X.functionField)
    (hι : ∀ z, ι.comp (algebraMap (A.X.presheaf.stalk (h z)) A.X.functionField) =
      (algebraMap (B.X.presheaf.stalk z) B.X.functionField).comp (h.stalkMap z).hom)
    (hstalk : ∀ z, Function.Surjective (h.stalkMap z).hom)
    (hbd : ∀ z, stalkIdeal B.boundary z ≤ (stalkIdeal A.boundary (h z)).map (h.stalkMap z).hom)
    {r : ℕ} (hlen : B.chainLength = A.chainLength + r)
    (hflow : ∀ i g, B.flow (Fin.cast hlen.symm (Fin.castAdd r i)) (ι g) =
      PowerSeries.map ι (A.flow i g))
    (hrad : ∀ i, B.radius (Fin.cast hlen.symm (Fin.castAdd r i)) = A.radius i)
    (hdom : ∀ i z, InDom B.flowDomain (Fin.cast hlen.symm (Fin.castAdd r i)) z →
      InDom A.flowDomain i (h z))
    (hnew : ∀ j : Fin r, ∃ N, B.IsIntegralFlow (Fin.cast hlen.symm (Fin.natAdd A.chainLength j)) N) :
    ∀ i, ∃ N, B.IsIntegralFlow i N := by
  intro j
  obtain ⟨j, rfl⟩ : ∃ j', Fin.cast hlen.symm j' = j := ⟨Fin.cast hlen j, by simp⟩
  cases j using Fin.addCases with
  | left i =>
    obtain ⟨N, hN, hint⟩ := hA.integral i
    exact ⟨N, (hrad i).trans hN, fun z hz =>
      isScaledIntegralAt_of_map h ι (hι z) (hstalk z) (hbd z) (hflow i) (hint (h z) (hdom i z hz))⟩
  | right j => exact hnew j

/-- **The chain conditions for an appended chain.** The frame `B` of `LinkFrame.groupLaw_of_append`, whose chain is the chain of a frame `A` with the chain conditions carried along `ι` with the same radii, followed by integral coactions of laws `X + Y + c X Y` with `c` regular at every point, has the chain conditions, if the maps of local rings along `h` are onto and the boundary of `B` lies in the ideal generated by the boundary of `A`. The torus expansion exists for every link frame (PC.2). -/
theorem ChainConditions.of_append {A B : LinkFrame.{u} k} (hA : A.ChainConditions)
    (h : B.X ⟶ A.X) (ι : A.X.functionField →+* B.X.functionField)
    (hι : ∀ z, ι.comp (algebraMap (A.X.presheaf.stalk (h z)) A.X.functionField) =
      (algebraMap (B.X.presheaf.stalk z) B.X.functionField).comp (h.stalkMap z).hom)
    (hsurj : Function.Surjective ι) (hstalk : ∀ z, Function.Surjective (h.stalkMap z).hom)
    (hbd : ∀ z, stalkIdeal B.boundary z ≤ (stalkIdeal A.boundary (h z)).map (h.stalkMap z).hom)
    {r : ℕ} (hlen : B.chainLength = A.chainLength + r)
    (hflow : ∀ i g, B.flow (Fin.cast hlen.symm (Fin.castAdd r i)) (ι g) =
      PowerSeries.map ι (A.flow i g))
    (hrad : ∀ i, B.radius (Fin.cast hlen.symm (Fin.castAdd r i)) = A.radius i)
    (hdom : ∀ i z, InDom B.flowDomain (Fin.cast hlen.symm (Fin.castAdd r i)) z →
      InDom A.flowDomain i (h z))
    (hnew : ∀ j : Fin r, ∃ c, (∀ z, B.IsRegularRatAt z c) ∧
      IsGroupLawCoaction (B.flow (Fin.cast hlen.symm (Fin.natAdd A.chainLength j))) c)
    (hint : ∀ j : Fin r, ∃ N, B.IsIntegralFlow (Fin.cast hlen.symm (Fin.natAdd A.chainLength j)) N) :
    B.ChainConditions :=
  ⟨B.exists_isTorusExpansion, groupLaw_of_append hA h ι hι hsurj hlen hflow hnew,
    integral_of_append hA h ι hι hstalk hbd hlen hflow hrad hdom hint⟩

/-- **The chain conditions for an appended ball family.** Let `A` be a frame with the chain conditions, for instance a cube frame (`LinkFrame.CubeFrame.chainConditions`), and `B` a frame on a chart, an open subset of `X_A` through the open immersion `h`, whose boundary lies in the ideal generated by the boundary of `A`. Let `x` be a finite `p`-basis of `K_B` that is a local `p`-basis of the chart (`LinkFrame.IsLocalPBasis`): at every point of the chart the `x_i` lift to germs `y_i` and every germ lies in `frobeniusAdjoin p y`. Let `T = x_{j₀}` be a member of it. If the chain of `B` is the chain of `A` carried along `ι` with the same radii, followed by a ball family of radius `T` with radii `e^(-N_j)`, one translation or log translation along each coordinate `x_{σ j} ≠ T`, then `B` has the chain conditions.

The local `p`-basis is what makes the ball flows integral, and it gives the regularity of `T`. Regularity of the `x_i` alone is not enough. For `x = t^(p+1)` on the affine line in characteristic `p`, `x` is a `p`-basis of `k(t)`, regular everywhere, and `dx = t^p dt`. The translation `x ↦ x + X` has the derivation `θ_1 = t^(-p) d/dt` as its term of degree one, which sends the germ `t` to `t^(-p)`, not regular at `t = 0`. There the germ `t` is not in `frobeniusAdjoin p x`. A family of log coordinates is covered when the generators of the monoid are among the `x_i`. -/
theorem ChainConditions.of_ballFamily {A B : LinkFrame.{u} k} (hA : A.ChainConditions)
    (h : B.X ⟶ A.X) [IsOpenImmersion h] (ι : A.X.functionField →+* B.X.functionField)
    (hι : ∀ z, ι.comp (algebraMap (A.X.presheaf.stalk (h z)) A.X.functionField) =
      (algebraMap (B.X.presheaf.stalk z) B.X.functionField).comp (h.stalkMap z).hom)
    {r : ℕ} (hlen : B.chainLength = A.chainLength + r)
    (hflow : ∀ i g, B.flow (Fin.cast hlen.symm (Fin.castAdd r i)) (ι g) =
      PowerSeries.map ι (A.flow i g))
    {p : ℕ} [Fact p.Prime] [CharP B.X.functionField p] {n : Type*} [Fintype n] [DecidableEq n]
    {x : n → B.X.functionField} (hx : IsRingPBasis p x) (hloc : B.IsLocalPBasis p x) (j₀ : n)
    (σ : Fin r → n) (hσ : ∀ j, σ j ≠ j₀)
    (hball : ∀ j, B.flow (Fin.cast hlen.symm (Fin.natAdd A.chainLength j)) =
        translationFlow hx (x j₀) (σ j) ∨
      B.flow (Fin.cast hlen.symm (Fin.natAdd A.chainLength j)) = logFlow hx (x j₀) (σ j))
    (hbd : ∀ z, stalkIdeal B.boundary z ≤ (stalkIdeal A.boundary (h z)).map (h.stalkMap z).hom)
    (hrad : ∀ i, B.radius (Fin.cast hlen.symm (Fin.castAdd r i)) = A.radius i)
    (hdom : ∀ i z, InDom B.flowDomain (Fin.cast hlen.symm (Fin.castAdd r i)) z →
      InDom A.flowDomain i (h z))
    (hradNew : ∀ j, ∃ N : ℕ,
      B.radius (Fin.cast hlen.symm (Fin.natAdd A.chainLength j)) = Real.exp (-(N : ℝ))) :
    B.ChainConditions := by
  refine hA.of_append h ι hι (surjective_of_isOpenImmersion h ι hι)
    (fun z => (CategoryTheory.ConcreteCategory.bijective_of_isIso (h.stalkMap z)).2) hbd hlen hflow
    hrad hdom (fun j => ?_) fun j => ?_
  · rcases hball j with hj | hj
    · refine ⟨0, B.isRegularRatAt_zero, ?_⟩
      rw [hj]
      exact isGroupLawCoaction_translationFlow hx (translationFlow_coord_of_ne hx _ (hσ j).symm)
    · refine ⟨x j₀, fun z => hloc.isRegularRatAt z j₀, ?_⟩
      rw [hj]
      exact isGroupLawCoaction_logFlow hx (logFlow_coord_of_ne hx _ (hσ j).symm)
  · obtain ⟨N, hN⟩ := hradNew j
    refine ⟨N, hN, fun y _ => ?_⟩
    rcases hball j with hj | hj <;> rw [hj]
    · exact hloc.isScaledIntegral (constantCoeff_translationFlow hx _ _)
        (fun z _ hy i => translationFlow_mem_range hx _ hy j₀ (σ j) i) N y
    · exact hloc.isScaledIntegral (constantCoeff_logFlow hx _ _)
        (fun z _ hy i => logFlow_mem_range hx _ hy j₀ (σ j) i) N y

end LinkFrame

end Singularity
