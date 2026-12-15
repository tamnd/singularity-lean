/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FixedBoundaryPow
import Singularity.Frames.RestrictOpen

/-!
# The pre-scaled frame of a link frame

For Statement P (node SG0V10110G), item P6 step 5c. Let `A` be a link frame whose flow `θ_i` has radius `e^(-N_i)`. A pre-scaling chart of `A` is a torus stable open set `V` with sections `T_i` on `V` that are homogeneous, generate `π^(N_i)` at every point of `V`, are `1` at level `0`, and are fixed by the flow `i`. The pre-scaled frame `A^T` is the restriction `A|V` with the flow `i` replaced by `f ↦ θ_i(f)(T_i ε)`, so with coefficients `T_i^m θ_{i,m}(f)`, and with every radius `1`.

## The proof

The coefficient `T_i^m θ_{i,m}(f)` has weight `ℓ + m (χ_i + ℓ_T)`, where `ℓ_T` is the weight of `T_i`. At a point `w` of the link of `V`, the germ of `T_i` lies in `(a^(N_i))` for a generator `a` of `π`, so `|T_i|_w ≤ |π|_w^(N_i) = e^(-N_i) = Λ_i`. Hence a bound `|θ_{i,m}(f)|_w ≤ c Λ_i^(-m)` gives `|T_i^m θ_{i,m}(f)|_w ≤ c`. This gives condition (C3) for `A^T` from that of `A`, and it carries every stable ideal of `A` to a stable ideal of `A^T` (`IsStable.preScale`).

The law: since `θ_i(T_i) = T_i`, the coefficient of `S^a U^b` in the iterate of the pre-scaled flow is `T_i^(a+b)` times that of `θ_i`. Rescaling both variables by `t` sends `S + U + c S U` to `t (S + U + c t S U)`, so the pre-scaled flow is a coaction of the law `X + Y + c T_i X Y`. Integrality at level `0`: `T_i = u a^(N_i)` at each point, and `a^(N_i m) θ_{i,m}(f)` is regular, so `T_i^m θ_{i,m}(f)` is regular.

## Main definitions

* `LinkFrame.StableOpen.toFunctionField`: the map from the sections on a torus stable open set to the function field.
* `LinkFrame.PreScaleChart`: a pre-scaling chart.
* `LinkFrame.preScale`: the pre-scaled frame `A^T`.

## Main results

* `LinkFrame.coeff_preScale_flow`: the coefficients of the pre-scaled flows.
* `LinkFrame.PreScaleChart.isGroupLawCoaction_flow`: the law of a pre-scaled flow.
* `LinkFrame.chainConditions_preScale`: `A^T` has the chain conditions if `A` has them.
* `LinkFrame.IsStable.preScale`: a stable ideal of `A` restricts to a stable ideal of `A^T`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

section Rescale

variable {K : Type*} [Field K]

/-- Rescaling both variables of the law `S + U + c S U` by `t` gives `t (S + U + c t S U)`. -/
theorem rescale_groupLawSeries (c t : K) :
    MvPowerSeries.rescale (fun _ => t) (groupLawSeries c) =
      MvPowerSeries.C t * groupLawSeries (c * t) := by
  have hX (s : Unit ⊕ Unit) : MvPowerSeries.rescale (fun _ => t)
      (MvPowerSeries.X s : MvPowerSeries (Unit ⊕ Unit) K) = MvPowerSeries.C t * MvPowerSeries.X s := by
    rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_X (MvPowerSeries.HasSubst.smul_X _),
      Pi.smul_apply', MvPowerSeries.smul_eq_C_mul]
  have hC (r : K) : MvPowerSeries.rescale (fun _ => t)
      (MvPowerSeries.C r : MvPowerSeries (Unit ⊕ Unit) K) = MvPowerSeries.C r := by
    rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_C]
  simp only [groupLawSeries, map_add, map_mul, hX, hC]
  ring

/-- The coefficient of `S^a U^b` in `(S + U + c S U)^m`, times `t^(a+b)`, is `t^m` times that in `(S + U + c t S U)^m`. -/
theorem coeff_groupLawPoly_pow_mul (c t : K) (m a b : ℕ) :
    t ^ (a + b) * (groupLawPoly c ^ m).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      t ^ m * (groupLawPoly (c * t) ^ m).coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  rw [← coeff_groupLawSeries_pow, ← coeff_groupLawSeries_pow]
  have h := congrArg (MvPowerSeries.coeff (groupLawIndex a b))
    (congrArg (· ^ m) (rescale_groupLawSeries c t))
  have hprod : ((groupLawIndex a b).prod fun _ n => t ^ n) = t ^ (a + b) := by
    rw [groupLawIndex_eq, Finsupp.prod_add_index' (fun _ => pow_zero t) (fun _ _ _ => pow_add t _ _)]
    simp only [Finsupp.prod_single_index, pow_zero]
    ring
  simp only [← map_pow, MvPowerSeries.coeff_rescale, mul_pow, MvPowerSeries.coeff_C_mul] at h
  rwa [hprod] at h

/-- **The law of a rescaled coaction.** If `θ` is a coaction of `X + Y + c X Y` and fixes `t`, then `f ↦ θ(f)(t ε)` is a coaction of `X + Y + c t X Y`. -/
theorem isGroupLawCoaction_rescale {θ : K →+* PowerSeries K} {c t : K}
    (h : IsGroupLawCoaction θ c) (ht : θ t = C t) :
    IsGroupLawCoaction ((rescale t).comp θ) (c * t) := by
  rw [isGroupLawCoaction_iff_coeff] at h ⊢
  intro f a b
  simp only [RingHom.comp_apply, coeff_rescale]
  rw [map_mul, map_pow, ht, ← map_pow, coeff_C_mul, h f a b, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  linear_combination coeff m (θ f) * coeff_groupLawPoly_pow_mul c t m a b

end Rescale

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace StableOpen

instance nonempty_opens (V : A.StableOpen) : Nonempty V.U :=
  let ⟨x, hx⟩ := V.nonempty
  ⟨⟨x, hx⟩⟩

/-- The map from the sections on a torus stable open set `V` to the function field `K(X)`. -/
noncomputable def toFunctionField (V : A.StableOpen) : Γ(A.X, V.U) →+* A.X.functionField :=
  (A.X.germToFunctionField V.U).hom

/-- The image in `K(X)` of the germ of a section is its image under `toFunctionField`. -/
theorem algebraMap_germ (V : A.StableOpen) (z : A.X) (hz : z ∈ V.U) (s : Γ(A.X, V.U)) :
    algebraMap _ A.X.functionField (A.X.presheaf.germ V.U z hz s) = V.toFunctionField s :=
  A.X.algebraMap_germ_eq_germToFunctionField hz s

/-- The map to `K(X)` through the stalk at any point of `V` is `toFunctionField`. -/
theorem sectionsToFunctionField_eq (V : A.StableOpen) (z : A.X) (hz : z ∈ V.U) :
    sectionsToFunctionField V.U z hz = V.toFunctionField :=
  RingHom.ext (V.algebraMap_germ z hz)

end StableOpen

/-- **A pre-scaling chart of `A`**: a torus stable open set `V`, the level `N_i` of each flow read from its radius, and for each flow a section `T_i` on `V`. `T_i` depends only on the level, is `1` at level `0`, is homogeneous, generates `π^(N_i)` at every point of `V`, and is fixed by the flow `i`. So `T_N` is fixed by every flow of level `N`: this is `FixesBoundaryPow` made uniform on `V`. -/
structure PreScaleChart (A : LinkFrame.{u} k) where
  /-- The chart. -/
  V : A.StableOpen
  /-- The level `N_i` of the flow `i`. -/
  level : Fin A.chainLength → ℕ
  radius_eq : ∀ i, A.radius i = Real.exp (-(level i : ℝ))
  /-- The section `T_i = T_(N_i)` that pre-scales the flow `i`. -/
  T : Fin A.chainLength → Γ(A.X, V.U)
  T_congr : ∀ i j, level i = level j → T i = T j
  T_of_level_eq_zero : ∀ i, level i = 0 → T i = 1
  homogeneous : ∀ i, ∃ ℓ, V.toFunctionField (T i) ∈ A.weight ℓ
  span_eq : ∀ i (z : A.X) (hz : z ∈ V.U),
    stalkIdeal A.boundary z ^ level i = Ideal.span {A.X.presheaf.germ V.U z hz (T i)}
  flow_T : ∀ i, A.flow i (V.toFunctionField (T i)) = PowerSeries.C (V.toFunctionField (T i))

namespace PreScaleChart

variable (P : A.PreScaleChart)

/-- The germ of `T_i` at a point of `V`, as a germ of the open subscheme `V`. -/
noncomputable def germT (i : Fin A.chainLength) (y : P.V.U.toScheme) :
    P.V.U.toScheme.presheaf.stalk y :=
  (P.V.U.ι.stalkMap y).hom (A.X.presheaf.germ P.V.U (P.V.U.ι y) (P.V.ι_mem y) (P.T i))

theorem algebraMap_germT (i) (y : P.V.U.toScheme) :
    algebraMap _ P.V.U.toScheme.functionField (P.germT i y) =
      P.V.fieldEquiv (P.V.toFunctionField (P.T i)) := by
  rw [germT, ← P.V.fieldEquiv_algebraMap,
    ← P.V.sectionsToFunctionField_eq (P.V.U.ι y) (P.V.ι_mem y)]
  rfl

theorem span_germT (i) (y : P.V.U.toScheme) :
    stalkIdeal (A.boundary.comap P.V.U.ι) y ^ P.level i = Ideal.span {P.germT i y} := by
  rw [stalkIdeal_comap, pullbackIdealAt, ← Ideal.map_pow, P.span_eq i _ (P.V.ι_mem y),
    Ideal.map_span, Set.image_singleton]
  rfl

/-- The germ of `T_i` at a point of `V` is a multiple of `a^(N_i)`, for a generator `a` of `π` there. -/
theorem germ_mem_span_pow (i) {z : A.X} (hz : z ∈ P.V.U) {a : A.X.presheaf.stalk z}
    (ha : stalkIdeal A.boundary z = Ideal.span {a}) :
    A.X.presheaf.germ P.V.U z hz (P.T i) ∈ Ideal.span {a ^ P.level i} := by
  rw [← Ideal.span_singleton_pow, ← ha, P.span_eq i z hz]
  exact Ideal.mem_span_singleton_self _

/-- At a point of the link of `V`, `|T_i| ≤ e^(-N_i)`. -/
theorem seminorm_germ_le (i) (w : LinkPoint P.V.U.toScheme (A.boundary.comap P.V.U.ι)) :
    (LinkPoint.comap P.V.U.ι w).seminorm
        (A.X.presheaf.germ P.V.U (P.V.U.ι w.centre) (P.V.ι_mem _) (P.T i)) ≤
      Real.exp (-(P.level i : ℝ)) := by
  obtain ⟨a, -, ha⟩ := A.boundary_invertible (P.V.U.ι w.centre)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (P.germ_mem_span_pow i (P.V.ι_mem _) ha)
  let s : MulRingSeminorm (A.X.presheaf.stalk (P.V.U.ι w.centre)) :=
    (LinkPoint.comap P.V.U.ι w).seminorm
  have hs : ∀ x, s x ≤ 1 := (LinkPoint.comap P.V.U.ι w).le_one
  have hmem : a ∈ stalkIdeal A.boundary (P.V.U.ι w.centre) := by
    rw [ha]; exact Ideal.mem_span_singleton_self a
  have hle : s a ≤ Real.exp (-1) :=
    ((LinkPoint.comap P.V.U.ι w).toBethPoint.seminorm_le_idealNorm hmem).trans_eq
      (LinkPoint.comap P.V.U.ι w).idealNorm_boundary
  show s _ ≤ _
  rw [← hr, map_mul, map_pow]
  calc s r * s a ^ P.level i ≤ 1 * s a ^ P.level i :=
        mul_le_mul_of_nonneg_right (hs r) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ Real.exp (-1) ^ P.level i := by
        rw [one_mul]
        exact pow_le_pow_left₀ (apply_nonneg _ _) hle _
    _ = Real.exp (-(P.level i : ℝ)) := by rw [← Real.exp_nat_mul, mul_neg_one]

/-- The flow `i` pre-scaled by `T_i`, carried to `K(V)`: `f ↦ θ_i(f)(T_i ε)`. -/
noncomputable def flow (i : Fin A.chainLength) :
    P.V.U.toScheme.functionField →+* PowerSeries P.V.U.toScheme.functionField :=
  liftSeries P.V.fieldEquiv ((rescale (P.V.toFunctionField (P.T i))).comp (A.flow i))

theorem coeff_flow (i : Fin A.chainLength) (f : A.X.functionField) (m : ℕ) :
    coeff m (P.flow i (P.V.fieldEquiv f)) =
      P.V.fieldEquiv (P.V.toFunctionField (P.T i) ^ m * coeff m (A.flow i f)) := by
  rw [flow, liftSeries_apply, coeff_map, RingHom.comp_apply, coeff_rescale]
  rfl

/-- A bound `|θ_{i,m}(f)| ≤ c Λ_i^(-m)` at the restricted point gives `|T_i^m θ_{i,m}(f)| ≤ c`. -/
theorem normLE_coeff_flow (i : Fin A.chainLength)
    (w : LinkPoint P.V.U.toScheme (A.boundary.comap P.V.U.ι))
    (f : A.X.presheaf.stalk (P.V.U.ι w.centre)) (m : ℕ) {c : ℝ}
    (h : (LinkPoint.comap P.V.U.ι w).NormLE (coeff m (A.flow i (algebraMap _ _ f)))
      (c / A.radius i ^ m)) :
    w.NormLE (coeff m (P.flow i (algebraMap _ _ ((P.V.U.ι.stalkMap w.centre).hom f)))) c := by
  rw [← P.V.fieldEquiv_algebraMap, coeff_flow]
  refine BethPoint.NormLE.comap (P.V.fieldEquiv_comp_algebraMap w.centre) ?_
  set g := A.X.presheaf.germ P.V.U (P.V.U.ι w.centre) (P.V.ι_mem _) (P.T i)
  rw [← P.V.algebraMap_germ _ (P.V.ι_mem w.centre), ← map_pow]
  refine ((BethPoint.normLE_algebraMap (LinkPoint.comap P.V.U.ι w).toBethPoint (g ^ m)).mul h).mono ?_
  have hΛ := pow_pos (A.radius_pos i) m
  let s : MulRingSeminorm (A.X.presheaf.stalk (P.V.U.ι w.centre)) :=
    (LinkPoint.comap P.V.U.ι w).seminorm
  have hg : s g ≤ A.radius i := by rw [P.radius_eq]; exact P.seminorm_germ_le i w
  show s (g ^ m) * _ ≤ c
  rw [map_pow]
  calc s g ^ m * (c / A.radius i ^ m) ≤ A.radius i ^ m * (c / A.radius i ^ m) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (apply_nonneg _ _) hg m) h.nonneg
    _ = c := by field_simp

/-- An ideal `J` with `|θ_{i,m}(f)|_w ≤ |J|_w Λ_i^(-m)` for its germs `f` has `|T_i^m θ_{i,m}(f)|_w ≤ |J|_w` on `V`: the bound of a stable ideal for the pre-scaled flows, with radius `1`. -/
theorem flow_normLE (J : A.X.IdealSheafData)
    (hJ : OnDomain A.flowDomain fun i (w : A.Link) => ∀ f ∈ stalkIdeal J w.centre, ∀ m : ℕ,
      0 < m → w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m))
    (i : Fin A.chainLength) (w : LinkPoint P.V.U.toScheme (A.boundary.comap P.V.U.ι))
    (hw : P.V.U.ι w.centre ∈ A.Dom i) (g)
    (hg : g ∈ stalkIdeal (J.comap P.V.U.ι) w.centre) (m : ℕ) (hm : 0 < m) :
    w.NormLE (coeff m (P.flow i (algebraMap _ _ g))) (w.idealNorm (J.comap P.V.U.ι) / (1 : ℝ) ^ m) := by
  rw [one_pow, div_one]
  rw [stalkIdeal_comap, pullbackIdealAt] at hg
  obtain ⟨g', hg', rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (ConcreteCategory.bijective_of_isIso (P.V.U.ι.stalkMap w.centre)).2).1 hg
  refine P.normLE_coeff_flow i w g' m ?_
  rw [← LinkPoint.idealNorm_comap]
  exact hJ.apply (w := LinkPoint.comap P.V.U.ι w) hw g' hg' m hm

/-- Condition (C3) for the pre-scaled flows, with radius `1`. -/
theorem flow_boundary (i : Fin A.chainLength)
    (w : LinkPoint P.V.U.toScheme (A.boundary.comap P.V.U.ι)) (hw : P.V.U.ι w.centre ∈ A.Dom i)
    (g) (hg : g ∈ stalkIdeal (A.boundary.comap P.V.U.ι) w.centre) (m : ℕ) (hm : 0 < m) :
    w.NormLE (coeff m (P.flow i (algebraMap _ _ g)))
      (w.idealNorm (A.boundary.comap P.V.U.ι) / (1 : ℝ) ^ m) :=
  P.flow_normLE A.boundary A.flow_boundary i w hw g hg m hm

/-- The law of a pre-scaled flow: `X + Y + c T_i X Y`. This is where `flow_T` is used. -/
theorem isGroupLawCoaction_flow (i : Fin A.chainLength) {c : A.X.functionField}
    (h : IsGroupLawCoaction (A.flow i) c) :
    IsGroupLawCoaction (P.flow i) (P.V.fieldEquiv (c * P.V.toFunctionField (P.T i))) := by
  refine isGroupLawCoaction_of_closure (s := Set.univ) Subfield.closure_univ fun f _ => ?_
  obtain ⟨g, rfl⟩ := P.V.fieldEquiv.surjective f
  exact iterFlow_map P.V.fieldEquiv.toRingHom (θ' := P.flow i)
    (isGroupLawCoaction_rescale h (P.flow_T i)) (fun g => liftSeries_apply _ _ g) g

/-- The law constant `c T_i` of a pre-scaled flow is regular on `V` when `c` is regular on `X`. -/
theorem exists_algebraMap_eq_law {c : A.X.functionField} (hc : ∀ z, A.IsRegularRatAt z c)
    (i : Fin A.chainLength) (y : P.V.U.toScheme) :
    ∃ r : P.V.U.toScheme.presheaf.stalk y,
      algebraMap _ P.V.U.toScheme.functionField r = P.V.fieldEquiv (c * P.V.toFunctionField (P.T i)) := by
  obtain ⟨a, ha⟩ := hc (P.V.U.ι y)
  refine ⟨(P.V.U.ι.stalkMap y).hom (a * A.X.presheaf.germ P.V.U (P.V.U.ι y) (P.V.ι_mem y) (P.T i)), ?_⟩
  rw [← P.V.fieldEquiv_algebraMap]
  congr 1
  rw [map_mul, ha, P.V.algebraMap_germ]

/-- The pre-scaled flows are integral of level `0`: `T_i^m θ_{i,m}(f) = u^m a^(N_i m) θ_{i,m}(f)` is regular, for a generator `a` of `π`. -/
theorem exists_algebraMap_eq_coeff_flow (hA : A.ChainConditions) (i : Fin A.chainLength)
    (y : P.V.U.toScheme) (hy : InDom A.flowDomain i (P.V.U.ι y))
    (f : P.V.U.toScheme.presheaf.stalk y) (m : ℕ) :
    ∃ r : P.V.U.toScheme.presheaf.stalk y,
      algebraMap _ P.V.U.toScheme.functionField r = coeff m (P.flow i (algebraMap _ _ f)) := by
  obtain ⟨f', rfl⟩ := (ConcreteCategory.bijective_of_isIso (P.V.U.ι.stalkMap y)).2 f
  obtain ⟨N, hrad, hint⟩ := hA.integral i
  have hN : N = P.level i := by
    have h := Real.exp_injective (hrad.symm.trans (P.radius_eq i))
    exact_mod_cast neg_inj.1 h
  subst hN
  obtain ⟨b, -, hb⟩ := A.boundary_invertible (P.V.U.ι y)
  obtain ⟨r, hr⟩ := hint _ hy b hb f' m
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (P.germ_mem_span_pow i (P.V.ι_mem y) hb)
  refine ⟨(P.V.U.ι.stalkMap y).hom (u ^ m * r), ?_⟩
  rw [← P.V.fieldEquiv_algebraMap, ← P.V.fieldEquiv_algebraMap, P.coeff_flow]
  congr 1
  rw [map_mul, hr, ← P.V.algebraMap_germ _ (P.V.ι_mem y), ← hu]
  simp only [map_mul, map_pow, pow_mul, mul_pow]
  ring

end PreScaleChart

/-- **The pre-scaled frame `A^T`** on the chart `V`: the frame `A|V` (`restrictOpen`) with the flow `i` replaced by `θ_i(·)(T_i ε)`, carried to `K(V)`, and every radius `1`. -/
noncomputable def preScale (P : A.PreScaleChart) : LinkFrame.{u} k :=
  { A.restrictOpen P.V with
    flow := P.flow
    radius := fun _ => 1
    radius_pos := fun _ => one_pos
    constantCoeff_flow := fun (i : Fin A.chainLength) => constantCoeff_liftSeries _ fun q => by
      rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply]
      exact A.constantCoeff_flow i q
    flow_weight := fun (i : Fin A.chainLength) => by
      obtain ⟨χ, hχ⟩ := A.flow_weight i
      obtain ⟨ℓT, hT⟩ := P.homogeneous i
      refine ⟨(χ + ℓT : Fin A.rank → ℤ), ?_⟩
      rintro (ℓ : Fin A.rank → ℤ) _ m ⟨g, hg, rfl⟩
      refine ⟨_, ?_, (P.coeff_flow i g m).symm⟩
      have h := A.mul_mem_weight _ _ _ _ (A.isWeightFamily.pow_mem hT m) (hχ ℓ g m hg)
      rw [show (m : ℤ) • ℓT + (ℓ + (m : ℤ) • χ) = ℓ + (m : ℤ) • (χ + ℓT) by rw [smul_add]; abel] at h
      exact h
    flow_boundary := OnDomain.of_mem fun i w hw => P.flow_boundary i w ((inDom_preimage rfl).1 hw) }

theorem preScale_X (P : A.PreScaleChart) : (A.preScale P).X = P.V.U.toScheme :=
  rfl

theorem preScale_boundary (P : A.PreScaleChart) :
    (A.preScale P).boundary = A.boundary.comap P.V.U.ι :=
  rfl

theorem preScale_chainLength (P : A.PreScaleChart) : (A.preScale P).chainLength = A.chainLength :=
  rfl

theorem preScale_radius (P : A.PreScaleChart) (i) : (A.preScale P).radius i = 1 :=
  rfl

/-- The coefficients of a pre-scaled flow: `T_i^m θ_{i,m}(f)`, carried to `K(V)`. -/
theorem coeff_preScale_flow (P : A.PreScaleChart) (i : Fin A.chainLength) (f : A.X.functionField)
    (m : ℕ) :
    PowerSeries.coeff m ((A.preScale P).flow i (P.V.fieldEquiv f)) =
      P.V.fieldEquiv (P.V.toFunctionField (P.T i) ^ m * PowerSeries.coeff m (A.flow i f)) :=
  P.coeff_flow i f m

/-- **The chain conditions for `A^T`.** The torus expansion is that of `A|V`, the law of the flow `i` is `X + Y + c T_i X Y`, and every flow is integral of level `0`. -/
theorem chainConditions_preScale (hA : A.ChainConditions) (P : A.PreScaleChart) :
    (A.preScale P).ChainConditions := by
  refine ⟨(chainConditions_restrictOpen hA P.V).exists_torusExpansion, fun i => ?_,
    fun i => ⟨0, by simp [preScale_radius], fun y hy _ _ f m => ?_⟩⟩
  · obtain ⟨c, hc, hlaw⟩ := hA.groupLaw i
    exact ⟨P.V.fieldEquiv (c * P.V.toFunctionField (P.T i)),
      fun z => P.exists_algebraMap_eq_law hc i z, P.isGroupLawCoaction_flow i hlaw⟩
  · obtain ⟨r, hr⟩ := P.exists_algebraMap_eq_coeff_flow hA i y
      ((inDom_preimage rfl).1 hy) f m
    refine ⟨r, ?_⟩
    rw [zero_mul, pow_zero, one_mul]
    exact hr

/-- **Stable ideals restrict to the pre-scaled frame.** A stable ideal `J` of `A` gives the stable ideal `J 𝒪_V` of `A^T`: the bound `|θ_{i,m}(f)|_w Λ_i^m ≤ |J|_w` and `|T_i|_w ≤ Λ_i` give `|T_i^m θ_{i,m}(f)|_w ≤ |J|_w`. -/
theorem IsStable.preScale {J : A.X.IdealSheafData} (hJ : A.IsStable J) (P : A.PreScaleChart) :
    (A.preScale P).IsStable (J.comap P.V.U.ι) := by
  refine ⟨fun z => ?_, fun z hz => ?_, OnDomain.of_mem fun i w hw f hf m hm => ?_⟩
  · have h := (P.V.graded_of_isInvariant J hJ.1 _ (P.V.ι_mem z)).map P.V.fieldEquiv.toAddEquiv
    rw [← P.V.map_ideal_comap J _ (P.V.chart_le _ (P.V.ι_mem z)) (P.V.chartRestrict z) rfl z
      (P.V.mem_chart _ _)] at h
    exact h
  · exact (mem_support_comap P.V.U.ι A.boundary z).2
      (hJ.2.1 ((mem_support_comap P.V.U.ι J z).1 hz))
  · exact P.flow_normLE J hJ.2.2 i w ((inDom_preimage rfl).1 hw) f hf m hm

end LinkFrame

end Singularity
