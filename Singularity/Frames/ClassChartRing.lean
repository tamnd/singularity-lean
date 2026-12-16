/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassResidue
import Singularity.Frames.WallCoordField

/-!
# The graded chart ring of a class blowup

This file proves (DS.4a) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue
#1432), the graded chart ring of the class blowup. The statement is in comment 7621351948.

Let `D ⊆ F[t, t⁻¹]` be graded and Noetherian, `Ch` a homogeneous chart of `D_y`, and
`B_j = D_y[e^c : c ∈ P_j]` a chart of a log blowup of `Ch`, inside the localization `L` of `D_y`
at the monomials.

**The map to `F(t)`** (`monoField`). `D_y ⊆ F(t)`, and the monomials `e^a = κ_a t^{deg a}` are
nonzero, so `D_y → F(t)` extends to `L`. It is injective, and sends `e^c` to the homogeneous
element `κ_c t^{deg c}` (`monoField_locMono`), with `κ_c = κ_{q₁} / κ_{q₂}` for `c = q₁ - q₂`.

**The ring `D'`** (`chartRing`). `D' = D[κ_c t^{deg c} : c ∈ P_j] ⊆ F[t, t⁻¹]` contains `D`, is
graded (`IsGraded.closure_union` in `WallCoordField.lean`: `D[S]` is graded for a set `S` of
homogeneous elements) and is Noetherian, since `P_j` is finitely generated and `c ↦ κ_c t^{deg c}`
is multiplicative.

**The comparison** (`chartRingMap`, `chartEquiv`). The image of `D'` in `F(t)` lies in the image
of `B_j`, which gives `θ : D' → B_j` over `D`. Every element of `B_j` times some `σ ∈ D \ y` lies in
`θ(D')`, so for a prime `𝔮` of `B_j`, `(B_j)_𝔮` is the localization of `D'` at `y' = θ⁻¹ 𝔮`. When
`𝔮` lies over the maximal ideal of `D_y`, `y'` lies over `y` and the isomorphism is over `D_y`.

**The ring form of (DS)** (`exists_homChart_chartRing`). With (DS.3d), at every such `𝔮` with `y'`
homogeneous, `D'_{y'}` has a homogeneous chart all of whose free weights lie in `H_{y'}`.

## Main results

* `Singularity.WallQuotient.HomChart.exists_chartRing`: the graded Noetherian ring `D'` with
  `(B_j)_𝔮 ≅ D'_{y'}` over `D_y`.
* `Singularity.WallQuotient.HomChart.exists_homChart_chartRing`: the ring form of (DS).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open LaurentPolynomial IsLocalRing

namespace Singularity.WallQuotient

variable {F : Type u} [Field F]

section Comap

/-- A localization `B_𝔮` is the localization of `R` at `θ⁻¹ 𝔮` when `θ : R → B` is injective and
every element of `B` times some `θ r ∉ 𝔮` lies in the image of `θ`. -/
theorem isLocalization_comap_of_exists_mul {R B S : Type*} [CommRing R] [CommRing B] [IsDomain B]
    [CommRing S] [Algebra R S] [Algebra B S] (θ : R →+* B) (hθ : Function.Injective θ)
    (𝔮 : Ideal B) [𝔮.IsPrime] [IsLocalization.AtPrime S 𝔮]
    (hS : ∀ z, algebraMap R S z = algebraMap B S (θ z))
    (h : ∀ b : B, ∃ r x, θ r ∉ 𝔮 ∧ θ r * b = θ x) :
    IsLocalization (𝔮.comap θ).primeCompl S := by
  refine ⟨fun s => ?_, fun z => ?_, fun {a b} hab => ?_⟩
  · rw [hS]
    exact IsLocalization.map_units S (⟨_, s.2⟩ : 𝔮.primeCompl)
  · obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl z
    obtain ⟨r, x, hr, hx⟩ := h b
    obtain ⟨r', x', hr', hx'⟩ := h s
    have hden : r * x' ∈ (𝔮.comap θ).primeCompl := by
      show θ (r * x') ∉ 𝔮
      rw [map_mul, ← hx']
      intro hm
      rcases Ideal.IsPrime.mem_or_mem ‹_› hm with hm | hm
      · exact hr hm
      rcases Ideal.IsPrime.mem_or_mem ‹_› hm with hm | hm
      · exact hr' hm
      · exact s.2 hm
    refine ⟨(r' * x, ⟨_, hden⟩), ?_⟩
    show _ * algebraMap R S (r * x') = algebraMap R S (r' * x)
    rw [hS, hS, map_mul θ, map_mul θ, ← hx, ← hx']
    simp only [map_mul]
    rw [← IsLocalization.mk'_spec S b s]
    ring
  · refine ⟨1, ?_⟩
    rw [hS, hS] at hab
    rw [hθ (IsLocalization.injective S 𝔮.primeCompl_le_nonZeroDivisors hab)]

end Comap

namespace HomChart

open LogChart LogBlowup

variable {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime] {π : Ideal (Localization.AtPrime y)}
  (Ch : HomChart D y π)

section MonoField

/-- The monomial `e^a` in `F(t)` is `κ_a t^{deg a}`. -/
theorem toField_mono (a : Ch.chart.monoid) :
    toField D y (Ch.chart.mono a) = algebraMap _ _ (C (Ch.coef a) * T (Ch.deg a)) := by
  rw [Ch.mono_eq, toField_frac (Ch.isFrac_coef a)]

theorem toField_mono_ne_zero (a : Ch.chart.monoid) : toField D y (Ch.chart.mono a) ≠ 0 :=
  fun h0 => nonZeroDivisors.ne_zero (Ch.chart.mono_mem a)
    (toField_injective (h0.trans (map_zero _).symm))

/-- The map `L → F(t)` from the localization of `D_y` at the monomials. -/
noncomputable def monoField : Localization Ch.chart.monoSubmonoid →+* FractionRing F[T;T⁻¹] :=
  IsLocalization.lift (M := Ch.chart.monoSubmonoid) (g := toField D y) fun m => by
    obtain ⟨_, a, rfl⟩ := m
    exact IsUnit.mk0 _ (Ch.toField_mono_ne_zero a)

theorem monoField_algebraMap (r : Localization.AtPrime y) :
    Ch.monoField (algebraMap _ _ r) = toField D y r :=
  IsLocalization.lift_eq _ r

/-- **`L → F(t)` is injective.** -/
theorem monoField_injective : Function.Injective Ch.monoField := by
  refine (IsLocalization.lift_injective_iff _).2 fun a b => ?_
  have hle : Ch.chart.monoSubmonoid ≤ nonZeroDivisors _ := by
    rintro _ ⟨a, rfl⟩
    exact Ch.chart.mono_mem a
  rw [(IsLocalization.injective (Localization Ch.chart.monoSubmonoid) hle).eq_iff,
    toField_injective.eq_iff]

/-- The coefficient `κ_c = κ_{q₁} / κ_{q₂}` of the monomial `e^c`, for `c = q₁ - q₂`. -/
noncomputable def monoCoef (c : Fin Ch.chart.rank → ℤ) : F :=
  Ch.coef (Ch.chart.exists_sub_eq c).choose /
    Ch.coef (Ch.chart.exists_sub_eq c).choose_spec.choose

/-- The homogeneous element `κ_c t^{deg c}` of `F[t, t⁻¹]`. -/
noncomputable def monoPoly (c : Fin Ch.chart.rank → ℤ) : F[T;T⁻¹] :=
  C (Ch.monoCoef c) * T (Ch.deg c)

theorem monoField_locMono_of_sub_eq {c : Fin Ch.chart.rank → ℤ} (q₁ q₂ : Ch.chart.monoid)
    (hq : (q₁ : Fin Ch.chart.rank → ℤ) - q₂ = c) :
    Ch.monoField (Ch.chart.locMono c) =
      algebraMap _ _ (C (Ch.coef q₁ / Ch.coef q₂) * T (Ch.deg c)) := by
  subst hq
  have h := congrArg Ch.monoField (Ch.chart.locMono_mul_eq q₁ q₂ rfl)
  rw [map_mul, monoField_algebraMap, monoField_algebraMap] at h
  have hne := Ch.toField_mono_ne_zero q₂
  have hκ : Ch.coef q₂ ≠ 0 := fun h0 =>
    hne (by rw [toField_mono, h0, map_zero, zero_mul, map_zero])
  refine mul_right_cancel₀ hne (h.trans ?_)
  rw [toField_mono, toField_mono, ← map_mul, C_mul_T_mul_C_mul_T, div_mul_cancel₀ _ hκ, map_sub,
    sub_add_cancel]

/-- **`e^c ↦ κ_c t^{deg c}`.** -/
theorem monoField_locMono (c : Fin Ch.chart.rank → ℤ) :
    Ch.monoField (Ch.chart.locMono c) = algebraMap _ _ (Ch.monoPoly c) :=
  Ch.monoField_locMono_of_sub_eq _ _ (Ch.chart.exists_sub_eq c).choose_spec.choose_spec

theorem monoPoly_add (c d : Fin Ch.chart.rank → ℤ) :
    Ch.monoPoly (c + d) = Ch.monoPoly c * Ch.monoPoly d := by
  refine IsFractionRing.injective F[T;T⁻¹] (FractionRing F[T;T⁻¹]) ?_
  rw [map_mul, ← monoField_locMono, ← monoField_locMono, ← monoField_locMono,
    Ch.chart.locMono_add, map_mul]

theorem monoPoly_zero : Ch.monoPoly 0 = 1 := by
  refine IsFractionRing.injective F[T;T⁻¹] (FractionRing F[T;T⁻¹]) ?_
  rw [← monoField_locMono, locMono_zero, map_one, map_one]

end MonoField

section ChartRing

variable {n : ℕ} (q : Fin n → Ch.chart.monoid) (j : Fin n)

/-- **The ring `D' = D[κ_c t^{deg c} : c ∈ P_j]`.** -/
noncomputable def chartRing : Subring F[T;T⁻¹] :=
  Subring.closure ((D : Set F[T;T⁻¹]) ∪ Ch.monoPoly '' chartMonoid Ch.chart q j)

theorem le_chartRing : D ≤ Ch.chartRing q j :=
  fun _ hx => Subring.subset_closure (Or.inl hx)

theorem monoPoly_mem {c : Fin Ch.chart.rank → ℤ} (hc : c ∈ chartMonoid Ch.chart q j) :
    Ch.monoPoly c ∈ Ch.chartRing q j :=
  Subring.subset_closure (Or.inr ⟨c, hc, rfl⟩)

/-- **`D'` is graded.** -/
theorem isGraded_chartRing (hD : IsGraded D) : IsGraded (Ch.chartRing q j) :=
  hD.closure_union (by rintro _ ⟨c, _, rfl⟩; exact ⟨_, _, rfl⟩)

/-- **`D'` is Noetherian**: it is generated over `D` by `κ_c t^{deg c}` for `c` in a finite
generating set of `P_j`. -/
instance isNoetherianRing_chartRing [IsNoetherianRing D] : IsNoetherianRing (Ch.chartRing q j) := by
  classical
  obtain ⟨t, ht⟩ := (isToricMonoid_chartMonoid Ch.chart q j).fg.exists_minimal_closure_eq
  replace ht := ht.1
  set A := Algebra.adjoin D (Ch.monoPoly '' (t : Set (Fin Ch.chart.rank → ℤ)))
  have hrange : Set.range (algebraMap D F[T;T⁻¹]) = D := by
    ext x
    exact ⟨fun ⟨d, hd⟩ => hd ▸ d.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have heq : Ch.chartRing q j = A.toSubring := by
    rw [Algebra.adjoin_eq_ring_closure, hrange]
    refine le_antisymm (Subring.closure_le.2 ?_) (Subring.closure_mono
      (Set.union_subset_union_right _ (Set.image_mono fun c hc => by
        rw [← ht]
        exact AddSubmonoid.subset_closure hc)))
    rintro _ (hx | ⟨c, hc, rfl⟩)
    · exact Subring.subset_closure (Or.inl hx)
    · rw [← ht] at hc
      induction hc using AddSubmonoid.closure_induction with
      | mem c hc => exact Subring.subset_closure (Or.inr ⟨c, hc, rfl⟩)
      | zero => rw [monoPoly_zero]; exact one_mem _
      | add c d _ _ hc hd => rw [monoPoly_add]; exact mul_mem hc hd
  have : Algebra.FiniteType D A := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨t.image Ch.monoPoly, by rw [Finset.coe_image]⟩
  rw [heq]
  exact Algebra.FiniteType.isNoetherianRing D A

/-- The map `B_j → F(t)`. -/
noncomputable def chartField : chartAlg Ch.chart q j →+* FractionRing F[T;T⁻¹] :=
  Ch.monoField.comp (chartAlg Ch.chart q j).val.toRingHom

theorem chartField_injective : Function.Injective (Ch.chartField q j) :=
  fun _ _ h => Subtype.ext (Ch.monoField_injective h)

theorem chartField_algebraMap (r : Localization.AtPrime y) :
    Ch.chartField q j (algebraMap _ _ r) = toField D y r :=
  Ch.monoField_algebraMap r

/-- The image of `D'` in `F(t)` lies in the image of `B_j`. -/
theorem algebraMap_mem_range_chartField {x : F[T;T⁻¹]} (hx : x ∈ Ch.chartRing q j) :
    algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) x ∈ (Ch.chartField q j).range := by
  refine (Subring.closure_le (t := (Ch.chartField q j).range.comap (algebraMap _ _))).2 ?_ hx
  rintro _ (hx | ⟨c, hc, rfl⟩)
  · refine Subring.mem_comap.2 (RingHom.mem_range.2
      ⟨algebraMap (Localization.AtPrime y) _ (algebraMap D _ ⟨_, hx⟩), ?_⟩)
    rw [chartField_algebraMap, toField_algebraMap]
  · exact Subring.mem_comap.2 (RingHom.mem_range.2
      ⟨⟨_, locMono_mem_monoAlg hc⟩, Ch.monoField_locMono c⟩)

/-- The isomorphism of `B_j` with its image in `F(t)`. -/
noncomputable def chartFieldEquiv : chartAlg Ch.chart q j ≃+* (Ch.chartField q j).range :=
  RingEquiv.ofBijective (Ch.chartField q j).rangeRestrict
    ⟨fun _ _ h => Ch.chartField_injective q j (congrArg Subtype.val h),
      (Ch.chartField q j).rangeRestrict_surjective⟩

/-- **The map `θ : D' → B_j`.** -/
noncomputable def chartRingMap : Ch.chartRing q j →+* chartAlg Ch.chart q j :=
  (Ch.chartFieldEquiv q j).symm.toRingHom.comp
    (((algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹])).comp (Ch.chartRing q j).subtype).codRestrict
      _ fun x => Ch.algebraMap_mem_range_chartField q j x.2)

theorem chartField_chartRingMap (x : Ch.chartRing q j) :
    Ch.chartField q j (Ch.chartRingMap q j x) = algebraMap _ _ (x : F[T;T⁻¹]) :=
  congrArg Subtype.val ((Ch.chartFieldEquiv q j).apply_symm_apply _)

theorem chartRingMap_injective : Function.Injective (Ch.chartRingMap q j) := fun a b h => by
  have := congrArg (Ch.chartField q j) h
  rw [chartField_chartRingMap, chartField_chartRingMap] at this
  exact Subtype.ext (IsFractionRing.injective F[T;T⁻¹] _ this)

theorem chartRingMap_inclusion (d : D) :
    Ch.chartRingMap q j (Subring.inclusion (Ch.le_chartRing q j) d) =
      algebraMap (Localization.AtPrime y) _ (algebraMap D _ d) := by
  refine Ch.chartField_injective q j ?_
  rw [chartField_chartRingMap, chartField_algebraMap, toField_algebraMap]
  rfl

theorem chartRingMap_monoPoly {c : Fin Ch.chart.rank → ℤ} (hc : c ∈ chartMonoid Ch.chart q j) :
    Ch.chartRingMap q j ⟨_, Ch.monoPoly_mem q j hc⟩ = ⟨_, locMono_mem_monoAlg hc⟩ := by
  refine Ch.chartField_injective q j ?_
  rw [chartField_chartRingMap]
  exact (Ch.monoField_locMono c).symm

/-- **Clearing denominators**: every element of `B_j` times some `σ ∈ D \ y` lies in `θ(D')`. -/
theorem exists_mul_mem_range (b : chartAlg Ch.chart q j) : ∃ σ ∈ y.primeCompl,
    algebraMap (Localization.AtPrime y) _ (algebraMap D _ σ) * b ∈ (Ch.chartRingMap q j).range := by
  refine exists_mul_mem_of_eq_adjoin (B := chartAlg Ch.chart q j)
    (S := Ch.chart.locMono '' chartMonoid Ch.chart q j) rfl (fun z => z) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun d => algebraMap (Localization.AtPrime y) (chartAlg Ch.chart q j)
      (algebraMap D _ d)) (fun _ _ => by rw [map_mul, map_mul])
    (fun d => RingHom.mem_range.2 ⟨_, Ch.chartRingMap_inclusion q j d⟩) (fun r => ?_) ?_ b
  · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl r
    refine ⟨s, s.2, RingHom.mem_range.2 ⟨Subring.inclusion (Ch.le_chartRing q j) a, ?_⟩⟩
    rw [Ch.chartRingMap_inclusion, ← map_mul, mul_comm, IsLocalization.mk'_spec]
  · rintro _ hx ⟨c, hc, rfl⟩
    refine ⟨1, y.primeCompl.one_mem, RingHom.mem_range.2 ⟨⟨_, Ch.monoPoly_mem q j hc⟩, ?_⟩⟩
    rw [map_one, map_one, one_mul, Ch.chartRingMap_monoPoly q j hc]

variable (𝔮 : Ideal (chartAlg Ch.chart q j)) [𝔮.IsPrime]

/-- **The prime `y' = θ⁻¹ 𝔮` of `D'`.** -/
noncomputable def chartPrime : Ideal (Ch.chartRing q j) :=
  𝔮.comap (Ch.chartRingMap q j)

instance isPrime_chartPrime : (Ch.chartPrime q j 𝔮).IsPrime :=
  Ideal.comap_isPrime _ _

omit [𝔮.IsPrime] in
/-- `y'` lies over `y` when `𝔮` lies over the maximal ideal of `D_y`. -/
theorem comap_chartPrime
    (h𝔮 : 𝔮.comap (algebraMap (Localization.AtPrime y) _) = maximalIdeal _) :
    (Ch.chartPrime q j 𝔮).comap (Subring.inclusion (Ch.le_chartRing q j)) = y := by
  ext d
  rw [Ideal.mem_comap, chartPrime, Ideal.mem_comap, Ch.chartRingMap_inclusion,
    ← Ideal.mem_comap (f := algebraMap _ (chartAlg Ch.chart q j)), h𝔮,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y) y]

/-- **`(B_j)_𝔮` is the localization of `D'` at `y'`**, for `D'` acting along `θ`. -/
theorem isLocalization_chartPrime [Algebra (Ch.chartRing q j) (Localization.AtPrime 𝔮)]
    (hS : ∀ z, algebraMap (Ch.chartRing q j) (Localization.AtPrime 𝔮) z =
      algebraMap _ _ (Ch.chartRingMap q j z)) :
    IsLocalization (Ch.chartPrime q j 𝔮).primeCompl (Localization.AtPrime 𝔮) := by
  have : IsDomain (chartAlg Ch.chart q j) :=
    Function.Injective.isDomain _ (Ch.chartField_injective q j)
  refine isLocalization_comap_of_exists_mul _ (Ch.chartRingMap_injective q j) 𝔮 hS fun b => ?_
  have hb := Ch.exists_mul_mem_range q j b
  obtain ⟨σ, hσ, x, hx⟩ := hb
  refine ⟨Subring.inclusion (Ch.le_chartRing q j) σ, x, ?_, ?_⟩
  · rw [Ch.chartRingMap_inclusion]
    intro hm
    have hu := (IsLocalization.map_units (Localization.AtPrime y) (⟨σ, hσ⟩ : y.primeCompl)).map
      (algebraMap (Localization.AtPrime y) (chartAlg Ch.chart q j))
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ hm hu)
  · rw [Ch.chartRingMap_inclusion, hx]

/-- **`(B_j)_𝔮 ≅ D'_{y'}`.** -/
noncomputable def chartEquiv :
    Localization.AtPrime 𝔮 ≃+* Localization.AtPrime (Ch.chartPrime q j 𝔮) :=
  let _ := ((algebraMap _ (Localization.AtPrime 𝔮)).comp (Ch.chartRingMap q j)).toAlgebra
  have := Ch.isLocalization_chartPrime q j 𝔮 fun _ => rfl
  (IsLocalization.algEquiv (Ch.chartPrime q j 𝔮).primeCompl (Localization.AtPrime 𝔮)
    (Localization.AtPrime (Ch.chartPrime q j 𝔮))).toRingEquiv

theorem chartEquiv_algebraMap_chartRingMap (z : Ch.chartRing q j) :
    Ch.chartEquiv q j 𝔮 (algebraMap _ _ (Ch.chartRingMap q j z)) = algebraMap _ _ z :=
  let _ := ((algebraMap _ (Localization.AtPrime 𝔮)).comp (Ch.chartRingMap q j)).toAlgebra
  have := Ch.isLocalization_chartPrime q j 𝔮 fun _ => rfl
  (IsLocalization.algEquiv (Ch.chartPrime q j 𝔮).primeCompl (Localization.AtPrime 𝔮)
    (Localization.AtPrime (Ch.chartPrime q j 𝔮))).commutes z

/-- **The isomorphism is over `D_y`.** -/
theorem chartEquiv_algebraMap
    (h𝔮 : 𝔮.comap (algebraMap (Localization.AtPrime y) _) = maximalIdeal _)
    (x : Localization.AtPrime y) :
    Ch.chartEquiv q j 𝔮 (algebraMap _ _ x) =
      localMap (Ch.le_chartRing q j) (Ch.comap_chartPrime q j 𝔮 h𝔮) x := by
  have h := IsLocalization.ringHom_ext y.primeCompl
    (j := (Ch.chartEquiv q j 𝔮).toRingHom.comp
      (algebraMap (Localization.AtPrime y) (Localization.AtPrime 𝔮)))
    (k := localMap (Ch.le_chartRing q j) (Ch.comap_chartPrime q j 𝔮 h𝔮)) (RingHom.ext fun d => ?_)
  · exact RingHom.congr_fun h x
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, IsScalarTower.algebraMap_apply (Localization.AtPrime y)
        (chartAlg Ch.chart q j) (Localization.AtPrime 𝔮), ← Ch.chartRingMap_inclusion q j d,
      chartEquiv_algebraMap_chartRingMap, RingHom.comp_apply, localMap,
      Localization.localRingHom_to_map]

/-- **(DS.4a), the graded chart ring.** For `D` graded and Noetherian with a homogeneous chart
`Ch` at `y` and a chart `B_j` of a log blowup of `Ch`, there is a graded Noetherian ring
`D ⊆ D' ⊆ F[t, t⁻¹]` such that for every prime `𝔮` of `B_j` over the maximal ideal of `D_y`,
`(B_j)_𝔮 ≅ D'_{y'}` over `D_y` for a prime `y'` of `D'` over `y`. -/
theorem exists_chartRing [IsNoetherianRing D] (hD : IsGraded D) :
    ∃ (D' : Subring F[T;T⁻¹]) (h : D ≤ D'), IsGraded D' ∧ IsNoetherianRing D' ∧
      ∀ (𝔮 : Ideal (chartAlg Ch.chart q j)) [𝔮.IsPrime],
        𝔮.comap (algebraMap (Localization.AtPrime y) _) = maximalIdeal _ →
        ∃ (y' : Ideal D') (_ : y'.IsPrime) (hy : y'.comap (Subring.inclusion h) = y)
          (ε : Localization.AtPrime 𝔮 ≃+* Localization.AtPrime y'),
          ∀ x, ε (algebraMap _ _ x) = localMap h hy x :=
  ⟨_, Ch.le_chartRing q j, Ch.isGraded_chartRing q j hD, inferInstance, fun 𝔮 _ h𝔮 =>
    ⟨_, inferInstance, Ch.comap_chartPrime q j 𝔮 h𝔮, Ch.chartEquiv q j 𝔮,
      Ch.chartEquiv_algebraMap q j 𝔮 h𝔮⟩⟩

end ChartRing

section DS

variable [IsNoetherianRing D] {n : ℕ} (𝕜 : Type*) [Field 𝕜]
  [Algebra 𝕜 (Localization.AtPrime y)] [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]

open Classical Toric in
/-- **The ring form of (DS).** For the class product generators `q` of the boundary chart, at every
prime `𝔮` of `B_j` over the maximal ideal with `y'` homogeneous, `D'_{y'}` has a homogeneous chart
for `P''` (any ideal with the radical of `π D'_{y'}`) all of whose free weights lie in `H_{y'}`. -/
theorem exists_homChart_chartRing (hD : IsGraded D) (q : Fin n → Ch.boundary.chart.monoid)
    (j : Fin n) (𝔮 : Ideal (chartAlg Ch.boundary.chart q j)) [𝔮.IsPrime]
    (h𝔮 : 𝔮.comap (algebraMap (Localization.AtPrime y) _) = maximalIdeal _)
    (hhom : IsHomogeneousPrime _ (Ch.boundary.chartPrime q j 𝔮))
    [Algebra 𝕜 (Localization.AtPrime (Ch.boundary.chartPrime q j 𝔮))] {e : ℕ} [NeZero e]
    (he : (e : ℤ) ∈ unitDegrees D y) {t : Fin Ch.chart.rank → ℤ} (ht : t ∈ Ch.chart.monoid)
    (hχt : (Ch.deg t : ZMod e) = 1) (G : ZMod e → Finset (Fin Ch.boundary.chart.rank → ℤ))
    (hG : IsClassGenerators (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim))
      (Ch.boundary.classMap e) G)
    (hq : Set.range (fun i => (q i : Fin Ch.boundary.chart.rank → ℤ)) =
      {m | ∃ g : ZMod e → Fin Ch.boundary.chart.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
        m = ∑ c ∈ Finset.univ.erase 0, g c})
    (P'' : Ideal (Localization.AtPrime (Ch.boundary.chartPrime q j 𝔮)))
    (hP'' : P''.radical = (π.map (localMap (Ch.boundary.le_chartRing q j)
      (Ch.boundary.comap_chartPrime q j 𝔮 h𝔮))).radical) :
    ∃ Ch' : HomChart (Ch.boundary.chartRing q j) (Ch.boundary.chartPrime q j 𝔮) P'',
      ∀ k, Ch'.dz k ∈ unitDegrees _ (Ch.boundary.chartPrime q j 𝔮) :=
  Ch.exists_homChart_blowupChart 𝕜 hD (Ch.boundary.isGraded_chartRing q j hD) hhom q j 𝔮
    (Ch.boundary.chartEquiv q j 𝔮) (Ch.boundary.chartEquiv_algebraMap q j 𝔮 h𝔮) he ht hχt G hG hq
    P'' hP''

end DS

end HomChart

end Singularity.WallQuotient
