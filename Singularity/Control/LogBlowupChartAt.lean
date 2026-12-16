/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.MonoidAlgebraFlat
import Singularity.Control.LogBlowupChartRegular
import Singularity.Control.RefinementMap
import Singularity.Control.ToricMonoidNormal

/-!
# The log chart of a local ring of the log blowup

Let `R` be a Noetherian local domain that contains a field `𝕜` with at most one ring map to any ring (for example `𝔽_p` or `ℚ`), let `C` be a log chart of `R`, with a toric monoid `Q ⊆ ℤ^r` and monomials `e^a`, let `B_j = R[e^c : c ∈ P_j]` be a chart of the normalized log blowup of `R` (`LogBlowup.chartAlg`), and let `𝔮` be a prime of `B_j` over the maximal ideal of `R`. With the face `F` of `P_j`, the lattice `L = F - F`, the splitting `ℤ^r = L ⊕ ℤ^d`, the ring `B' = R[e^c : c ∈ P_j + L]` and the toric monoid `Q' ⊆ ℤ^d` of `Singularity.Control.LogBlowupChartFace`, this file builds the log chart of `(B_j)_𝔮` with monoid `Q'` and monomials `e^a = e^{s(a)}`, and shows that `R → (B_j)_𝔮` is a log refinement map. This is Proposition 9.1.2(c) of Volume 10 of the handbook (Kato [Kat94, (10.3)], Nizioł [Niz06, 4.3]) at the level of rings.

* The dimension count `dim (B_j)_𝔮 = dim (B_j)_𝔮 / I_{Q'} + d`. The map `ψ : 𝕜[Q'] → (B_j)_𝔮`, `t^a ↦ e^a`, is flat: it is `𝕜[Q'] → 𝕜[Q' × L] ≅ 𝕜[P_j + L] → B' → (B_j)_𝔮` (`LogBlowup.flat_chartAtMonoMap`). The preimage `𝔪` of the maximal ideal is the maximal ideal of the monomials `t^a`, `a ≠ 0`, so it has height `d` by the dimension formula for the affine domain `𝕜[Q']`, and it generates `I_{Q'}`. Going down along the flat map `ψ` gives `ht 𝔪_{(B_j)_𝔮} = ht 𝔪 + dim (B_j)_𝔮 / I_{Q'}` (`LogBlowup.ringKrullDim_eq_chartAt`).
* The quotient `(B_j)_𝔮 / I_{Q'}` is regular (`LogBlowup.isRegularLocalRing_quotient_chartAtBoundaryIdeal`), so lifts of a regular system of parameters complete the chart.

## Main definitions

* `LogBlowup.chartAtMonoMap C q j 𝔮 𝕜`: the map `𝕜[Q'] → (B_j)_𝔮`, `t^a ↦ e^a`.
* `LogBlowup.chartAt C q j 𝔮 𝕜 h𝔮 P' hP'`: the log chart of `(B_j)_𝔮` for an ideal `P'` with `√P' = √(P (B_j)_𝔮)`.

## Main results

* `LogBlowup.ringKrullDim_eq_chartAt`: `dim (B_j)_𝔮 = dim (B_j)_𝔮 / I_{Q'} + d`.
* `LogBlowup.isLogRefinementMap_chartAt`: `R → (B_j)_𝔮` is a log refinement map for `C` and the chart of `(B_j)_𝔮`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace IsToricMonoid

variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

/-- **The formula D2 for a toric monoid algebra.** For a toric monoid `Q ⊆ ℤ^r`, a field `k` and a prime `𝔭` of `k[Q]`, `ht 𝔭 + dim k[Q]/𝔭 = r`. -/
theorem height_add_ringKrullDim_quotient (k : Type*) [Field k] (hQ : IsToricMonoid Q)
    (𝔭 : Ideal (AddMonoidAlgebra k Q)) [𝔭.IsPrime] :
    (𝔭.height : WithBot ℕ∞) + ringKrullDim (AddMonoidAlgebra k Q ⧸ 𝔭) = r := by
  obtain ⟨t, ht, rfl⟩ := hQ.exists_isToricCone
  have : AddMonoid.FG (Toric.monoid (Toric.cone t)) := Toric.fg_monoid t
  rw [← Toric.ringKrullDim_toricRing k ht]
  exact Algebra.hasHeightDimFormula_of_finiteType k (Toric.toricRing k (Toric.cone t)) 𝔭
    inferInstance

/-- A maximal ideal of `k[Q]` has height `r`, for a toric monoid `Q ⊆ ℤ^r` and a field `k`. -/
theorem height_eq_of_isMaximal (k : Type*) [Field k] (hQ : IsToricMonoid Q)
    (𝔪 : Ideal (AddMonoidAlgebra k Q)) [𝔪.IsMaximal] : 𝔪.height = r := by
  have h := hQ.height_add_ringKrullDim_quotient k 𝔪
  rw [ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪).1 inferInstance), add_zero] at h
  exact_mod_cast h

end IsToricMonoid

namespace LogBlowup

open LogChart IsLocalRing AddMonoidAlgebra

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P) {n : ℕ}
  (q : Fin n → C.monoid) (j : Fin n) (𝔮 : Ideal (chartAlg C q j)) [𝔮.IsPrime]

/-! ### The map `𝕜[Q'] → (B_j)_𝔮` -/

/-- The isomorphism `Q' × L ≅ P_j + L`, `(a, l) ↦ s(a) + l`. -/
noncomputable def faceLocMonoidEquiv :
    (chartAtMonoid C q j 𝔮 × faceLattice C q j 𝔮) ≃+ faceLocMonoid C q j 𝔮 where
  toFun x := ⟨chartAtSect C q j 𝔮 x.1 + x.2,
    add_mem (sect_mem x.1) (mem_faceLocMonoid_of_mem_faceLattice x.2.2)⟩
  invFun c := (⟨chartAtProj C q j 𝔮 c, proj_mem_chartAtMonoid_of_mem c.2⟩,
    ⟨c - chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 c), by
      rw [← neg_sub]
      exact neg_mem (sect_proj_sub_mem C q j 𝔮 c)⟩)
  left_inv x := by
    obtain ⟨⟨a, ha⟩, ⟨l, hl⟩⟩ := x
    have h1 : chartAtProj C q j 𝔮 (chartAtSect C q j 𝔮 a + l) = a := by
      rw [map_add, chartAtProj_sect, (chartAtProj_eq_zero_iff C q j 𝔮 l).2 hl, add_zero]
    refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
    change chartAtSect C q j 𝔮 a + l -
      chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 (chartAtSect C q j 𝔮 a + l)) = l
    rw [h1, add_sub_cancel_left]
  right_inv c := Subtype.ext (add_sub_cancel _ _)
  map_add' x y := Subtype.ext (by
    change chartAtSect C q j 𝔮 ((x.1 : Fin (chartAtRank C q j 𝔮) → ℤ) + y.1) +
        ((x.2 : Fin C.rank → ℤ) + y.2) =
      chartAtSect C q j 𝔮 x.1 + x.2 + (chartAtSect C q j 𝔮 y.1 + y.2)
    rw [map_add]
    abel)

section BaseRing

variable (𝕜 : Type*) [CommRing 𝕜] [Algebra 𝕜 R]

/-- The map `ψ : 𝕜[Q'] → (B_j)_𝔮`, `t^a ↦ e^a`: the composite `𝕜[Q'] → 𝕜[Q' × L] ≅ 𝕜[P_j + L] → B' → (B_j)_𝔮`. -/
noncomputable def chartAtMonoMap :
    AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮) →+* Localization.AtPrime 𝔮 :=
  (algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮)).comp
    ((C.monoAlgMap 𝕜 (faceLocMonoid C q j 𝔮)).comp
      ((mapDomainRingEquiv 𝕜 (faceLocMonoidEquiv C q j 𝔮)).toRingHom.comp
        (Algebra.prodInclAlgHom 𝕜 𝕜 (chartAtMonoid C q j 𝔮)
          (faceLattice C q j 𝔮)).toRingHom))

theorem chartAtMonoMap_single (a : chartAtMonoid C q j 𝔮) :
    chartAtMonoMap C q j 𝔮 𝕜 (single a 1) = chartAtMono C q j 𝔮 a := by
  have h1 : Algebra.prodInclAlgHom 𝕜 𝕜 (chartAtMonoid C q j 𝔮)
      (faceLattice C q j 𝔮) (single a 1) = single (a, 0) 1 := by
    rw [Algebra.prodInclAlgHom_single, map_one]
  have h2 : mapDomainRingEquiv 𝕜 (faceLocMonoidEquiv C q j 𝔮) (single (a, 0) (1 : 𝕜)) =
      single ⟨chartAtSect C q j 𝔮 a, sect_mem a⟩ 1 := by
    rw [mapDomainRingEquiv_single]
    congr 1
    exact Subtype.ext (add_zero _)
  have h3 : C.monoAlgMap 𝕜 (faceLocMonoid C q j 𝔮) (single ⟨chartAtSect C q j 𝔮 a, sect_mem a⟩ 1) =
      faceLocMono (sect_mem a) := by
    apply Subtype.ext
    rw [coe_monoAlgMap, mapDomain_single, laurentMap_single, map_one, map_one, one_mul]
    rfl
  change algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮) (C.monoAlgMap 𝕜 _
    (mapDomainRingEquiv 𝕜 (faceLocMonoidEquiv C q j 𝔮) (Algebra.prodInclAlgHom 𝕜
      𝕜 (chartAtMonoid C q j 𝔮) (faceLattice C q j 𝔮) (single a 1)))) = _
  rw [h1, h2, h3]
  rfl

/-! ### The dimension count -/

/-- `I_{Q'}` lies in the maximal ideal of `(B_j)_𝔮`. -/
theorem chartAtBoundaryIdeal_le_maximalIdeal :
    chartAtBoundaryIdeal C q j 𝔮 ≤ maximalIdeal (Localization.AtPrime 𝔮) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  exact (mem_maximalIdeal _).2 (not_isUnit_chartAtMono C q j 𝔮 a a.2)

/-- `ψ(x)` is `ψ` of the constant coefficient of `x` modulo `I_{Q'}`. -/
theorem chartAtMonoMap_sub_mem (x : AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮)) :
    chartAtMonoMap C q j 𝔮 𝕜 x - chartAtMonoMap C q j 𝔮 𝕜 (single 0 (x.coeff 0)) ∈
      chartAtBoundaryIdeal C q j 𝔮 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [coeff_zero, Finsupp.zero_apply, single_zero, map_zero, sub_zero]; exact zero_mem _
  | add x y hx hy =>
    rw [coeff_add, Finsupp.add_apply, single_add, map_add, map_add, ← sub_add_sub_comm]
    exact add_mem hx hy
  | single a r =>
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with ha
    · rw [ha, sub_self]
      exact zero_mem _
    · rw [single_zero, map_zero, sub_zero,
        show single a r = single 0 r * single a (1 : 𝕜) by
          rw [single_mul_single, zero_add, mul_one],
        map_mul, chartAtMonoMap_single]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩)

/-- The preimage under `ψ` of the maximal ideal of `(B_j)_𝔮`. -/
noncomputable def chartAtMonoIdeal : Ideal (AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮)) :=
  (maximalIdeal (Localization.AtPrime 𝔮)).comap (chartAtMonoMap C q j 𝔮 𝕜)

end BaseRing

variable (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]

omit [Algebra 𝕜 R] in
theorem isUnit_single_zero {c : 𝕜} (hc : c ≠ 0) :
    IsUnit (single 0 c : AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮)) :=
  isUnit_iff_exists_inv.2 ⟨single 0 c⁻¹, by
    rw [single_mul_single, add_zero, mul_inv_cancel₀ hc]
    exact one_def.symm⟩

/-- `x ∈ 𝔪` if and only if its constant coefficient vanishes, and then `ψ(x) ∈ I_{Q'}`. -/
theorem coeff_zero_eq_zero_of_mem_chartAtMonoIdeal
    {x : AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮)} (hx : x ∈ chartAtMonoIdeal C q j 𝔮 𝕜) :
    x.coeff 0 = 0 := by
  by_contra hc
  have hx' : chartAtMonoMap C q j 𝔮 𝕜 x ∈ maximalIdeal (Localization.AtPrime 𝔮) := hx
  have h := Ideal.sub_mem _ hx'
    (chartAtBoundaryIdeal_le_maximalIdeal C q j 𝔮 (chartAtMonoMap_sub_mem C q j 𝔮 𝕜 x))
  rw [sub_sub_cancel] at h
  exact (mem_maximalIdeal _).1 h ((isUnit_single_zero C q j 𝔮 𝕜 hc).map _)

/-- **`𝔪` is a maximal ideal of `𝕜[Q']`.** -/
theorem isMaximal_chartAtMonoIdeal : (chartAtMonoIdeal C q j 𝔮 𝕜).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · rw [chartAtMonoIdeal, Ideal.mem_comap, map_one] at h
    exact (mem_maximalIdeal _).1 h isUnit_one
  · have hc : x.coeff 0 ≠ 0 := fun h0 => hx (by
      have h := chartAtMonoMap_sub_mem C q j 𝔮 𝕜 x
      rw [h0, single_zero, map_zero, sub_zero] at h
      exact chartAtBoundaryIdeal_le_maximalIdeal C q j 𝔮 h)
    have h1 : x - single 0 (x.coeff 0) ∈ J := hle (by
      rw [chartAtMonoIdeal, Ideal.mem_comap, map_sub]
      exact chartAtBoundaryIdeal_le_maximalIdeal C q j 𝔮 (chartAtMonoMap_sub_mem C q j 𝔮 𝕜 x))
    have h2 := J.sub_mem hxJ h1
    rw [sub_sub_cancel] at h2
    exact (Ideal.eq_top_iff_one J).1 (Ideal.eq_top_of_isUnit_mem J h2
      (isUnit_single_zero C q j 𝔮 𝕜 hc))

/-- **`𝔪` generates `I_{Q'}`.** -/
theorem map_chartAtMonoIdeal :
    (chartAtMonoIdeal C q j 𝔮 𝕜).map (chartAtMonoMap C q j 𝔮 𝕜) = chartAtBoundaryIdeal C q j 𝔮 := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (Ideal.span_le.2 ?_)
  · have h := chartAtMonoMap_sub_mem C q j 𝔮 𝕜 x
    rw [coeff_zero_eq_zero_of_mem_chartAtMonoIdeal C q j 𝔮 𝕜 hx, single_zero, map_zero,
      sub_zero] at h
    exact h
  · rintro _ ⟨a, rfl⟩
    change chartAtMono C q j 𝔮 a.1 ∈ _
    rw [← chartAtMonoMap_single C q j 𝔮 𝕜]
    refine Ideal.mem_map_of_mem _ ?_
    rw [chartAtMonoIdeal, Ideal.mem_comap, chartAtMonoMap_single, mem_maximalIdeal]
    exact not_isUnit_chartAtMono C q j 𝔮 a a.2

variable [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R]

/-- **`ψ : 𝕜[Q'] → (B_j)_𝔮` is flat**: `𝕜[Q' × L]` is flat over `𝕜[Q']`, `B'` is flat over `𝕜[P_j + L]` and `(B_j)_𝔮` is a localization of `B'`. -/
theorem flat_chartAtMonoMap : (chartAtMonoMap C q j 𝔮 𝕜).Flat :=
  RingHom.Flat.comp (RingHom.Flat.comp (RingHom.Flat.comp
    (Algebra.flat_prodInclAlgHom 𝕜 𝕜 _ _)
    (RingHom.Flat.of_bijective (mapDomainRingEquiv 𝕜 (faceLocMonoidEquiv C q j 𝔮)).bijective))
    (C.flat_monoAlgMap 𝕜 (monoid_le_faceLocMonoid C q j 𝔮)))
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Localization.AtPrime 𝔮) (faceLocPrime C q j 𝔮).primeCompl))

include 𝕜 in
/-- **The dimension count** `dim (B_j)_𝔮 = c + d`, for `c = dim (B_j)_𝔮 / I_{Q'}`. The map `ψ : 𝕜[Q'] → (B_j)_𝔮` is flat, so it has going down; the maximal ideal lies over `𝔪`, which has height `d` and generates `I_{Q'}`. -/
theorem ringKrullDim_eq_chartAt (c : ℕ)
    (hc : ringKrullDim (Localization.AtPrime 𝔮 ⧸ chartAtBoundaryIdeal C q j 𝔮) = c) :
    ((c + chartAtRank C q j 𝔮 : ℕ) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime 𝔮) := by
  let _ : Algebra (AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮)) (Localization.AtPrime 𝔮) :=
    (chartAtMonoMap C q j 𝔮 𝕜).toAlgebra
  have : Module.Flat (AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮))
      (Localization.AtPrime 𝔮) :=
    RingHom.flat_algebraMap_iff.mp (flat_chartAtMonoMap C q j 𝔮 𝕜)
  have : AddMonoid.FG (chartAtMonoid C q j 𝔮) :=
    (AddMonoid.fg_iff_addSubmonoid_fg _).2 (isToricMonoid_chartAtMonoid C q j 𝔮).fg
  have : IsNoetherianRing (AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮)) :=
    Algebra.FiniteType.isNoetherianRing 𝕜 _
  have := isMaximal_chartAtMonoIdeal C q j 𝔮 𝕜
  have : (maximalIdeal (Localization.AtPrime 𝔮)).LiesOver (chartAtMonoIdeal C q j 𝔮 𝕜) := ⟨rfl⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (chartAtMonoIdeal C q j 𝔮 𝕜)
    (maximalIdeal (Localization.AtPrime 𝔮))
  have hmap : (chartAtMonoIdeal C q j 𝔮 𝕜).map (algebraMap
      (AddMonoidAlgebra 𝕜 (chartAtMonoid C q j 𝔮)) (Localization.AtPrime 𝔮)) =
      chartAtBoundaryIdeal C q j 𝔮 :=
    map_chartAtMonoIdeal C q j 𝔮 𝕜
  rw [hmap] at h
  have hle := chartAtBoundaryIdeal_le_maximalIdeal C q j 𝔮
  have : Nontrivial (Localization.AtPrime 𝔮 ⧸ chartAtBoundaryIdeal C q j 𝔮) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal (Localization.AtPrime 𝔮)).ne_top hle)
  have : IsLocalRing (Localization.AtPrime 𝔮 ⧸ chartAtBoundaryIdeal C q j 𝔮) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hmax : ((maximalIdeal (Localization.AtPrime 𝔮)).map
      (Ideal.Quotient.mk (chartAtBoundaryIdeal C q j 𝔮))).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]
      exact hle)
  have e2 := (IsLocalRing.isMaximal_iff
    (R := Localization.AtPrime 𝔮 ⧸ chartAtBoundaryIdeal C q j 𝔮)).1 hmax
  rw [e2] at h
  have hq : Ideal.height (R := Localization.AtPrime 𝔮 ⧸ chartAtBoundaryIdeal C q j 𝔮)
      (maximalIdeal _) = c := by
    have h' := IsLocalRing.maximalIdeal_height_eq_ringKrullDim
      (R := Localization.AtPrime 𝔮 ⧸ chartAtBoundaryIdeal C q j 𝔮)
    rw [hc] at h'
    exact_mod_cast h'
  have hm := (isToricMonoid_chartAtMonoid C q j 𝔮).height_eq_of_isMaximal 𝕜
    (chartAtMonoIdeal C q j 𝔮 𝕜)
  have e : (maximalIdeal (Localization.AtPrime 𝔮)).height =
      ((c + chartAtRank C q j 𝔮 : ℕ) : ℕ∞) := by
    rw [h, hm, hq]
    push_cast
    ring
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, e]
  rfl

/-! ### The chart -/

include 𝕜 in
/-- Lifts of a regular system of parameters of `(B_j)_𝔮 / I_{Q'}`. -/
theorem exists_chartAtParam (h𝔮 : 𝔮.comap (algebraMap R (chartAlg C q j)) = maximalIdeal R) :
    ∃ (c : ℕ) (y : Fin c → Localization.AtPrime 𝔮),
      maximalIdeal (Localization.AtPrime 𝔮) =
        chartAtBoundaryIdeal C q j 𝔮 ⊔ Ideal.span (Set.range y) ∧
      ringKrullDim (Localization.AtPrime 𝔮 ⧸ chartAtBoundaryIdeal C q j 𝔮) = c := by
  have := isRegularLocalRing_quotient_chartAtBoundaryIdeal C q j 𝔮 𝕜 h𝔮
  exact exists_param_of_isRegularLocalRing_quotient _

variable [IsDomain R]

include 𝕜 in
/-- **The log chart of `(B_j)_𝔮`** (Proposition 9.1.2(c)). Let `R` be a Noetherian local domain that contains a field `𝕜` with at most one ring map to any ring (for example `𝔽_p` or `ℚ`), with a log chart `C` for `P`, and let `𝔮` be a prime of the chart `B_j` of the normalized log blowup over the maximal ideal of `R`. For an ideal `P'` of `(B_j)_𝔮` with `√P' = √(P (B_j)_𝔮)`, the toric monoid `Q' ⊆ ℤ^d` with monomials `e^a = e^{s(a)}` is a log chart of `(B_j)_𝔮` for `P'`. -/
noncomputable def chartAt (h𝔮 : 𝔮.comap (algebraMap R (chartAlg C q j)) = maximalIdeal R)
    (P' : Ideal (Localization.AtPrime 𝔮))
    (hP' : P'.radical = (P.map (algebraMap R (Localization.AtPrime 𝔮))).radical) :
    LogChart (Localization.AtPrime 𝔮) P' where
  rank := chartAtRank C q j 𝔮
  monoid := chartAtMonoid C q j 𝔮
  isToric := isToricMonoid_chartAtMonoid C q j 𝔮
  mono := chartAtMono C q j 𝔮
  mono_zero := chartAtMono_zero C q j 𝔮
  mono_add := chartAtMono_add C q j 𝔮
  mono_mem := chartAtMono_mem_nonZeroDivisors C q j 𝔮
  not_isUnit := not_isUnit_chartAtMono C q j 𝔮
  dim := (exists_chartAtParam C q j 𝔮 𝕜 h𝔮).choose
  param := (exists_chartAtParam C q j 𝔮 𝕜 h𝔮).choose_spec.choose
  maximalIdeal_eq := (exists_chartAtParam C q j 𝔮 𝕜 h𝔮).choose_spec.choose_spec.1
  ringKrullDim_quotient := (exists_chartAtParam C q j 𝔮 𝕜 h𝔮).choose_spec.choose_spec.2
  ringKrullDim_eq := ringKrullDim_eq_chartAt C q j 𝔮 𝕜 _
    (exists_chartAtParam C q j 𝔮 𝕜 h𝔮).choose_spec.choose_spec.2
  radical_eq := by
    obtain ⟨a₀, h, hP⟩ := C.radical_eq
    exact ⟨_, isInteriorElement_chartAtMonoid C q j 𝔮 h,
      hP'.trans (radical_map_eq_span_chartAtMono C q j 𝔮 h hP)⟩

/-- **`R → (B_j)_𝔮` is a log refinement map** (Proposition 9.1.2(c)): `(B_j)_𝔮` is the localization of `B_j = R[e^c : c ∈ P_j]` at `𝔮`, and for `a ∈ Q'`, write `s(a) = c + l` with `c ∈ P_j` and `l ∈ L`; then `e^a = e^c e^l` with `e^l` a unit. -/
theorem isLogRefinementMap_chartAt (h𝔮 : 𝔮.comap (algebraMap R (chartAlg C q j)) = maximalIdeal R)
    (P' : Ideal (Localization.AtPrime 𝔮))
    (hP' : P'.radical = (P.map (algebraMap R (Localization.AtPrime 𝔮))).radical) :
    IsLogRefinementMap C (chartAt C q j 𝔮 𝕜 h𝔮 P' hP')
      (algebraMap R (Localization.AtPrime 𝔮)) := by
  refine ⟨chartAlg C q j, algebraMap (chartAlg C q j) (Localization.AtPrime 𝔮),
    C.monoAlg_le_adjoin_isLocMono _, ?_, (IsScalarTower.algebraMap_eq _ _ _).symm, fun a => ?_⟩
  · have h : IsLocalization.AtPrime (Localization.AtPrime 𝔮) 𝔮 := inferInstance
    have e : (maximalIdeal (Localization.AtPrime 𝔮)).comap
        (algebraMap (chartAlg C q j) (Localization.AtPrime 𝔮)) = 𝔮 :=
      Localization.AtPrime.under_maximalIdeal
    have hM : ((maximalIdeal (Localization.AtPrime 𝔮)).comap
        (algebraMap (chartAlg C q j) (Localization.AtPrime 𝔮))).primeCompl = 𝔮.primeCompl :=
      Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, e]
    have hA : (algebraMap (chartAlg C q j) (Localization.AtPrime 𝔮)).toAlgebra =
        (inferInstance : Algebra (chartAlg C q j) (Localization.AtPrime 𝔮)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    unfold IsLocalization.AtPrime at h ⊢
    rw [hA, hM]
    exact h
  · obtain ⟨c, hc, l, hl, he⟩ := mem_faceLocMonoid.1 (sect_mem a)
    obtain ⟨q₁, q₂, hq⟩ := C.exists_sub_eq c
    have e : faceLocMono (sect_mem a) = algebraMap (chartAlg C q j) (faceLocAlg C q j 𝔮)
        (chartMono C q j hc) * faceLocMono (mem_faceLocMonoid_of_mem_faceLattice hl) := by
      rw [algebraMap_chartMono, ← faceLocMono_add]
      exact Subtype.ext (congrArg C.locMono he.symm)
    refine ⟨((isUnit_faceLocMono hl).map
      (algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮))).unit, chartMono C q j hc, q₁, q₂,
      ?_, ?_⟩
    · rw [coe_chartMono]
      exact C.locMono_mul_eq q₁ q₂ hq
    · change algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮) (faceLocMono (sect_mem a)) = _
      rw [e, map_mul, ← IsScalarTower.algebraMap_apply, mul_comm]
      rfl

end LogBlowup

end Singularity
