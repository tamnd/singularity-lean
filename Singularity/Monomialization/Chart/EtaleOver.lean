/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Etale.Basic
import Singularity.Monomialization.Chart.LocalStructure
import Singularity.Monomialization.Chart.RootFlat

/-!
# A chart is flat and formally étale over the local ring of its coordinates

Let `C = (R; x; y; W)` be a regular local chart of `L` with coordinates `z = (x, y, W)`, let
`S = k[z]` and let `P = S_{(x, y)}` be the local ring of `S` at its centre. This file proves the
rest of Lemma 13.3.3(b) of Volume 10 of the handbook: `R` is flat and formally étale over `P`.

The book proves flatness by the miracle flatness theorem [Mat, Theorem 23.1]. Here it is read off
from Lemma 13.3.3(c) (`IsRegularLocalChart.exists_minpoly_root`). Let `θ ∈ R` with minimal
polynomial `G` over `k(z)`, with coefficients in `S` and `|G'(θ)| = 1`, such that `R` is the local
ring of `k[z, θ]`. The ring `E = P[X][1/G']/(G)` is étale over `P`
(`Singularity.Algebra.EtalePair`). The map `E → R` sending `X` to `θ` is injective, since a
polynomial over `P` vanishing at `θ` is a multiple of `G` over `P` (`G` is monic and divides it over
`k(z)`), and `R` is a localization of `E`. So `R` is flat and formally étale over `E`, hence over
`P`. This is the argument of `faithfullyFlat_localRing_adjoin_insert`, with `G` in place of a unit
Hensel datum.

## Main results

* `IsRegularLocalChart.dvd_of_aeval_eq_zero`: a polynomial over `P` vanishing at `θ` is a multiple
  of the minimal polynomial of `θ` over `P`.
* `IsRegularLocalChart.flat_formallyEtale_localRing_adjoin_coord`: `R` is flat and formally étale
  over `P`.
* `IsRegularLocalChart.standardEtalePresentation`: Lemma 13.3.3(b) and (c) together.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts IsLocalRing

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  (hC : IsRegularLocalChart L C)
include hC

omit hC in
/-- The local ring `P` of `k[z]` lies in `k(z)`. -/
theorem localRing_adjoin_coord_le_adjoin :
    localRing (Algebra.adjoin k (Set.range C.coord)) ≤
      (IntermediateField.adjoin k (Set.range C.coord)).toSubalgebra := by
  rintro _ ⟨a, ha, s, hs, -, rfl⟩
  exact (div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ ha)
    (IntermediateField.algebra_adjoin_le_adjoin k _ hs) :
      a / s ∈ IntermediateField.adjoin k (Set.range C.coord))

omit hC in
/-- Let `θ` be integral over `F = k(z)`, with minimal polynomial `G`, and let `H` be a polynomial
over the local ring `P ⊆ F` with image `G`. Then every polynomial over `P` vanishing at `θ` is a
multiple of `H`, since `G` is monic and divides it over `F`. -/
theorem dvd_of_aeval_eq_zero {F : IntermediateField k (HahnSeries ℝ κ)}
    {P : Subalgebra k (HahnSeries ℝ κ)} (hPF : P ≤ F.toSubalgebra) {θ : HahnSeries ℝ κ}
    (hint : IsIntegral F θ) {H : P[X]}
    (hH : H.map (algebraMap P (HahnSeries ℝ κ)) = (minpoly F θ).map (algebraMap F _))
    {p : P[X]} (hp : aeval θ p = 0) : H ∣ p := by
  have hG := minpoly.monic hint
  have hHm : H.Monic :=
    monic_of_injective Subtype.val_injective (hH ▸ hG.map (algebraMap F (HahnSeries ℝ κ)))
  -- `p` as a polynomial over `F`
  obtain ⟨pF, hpF⟩ : ∃ pF : F[X], pF.map (algebraMap F (HahnSeries ℝ κ)) =
      p.map (algebraMap P (HahnSeries ℝ κ)) :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n =>
      ⟨⟨(p.coeff n : HahnSeries ℝ κ), hPF (p.coeff n).2⟩, by rw [coeff_map]; rfl⟩)
  have hpF0 : aeval θ pF = 0 := by
    rw [← eval_map_algebraMap, hpF, eval_map_algebraMap]
    exact hp
  have h0 : p %ₘ H = 0 := by
    apply map_injective (algebraMap P (HahnSeries ℝ κ)) Subtype.val_injective
    rw [map_modByMonic _ hHm, hH, ← hpF, ← map_modByMonic _ hG,
      (modByMonic_eq_zero_iff_dvd hG).2 (minpoly.dvd F θ hpF0), Polynomial.map_zero,
      Polynomial.map_zero]
  exact (modByMonic_eq_zero_iff_dvd hHm).1 h0

/-- **Lemma 13.3.3(b), flatness and étaleness.** The ring `R` is flat and formally étale over the
local ring `P = k[z]_{(x, y)}`. With `θ` and `G` from Lemma 13.3.3(c), `R` is a localization of
`E = P[X][1/G']/(G)`, which is étale over `P`. -/
theorem flat_formallyEtale_localRing_adjoin_coord :
    letI : Algebra (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring :=
      (Subalgebra.inclusion (localRing_adjoin_coord_le hC)).toRingHom.toAlgebra
    Module.Flat (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring ∧
      Algebra.FormallyEtale (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring := by
  set S := Algebra.adjoin k (Set.range C.coord)
  set P := localRing S
  set F := IntermediateField.adjoin k (Set.range C.coord)
  let : Algebra P C.ring :=
    (Subalgebra.inclusion (localRing_adjoin_coord_le hC)).toRingHom.toAlgebra
  have hA := hC.model.2.2.2
  obtain ⟨θ, hθ, hcoef, hder, hR⟩ := exists_minpoly_root hC
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h, derivative_zero, map_zero, map_zero] at hder
    exact zero_ne_one hder
  -- the minimal polynomial `G` of `θ`, as a polynomial over `P`
  obtain ⟨H, hH⟩ : ∃ H : P[X], H.map (algebraMap P (HahnSeries ℝ κ)) =
      (minpoly F θ).map (algebraMap F _) :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n =>
      ⟨⟨((minpoly F θ).coeff n : HahnSeries ℝ κ), mem_localRing_of_mem (hcoef n)⟩,
        by rw [coeff_map]; rfl⟩)
  have hdvd : ∀ p : P[X], aeval θ p = 0 → H ∣ p := fun p hp =>
    dvd_of_aeval_eq_zero (localRing_adjoin_coord_le_adjoin (C := C)) hint hH hp
  set θ' : C.ring := ⟨θ, hθ⟩
  have hcoe : ∀ p : P[X], ((aeval θ' p : C.ring) : HahnSeries ℝ κ) = aeval θ p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow]
      rfl
  -- the étale pair `(G, G')` over `P`
  let E : Singularity.Algebra.EtalePair P := ⟨H, derivative H, ⟨1, 0, 1, by ring⟩⟩
  have hmap : E.HasMap θ' := by
    refine ⟨Subtype.ext ?_, (isUnit_localRing_iff hA).2 ?_⟩
    · show ((aeval θ' H : C.ring) : HahnSeries ℝ κ) = 0
      rw [hcoe, ← eval_map_algebraMap, hH, eval_map_algebraMap, minpoly.aeval]
    · show absVal ((aeval θ' (derivative H) : C.ring) : HahnSeries ℝ κ) = 1
      rw [hcoe, ← eval_map_algebraMap, ← derivative_map, hH, derivative_map,
        eval_map_algebraMap]
      exact hder
  set φ := E.lift θ' hmap
  have hφX : ∀ p : P[X], φ (aeval E.X p) = aeval θ' p := fun p => by
    rw [← Polynomial.aeval_algHom_apply, E.lift_X]
  -- `φ` is injective
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro e he
    obtain ⟨p, m, rfl⟩ := E.exists_eq_mul_pow e
    have hu : φ (aeval E.X E.g) * φ E.invG = 1 := by
      rw [← map_mul, E.aeval_X_g_mul_invG, map_one]
    have hp : aeval θ' p = 0 := by
      rw [map_mul, map_pow, hφX] at he
      exact (mul_eq_zero.1 he).resolve_right (pow_ne_zero _ (right_ne_zero_of_mul_eq_one hu))
    obtain ⟨q, rfl⟩ := hdvd p (by rw [← hcoe, hp]; rfl)
    have hf : aeval E.X H = 0 := E.aeval_X_f
    rw [map_mul, hf, zero_mul, zero_mul]
  -- `R` is a localization of `E`
  let : Algebra E.Ring C.ring := φ.toRingHom.toAlgebra
  let M : Submonoid E.Ring := (IsUnit.submonoid C.ring).comap φ.toRingHom
  have hTle : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤
      Algebra.adjoin k (insert θ (P : Set (HahnSeries ℝ κ))) :=
    Algebra.adjoin_mono (Set.insert_subset_insert (by
      rintro _ ⟨m, rfl⟩
      exact mem_localRing_of_mem (Algebra.subset_adjoin ⟨m, rfl⟩)))
  have hloc : IsLocalization M C.ring := by
    rw [isLocalization_iff]
    refine ⟨fun y => (IsUnit.mem_submonoid_iff _).1 y.2, fun z => ?_,
      fun {x y} h => ⟨1, by rw [hinj h]⟩⟩
    have hz' : (z : HahnSeries ℝ κ) ∈
        localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) := hR ▸ z.2
    obtain ⟨a, ha, s, hs, hs1, hz⟩ := mem_localRing.1 hz'
    obtain ⟨pa, rfl⟩ := mem_adjoin_insert_iff.1 (hTle ha)
    obtain ⟨ps, rfl⟩ := mem_adjoin_insert_iff.1 (hTle hs)
    have hs0 : aeval θ ps ≠ 0 := fun h => by simp [h] at hs1
    have hmem : aeval E.X ps ∈ M := by
      show φ (aeval E.X ps) ∈ IsUnit.submonoid C.ring
      rw [IsUnit.mem_submonoid_iff, hφX]
      exact (isUnit_localRing_iff hA).2 (by rw [hcoe]; exact hs1)
    refine ⟨⟨aeval E.X pa, ⟨aeval E.X ps, hmem⟩⟩, ?_⟩
    show z * φ (aeval E.X ps) = φ (aeval E.X pa)
    rw [hφX, hφX]
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hcoe, hcoe, hz, div_mul_cancel₀ _ hs0]
  have : IsScalarTower P E.Ring C.ring :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Module.Flat P E.Ring := E.flat
  have : Module.Flat E.Ring C.ring := IsLocalization.flat C.ring M
  have : Algebra.FormallyEtale E.Ring C.ring := .of_isLocalization M
  exact ⟨.trans P E.Ring C.ring, .comp P E.Ring C.ring⟩

/-- **Lemma 13.3.3(b) and (c).** Let `C = (R; x; y; W)` be a regular local chart of `L` with
coordinates `z`, let `S = k[z]`, `P = S_{(x, y)}`, `E = k(W̄)` and let `K` be the residue field of
`R`. Then (b) `P ⊆ R`, `R` is flat over `P`, `m_P R = m_R`, `K` is finite separable over `E`, and
`R` is formally étale and essentially of finite type over `P`; and (c) there is `θ ∈ R` whose
minimal polynomial `G` over `k(z)` has coefficients in `S`, with `|G'(θ)| = 1`, such that `R` is
the local ring at the centre of `k[z, θ]`. -/
theorem standardEtalePresentation :
    (∃ h : localRing (Algebra.adjoin k (Set.range C.coord)) ≤ C.ring,
      letI : Algebra (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring :=
        (Subalgebra.inclusion h).toRingHom.toAlgebra
      Module.Flat (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring ∧
      (Ideal.span (algebraMap (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring ''
          {p | absVal (p : HahnSeries ℝ κ) < 1}) : Set C.ring) =
        {f : C.ring | absVal (f : HahnSeries ℝ κ) < 1} ∧
      FiniteDimensional (IntermediateField.adjoin k (Set.range fun l => residue (C.w l)))
        (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun l => residue (C.w l)))
          (residue '' (C.ring : Set (HahnSeries ℝ κ)))) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (C.w l)))
        (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun l => residue (C.w l)))
          (residue '' (C.ring : Set (HahnSeries ℝ κ)))) ∧
      Algebra.FormallyEtale (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring ∧
      Algebra.EssFiniteType (localRing (Algebra.adjoin k (Set.range C.coord))) C.ring) ∧
    ∃ θ ∈ C.ring,
      (∀ i, ((minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ).coeff i :
        HahnSeries ℝ κ) ∈ Algebra.adjoin k (Set.range C.coord)) ∧
      absVal (aeval θ (derivative
        (minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ))) = 1 ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) :=
  ⟨⟨localRing_adjoin_coord_le hC, (flat_formallyEtale_localRing_adjoin_coord hC).1,
    span_maximalIdeal_localRing_adjoin_coord hC, finiteDimensional_residue hC,
    isSeparable_residue hC, (flat_formallyEtale_localRing_adjoin_coord hC).2,
    essFiniteType_localRing_adjoin_coord hC⟩, exists_minpoly_root hC⟩

end IsRegularLocalChart

end Singularity.Monomialization
