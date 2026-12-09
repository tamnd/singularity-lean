/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ToricBlowupGlue
import Singularity.Scheme.NormalizedBlowupLocal
import Singularity.Scheme.NormalizedBlowupProduct
import Singularity.Surface.Blowup.UniversalLocal
import Singularity.Link.ToricVarietyNormal

/-!
# The normalized blowup of an affine toric variety along a monomial ideal

Proposition 6.4.6(2) of Volume 10 of the handbook. Let `k` be a Noetherian integrally closed domain, the ring `A` of the book, `σ` a toric cone, `R = k[S_σ]` and `I = (χ^{a_1}, ..., χ^{a_q}) ⊆ R` a monomial ideal (`Singularity.Toric.monomialIdeal`), with the cones `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}` (`Singularity.Toric.normalCone`) and the fan `Σ_I` of their faces. Then the toric morphism `X_{Σ_I} → U_σ` is the normalized blowup of `U_σ` along `I` (`Singularity.Toric.isNormalizedBlowup_toricMorphism_monomialIdeal`). No condition on the powers of `I` is needed. When they are all integrally closed, the blowup itself is `X_{Σ_I}` (`Singularity.Toric.blowupMonomialIdealIso`).

## The proof

The blowup `Proj S`, `S = ⊕ I^n t^n` the Rees algebra, is covered by the charts `D₊(χ^{a_j} t) = Spec S_(χ^{a_j} t)`, and `S_(χ^{a_j} t) ≅ R[I/χ^{a_j}]`. By Step 2 the normalization of `R[I/χ^{a_j}]`, its integral closure in `R_{χ^{a_j}}`, is `k[S_{τ_j}]` (`Singularity.Toric.normalizedChartEquivMonoidAlgebra`). This gives a map `ψ_j : S_(χ^{a_j} t) → k[S_{τ_j}]` (`Singularity.Toric.normalizedChartHom`), which is injective, finite, and an isomorphism after inverting `χ^{a_j}` (`Singularity.Toric.isNormalization_specMap_normalizedChartHom`).

As for the blowup in `Singularity.Toric.toricToBlowup`, the maps `U_ρ → U_{τ_c} → D₊(χ^{a_c} t)` for the faces `ρ` of `τ_c` glue to a morphism `ν : X_{Σ_I} → Proj S` (`Singularity.Toric.normalizedToBlowup`). Two such maps agree on `U_ρ` for `ρ ⊆ τ_i ∩ τ_j`: on the overlap chart `S_(χ^{a_i} t χ^{a_j} t)`, the localization of `S_(χ^{a_i} t)` at `χ^{a_j}/χ^{a_i}`, both are induced by one map to `k[S_ρ]` (`Singularity.Toric.normalizedOverlapHom`), since `ψ_i` sends `χ^{a_j}/χ^{a_i}` to `χ^{a_j - a_i}`, a unit of `k[S_ρ]`. The morphism `ν` lies over `U_σ` (`Singularity.Toric.normalizedToBlowup_blowupSchemeToSpec`).

The preimage of the chart `D₊(χ^{a_j} t)` under `ν` is the chart `U_{τ_j}` (`Singularity.Toric.range_ι_normalCone_eq_preimage`): a point of `U_ρ`, `ρ` a face of `τ_c`, maps into `D₊(χ^{a_j} t)` exactly when `χ^{a_j - a_c}` does not vanish at it, that is when it lies in `U_{ρ ∩ τ_j}`, since `ρ ∩ τ_j` is the face of `ρ` cut out by `a_j - a_c`. So over `D₊(χ^{a_j} t)` the morphism `ν` is `Spec ψ_j`, a normalization, and being a normalization is local on the target (`Singularity.IsNormalization.of_iSup_eq_top`). Since `R` is Noetherian, `Proj S → U_σ` is the blowup along `I` (`Singularity.Algebra.isBlowup_blowupSchemeToSpec`).
-/

universe u

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace Singularity

namespace Toric

open _root_.Singularity.Algebra

section Normalization

/-- Let `φ : C → D` be an injective finite map to an integrally closed domain, and `g ∈ C` with `φ(g) ≠ 0`, such that `D` lies in `C_g`: every element of `D` times a power of `φ(g)` is in the image. Then `Spec D → Spec C` is a normalization. -/
theorem isNormalization_specMap {C D : Type u} [CommRing C] [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] (φ : C →+* D) (hinj : Function.Injective φ) (hfin : φ.Finite) (g : C)
    (hg : φ g ≠ 0) (hsurj : ∀ d, ∃ (n : ℕ) (c : C), φ g ^ n * d = φ c) :
    IsNormalization (Spec.map (CommRingCat.ofHom φ)) where
  isDomain y := by
    have : y.asIdeal.IsPrime := y.isPrime
    have : IsDomain (Localization.AtPrime y.asIdeal) :=
      IsLocalization.isDomain_localization y.asIdeal.primeCompl_le_nonZeroDivisors
    exact (Spec.stalkIso _ y).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  isIntegrallyClosed y := by
    have : y.asIdeal.IsPrime := y.isPrime
    have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
      isIntegrallyClosed_of_isLocalization (R := D) (Localization.AtPrime y.asIdeal) _
        y.asIdeal.primeCompl_le_nonZeroDivisors
    exact IsIntegrallyClosed.of_equiv (Spec.stalkIso _ y).commRingCatIsoToRingEquiv.symm
  isFinite := (IsFinite.SpecMap_iff _).2 hfin
  birational := by
    have : IsDomain C := hinj.isDomain φ
    have hg0 : g ≠ 0 := fun h => hg (by rw [h, map_zero])
    refine ⟨PrimeSpectrum.basicOpen g, ?_, ?_, ?_⟩
    · exact (PrimeSpectrum.basicOpen g).isOpen.dense
        ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h => hg0 ((Submodule.mem_bot C).1 h)⟩
    · refine (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ PrimeSpectrum.basicOpen g).isOpen.dense
        ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
      change g ∉ Ideal.comap φ (⊥ : Ideal D)
      exact fun h => hg ((Submodule.mem_bot D).1 h)
    · refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom φ) g)).mpr ?_
      refine isIso_SpecMap_iff.2 ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨⟨c, _, n, rfl⟩, rfl⟩ :=
          IsLocalization.mk'_surjective (Submonoid.powers g) x
        change Localization.awayMap φ g (IsLocalization.mk' _ c
          ⟨g ^ n, (Submonoid.powers g).pow_mem (Submonoid.mem_powers g) n⟩) = 0 at hx
        rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
          IsLocalization.mk'_eq_zero_iff] at hx
        obtain ⟨⟨_, m, rfl⟩, hm⟩ := hx
        rw [IsLocalization.mk'_eq_zero_iff]
        refine ⟨⟨g ^ m, m, rfl⟩, hinj ?_⟩
        rw [map_mul, map_pow, map_zero]
        exact hm
      · intro y
        obtain ⟨⟨d, _, n, rfl⟩, rfl⟩ :=
          IsLocalization.mk'_surjective (Submonoid.powers (φ g)) y
        dsimp only
        obtain ⟨m, c, hc⟩ := hsurj d
        refine ⟨IsLocalization.mk' (Localization.Away g) c
          ⟨g ^ (m + n), (Submonoid.powers g).pow_mem (Submonoid.mem_powers g) (m + n)⟩, ?_⟩
        change Localization.awayMap φ g _ = _
        rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk']
        refine IsLocalization.mk'_eq_iff_eq.2 (congrArg _ ?_)
        change φ g ^ n * φ c = φ (g ^ (m + n)) * d
        rw [map_pow, pow_add, mul_comm (φ g ^ m), mul_assoc, hc]

end Normalization

variable {r q : ℕ} {s : Finset (Fin r → ℤ)}

section Chart

variable (k : Type u) [CommRing k] [IsDomain k] (a : Fin q → monoid (cone s))

/-- The map `S_(χ^{a_j} t) ≅ k[S_σ][I/χ^{a_j}] → k[S_{τ_j}]` from the chart of the blowup of `U_σ` along `I = (χ^{a_1}, ..., χ^{a_q})` to its normalization, the inclusion of `k[S_σ][I/χ^{a_j}]` in its integral closure `C_j' ≅ k[S_{τ_j}]` of Step 2. -/
noncomputable def normalizedChartHom (j : Fin q) :
    Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a j)) →+*
      toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :=
  (normalizedChartEquivMonoidAlgebra k a j).toRingHom.comp
    ((Subalgebra.inclusion (idealChart_le_normalizedChart (single_mem_monomialIdeal k a j)
      (single_ne_zero_monoid (a j)))).toRingHom.comp
      (reesAwayEquivIdealChart (single_mem_monomialIdeal k a j)).toRingHom)

theorem normalizedChartHom_apply (j : Fin q)
    (z : Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a j))) :
    normalizedChartHom k a j z = normalizedChartEquivMonoidAlgebra k a j
      (Subalgebra.inclusion (idealChart_le_normalizedChart (single_mem_monomialIdeal k a j)
        (single_ne_zero_monoid (a j))) (reesAwayEquivIdealChart (single_mem_monomialIdeal k a j) z)) :=
  rfl

theorem monoidIncl_normalizedChartHom (j : Fin q)
    (z : Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a j))) :
    monoidIncl k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)
        (normalizedChartHom k a j z) =
      awayReesLaurent k a (isUnit_reesLaurent_reesDegOne k a j) z := by
  rw [awayReesLaurent_reesDegOne, normalizedChartHom_apply]
  exact monoidIncl_normalizedChartEquivMonoidAlgebra k a j _

/-- The map `ψ_i : S_(χ^{a_i} t) → k[S_{τ_i}]` sends `χ^{a_j}/χ^{a_i}` to `χ^{a_j - a_i}`. -/
theorem normalizedChartHom_isLocalizationElem (i j : Fin q) :
    normalizedChartHom k a i (Away.isLocalizationElem
        (reesDegOne_mem (single_mem_monomialIdeal k a i))
        (reesDegOne_mem (single_mem_monomialIdeal k a j))) =
      AddMonoidAlgebra.single ⟨_, sub_mem_monoid_normalCone a i j⟩ 1 := by
  apply monoidIncl_injective (A := k) (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
  rw [monoidIncl_normalizedChartHom]
  refine ((isUnit_reesLaurent_reesDegOne k a i).pow 1).mul_right_cancel ?_
  rw [awayReesLaurent_mk]
  simp only [pow_one, reesLaurent_reesDegOne, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
    AddSubmonoid.coe_subtype, sub_add_cancel]

theorem normalizedChartHom_fromZeroRingHom (j : Fin q) (g : AddMonoidAlgebra k (monoid (cone s))) :
    normalizedChartHom k a j (fromZeroRingHom (reesGrade (monomialIdeal k a))
        (Submonoid.powers (reesDegOne (single_mem_monomialIdeal k a j)))
        ⟨algebraMap _ (reesAlgebra (monomialIdeal k a)) g, algebraMap_mem_reesGrade_zero g⟩) =
      normalizedChartEquivMonoidAlgebra k a j (algebraMap _ _ g) := by
  rw [normalizedChartHom_apply, reesAwayEquivIdealChart_fromZeroRingHom, AlgHom.commutes]

/-- The map `ψ_j : S_(χ^{a_j} t) → k[S_{τ_j}]` is compatible with the maps from `k[S_σ]`. -/
theorem normalizedChartHom_fromZeroRingHom_eq_faceHom (j : Fin q)
    (h : normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ cone s)
    (g : AddMonoidAlgebra k (monoid (cone s))) :
    normalizedChartHom k a j (fromZeroRingHom (reesGrade (monomialIdeal k a))
        (Submonoid.powers (reesDegOne (single_mem_monomialIdeal k a j)))
        ⟨algebraMap _ (reesAlgebra (monomialIdeal k a)) g, algebraMap_mem_reesGrade_zero g⟩) =
      faceHom k h g := by
  rw [normalizedChartHom_fromZeroRingHom, normalizedChartEquivMonoidAlgebra_algebraMap]
  rfl

theorem normalizedChartHom_injective (j : Fin q) : Function.Injective (normalizedChartHom k a j) :=
  (normalizedChartEquivMonoidAlgebra k a j).injective.comp
    ((Subalgebra.inclusion_injective (idealChart_le_normalizedChart
      (single_mem_monomialIdeal k a j) (single_ne_zero_monoid (a j)))).comp
      (reesAwayEquivIdealChart (single_mem_monomialIdeal k a j)).injective)

private theorem isIntegral_inclusion_normalizedChart (j : Fin q) :
    (Subalgebra.inclusion (idealChart_le_normalizedChart (single_mem_monomialIdeal k a j)
      (single_ne_zero_monoid (a j)))).toRingHom.IsIntegral := by
  intro z
  have hz : IsIntegral (idealChart (monomialIdeal k a) (AddMonoidAlgebra.single (a j) (1 : k)))
      (z : Localization.Away (AddMonoidAlgebra.single (a j) (1 : k))) :=
    (normalizedChart_eq_integralClosure (single_mem_monomialIdeal k a j)
      (single_ne_zero_monoid (a j))).le z.2
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p, hp, Subtype.val_injective ?_⟩
  change (normalizedChart (monomialIdeal k a) (AddMonoidAlgebra.single (a j) (1 : k))).val.toRingHom
      (Polynomial.eval₂ _ z p) =
    (normalizedChart (monomialIdeal k a) (AddMonoidAlgebra.single (a j) (1 : k))).val.toRingHom 0
  rw [Polynomial.hom_eval₂, map_zero]
  exact hpz

private theorem isIntegral_toRingHom' {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    e.toRingHom.IsIntegral :=
  RingHom.isIntegral_of_surjective _ e.surjective

theorem normalizedChartHom_isIntegral (j : Fin q) : (normalizedChartHom k a j).IsIntegral :=
  RingHom.IsIntegral.trans _ _
    (RingHom.IsIntegral.trans _ _
      (isIntegral_toRingHom' _) (isIntegral_inclusion_normalizedChart k a j))
    (isIntegral_toRingHom' _)

theorem normalizedChartHom_finite (j : Fin q) : (normalizedChartHom k a j).Finite := by
  refine (normalizedChartHom_isIntegral k a j).to_finite ?_
  have hτ : IsRationalPolyhedral (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :=
    IsRationalPolyhedral.normalCone (σ := cone s) ⟨s, rfl⟩ _ j
  have hface : (faceHom k (normalCone_le j : normalCone (cone s)
      (fun l => (a l : Fin r → ℤ)) j ≤ cone s)).toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (monoid (cone s)))) ?_
    have hft : (algebraMap k (toricRing k (normalCone (cone s)
        (fun l => (a l : Fin r → ℤ)) j))).FiniteType :=
      RingHom.finiteType_algebraMap.2 (finiteType_toricRing k hτ)
    convert hft using 1
    exact (faceHom k (normalCone_le j : normalCone (cone s)
      (fun l => (a l : Fin r → ℤ)) j ≤ cone s)).comp_algebraMap
  have e : (normalizedChartHom k a j).comp
      ((fromZeroRingHom (reesGrade (monomialIdeal k a))
        (Submonoid.powers (reesDegOne (single_mem_monomialIdeal k a j)))).comp
        (algebraMap (AddMonoidAlgebra k (monoid (cone s))) (reesGrade (monomialIdeal k a) 0))) =
      (faceHom k (normalCone_le j : normalCone (cone s)
        (fun l => (a l : Fin r → ℤ)) j ≤ cone s)).toRingHom :=
    RingHom.ext fun g => normalizedChartHom_fromZeroRingHom_eq_faceHom k a j _ g
  rw [← e] at hface
  exact RingHom.FiniteType.of_comp_finiteType hface

/-- Every element of `k[S_{τ_j}]` times a power of `χ^{a_j}` comes from the chart `S_(χ^{a_j} t)`. -/
theorem exists_normalizedChartHom_eq (j : Fin q)
    (d : toricRing k (normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)) :
    ∃ (n : ℕ) (c : Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a j))),
      normalizedChartHom k a j (fromZeroRingHom (reesGrade (monomialIdeal k a))
        (Submonoid.powers (reesDegOne (single_mem_monomialIdeal k a j)))
        ⟨algebraMap _ (reesAlgebra (monomialIdeal k a)) (AddMonoidAlgebra.single (a j) (1 : k)),
          algebraMap_mem_reesGrade_zero _⟩) ^ n * d = normalizedChartHom k a j c := by
  obtain ⟨⟨b, _, n, rfl⟩, hb⟩ := IsLocalization.surj
    (Submonoid.powers (AddMonoidAlgebra.single (a j) (1 : k)))
    (((normalizedChartEquivMonoidAlgebra k a j).symm d :
      normalizedChart (monomialIdeal k a) (AddMonoidAlgebra.single (a j) (1 : k))) :
        Localization.Away (AddMonoidAlgebra.single (a j) (1 : k)))
  refine ⟨n, fromZeroRingHom (reesGrade (monomialIdeal k a))
    (Submonoid.powers (reesDegOne (single_mem_monomialIdeal k a j)))
    ⟨algebraMap _ (reesAlgebra (monomialIdeal k a)) b, algebraMap_mem_reesGrade_zero b⟩, ?_⟩
  rw [normalizedChartHom_fromZeroRingHom, normalizedChartHom_fromZeroRingHom, ← map_pow,
    ← (normalizedChartEquivMonoidAlgebra k a j).apply_symm_apply d, ← map_mul]
  refine congrArg _ (Subtype.val_injective ?_)
  change algebraMap _ (Localization.Away (AddMonoidAlgebra.single (a j) (1 : k)))
      (AddMonoidAlgebra.single (a j) (1 : k)) ^ n *
      (((normalizedChartEquivMonoidAlgebra k a j).symm d :
        normalizedChart (monomialIdeal k a) (AddMonoidAlgebra.single (a j) (1 : k))) :
          Localization.Away (AddMonoidAlgebra.single (a j) (1 : k))) =
    algebraMap _ (Localization.Away (AddMonoidAlgebra.single (a j) (1 : k))) b
  rw [← map_pow, mul_comm]
  exact hb

/-- **The normalized chart**: `Spec k[S_{τ_j}] → Spec S_(χ^{a_j} t)` is a normalization. -/
theorem isNormalization_specMap_normalizedChartHom [IsIntegrallyClosed k] (hσ : IsToricCone (cone s)) (j : Fin q) :
    IsNormalization (Spec.map (CommRingCat.ofHom (normalizedChartHom k a j))) := by
  have := isIntegrallyClosed_monoid k
    ((monomialIdealFan hσ a).isFan.2.1 _ (normalCone_mem_monomialIdealFan hσ a j))
  refine isNormalization_specMap _ (normalizedChartHom_injective k a j)
    (normalizedChartHom_finite k a j) _ ?_ (exists_normalizedChartHom_eq k a j)
  rw [normalizedChartHom_fromZeroRingHom_eq_faceHom k a j (normalCone_le j), faceHom_single]
  exact single_ne_zero_monoid _

end Chart

section Overlap

variable (k : Type u) [CommRing k] [IsDomain k] (a : Fin q → monoid (cone s))

private theorem isUnit_faceHom_normalizedChartHom {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    IsUnit (((faceHom k hi).toRingHom.comp (normalizedChartHom k a i)) (Away.isLocalizationElem
        (reesDegOne_mem (single_mem_monomialIdeal k a i))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)))) := by
  change IsUnit (faceHom k hi (normalizedChartHom k a i _))
  rw [normalizedChartHom_isLocalizationElem, faceHom_single]
  refine isUnit_single _ ?_
  change -((a j : Fin r → ℤ) - (a i : Fin r → ℤ)) ∈ monoid ρ
  rw [neg_sub]
  exact monoid_anti hj (sub_mem_monoid_normalCone a j i)

/-- For a cone `ρ ⊆ τ_i ∩ τ_j`, the map `S_(χ^{a_i} t χ^{a_j} t) → k[S_ρ]` from the overlap chart, which extends `S_(χ^{a_i} t) → k[S_{τ_i}] → k[S_ρ]`. -/
noncomputable def normalizedOverlapHom {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j)) →+* toricRing k ρ := by
  letI : Algebra
      (Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a i)))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    (awayMap (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl).toAlgebra
  haveI : IsLocalization (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j))))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    Away.isLocalization_mul (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl one_ne_zero
  exact IsLocalization.Away.lift _ (isUnit_faceHom_normalizedChartHom k a i j hi hj)

theorem normalizedOverlapHom_comp_awayMap_left {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    (normalizedOverlapHom k a i j hi hj).comp (awayMap (reesGrade (monomialIdeal k a))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl) =
      (faceHom k hi).toRingHom.comp (normalizedChartHom k a i) := by
  let : Algebra
      (Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a i)))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    (awayMap (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl).toAlgebra
  have : IsLocalization (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j))))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    Away.isLocalization_mul (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl one_ne_zero
  exact IsLocalization.Away.lift_comp (S := Away (reesGrade (monomialIdeal k a))
    (reesDegOne (single_mem_monomialIdeal k a i) * reesDegOne (single_mem_monomialIdeal k a j)))
    _ (isUnit_faceHom_normalizedChartHom k a i j hi hj)

theorem monoidIncl_normalizedOverlapHom {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j)
    (z : Away (reesGrade (monomialIdeal k a))
      (reesDegOne (single_mem_monomialIdeal k a i) *
        reesDegOne (single_mem_monomialIdeal k a j))) :
    monoidIncl k ρ (normalizedOverlapHom k a i j hi hj z) =
      awayReesLaurent k a (isUnit_reesLaurent_mul k a i j) z := by
  let : Algebra
      (Away (reesGrade (monomialIdeal k a)) (reesDegOne (single_mem_monomialIdeal k a i)))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    (awayMap (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl).toAlgebra
  have : IsLocalization (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j))))
      (Away (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j))) :=
    Away.isLocalization_mul (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl one_ne_zero
  have key : (monoidIncl k ρ).comp (normalizedOverlapHom k a i j hi hj) =
      awayReesLaurent k a (isUnit_reesLaurent_mul k a i j) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Away.isLocalizationElem
      (reesDegOne_mem (single_mem_monomialIdeal k a i))
      (reesDegOne_mem (single_mem_monomialIdeal k a j)))) (RingHom.ext fun w => ?_)
    have hw := RingHom.congr_fun (normalizedOverlapHom_comp_awayMap_left k a i j hi hj) w
    change monoidIncl k ρ (normalizedOverlapHom k a i j hi hj (awayMap (reesGrade (monomialIdeal k a))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl w)) =
      awayReesLaurent k a (isUnit_reesLaurent_mul k a i j) (awayMap (reesGrade (monomialIdeal k a))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl w)
    rw [RingHom.comp_apply] at hw
    rw [hw]
    change monoidIncl k ρ (faceHom k hi (normalizedChartHom k a i w)) = _
    rw [monoidIncl_faceHom, monoidIncl_normalizedChartHom,
      awayReesLaurent_awayMap k a (reesDegOne_mem (single_mem_monomialIdeal k a i)) _ rfl _
        (isUnit_reesLaurent_reesDegOne k a i)]
  exact RingHom.congr_fun key z

theorem normalizedOverlapHom_comp_awayMap_right {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    (normalizedOverlapHom k a i j hi hj).comp (awayMap (reesGrade (monomialIdeal k a))
        (reesDegOne_mem (single_mem_monomialIdeal k a i))
        (mul_comm _ _ : reesDegOne (single_mem_monomialIdeal k a i) *
          reesDegOne (single_mem_monomialIdeal k a j) = _)) =
      (faceHom k hj).toRingHom.comp (normalizedChartHom k a j) := by
  refine RingHom.ext fun z => monoidIncl_injective (A := k) ρ ?_
  change monoidIncl k ρ (normalizedOverlapHom k a i j hi hj (awayMap (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a i)) _ z)) =
    monoidIncl k ρ (faceHom k hj (normalizedChartHom k a j z))
  rw [monoidIncl_normalizedOverlapHom, monoidIncl_faceHom, monoidIncl_normalizedChartHom,
    awayReesLaurent_awayMap k a (reesDegOne_mem (single_mem_monomialIdeal k a j)) _ _ _
      (isUnit_reesLaurent_reesDegOne k a j)]

private theorem spec_map_comp_ofHom' {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (g : R →+* S) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom (f.comp g)) := by
  rw [← Spec.map_comp]
  rfl

omit [IsDomain k] in
private theorem faceHom_toRingHom_comp' {R : Type u} [CommRing R]
    {σ τ ρ : PointedCone ℝ (Fin r → ℝ)} (h₁ : ρ ≤ τ) (h₂ : τ ≤ σ) (f : R →+* toricRing k σ) :
    (faceHom k h₁).toRingHom.comp ((faceHom k h₂).toRingHom.comp f) =
      (faceHom k (h₁.trans h₂)).toRingHom.comp f := by
  refine RingHom.ext fun z => ?_
  change faceHom k h₁ (faceHom k h₂ (f z)) = faceHom k (h₁.trans h₂) (f z)
  rw [← AlgHom.comp_apply, faceHom_comp]

omit [IsDomain k] in
private theorem faceHom_refl_toRingHom_comp' {R : Type u} [CommRing R]
    {σ : PointedCone ℝ (Fin r → ℝ)} (h : σ ≤ σ) (f : R →+* toricRing k σ) :
    (faceHom k h).toRingHom.comp f = f := by
  refine RingHom.ext fun z => ?_
  change faceHom k h (f z) = f z
  rw [faceHom_refl, AlgHom.id_apply]

private theorem apply_apply_eq_of_comp_eq' {X Y Y' Z : Scheme.{u}} {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z}
    {f₂ : X ⟶ Y'} {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) (x : X) : g₁ (f₁ x) = g₂ (f₂ x) := by
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

omit [IsDomain k] in
private theorem awayMap_awayι_comm' (i j : Fin q) :
    Spec.map (CommRingCat.ofHom (awayMap (reesGrade (monomialIdeal k a))
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl)) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos =
      Spec.map (CommRingCat.ofHom (awayMap (reesGrade (monomialIdeal k a))
          (reesDegOne_mem (single_mem_monomialIdeal k a i))
          (mul_comm _ _ : reesDegOne (single_mem_monomialIdeal k a i) *
            reesDegOne (single_mem_monomialIdeal k a j) = _))) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos := by
  rw [← Proj.pullbackAwayιIso_inv_fst (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos rfl,
    ← Proj.pullbackAwayιIso_inv_snd (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos rfl,
    Category.assoc, Category.assoc, Limits.pullback.condition]

/-- For a cone `ρ ⊆ τ_i ∩ τ_j`, the maps `U_ρ → U_{τ_i} → D₊(χ^{a_i} t)` and `U_ρ → U_{τ_j} → D₊(χ^{a_j} t)` into the blowup agree. -/
theorem faceHom_normalizedChartHom_awayι {ρ : PointedCone ℝ (Fin r → ℝ)} (i j : Fin q)
    (hi : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) i)
    (hj : ρ ≤ normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j) :
    Spec.map (CommRingCat.ofHom ((faceHom k hi).toRingHom.comp (normalizedChartHom k a i))) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a i)) Nat.one_pos =
      Spec.map (CommRingCat.ofHom ((faceHom k hj).toRingHom.comp (normalizedChartHom k a j))) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos := by
  rw [← normalizedOverlapHom_comp_awayMap_left k a i j hi hj,
    ← normalizedOverlapHom_comp_awayMap_right k a i j hi hj,
    ← spec_map_comp_ofHom' (normalizedOverlapHom k a i j hi hj)
      (awayMap (reesGrade (monomialIdeal k a))
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) rfl),
    ← spec_map_comp_ofHom' (normalizedOverlapHom k a i j hi hj)
      (awayMap (reesGrade (monomialIdeal k a))
          (reesDegOne_mem (single_mem_monomialIdeal k a i))
          (mul_comm _ _ : reesDegOne (single_mem_monomialIdeal k a i) *
            reesDegOne (single_mem_monomialIdeal k a j) = _)),
    Category.assoc, Category.assoc, awayMap_awayι_comm' k a i j]

end Overlap

section Scheme

variable (k : Type u) [CommRing k] [IsDomain k] (hσ : IsToricCone (cone s)) (a : Fin q → monoid (cone s))

/-- The morphism `ν : X_{Σ_I} → Bl_I U_σ` from the toric variety of `Σ_I` to the blowup of `U_σ` along `I`. On the chart `U_ρ`, with `ρ` a face of `τ_c`, it is `U_ρ → U_{τ_c} → D₊(χ^{a_c} t)`, where `U_{τ_c} → D₊(χ^{a_c} t)` is the normalization of the chart. -/
noncomputable def normalizedToBlowup :
    (monomialIdealFan hσ a).toricVariety k ⟶ blowupScheme (monomialIdeal k a) :=
  colimit.desc ((monomialIdealFan hσ a).diagram k)
    { pt := blowupScheme (monomialIdeal k a)
      ι :=
        { app ρ := Spec.map (CommRingCat.ofHom
              ((faceHom k (le_normalCone_monomialIdealFanIndex hσ a ρ)).toRingHom.comp
                (normalizedChartHom k a (monomialIdealFanIndex hσ a ρ)))) ≫
            Proj.awayι (reesGrade (monomialIdeal k a)) _
              (reesDegOne_mem (single_mem_monomialIdeal k a (monomialIdealFanIndex hσ a ρ)))
              Nat.one_pos
          naturality {ρ ρ'} h := by
            change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) ≫ _ = _ ≫ 𝟙 _
            rw [← Category.assoc, spec_map_comp_ofHom', faceHom_toRingHom_comp']
            exact (faceHom_normalizedChartHom_awayι k a _ _ _ _).trans
              (Category.comp_id _).symm } }

@[reassoc]
theorem ι_normalizedToBlowup (ρ : (monomialIdealFan hσ a).cones) :
    (monomialIdealFan hσ a).ι k ρ ≫ normalizedToBlowup k hσ a =
      Spec.map (CommRingCat.ofHom
        ((faceHom k (le_normalCone_monomialIdealFanIndex hσ a ρ)).toRingHom.comp
          (normalizedChartHom k a (monomialIdealFanIndex hσ a ρ)))) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a (monomialIdealFanIndex hσ a ρ)))
          Nat.one_pos :=
  colimit.ι_desc _ _

/-- On the chart `U_{τ_j}`, the morphism `ν` is the normalization `U_{τ_j} → D₊(χ^{a_j} t)` of the chart of the blowup. -/
theorem ι_normalCone_normalizedToBlowup (j : Fin q) :
    (monomialIdealFan hσ a).ι k ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩ ≫
        normalizedToBlowup k hσ a =
      Spec.map (CommRingCat.ofHom (normalizedChartHom k a j)) ≫
        Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos := by
  rw [ι_normalizedToBlowup, faceHom_normalizedChartHom_awayι k a _ j _ (le_refl _),
    faceHom_refl_toRingHom_comp']

/-- The morphism `ν : X_{Σ_I} → Bl_I U_σ` lies over `U_σ`. -/
theorem normalizedToBlowup_blowupSchemeToSpec :
    normalizedToBlowup k hσ a ≫ blowupSchemeToSpec (monomialIdeal k a) =
      (monomialIdealFan hσ a).toricMorphism k (cone s) (monomialIdealFan_le hσ a) := by
  refine ((monomialIdealFan hσ a).openCover k).hom_ext _ _ fun ρ => ?_
  rw [(monomialIdealFan hσ a).openCover_f k ρ]
  refine (ι_normalizedToBlowup_assoc k hσ a ρ _).trans
    (Eq.trans ?_ ((monomialIdealFan hσ a).ι_toricMorphism k (cone s) _ ρ).symm)
  rw [blowupSchemeToSpec, Proj.awayι_toSpecZero_assoc, spec_map_comp_ofHom', spec_map_comp_ofHom']
  refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun g => ?_)
  change faceHom k (le_normalCone_monomialIdealFanIndex hσ a ρ)
      (normalizedChartHom k a (monomialIdealFanIndex hσ a ρ)
        (fromZeroRingHom (reesGrade (monomialIdeal k a))
          (Submonoid.powers (reesDegOne
            (single_mem_monomialIdeal k a (monomialIdealFanIndex hσ a ρ))))
          ⟨algebraMap _ (reesAlgebra (monomialIdeal k a)) g, algebraMap_mem_reesGrade_zero g⟩)) = _
  rw [normalizedChartHom_fromZeroRingHom_eq_faceHom k a _ (normalCone_le _), ← AlgHom.comp_apply,
    faceHom_comp]
  rfl

/-- The preimage under `ν : X_{Σ_I} → Bl_I U_σ` of the chart `D₊(χ^{a_j} t)` of the blowup is the chart `U_{τ_j}` of `X_{Σ_I}`. -/
theorem range_ι_normalCone_eq_preimage (j : Fin q) :
    Set.range ((monomialIdealFan hσ a).ι k ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩) =
      (normalizedToBlowup k hσ a ⁻¹ᵁ (Proj.awayι (reesGrade (monomialIdeal k a)) _
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos).opensRange :
          Set ((monomialIdealFan hσ a).toricVariety k)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    change normalizedToBlowup k hσ a ((monomialIdealFan hσ a).ι k _ y) ∈
      Set.range (Proj.awayι (reesGrade (monomialIdeal k a)) _
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos)
    rw [← Scheme.Hom.comp_apply, ι_normalCone_normalizedToBlowup, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · intro x hx
    obtain ⟨ρ, y, rfl⟩ := Fan.exists_ι_eq (monomialIdealFan hσ a) k x
    set c := monomialIdealFanIndex hσ a ρ
    have hc : (ρ : PointedCone ℝ (Fin r → ℝ)) ≤
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) c :=
      le_normalCone_monomialIdealFanIndex hσ a ρ
    -- The image of `y` in `Spec S_(χ^{a_c} t)` lies in the basic open set of `χ^{a_j}/χ^{a_c}`.
    have hmem : Spec.map (CommRingCat.ofHom ((faceHom k hc).toRingHom.comp
        (normalizedChartHom k a c))) y ∈ Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a c)) Nat.one_pos ⁻¹ᵁ
            Proj.basicOpen (reesGrade (monomialIdeal k a))
              (reesDegOne (single_mem_monomialIdeal k a j)) := by
      change Proj.awayι (reesGrade (monomialIdeal k a)) _
          (reesDegOne_mem (single_mem_monomialIdeal k a c)) Nat.one_pos
          (Spec.map (CommRingCat.ofHom ((faceHom k hc).toRingHom.comp
            (normalizedChartHom k a c))) y) ∈ Proj.basicOpen (reesGrade (monomialIdeal k a))
              (reesDegOne (single_mem_monomialIdeal k a j))
      rw [← Proj.opensRange_awayι (reesGrade (monomialIdeal k a))
        (reesDegOne (single_mem_monomialIdeal k a j))
        (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos,
        ← Scheme.Hom.comp_apply, ← ι_normalizedToBlowup, Scheme.Hom.comp_apply]
      exact hx
    rw [Proj.awayι_preimage_basicOpen (reesGrade (monomialIdeal k a))
      (reesDegOne_mem (single_mem_monomialIdeal k a c)) Nat.one_pos
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos] at hmem
    have hm : (a j : Fin r → ℤ) - (a c : Fin r → ℤ) ∈ monoid (ρ : PointedCone ℝ (Fin r → ℝ)) :=
      monoid_anti hc (sub_mem_monoid_normalCone a c j)
    have hy : y ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single
        (⟨_, hm⟩ : monoid (ρ : PointedCone ℝ (Fin r → ℝ))) (1 : k)) :
          Set (PrimeSpectrum (toricRing k (ρ : PointedCone ℝ (Fin r → ℝ))))) := by
      have h := (PrimeSpectrum.mem_basicOpen _ _).1 hmem
      change ((faceHom k hc).toRingHom.comp (normalizedChartHom k a c))
        (Away.isLocalizationElem (reesDegOne_mem (single_mem_monomialIdeal k a c))
          (reesDegOne_mem (single_mem_monomialIdeal k a j))) ∉ y.asIdeal at h
      change faceHom k hc (normalizedChartHom k a c (Away.isLocalizationElem
        (reesDegOne_mem (single_mem_monomialIdeal k a c))
          (reesDegOne_mem (single_mem_monomialIdeal k a j)))) ∉ y.asIdeal at h
      rw [normalizedChartHom_isLocalizationElem, faceHom_single] at h
      exact h
    -- So `y` comes from the chart of `ρ ∩ τ_j`, the face of `ρ` cut out by `a_j - a_c`.
    have hle : (ρ : PointedCone ℝ (Fin r → ℝ)) ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤ ρ := inf_le_left
    have hτ : ∀ u, u ∈ (ρ : PointedCone ℝ (Fin r → ℝ)) ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ↔
          u ∈ (ρ : PointedCone ℝ (Fin r → ℝ)) ∧
            toReal ((a j : Fin r → ℤ) - (a c : Fin r → ℤ)) ⬝ᵥ u = 0 := fun u => by
      rw [Submodule.mem_inf]
      constructor
      · rintro ⟨hu, huj⟩
        exact ⟨hu, ((mem_normalCone_inf_iff a c j u).1 (Submodule.mem_inf.2 ⟨hc hu, huj⟩)).2⟩
      · rintro ⟨hu, h0⟩
        exact ⟨hu, (Submodule.mem_inf.1 ((mem_normalCone_inf_iff a c j u).2 ⟨hc hu, h0⟩)).2⟩
    rw [← range_comap_faceHom ((monomialIdealFan hσ a).isRationalPolyhedral ρ) hm hτ hle] at hy
    obtain ⟨z, rfl⟩ := hy
    have hρj := (monomialIdealFan hσ a).inf_mem ρ.2 (normalCone_mem_monomialIdealFan hσ a j)
    have hj : (ρ : PointedCone ℝ (Fin r → ℝ)) ⊓
        normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j ≤
          normalCone (cone s) (fun l => (a l : Fin r → ℤ)) j := inf_le_right
    refine ⟨Spec.map (CommRingCat.ofHom (faceHom k hj).toRingHom) z, ?_⟩
    exact apply_apply_eq_of_comp_eq' (((monomialIdealFan hσ a).faceHom_comp_ι k
      (τ := ⟨_, hρj⟩) (σ := ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩) hj).trans
      ((monomialIdealFan hσ a).faceHom_comp_ι k (τ := ⟨_, hρj⟩) (σ := ρ) hle).symm) z

/-- Over the chart `D₊(χ^{a_j} t)` of the blowup, the morphism `ν : X_{Σ_I} → Bl_I U_σ` is a normalization. -/
theorem isNormalization_normalizedToBlowup_restrict [IsIntegrallyClosed k] (j : Fin q) :
    IsNormalization (normalizedToBlowup k hσ a ∣_ (Proj.awayι (reesGrade (monomialIdeal k a)) _
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos).opensRange) := by
  let D := (Proj.awayι (reesGrade (monomialIdeal k a)) _
    (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos).opensRange
  let e₁ := IsOpenImmersion.isoOfRangeEq
    ((monomialIdealFan hσ a).ι k ⟨_, normalCone_mem_monomialIdealFan hσ a j⟩)
    (normalizedToBlowup k hσ a ⁻¹ᵁ D).ι (by
      rw [Scheme.Opens.range_ι]
      exact range_ι_normalCone_eq_preimage k hσ a j)
  let e₂ := IsOpenImmersion.isoOfRangeEq (Proj.awayι (reesGrade (monomialIdeal k a)) _
    (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos) D.ι (by
      rw [Scheme.Opens.range_ι]
      rfl)
  have h : normalizedToBlowup k hσ a ∣_ D =
      e₁.inv ≫ Spec.map (CommRingCat.ofHom (normalizedChartHom k a j)) ≫ e₂.hom := by
    rw [Iso.eq_inv_comp, ← cancel_mono D.ι, Category.assoc, morphismRestrict_ι, Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
      ι_normalCone_normalizedToBlowup]
  rw [h]
  exact ((isNormalization_specMap_normalizedChartHom k a hσ j).comp_iso_hom e₂).iso_hom_comp
    e₁.symm

end Scheme

section Main

/-- **Proposition 6.4.6(2)**: let `k` be a Noetherian integrally closed domain, `σ` a toric cone and `I = (χ^{a_1}, ..., χ^{a_q})` a monomial ideal of `k[S_σ]`. Let `G` be the fan `Σ_I` of the faces of the cones `τ_j = {u ∈ σ : a_j(u) ≤ a_i(u) for all i}`. Then the toric morphism `X_{Σ_I} → U_σ` is the normalized blowup of `U_σ` along `I`. -/
theorem isNormalizedBlowup_toricMorphism_monomialIdeal {r : ℕ} (k : Type u) [CommRing k]
    [IsDomain k] [IsIntegrallyClosed k] [IsNoetherianRing k]
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) {q : ℕ} (a : Fin q → monoid σ)
    (G : Fan r) (hG : G.cones = normalFan σ (fun i => (a i : Fin r → ℤ)))
    (hGσ : ∀ τ ∈ G.cones, τ ≤ σ) :
    IsNormalizedBlowup (G.toricMorphism k σ hGσ)
      (specIdealSheaf (Ideal.span (Set.range fun i => AddMonoidAlgebra.single (a i) (1 : k)))) := by
  obtain ⟨⟨s, rfl⟩, -⟩ := id hσ
  obtain ⟨cones, isFan⟩ := G
  subst hG
  change IsNormalizedBlowup ((monomialIdealFan hσ a).toricMorphism k (cone s)
    (monomialIdealFan_le hσ a)) (specIdealSheaf (monomialIdeal k a))
  have : IsNoetherianRing (toricRing k (cone s)) := isNoetherianRing_toricRing k ⟨s, rfl⟩
  refine ⟨blowupScheme (monomialIdeal k a), blowupSchemeToSpec (monomialIdeal k a),
    normalizedToBlowup k hσ a, isBlowup_blowupSchemeToSpec _, ?_,
    normalizedToBlowup_blowupSchemeToSpec k hσ a⟩
  refine IsNormalization.of_iSup_eq_top (normalizedToBlowup k hσ a)
    (fun j => (Proj.awayι (reesGrade (monomialIdeal k a)) _
      (reesDegOne_mem (single_mem_monomialIdeal k a j)) Nat.one_pos).opensRange) ?_
    (isNormalization_normalizedToBlowup_restrict k hσ a)
  refine eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2
    ⟨(blowupMonomialCover k a).idx x, ?_⟩
  exact (blowupMonomialCover k a).covers x

end Main

end Toric

end Singularity
