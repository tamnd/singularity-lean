/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Transfer

/-!
# The polynomial extension of a state

This file is a step to Target T4 of the milestone S12 (issue #676). It proves Volume 9, Lemma 3.45.17 of the handbook for one variable. Let `E ⊆ L` be fields over `k`, let `W` be a valuation subring of `L`, and let `t ∈ L` be transcendental over `E` with `L = E(t)` and `w(t) < 1`. Let `(A, D)` be a state of `E` for `W ∩ E`. Then the localization `R = A[t]_(𝔪, t)` gives a state `(R, D ∪ {t})` of `L` for `W`, and `A ⊆ R`.

## The proof

The ring map `φ : A[X] → L` with `X ↦ t` is injective, because `t` is transcendental. Let `Q` be the center of `W` on `A[X]`. It lies over the maximal ideal of `A`, and `X ∈ Q` because `w(t) < 1`. The ring `R` is `Singularity.centerSubring W φ(A[X])`. It is the localization of `A[X]` at `Q`. The lemma `Singularity.isPart_polynomial_of_isRegularSystemOfParameters` shows that the image of `D` together with `X` is part of a regular system of parameters of `A[X]_Q`. So `R` is a regular local ring, and `D ∪ {t}` is part of a regular system of parameters of `R`. The other parts of the state come as in `Singularity.T2Transfer.exists_isState_of_isEtaleGenerator`.

## Main results

* `Singularity.IsState.mono`: a state stays a state for a smaller set of parameters.
* `Singularity.PolynomialState.exists_isState_polynomial`: the polynomial extension of a state (Lemma 3.45.17 for one variable).

## What is not proved

* The file treats one variable. The case of `s` variables follows by induction, one variable at a time, and `Singularity.CompletionPrinciple` uses it in this way.
* The file does not prove the formula `dim R = dim A + 1` of Lemma 3.45.17. The proof of the property M does not use it.

## References

* The handbook, Volume 9, Section 3.45, Lemma 3.45.17 and Definition 3.45.2.
-/

open Polynomial IsLocalRing Classical

namespace Singularity

section Rules

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
  {A : Subalgebra k F}

/-- A state stays a state when we remove some of its parameters. -/
theorem IsState.mono {D D' : Finset A} (h : IsState V A D) (hD : D' ⊆ D) : IsState V A D' := by
  obtain ⟨hreg, hfin, hfrac, hAV, hdom, hpart⟩ := h
  exact ⟨hreg, hfin, hfrac, hAV, hdom, hpart.mono hD⟩

end Rules

namespace PolynomialState

section Chart

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] {W : ValuationSubring L}

/-- **The polynomial extension of a state** (Volume 9, Lemma 3.45.17 of the handbook, for one variable). Let `t ∈ L` be transcendental over `E`, such that each element of `L` is a quotient of two polynomials in `t` over `E`, and `w(t) < 1`. Let `(A, D)` be a state of `E` for `W ∩ E`. Then there are a state `(R, D')` of `L` for `W` and a ring map `ι : A → R` over `L` with `t ∈ R` and `D' = ι(D) ∪ {t}`. The ring `R` is the localization of `A[t]` at the center of `W`. -/
theorem exists_isState_polynomial {t : L} (ht : Transcendental E t)
    (hgen : ∀ z : L, ∃ p q : E[X], z = aeval t p / aeval t q) (htv : W.valuation t < 1)
    {A : Subalgebra k E} {D : Finset A} (hA : IsState (W.comap (algebraMap E L)) A D) :
    ∃ (R : Subalgebra k L) (ι : A →+* R) (htR : t ∈ R),
      (∀ a : A, (ι a : L) = algebraMap E L a) ∧ IsState W R (insert ⟨t, htR⟩ (D.image ι)) := by
  obtain ⟨hreg, hfin, hfrac, hAV, hdom, hpart⟩ := hA
  let ι₀ : A →+* L := (algebraMap E L).comp (algebraMap A E)
  have hev : ∀ r : A[X], r.eval₂ ι₀ t = aeval t (r.map (algebraMap A E)) := by
    intro r
    rw [aeval_def, eval₂_map]
  let φ : A[X] →+* L := eval₂RingHom ι₀ t
  have hφ : ∀ r : A[X], φ r = r.eval₂ ι₀ t := fun r => rfl
  have hinj0 : Function.Injective (algebraMap A E) := Subtype.val_injective
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    rw [hφ, hev] at hr
    by_contra hne
    exact ht ⟨r.map (algebraMap A E), by rwa [Ne, Polynomial.map_eq_zero_iff hinj0], hr⟩
  have htW : t ∈ W := (W.valuation_le_one_iff t).mp htv.le
  have hφV : ∀ r, φ r ∈ W := by
    intro r
    rw [hφ, eval₂_eq_sum_range]
    exact Subring.sum_mem W.toSubring fun i _ =>
      Subring.mul_mem _ (hAV (r.coeff i)) (Subring.pow_mem _ htW _)
  -- The center `Q` of `W` on `A[X]`. It lies over the maximal ideal of `A`, and `X ∈ Q`.
  set Q : Ideal A[X] := (maximalIdeal W).comap (φ.codRestrict W hφV) with hQ
  have hmemQ : ∀ r, r ∈ Q ↔ W.valuation (φ r) < 1 := fun r =>
    W.valuation_lt_one_iff ⟨φ r, hφV r⟩
  have hcomap : Q.comap C = maximalIdeal A := by
    ext a
    rw [Ideal.mem_comap, hmemQ, hφ, eval₂_C, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hab : ι₀ a * ι₀ b = 1 := by rw [← map_mul, hb, map_one]
      exact absurd (valuation_eq_one_of_mul_eq_one (V := W) (hAV a) (hAV b) hab) h.ne
    · intro hu
      exact (valuation_comap_lt_one_iff W (algebraMap E L) _).mp (hdom a hu)
  have hXQ : X ∈ Q := by
    rw [hmemQ, hφ, eval₂_X]
    exact htv
  -- The ring `R`: the localization of `A[t]` at the center of `W`.
  let R : Subalgebra k L :=
    { centerSubring W φ.range with
      algebraMap_mem' := fun c => le_centerSubring _ ⟨C (algebraMap k A c), by
        rw [hφ, eval₂_C]
        exact (IsScalarTower.algebraMap_apply k E L c).symm⟩ }
  have hmemR : ∀ x : L, x ∈ R ↔ x ∈ centerSubring W φ.range := fun x => Iff.rfl
  have hφR : ∀ r, φ r ∈ R := fun r => le_centerSubring _ ⟨r, rfl⟩
  -- `L` is the fraction field of `R`.
  have hkey : ∀ (r : E[X]) (r' : A[X]) (c : A), r'.map (algebraMap A E) = c • r →
      r'.eval₂ ι₀ t = ι₀ c * aeval t r := by
    intro r r' c h
    rw [hev, h, Subalgebra.smul_def, map_smul, Algebra.smul_def]
    rfl
  have hι₀ : ∀ c : A, c ∈ nonZeroDivisors A → ι₀ c ≠ 0 := fun c hc h0 =>
    nonZeroDivisors.ne_zero hc (Subtype.ext ((map_eq_zero_iff _ (algebraMap E L).injective).mp h0))
  have hfracR : IsFractionRing R L := by
    refine IsFractionRing.of_field R L fun z => ?_
    obtain ⟨p, q, rfl⟩ := hgen z
    obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
    obtain ⟨b', hbM', hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
    set p' := IsLocalization.integerNormalization (nonZeroDivisors A) p
    set q' := IsLocalization.integerNormalization (nonZeroDivisors A) q
    refine ⟨⟨φ (p' * C b'), hφR _⟩, ⟨φ (q' * C b), hφR _⟩, ?_⟩
    change aeval t p / aeval t q = φ (p' * C b') / φ (q' * C b)
    rw [map_mul, map_mul, hφ, hφ, hφ, hφ, hkey p p' b hb, hkey q q' b' hb', eval₂_C, eval₂_C]
    have e1 : ι₀ b * aeval t p * ι₀ b' = aeval t p * (ι₀ b * ι₀ b') := by ring
    have e2 : ι₀ b' * aeval t q * ι₀ b = aeval t q * (ι₀ b * ι₀ b') := by ring
    rw [e1, e2, mul_div_mul_right _ _ (mul_ne_zero (hι₀ b hbM) (hι₀ b' hbM'))]
  let j : A[X] →+* R := φ.codRestrict R hφR
  let _ : Algebra A[X] R := j.toAlgebra
  have hrangeV : φ.range ≤ W.toSubring := by
    rintro y ⟨y', rfl⟩
    exact hφV y'
  have hRV : ∀ x ∈ R, x ∈ W := fun x hx => centerSubring_le_toSubring hrangeV hx
  have hRinv : ∀ x ∈ R, W.valuation x = 1 → x⁻¹ ∈ R := fun x hx hx1 =>
    inv_mem_centerSubring hx hx1
  -- `R` is the localization of `A[X]` at `Q`.
  have hloc : IsLocalization Q.primeCompl R := by
    refine (isLocalization_iff Q.primeCompl R).mpr ⟨fun a => ?_, fun w => ?_,
      fun {a b} hab => ⟨1, ?_⟩⟩
    · have ha1 : W.valuation (φ a) = 1 := by
        have h2 := a.2
        rw [Ideal.mem_primeCompl_iff, hmemQ] at h2
        exact le_antisymm (W.valuation_le_one ⟨_, hφV a⟩) (not_lt.mp h2)
      have ha0 : φ a ≠ 0 := fun h0 => by
        rw [h0, map_zero] at ha1
        exact zero_ne_one ha1
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hRinv _ (hφR a) ha1⟩, Subtype.ext ?_⟩
      change φ a * (φ a)⁻¹ = 1
      exact mul_inv_cancel₀ ha0
    · obtain ⟨b, hb, c, hc, hc1, hz⟩ := mem_centerSubring.mp ((hmemR _).mp w.2)
      obtain ⟨b', rfl⟩ := RingHom.mem_range.mp hb
      obtain ⟨c', rfl⟩ := RingHom.mem_range.mp hc
      have hcq : c' ∈ Q.primeCompl := by
        rw [Ideal.mem_primeCompl_iff, hmemQ, hc1]
        exact lt_irrefl _
      exact ⟨(b', ⟨c', hcq⟩), Subtype.ext hz⟩
    · have hab' : φ a = φ b := congrArg (fun t : R => (t : L)) hab
      rw [hφinj hab']
  let e : Localization.AtPrime Q ≃ₐ[A[X]] R :=
    IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) R
  -- The map `ι : A → R` and the element `t` of `R`.
  let ι : A →+* R := j.comp C
  have hι : ∀ a : A, (ι a : L) = algebraMap E L a := by
    intro a
    change φ (C a) = _
    rw [hφ, eval₂_C]
    rfl
  have heι : ∀ a : A, e (algebraMap A[X] (Localization.AtPrime Q) (C a)) = ι a := by
    intro a
    rw [e.commutes]
    rfl
  have htR : t ∈ R := by
    have := hφR X
    rwa [hφ, eval₂_X] at this
  have heX : e (algebraMap A[X] (Localization.AtPrime Q) X) = ⟨t, htR⟩ := by
    rw [e.commutes]
    refine Subtype.ext ?_
    change φ X = t
    rw [hφ, eval₂_X]
  -- The parameters.
  obtain ⟨s, hds, hrs⟩ := hpart
  have hpartB := (isPart_polynomial_of_isRegularSystemOfParameters
    (B := Localization.AtPrime Q) hds hrs hcomap).2 hXQ
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hregB : IsRegularLocalRing (Localization.AtPrime Q) := by
    obtain ⟨s', -, hrs'⟩ := hpartB
    exact isRegularLocalRing_of_isRegularSystemOfParameters hrs'
  have hregR : IsRegularLocalRing R :=
    IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Q) e.toRingEquiv
  have himg : (D.image (fun r => algebraMap A[X] (Localization.AtPrime Q) (C r)) ∪
      {algebraMap A[X] (Localization.AtPrime Q) X}).image e.toRingEquiv =
      insert ⟨t, htR⟩ (D.image ι) := by
    rw [Finset.image_union, Finset.image_singleton, Finset.image_image, Finset.union_comm,
      ← Finset.insert_eq]
    congr 1
    refine Finset.image_congr fun a _ => ?_
    exact heι a
  have hpartR : IsPartOfRegularSystemOfParameters (insert ⟨t, htR⟩ (D.image ι)) := by
    rw [← himg]
    convert hpartB.map e.toRingEquiv
  -- `R` is essentially of finite type over `k`.
  have hscalar : IsScalarTower k A[X] R := by
    refine IsScalarTower.of_algebraMap_eq fun c => Subtype.ext ?_
    change algebraMap k L c = φ (algebraMap k A[X] c)
    rw [Polynomial.algebraMap_apply, hφ, eval₂_C]
    exact IsScalarTower.algebraMap_apply k E L c
  have hfinR : Algebra.EssFiniteType k R := by
    have : Algebra.EssFiniteType k A[X] := Algebra.EssFiniteType.comp k A A[X]
    have : Algebra.EssFiniteType A[X] R := .of_isLocalization R Q.primeCompl
    exact Algebra.EssFiniteType.comp k A[X] R
  refine ⟨R, ι, htR, hι, ⟨hregR, hfinR, hfracR, fun a => hRV a a.2, fun a ha => ?_, hpartR⟩⟩
  refine lt_of_le_of_ne ((W.valuation_le_one_iff _).mpr (hRV a a.2)) fun ha1 => ha ?_
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hRinv a a.2 ha1⟩, Subtype.ext ?_⟩
  have ha0 : (a : L) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at ha1
    exact zero_ne_one ha1
  change (a : L) * (a : L)⁻¹ = 1
  exact mul_inv_cancel₀ ha0

end Chart

end PolynomialState

end Singularity
