/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Ideals with radical the maximal ideal descend along an etale local map

Let `φ : (R, m, κ) → (S, n, κ')` be a flat local homomorphism of local rings with `m S = n` and with a bijective map of residue fields `κ → κ'`. The main case is the map of local rings at a point of an etale map with trivial residue extension, for example the split step of the Galois descent (sub-target G7.2.1). This file proves:

* `R / m^N → S / n^N` is bijective for each `N` (`quotientMap_pow_bijective`, `quotientPowEquiv`);
* if `S` is noetherian, then `I ↦ I S` and `J ↦ φ⁻¹(J)` are inverse bijections between the ideals of `R` with radical `m` and the ideals of `S` with radical `n` (`radicalEqEquiv`).

The residue map `κ → κ'` is a ring map between fields, so it is injective. So the hypothesis that it is surjective is the hypothesis that it is bijective. The proofs do not use that `R` is noetherian. The surjectivity of `R / m^N → S / n^N` does not use flatness. Flatness gives the injectivity, because a flat local map is faithfully flat. `map_maximalIdeal_of_formallyUnramified` gives `m S = n` for an essentially etale local map, so the results apply to such maps (`quotientMap_pow_bijective_of_formallyUnramified`, `radicalEqEquivOfFormallyUnramified`).

The statement in note 32 also says that the blow-ups of corresponding ideals correspond. That part is not in this file.

* Target: G7, sub-target G7.2.1.
* Handbook: not yet in the handbook. It is planned for Volume 9, Sections 14.13 and 14.20 (tamnd/singularity-handbook#1279).
* Status: proved, with no hypothesis beyond the statement.
* Source: note 32 (the ground field step), Lemma 3.4; issue #1290; tracking issue #1238.

## Main results

* `exists_sub_mem_pow`: each element of `S` is congruent modulo `n^N` to the image of an element of `R`.
* `map_maximalIdeal_pow`, `comap_maximalIdeal_pow`: `m^N S = n^N` and `φ⁻¹(n^N) = m^N`.
* `quotientMap_pow_bijective`, `quotientPowEquiv`: `R / m^N ≅ S / n^N`.
* `radical_map_eq`, `radical_comap_eq`, `comap_map_eq`, `map_comap_eq`, `radicalEqEquiv`: the bijection of the ideals with radical the maximal ideal.
-/

namespace Singularity.General.G7GroundField

open IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- If the residue map is surjective, then each element of `S` is congruent modulo the maximal ideal to the image of an element of `R`. -/
theorem exists_sub_mem_maximalIdeal
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) (y : S) :
    ∃ r : R, y - algebraMap R S r ∈ maximalIdeal S := by
  obtain ⟨a, ha⟩ := hk (residue S y)
  obtain ⟨r, rfl⟩ := residue_surjective a
  rw [ResidueField.map_residue] at ha
  refine ⟨r, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, ha, sub_self]

omit [IsLocalHom (algebraMap R S)] in
/-- `m^N S = n^N` when `m S = n`. -/
theorem map_maximalIdeal_pow
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (N : ℕ) :
    ((maximalIdeal R) ^ N).map (algebraMap R S) = maximalIdeal S ^ N := by
  rw [Ideal.map_pow, hm]

/-- The induction step for `exists_sub_mem_pow`: each element of `m^N S` is congruent modulo `n^(N+1)` to the image of an element of `m^N`. -/
theorem exists_sub_mem_pow_succ_of_mem_map
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) {z : S}
    (hz : z ∈ ((maximalIdeal R) ^ N).map (algebraMap R S)) :
    ∃ r ∈ maximalIdeal R ^ N, z - algebraMap R S r ∈ maximalIdeal S ^ (N + 1) := by
  have hle : ((maximalIdeal R) ^ N).map (algebraMap R S) ≤ maximalIdeal S ^ N :=
    (map_maximalIdeal_pow hm N).le
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨r, hr, by simp⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨r, hr, h⟩ := ihx
    obtain ⟨s, hs, h'⟩ := ihy
    refine ⟨r + s, add_mem hr hs, ?_⟩
    have h2 := add_mem h h'
    rw [map_add]
    convert h2 using 1
    ring
  | smul a x hx ihx =>
    obtain ⟨r, hr, h⟩ := ihx
    obtain ⟨b, hb⟩ := exists_sub_mem_maximalIdeal hk a
    refine ⟨b * r, Ideal.mul_mem_left _ b hr, ?_⟩
    have h1 : (a - algebraMap R S b) * x ∈ maximalIdeal S ^ (N + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb (hle hx)
    have h2 : algebraMap R S b * (x - algebraMap R S r) ∈ maximalIdeal S ^ (N + 1) :=
      Ideal.mul_mem_left _ _ h
    have h3 := add_mem h1 h2
    rw [smul_eq_mul, map_mul]
    convert h3 using 1
    ring

/-- If `m S = n` and the residue map is surjective, then each element of `S` is congruent modulo `n^N` to the image of an element of `R`. So `R → S / n^N` is surjective. -/
theorem exists_sub_mem_pow
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) (y : S) :
    ∃ r : R, y - algebraMap R S r ∈ maximalIdeal S ^ N := by
  induction N generalizing y with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨r, hr⟩ := ih y
    rw [← map_maximalIdeal_pow hm] at hr
    obtain ⟨r', -, hr'⟩ := exists_sub_mem_pow_succ_of_mem_map hm hk N hr
    refine ⟨r + r', ?_⟩
    rw [map_add, ← sub_sub]
    exact hr'

/-- `φ⁻¹(n^N) = m^N` for a flat local map with `m S = n`. This uses that a flat local map is faithfully flat. -/
theorem comap_maximalIdeal_pow [Module.Flat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (N : ℕ) :
    (maximalIdeal S ^ N).comap (algebraMap R S) = maximalIdeal R ^ N := by
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← map_maximalIdeal_pow hm, Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- Note 32, Lemma 3.4, first claim: for a flat local map `φ : R → S` with `m S = n` and a surjective (so bijective) residue map, the map `R / m^N → S / n^N` is bijective for each `N`. -/
theorem quotientMap_pow_bijective [Module.Flat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal S ^ N) (algebraMap R S)
      (comap_maximalIdeal_pow hm N).ge) := by
  refine ⟨Ideal.quotientMap_injective' (comap_maximalIdeal_pow hm N).le, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr⟩ := exists_sub_mem_pow hm hk N y
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem hr

/-- The ring isomorphism `R / m^N ≃ S / n^N` of `quotientMap_pow_bijective`. -/
noncomputable def quotientPowEquiv [Module.Flat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) :
    R ⧸ maximalIdeal R ^ N ≃+* S ⧸ maximalIdeal S ^ N :=
  RingEquiv.ofBijective _ (quotientMap_pow_bijective hm hk N)

omit [IsLocalHom (algebraMap R S)] in
/-- If `I` has radical `m` and `m S = n`, then `I S` has radical `n`. -/
theorem radical_map_eq
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) {I : Ideal R}
    (hI : I.radical = maximalIdeal R) :
    (I.map (algebraMap R S)).radical = maximalIdeal S := by
  apply le_antisymm
  · have h1 : I.map (algebraMap R S) ≤ maximalIdeal S := by
      rw [← hm]
      exact Ideal.map_mono (Ideal.le_radical.trans hI.le)
    calc (I.map (algebraMap R S)).radical ≤ (maximalIdeal S).radical := Ideal.radical_mono h1
      _ = maximalIdeal S := (maximalIdeal.isMaximal S).isPrime.radical
  · rw [← hm, ← hI]
    exact Ideal.map_radical_le (algebraMap R S)

/-- If `J` has radical `n`, then `φ⁻¹(J)` has radical `m`, for each local map `φ`. -/
theorem radical_comap_eq {J : Ideal S} (hJ : J.radical = maximalIdeal S) :
    (J.comap (algebraMap R S)).radical = maximalIdeal R := by
  rw [← Ideal.comap_radical, hJ, maximalIdeal_comap]

/-- `φ⁻¹(I S) = I` for each ideal `I` of `R`, for a flat local map. -/
theorem comap_map_eq [Module.Flat R S] (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

/-- If `S` is noetherian, `m S = n`, the residue map is surjective and `J` has radical `n`, then `φ⁻¹(J) S = J`. -/
theorem map_comap_eq [IsNoetherianRing S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) {J : Ideal S}
    (hJ : J.radical = maximalIdeal S) :
    (J.comap (algebraMap R S)).map (algebraMap R S) = J := by
  refine le_antisymm Ideal.map_comap_le fun y hy => ?_
  have hfg : J.radical.FG := by
    rw [hJ]
    exact IsNoetherian.noetherian _
  obtain ⟨N, hN⟩ := Ideal.exists_radical_pow_le_of_fg J hfg
  rw [hJ] at hN
  obtain ⟨r, hr⟩ := exists_sub_mem_pow hm hk N y
  have hmN : maximalIdeal R ^ N ≤ J.comap (algebraMap R S) := by
    rw [← Ideal.map_le_iff_le_comap, map_maximalIdeal_pow hm]
    exact hN
  have hrJ : r ∈ J.comap (algebraMap R S) := by
    rw [Ideal.mem_comap]
    have h := J.sub_mem hy (hN hr)
    rwa [sub_sub_cancel] at h
  have h1 : algebraMap R S r ∈ (J.comap (algebraMap R S)).map (algebraMap R S) :=
    Ideal.mem_map_of_mem _ hrJ
  have h2 : y - algebraMap R S r ∈ (J.comap (algebraMap R S)).map (algebraMap R S) := by
    refine Ideal.map_mono hmN ?_
    rw [map_maximalIdeal_pow hm]
    exact hr
  have h3 := add_mem h2 h1
  rwa [sub_add_cancel] at h3

/-- Note 32, Lemma 3.4, second claim: for a flat local map `φ : R → S` with `S` noetherian, `m S = n` and a surjective (so bijective) residue map, `I ↦ I S` and `J ↦ φ⁻¹(J)` are inverse bijections between the ideals of `R` with radical `m` and the ideals of `S` with radical `n`. -/
noncomputable def radicalEqEquiv [Module.Flat R S] [IsNoetherianRing S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) :
    {I : Ideal R // I.radical = maximalIdeal R} ≃ {J : Ideal S // J.radical = maximalIdeal S} where
  toFun I := ⟨I.1.map (algebraMap R S), radical_map_eq hm I.2⟩
  invFun J := ⟨J.1.comap (algebraMap R S), radical_comap_eq J.2⟩
  left_inv I := Subtype.ext (comap_map_eq I.1)
  right_inv J := Subtype.ext (map_comap_eq hm hk J.2)

@[simp]
theorem radicalEqEquiv_apply_coe [Module.Flat R S] [IsNoetherianRing S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S)))
    (I : {I : Ideal R // I.radical = maximalIdeal R}) :
    (radicalEqEquiv hm hk I : Ideal S) = I.1.map (algebraMap R S) :=
  rfl

@[simp]
theorem radicalEqEquiv_symm_apply_coe [Module.Flat R S] [IsNoetherianRing S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map (algebraMap R S)))
    (J : {J : Ideal S // J.radical = maximalIdeal S}) :
    ((radicalEqEquiv hm hk).symm J : Ideal R) = J.1.comap (algebraMap R S) :=
  rfl

section Etale

/-- For an essentially etale local map, `m S = n`. Only the formally unramified part and the essential finite type are used. This is [Stacks, Tag 00UW, (1)], as `Algebra.FormallyUnramified.map_maximalIdeal` in Mathlib. -/
theorem map_maximalIdeal_of_formallyUnramified [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] :
    (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
  Algebra.FormallyUnramified.map_maximalIdeal

/-- `quotientMap_pow_bijective` for an essentially etale local map (flat, formally unramified and essentially of finite type) with a surjective residue map. -/
theorem quotientMap_pow_bijective_of_formallyUnramified [Module.Flat R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal S ^ N) (algebraMap R S)
      (comap_maximalIdeal_pow map_maximalIdeal_of_formallyUnramified N).ge) :=
  quotientMap_pow_bijective map_maximalIdeal_of_formallyUnramified hk N

/-- `radicalEqEquiv` for an essentially etale local map with a surjective residue map and a noetherian target. -/
noncomputable def radicalEqEquivOfFormallyUnramified [Module.Flat R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [IsNoetherianRing S]
    (hk : Function.Surjective (ResidueField.map (algebraMap R S))) :
    {I : Ideal R // I.radical = maximalIdeal R} ≃ {J : Ideal S // J.radical = maximalIdeal S} :=
  radicalEqEquiv map_maximalIdeal_of_formallyUnramified hk

end Etale

end Singularity.General.G7GroundField
