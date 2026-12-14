/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The truncations of a local ring along a flat local map

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes the commutative algebra of Theorem 14.38.3, parts 3 and 4, of Volume 9, Section 14.38 of the handbook, the split descent at the center.

Let `f : R → S` be a local homomorphism of local rings. We write `𝔪` and `𝔪'` for the maximal ideals. We say that `f` has the residue condition if `𝔪 S = 𝔪'` and the map of residue fields `R/𝔪 → S/𝔪'` is surjective. In the handbook, `R` is the local ring of an affine model `A` at the center of `ν`, `S` is the local ring of `A[k₁]` at the center of `ν₁`, and part 2 of Theorem 14.38.3 gives that `R → S` is flat and local with the residue condition.

## Main results

* `truncationMap f N`: the map `R/𝔪^N → S/𝔪'^N` that a local homomorphism `f` induces.
* `exists_sub_mem_pow`: under the residue condition, for each `s ∈ S` and each `N` there is an `r ∈ R` with `s - f r ∈ 𝔪'^N`. So `truncationMap_surjective`: the map `R/𝔪^N → S/𝔪'^N` is surjective. No flatness is needed.
* `map_comap_of_pow_le`: under the residue condition, `(J ∩ R) S = J` for each ideal `J` of `S` that contains a power of `𝔪'`. No flatness is needed.
* Now let `S` be a flat `R`-algebra with `algebraMap R S` local.
  * `comap_map_eq`: `I S ∩ R = I` for each ideal `I` of `R` [Mat, Theorem 7.5].
  * `truncationMap_bijective` and `truncationEquiv`: under the residue condition, `R/𝔪^N → S/𝔪'^N` is bijective for each `N`, so it is a ring isomorphism (Theorem 14.38.3, part 3).
  * `punctualOrderIso`: under the residue condition, `I ↦ I S` is an order isomorphism from the ideals of `R` that contain a power of `𝔪` onto the ideals of `S` that contain a power of `𝔪'`, with the inverse `J ↦ J ∩ R` (Theorem 14.38.3, part 4, first claim).
  * `quotientMap_map_bijective`: under the residue condition, `R/I → S/I S` is bijective for each ideal `I` of `R` that contains a power of `𝔪` (Theorem 14.38.3, part 4, second claim).

## The proof

Surjectivity is proved by induction on `N`. The case `N = 1` is the residue condition. For the step, let `t ∈ 𝔪'^k = 𝔪^k S`. We show by induction on the generators that `t - f r ∈ 𝔪'^(k+1)` for some `r ∈ 𝔪^k`. For a product `s t` we write `s = f c + u` with `u ∈ 𝔪'`, and then `s t - f (c r) = s (t - f r) + u f r`, with `u f r ∈ 𝔪' 𝔪'^k`. Injectivity uses that a flat local homomorphism of local rings is faithfully flat, so `𝔪'^N ∩ R = 𝔪^N S ∩ R = 𝔪^N`. The handbook proves surjectivity by a count of lengths. The argument here is elementary and needs no finiteness.

## Differences from the handbook

* The rings `R` and `S` are abstract local rings, and the hypotheses are flatness, `𝔪 S = 𝔪'` and the surjectivity of the map of residue fields. In the handbook these are part 2 of Theorem 14.38.3, which is not in Lean. Parts 1 and 2 of Theorem 14.38.3 are not in Lean.
* The isomorphism of the completions in part 3 is not in Lean.
* This does not prove the split descent, kernel G, kernel K3, kernel P or T0.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989, Theorem 7.5.
* Volume 9, Section 14.38 of the handbook.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity.T0SplitTruncation

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-! ### Surjectivity -/

section Surjective

variable (f : R →+* S)

/-- A local homomorphism maps `𝔪^N` into `𝔪'^N`. -/
theorem pow_le_comap_pow [IsLocalHom f] (N : ℕ) :
    maximalIdeal R ^ N ≤ (maximalIdeal S ^ N).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (map_maximalIdeal_le f) N

/-- The map `R/𝔪^N → S/𝔪'^N` that a local homomorphism `f` induces. -/
noncomputable def truncationMap [IsLocalHom f] (N : ℕ) :
    R ⧸ maximalIdeal R ^ N →+* S ⧸ maximalIdeal S ^ N :=
  Ideal.quotientMap _ f (pow_le_comap_pow f N)

@[simp]
theorem truncationMap_mk [IsLocalHom f] (N : ℕ) (r : R) :
    truncationMap f N (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (f r) :=
  Ideal.quotientMap_mk

/-- If the map of residue fields is surjective, then each `s ∈ S` is `f r` modulo `𝔪'`. -/
theorem exists_sub_mem_maximalIdeal [IsLocalHom f]
    (hres : Function.Surjective (ResidueField.map f)) (s : S) :
    ∃ r : R, s - f r ∈ maximalIdeal S := by
  obtain ⟨x, hx⟩ := hres (residue S s)
  obtain ⟨r, rfl⟩ := residue_surjective x
  refine ⟨r, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, ← ResidueField.map_residue, hx, sub_self]

/-- The step of the induction: under the residue condition, each `t ∈ 𝔪'^k` is `f r` modulo
`𝔪'^(k+1)` for some `r ∈ 𝔪^k`. -/
theorem exists_sub_mem_pow_succ (hm : (maximalIdeal R).map f = maximalIdeal S)
    (h1 : ∀ s : S, ∃ r : R, s - f r ∈ maximalIdeal S) (k : ℕ) {t : S}
    (ht : t ∈ maximalIdeal S ^ k) :
    ∃ r ∈ maximalIdeal R ^ k, t - f r ∈ maximalIdeal S ^ (k + 1) := by
  rw [← hm, ← Ideal.map_pow] at ht
  have ht' : t ∈ Submodule.span S (f '' (maximalIdeal R ^ k : Ideal R)) := ht
  clear ht
  induction ht' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, by simp⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a + b, add_mem ha hb, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hxa hyb
  | smul s x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨c, hc⟩ := h1 s
    refine ⟨c * a, Ideal.mul_mem_left _ _ ha, ?_⟩
    have e : s • x - f (c * a) = s * (x - f a) + (s - f c) * f a := by
      rw [smul_eq_mul, map_mul]; ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ hxa) ?_
    rw [pow_succ']
    refine Ideal.mul_mem_mul hc ?_
    rw [← hm, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f ha

/-- Under the residue condition, each `s ∈ S` is `f r` modulo `𝔪'^N`, for each `N`. -/
theorem exists_sub_mem_pow [IsLocalHom f] (hm : (maximalIdeal R).map f = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map f)) (N : ℕ) (s : S) :
    ∃ r : R, s - f r ∈ maximalIdeal S ^ N := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨a, -, ha⟩ :=
      exists_sub_mem_pow_succ f hm (exists_sub_mem_maximalIdeal f hres) k hr
    exact ⟨r + a, by rwa [map_add, ← sub_sub]⟩

/-- Theorem 14.38.3, part 3, surjectivity: under the residue condition, the map
`R/𝔪^N → S/𝔪'^N` is surjective. No flatness is needed. -/
theorem truncationMap_surjective [IsLocalHom f] (hm : (maximalIdeal R).map f = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map f)) (N : ℕ) :
    Function.Surjective (truncationMap f N) := by
  intro x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, hr⟩ := exists_sub_mem_pow f hm hres N s
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  rw [truncationMap_mk, Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem hr

/-- Under the residue condition, `𝔪'^N ⊆ (J ∩ R) S` for each ideal `J` of `S` with
`𝔪'^N ⊆ J`. -/
theorem pow_le_map_comap [IsLocalHom f] (hm : (maximalIdeal R).map f = maximalIdeal S)
    {J : Ideal S} {N : ℕ} (hJ : maximalIdeal S ^ N ≤ J) :
    maximalIdeal S ^ N ≤ (J.comap f).map f := by
  rw [← hm, ← Ideal.map_pow]
  exact Ideal.map_mono ((pow_le_comap_pow f N).trans (Ideal.comap_mono hJ))

/-- Theorem 14.38.3, part 4: under the residue condition, `(J ∩ R) S = J` for each ideal `J`
of `S` that contains a power of `𝔪'`. No flatness is needed. -/
theorem map_comap_of_pow_le [IsLocalHom f] (hm : (maximalIdeal R).map f = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map f)) {J : Ideal S} {N : ℕ}
    (hJ : maximalIdeal S ^ N ≤ J) : (J.comap f).map f = J := by
  refine le_antisymm Ideal.map_comap_le fun x hx => ?_
  obtain ⟨r, hr⟩ := exists_sub_mem_pow f hm hres N x
  have hrJ : f r ∈ J := by simpa using J.sub_mem hx (hJ hr)
  simpa using add_mem (pow_le_map_comap f hm hJ hr) (Ideal.mem_map_of_mem f hrJ)

end Surjective

/-! ### The flat case -/

section Flat

variable [Algebra R S] [Module.Flat R S] [IsLocalHom (algebraMap R S)]

variable (R S) in
/-- A flat local homomorphism of local rings is faithfully flat. -/
theorem faithfullyFlat : Module.FaithfullyFlat R S :=
  .of_flat_of_isLocalHom

/-- [Mat, Theorem 7.5]: `I S ∩ R = I` for each ideal `I` of `R`. -/
theorem comap_map_eq (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
  have := faithfullyFlat R S
  exact I.comap_map_eq_self_of_faithfullyFlat

/-- Under `𝔪 S = 𝔪'`, we have `𝔪'^N ∩ R = 𝔪^N`. -/
theorem comap_pow_eq (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (N : ℕ) :
    (maximalIdeal S ^ N).comap (algebraMap R S) = maximalIdeal R ^ N := by
  rw [← hm, ← Ideal.map_pow, comap_map_eq]

/-- Theorem 14.38.3, part 3: if `S` is flat over `R`, `algebraMap R S` is local, `𝔪 S = 𝔪'`
and the map of residue fields is surjective, then `R/𝔪^N → S/𝔪'^N` is bijective for each
`N`. -/
theorem truncationMap_bijective (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) :
    Function.Bijective (truncationMap (algebraMap R S) N) :=
  ⟨Ideal.quotientMap_injective' (comap_pow_eq hm N).le,
    truncationMap_surjective _ hm hres N⟩

/-- Theorem 14.38.3, part 3: the ring isomorphism `R/𝔪^N ≃ S/𝔪'^N`. -/
noncomputable def truncationEquiv
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) :
    R ⧸ maximalIdeal R ^ N ≃+* S ⧸ maximalIdeal S ^ N :=
  RingEquiv.ofBijective (truncationMap (algebraMap R S) N) (truncationMap_bijective hm hres N)

@[simp]
theorem truncationEquiv_mk (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map (algebraMap R S))) (N : ℕ) (r : R) :
    truncationEquiv hm hres N (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap R S r) :=
  truncationMap_mk _ N r

/-- Theorem 14.38.3, part 4: under the hypotheses of `truncationMap_bijective`, `I ↦ I S` is
an order isomorphism from the ideals of `R` that contain a power of `𝔪` onto the ideals of `S`
that contain a power of `𝔪'`. Its inverse is `J ↦ J ∩ R`. -/
noncomputable def punctualOrderIso
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map (algebraMap R S))) :
    {I : Ideal R // ∃ N : ℕ, maximalIdeal R ^ N ≤ I} ≃o
      {J : Ideal S // ∃ N : ℕ, maximalIdeal S ^ N ≤ J} where
  toFun I := ⟨I.1.map (algebraMap R S), by
    obtain ⟨N, hN⟩ := I.2
    exact ⟨N, by rw [← hm, ← Ideal.map_pow]; exact Ideal.map_mono hN⟩⟩
  invFun J := ⟨J.1.comap (algebraMap R S), by
    obtain ⟨N, hN⟩ := J.2
    exact ⟨N, (pow_le_comap_pow _ N).trans (Ideal.comap_mono hN)⟩⟩
  left_inv I := Subtype.ext (comap_map_eq I.1)
  right_inv J := by
    obtain ⟨N, hN⟩ := J.2
    exact Subtype.ext (map_comap_of_pow_le _ hm hres hN)
  map_rel_iff' {I J} := by
    change I.1.map _ ≤ J.1.map _ ↔ I.1 ≤ J.1
    refine ⟨fun h => ?_, Ideal.map_mono⟩
    simpa only [comap_map_eq] using Ideal.comap_mono (f := algebraMap R S) h

@[simp]
theorem punctualOrderIso_apply (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map (algebraMap R S)))
    (I : {I : Ideal R // ∃ N : ℕ, maximalIdeal R ^ N ≤ I}) :
    (punctualOrderIso hm hres I).1 = I.1.map (algebraMap R S) :=
  rfl

@[simp]
theorem punctualOrderIso_symm_apply
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map (algebraMap R S)))
    (J : {J : Ideal S // ∃ N : ℕ, maximalIdeal S ^ N ≤ J}) :
    ((punctualOrderIso hm hres).symm J).1 = J.1.comap (algebraMap R S) :=
  rfl

/-- Theorem 14.38.3, part 4, second claim: under the hypotheses of `truncationMap_bijective`,
the map `R/I → S/I S` is bijective for each ideal `I` of `R` that contains a power of `𝔪`. -/
theorem quotientMap_map_bijective
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (hres : Function.Surjective (ResidueField.map (algebraMap R S))) {I : Ideal R} {N : ℕ}
    (hI : maximalIdeal R ^ N ≤ I) :
    Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' (comap_map_eq I).le, fun x => ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, hr⟩ := exists_sub_mem_pow _ hm hres N s
  have hle : maximalIdeal S ^ N ≤ I.map (algebraMap R S) := by
    rw [← hm, ← Ideal.map_pow]
    exact Ideal.map_mono hI
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem (hle hr)

end Flat

end Singularity.T0SplitTruncation
