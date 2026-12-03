/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8ModelScheme

/-!
# The overlap of two charts of a model

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). This step is a part of the bridge from the scheme form of K1 to the model form. The file `Singularity/Valuation/T8ModelScheme.lean` compares one chart `A ⊆ K` with the scheme `Spec A`. To glue the charts of a model into one scheme, one needs the overlap of two charts. This file defines it and proves that it is open.

Let `A` and `B` be `k`-subalgebras of a field `K`, and let `P` be a prime of `A`. The local ring `A_P` is the ring of the fractions `a / s` in `K` with `a, s ∈ A` and `s ∉ P` (`localSubalgebra A P`). The overlap of `A` with `B` is the set of the primes `P` of `A` such that `A_P = B_Q` for a prime `Q` of `B`. Then `B ⊆ A_P`, and `Q` is the contraction to `B` of the maximal ideal of `A_P`. Conversely, if `B ⊆ A_P`, then `B_Q ⊆ A_P` for this contraction `Q`, and `A_P = B_Q` if and only if `A ⊆ B_Q`.

If `A` and `B` are finitely generated over `k`, then the overlap is open in `Spec A`. Write `B = k[b_1, ..., b_n]`. If `b_i = a_i / s_i` with `s_i ∉ P`, then `B ⊆ A_{P'}` for each `P'` in the open set `D(s_1 ⋯ s_n)`. The condition `A ⊆ B_Q` is open in the same way: each generator `a` of `A` is `c / t` with `c, t ∈ B` and `t` a unit of `A_P`, and `t⁻¹ ∈ A_{P'}` is an open condition on `P'`.

The overlap of `A` with `B` and the overlap of `B` with `A` correspond. The map sends `P` to its contraction `Q` to `B`, and it is a homeomorphism with `A_P = B_Q`. In the valuation form of the repository, `P` is in the overlap if and only if `P` is the center of a valuation `V ⊇ A ∪ B` with `centerLocalRing V A = centerLocalRing V B`. For two charts of a model (`Singularity.T8Statements.IsModel`), the condition `A ⊆ B_Q` is automatic. So the overlap is the set of the primes `P` with `B ⊆ A_P`, as the docstring of `IsModel` says.

## Main definitions

* `localSubalgebra A P`: the local ring `A_P` of the chart `A` at the prime `P`, as a subalgebra of `K`.
* `contraction hB`: for `B ⊆ A_P`, the contraction to `B` of the maximal ideal of `A_P`, a point of `Spec B`.
* `overlap A B`: the primes `P` of `A` such that `A_P = B_Q` for a prime `Q` of `B`.
* `overlapEquiv A B`, `overlapHomeomorph A B`: the bijection and the homeomorphism between `overlap A B` and `overlap B A`, given by the contraction.

## Main results

* `isLocalization_localSubalgebra`: `localSubalgebra A P` is a localization of `A` at `P`.
* `localSubalgebra_injective`: the prime `P` is determined by the ring `A_P`.
* `mem_overlap_iff`: `P` is in the overlap if and only if `B ⊆ A_P` and `A ⊆ B_Q` for the contraction `Q` of `P`.
* `isOpen_setOf_le_localSubalgebra`: if `B` is finitely generated, then the set of the primes `P` with `B ⊆ A_P` is open.
* `isOpen_overlap`: if `A` and `B` are finitely generated, then the overlap is open in `Spec A`.
* `overlapMap_eq_contraction`, `localSubalgebra_overlapMap`: the map from `overlap A B` to `overlap B A` sends `P` to its contraction `Q`, and `A_P = B_Q`.
* `mem_overlap_iff_exists_valuation`, `centerLocalRing_eq_of_mem_overlap`: the valuation form of the overlap.
* `mem_overlap_iff_of_isModel`, `isOpen_overlap_of_isModel`: for two charts of a model, `P` is in the overlap if and only if `B ⊆ A_P`, and the overlap is open.

## The choices

The overlap is defined in the prime ideal form, with the local rings `A_P` as subalgebras of `K`. This form makes the proof of openness short. The valuation form is proved to be the same. The space `Spec A` is the space `PrimeSpectrum A`, which is the space of the scheme `Spec (CommRingCat.of A)` of `Singularity/Valuation/T8ModelScheme.lean`.

## What is not proved

This file does not glue the charts of a model into a scheme. That is the next step. It would build `AlgebraicGeometry.Scheme.GlueData` from the schemes `Spec A` of the charts, with the overlaps as open subschemes and the homeomorphisms `overlapHomeomorph` lifted to isomorphisms of schemes. Then the points of the glued scheme would be the local rings of the model.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Section 2.9.
-/

open IsLocalRing

namespace Singularity.T8ModelGlue

open T8Statements T8Join T8Models T8CompactnessIdeal

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Units of a subalgebra of a field -/

/-- An element `x` of a subalgebra `L` of the field `K` is a unit of `L` if and only if `x ≠ 0` and `x⁻¹ ∈ L`. -/
theorem isUnit_iff_inv_mem {L : Subalgebra k K} (x : L) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ L := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : L) : K) * ((u⁻¹ : Lˣ) : L) = 1 := congrArg (fun y : L => (y : K)) u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h]
    exact ((u⁻¹ : Lˣ) : L).2
  · rintro ⟨h0, hinv⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    change (x : K) * (x : K)⁻¹ = 1
    exact mul_inv_cancel₀ h0

/-! ### The local ring of a chart at a prime -/

section Local

variable (A : Subalgebra k K)

/-- The element `1` of `A` is not in a prime of `A`. -/
theorem one_not_mem (P : PrimeSpectrum A) : (1 : A) ∉ P.asIdeal :=
  (Ideal.ne_top_iff_one _).mp P.isPrime.ne_top

/-- An element of `A` outside a prime of `A` is not zero in `K`. -/
theorem coe_ne_zero_of_not_mem {P : PrimeSpectrum A} {s : A} (hs : s ∉ P.asIdeal) :
    (s : K) ≠ 0 := by
  intro h
  apply hs
  rw [show s = 0 from Subtype.ext h]
  exact P.asIdeal.zero_mem

/-- The local ring `A_P` of the chart `A` at the prime `P`, as a `k`-subalgebra of `K`. Its elements are the fractions `a / s` with `a, s ∈ A` and `s ∉ P`. -/
def localSubalgebra (P : PrimeSpectrum A) : Subalgebra k K where
  carrier := {z | ∃ a s : A, s ∉ P.asIdeal ∧ z = a / s}
  mul_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨b, t, ht, rfl⟩
    refine ⟨a * b, s * t, P.isPrime.mul_notMem hs ht, ?_⟩
    push_cast
    rw [div_mul_div_comm]
  one_mem' := ⟨1, 1, one_not_mem A P, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, s, hs, rfl⟩ ⟨b, t, ht, rfl⟩
    refine ⟨a * t + s * b, s * t, P.isPrime.mul_notMem hs ht, ?_⟩
    push_cast
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem A hs) (coe_ne_zero_of_not_mem A ht)]
  zero_mem' := ⟨0, 1, one_not_mem A P, by simp⟩
  algebraMap_mem' c := ⟨algebraMap k A c, 1, one_not_mem A P, by simp⟩

theorem mem_localSubalgebra {P : PrimeSpectrum A} {z : K} :
    z ∈ localSubalgebra A P ↔ ∃ a s : A, s ∉ P.asIdeal ∧ z = a / s :=
  Iff.rfl

/-- A chart `A` is contained in its local ring at each prime. -/
theorem le_localSubalgebra (P : PrimeSpectrum A) : A ≤ localSubalgebra A P :=
  fun a ha => ⟨⟨a, ha⟩, 1, one_not_mem A P, by simp⟩

/-- An element `s ∉ P` of `A` is a unit of `A_P`. -/
theorem inv_mem_localSubalgebra {P : PrimeSpectrum A} {s : A} (hs : s ∉ P.asIdeal) :
    (s : K)⁻¹ ∈ localSubalgebra A P :=
  ⟨1, s, hs, by simp⟩

/-- An element `s` of `A` is outside the prime `P` if and only if `s ≠ 0` and `s⁻¹ ∈ A_P`. -/
theorem not_mem_iff_inv_mem (P : PrimeSpectrum A) {s : A} :
    s ∉ P.asIdeal ↔ (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ localSubalgebra A P := by
  refine ⟨fun hs => ⟨coe_ne_zero_of_not_mem A hs, inv_mem_localSubalgebra A hs⟩, ?_⟩
  rintro ⟨hs0, a, t, ht, heq⟩ hs
  have hts : (t : K) = s * a := by
    rw [eq_div_iff (coe_ne_zero_of_not_mem A ht)] at heq
    rw [← heq, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hts' : t = s * a := Subtype.ext hts
  apply ht
  rw [hts']
  exact P.asIdeal.mul_mem_right a hs

/-- If `A ⊆ L` and `L` contains the inverse of each element of `A` outside `P`, then `A_P ⊆ L`. -/
theorem localSubalgebra_le {P : PrimeSpectrum A} {L : Subalgebra k K} (hA : A ≤ L)
    (hinv : ∀ s : A, s ∉ P.asIdeal → (s : K)⁻¹ ∈ L) : localSubalgebra A P ≤ L := by
  rintro _ ⟨a, s, hs, rfl⟩
  rw [div_eq_mul_inv]
  exact L.mul_mem (hA a.2) (hinv s hs)

/-- The prime `P` is determined by the local ring `A_P` in `K`. -/
theorem localSubalgebra_injective : Function.Injective (localSubalgebra A) := by
  intro P Q h
  refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
  rw [← not_iff_not, not_mem_iff_inv_mem A P, not_mem_iff_inv_mem A Q, h]

/-- The inclusion of the chart `A` in its local ring at `P`. -/
noncomputable instance (P : PrimeSpectrum A) : Algebra A (localSubalgebra A P) :=
  (Subalgebra.inclusion (le_localSubalgebra A P)).toRingHom.toAlgebra

/-- The local ring `localSubalgebra A P` in `K` is a localization of `A` at the prime `P`. -/
theorem isLocalization_localSubalgebra (P : PrimeSpectrum A) :
    IsLocalization.AtPrime (localSubalgebra A P) P.asIdeal := by
  refine (isLocalization_iff _ _).mpr ⟨fun s => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · have hs : (s : A) ∉ P.asIdeal := s.2
    exact (isUnit_iff_inv_mem _).mpr
      ⟨coe_ne_zero_of_not_mem A hs, inv_mem_localSubalgebra A hs⟩
  · obtain ⟨a, s, hs, hz⟩ := z.2
    refine ⟨(a, ⟨s, hs⟩), Subtype.ext ?_⟩
    change (z : K) * s = a
    rw [hz, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem A hs)]
  · have hab' : (a : K) = b := congrArg (fun t : localSubalgebra A P => (t : K)) hab
    rw [Subtype.ext hab']

instance (P : PrimeSpectrum A) : IsLocalRing (localSubalgebra A P) :=
  haveI := isLocalization_localSubalgebra A P
  IsLocalization.AtPrime.isLocalRing (localSubalgebra A P) P.asIdeal

/-- An element `x` of `A_P` is in the maximal ideal of `A_P` if and only if it is not a unit of `A_P` in `K`. -/
theorem mem_maximalIdeal_localSubalgebra_iff {P : PrimeSpectrum A} (x : localSubalgebra A P) :
    x ∈ maximalIdeal (localSubalgebra A P) ↔
      ¬((x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ localSubalgebra A P) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_inv_mem]

end Local

/-! ### The contraction of a local ring to a second chart -/

section Contraction

variable {A B : Subalgebra k K} {P : PrimeSpectrum A}

/-- Let `B ⊆ A_P`. The contraction to `B` of the maximal ideal of `A_P`, as a point of `Spec B`. -/
noncomputable def contraction (hB : B ≤ localSubalgebra A P) : PrimeSpectrum B :=
  ⟨(maximalIdeal (localSubalgebra A P)).comap (Subalgebra.inclusion hB), Ideal.IsPrime.comap _⟩

/-- An element `b` of `B ⊆ A_P` is outside the contraction of the maximal ideal of `A_P` if and only if it is a unit of `A_P`. -/
theorem not_mem_contraction_iff (hB : B ≤ localSubalgebra A P) {b : B} :
    b ∉ (contraction hB).asIdeal ↔ (b : K) ≠ 0 ∧ (b : K)⁻¹ ∈ localSubalgebra A P := by
  show ¬(Subalgebra.inclusion hB b ∈ maximalIdeal _) ↔ _
  rw [mem_maximalIdeal_localSubalgebra_iff, not_not]
  rfl

/-- If `B ⊆ A_P`, then the local ring of `B` at the contraction of `P` is contained in `A_P`. -/
theorem localSubalgebra_contraction_le (hB : B ≤ localSubalgebra A P) :
    localSubalgebra B (contraction hB) ≤ localSubalgebra A P :=
  localSubalgebra_le B hB fun _ ht => ((not_mem_contraction_iff hB).mp ht).2

/-- Let `B ⊆ A_P`, and let `Q` be the contraction of `P` to `B`. If `A ⊆ B_Q`, then `A_P ⊆ B_Q`. An element `s ∉ P` of `A` is `c / t` with `c, t ∈ B` and `t ∉ Q`. Then `c = s t` is a unit of `A_P`, so `c ∉ Q`, and `s⁻¹ = t / c` is in `B_Q`. -/
theorem le_localSubalgebra_contraction (hB : B ≤ localSubalgebra A P)
    (hA : A ≤ localSubalgebra B (contraction hB)) :
    localSubalgebra A P ≤ localSubalgebra B (contraction hB) := by
  refine localSubalgebra_le A hA fun s hs => ?_
  obtain ⟨c, t, ht, hst⟩ := hA s.2
  obtain ⟨ht0, htinv⟩ := (not_mem_contraction_iff hB).mp ht
  have hs0 := coe_ne_zero_of_not_mem A hs
  have hc : (c : K) = s * t := by
    rw [hst, div_mul_cancel₀ _ ht0]
  have hc0 : (c : K) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero hs0 ht0
  have hcinv : (c : K)⁻¹ ∈ localSubalgebra A P := by
    rw [hc, mul_inv]
    exact mul_mem (inv_mem_localSubalgebra A hs) htinv
  refine ⟨t, c, (not_mem_contraction_iff hB).mpr ⟨hc0, hcinv⟩, ?_⟩
  rw [hc]
  field_simp

/-- If `A_P = B_Q`, then `Q` is the contraction of `P` to `B`. -/
theorem eq_contraction_of_localSubalgebra_eq {Q : PrimeSpectrum B}
    (h : localSubalgebra A P = localSubalgebra B Q) (hB : B ≤ localSubalgebra A P) :
    Q = contraction hB := by
  refine PrimeSpectrum.ext (Ideal.ext fun b => ?_)
  rw [← not_iff_not, not_mem_iff_inv_mem B Q, not_mem_contraction_iff hB, h]

end Contraction

/-! ### The overlap of two charts -/

section Overlap

variable (A B : Subalgebra k K)

/-- The overlap of the chart `A` with the chart `B`: the set of the primes `P` of `A` such that the local ring `A_P` is the local ring `B_Q` of `B` at a prime `Q`, as subalgebras of `K`. -/
def overlap : Set (PrimeSpectrum A) :=
  {P | ∃ Q : PrimeSpectrum B, localSubalgebra A P = localSubalgebra B Q}

theorem mem_overlap {P : PrimeSpectrum A} :
    P ∈ overlap A B ↔ ∃ Q : PrimeSpectrum B, localSubalgebra A P = localSubalgebra B Q :=
  Iff.rfl

variable {A B} in
/-- If `P` is in the overlap of `A` with `B`, then `B ⊆ A_P`. -/
theorem le_localSubalgebra_of_mem_overlap {P : PrimeSpectrum A} (hP : P ∈ overlap A B) :
    B ≤ localSubalgebra A P := by
  obtain ⟨Q, hQ⟩ := hP
  rw [hQ]
  exact le_localSubalgebra B Q

/-- A prime `P` of `A` is in the overlap of `A` with `B` if and only if `B ⊆ A_P` and `A ⊆ B_Q` for the contraction `Q` of `P` to `B`. Then `A_P = B_Q`. -/
theorem mem_overlap_iff {P : PrimeSpectrum A} :
    P ∈ overlap A B ↔ ∃ hB : B ≤ localSubalgebra A P, A ≤ localSubalgebra B (contraction hB) := by
  constructor
  · intro hP
    obtain ⟨Q, hQ⟩ := hP
    have hB : B ≤ localSubalgebra A P := le_localSubalgebra_of_mem_overlap ⟨Q, hQ⟩
    refine ⟨hB, ?_⟩
    rw [← eq_contraction_of_localSubalgebra_eq hQ hB, ← hQ]
    exact le_localSubalgebra A P
  · rintro ⟨hB, hA⟩
    exact ⟨contraction hB,
      le_antisymm (le_localSubalgebra_contraction hB hA) (localSubalgebra_contraction_le hB)⟩

/-- For each `z ∈ K`, the set of the primes `P` of `A` with `z ∈ A_P` is open in `Spec A`. If `z = a / s` with `s ∉ P`, then `z ∈ A_{P'}` for each `P'` in the basic open set `D(s)`. -/
theorem isOpen_setOf_mem_localSubalgebra (z : K) :
    IsOpen {P : PrimeSpectrum A | z ∈ localSubalgebra A P} := by
  rw [isOpen_iff_forall_mem_open]
  rintro P ⟨a, s, hs, rfl⟩
  exact ⟨PrimeSpectrum.basicOpen s, fun P' hP' => ⟨a, s, (PrimeSpectrum.mem_basicOpen _ _).mp hP', rfl⟩,
    PrimeSpectrum.isOpen_basicOpen, hs⟩

variable {B} in
/-- If `B` is finitely generated over `k`, then the set of the primes `P` of `A` with `B ⊆ A_P` is open in `Spec A`. It is the finite intersection, over the generators `b` of `B`, of the open sets of the primes `P` with `b ∈ A_P`. -/
theorem isOpen_setOf_le_localSubalgebra (hB : B.FG) :
    IsOpen {P : PrimeSpectrum A | B ≤ localSubalgebra A P} := by
  obtain ⟨T, rfl⟩ := hB
  have h : {P : PrimeSpectrum A | Algebra.adjoin k (T : Set K) ≤ localSubalgebra A P} =
      ⋂ z ∈ T, {P | z ∈ localSubalgebra A P} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Algebra.adjoin_le_iff, Set.subset_def,
      SetLike.mem_coe]
  rw [h]
  exact isOpen_biInter_finset fun z _ => isOpen_setOf_mem_localSubalgebra A z

variable {A B} in
/-- **The overlap is open.** If the charts `A` and `B` are finitely generated over `k`, then the overlap of `A` with `B` is open in `Spec A`. -/
theorem isOpen_overlap (hA : A.FG) (hB : B.FG) : IsOpen (overlap A B) := by
  obtain ⟨T, hT⟩ := hA
  have h : overlap A B = {P | B ≤ localSubalgebra A P} ∩
      ⋂ a ∈ T, ⋃ c : B, ⋃ t : B,
        {P | ((t : K) ≠ 0 ∧ a = c / t) ∧ (t : K)⁻¹ ∈ localSubalgebra A P} := by
    ext P
    rw [mem_overlap_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨hBP, hAP⟩
      refine ⟨hBP, fun a ha => ?_⟩
      have haA : a ∈ A := hT ▸ Algebra.subset_adjoin ha
      obtain ⟨c, t, ht, hac⟩ := hAP haA
      obtain ⟨ht0, htinv⟩ := (not_mem_contraction_iff hBP).mp ht
      exact ⟨c, t, ⟨ht0, hac⟩, htinv⟩
    · rintro ⟨hBP, hAP⟩
      refine ⟨hBP, fun x hx => ?_⟩
      rw [← hT] at hx
      refine Algebra.adjoin_le_iff.mpr (fun a ha => ?_) hx
      obtain ⟨c, t, ⟨ht0, hac⟩, htinv⟩ := hAP a ha
      exact ⟨c, t, (not_mem_contraction_iff hBP).mpr ⟨ht0, htinv⟩, hac⟩
  rw [h]
  refine (isOpen_setOf_le_localSubalgebra A hB).inter
    (isOpen_biInter_finset fun a _ => isOpen_iUnion fun c => isOpen_iUnion fun t => ?_)
  exact isOpen_const.inter (isOpen_setOf_mem_localSubalgebra A _)

end Overlap

/-! ### The overlaps of `A` with `B` and of `B` with `A` -/

section Symmetry

variable (A B : Subalgebra k K)

/-- The map from the overlap of `A` with `B` to the overlap of `B` with `A`: it sends `P` to the prime `Q` of `B` with `A_P = B_Q`. This `Q` is the contraction of `P` to `B` (`overlapMap_eq_contraction`). -/
noncomputable def overlapMap (P : overlap A B) : overlap B A :=
  ⟨((mem_overlap A B).mp P.2).choose, P.1, ((mem_overlap A B).mp P.2).choose_spec.symm⟩

/-- The local ring of `B` at the image of `P` is `A_P`. -/
theorem localSubalgebra_overlapMap (P : overlap A B) :
    localSubalgebra B (overlapMap A B P : PrimeSpectrum B) = localSubalgebra A P :=
  ((mem_overlap A B).mp P.2).choose_spec.symm

/-- The map `overlapMap` sends `P` to its contraction to `B`, the inverse image in `B` of the maximal ideal of `A_P`. -/
theorem overlapMap_eq_contraction (P : overlap A B) :
    (overlapMap A B P : PrimeSpectrum B) = contraction (le_localSubalgebra_of_mem_overlap P.2) :=
  eq_contraction_of_localSubalgebra_eq (localSubalgebra_overlapMap A B P).symm _

theorem overlapMap_overlapMap (P : overlap A B) : overlapMap B A (overlapMap A B P) = P :=
  Subtype.ext (localSubalgebra_injective A (by
    rw [localSubalgebra_overlapMap, localSubalgebra_overlapMap]))

/-- The bijection between the overlap of `A` with `B` and the overlap of `B` with `A`. It sends `P` to its contraction `Q` to `B`, and then `A_P = B_Q`. -/
noncomputable def overlapEquiv : overlap A B ≃ overlap B A where
  toFun := overlapMap A B
  invFun := overlapMap B A
  left_inv := overlapMap_overlapMap A B
  right_inv := overlapMap_overlapMap B A

/-- The map from the overlap of `A` with `B` to `Spec B` is continuous. The inverse image of a basic open set `D(b)` is the set of the primes `P` in the overlap such that `b` is a unit of `A_P`, and this set is open. -/
theorem continuous_overlapMap :
    Continuous fun P : overlap A B => (overlapMap A B P : PrimeSpectrum B) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨b, rfl⟩
  have h : (fun P : overlap A B => (overlapMap A B P : PrimeSpectrum B)) ⁻¹'
      (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) =
      Subtype.val ⁻¹' {P | (b : K) ≠ 0 ∧ (b : K)⁻¹ ∈ localSubalgebra A P} := by
    ext P
    simp only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      Set.mem_ofPred_eq]
    rw [not_mem_iff_inv_mem B, localSubalgebra_overlapMap]
  rw [h]
  exact (isOpen_const.inter (isOpen_setOf_mem_localSubalgebra A _)).preimage
    continuous_subtype_val

/-- The homeomorphism between the overlap of `A` with `B` in `Spec A` and the overlap of `B` with `A` in `Spec B`. It sends `P` to its contraction `Q` to `B`, and then `A_P = B_Q`. -/
noncomputable def overlapHomeomorph : overlap A B ≃ₜ overlap B A where
  toEquiv := overlapEquiv A B
  continuous_toFun := continuous_induced_rng.2 (continuous_overlapMap A B)
  continuous_invFun := continuous_induced_rng.2 (continuous_overlapMap B A)

@[simp]
theorem overlapHomeomorph_apply (P : overlap A B) :
    overlapHomeomorph A B P = overlapMap A B P :=
  rfl

end Symmetry

/-! ### The valuation form of the overlap -/

section Valuation

variable (A B : Subalgebra k K)

variable {A} in
/-- If the prime `P` of `A` is the center of `V`, then `A_P` is the local ring of `A` at the center of `V`. -/
theorem localSubalgebra_eq_centerLocalSubalgebra {V : ValuationSubring K} {P : PrimeSpectrum A}
    (hA : ∀ a : A, (a : K) ∈ V) (hP : P.asIdeal = valuationCenter V A hA) :
    localSubalgebra A P = centerLocalSubalgebra V A := by
  ext z
  constructor
  · rintro ⟨a, s, hs, rfl⟩
    rw [hP] at hs
    obtain ⟨hs0, hsV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter hs
    exact ⟨a, a.2, s, s.2, hs0, hsV, rfl⟩
  · rintro ⟨a, ha, s, hs, hs0, hsV, rfl⟩
    refine ⟨⟨a, ha⟩, ⟨s, hs⟩, ?_, rfl⟩
    rw [hP]
    exact not_mem_valuationCenter_of_inv_mem hs0 hsV

variable {A} in
/-- If the prime `P` of `A` is the center of `V`, then `A_P ⊆ V`. -/
theorem localSubalgebra_subset_valuationSubring {V : ValuationSubring K} {P : PrimeSpectrum A}
    (hA : ∀ a : A, (a : K) ∈ V) (hP : P.asIdeal = valuationCenter V A hA) {z : K}
    (hz : z ∈ localSubalgebra A P) : z ∈ V := by
  rw [localSubalgebra_eq_centerLocalSubalgebra hA hP] at hz
  exact centerLocalRing_subset_valuationSubring hA hz

/-- Each prime `P` of `A` is the center of a valuation subring of `K` that contains `A` (theorem of Chevalley). -/
theorem exists_valuationCenter_eq (P : PrimeSpectrum A) :
    ∃ (V : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ V), P.asIdeal = valuationCenter V A hA := by
  obtain ⟨I, hI⟩ := P
  obtain ⟨V, -, hAV, hmem⟩ := @exists_valuationSubring_of_isPrime K _ A.toSubring I hI
  have hAV' : ∀ a : A, (a : K) ∈ V := fun a => hAV a.2
  refine ⟨V, hAV', Ideal.ext fun b => ?_⟩
  change b ∈ I ↔ b ∈ valuationCenter V A hAV'
  rw [mem_valuationCenter_iff']
  exact hmem b

variable {A B} in
/-- Let `P` be the center of `V` on `A`, and let `B ⊆ A_P`. Then `B ⊆ V`, and the contraction of `P` to `B` is the center of `V` on `B`. -/
theorem contraction_asIdeal_eq_valuationCenter {V : ValuationSubring K} {P : PrimeSpectrum A}
    (hA : ∀ a : A, (a : K) ∈ V) (hP : P.asIdeal = valuationCenter V A hA)
    (hB : B ≤ localSubalgebra A P) (hBV : ∀ b : B, (b : K) ∈ V) :
    (contraction hB).asIdeal = valuationCenter V B hBV := by
  refine Ideal.ext fun b => ?_
  rw [← not_iff_not, not_mem_contraction_iff]
  constructor
  · rintro ⟨hb0, hbinv⟩
    exact not_mem_valuationCenter_of_inv_mem hb0
      (localSubalgebra_subset_valuationSubring hA hP hbinv)
  · intro hb
    obtain ⟨hb0, hbV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter hb
    refine ⟨hb0, ?_⟩
    obtain ⟨a, s, hs, hab⟩ := hB b.2
    rw [hP] at hs
    obtain ⟨hs0, hsV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter hs
    have ha0 : (a : K) ≠ 0 := by
      intro h
      apply hb0
      rw [hab, h, zero_div]
    have hainv : (a : K)⁻¹ ∈ V := by
      have h : (a : K)⁻¹ = (b : K)⁻¹ * (s : K)⁻¹ := by
        rw [hab, inv_div]
        field_simp
      rw [h]
      exact mul_mem hbV hsV
    have ha : a ∉ P.asIdeal := by
      rw [hP]
      exact not_mem_valuationCenter_of_inv_mem ha0 hainv
    exact ⟨s, a, ha, by rw [hab, inv_div]⟩

variable {A B} in
/-- Let `P` be in the overlap of `A` with `B`. For each valuation `V` with center `P` on `A`, the ring `V` contains `B`, and the local rings of `A` and `B` at the center of `V` are the same. -/
theorem centerLocalRing_eq_of_mem_overlap {P : PrimeSpectrum A} (hP : P ∈ overlap A B)
    {V : ValuationSubring K} (hA : ∀ a : A, (a : K) ∈ V)
    (hc : P.asIdeal = valuationCenter V A hA) :
    ∃ hBV : ∀ b : B, (b : K) ∈ V, centerLocalRing V A = centerLocalRing V B := by
  have hB := le_localSubalgebra_of_mem_overlap hP
  have hBV : ∀ b : B, (b : K) ∈ V := fun b =>
    localSubalgebra_subset_valuationSubring hA hc (hB b.2)
  refine ⟨hBV, ?_⟩
  obtain ⟨Q, hQ⟩ := hP
  have hQc : Q.asIdeal = valuationCenter V B hBV := by
    rw [eq_contraction_of_localSubalgebra_eq hQ hB]
    exact contraction_asIdeal_eq_valuationCenter hA hc hB hBV
  rw [← coe_centerLocalSubalgebra, ← coe_centerLocalSubalgebra,
    ← localSubalgebra_eq_centerLocalSubalgebra hA hc,
    ← localSubalgebra_eq_centerLocalSubalgebra hBV hQc, hQ]

/-- **The valuation form of the overlap.** A prime `P` of `A` is in the overlap of `A` with `B` if and only if `P` is the center on `A` of a valuation subring `V` of `K` that contains `A` and `B` and such that the local rings of `A` and `B` at the center of `V` are the same. -/
theorem mem_overlap_iff_exists_valuation {P : PrimeSpectrum A} :
    P ∈ overlap A B ↔ ∃ (V : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ V)
      (_ : ∀ b : B, (b : K) ∈ V), P.asIdeal = valuationCenter V A hA ∧
        centerLocalRing V A = centerLocalRing V B := by
  constructor
  · intro hP
    obtain ⟨V, hA, hc⟩ := exists_valuationCenter_eq A P
    obtain ⟨hB, h⟩ := centerLocalRing_eq_of_mem_overlap hP hA hc
    exact ⟨V, hA, hB, hc, h⟩
  · rintro ⟨V, hA, hB, hc, h⟩
    refine ⟨⟨valuationCenter V B hB, inferInstance⟩, ?_⟩
    rw [localSubalgebra_eq_centerLocalSubalgebra hA hc,
      localSubalgebra_eq_centerLocalSubalgebra (P := ⟨valuationCenter V B hB, inferInstance⟩)
        hB rfl]
    exact SetLike.coe_injective h

end Valuation

/-! ### The overlap of two charts of a model -/

section Model

variable {A B : Subalgebra k K}

/-- **The overlap of two charts of a model.** Let `A` and `B` be charts of a model `M`. A prime `P` of `A` is in the overlap of `A` with `B` if and only if `B ⊆ A_P`. The model is separated, so `A ⊆ B_Q` for the contraction `Q` of `P` to `B`. -/
theorem mem_overlap_iff_of_isModel {M : Set (Subalgebra k K)} (hM : IsModel k M) (hAM : A ∈ M)
    (hBM : B ∈ M) {P : PrimeSpectrum A} : P ∈ overlap A B ↔ B ≤ localSubalgebra A P := by
  refine ⟨le_localSubalgebra_of_mem_overlap, fun hB => (mem_overlap_iff A B).mpr ⟨hB, ?_⟩⟩
  obtain ⟨V, hA, hc⟩ := exists_valuationCenter_eq A P
  have hBV : ∀ b : B, (b : K) ∈ V := fun b =>
    localSubalgebra_subset_valuationSubring hA hc (hB b.2)
  rw [localSubalgebra_eq_centerLocalSubalgebra hBV
    (contraction_asIdeal_eq_valuationCenter hA hc hB hBV)]
  exact hM.2.2.2 A hAM B hBM V hA hBV

/-- For two charts `A` and `B` of a model, the overlap of `A` with `B` is the set of the primes `P` of `A` with `B ⊆ A_P`. -/
theorem overlap_eq_of_isModel {M : Set (Subalgebra k K)} (hM : IsModel k M) (hAM : A ∈ M)
    (hBM : B ∈ M) : overlap A B = {P | B ≤ localSubalgebra A P} :=
  Set.ext fun _ => mem_overlap_iff_of_isModel hM hAM hBM

/-- For two charts `A` and `B` of a model, the overlap of `A` with `B` is open in `Spec A`. -/
theorem isOpen_overlap_of_isModel {M : Set (Subalgebra k K)} (hM : IsModel k M) (hAM : A ∈ M)
    (hBM : B ∈ M) : IsOpen (overlap A B) := by
  rw [overlap_eq_of_isModel hM hAM hBM]
  exact isOpen_setOf_le_localSubalgebra A (hM.2.2.1 B hBM).1

end Model

end Singularity.T8ModelGlue
