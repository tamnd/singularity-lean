/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenRingExists

/-!
# Existence of Cohen rings for all fields

This file proves the existence part of Volume 1, Theorem 4.4.9, part 1 of the handbook for every field `K` of characteristic `p`. A Cohen ring for `K` is a complete discrete valuation ring `C` of characteristic `0` with maximal ideal `(p)` and with a residue field that is isomorphic to `K`. The file `Singularity.Algebra.CohenRingExists` proves this for fields that are finitely generated over a perfect field. Here the field `K` is arbitrary, for example `𝔽_p(t_1, t_2, ...)`.

The proof follows Matsumura, Theorem 29.1, and Stacks Project, Tag 0328. First we construct a discrete valuation ring `B` of characteristic `0` with maximal ideal `(p)` and residue field `K`. Then the completion of `B` is a Cohen ring for `K`, by `Singularity.Algebra.exists_isCohenRing_of_isDiscreteValuationRing`.

The direct limit lemma. We say that a ring `T` is `p`-uniformized if `p` is not a unit, no power of `p` is zero, and each nonzero element of `T` is `p ^ n u` with `u` a unit. A ring is `p`-uniformized if and only if it is a discrete valuation ring with maximal ideal `(p)`. Let `T` be a ring that is covered by the images of injective ring maps from `p`-uniformized rings. Then `T` is `p`-uniformized, because each of the three conditions can be checked in one of the rings of the cover. In particular, a directed union of discrete valuation rings with maximal ideal `(p)` along injective maps is again a discrete valuation ring with maximal ideal `(p)`. The maps are local, and the residue field of the union is the union of the images of the residue fields.

The construction. We keep all rings in the universe of `K` with the following device. For a subset `S` of `K`, let `P_S` be the ring of integer polynomials in the variables `S`, and let `Loc S` be the localization of `P_S` at the kernel of the evaluation map `P_S → K`. A stage is a pair `(S, J)` where `J` is an ideal of `Loc S` such that `Loc S / J` is `p`-uniformized. The residue field of `Loc S / J` embeds into `K` through the evaluation map. The stages are ordered by `(S, J) ≤ (S', J')` if `S ⊆ S'` and `J` is the inverse image of `J'` under the map `Loc S → Loc S'`. The smallest stage is `(∅, 0)`, since `Loc ∅` is the localization of `ℤ` at `(p)`. The union of a chain of stages is a stage by the direct limit lemma. A stage `(S, J)` with `a ∉ S` has a larger stage that contains `a`. Its ring is the localization of `A[X]/(f)` at the kernel of the map to `K`, where `A = Loc S / J` and `f` is a lift of the minimal polynomial of `a` over the residue field of `A`. This is the one-step lemma of `Singularity.Algebra.CohenRingExists`. By Zorn's lemma there is a maximal stage, and its set `S` is all of `K`. So the ring of the maximal stage has residue field `K`.

## Main results

* `Singularity.Algebra.IsPUniformized` and `Singularity.Algebra.isPUniformized_iff`: the elementwise form of a discrete valuation ring with maximal ideal `(p)`.
* `Singularity.Algebra.IsPUniformized.of_cover`: a ring that is covered by injective images of `p`-uniformized rings is `p`-uniformized.
* `Singularity.Algebra.isDiscreteValuationRing_of_cover` and `Singularity.Algebra.isDiscreteValuationRing_of_subrings`: the direct limit lemma. A ring that is covered by injective images of discrete valuation rings with maximal ideal `(p)`, for example a directed union of such subrings, is a discrete valuation ring with maximal ideal `(p)`.
* `Singularity.Algebra.isLocalHom_of_maximalIdeal_eq_span` and `Singularity.Algebra.injective_of_maximalIdeal_eq_span`: each ring map between discrete valuation rings with maximal ideal `(p)` is local and injective.
* `Singularity.Algebra.exists_residueField_map_eq_of_cover`: the residue field of a cover is the union of the images of the residue fields.
* `Singularity.Algebra.exists_isDiscreteValuationRing_residueField_ringEquiv`: for each field `K` of characteristic `p` there is a discrete valuation ring of characteristic `0` with maximal ideal `(p)` and residue field `K`.
* `Singularity.Algebra.exists_isCohenRing_of_charP`: each field of characteristic `p` has a Cohen ring.

## What is not proved

The uniqueness of the Cohen ring of a field that is not perfect is not proved. The direct limit lemma is stated for a cover by injective images and for a union of subrings. The colimit `Ring.DirectLimit` of a directed system is not used, so the statement that this colimit is a discrete valuation ring is not given in that form.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings.
* [Mat86] H. Matsumura, Commutative ring theory, Theorem 29.1.
* [Bou83] N. Bourbaki, Commutative algebra, Chapter IX, Section 2.
* [Stacks] The Stacks Project, Tag 0328.
-/

open IsLocalRing Polynomial

namespace Singularity.Algebra

universe u

section Uniformized

/-- A ring `T` is `p`-uniformized if each nonzero element is `p ^ n u` with `u` a unit, if `p` is not a unit, and if no power of `p` is zero. This is the elementwise form of a discrete valuation ring with maximal ideal `(p)`. See `Singularity.Algebra.isPUniformized_iff`. -/
structure IsPUniformized (p : ℕ) (T : Type*) [CommRing T] : Prop where
  /-- Each nonzero element is a power of `p` times a unit. -/
  exists_eq_pow_mul : ∀ x : T, x ≠ 0 → ∃ (n : ℕ) (u : T), IsUnit u ∧ x = (p : T) ^ n * u
  /-- The element `p` is not a unit. -/
  not_isUnit : ¬ IsUnit (p : T)
  /-- No power of `p` is zero. -/
  pow_ne_zero : ∀ n : ℕ, (p : T) ^ n ≠ 0

namespace IsPUniformized

variable {p : ℕ} {T : Type*} [CommRing T]

/-- A `p`-uniformized ring is not the zero ring. -/
theorem nontrivial (h : IsPUniformized p T) : Nontrivial T :=
  nontrivial_of_ne _ _ (h.pow_ne_zero 0)

/-- A `p`-uniformized ring is a domain. A product of two nonzero elements is a power of `p` times a unit, and no power of `p` is zero. -/
theorem isDomain (h : IsPUniformized p T) : IsDomain T := by
  have := h.nontrivial
  have : NoZeroDivisors T := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra! hne
    obtain ⟨n, u, hu, rfl⟩ := h.exists_eq_pow_mul x hne.1
    obtain ⟨m, w, hw, rfl⟩ := h.exists_eq_pow_mul y hne.2
    apply h.pow_ne_zero (n + m)
    have : (p : T) ^ (n + m) * (u * w) = 0 := by rw [← hxy]; ring
    exact (hu.mul hw).mul_left_eq_zero.1 this
  exact NoZeroDivisors.to_isDomain T

/-- In a `p`-uniformized domain the element `p` is irreducible. -/
theorem irreducible [IsDomain T] (h : IsPUniformized p T) : Irreducible (p : T) := by
  refine ⟨h.not_isUnit, fun a b hab => ?_⟩
  have hp : (p : T) ≠ 0 := by simpa using h.pow_ne_zero 1
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hab
    exact hp hab
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    exact hp hab
  obtain ⟨n, u, hu, rfl⟩ := h.exists_eq_pow_mul a ha
  obtain ⟨m, w, hw, rfl⟩ := h.exists_eq_pow_mul b hb
  rcases n with _ | k
  · left
    simpa using hu
  rcases m with _ | l
  · right
    simpa using hw
  exfalso
  apply h.not_isUnit
  have h1 : (p : T) * ((p : T) ^ (k + l + 1) * (u * w)) = (p : T) * 1 := by
    calc (p : T) * ((p : T) ^ (k + l + 1) * (u * w))
        = (p : T) ^ (k + 1) * u * ((p : T) ^ (l + 1) * w) := by ring
      _ = (p : T) * 1 := by rw [← hab, mul_one]
  have h2 := mul_left_cancel₀ hp h1
  exact IsUnit.of_mul_eq_one ((p : T) ^ (k + l) * (u * w)) (by rw [← h2]; ring)

/-- A `p`-uniformized domain is a discrete valuation ring. -/
theorem isDiscreteValuationRing [IsDomain T] (h : IsPUniformized p T) :
    IsDiscreteValuationRing T :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p, h.irreducible, fun {x} hx => by
      obtain ⟨n, u, hu, rfl⟩ := h.exists_eq_pow_mul x hx
      exact ⟨n, hu.unit, by rw [IsUnit.unit_spec]⟩⟩

/-- The direct limit lemma in elementwise form. Let `T` be a ring that is covered by the images of injective ring maps `e i : A i → T`, where each `A i` is `p`-uniformized. Then `T` is `p`-uniformized. Each nonzero element of `T` is the image of a nonzero element of some `A i`, which is `p ^ n u` there. If `p` were a unit of `T`, then its inverse would come from some `A j`, and `p` would be a unit of `A j`. No directedness of the cover is needed. -/
theorem of_cover {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (hA : ∀ i, IsPUniformized p (A i)) (e : ∀ i, A i →+* T) (he : ∀ i, Function.Injective (e i))
    (hcov : ∀ x : T, ∃ i y, e i y = x) : IsPUniformized p T where
  exists_eq_pow_mul x hx := by
    obtain ⟨i, y, rfl⟩ := hcov x
    have hy : y ≠ 0 := by
      rintro rfl
      exact hx (map_zero _)
    obtain ⟨n, u, hu, rfl⟩ := (hA i).exists_eq_pow_mul y hy
    exact ⟨n, e i u, hu.map _, by rw [map_mul, map_pow, map_natCast]⟩
  not_isUnit hu := by
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨j, w, rfl⟩ := hcov v
    apply (hA j).not_isUnit
    refine IsUnit.of_mul_eq_one w (he j ?_)
    rw [map_mul, map_natCast, map_one, hv]
  pow_ne_zero n := by
    intro hn
    obtain ⟨i, -, -⟩ := hcov 0
    apply (hA i).pow_ne_zero n
    apply he i
    rw [map_pow, map_natCast, hn, map_zero]

/-- A ring that is the image of a `p`-uniformized ring under a bijective ring map is `p`-uniformized. -/
theorem of_bijective {A : Type*} [CommRing A] (hA : IsPUniformized p A) (f : A →+* T)
    (hf : Function.Bijective f) : IsPUniformized p T :=
  of_cover (ι := Unit) (A := fun _ => A) (fun _ => hA) (fun _ => f) (fun _ => hf.1)
    fun x => ⟨(), hf.2 x⟩

/-- A ring map from a `p`-uniformized ring to a ring in which no power of `p` is zero is injective. -/
theorem injective {A : Type*} [CommRing A] (hA : IsPUniformized p A) {B : Type*} [CommRing B]
    (hB : ∀ n : ℕ, (p : B) ^ n ≠ 0) (f : A →+* B) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨n, u, hu, rfl⟩ := hA.exists_eq_pow_mul x hx0
  rw [map_mul, map_pow, map_natCast] at hx
  exact hB n ((hu.map f).mul_left_eq_zero.1 hx)

/-- A ring map from a `p`-uniformized ring to a ring in which `p` is not a unit is local. -/
theorem isLocalHom {A : Type*} [CommRing A] (hA : IsPUniformized p A) {B : Type*} [CommRing B]
    (hB : ¬ IsUnit (p : B)) (f : A →+* B) : IsLocalHom f := by
  refine ⟨fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [map_zero, isUnit_zero_iff] at hx
    exfalso
    apply hB
    have hzero : ∀ y : B, y = 0 := fun y => by rw [← mul_one y, ← hx, mul_zero]
    rw [hzero (p : B), isUnit_zero_iff]
    exact hx
  obtain ⟨n, u, hu, rfl⟩ := hA.exists_eq_pow_mul x hx0
  rcases n with _ | k
  · rwa [pow_zero, one_mul]
  · exfalso
    apply hB
    rw [map_mul, map_pow, map_natCast] at hx
    exact isUnit_pow_succ_iff.1 (isUnit_of_mul_isUnit_left hx)

end IsPUniformized

/-- A ring is `p`-uniformized if and only if it is a discrete valuation ring with maximal ideal `(p)`. -/
theorem isPUniformized_iff {p : ℕ} {T : Type*} [CommRing T] :
    IsPUniformized p T ↔ ∃ (_ : IsDomain T) (_ : IsDiscreteValuationRing T),
      maximalIdeal T = Ideal.span {(p : T)} := by
  constructor
  · intro h
    have := h.isDomain
    have := h.isDiscreteValuationRing
    exact ⟨inferInstance, inferInstance, h.irreducible.maximalIdeal_eq⟩
  · rintro ⟨_, _, hmax⟩
    have hp : (p : T) ≠ 0 := by
      intro h0
      apply IsDiscreteValuationRing.not_a_field T
      rw [hmax, h0, Ideal.span_singleton_eq_bot]
    refine ⟨fun x hx => exists_eq_pow_mul_isUnit_of_maximalIdeal_eq_span hmax hx, fun hu => ?_,
      fun n => pow_ne_zero n hp⟩
    have hm : (p : T) ∈ maximalIdeal T := hmax ▸ Ideal.mem_span_singleton_self _
    exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hm) hu

/-- The direct limit lemma. Let `T` be a ring that is covered by the images of injective ring maps `e i : A i → T`, where each `A i` is a discrete valuation ring with maximal ideal `(p)`. Then `T` is a discrete valuation ring with maximal ideal `(p)`. This applies to a directed union of such rings along injective maps. -/
theorem isDiscreteValuationRing_of_cover (p : ℕ) {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    (hA : ∀ i, maximalIdeal (A i) = Ideal.span {(p : A i)}) {T : Type*} [CommRing T]
    (e : ∀ i, A i →+* T) (he : ∀ i, Function.Injective (e i)) (hcov : ∀ x : T, ∃ i y, e i y = x) :
    ∃ (_ : IsDomain T) (_ : IsDiscreteValuationRing T), maximalIdeal T = Ideal.span {(p : T)} :=
  isPUniformized_iff.1 (IsPUniformized.of_cover
    (fun i => isPUniformized_iff.2 ⟨inferInstance, inferInstance, hA i⟩) e he hcov)

/-- The direct limit lemma for subrings. Let `T` be a ring that is the union of subrings `A i`, where each `A i` is a discrete valuation ring with maximal ideal `(p)`. Then `T` is a discrete valuation ring with maximal ideal `(p)`. -/
theorem isDiscreteValuationRing_of_subrings (p : ℕ) {T : Type*} [CommRing T] {ι : Type*}
    (A : ι → Subring T) [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    (hA : ∀ i, maximalIdeal (A i) = Ideal.span {(p : A i)}) (hcov : ∀ x : T, ∃ i, x ∈ A i) :
    ∃ (_ : IsDomain T) (_ : IsDiscreteValuationRing T), maximalIdeal T = Ideal.span {(p : T)} :=
  isDiscreteValuationRing_of_cover p hA (fun i => (A i).subtype) (fun _ => Subtype.val_injective)
    fun x => by
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, ⟨x, hi⟩, rfl⟩

/-- Each ring map between discrete valuation rings with maximal ideal `(p)` is local. -/
theorem isLocalHom_of_maximalIdeal_eq_span (p : ℕ) {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (hA : maximalIdeal A = Ideal.span {(p : A)}) (hB : maximalIdeal B = Ideal.span {(p : B)})
    (f : A →+* B) : IsLocalHom f :=
  (isPUniformized_iff.2 ⟨inferInstance, inferInstance, hA⟩).isLocalHom
    (isPUniformized_iff.2 ⟨inferInstance, inferInstance, hB⟩).not_isUnit f

/-- Each ring map between discrete valuation rings with maximal ideal `(p)` is injective. -/
theorem injective_of_maximalIdeal_eq_span (p : ℕ) {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (hA : maximalIdeal A = Ideal.span {(p : A)}) (hB : maximalIdeal B = Ideal.span {(p : B)})
    (f : A →+* B) : Function.Injective f :=
  (isPUniformized_iff.2 ⟨inferInstance, inferInstance, hA⟩).injective
    (isPUniformized_iff.2 ⟨inferInstance, inferInstance, hB⟩).pow_ne_zero f

/-- The residue field of a cover. Let `T` be a local ring that is covered by the images of local ring maps `e i : A i → T`. Then each element of the residue field of `T` is the image of an element of the residue field of some `A i`. So the residue field of a directed union is the union of the images of the residue fields. -/
theorem exists_residueField_map_eq_of_cover {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    [∀ i, IsLocalRing (A i)] {T : Type*} [CommRing T] [IsLocalRing T] (e : ∀ i, A i →+* T)
    [∀ i, IsLocalHom (e i)] (hcov : ∀ x : T, ∃ i y, e i y = x) (z : ResidueField T) :
    ∃ i y, ResidueField.map (e i) y = z := by
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨i, y, rfl⟩ := hcov x
  exact ⟨i, residue (A i) y, ResidueField.map_residue (e i) y⟩

/-- Each element of a localization is a fraction `r / s` with `s` in the submonoid. -/
theorem exists_mk'_eq_of_isLocalization {R : Type*} [CommRing R] (M : Submonoid R) {S : Type*}
    [CommRing S] [Algebra R S] [IsLocalization M S] (z : S) :
    ∃ (r : R) (s : M), IsLocalization.mk' S r s = z := by
  obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective M z
  exact ⟨r, s, h⟩

/-- Let `A` be a local ring and let `ev : A → L` be a surjective ring map to a field that sends nonunits to `0`. Then the residue field of `A` is isomorphic to `L`. -/
theorem nonempty_residueField_ringEquiv_of_surjective {A L : Type*} [CommRing A] [IsLocalRing A]
    [Field L] (ev : A →+* L) (hev : ∀ y, ev y ≠ 0 → IsUnit y) (hs : Function.Surjective ev) :
    Nonempty (ResidueField A ≃+* L) := by
  have : IsLocalHom ev := ⟨fun y hy => hev y hy.ne_zero⟩
  refine ⟨RingEquiv.ofBijective (ResidueField.lift ev)
    ⟨(ResidueField.lift ev).injective, fun z => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hs z
  exact ⟨residue A x, ResidueField.lift_residue_apply ev x⟩

/-- A `p`-uniformized ring with a ring map to a field of characteristic `p` that sends nonunits to `0` has characteristic `0`. Each positive integer is `p ^ e n'` with `n'` prime to `p`, so `n'` maps to a nonzero element and is a unit. -/
theorem IsPUniformized.charZero {p : ℕ} [Fact p.Prime] {A L : Type*} [CommRing A] [Field L]
    [CharP L p] (hA : IsPUniformized p A) (ev : A →+* L) (hev : ∀ y, ev y ≠ 0 → IsUnit y) :
    CharZero A := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hn0
  obtain ⟨e, n', hn', rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn0 p (Fact.out : p.Prime).ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at hn
  have hu : IsUnit (n' : A) := hev _ (by
    rw [map_natCast]
    exact fun h => hn' ((CharP.cast_eq_zero_iff L p n').1 h))
  exact hA.pow_ne_zero e (hu.mul_left_eq_zero.1 hn)

/-- Let `R` be a Noetherian `D`-algebra and let `g : R → L` be a ring map to a field. Assume that the kernel of `g` is `p R`, and that `p` is a nonzerodivisor on `R`. Then the localization of `R` at the kernel of `g` is `p`-uniformized. -/
theorem isPUniformized_localization_ker (p : ℕ) {D R L : Type*} [CommRing D] [CommRing R]
    [IsNoetherianRing R] [Algebra D R] [Field L] (g : R →+* L) [(RingHom.ker g).IsPrime]
    (hker : RingHom.ker g = (Ideal.span {(p : D)}).map (algebraMap D R))
    (hreg : ∀ r : R, (p : R) * r = 0 → r = 0) :
    IsPUniformized p (Localization.AtPrime (RingHom.ker g)) := by
  have hmax : maximalIdeal (Localization.AtPrime (RingHom.ker g)) =
      Ideal.span {(p : Localization.AtPrime (RingHom.ker g))} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker g)
      (Localization.AtPrime (RingHom.ker g)),
      congrArg (Ideal.map (algebraMap R (Localization.AtPrime (RingHom.ker g)))) hker,
      Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  have hreg' : ∀ b : Localization.AtPrime (RingHom.ker g), (p : _) * b = 0 → b = 0 := by
    intro b hb
    obtain ⟨r, s, rfl⟩ := exists_mk'_eq_of_isLocalization (RingHom.ker g).primeCompl b
    rw [← map_natCast (algebraMap R (Localization.AtPrime (RingHom.ker g))) p,
      ← IsLocalization.mk'_one (M := (RingHom.ker g).primeCompl)
        (Localization.AtPrime (RingHom.ker g)),
      ← IsLocalization.mk'_mul, one_mul, IsLocalization.mk'_eq_zero_iff] at hb
    obtain ⟨c, hc⟩ := hb
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨c, hreg _ (by rw [mul_left_comm]; exact hc)⟩
  have hpow : ∀ n : ℕ, (p : Localization.AtPrime (RingHom.ker g)) ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ n ih => exact fun h => ih (hreg' _ (by rw [← pow_succ']; exact h))
  have hnil : ¬ IsNilpotent (p : Localization.AtPrime (RingHom.ker g)) :=
    fun ⟨n, hn⟩ => hpow n hn
  have := isDomain_of_maximalIdeal_eq_span_of_not_isNilpotent hmax hnil
  have := isDiscreteValuationRing_of_maximalIdeal_eq_span_of_not_isNilpotent hmax hnil
  exact isPUniformized_iff.2 ⟨inferInstance, inferInstance, hmax⟩

/-- Let `e` be a ring map from the localization of `R` at a prime `P` to a field. Assume that `e` kills the image of `P`. Then each element `x` with `e x ≠ 0` is a unit. -/
theorem isUnit_of_map_ne_zero_atPrime {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    {L : Type*} [Field L] (e : Localization.AtPrime P →+* L)
    (he : ∀ x ∈ P, e (algebraMap R _ x) = 0) {x : Localization.AtPrime P} (hx : e x ≠ 0) :
    IsUnit x := by
  by_contra hu
  have hm : x ∈ maximalIdeal (Localization.AtPrime P) := (mem_maximalIdeal x).2 (mem_nonunits_iff.2 hu)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)] at hm
  have hle : P.map (algebraMap R (Localization.AtPrime P)) ≤ RingHom.ker e :=
    Ideal.map_le_iff_le_comap.2 fun y hy => RingHom.mem_ker.2 (he y hy)
  exact hx (RingHom.mem_ker.1 (hle hm))

end Uniformized

namespace CohenTower

variable {K : Type u} [Field K]

/-- The evaluation of integer polynomials in the variables `S` at the points of `S`. -/
noncomputable def evalPoly (S : Set K) : MvPolynomial S ℤ →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) Subtype.val

/-- The kernel of the evaluation map is a prime ideal, since `K` is a field. -/
instance (S : Set K) : (RingHom.ker (evalPoly S)).IsPrime := RingHom.ker_isPrime _

/-- The localization of the integer polynomials in the variables `S` at the kernel of the evaluation map. -/
abbrev Loc (S : Set K) : Type u := Localization.AtPrime (RingHom.ker (evalPoly S))

/-- The evaluation map sends the variable `s` to `s`. -/
theorem evalPoly_X (S : Set K) (s : S) : evalPoly S (MvPolynomial.X s) = s :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The evaluation map sends the constant `r` to `r`. -/
theorem evalPoly_C (S : Set K) (r : ℤ) : evalPoly S (MvPolynomial.C r) = r := by
  simp [evalPoly]

/-- The evaluation map is compatible with the renaming of variables along `S ⊆ T`. -/
theorem evalPoly_comp_rename {S T : Set K} (h : S ⊆ T) :
    (evalPoly T).comp (MvPolynomial.rename (Set.inclusion h)).toRingHom = evalPoly S := by
  apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
  intro i
  simp [evalPoly]

/-- The evaluation map is compatible with the renaming of variables along `S ⊆ T`. -/
theorem evalPoly_rename {S T : Set K} (h : S ⊆ T) (q : MvPolynomial S ℤ) :
    evalPoly T (MvPolynomial.rename (Set.inclusion h) q) = evalPoly S q :=
  RingHom.congr_fun (evalPoly_comp_rename h) q

/-- An element outside the kernel of the evaluation map has a nonzero value. -/
theorem evalPoly_ne_zero {S : Set K} (s : (RingHom.ker (evalPoly S)).primeCompl) :
    evalPoly S s ≠ 0 :=
  fun h0 => Ideal.mem_primeCompl_iff.1 s.2 (RingHom.mem_ker.2 h0)

/-- The renaming of variables along `S ⊆ T` sends elements outside the kernel to elements outside the kernel. -/
theorem primeCompl_le_comap {S T : Set K} (h : S ⊆ T) :
    (RingHom.ker (evalPoly S)).primeCompl ≤
      (RingHom.ker (evalPoly T)).primeCompl.comap (MvPolynomial.rename (Set.inclusion h)).toRingHom := by
  intro s hs
  have hs' : evalPoly S s ≠ 0 := evalPoly_ne_zero ⟨s, hs⟩
  change MvPolynomial.rename (Set.inclusion h) s ∈ (RingHom.ker (evalPoly T)).primeCompl
  exact Ideal.mem_primeCompl_iff.2 fun h0 => hs' (by
    rw [← evalPoly_rename h]
    exact RingHom.mem_ker.1 h0)

/-- The map `Loc S → Loc T` for `S ⊆ T`, induced by the renaming of variables. -/
noncomputable def locMap {S T : Set K} (h : S ⊆ T) : Loc S →+* Loc T :=
  IsLocalization.map (Loc T) (MvPolynomial.rename (Set.inclusion h)).toRingHom
    (primeCompl_le_comap h)

/-- The map `Loc S → Loc T` on the image of a polynomial. -/
theorem locMap_algebraMap {S T : Set K} (h : S ⊆ T) (q : MvPolynomial S ℤ) :
    locMap h (algebraMap (MvPolynomial S ℤ) (Loc S) q) =
      algebraMap (MvPolynomial T ℤ) (Loc T) (MvPolynomial.rename (Set.inclusion h) q) :=
  IsLocalization.map_eq (primeCompl_le_comap h) q

/-- The maps `Loc S → Loc T` are compatible with composition. -/
theorem locMap_comp {S T U : Set K} (h1 : S ⊆ T) (h2 : T ⊆ U) :
    (locMap h2).comp (locMap h1) = locMap (h1.trans h2) := by
  apply IsLocalization.ringHom_ext (RingHom.ker (evalPoly S)).primeCompl
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, locMap_algebraMap, MvPolynomial.rename_rename,
    Set.inclusion_comp_inclusion]

/-- The maps `Loc S → Loc T` are compatible with composition. -/
theorem locMap_locMap {S T U : Set K} (h1 : S ⊆ T) (h2 : T ⊆ U) (x : Loc S) :
    locMap h2 (locMap h1 x) = locMap (h1.trans h2) x :=
  RingHom.congr_fun (locMap_comp h1 h2) x

/-- The map `Loc S → Loc S` is the identity. -/
theorem locMap_refl (S : Set K) : locMap (Set.Subset.refl S) = RingHom.id (Loc S) := by
  apply IsLocalization.ringHom_ext (RingHom.ker (evalPoly S)).primeCompl
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, locMap_algebraMap, RingHom.id_apply, Set.inclusion_eq_id,
    MvPolynomial.rename_id_apply]

/-- The map `Loc S → Loc T` is injective. -/
theorem locMap_injective {S T : Set K} (h : S ⊆ T) : Function.Injective (locMap h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨r, s, rfl⟩ := exists_mk'_eq_of_isLocalization (RingHom.ker (evalPoly S)).primeCompl x
  rw [locMap, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  have hc0 : (c : MvPolynomial T ℤ) ≠ 0 := fun h0 => evalPoly_ne_zero c (by rw [h0, map_zero])
  have hr := (mul_eq_zero.1 hc).resolve_left hc0
  have hr0 : r = 0 := MvPolynomial.rename_injective _ (Set.inclusion_injective h)
    (by rw [map_zero]; exact hr)
  rw [hr0, IsLocalization.mk'_zero]

/-- The evaluation map `Loc S → K`. -/
noncomputable def evalLoc (S : Set K) : Loc S →+* K :=
  IsLocalization.lift (M := (RingHom.ker (evalPoly S)).primeCompl) (g := evalPoly S)
    fun s => isUnit_iff_ne_zero.2 (evalPoly_ne_zero s)

/-- The evaluation map `Loc S → K` on the image of a polynomial. -/
theorem evalLoc_algebraMap (S : Set K) (q : MvPolynomial S ℤ) :
    evalLoc S (algebraMap (MvPolynomial S ℤ) (Loc S) q) = evalPoly S q :=
  IsLocalization.lift_eq _ q

/-- The evaluation maps are compatible with the maps `Loc S → Loc T`. -/
theorem evalLoc_locMap {S T : Set K} (h : S ⊆ T) (x : Loc S) :
    evalLoc T (locMap h x) = evalLoc S x := by
  have : (evalLoc T).comp (locMap h) = evalLoc S := by
    apply IsLocalization.ringHom_ext (RingHom.ker (evalPoly S)).primeCompl
    refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply]
    rw [locMap_algebraMap, evalLoc_algebraMap, evalLoc_algebraMap, evalPoly_rename]
  exact RingHom.congr_fun this x

/-- An element of `Loc S` with nonzero value in `K` is a unit. -/
theorem isUnit_of_evalLoc_ne_zero {S : Set K} {x : Loc S} (hx : evalLoc S x ≠ 0) : IsUnit x :=
  isUnit_of_map_ne_zero_atPrime (RingHom.ker (evalPoly S)) (evalLoc S)
    (fun y hy => by rw [evalLoc_algebraMap]; exact RingHom.mem_ker.1 hy) hx

/-- No power of a nonzero natural number is zero in `Loc S`. -/
theorem natCast_pow_ne_zero (S : Set K) {p : ℕ} (hp : p ≠ 0) (n : ℕ) : (p : Loc S) ^ n ≠ 0 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial S ℤ) (Loc S)) :=
    IsLocalization.injective (Loc S) (Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker (evalPoly S)))
  have h1 : (p : MvPolynomial S ℤ) ^ n ≠ 0 := by
    rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial S ℤ), ← map_pow]
    intro h
    apply pow_ne_zero n (show (p : ℤ) ≠ 0 by exact_mod_cast hp)
    exact MvPolynomial.C_injective _ _ (by rw [h, map_zero])
  rw [← map_natCast (algebraMap (MvPolynomial S ℤ) (Loc S)) p, ← map_pow]
  intro h
  exact h1 (hinj (by rw [h, map_zero]))

/-- A stage of the construction. It consists of a subset `S` of `K` and an ideal `J` of `Loc S` such that `Loc S / J` is a discrete valuation ring with maximal ideal `(p)`. -/
structure Obj (p : ℕ) (K : Type u) [Field K] where
  /-- The set of points of `K` that are used. -/
  S : Set K
  /-- The ideal of `Loc S`. -/
  J : Ideal (Loc S)
  /-- The quotient `Loc S / J` is `p`-uniformized. -/
  good : IsPUniformized p (Loc S ⧸ J)

namespace Obj

variable {p : ℕ}

/-- The order on stages. We have `a ≤ b` if `a.S ⊆ b.S` and `a.J` is the inverse image of `b.J`. -/
instance : Preorder (Obj p K) where
  le a b := ∃ h : a.S ⊆ b.S, a.J = b.J.comap (locMap h)
  le_refl a := ⟨Set.Subset.refl _, by rw [locMap_refl, Ideal.comap_id]⟩
  le_trans a b c := by
    rintro ⟨h1, e1⟩ ⟨h2, e2⟩
    exact ⟨h1.trans h2, by rw [e1, e2, Ideal.comap_comap, locMap_comp]⟩

/-- The definition of the order on stages. -/
theorem le_iff {a b : Obj p K} : a ≤ b ↔ ∃ h : a.S ⊆ b.S, a.J = b.J.comap (locMap h) :=
  Iff.rfl

/-- If `a ≤ b`, then `a.S ⊆ b.S`. -/
theorem subset_of_le {a b : Obj p K} (h : a ≤ b) : a.S ⊆ b.S := by
  obtain ⟨h', -⟩ := le_iff.1 h
  exact h'

/-- If `a ≤ b`, then `a.J` is the inverse image of `b.J`. -/
theorem mem_iff_of_le {a b : Obj p K} (h : a ≤ b) (h' : a.S ⊆ b.S) (y : Loc a.S) :
    y ∈ a.J ↔ locMap h' y ∈ b.J := by
  obtain ⟨_, hJ⟩ := le_iff.1 h
  rw [hJ, Ideal.mem_comap]

/-- The ideal `J` of a stage lies in the kernel of the evaluation map, since `J` is a proper ideal. -/
theorem evalLoc_eq_zero_of_mem (o : Obj p K) {x : Loc o.S} (hx : x ∈ o.J) :
    evalLoc o.S x = 0 := by
  by_contra h0
  have htop : o.J = ⊤ := Ideal.eq_top_of_isUnit_mem _ hx (isUnit_of_evalLoc_ne_zero h0)
  have := o.good.nontrivial
  have : Subsingleton (Loc o.S ⧸ o.J) := Ideal.Quotient.subsingleton_iff.2 htop
  exact false_of_nontrivial_of_subsingleton (Loc o.S ⧸ o.J)

/-- The evaluation map of a stage, from `Loc S / J` to `K`. -/
noncomputable def ev (o : Obj p K) : Loc o.S ⧸ o.J →+* K :=
  Ideal.Quotient.lift o.J (evalLoc o.S) fun _ hx => o.evalLoc_eq_zero_of_mem hx

/-- The evaluation map of a stage on the class of `x`. -/
theorem ev_mk (o : Obj p K) (x : Loc o.S) : o.ev (Ideal.Quotient.mk o.J x) = evalLoc o.S x :=
  rfl

/-- An element of `Loc S / J` with nonzero value in `K` is a unit. -/
theorem isUnit_of_ev_ne_zero (o : Obj p K) {y : Loc o.S ⧸ o.J} (hy : o.ev y ≠ 0) : IsUnit y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [ev_mk] at hy
  exact (isUnit_of_evalLoc_ne_zero hy).map _

/-- The evaluation map of a stage is a local ring map. -/
theorem isLocalHom_ev (o : Obj p K) : IsLocalHom o.ev :=
  ⟨fun _ hy => o.isUnit_of_ev_ne_zero hy.ne_zero⟩

end Obj

/-- The ring `Loc ∅` is the localization of `ℤ` at `(p)`, so it is `p`-uniformized. -/
theorem isPUniformized_loc_empty (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsPUniformized p (Loc (∅ : Set K)) where
  exists_eq_pow_mul x hx := by
    obtain ⟨r, s, rfl⟩ :=
      exists_mk'_eq_of_isLocalization (RingHom.ker (evalPoly (∅ : Set K))).primeCompl x
    obtain ⟨m, rfl⟩ := MvPolynomial.C_surjective (↥(∅ : Set K)) r
    have hm : m ≠ 0 := by
      rintro rfl
      rw [map_zero, IsLocalization.mk'_zero] at hx
      exact hx rfl
    have hp1 : (p : ℤ).natAbs ≠ 1 := by simp [(Fact.out : p.Prime).ne_one]
    obtain ⟨c, hmc, hc⟩ :=
      (Int.finiteMultiplicity_iff.2 ⟨hp1, hm⟩).exists_eq_pow_mul_and_not_dvd
    generalize multiplicity (p : ℤ) m = k at hmc
    subst hmc
    have hu : IsUnit (IsLocalization.mk' (Loc (∅ : Set K)) (MvPolynomial.C c) s) := by
      apply isUnit_of_evalLoc_ne_zero
      intro h0
      have := congrArg (evalLoc (∅ : Set K))
        (IsLocalization.mk'_spec (Loc (∅ : Set K)) (MvPolynomial.C c) s)
      rw [map_mul, h0, zero_mul, evalLoc_algebraMap, evalPoly_C] at this
      exact hc ((CharP.intCast_eq_zero_iff K p c).1 this.symm)
    refine ⟨k, _, hu, ?_⟩
    rw [map_mul, ← IsLocalization.mul_mk'_eq_mk'_of_mul]
    simp only [map_pow, map_natCast]
  not_isUnit h := by
    have := h.map (evalLoc (∅ : Set K))
    rw [map_natCast, CharP.cast_eq_zero K p] at this
    exact not_isUnit_zero this
  pow_ne_zero n := natCast_pow_ne_zero _ (Fact.out : p.Prime).ne_zero n

/-- The smallest stage, with `S = ∅` and `J = 0`. -/
noncomputable def base (p : ℕ) [Fact p.Prime] [CharP K p] : Obj p K where
  S := ∅
  J := ⊥
  good := (isPUniformized_loc_empty (K := K) p).of_bijective (Ideal.Quotient.mk ⊥)
    ⟨fun x y hxy => by rwa [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at hxy,
      Ideal.Quotient.mk_surjective⟩

section Chain

variable {p : ℕ}

/-- The union of the sets of a family of stages. -/
def supS (c : Set (Obj p K)) : Set K := ⋃ i ∈ c, i.S

/-- The set of each stage of a family lies in the union. -/
theorem subset_supS {c : Set (Obj p K)} {i : Obj p K} (hi : i ∈ c) : i.S ⊆ supS c :=
  Set.subset_biUnion_of_mem (u := fun j : Obj p K => j.S) hi

/-- Each element of `Loc` of the union of a nonempty chain comes from one of the stages. A fraction involves only finitely many variables, and these lie in one stage. -/
theorem exists_locMap_eq {c : Set (Obj p K)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : Loc (supS c)) : ∃ i, ∃ hi : i ∈ c, ∃ y : Loc i.S, locMap (subset_supS hi) y = x := by
  classical
  obtain ⟨q, s, rfl⟩ :=
    exists_mk'_eq_of_isLocalization (RingHom.ker (evalPoly (supS c))).primeCompl x
  obtain ⟨s, hs⟩ := s
  have hdir : DirectedOn (fun i j : Obj p K => i.S ⊆ j.S) c := by
    intro i hi j hj
    obtain ⟨k, hk, hik, hjk⟩ := hc.directedOn i hi j hj
    exact ⟨k, hk, Obj.subset_of_le hik, Obj.subset_of_le hjk⟩
  have hF : (((q.vars ∪ s.vars).image Subtype.val : Finset K) : Set K) ⊆ ⋃ i ∈ c, i.S := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact w.2
  obtain ⟨i, hi, hiF⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hne hF
  have hvars : ∀ r : MvPolynomial (supS c) ℤ, r.vars ⊆ q.vars ∪ s.vars →
      (r.vars : Set (supS c)) ⊆ Set.range (Set.inclusion (subset_supS hi)) := by
    intro r hr v hv
    exact ⟨⟨v, hiF (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hr hv)))⟩, rfl⟩
  obtain ⟨q', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range q _
    (Set.inclusion_injective _) (hvars q fun _ h => Finset.mem_union_left _ h)
  obtain ⟨s', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range s _
    (Set.inclusion_injective _) (hvars s fun _ h => Finset.mem_union_right _ h)
  have hs' : s' ∈ (RingHom.ker (evalPoly i.S)).primeCompl := by
    refine Ideal.mem_primeCompl_iff.2 fun h0 => Ideal.mem_primeCompl_iff.1 hs ?_
    rw [RingHom.mem_ker, evalPoly_rename]
    exact RingHom.mem_ker.1 h0
  refine ⟨i, hi, IsLocalization.mk' (Loc i.S) q' ⟨s', hs'⟩, ?_⟩
  exact (IsLocalization.map_mk' (hy := primeCompl_le_comap (subset_supS hi)) q' ⟨s', hs'⟩).trans rfl

/-- The ideal of the union of a nonempty chain of stages. It is the union of the images of the ideals of the stages. -/
def supJ (c : Set (Obj p K)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    Ideal (Loc (supS c)) where
  carrier := {x | ∃ i, ∃ hi : i ∈ c, ∃ y ∈ i.J, locMap (subset_supS hi) y = x}
  zero_mem' := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, hi, 0, zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨i, hi, y, hy, rfl⟩ ⟨j, hj, z, hz, rfl⟩
    obtain ⟨k, hk, hik, hjk⟩ := hc.directedOn i hi j hj
    refine ⟨k, hk, locMap (Obj.subset_of_le hik) y + locMap (Obj.subset_of_le hjk) z,
      add_mem ((Obj.mem_iff_of_le hik _ y).1 hy) ((Obj.mem_iff_of_le hjk _ z).1 hz), ?_⟩
    rw [map_add, locMap_locMap, locMap_locMap]
  smul_mem' := by
    rintro x _ ⟨i, hi, y, hy, rfl⟩
    obtain ⟨j, hj, z, rfl⟩ := exists_locMap_eq hc hne x
    obtain ⟨k, hk, hik, hjk⟩ := hc.directedOn i hi j hj
    refine ⟨k, hk, locMap (Obj.subset_of_le hjk) z * locMap (Obj.subset_of_le hik) y,
      Ideal.mul_mem_left _ _ ((Obj.mem_iff_of_le hik _ y).1 hy), ?_⟩
    rw [smul_eq_mul, map_mul, locMap_locMap, locMap_locMap]

/-- The membership in the ideal of the union of a chain. -/
theorem mem_supJ {c : Set (Obj p K)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : Loc (supS c)) :
    x ∈ supJ c hc hne ↔ ∃ i, ∃ hi : i ∈ c, ∃ y ∈ i.J, locMap (subset_supS hi) y = x :=
  Iff.rfl

/-- The ideal of each stage of a chain is the inverse image of the ideal of the union. -/
theorem locMap_mem_supJ_iff {c : Set (Obj p K)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {i : Obj p K} (hi : i ∈ c) (y : Loc i.S) :
    locMap (subset_supS hi) y ∈ supJ c hc hne ↔ y ∈ i.J := by
  rw [mem_supJ]
  constructor
  · rintro ⟨j, hj, z, hz, heq⟩
    obtain ⟨k, hk, hik, hjk⟩ := hc.directedOn i hi j hj
    have h1 : locMap (Obj.subset_of_le hjk) z = locMap (Obj.subset_of_le hik) y := by
      apply locMap_injective (subset_supS hk)
      rw [locMap_locMap, locMap_locMap]
      exact heq
    rw [Obj.mem_iff_of_le hik (Obj.subset_of_le hik), ← h1]
    exact (Obj.mem_iff_of_le hjk (Obj.subset_of_le hjk) z).1 hz
  · intro hy
    exact ⟨i, hi, y, hy, rfl⟩

/-- The union of a nonempty chain of stages is a stage. This uses the direct limit lemma `Singularity.Algebra.IsPUniformized.of_cover`. -/
noncomputable def top (c : Set (Obj p K)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    Obj p K where
  S := supS c
  J := supJ c hc hne
  good := by
    refine IsPUniformized.of_cover (ι := c) (A := fun i => Loc i.1.S ⧸ i.1.J)
      (fun i => i.1.good)
      (fun i => Ideal.quotientMap (supJ c hc hne) (locMap (subset_supS i.2))
        fun y hy => (locMap_mem_supJ_iff hc hne i.2 y).2 hy)
      (fun i => Ideal.quotientMap_injective' fun y hy => (locMap_mem_supJ_iff hc hne i.2 y).1 hy)
      ?_
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi, y, rfl⟩ := exists_locMap_eq hc hne x
    exact ⟨⟨i, hi⟩, Ideal.Quotient.mk _ y, Ideal.quotientMap_mk⟩

/-- Each stage of a nonempty chain lies below the union. -/
theorem le_top {c : Set (Obj p K)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) {i : Obj p K}
    (hi : i ∈ c) : i ≤ top c hc hne :=
  Obj.le_iff.2 ⟨subset_supS hi, Ideal.ext fun y => (locMap_mem_supJ_iff hc hne hi y).symm⟩

end Chain

section Step

variable {p : ℕ}

/-- A ring map from the polynomials in the variables `S ∪ {a}` that extends a given map on `Loc S` and sends `a` to `b`. -/
theorem exists_mvPolynomial_hom {S : Set K} {a : K} (ha : a ∉ S) {B : Type*} [CommRing B]
    (κ : Loc S →+* B) (b : B) :
    ∃ ψP : MvPolynomial (insert a S : Set K) ℤ →+* B,
      (∀ q, ψP (MvPolynomial.rename (Set.inclusion (Set.subset_insert a S)) q) =
        κ (algebraMap (MvPolynomial S ℤ) (Loc S) q)) ∧
      ψP (MvPolynomial.X ⟨a, Set.mem_insert a S⟩) = b := by
  classical
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom B) fun s => if hs : (s : K) ∈ S then
    κ (algebraMap (MvPolynomial S ℤ) (Loc S) (MvPolynomial.X ⟨s, hs⟩)) else b, fun q => ?_, ?_⟩
  · have : (MvPolynomial.eval₂Hom (Int.castRingHom B) fun s : (insert a S : Set K) =>
        if hs : (s : K) ∈ S then
          κ (algebraMap (MvPolynomial S ℤ) (Loc S) (MvPolynomial.X ⟨s, hs⟩)) else b).comp
        (MvPolynomial.rename (Set.inclusion (Set.subset_insert a S))).toRingHom =
        κ.comp (algebraMap (MvPolynomial S ℤ) (Loc S)) := by
      apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
      intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
      split_ifs with hs
      · rfl
      · exact absurd i.2 hs
    exact RingHom.congr_fun this q
  · rw [MvPolynomial.eval₂Hom_X']
    split_ifs with hs
    · exact absurd hs ha
    · rfl

/-- The extension step. Let `o` be a stage and let `a ∉ o.S`. Let `B` be a `p`-uniformized ring with a map `κ : Loc S → B` with kernel `J`, an element `b`, and a map `B → K` that is compatible with the evaluation, sends `b` to `a`, and detects units. Assume that each element of `B` is a fraction of two polynomials in `b` with coefficients from `Loc S`, with a denominator of nonzero value. Then there is a larger stage that contains `a`, with ring `B`. -/
theorem exists_le_of_extension (o : Obj p K) {a : K} (ha : a ∉ o.S) {B : Type u} [CommRing B]
    (hB : IsPUniformized p B) (κ : Loc o.S →+* B) (hκ : RingHom.ker κ = o.J) (b : B)
    (evB : B →+* K) (hev : ∀ x, evB (κ x) = evalLoc o.S x) (hb : evB b = a)
    (hunit : ∀ y, evB y ≠ 0 → IsUnit y)
    (hgen : ∀ x : B, ∃ y z : (Loc o.S)[X], evB (z.eval₂ κ b) ≠ 0 ∧
      x * z.eval₂ κ b = y.eval₂ κ b) :
    ∃ o' : Obj p K, o ≤ o' ∧ a ∈ o'.S := by
  have hsub : o.S ⊆ insert a o.S := Set.subset_insert a o.S
  obtain ⟨ψP, hψP, hψa⟩ := exists_mvPolynomial_hom ha κ b
  have hevP : ∀ q, evB (ψP q) = evalPoly (insert a o.S) q := by
    have : evB.comp ψP = evalPoly (insert a o.S) := by
      apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
      rintro ⟨s, hs⟩
      rw [RingHom.comp_apply, evalPoly_X]
      rcases Set.mem_insert_iff.1 hs with rfl | hs'
      · rw [hψa, hb]
      · have hX : (MvPolynomial.X ⟨s, hs⟩ : MvPolynomial (insert a o.S : Set K) ℤ) =
            MvPolynomial.rename (Set.inclusion hsub) (MvPolynomial.X ⟨s, hs'⟩) := by
          rw [MvPolynomial.rename_X (R := ℤ) (Set.inclusion hsub) ⟨s, hs'⟩]
        rw [hX, hψP, hev, evalLoc_algebraMap, evalPoly_X]
    exact fun q => RingHom.congr_fun this q
  have hψunit : ∀ s : (RingHom.ker (evalPoly (insert a o.S))).primeCompl, IsUnit (ψP s) :=
    fun s => hunit _ (by rw [hevP]; exact evalPoly_ne_zero s)
  obtain ⟨ψ, hψ1, hψ2⟩ : ∃ ψ : Loc (insert a o.S) →+* B,
      (∀ q, ψ (algebraMap _ _ q) = ψP q) ∧ ∀ x, evB (ψ x) = evalLoc (insert a o.S) x := by
    refine ⟨IsLocalization.lift (S := Loc (insert a o.S)) hψunit,
      IsLocalization.lift_eq hψunit, fun x => ?_⟩
    have : evB.comp (IsLocalization.lift (S := Loc (insert a o.S)) hψunit) =
        evalLoc (insert a o.S) := by
      apply IsLocalization.ringHom_ext (RingHom.ker (evalPoly (insert a o.S))).primeCompl
      refine RingHom.ext fun q => ?_
      simp only [RingHom.comp_apply]
      rw [IsLocalization.lift_eq, hevP, evalLoc_algebraMap]
    exact RingHom.congr_fun this x
  have hψloc : ψ.comp (locMap hsub) = κ := by
    apply IsLocalization.ringHom_ext (RingHom.ker (evalPoly o.S)).primeCompl
    refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply]
    rw [locMap_algebraMap, hψ1, hψP]
  have hJ : o.J = (RingHom.ker ψ).comap (locMap hsub) := by
    rw [RingHom.comap_ker, hψloc, hκ]
  obtain ⟨t, ht⟩ : ∃ t : Loc (insert a o.S), ψ t = b := ⟨_, (hψ1 _).trans hψa⟩
  have hpoly : ∀ y : (Loc o.S)[X], ψ (y.eval₂ (locMap hsub) t) = y.eval₂ κ b := by
    intro y
    rw [Polynomial.hom_eval₂, ht, hψloc]
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨y, z, hz, hxz⟩ := hgen x
    have hZ : IsUnit (z.eval₂ (locMap hsub) t) := by
      apply isUnit_of_evalLoc_ne_zero
      rw [← hψ2, hpoly]
      exact hz
    refine ⟨y.eval₂ (locMap hsub) t * ↑hZ.unit⁻¹, ?_⟩
    rw [map_mul, hpoly, ← hxz, ← hpoly z, mul_assoc, ← map_mul ψ, IsUnit.mul_val_inv, map_one,
      mul_one]
  refine ⟨⟨insert a o.S, RingHom.ker ψ,
    hB.of_bijective (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom
      (RingHom.quotientKerEquivOfSurjective hsurj).symm.bijective⟩,
    Obj.le_iff.2 ⟨hsub, hJ⟩, Set.mem_insert a o.S⟩

/-- The one-step lemma in general form. Let `A` be a `p`-uniformized ring with a ring map `evA : A → K` that sends nonunits to `0`, and let `a ∈ K`. Then there is a `p`-uniformized ring `B` with an injective map `θ : A → B`, an element `b`, and a map `evB : B → K` that extends `evA`, sends `b` to `a`, and sends nonunits to `0`. Each element of `B` is a fraction of two polynomials in `b` with coefficients from `A`, with a denominator of nonzero value. The ring `B` is the localization of `A[X]/(f)` at the kernel of the map to `K`, where `f` is a lift of the minimal polynomial of `a` over the residue field of `A`. -/
theorem exists_step {A : Type u} [CommRing A] (hA : IsPUniformized p A) (evA : A →+* K)
    (hevA : ∀ y, evA y ≠ 0 → IsUnit y) (a : K) :
    ∃ (B : Type u) (_ : CommRing B) (θ : A →+* B) (b : B) (evB : B →+* K),
      IsPUniformized p B ∧ Function.Injective θ ∧ (∀ y, evB (θ y) = evA y) ∧ evB b = a ∧
      (∀ y, evB y ≠ 0 → IsUnit y) ∧
      ∀ x : B, ∃ y z : A[X], evB (z.eval₂ θ b) ≠ 0 ∧ x * z.eval₂ θ b = y.eval₂ θ b := by
  obtain ⟨_, _, hAmax⟩ := isPUniformized_iff.1 hA
  have : IsLocalHom evA := ⟨fun y hy => hevA y hy.ne_zero⟩
  obtain ⟨ι, hι⟩ : ∃ ι : ResidueField A →+* K, ∀ y, ι (residue A y) = evA y :=
    ⟨ResidueField.lift evA, fun y => ResidueField.lift_residue_apply evA y⟩
  let := ι.toAlgebra
  have key : ∀ h : A[X], h.eval₂ (ι.comp (residue A)) a = aeval a (h.map (residue A)) := by
    intro h
    rw [aeval_def, eval₂_map]
    rfl
  obtain ⟨f, hfμ, hf⟩ : ∃ f : A[X], f.map (residue A) = minpoly (ResidueField A) a ∧
      (f = 0 ∨ f.map (residue A) ≠ 0) := by
    by_cases hμ : minpoly (ResidueField A) a = 0
    · exact ⟨0, by rw [Polynomial.map_zero, hμ], Or.inl rfl⟩
    · obtain ⟨f, hf⟩ := Polynomial.map_surjective (residue A) residue_surjective
        (minpoly (ResidueField A) a)
      exact ⟨f, hf, Or.inr (hf ▸ hμ)⟩
  have hfa : f.eval₂ (ι.comp (residue A)) a = 0 := by
    rw [key, hfμ, minpoly.aeval]
  have hdvd : ∀ h : A[X], h.eval₂ (ι.comp (residue A)) a = 0 →
      f.map (residue A) ∣ h.map (residue A) := by
    intro h hh
    rw [hfμ]
    exact minpoly.dvd _ _ (by rw [← key]; exact hh)
  obtain ⟨g, hg⟩ : ∃ g : AdjoinRoot f →+* K, ∀ h,
      g (AdjoinRoot.mk f h) = h.eval₂ (ι.comp (residue A)) a :=
    ⟨AdjoinRoot.lift _ a hfa, fun h => AdjoinRoot.lift_mk hfa h⟩
  have hker := ker_adjoinRoot_eq_map_maximalIdeal ι a f g hg hdvd
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hB : IsPUniformized p (Localization.AtPrime (RingHom.ker g)) :=
    isPUniformized_localization_ker p (D := A) g (by rw [hker, hAmax])
      fun r hr => adjoinRoot_eq_zero_of_mul_eq_zero f hA.irreducible hf r
        (by rw [map_natCast]; exact hr)
  have hθ : Function.Injective ((algebraMap (AdjoinRoot f)
      (Localization.AtPrime (RingHom.ker g))).comp (AdjoinRoot.of f)) :=
    hA.injective hB.pow_ne_zero _
  obtain ⟨evB, hevB⟩ : ∃ evB : Localization.AtPrime (RingHom.ker g) →+* K,
      ∀ r, evB (algebraMap (AdjoinRoot f) (Localization.AtPrime (RingHom.ker g)) r) = g r :=
    ⟨IsLocalization.lift (M := (RingHom.ker g).primeCompl) (g := g) fun s =>
      isUnit_iff_ne_zero.2 fun h0 => Ideal.mem_primeCompl_iff.1 s.2 (RingHom.mem_ker.2 h0),
      IsLocalization.lift_eq _⟩
  have hpolyB : ∀ h : A[X], h.eval₂ ((algebraMap (AdjoinRoot f)
      (Localization.AtPrime (RingHom.ker g))).comp (AdjoinRoot.of f))
        (algebraMap (AdjoinRoot f) (Localization.AtPrime (RingHom.ker g)) (AdjoinRoot.root f)) =
      algebraMap (AdjoinRoot f) (Localization.AtPrime (RingHom.ker g)) (AdjoinRoot.mk f h) := by
    intro h
    rw [← AdjoinRoot.aeval_eq, aeval_def, Polynomial.hom_eval₂, AdjoinRoot.algebraMap_eq]
  refine ⟨Localization.AtPrime (RingHom.ker g), inferInstance, (algebraMap (AdjoinRoot f)
    (Localization.AtPrime (RingHom.ker g))).comp (AdjoinRoot.of f), algebraMap (AdjoinRoot f)
      (Localization.AtPrime (RingHom.ker g)) (AdjoinRoot.root f), evB, hB, hθ, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [RingHom.comp_apply, hevB, ← AdjoinRoot.mk_C, hg, eval₂_C, RingHom.comp_apply, hι]
  · rw [hevB, ← AdjoinRoot.mk_X, hg, eval₂_X]
  · intro y hy
    exact isUnit_of_map_ne_zero_atPrime (RingHom.ker g) evB
      (fun x hx => by rw [hevB]; exact RingHom.mem_ker.1 hx) hy
  · intro x
    obtain ⟨r, s, rfl⟩ := exists_mk'_eq_of_isLocalization (RingHom.ker g).primeCompl x
    obtain ⟨s, hs⟩ := s
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective r
    obtain ⟨s, rfl⟩ := AdjoinRoot.mk_surjective s
    refine ⟨r, s, ?_, ?_⟩
    · rw [hpolyB, hevB]
      exact fun h0 => Ideal.mem_primeCompl_iff.1 hs (RingHom.mem_ker.2 h0)
    · rw [hpolyB, hpolyB]
      exact IsLocalization.mk'_spec _ _ _

/-- The one-step lemma for stages. Each stage `o` with `a ∉ o.S` has a larger stage that contains `a`. This combines `Singularity.Algebra.CohenTower.exists_step` with `Singularity.Algebra.CohenTower.exists_le_of_extension`. -/
theorem exists_le_insert (o : Obj p K) {a : K} (ha : a ∉ o.S) :
    ∃ o' : Obj p K, o ≤ o' ∧ a ∈ o'.S := by
  obtain ⟨B, _, θ, b, evB, hB, hθ, hev, hb, hunit, hgen⟩ :=
    exists_step o.good o.ev (fun y hy => o.isUnit_of_ev_ne_zero hy) a
  refine exists_le_of_extension o ha hB (θ.comp (Ideal.Quotient.mk o.J)) ?_ b evB ?_ hb hunit ?_
  · ext y
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ hθ,
      Ideal.Quotient.eq_zero_iff_mem]
  · intro x
    rw [RingHom.comp_apply, hev, Obj.ev_mk]
  · intro x
    obtain ⟨y, z, hz, hxz⟩ := hgen x
    obtain ⟨y, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk o.J)
      Ideal.Quotient.mk_surjective y
    obtain ⟨z, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk o.J)
      Ideal.Quotient.mk_surjective z
    rw [eval₂_map] at hz
    rw [eval₂_map, eval₂_map] at hxz
    exact ⟨y, z, hz, hxz⟩

end Step

/-- There is a maximal stage, by Zorn's lemma. -/
theorem exists_isMax (p : ℕ) [Fact p.Prime] [CharP K p] : ∃ m : Obj p K, IsMax m := by
  have : Nonempty (Obj p K) := ⟨base p⟩
  exact zorn_le_nonempty fun c hc hne => ⟨top c hc hne, fun _ hi => le_top hc hne hi⟩

/-- The set of a maximal stage is all of `K`. -/
theorem Obj.S_eq_univ_of_isMax {p : ℕ} {m : Obj p K} (hm : IsMax m) : m.S = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  by_contra ha
  obtain ⟨o', hle, ho'⟩ := exists_le_insert m ha
  exact ha (Obj.subset_of_le (hm hle) ho')

end CohenTower

open CohenTower in
/-- Volume 1, Theorem 4.4.9 of the handbook, part 1, the first step of the proof of existence. Let `K` be a field of characteristic `p`. Then there is a discrete valuation ring `B` of characteristic `0` with maximal ideal `(p)` and with a residue field that is isomorphic to `K`. The ring `B` is the ring of a maximal stage of the construction. -/
theorem exists_isDiscreteValuationRing_residueField_ringEquiv (p : ℕ) [Fact p.Prime]
    (K : Type u) [Field K] [CharP K p] :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B),
      CharZero B ∧ maximalIdeal B = Ideal.span {(p : B)} ∧ Nonempty (ResidueField B ≃+* K) := by
  obtain ⟨m, hm⟩ := exists_isMax (K := K) p
  have hS := Obj.S_eq_univ_of_isMax hm
  obtain ⟨_, _, hmax⟩ := isPUniformized_iff.1 m.good
  obtain ⟨m, hm⟩ := exists_isMax (K := K) p
  have hS := Obj.S_eq_univ_of_isMax hm
  obtain ⟨_, _, hmax⟩ := isPUniformized_iff.1 m.good
  refine ⟨Loc m.S ⧸ m.J, inferInstance, inferInstance, inferInstance,
    m.good.charZero m.ev (fun y hy => m.isUnit_of_ev_ne_zero hy), hmax,
    nonempty_residueField_ringEquiv_of_surjective m.ev (fun y hy => m.isUnit_of_ev_ne_zero hy)
      fun y => ?_⟩
  have hy : y ∈ m.S := by
    rw [hS]
    exact Set.mem_univ y
  exact ⟨Ideal.Quotient.mk m.J (algebraMap (MvPolynomial m.S ℤ) (Loc m.S)
    (MvPolynomial.X ⟨y, hy⟩)), by rw [Obj.ev_mk, evalLoc_algebraMap, evalPoly_X]⟩

/-- Volume 1, Theorem 4.4.9 of the handbook, part 1, the existence for every field of characteristic `p`. Let `K` be a field of characteristic `p`. Then `K` has a Cohen ring `C`. The ring `C` is a complete discrete valuation ring of characteristic `0`, its maximal ideal is `(p)`, and its residue field is isomorphic to `K`. The field `K` need not be perfect or finitely generated. -/
theorem exists_isCohenRing_of_charP (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C),
      CharZero C ∧ maximalIdeal C = Ideal.span {(p : C)} ∧ IsAdicComplete (maximalIdeal C) C ∧
        Nonempty (ResidueField C ≃+* K) := by
  obtain ⟨B, _, _, _, _, hB, ⟨e⟩⟩ := exists_isDiscreteValuationRing_residueField_ringEquiv p K
  obtain ⟨C, _, _, _, c1, c2, c3, ⟨e'⟩⟩ := exists_isCohenRing_of_isDiscreteValuationRing p hB
  exact ⟨C, inferInstance, inferInstance, inferInstance, c1, c2, c3, ⟨e'.trans e⟩⟩

end Singularity.Algebra
