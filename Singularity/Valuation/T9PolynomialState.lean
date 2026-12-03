/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PolynomialState
import Singularity.Algebra.PolynomialRegular

/-!
# The polynomial extension of a state, with the dimension

This file is a step to Target T9 of the milestone S13 (issue #677, Level 3, boxes D2 to D4). It proves Volume 9, Lemma 3.45.17 of the handbook for one variable with the dimension formula and the regular system of parameters. The form without the dimension is `Singularity.PolynomialState.exists_isState_polynomial` (box C1 of issue #676). It gives the state `(R', D_E ∪ {t})`.

Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `(R_E, D_E)` be a state of `E` for the restriction of `W`. Let `t ∈ F` be transcendental over `E` with `ν(t) > 0`, and let `F = E(t)`. Let `𝔪` be the maximal ideal of `R_E`. Then the ring `R' = R_E[t]_{(𝔪, t)}` is a regular local ring of dimension `dim R_E + 1`, essentially of finite type over `k`, with fraction field `F` and dominated by `W`. The pair `(R', D_E)` is a state of `F`, and `D_E` together with `t` is a part of a regular system of parameters of `R'`.

The construction works for a general local ring `S` with an injective map `S[X] → F`, `f ↦ f(t)`. So the case of several variables `t_1, ..., t_s` can follow by induction: apply the construction to `S = R'` and the next variable.

## Main definitions

* `Singularity.T9PolynomialState.evalMap`: the map `S[X] → F`, `f ↦ f(t)`, for a `k`-algebra map `ι : S → F`.
* `Singularity.T9PolynomialState.extension`: the ring `R' = S[t]_{(𝔪, t)}` as a `k`-subalgebra of `F`: the elements `z` with `z c ∈ S[t]` for an element `c ∈ S[t]` of value `1`.
* `Singularity.T9PolynomialState.baseMap` and `Singularity.T9PolynomialState.var`: the map `S → R'` and the element `t` of `R'`.
* `Singularity.T9PolynomialState.subalgebraMap`: the map `R_E → F` for a `k`-subalgebra `R_E` of `E`.

## Main results

For a general local ring `S`:

* `Singularity.T9PolynomialState.mem_extension_iff`: each element of `R'` is `p(t) / q(t)` with `p, q ∈ S[X]` and `q(0)` a unit of `S`.
* `Singularity.T9PolynomialState.isUnit_of_valuation_eq_one`: rule (U) for `R'`. An element of `R'` of value `1` is a unit of `R'`.
* `Singularity.T9PolynomialState.isUnit_one_add_mul`: for `r ∈ R'` the element `1 + t r` is a unit of `R'`.
* `Singularity.T9PolynomialState.isLocalization`: `R'` is the localization of `S[X]` at `(𝔪, X)`.
* `Singularity.T9PolynomialState.isRegularSystemOfParameters_union_var`: a regular system of parameters of `S`, together with `t`, is a regular system of parameters of `R'`, and `dim R' = dim S + 1`.
* `Singularity.T9PolynomialState.isRegularLocalRing_extension` and `Singularity.T9PolynomialState.ringKrullDim_extension`: if `S` is regular, then `R'` is regular of dimension `dim S + 1`.
* `Singularity.T9PolynomialState.isState_extension`: the pair `(R', D)` is a state of `F`.

For a state of a subfield `E`:

* `Singularity.T9PolynomialState.exists_isState_polynomial_regular`: Lemma 3.45.17 for one variable with the dimension, and with the data that Steps 3 to 5 of the proof of Theorem 3.58.7 use.
* `Singularity.T9PolynomialState.isMonomial_map`, `Singularity.T9PolynomialState.dividesIn_map` and `Singularity.T9PolynomialState.isTotallyOrderedByDivisibility_map`: monomials and divisibility in `R_E` give monomials and divisibility in `R'`.

## The proof

The map `S[X] → F`, `f ↦ f(t)`, is injective, because `t` is transcendental. Write `f = f(0) + X g`. Then `ν(f(t)) > 0` if and only if `f(0) ∈ 𝔪`, because `ν > 0` on `𝔪` and `ν(t) > 0`. So the center of `W` on `S[X]` is the ideal `(𝔪, X)`. The ring `R'` of the elements `z` with `z q(t) = p(t)` and `ν(q(t)) = 0` is the localization of `S[X]` at this ideal. The algebra of `Singularity.PolynomialRegular` gives the regular system of parameters and the dimension. The ring `R'` lies in `W`, and an element of `R'` of value `0` has its inverse in `R'`. This gives the domination. The ring `R'` is a localization of `S[X]`, so it is essentially of finite type over `k`. Each element of `F = E(t)` is `a(t) / b(t)` with `a, b ∈ E[X]`, and clearing the denominators of the coefficients gives `a, b ∈ R_E[X]`. So `F` is the fraction field of `R'`.

## What is not proved

* The case of several variables. The construction is written so that an induction can apply it to `S = R'`, and the induction is not in this file.
* Target T9 itself (`Singularity.PropertyMPseudoLimitStep`) is not proved in this file. `Singularity.T9Assembly.propertyMPseudoLimitStep_holds` proves it with the form without the dimension, and it does not use this file.

## References

* The handbook, Volume 9, Section 3.45, Lemma 3.45.17 and Step 2 of the proof of Proposition 3.45.10.
* The handbook, Volume 9, Section 3.58, Theorem 3.58.7, Step 3.
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T9PolynomialState

open PolynomialRegular

/-! ### The ring `S[t]_{(𝔪, t)}` inside `F` -/

section Center

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (W : ValuationSubring F)
  {S : Type*} [CommRing S] [Algebra k S] (ι : S →ₐ[k] F) (t : F)

/-- **The evaluation at `t`.** The map `S[X] → F`, `f ↦ f(t)`, where the coefficients are mapped to `F` by `ι`. -/
noncomputable def evalMap : S[X] →+* F :=
  eval₂RingHom (ι : S →+* F) t

theorem evalMap_apply (f : S[X]) : evalMap ι t f = f.eval₂ (ι : S →+* F) t :=
  rfl

theorem evalMap_C (a : S) : evalMap ι t (C a) = ι a :=
  eval₂_C _ _

theorem evalMap_X : evalMap ι t X = t :=
  eval₂_X _ _

/-- **The ring `R' = S[t]_{(𝔪, t)}`.** The `k`-subalgebra of `F` of the elements `z` with `z c ∈ S[t]` for an element `c ∈ S[t]` of value `1`. Under the hypotheses of `Singularity.T9PolynomialState.isLocalization` it is the localization of `S[X]` at `(𝔪, X)`. -/
noncomputable def extension : Subalgebra k F :=
  { centerSubring W (evalMap ι t).range with
    algebraMap_mem' := fun c => le_centerSubring _
      ⟨C (algebraMap k S c), by rw [evalMap_C, AlgHom.commutes]⟩ }

theorem mem_extension {z : F} :
    z ∈ extension W ι t ↔ ∃ a ∈ (evalMap ι t).range, ∃ c ∈ (evalMap ι t).range,
      W.valuation c = 1 ∧ z * c = a :=
  Iff.rfl

theorem evalMap_mem_extension (f : S[X]) : evalMap ι t f ∈ extension W ι t :=
  le_centerSubring _ ⟨f, rfl⟩

/-- The map `S[X] → R'`, `f ↦ f(t)`. -/
noncomputable def polyMap : S[X] →+* extension W ι t :=
  (evalMap ι t).codRestrict (extension W ι t) (evalMap_mem_extension W ι t)

/-- The map `S → R'`. -/
noncomputable def baseMap : S →+* extension W ι t :=
  (polyMap W ι t).comp C

/-- The element `t` of `R'`. -/
noncomputable def var : extension W ι t :=
  polyMap W ι t X

@[simp]
theorem coe_polyMap (f : S[X]) : (polyMap W ι t f : F) = evalMap ι t f :=
  rfl

@[simp]
theorem coe_baseMap (a : S) : (baseMap W ι t a : F) = ι a :=
  evalMap_C ι t a

@[simp]
theorem coe_var : (var W ι t : F) = t :=
  evalMap_X ι t

theorem map_mem_extension (a : S) : ι a ∈ extension W ι t := by
  have h := evalMap_mem_extension W ι t (C a)
  rwa [evalMap_C] at h

theorem mem_extension_self : t ∈ extension W ι t := by
  have h := evalMap_mem_extension W ι t X
  rwa [evalMap_X] at h

variable {W ι t}

/-- The image of a unit of `S` is a unit of `R'` (rule (D)). -/
theorem isUnit_baseMap {a : S} (ha : IsUnit a) : IsUnit (baseMap W ι t a) :=
  ha.map _

/-- The inverse of an element of `R'` of value `1` is in `R'`. -/
theorem inv_mem_extension {z : F} (hz : z ∈ extension W ι t) (hz1 : W.valuation z = 1) :
    z⁻¹ ∈ extension W ι t :=
  inv_mem_centerSubring hz hz1

/-- **Rule (U) for `R'`.** An element of `R'` of value `1` is a unit of `R'`. -/
theorem isUnit_of_valuation_eq_one {z : extension W ι t} (hz : W.valuation (z : F) = 1) :
    IsUnit z := by
  have hz0 : (z : F) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hz
    exact zero_ne_one hz
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, inv_mem_extension z.2 hz⟩, Subtype.ext ?_⟩
  change (z : F) * (z : F)⁻¹ = 1
  exact mul_inv_cancel₀ hz0

/-- The values `f(t)` for `f ∈ S[X]` lie in `W`. -/
theorem evalMap_mem (hS : ∀ a, ι a ∈ W) (ht : W.valuation t < 1) (f : S[X]) :
    evalMap ι t f ∈ W := by
  have htW : t ∈ W := (W.valuation_le_one_iff t).mp ht.le
  rw [evalMap_apply, eval₂_eq_sum_range]
  exact Subring.sum_mem W.toSubring fun i _ => Subring.mul_mem _ (hS _) (Subring.pow_mem _ htW _)

/-- **`R' ⊆ W`.** -/
theorem mem_of_mem_extension (hS : ∀ a, ι a ∈ W) (ht : W.valuation t < 1) {z : F}
    (hz : z ∈ extension W ι t) : z ∈ W :=
  centerSubring_le_toSubring (by rintro _ ⟨f, rfl⟩; exact evalMap_mem hS ht f) hz

/-- **Domination.** An element of `R'` that is not a unit of `R'` has value less than `1`. -/
theorem valuation_lt_one_of_not_isUnit (hS : ∀ a, ι a ∈ W) (ht : W.valuation t < 1)
    (z : extension W ι t) (hz : ¬ IsUnit z) : W.valuation (z : F) < 1 :=
  lt_of_le_of_ne ((W.valuation_le_one_iff _).mpr (mem_of_mem_extension hS ht z.2))
    fun h => hz (isUnit_of_valuation_eq_one h)

/-- **The units `1 + t r`.** For `r ∈ R'` the element `1 + t r` is a unit of `R'`. -/
theorem isUnit_one_add_mul (hS : ∀ a, ι a ∈ W) (ht : W.valuation t < 1)
    (r : extension W ι t) : IsUnit (1 + var W ι t * r) := by
  apply isUnit_of_valuation_eq_one
  change W.valuation (1 + (var W ι t : F) * r) = 1
  have hr : W.valuation (r : F) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (mem_of_mem_extension hS ht r.2)
  have hlt : W.valuation ((var W ι t : F) * r) < W.valuation 1 := by
    rw [map_mul, map_one, coe_var]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hr) (by rwa [mul_one])
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_one]

/-- The image of a unit of `S` has value `1`. -/
theorem valuation_map_eq_one (hS : ∀ a, ι a ∈ W) {a : S} (ha : IsUnit a) :
    W.valuation (ι a) = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  exact valuation_eq_one_of_mul_eq_one (V := W) (hS a) (hS b) (by rw [← map_mul, hb, map_one])

/-- **The fraction field of `R'`.** If each element of `F` is a quotient `p(t) / q(t)` with `p, q ∈ S[X]`, then `F` is the fraction field of `R'`. -/
theorem isFractionRing_extension
    (hgen : ∀ y : F, ∃ p q : S[X], evalMap ι t q ≠ 0 ∧ y * evalMap ι t q = evalMap ι t p) :
    IsFractionRing (extension W ι t) F :=
  IsFractionRing.of_field _ _ fun y => by
    obtain ⟨p, q, hq, h⟩ := hgen y
    exact ⟨polyMap W ι t p, polyMap W ι t q, eq_div_of_mul_eq hq h⟩

section Local

variable [IsLocalRing S]

/-- **The center of `W` on `S[X]` is `(𝔪, X)`.** For `f ∈ S[X]` the value of `f(t)` is less than `1` if and only if `f(0) ∈ 𝔪`. -/
theorem valuation_evalMap_lt_one_iff (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1) (f : S[X]) :
    W.valuation (evalMap ι t f) < 1 ↔ f ∈ originIdeal S := by
  have hf : evalMap ι t f = ι (f.coeff 0) + t * evalMap ι t f.divX := by
    conv_lhs => rw [← X_mul_divX_add f]
    rw [map_add, map_mul, evalMap_X, evalMap_C]
    ring
  have hlt : W.valuation (t * evalMap ι t f.divX) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt
      (mul_le_mul' le_rfl ((W.valuation_le_one_iff _).mpr (evalMap_mem hS ht _)))
      (by rwa [mul_one])
  rw [mem_originIdeal, hf, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  by_cases h0 : IsUnit (f.coeff 0)
  · have h1 := valuation_map_eq_one hS h0
    rw [Valuation.map_add_eq_of_lt_left _ (h1 ▸ hlt), h1]
    exact ⟨fun h => absurd h (lt_irrefl 1), fun h => absurd h0 h⟩
  · exact ⟨fun _ => h0, fun _ => Valuation.map_add_lt _ (hdom _ h0) hlt⟩

/-- For `f ∈ S[X]` the value of `f(t)` is `1` if and only if `f ∉ (𝔪, X)`. -/
theorem valuation_evalMap_eq_one_iff (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1) (f : S[X]) :
    W.valuation (evalMap ι t f) = 1 ↔ f ∉ originIdeal S := by
  rw [← valuation_evalMap_lt_one_iff hS hdom ht f]
  have hle := (W.valuation_le_one_iff _).mpr (evalMap_mem hS ht f)
  exact ⟨fun h => h ▸ lt_irrefl _, fun h => le_antisymm hle (not_lt.mp h)⟩

/-- **The elements of `R'`.** An element `z` of `F` lies in `R'` if and only if `z q(t) = p(t)` for polynomials `p, q ∈ S[X]` such that `q(0)` is a unit of `S`. -/
theorem mem_extension_iff (hS : ∀ a, ι a ∈ W) (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1)
    (ht : W.valuation t < 1) {z : F} :
    z ∈ extension W ι t ↔
      ∃ p q : S[X], IsUnit (q.coeff 0) ∧ z * evalMap ι t q = evalMap ι t p := by
  rw [mem_extension]
  constructor
  · rintro ⟨_, hb, _, hc, hc1, hz⟩
    obtain ⟨p, rfl⟩ := RingHom.mem_range.mp hb
    obtain ⟨q, rfl⟩ := RingHom.mem_range.mp hc
    exact ⟨p, q, notMem_originIdeal.mp ((valuation_evalMap_eq_one_iff hS hdom ht q).mp hc1), hz⟩
  · rintro ⟨p, q, hq, hz⟩
    exact ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩,
      (valuation_evalMap_eq_one_iff hS hdom ht q).mpr (notMem_originIdeal.mpr hq), hz⟩

/-- **`R'` is the localization of `S[X]` at `(𝔪, X)`.** The map `S[X] → R'` is `f ↦ f(t)`. -/
theorem isLocalization (hinj : Function.Injective (evalMap ι t)) (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1) :
    letI := (polyMap W ι t).toAlgebra
    IsLocalization (originIdeal S).primeCompl (extension W ι t) := by
  let := (polyMap W ι t).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun a => ?_, fun w => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · apply isUnit_of_valuation_eq_one
    exact (valuation_evalMap_eq_one_iff hS hdom ht a).mpr a.2
  · obtain ⟨_, hb, _, hc, hc1, hz⟩ := (mem_extension W ι t).mp w.2
    obtain ⟨p, rfl⟩ := RingHom.mem_range.mp hb
    obtain ⟨q, rfl⟩ := RingHom.mem_range.mp hc
    exact ⟨(p, ⟨q, (valuation_evalMap_eq_one_iff hS hdom ht q).mp hc1⟩), Subtype.ext hz⟩
  · rw [hinj (congrArg Subtype.val hab)]

/-- **`R'` is essentially of finite type over `k`.** It is a localization of `S[X]`. -/
theorem essFiniteType_extension [Algebra.EssFiniteType k S]
    (hinj : Function.Injective (evalMap ι t)) (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1) :
    Algebra.EssFiniteType k (extension W ι t) := by
  let := (polyMap W ι t).toAlgebra
  have : IsLocalization (originIdeal S).primeCompl (extension W ι t) :=
    isLocalization hinj hS hdom ht
  have : IsScalarTower k S[X] (extension W ι t) := IsScalarTower.of_algebraMap_eq fun c => by
    refine Subtype.ext ?_
    change algebraMap k F c = evalMap ι t (algebraMap k S[X] c)
    rw [Polynomial.algebraMap_apply, evalMap_C, AlgHom.commutes]
  have : Algebra.EssFiniteType k S[X] := Algebra.EssFiniteType.comp k S S[X]
  have : Algebra.EssFiniteType S[X] (extension W ι t) :=
    .of_isLocalization _ (originIdeal S).primeCompl
  exact Algebra.EssFiniteType.comp k S[X] (extension W ι t)

variable [IsNoetherianRing S]

/-- **The parameters of `R'`** (Volume 9, Lemma 3.45.17 of the handbook, for one variable). Let `s` be a regular system of parameters of `S`. Then `t` is not an image of an element of `s`, the images of `s` together with `t` are a regular system of parameters of `R'`, and `dim R' = dim S + 1`. -/
theorem isRegularSystemOfParameters_union_var (hinj : Function.Injective (evalMap ι t))
    (hS : ∀ a, ι a ∈ W) (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1)
    (ht : W.valuation t < 1) [IsLocalRing (extension W ι t)] {s : Finset S}
    (hs : IsRegularSystemOfParameters s) :
    Disjoint (s.image (baseMap W ι t)) {var W ι t} ∧
      IsRegularSystemOfParameters (s.image (baseMap W ι t) ∪ {var W ι t}) ∧
      ringKrullDim (extension W ι t) = ringKrullDim S + 1 := by
  let := (polyMap W ι t).toAlgebra
  have : IsLocalization (originIdeal S).primeCompl (extension W ι t) :=
    isLocalization hinj hS hdom ht
  have h := isRegularSystemOfParameters_union_X (B := extension W ι t) hs
  have e1 : (fun r => algebraMap S[X] (extension W ι t) (C r)) = baseMap W ι t := rfl
  have e2 : algebraMap S[X] (extension W ι t) X = var W ι t := rfl
  rw [e1, e2] at h
  convert h

/-- **A part of a regular system of parameters of `R'`.** If `D` is a part of a regular system of parameters of `S`, then the image of `D` together with `t` is a part of a regular system of parameters of `R'`. -/
theorem isPart_extension (hinj : Function.Injective (evalMap ι t)) (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1)
    [IsLocalRing (extension W ι t)] {D : Finset S} (hD : IsPartOfRegularSystemOfParameters D) :
    IsPartOfRegularSystemOfParameters (D.image (baseMap W ι t) ∪ {var W ι t}) := by
  obtain ⟨s₀, -, hrs⟩ := hD
  let := (polyMap W ι t).toAlgebra
  have : IsLocalization (originIdeal S).primeCompl (extension W ι t) :=
    isLocalization hinj hS hdom ht
  have h := isPart_image_union_X (B := extension W ι t) hrs
  have e1 : (fun r => algebraMap S[X] (extension W ι t) (C r)) = baseMap W ι t := rfl
  have e2 : algebraMap S[X] (extension W ι t) X = var W ι t := rfl
  rw [e1, e2] at h
  convert h

end Local

section Regular

variable [IsRegularLocalRing S]

/-- **`R'` is a regular local ring** (Volume 9, Lemma 3.45.17 of the handbook, for one variable). -/
theorem isRegularLocalRing_extension (hinj : Function.Injective (evalMap ι t)) (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1) :
    IsRegularLocalRing (extension W ι t) := by
  let := (polyMap W ι t).toAlgebra
  have : IsLocalization (originIdeal S).primeCompl (extension W ι t) :=
    isLocalization hinj hS hdom ht
  have : IsLocalRing (extension W ι t) :=
    PolynomialRegular.isLocalRing S (extension W ι t)
  exact PolynomialRegular.isRegularLocalRing (R := S) (B := extension W ι t)

/-- **The dimension of `R'`** (Volume 9, Lemma 3.45.17 of the handbook, for one variable). If `S` is a regular local ring, then `dim R' = dim S + 1`. -/
theorem ringKrullDim_extension (hinj : Function.Injective (evalMap ι t)) (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1) :
    ringKrullDim (extension W ι t) = ringKrullDim S + 1 := by
  let := (polyMap W ι t).toAlgebra
  have : IsLocalization (originIdeal S).primeCompl (extension W ι t) :=
    isLocalization hinj hS hdom ht
  have : IsLocalRing (extension W ι t) :=
    PolynomialRegular.isLocalRing S (extension W ι t)
  exact PolynomialRegular.ringKrullDim_eq (R := S) (B := extension W ι t)

/-- **The state `(R', D)`** (Volume 9, Lemma 3.45.17 of the handbook, for one variable). Let `S` be a regular local ring, essentially of finite type over `k`, with an injective map `S[X] → F`, `f ↦ f(t)`, with image in `W`, such that the non-units of `S` and `t` have value less than `1`. Let each element of `F` be a quotient `p(t) / q(t)`, and let `D` be a part of a regular system of parameters of `S`. Then `(R', D)` is a state of `F` for `W`. -/
theorem isState_extension [Algebra.EssFiniteType k S]
    (hinj : Function.Injective (evalMap ι t)) (hS : ∀ a, ι a ∈ W)
    (hdom : ∀ a, ¬ IsUnit a → W.valuation (ι a) < 1) (ht : W.valuation t < 1)
    (hgen : ∀ y : F, ∃ p q : S[X], evalMap ι t q ≠ 0 ∧ y * evalMap ι t q = evalMap ι t p)
    {D : Finset S} (hD : IsPartOfRegularSystemOfParameters D) :
    IsState W (extension W ι t) (D.image (baseMap W ι t)) := by
  have := isRegularLocalRing_extension hinj hS hdom ht
  refine ⟨this, essFiniteType_extension hinj hS hdom ht, isFractionRing_extension hgen,
    fun a => mem_of_mem_extension hS ht a.2, fun a ha => valuation_lt_one_of_not_isUnit hS ht a ha,
    ?_⟩
  exact (isPart_extension hinj hS hdom ht hD).mono Finset.subset_union_left

end Regular

end Center

/-! ### The polynomial extension of a state of a subfield -/

section Field

variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
  [IsScalarTower k E F]

variable (F) in
/-- The map `R_E → F` for a `k`-subalgebra `R_E` of `E`. -/
noncomputable def subalgebraMap (A : Subalgebra k E) : A →ₐ[k] F :=
  (IsScalarTower.toAlgHom k E F).comp A.val

theorem subalgebraMap_apply {A : Subalgebra k E} (a : A) :
    subalgebraMap F A a = algebraMap E F a :=
  rfl

/-- The map `R_E[X] → F` is `f ↦ f(t)`, with the coefficients in `E`. -/
theorem evalMap_subalgebraMap {A : Subalgebra k E} (t : F) (f : A[X]) :
    evalMap (subalgebraMap F A) t f = aeval t (f.map (algebraMap A E)) := by
  rw [evalMap_apply, aeval_def, eval₂_map]
  rfl

/-- For `t` transcendental over `E`, the map `R_E[X] → F`, `f ↦ f(t)`, is injective. -/
theorem injective_evalMap (A : Subalgebra k E) {t : F} (ht : Transcendental E t) :
    Function.Injective (evalMap (subalgebraMap F A) t) := by
  intro f g h
  rw [evalMap_subalgebraMap, evalMap_subalgebraMap] at h
  exact Polynomial.map_injective _ Subtype.val_injective (transcendental_iff_injective.mp ht h)

/-- **The fraction field.** Let `E` be the fraction field of `R_E`, let `t` be transcendental over `E`, and let `F = E(t)`. Then each element of `F` is `p(t) / q(t)` with `p, q ∈ R_E[X]` and `q(t) ≠ 0`. -/
theorem exists_mul_evalMap_eq (A : Subalgebra k E) [IsFractionRing A E] {t : F}
    (htop : IntermediateField.adjoin E {t} = ⊤) (y : F) :
    ∃ p q : A[X], evalMap (subalgebraMap F A) t q ≠ 0 ∧
      y * evalMap (subalgebraMap F A) t q = evalMap (subalgebraMap F A) t p := by
  have hy : y ∈ IntermediateField.adjoin E {t} := htop ▸ IntermediateField.mem_top
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E y).mp hy
  have hev : ∀ (a : A) (f : E[X]) (f' : A[X]), f'.map (algebraMap A E) = a • f →
      evalMap (subalgebraMap F A) t f' = algebraMap E F a * aeval t f := by
    intro a f f' h
    rw [evalMap_subalgebraMap, h, Subalgebra.smul_def, map_smul, Algebra.smul_def]
  have hne : ∀ a ∈ nonZeroDivisors A, algebraMap E F a ≠ 0 := fun a ha => by
    rw [_root_.map_ne_zero]
    exact fun h0 => nonZeroDivisors.ne_zero ha (Subtype.ext h0)
  by_cases hs0 : aeval t s = 0
  · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
    rw [hs0, div_zero, zero_mul, map_zero]
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) r
  obtain ⟨c, hcM, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) s
  refine ⟨C c * IsLocalization.integerNormalization (nonZeroDivisors A) r,
    C b * IsLocalization.integerNormalization (nonZeroDivisors A) s, ?_, ?_⟩
  · rw [map_mul, evalMap_C, hev c s _ hc, subalgebraMap_apply]
    exact mul_ne_zero (hne b hbM) (mul_ne_zero (hne c hcM) hs0)
  · rw [map_mul, map_mul, evalMap_C, evalMap_C, hev c s _ hc, hev b r _ hb, subalgebraMap_apply,
      subalgebraMap_apply]
    field_simp

/-- **The polynomial extension of a state** (Volume 9, Lemma 3.45.17 of the handbook, for one variable, and Step 3 of the proof of Theorem 3.58.7). Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `(R_E, D_E)` be a state of `E` for the restriction of `W`. Let `t ∈ F` be transcendental over `E` with value less than `1`, and let `F = E(t)`. Then there are a `k`-subalgebra `R'` of `F`, a ring map `ι : R_E → R'` over `F` and the element `t' = t` of `R'` such that:

* `(R', ι(D_E))` is a state of `F` for `W`, and `ι(D_E)` together with `t` is a part of a regular system of parameters of `R'`;
* `dim R' = dim R_E + 1`;
* `ι` is the inclusion `R_E ⊆ F`, `t ∈ R'`, and `R_E ⊆ R'` inside `F`;
* each unit of `R_E` is a unit of `R'` (rule (D));
* the elements of `R'` are the quotients `p(t) / q(t)` with `p, q ∈ R_E[X]` and `q(0)` a unit of `R_E`;
* for each `r ∈ R'` the element `1 + t r` is a unit of `R'`.

The ring `R'` is `R_E[t]_{(𝔪, t)}`. -/
theorem exists_isState_polynomial_regular {W : ValuationSubring F} {A : Subalgebra k E} {D : Finset A}
    (hA : IsState (W.comap (algebraMap E F)) A D) {t : F} (ht : Transcendental E t)
    (htv : W.valuation t < 1) (htop : IntermediateField.adjoin E {t} = ⊤) :
    ∃ (R' : Subalgebra k F) (ι : A →+* R') (t' : R'),
      IsState W R' (D.image ι) ∧
      (∃ _ : IsLocalRing R', IsPartOfRegularSystemOfParameters (D.image ι ∪ {t'})) ∧
      ringKrullDim R' = ringKrullDim A + 1 ∧
      (∀ a : A, (ι a : F) = algebraMap E F a) ∧ (t' : F) = t ∧
      A.map (IsScalarTower.toAlgHom k E F) ≤ R' ∧
      (∀ a : A, IsUnit a → IsUnit (ι a)) ∧
      (∀ x : F, x ∈ R' ↔ ∃ p q : A[X], IsUnit (q.coeff 0) ∧
        x * aeval t (q.map (algebraMap A E)) = aeval t (p.map (algebraMap A E))) ∧
      ∀ r : R', IsUnit (1 + t' * r) := by
  obtain ⟨hreg, hfin, hfrac, hAV, hdom, hpart⟩ := hA
  have hinj := injective_evalMap (F := F) A ht
  have hS : ∀ a, subalgebraMap F A a ∈ W := fun a => hAV a
  have hd : ∀ a, ¬ IsUnit a → W.valuation (subalgebraMap F A a) < 1 := fun a ha =>
    (valuation_comap_lt_one_iff W (algebraMap E F) _).mp (hdom a ha)
  have hgen := exists_mul_evalMap_eq (F := F) A htop
  have hregR := isRegularLocalRing_extension hinj hS hd htv
  refine ⟨extension W (subalgebraMap F A) t, baseMap W (subalgebraMap F A) t,
    var W (subalgebraMap F A) t, isState_extension hinj hS hd htv hgen hpart,
    ⟨inferInstance, isPart_extension hinj hS hd htv hpart⟩, ringKrullDim_extension hinj hS hd htv,
    fun a => coe_baseMap _ _ _ a, coe_var _ _ _, ?_, fun a ha => isUnit_baseMap ha, fun x => ?_,
    isUnit_one_add_mul hS htv⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact map_mem_extension W (subalgebraMap F A) t ⟨a, ha⟩
  · simp only [← evalMap_subalgebraMap]
    exact mem_extension_iff hS hd htv

/-! ### Monomials and divisibility in `R'` -/

variable {A : Subalgebra k E} {R' : Subalgebra k F} (ι : A →+* R')

omit [IsScalarTower k E F] in
/-- **Monomials.** Let `ι : R_E → R'` be the inclusion inside `F`. Then the image of a monomial of `(R_E, D)` is a monomial of `(R', ι(D))`. -/
theorem isMonomial_map (hι : ∀ a : A, (ι a : F) = algebraMap E F a) {D : Finset A} {s : E}
    (hs : IsMonomial A D s) : IsMonomial R' (D.image ι) (algebraMap E F s) := by
  obtain ⟨u, hu, a, rfl⟩ := hs
  have hinj : Function.Injective ι := fun x y h => by
    have h' := congrArg Subtype.val h
    rw [hι, hι] at h'
    exact Subtype.val_injective ((algebraMap E F).injective h')
  refine ⟨ι u, hu.map ι, fun y => a (Function.invFun ι y), ?_⟩
  rw [Finset.prod_image fun x _ y _ h => hinj h, map_mul, map_prod, hι u]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  dsimp only
  rw [Function.leftInverse_invFun hinj x, map_zpow₀, hι]

omit [IsScalarTower k E F] in
/-- **Divisibility.** If `s'` divides `s` in `R_E`, then the image of `s'` divides the image of `s` in `R'`. -/
theorem dividesIn_map (hι : ∀ a : A, (ι a : F) = algebraMap E F a) {s' s : E}
    (h : DividesIn A s' s) : DividesIn R' (algebraMap E F s') (algebraMap E F s) := by
  have h' := (ι ⟨_, h⟩).2
  rw [hι] at h'
  show _ / _ ∈ R'
  rwa [← map_div₀]

omit [IsScalarTower k E F] in
/-- **Total order by divisibility.** If a finite set is totally ordered by divisibility in `R_E`, then its image is totally ordered by divisibility in `R'`. -/
theorem isTotallyOrderedByDivisibility_map (hι : ∀ a : A, (ι a : F) = algebraMap E F a)
    {S : Finset E} (h : IsTotallyOrderedByDivisibility A S) :
    IsTotallyOrderedByDivisibility R' (S.image (algebraMap E F)) := by
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hy
  exact (h s hs s' hs').imp (dividesIn_map ι hι) (dividesIn_map ι hι)

end Field

end T9PolynomialState

end Singularity
