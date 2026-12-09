/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Algebraic.MvPolynomial
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Polynomial.Tower
import Singularity.Valuation.RankTwoLex

/-!
# Examples 13.4.7, 13.5.5 and 13.5.6: the ring of `ord_x` and the two blowups

This file finishes Examples 13.4.7, 13.5.5 and 13.5.6 of Volume 10 of the handbook, using the
valuations `v` and `ord_x` of `K = k(x, y)` from `Singularity.Valuation.RankTwoLex`. In Lean,
`x = X 0` and `y = X 1`. Example 13.4.7 writes `z` for `y`, and Example 13.5.6 writes `z` for `x`.

## The ring of `ord_x`

Let `𝒪_w` be the ring of `ord_x`, the rank one coarsening of `v`.

* `𝒪_w = k[x, y]_(x)`. An element of `K` lies in `𝒪_w` if and only if it is `f / g` with
  `f, g ∈ k[x, y]` and `x ∤ g` (`RankTwo.mem_ordXRing_iff`), and `𝒪_w` is the localization of
  `k[x, y]` at the prime `(x)` (`RankTwo.isLocalization_ordXRing`).
* `𝒪_w` is a discrete valuation ring whose maximal ideal is `x 𝒪_w`
  (`RankTwo.isDiscreteValuationRing_ordXRing`, `RankTwo.maximalIdeal_ordXRing`), and
  `ord_x(x^n) = n`, so `|x|` generates the value group (`RankTwo.ordX_x_zpow`).
* The residue field is `k(ȳ)` with `ȳ` transcendental over `k`: `ord_x(p(y)) = 0` for every
  nonzero `p ∈ k[T]` (`RankTwo.ordX_aeval_y`), and the residue of each element of `𝒪_w` is
  `p(ȳ) / q(ȳ)` (`RankTwo.exists_residue_eq_div`).
* On `k(y)` the valuation `v` is `ord_y`: `v(y^m p(y)) = (0, m)` if `p(0) ≠ 0`
  (`RankTwo.v_y_pow_mul_aeval_y`). This is the residue valuation `v̄ = ord_y` of Example 13.5.5.

These are the chart `(k[x, z]_(x); x; ∅; z)` of Example 13.4.7, step (5), and the claims on
`𝒪_w` and `κ_w` in step 1 of Example 13.5.5.

## The blowups

* `v` is `0` on nonzero constants and takes distinct values on distinct monomials in `x / y^e`
  and `y`, so `x / y^e` and `y` are algebraically independent over `k`
  (`RankTwo.algebraicIndependent_x_div_y_pow`, by the general
  `algebraicIndependent_of_injective_addValuation`), and `k[x, y, x / y^e] = k[x / y^e, y]`
  (`RankTwo.adjoin_x_y_x_div_y_pow`). So `A[x_1] = k[x_1, y]` and `B = k[x_2, y]` are polynomial
  rings, for `x_1 = x / y` and `x_2 = x / y^2`.
* The factorizations `x = x_1 y`, `y^2 - x = y (y - x_1)`, `x = x_2 y^2`,
  `y^2 - x = y^2 (1 - x_2)`, the values `v(y - x_1) = (0, 1)` and `v(1 - x_2) = 0`, so `1 - x_2`
  is a unit at the centre, and `ord_x(x_1) = ord_x(x_2) = 1`.
* Example 13.5.6: `z = y z_1` and `x = z^2 / y = y z_1^2` for `z_1 = z / y`, and
  `A[z_1] = k[y, z_1]` (`RankTwo.adjoin_cone`), with `x_1` above in the role of `z_1`.

## Example 13.4.7

`z^2 - x` is not a square in `k(x, z)` (`RankTwo.not_exists_sq_eq_y_sq_sub_x`). The proof uses
the degree valuation, for which `z^2 - x` has the odd value `1`.

## Claims proved elsewhere

* `k[x, y]_(x, y)` is a regular local ring of dimension `2`, with parameters `x, y`:
  `Singularity.Algebra.isRegularLocalRing_originLocalRing` and
  `Singularity.Algebra.isRegularSystemOfParameters_X`. The same applies to `k[x_2, y]` and
  `k[y, z_1]`, which are polynomial rings by the results above.
* The local ring of the cone `xy = z^2` at its vertex is not regular:
  `Singularity.Algebra.not_isRegularLocalRing_quotient` with `m = 1`.
* The non-example after the definition of local uniformization (the primes `x`, `y` and
  `y - x_1` are pairwise non-associate) is not formalized here.

## What is not proved

This file does not prove the ring statements below; they are in other files.

* The ring of `ord_x` is the localization of `𝒪_v` at its middle prime, `R_A / (x) = k[y]_(y)`
  and `(R_A)_(x) = 𝒪_w`, and the statements about `R_𝔭` and `R' / (z_1)` in Example 13.5.6:
  `Singularity.Valuation.RankTwoLexRings`.
* Steps (2) to (4) of Example 13.4.7 (the Hensel root `θ`, the Gauss formula on `k(θ, x)` and
  `K^h = K_0^h`): `Singularity.Valuation.RankTwoLexHensel`.
-/

open MvPolynomial

namespace Singularity

section Independence

variable {k : Type*} [Field k] {L : Type*} [Field L] [Algebra k L] {Γ : Type*}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Let `w` be an additive valuation of a `k`-algebra `L` that is `0` on nonzero constants. If
`w` takes pairwise distinct values on the monomials in a tuple `t` of nonzero elements, then `t`
is algebraically independent over `k`: the monomial of least value dominates each sum. -/
theorem algebraicIndependent_of_injective_addValuation {ι : Type*} [Fintype ι]
    (w : AddValuation L (WithTop Γ)) (hk : ∀ c : k, c ≠ 0 → w (algebraMap k L c) = 0)
    {t : ι → L} (ht : ∀ i, t i ≠ 0)
    (hinj : Function.Injective fun d : ι →₀ ℕ => w (∏ i, t i ^ d i)) :
    AlgebraicIndependent k t := by
  classical
  refine algebraicIndependent_iff.2 fun P hP => ?_
  by_contra hP0
  have hne : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hP0)
  have hf : ∀ d ∈ P.support,
      w (algebraMap k L (P.coeff d) * ∏ i, t i ^ d i) = w (∏ i, t i ^ d i) := fun d hd => by
    rw [AddValuation.map_mul, hk _ (MvPolynomial.mem_support_iff.1 hd), zero_add]
  obtain ⟨s, hs, hmin⟩ := P.support.exists_min_image (fun d => w (∏ i, t i ^ d i)) hne
  have hlt : ∀ d ∈ P.support.erase s, w (algebraMap k L (P.coeff s) * ∏ i, t i ^ s i) <
      w (algebraMap k L (P.coeff d) * ∏ i, t i ^ d i) := by
    intro d hd
    obtain ⟨hds, hd⟩ := Finset.mem_erase.1 hd
    rw [hf s hs, hf d hd]
    exact lt_of_le_of_ne (hmin d hd) fun h => hds (hinj h).symm
  have htop : w (algebraMap k L (P.coeff s) * ∏ i, t i ^ s i) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff]
    exact mul_ne_zero ((map_ne_zero _).2 (MvPolynomial.mem_support_iff.1 hs))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht i))
  have hval : w (MvPolynomial.aeval t P) = w (algebraMap k L (P.coeff s) * ∏ i, t i ^ s i) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Finset.add_sum_erase _ _ hs]
    exact AddValuation.map_add_eq_of_lt_left _ (AddValuation.map_lt_sum _ htop hlt)
  rw [hP, AddValuation.map_zero] at hval
  exact htop hval.symm

end Independence

namespace RankTwo

variable {k : Type*} [Field k]

/-! ### The ring of `ord_x` -/

theorem algebraMap_X_zero : algebraMap (MvPolynomial (Fin 2) k) (K k) (X 0) = x k := rfl

theorem x_ne_zero : x k ≠ 0 := by
  rw [x, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact X_ne_zero 0

/-- `ord_x` is nonnegative on `k[x, y]`. -/
theorem ordX_algebraMap_nonneg (f : MvPolynomial (Fin 2) k) :
    0 ≤ ordX (algebraMap _ (K k) f) := by
  rw [ordX_algebraMap]
  exact Finset.le_inf fun a _ => by exact_mod_cast (Nat.cast_nonneg (a 0) : (0 : ℤ) ≤ a 0)

/-- A polynomial `f` has `ord_x(f) = 0` if and only if `x ∤ f`. -/
theorem ordX_algebraMap_eq_zero_iff (f : MvPolynomial (Fin 2) k) :
    ordX (algebraMap _ (K k) f) = 0 ↔ ¬ X 0 ∣ f := by
  rw [← ordX_pos_iff_X_zero_dvd, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (ordX_algebraMap_nonneg f)⟩

theorem ordX_x_pow (n : ℕ) : ordX (x k ^ n) = ((n : ℤ) : WithTop ℤ) := by
  rw [AddValuation.map_pow, ordX_x, ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_one]

/-- `ord_x(x^j c) = j` if `x ∤ c`. -/
theorem ordX_X_pow_mul {c : MvPolynomial (Fin 2) k} (hc : ¬ X 0 ∣ c) (j : ℕ) :
    ordX (algebraMap _ (K k) (X 0 ^ j * c)) = ((j : ℤ) : WithTop ℤ) := by
  rw [map_mul, map_pow, AddValuation.map_mul, algebraMap_X_zero, ordX_x_pow,
    (ordX_algebraMap_eq_zero_iff c).mpr hc, add_zero]

/-- **The value group of `ord_x` is generated by `ord_x(x) = 1`**: `ord_x(x^n) = n`. -/
theorem ordX_x_zpow (n : ℤ) : ordX (x k ^ n) = (n : WithTop ℤ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, ordX_x_pow]
  · rw [zpow_neg, zpow_natCast, AddValuation.map_inv, ordX_x_pow,
      WithTop.LinearOrderedAddCommGroup.coe_neg]

/-- The ring `𝒪_w` of `ord_x`, a valuation subring of `K = k(x, y)`. -/
noncomputable abbrev ordXRing (k : Type*) [Field k] : ValuationSubring (K k) :=
  (ordX (k := k)).toValuation.valuationSubring

theorem mem_ordXRing {z : K k} : z ∈ ordXRing k ↔ 0 ≤ ordX z :=
  mem_valuationSubring_toValuation _

/-- **The ring of `ord_x` is `k[x, y]_(x)`**: an element of `K` lies in `𝒪_w` if and only if it
is `f / g` with `f, g ∈ k[x, y]` and `x ∤ g`. -/
theorem mem_ordXRing_iff (z : K k) :
    z ∈ ordXRing k ↔ ∃ f g : MvPolynomial (Fin 2) k, ¬ X 0 ∣ g ∧
      z = algebraMap _ (K k) f / algebraMap _ (K k) g := by
  have hX : Prime (X 0 : MvPolynomial (Fin 2) k) := X_prime
  rw [mem_ordXRing]
  constructor
  · intro hz
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) k) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    by_cases ha0 : a = 0
    · refine ⟨0, 1, hX.not_dvd_one, ?_⟩
      simp [ha0]
    obtain ⟨m, a', ha', rfl⟩ := WfDvdMonoid.max_power_factor ha0 hX.irreducible
    obtain ⟨n, b', hb', rfl⟩ := WfDvdMonoid.max_power_factor hb0 hX.irreducible
    have hbK : algebraMap _ (K k) (X 0 ^ n * b') ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
    have h := congrArg ordX (div_mul_cancel₀ (algebraMap _ (K k) (X 0 ^ m * a')) hbK)
    rw [AddValuation.map_mul, ordX_X_pow_mul ha', ordX_X_pow_mul hb'] at h
    have hnm : ((n : ℤ) : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ) := by
      rw [← h]
      exact le_add_of_nonneg_left hz
    have hnm' : n ≤ m := by exact_mod_cast hnm
    refine ⟨X 0 ^ (m - n) * a', b', hb', ?_⟩
    have hXn : algebraMap _ (K k) (X 0 ^ n : MvPolynomial (Fin 2) k) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ (X_ne_zero 0))
    rw [show (X 0 ^ m * a' : MvPolynomial (Fin 2) k) = X 0 ^ n * (X 0 ^ (m - n) * a') by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm'],
      map_mul (algebraMap (MvPolynomial (Fin 2) k) (K k)) (X 0 ^ n) (X 0 ^ (m - n) * a'),
      map_mul (algebraMap (MvPolynomial (Fin 2) k) (K k)) (X 0 ^ n) b',
      mul_div_mul_left _ _ hXn]
  · rintro ⟨f, g, hg, rfl⟩
    have hgK : algebraMap _ (K k) g ≠ 0 := by
      intro h0
      apply hg
      rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0]
      exact dvd_zero _
    have h := congrArg ordX (div_mul_cancel₀ (algebraMap _ (K k) f) hgK)
    rw [AddValuation.map_mul, (ordX_algebraMap_eq_zero_iff g).mpr hg, add_zero] at h
    rw [h]
    exact ordX_algebraMap_nonneg f

theorem algebraMap_mem_ordXRing (f : MvPolynomial (Fin 2) k) :
    algebraMap _ (K k) f ∈ ordXRing k :=
  mem_ordXRing.mpr (ordX_algebraMap_nonneg f)

/-- An element of `𝒪_w` is a unit if and only if its value is `0`. -/
theorem isUnit_iff_ordX_eq_zero (a : ordXRing k) : IsUnit a ↔ ordX (a : K k) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ordX ((u : ordXRing k) : K k) + ordX (((u⁻¹ : (ordXRing k)ˣ) : ordXRing k) : K k) =
        0 := by
      rw [← AddValuation.map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one,
        AddValuation.map_one]
    exact ((add_eq_zero_iff_of_nonneg (mem_ordXRing.mp (u : ordXRing k).2)
      (mem_ordXRing.mp ((u⁻¹ : (ordXRing k)ˣ) : ordXRing k).2)).mp h).1
  · intro h
    have ha : (a : K k) ≠ 0 := by
      rw [← AddValuation.ne_top_iff ordX, h]
      simp
    have hinv : ordX ((a : K k)⁻¹) = 0 := by
      rw [AddValuation.map_inv, h]
      rfl
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨(a : K k)⁻¹, mem_ordXRing.mpr hinv.ge⟩, Subtype.ext (mul_inv_cancel₀ ha)⟩

/-- The inclusion `k[x, y] → 𝒪_w`. -/
noncomputable def toOrdXRing : MvPolynomial (Fin 2) k →+* ordXRing k :=
  (algebraMap (MvPolynomial (Fin 2) k) (K k)).codRestrict (ordXRing k) algebraMap_mem_ordXRing

instance isPrime_span_X_zero : (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime

/-- **`𝒪_w` is the local ring `k[x, y]_(x)`**: the inclusion `k[x, y] → 𝒪_w` is the
localization at the prime `(x)`. -/
theorem isLocalization_ordXRing :
    letI := (toOrdXRing (k := k)).toAlgebra
    IsLocalization.AtPrime (ordXRing k) (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) := by
  let := (toOrdXRing (k := k)).toAlgebra
  have hmem : ∀ g : MvPolynomial (Fin 2) k,
      g ∈ (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}).primeCompl ↔ ¬ X 0 ∣ g := fun g => by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    exact (isUnit_iff_ordX_eq_zero _).mpr ((ordX_algebraMap_eq_zero_iff g).mpr ((hmem g).mp hg))
  · intro z
    obtain ⟨f, g, hg, hz⟩ := (mem_ordXRing_iff (z : K k)).mp z.2
    have hgK : algebraMap _ (K k) g ≠ 0 := by
      intro h0
      apply hg
      rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0]
      exact dvd_zero _
    refine ⟨⟨f, ⟨g, (hmem g).mpr hg⟩⟩, Subtype.ext ?_⟩
    change (z : K k) * algebraMap _ (K k) g = algebraMap _ (K k) f
    rw [hz, div_mul_cancel₀ _ hgK]
  · intro a b h
    refine ⟨1, ?_⟩
    have h' : algebraMap _ (K k) a = algebraMap _ (K k) b := congrArg Subtype.val h
    rw [IsFractionRing.injective _ (K k) h']

/-- The element `x` of `𝒪_w`. -/
noncomputable def xO : ordXRing k :=
  ⟨x k, mem_ordXRing.mpr (by rw [ordX_x]; exact WithTop.coe_le_coe.mpr zero_le_one)⟩

theorem coe_xO : ((xO : ordXRing k) : K k) = x k := rfl

/-- `x` is irreducible in `𝒪_w`. -/
theorem irreducible_xO : Irreducible (xO : ordXRing k) := by
  refine irreducible_iff.mpr ⟨?_, fun a b hab => ?_⟩
  · rw [isUnit_iff_ordX_eq_zero, coe_xO, ordX_x]
    exact fun h => one_ne_zero (WithTop.coe_inj.mp h : (1 : ℤ) = 0)
  · have h := congrArg (fun t : ordXRing k => ordX (t : K k)) hab
    simp only [MulMemClass.coe_mul, AddValuation.map_mul, coe_xO, ordX_x] at h
    have ha := mem_ordXRing.mp a.2
    have hb := mem_ordXRing.mp b.2
    rw [isUnit_iff_ordX_eq_zero, isUnit_iff_ordX_eq_zero]
    generalize ordX (a : K k) = s at h ha ⊢
    generalize ordX (b : K k) = t at h hb ⊢
    induction s using WithTop.recTopCoe with
    | top => simp at h
    | coe p =>
      induction t using WithTop.recTopCoe with
      | top => simp at h
      | coe q =>
        have h' : (1 : ℤ) = p + q := by exact_mod_cast h
        have hp : 0 ≤ p := by exact_mod_cast ha
        have hq : 0 ≤ q := by exact_mod_cast hb
        rcases (by omega : p = 0 ∨ q = 0) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl

/-- Each nonzero element of `𝒪_w` is a unit times a power of `x`. -/
theorem hasUnitMulPowIrreducibleFactorization_ordXRing :
    IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization (ordXRing k) := by
  refine ⟨xO, irreducible_xO, fun {a} ha => ?_⟩
  have ha' : (a : K k) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff ordX).mpr ha')
  have hm0 : 0 ≤ m := by
    have := mem_ordXRing.mp a.2
    rw [← hm] at this
    exact_mod_cast this
  have hxn : x k ^ m.toNat ≠ 0 := pow_ne_zero _ x_ne_zero
  have hu : ordX ((a : K k) * (x k ^ m.toNat)⁻¹) = 0 := by
    rw [AddValuation.map_mul, AddValuation.map_inv, ordX_x_pow, ← hm,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    exact WithTop.coe_eq_zero.mpr (by omega)
  have hmem : (a : K k) * (x k ^ m.toNat)⁻¹ ∈ ordXRing k := mem_ordXRing.mpr hu.ge
  obtain ⟨u, hu'⟩ := (isUnit_iff_ordX_eq_zero ⟨_, hmem⟩).mpr hu
  refine ⟨m.toNat, u, Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, hu', SubmonoidClass.coe_pow, coe_xO]
  change x k ^ m.toNat * ((a : K k) * (x k ^ m.toNat)⁻¹) = a
  rw [mul_comm (a : K k), ← mul_assoc, mul_inv_cancel₀ hxn, one_mul]

/-- **`𝒪_w` is a discrete valuation ring.** -/
theorem isDiscreteValuationRing_ordXRing : IsDiscreteValuationRing (ordXRing k) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    hasUnitMulPowIrreducibleFactorization_ordXRing

/-- **The maximal ideal of `𝒪_w` is `x 𝒪_w`.** -/
theorem maximalIdeal_ordXRing :
    IsLocalRing.maximalIdeal (ordXRing k) = Ideal.span {(xO : ordXRing k)} :=
  haveI := isDiscreteValuationRing_ordXRing (k := k)
  irreducible_xO.maximalIdeal_eq

/-! ### The residue field of `ord_x` -/

/-- The substitution `x ↦ 0` in `k[x, y]`. -/
noncomputable def killX : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![0, X 1]

theorem killX_X_zero : killX (X 0 : MvPolynomial (Fin 2) k) = 0 := by simp [killX]

theorem killX_X_one : killX (X 1 : MvPolynomial (Fin 2) k) = X 1 := by simp [killX]

/-- `f ≡ f(0, y)` modulo `x`. -/
theorem X_zero_dvd_sub_killX (f : MvPolynomial (Fin 2) k) : X 0 ∣ f - killX f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [killX]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [killX_X_zero, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · rw [killX_X_one, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

theorem not_X_zero_dvd_killX {g : MvPolynomial (Fin 2) k} (hg : ¬ X 0 ∣ g) :
    ¬ X 0 ∣ killX g := fun h => hg (by
  rw [← sub_add_cancel g (killX g)]
  exact dvd_add (X_zero_dvd_sub_killX g) h)

theorem aeval_y (p : Polynomial k) :
    Polynomial.aeval (y k) p =
      algebraMap _ (K k) (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) p) := by
  rw [y, Polynomial.aeval_algebraMap_apply]

/-- **The residue of `y` is transcendental over `k`**: `ord_x(p(y)) = 0` for every nonzero
`p ∈ k[T]`, so `p(ȳ) ≠ 0` in the residue field of `ord_x`. -/
theorem ordX_aeval_y {p : Polynomial k} (hp : p ≠ 0) : ordX (Polynomial.aeval (y k) p) = 0 := by
  rw [aeval_y, ordX_algebraMap_eq_zero_iff]
  rintro ⟨c, hc⟩
  have h1 : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) p = 0 := by
    rw [← killX_X_one, Polynomial.aeval_algHom_apply, hc, map_mul, killX_X_zero, zero_mul]
  exact transcendental_X k 1 ⟨p, hp, h1⟩

/-- **The residue field of `ord_x` is `k(ȳ)`**: for each `a ∈ 𝒪_w` there are `p, q ∈ k[T]`
with `ord_x(q(y)) = 0` and `ord_x(a q(y) - p(y)) > 0`, so the residue of `a` is `p(ȳ) / q(ȳ)`. -/
theorem exists_residue_eq_div {a : K k} (ha : a ∈ ordXRing k) :
    ∃ p q : Polynomial k, ordX (Polynomial.aeval (y k) q) = 0 ∧
      0 < ordX (a * Polynomial.aeval (y k) q - Polynomial.aeval (y k) p) := by
  obtain ⟨f, g, hg, rfl⟩ := (mem_ordXRing_iff a).mp ha
  let ρ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![0, Polynomial.X]
  have hcomp : (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k)).comp ρ = killX := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ρ, killX]
  have hρ : ∀ h, Polynomial.aeval (y k) (ρ h) = algebraMap _ (K k) (killX h) := by
    intro h
    rw [aeval_y, ← hcomp, AlgHom.comp_apply]
  have hgK : algebraMap _ (K k) g ≠ 0 := by
    intro h0
    apply hg
    rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0]
    exact dvd_zero _
  refine ⟨ρ f, ρ g, ?_, ?_⟩
  · rw [hρ, ordX_algebraMap_eq_zero_iff]
    exact not_X_zero_dvd_killX hg
  · rw [hρ, hρ]
    have hdvd : X 0 ∣ f * killX g - g * killX f := by
      rw [show f * killX g - g * killX f = g * (f - killX f) - f * (g - killX g) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right (X_zero_dvd_sub_killX f) g)
        (dvd_mul_of_dvd_right (X_zero_dvd_sub_killX g) f)
    have hz : (algebraMap _ (K k) f / algebraMap _ (K k) g * algebraMap _ (K k) (killX g) -
        algebraMap _ (K k) (killX f)) * algebraMap _ (K k) g =
        algebraMap _ (K k) (f * killX g - g * killX f) := by
      rw [map_sub, map_mul, map_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ hgK,
        mul_comm (algebraMap _ (K k) (killX f))]
    have h := congrArg ordX hz
    rw [AddValuation.map_mul, (ordX_algebraMap_eq_zero_iff g).mpr hg, add_zero] at h
    rw [h]
    exact (ordX_pos_iff_X_zero_dvd _).mpr hdvd

/-! ### The residue valuation `ord_y` -/

theorem v_algebraMap_nonneg (f : MvPolynomial (Fin 2) k) : 0 ≤ v (algebraMap _ (K k) f) := by
  rw [v_algebraMap]
  refine Finset.le_inf fun a _ => ?_
  rw [coe_nonneg_iff]
  omega

theorem constantCoeff_aeval_X_one (p : Polynomial k) :
    constantCoeff (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) p) = p.coeff 0 := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (fun _ : Fin 2 => (0 : k)))
    (X 1 : MvPolynomial (Fin 2) k) p
  simp only [MvPolynomial.aeval_X, MvPolynomial.aeval_zero', Algebra.algebraMap_self,
    RingHom.id_apply] at h
  rw [Polynomial.coeff_zero_eq_aeval_zero, h]

theorem nsmul_toLex_zero_one (m : ℕ) :
    m • (toLex ((0 : ℤ), (1 : ℤ)) : ℤ ×ₗ ℤ) = toLex (0, (m : ℤ)) := by
  induction m with
  | zero => apply ofLex.injective; ext <;> simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    apply ofLex.injective
    ext <;> simp

/-- **The residue valuation is `ord_y`**: if `p(0) ≠ 0`, then `v(y^m p(y)) = (0, m)`. -/
theorem v_y_pow_mul_aeval_y (m : ℕ) {p : Polynomial k} (hp : p.coeff 0 ≠ 0) :
    v (y k ^ m * Polynomial.aeval (y k) p) =
      ((toLex (0, (m : ℤ)) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
  have h0 : v (Polynomial.aeval (y k) p) = 0 := by
    rw [aeval_y]
    refine le_antisymm (not_lt.mp fun h => hp ?_) (v_algebraMap_nonneg _)
    rw [← constantCoeff_aeval_X_one]
    exact (v_pos_iff_constantCoeff_eq_zero _).mp h
  rw [AddValuation.map_mul, h0, add_zero, AddValuation.map_pow, v_y, ← WithTop.coe_nsmul,
    nsmul_toLex_zero_one]

/-! ### The blowups of Examples 13.5.5 and 13.5.6 -/

/-- The value of `(x / y^e)^a y^b` is `(a, b - e a)`. -/
theorem v_x_div_y_pow_monomial (e a b : ℕ) :
    v ((x k / y k ^ e) ^ a * y k ^ b) =
      ((toLex ((a : ℤ), (b : ℤ) - e * a) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) := by
  simp only [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_div, v_x, v_y]
  simp only [← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_sub,
    ← WithTop.coe_add]
  congr 1
  apply ofLex.injective
  ext
  · simp
  · simp; ring

/-- **`x / y^e` and `y` are algebraically independent over `k`**, because `v` takes distinct
values on distinct monomials in them. For `e = 1, 2` this says that `k[x_1, y]` and `k[x_2, y]`
are polynomial rings. -/
theorem algebraicIndependent_x_div_y_pow (e : ℕ) :
    AlgebraicIndependent k ![x k / y k ^ e, y k] := by
  refine algebraicIndependent_of_injective_addValuation v (fun c hc => ?_) (fun i => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (K k),
      MvPolynomial.algebraMap_eq]
    exact v_C hc
  · fin_cases i <;> simp [x_ne_zero, y_ne_zero]
  · intro d d' h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      v_x_div_y_pow_monomial] at h
    have h' := congrArg ofLex (WithTop.coe_inj.mp h)
    simp only [ofLex_toLex, Prod.mk.injEq, Nat.cast_inj] at h'
    obtain ⟨h0, h1⟩ := h'
    rw [h0, sub_left_inj, Nat.cast_inj] at h1
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- `k[x, y, x / y^e] = k[x / y^e, y]`. For `e = 2` this is `B = k[x_2, y]`. -/
theorem adjoin_x_y_x_div_y_pow (e : ℕ) :
    Algebra.adjoin k {x k, y k, x k / y k ^ e} = Algebra.adjoin k {x k / y k ^ e, y k} := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl)
    · have h : x k / y k ^ e * y k ^ e ∈ Algebra.adjoin k {x k / y k ^ e, y k} :=
        mul_mem (Algebra.subset_adjoin (by simp)) (pow_mem (Algebra.subset_adjoin (by simp)) e)
      rwa [div_mul_cancel₀ _ (pow_ne_zero e y_ne_zero)] at h
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.adjoin_mono (Set.insert_subset_iff.2 ⟨by simp, by simp⟩)

/-- **Example 13.5.5, the first blowup**: `x = x_1 y` and `y^2 - x = y (y - x_1)` for
`x_1 = x / y`, with `v(y - x_1) = (0, 1)` and `ord_x(x_1) = 1`. -/
theorem first_blowup :
    x k = x k / y k * y k ∧ y k ^ 2 - x k = y k * (y k - x k / y k) ∧
      v (y k - x k / y k) = ((toLex (0, 1) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) ∧
      ordX (x k / y k) = 1 := by
  have hy := y_ne_zero (k := k)
  refine ⟨(div_mul_cancel₀ _ hy).symm, ?_, ?_, ordX_eq_of_v_eq _ 1 (-1) v_x_div_y.1⟩
  · rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hy, sq]
  · rw [AddValuation.map_sub_eq_of_lt_left, v_y]
    rw [v_y, v_x_div_y.1, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
    exact Or.inl one_pos

/-- **Example 13.5.5, the second blowup**: `x = x_2 y^2` and `y^2 - x = y^2 (1 - x_2)` for
`x_2 = x / y^2`, with `v(1 - x_2) = 0`, so `1 - x_2` is a unit at the centre `(x_2, y)`, and
`ord_x(x_2) = 1`, `ord_x(y) = 0`, so the centre of `ord_x` is `(x_2)`. -/
theorem second_blowup :
    x k = x k / y k ^ 2 * y k ^ 2 ∧ y k ^ 2 - x k = y k ^ 2 * (1 - x k / y k ^ 2) ∧
      v (1 - x k / y k ^ 2) = 0 ∧ ordX (x k / y k ^ 2) = 1 ∧ ordX (y k) = 0 := by
  have hy := pow_ne_zero 2 (y_ne_zero (k := k))
  refine ⟨(div_mul_cancel₀ _ hy).symm, ?_, ?_, ordX_eq_of_v_eq _ 1 (-2) v_x_div_y_sq.1,
    ordX_y⟩
  · rw [mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hy]
  · rw [AddValuation.map_sub_eq_of_lt_left, AddValuation.map_one]
    rw [AddValuation.map_one, v_x_div_y_sq.1]
    exact (coe_pos_iff 1 (-2)).mpr (Or.inl one_pos)

/-- **Example 13.5.6, the blowup of the cone**: with `z = x k`, `y = y k` and `z_1 = z / y`,
`z = y z_1` and `z^2 / y = y z_1^2`, and `k[z^2 / y, y, z, z_1] = k[y, z_1]`. -/
theorem adjoin_cone :
    x k = y k * (x k / y k) ∧ x k ^ 2 / y k = y k * (x k / y k) ^ 2 ∧
      Algebra.adjoin k {x k ^ 2 / y k, y k, x k, x k / y k} =
        Algebra.adjoin k {x k / y k, y k} := by
  have hy := y_ne_zero (k := k)
  refine ⟨by rw [mul_div_assoc', mul_div_cancel_left₀ _ hy], ?_, ?_⟩
  · rw [div_pow, mul_div_assoc', sq (y k), mul_div_mul_left _ _ hy]
  · apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      have hz1 : x k / y k ∈ Algebra.adjoin k {x k / y k, y k} := Algebra.subset_adjoin (by simp)
      have hy1 : y k ∈ Algebra.adjoin k {x k / y k, y k} := Algebra.subset_adjoin (by simp)
      have hz : x k ∈ Algebra.adjoin k {x k / y k, y k} := by
        have h := mul_mem hy1 hz1
        rwa [mul_div_assoc', mul_div_cancel_left₀ _ hy] at h
      rintro _ (rfl | rfl | rfl | rfl)
      · have h := mul_mem hy1 (pow_mem hz1 2)
        rwa [div_pow, mul_div_assoc', sq (y k), mul_div_mul_left _ _ hy] at h
      · exact hy1
      · exact hz
      · exact hz1
    · exact Algebra.adjoin_mono (Set.insert_subset_iff.2 ⟨by simp, by simp⟩)

/-! ### Example 13.4.7 -/

/-- The degree valuation of `k(x, y)`, with `deg x = deg y = 1`. -/
noncomputable def degVal : AddValuation (K k) (WithTop ℤ) := monomialAddValuationFrac ![1, 1]

/-- **Example 13.4.7: `z^2 - x` is not a square in `k(x, z)`.** Here `z = y k`. The degree
valuation gives `z^2 - x` the odd value `1`. -/
theorem not_exists_sq_eq_y_sq_sub_x : ¬ ∃ w : K k, w ^ 2 = y k ^ 2 - x k := by
  rintro ⟨w, hw⟩
  have hx : degVal (x k) = 1 := monomialAddValuationFrac_X _ 0
  have hy : degVal (y k) = 1 := monomialAddValuationFrac_X _ 1
  have h1 : degVal (y k ^ 2 - x k) = 1 := by
    rw [AddValuation.map_sub_eq_of_lt_right, hx]
    rw [hx, AddValuation.map_pow, hy, ← WithTop.coe_one, ← WithTop.coe_nsmul]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [← hw, zero_pow two_ne_zero, AddValuation.map_zero] at h1
    simp at h1
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff degVal).mpr hw0)
  have h2 := congrArg degVal hw
  rw [AddValuation.map_pow, h1, ← hn, ← WithTop.coe_nsmul] at h2
  have h3 : 2 • n = 1 := WithTop.coe_inj.mp (h2.trans WithTop.coe_one.symm)
  rw [nsmul_eq_mul] at h3
  push_cast at h3
  omega

end RankTwo

end Singularity
