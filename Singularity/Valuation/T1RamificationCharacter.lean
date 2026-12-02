/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1PGroupReduction
import Singularity.Valuation.HenselianUnitRoots
import Singularity.Valuation.T1HenselInvariance
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The ramification character and the tame part of stage A6

This file is part of the Lean proof of Target T1 (milestone S10), Level 5 of the plan. It proves the valuation part of stage A6 of the proof of Target T1 (Lemmas A6.1, A6.2 and A6.3, problem P6 of the audit, open item I7). It discharges the three hypotheses that `Singularity.tamePartAbsorbed_of_character` leaves open: the ramification character is a homomorphism, its kernel moves no element by a root of unity of prime order `ℓ ≠ p`, and the fixed field of its kernel lies in `N' = N(y)`.

Let `M / N` be a finite Galois extension in characteristic `p`, with group `G`, and let `v` be a valuation of `M`. The file uses two facts about `v`. Each `σ ∈ G` keeps `v` (this is the uniqueness of the extension of the henselian valuation of `N`, proved in the Galois case as `Singularity.valuation_apply_eq_of_henselian` of #524). Each element of `M` of value `1` is congruent modulo the maximal ideal to an element of `N` (the residue field of `M` is the residue field `k` of `N`, because `k` is algebraically closed). This is Volume 9, Lemma 4.5.16 of the handbook.

## Main definitions

* `Singularity.ratioHom σ`: the homomorphism `z ↦ σ(z) / z` of `Mˣ`.
* `Singularity.ramificationCharacter v hinv hres`: the ramification character `σ ↦ (z ↦ class of σ(z) / z)`, a homomorphism from `Gal(M / N)` to the commutative group of maps `Mˣ → Mˣ / U₁`, where `U₁` is the group of principal units of `v`. The class of `σ(z) / z` modulo `U₁` is its residue in `k^×`, so this is the character `χ_σ` of Lemma A6.1, with `χ_σ(v(z))` the residue of `σ(z) / z`.

## Main results

* `Singularity.valuation_sub_one_eq_one_of_isPrimitiveRoot`: in characteristic `p`, a primitive `ℓ`-th root of unity `ω` with `p ∤ ℓ` and `ℓ > 1` has `v(ω - 1) = 1`. So its residue is not `1`.
* `Singularity.mem_ker_ramificationCharacter_iff` (Lemma 4.5.16, part 3): `σ` is in the kernel if and only if `v(σ(z) - z) < v(z)` for each `z ≠ 0`.
* `Singularity.eq_one_of_pow_char_eq_one`: the group `Mˣ → Mˣ / U₁` has no elements of order `p`.
* `Singularity.isPGroup_ker_ramificationCharacter` (Lemma A6.1): the kernel `P` is a `p`-group.
* `Singularity.finrank_fixedField_ker_ramificationCharacter_coprime` (Lemma A6.1): the degree of `E = M ^ P` over `N` is prime to `p`.
* `Singularity.fixedField_le_of_kummer` (Kummer theory, A6.1a and Corollary A6.3): let `P` contain the commutators and the `q`-th powers of `G`, with a primitive `q`-th root of unity in `N` and `q ≠ 0` in `N`. If a subspace `S` of `M` contains each `z ∈ M ^ P` with `z ^ q ∈ N`, then `M ^ P ⊆ S`.
* `Singularity.mem_of_pow_eq_of_henselian` (Lemma A6.2): over a henselian subfield `N'` with a separably closed residue field, a `q`-th root of `b ∈ N'` lies in `N'` if `v(b) = v(y) ^ q` for some `y ∈ N'`, and `p ∤ q`.
* `Singularity.exists_valuation_pow_eq_of_monomial`: the monomial `y ^ e` gives such a `y` if `v(b) = v(x ^ e)` and `y_i ^ q = x_i`.
* `Singularity.tamePartAbsorbed_of_ramificationCharacter`: the hypothesis `Singularity.TamePartAbsorbed` from the ramification character and the absorption of `q`-th roots of elements of `N` by `N'`.
* `Singularity.tamePartAbsorbed_of_henselian`: the hypothesis `Singularity.TamePartAbsorbed` from the ramification character, a henselian `N'` and the divisibility of the values of `N` by `q` in the values of `N'`.
* `Singularity.tamePartAbsorbed_of_henselian_base`: the same statement, with the invariance of the valuation from a henselian `N` (#524).

## The proof

For the character, write `ρ_σ(z) = σ(z) / z`. If `v(w) = v(z)`, then `u = z / w` has value `1`, so `u = c + ε` with `c ∈ N` and `v(ε) < 1`. Then `σ(u) - u = σ(ε) - ε`, so `ρ_σ(z) / ρ_σ(w) = σ(u) / u` is a principal unit. With `w = τ(z)` this gives `ρ_{στ}(z) = ρ_σ(τ z) ρ_τ(z) ≡ ρ_σ(z) ρ_τ(z)` modulo `U₁`. If `x ^ p` is a principal unit, then `v(x - 1) ^ p = v(x ^ p - 1) < 1`, so `x` is a principal unit.

For the kernel, let `σ ∈ P` have prime order `ℓ ≠ p`. By `Singularity.isPGroup_of_forall_ne_smul` it is enough to see that `σ(z) = ω z` with `z ≠ 0` and `ω` a primitive `ℓ`-th root of unity is impossible. Then `σ(z) - z = (ω - 1) z`, and `v(ω - 1) = 1`: if `v(ω - 1) < 1`, then each `ω ^ i - 1` has value less than `1`, and `ℓ = -∑_{i < ℓ} (ω ^ i - 1)` has value less than `1`. But `ℓ` is a nonzero element of the prime field, so `ℓ ^ (p - 1) = 1` and `v(ℓ) = 1`.

For the Kummer step, `G` acts on `E = M ^ P` through the abelian group `G / P`, and `σ ^ q` acts as the identity. For `σ ∈ G` and `z ∈ E`, the resolvents `r_i = ∑_{j < q} ζ ^ (i j) σ ^ j (z)` are eigenvectors of `σ`, and `∑_i r_i = q z`. They are polynomials in `σ`, so they are eigenvectors of each element of `G` for which `z` is one. By induction over the elements of `G`, each `z ∈ E` is a sum of common eigenvectors. If `σ(z) = c_σ z` for each `σ`, then `c_σ ^ q = 1`, so `z ^ q` is fixed by `G` and lies in `N`.

For Lemma A6.2, let `z ^ q = b` and `v(b) = v(y ^ q)`. Then `u = b / y ^ q` is a unit of the valuation ring `R` of `N'`. It has a `q`-th root `b₀` in `R`, and `R` has a primitive `q`-th root of unity `ζ` (`Singularity.exists_pow_eq_of_isUnit`, `Singularity.exists_isPrimitiveRoot_of_henselian`). So `z / (y b₀)` is a power of `ζ`, and `z ∈ N'`.

## Inputs from other levels

* The invariance `v ∘ σ = v` is the hypothesis `hinv`. It is `Singularity.valuation_apply_eq_of_henselian` of #524 (Level 3), for the valuation ring of `N` henselian. `Singularity.tamePartAbsorbed_of_henselian_base` uses it, so there the hypothesis `hinv` is replaced by the henselian property of the valuation ring of `N`.
* The residue condition is the hypothesis `hres`: each element of `M` of value `1` is congruent to an element of `N`. In Target T1 the residue field of `M` is `k`, because it is algebraic over the algebraically closed field `k`.
* For Lemma A6.2, the valuation ring of `N' = N(y)` must be henselian with a separably closed residue field. This is `Singularity.henselianLocalRing_of_isAlgebraic` of #527, and the residue field of `N'` is `k`.
* The values of `N` are the group `Γ` generated by the values of `x_1, ..., x_m`, and `y_i ^ q = x_i`. This gives the hypothesis `hdiv` of `Singularity.tamePartAbsorbed_of_henselian` by `Singularity.exists_valuation_pow_eq_of_monomial`.
* The number `q` must be a multiple of the index of the kernel. In the proof of Target T1, `q = n₀ = |G / P|`.

## What is not proved

* The hypothesis `hres` is not proved. It needs the residue field of a finite extension of `N`. The hypothesis `hinv` follows from the henselian property of the valuation ring of `N` (`Singularity.tamePartAbsorbed_of_henselian_base`).
* The henselian property of `N' = N(y)` is a hypothesis here. It is proved in #527.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.5, Lemma 4.5.16 and Proposition 4.5.14, steps (b) and (c).
* The proof of Target T1, stage A6, Lemmas A6.1, A6.2 and A6.3, and problem P6 of the audit.
-/

open IntermediateField Module

namespace Singularity

section Values

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

/-- **The value of a root of unity.** If `x ^ n = 1` with `n ≠ 0`, then `v(x) = 1`. -/
theorem valuation_eq_one_of_pow_eq_one {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    v x = 1 := by
  have h : v x ^ n = 1 := by rw [← v.map_pow, hx, v.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 h

/-- **The value of an integer prime to the characteristic.** In characteristic `p`, if `p ∤ n`, then `v(n) = 1`. The element `n` is a nonzero element of the prime field, so `n ^ (p - 1) = 1`. -/
theorem valuation_natCast_eq_one_of_not_dvd (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ}
    (hn : ¬ p ∣ n) : v (n : K) = 1 := by
  have h0 : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 : (n : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h0
  have h2 : (n : K) ^ (p - 1) = 1 := by
    have h3 := congrArg (ZMod.castHom (dvd_refl p) K) h1
    rwa [map_pow, map_natCast, map_one] at h3
  exact valuation_eq_one_of_pow_eq_one v (Nat.sub_ne_zero_of_lt hp.out.one_lt) h2

/-- **A root of unity of order prime to `p` is not congruent to `1`.** In characteristic `p`, let `ω` be a primitive `ℓ`-th root of unity with `ℓ > 1` and `p ∤ ℓ`. Then `v(ω - 1) = 1`. So the residue of `ω` is not `1`.

If `v(ω - 1) < 1`, then each `ω ^ i - 1 = (ω - 1)(1 + ω + ... + ω ^ (i - 1))` has value less than `1`. Since `∑_{i < ℓ} ω ^ i = 0`, the element `ℓ = -∑_{i < ℓ} (ω ^ i - 1)` has value less than `1`. This is false by `Singularity.valuation_natCast_eq_one_of_not_dvd`. -/
theorem valuation_sub_one_eq_one_of_isPrimitiveRoot (p : ℕ) [Fact p.Prime] [CharP K p]
    {ω : K} {ℓ : ℕ} (hω : IsPrimitiveRoot ω ℓ) (hℓ : 1 < ℓ) (hpℓ : ¬ p ∣ ℓ) :
    v (ω - 1) = 1 := by
  have hω1 : v ω = 1 := valuation_eq_one_of_pow_eq_one v (by omega) hω.pow_eq_one
  have hle : v (ω - 1) ≤ 1 := by
    calc v (ω - 1) ≤ max (v ω) (v 1) := v.map_sub _ _
      _ = 1 := by rw [hω1, v.map_one, max_self]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hsum : (ℓ : K) = -∑ i ∈ Finset.range ℓ, (ω ^ i - 1) := by
    rw [Finset.sum_sub_distrib, hω.geom_sum_eq_zero hℓ]
    simp
  have hterm : ∀ i ∈ Finset.range ℓ, v (ω ^ i - 1) < 1 := by
    intro i _
    have hg : v (∑ j ∈ Finset.range i, ω ^ j) ≤ 1 :=
      v.map_sum_le fun j _ => by rw [v.map_pow, hω1, one_pow]
    rw [← mul_geom_sum, v.map_mul]
    calc v (ω - 1) * v (∑ j ∈ Finset.range i, ω ^ j) ≤ v (ω - 1) * 1 :=
          mul_le_mul_right hg _
      _ < 1 := by rwa [mul_one]
  have hlt' : v (ℓ : K) < 1 := by
    rw [hsum, Valuation.map_neg]
    exact v.map_sum_lt one_ne_zero hterm
  rw [valuation_natCast_eq_one_of_not_dvd v p hpℓ] at hlt'
  exact lt_irrefl _ hlt'

end Values

section Character

variable {N M : Type*} [Field N] [Field M] [Algebra N M]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation M Γ₀)

/-- **The ratio `σ(z) / z`.** For an automorphism `σ`, the map `z ↦ σ(z) / z` is a homomorphism of the group `Mˣ`. -/
def ratioHom (σ : M ≃ₐ[N] M) : Mˣ →* Mˣ :=
  Units.map (σ : M →* M) / MonoidHom.id Mˣ

theorem val_ratioHom (σ : M ≃ₐ[N] M) (z : Mˣ) : (ratioHom σ z : M) = σ z / z := by
  simp [ratioHom, MonoidHom.div_apply, Units.val_div_eq_div_val]

theorem ratioHom_one (z : Mˣ) : ratioHom (1 : M ≃ₐ[N] M) z = 1 :=
  Units.ext (by rw [val_ratioHom, AlgEquiv.one_apply, div_self z.ne_zero, Units.val_one])

theorem ratioHom_mul (σ τ : M ≃ₐ[N] M) (z : Mˣ) :
    ratioHom (σ * τ) z = ratioHom σ (Units.map (τ : M →* M) z) * ratioHom τ z := by
  apply Units.ext
  have hz : (z : M) ≠ 0 := z.ne_zero
  have hτ : τ (z : M) ≠ 0 := by simp
  rw [Units.val_mul, val_ratioHom, val_ratioHom, val_ratioHom, Units.coe_map, MonoidHom.coe_ofClass,
    AlgEquiv.mul_apply]
  field_simp

/-- **The kernel condition for one element.** The ratio `σ(z) / z` is a principal unit of `v` if and only if `v(σ(z) - z) < v(z)`. -/
theorem ratioHom_mem_principalUnitGroup_iff (σ : M ≃ₐ[N] M) (z : Mˣ) :
    ratioHom σ z ∈ v.valuationSubring.principalUnitGroup ↔ v (σ z - z) < v z := by
  have hz : (z : M) ≠ 0 := z.ne_zero
  have hv : 0 < v z := zero_lt_iff.2 ((v.ne_zero_iff).2 hz)
  rw [ValuationSubring.mem_principalUnitGroup_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one, val_ratioHom,
    show σ (z : M) / z - 1 = (σ z - z) / z by field_simp, map_div₀, div_lt_one₀ hv]

/-- **The ratio depends only on the class of the value.** Let `σ` keep `v`, and let each element of value `1` be congruent to an element of `N`. If `v(w) = v(z)`, then `σ(z) / z` and `σ(w) / w` differ by a principal unit. This is the proof that the character is well defined (Lemma 4.5.16, part 2). -/
theorem ratioHom_inv_mul_mem (hinv : ∀ (σ : M ≃ₐ[N] M) (x : M), v (σ x) = v x)
    (hres : ∀ u : M, v u = 1 → ∃ c : N, v (u - algebraMap N M c) < 1) (σ : M ≃ₐ[N] M)
    {w z : Mˣ} (hwz : v (w : M) = v z) :
    (ratioHom σ w)⁻¹ * ratioHom σ z ∈ v.valuationSubring.principalUnitGroup := by
  rw [← map_inv, ← map_mul, ratioHom_mem_principalUnitGroup_iff]
  have hw : v (w : M) ≠ 0 := (v.ne_zero_iff).2 w.ne_zero
  have hu : v ((w⁻¹ * z : Mˣ) : M) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, v.map_mul, map_inv₀, ← hwz,
      inv_mul_cancel₀ hw]
  obtain ⟨c, hc⟩ := hres _ hu
  rw [hu]
  have h1 : σ ((w⁻¹ * z : Mˣ) : M) - ((w⁻¹ * z : Mˣ) : M) =
      σ (((w⁻¹ * z : Mˣ) : M) - algebraMap N M c) -
        (((w⁻¹ * z : Mˣ) : M) - algebraMap N M c) := by
    rw [map_sub, AlgEquiv.commutes]
    ring
  rw [h1]
  calc v (σ (((w⁻¹ * z : Mˣ) : M) - algebraMap N M c) -
          (((w⁻¹ * z : Mˣ) : M) - algebraMap N M c)) ≤
        max (v (σ (((w⁻¹ * z : Mˣ) : M) - algebraMap N M c)))
          (v (((w⁻¹ * z : Mˣ) : M) - algebraMap N M c)) := v.map_sub _ _
    _ < 1 := max_lt (by rw [hinv]; exact hc) hc

/-- **The ramification character (Lemma A6.1, Lemma 4.5.16).** Let each `σ ∈ Gal(M / N)` keep `v`, and let each element of `M` of value `1` be congruent to an element of `N` modulo the maximal ideal. Then `σ ↦ (z ↦ class of σ(z) / z modulo the principal units)` is a homomorphism from `Gal(M / N)` to the commutative group of maps `Mˣ → Mˣ / U₁`.

The class of `σ(z) / z` modulo `U₁` is its residue. So this is the character `σ ↦ χ_σ` with `χ_σ(v(z))` the residue of `σ(z) / z`. The proof of `χ_{στ} = χ_σ χ_τ` uses `v(τ(z)) = v(z)`. -/
def ramificationCharacter (hinv : ∀ (σ : M ≃ₐ[N] M) (x : M), v (σ x) = v x)
    (hres : ∀ u : M, v u = 1 → ∃ c : N, v (u - algebraMap N M c) < 1) :
    (M ≃ₐ[N] M) →* (Mˣ → Mˣ ⧸ v.valuationSubring.principalUnitGroup) where
  toFun σ z := (ratioHom σ z : Mˣ ⧸ v.valuationSubring.principalUnitGroup)
  map_one' := by
    funext z
    rw [ratioHom_one]
    rfl
  map_mul' σ τ := by
    funext z
    have hτ : v ((Units.map (τ : M →* M) z : Mˣ) : M) = v z := by
      rw [Units.coe_map, MonoidHom.coe_ofClass, hinv]
    show ((ratioHom (σ * τ) z : Mˣ) : Mˣ ⧸ v.valuationSubring.principalUnitGroup) =
      (ratioHom σ z : Mˣ ⧸ v.valuationSubring.principalUnitGroup) * (ratioHom τ z : Mˣ ⧸ _)
    rw [ratioHom_mul, QuotientGroup.mk_mul]
    congr 1
    exact QuotientGroup.eq.2 (ratioHom_inv_mul_mem v hinv hres σ hτ)

variable (hinv : ∀ (σ : M ≃ₐ[N] M) (x : M), v (σ x) = v x)
  (hres : ∀ u : M, v u = 1 → ∃ c : N, v (u - algebraMap N M c) < 1)

theorem ramificationCharacter_apply (σ : M ≃ₐ[N] M) (z : Mˣ) :
    ramificationCharacter v hinv hres σ z =
      (ratioHom σ z : Mˣ ⧸ v.valuationSubring.principalUnitGroup) :=
  rfl

/-- **The kernel of the ramification character (Lemma 4.5.16, part 3).** An automorphism `σ` is in the kernel if and only if `v(σ(z) - z) < v(z)` for each `z ≠ 0`. -/
theorem mem_ker_ramificationCharacter_iff (σ : M ≃ₐ[N] M) :
    σ ∈ (ramificationCharacter v hinv hres).ker ↔ ∀ z : M, z ≠ 0 → v (σ z - z) < v z := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h z hz
    have h1 := congrFun h (Units.mk0 z hz)
    rw [ramificationCharacter_apply, Pi.one_apply, QuotientGroup.eq_one_iff,
      ratioHom_mem_principalUnitGroup_iff] at h1
    simpa using h1
  · intro h
    funext z
    rw [ramificationCharacter_apply, Pi.one_apply, QuotientGroup.eq_one_iff,
      ratioHom_mem_principalUnitGroup_iff]
    exact h z z.ne_zero

/-- **The commutators lie in the kernel.** The target of the ramification character is commutative, so `σ τ σ⁻¹ τ⁻¹` is in the kernel. So `Gal(M / N)` modulo the kernel is abelian. -/
theorem commutator_mem_ker_ramificationCharacter (σ τ : M ≃ₐ[N] M) :
    σ * τ * σ⁻¹ * τ⁻¹ ∈ (ramificationCharacter v hinv hres).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
  funext z
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
  rw [mul_comm (ramificationCharacter v hinv hres σ z), mul_inv_cancel_right, mul_inv_cancel]

variable (p : ℕ) [hp : Fact p.Prime]

/-- **No elements of order `p` modulo the principal units.** In characteristic `p`, if `x ^ p` is a principal unit, then `x` is a principal unit. Indeed `(x - 1) ^ p = x ^ p - 1`, so `v(x - 1) ^ p < 1` and `v(x - 1) < 1`. -/
theorem mem_principalUnitGroup_of_pow_mem [CharP M p] (x : Mˣ)
    (h : x ^ p ∈ v.valuationSubring.principalUnitGroup) :
    x ∈ v.valuationSubring.principalUnitGroup := by
  rw [ValuationSubring.mem_principalUnitGroup_iff] at h ⊢
  have e : ((x : M) - 1) ^ p = ((x ^ p : Mˣ) : M) - 1 := by
    rw [sub_pow_char, one_pow, Units.val_pow_eq_pow_val]
  rw [← pow_lt_one_iff_of_nonneg zero_le hp.out.ne_zero, ← map_pow, e]
  exact h

/-- **The target of the character has no elements of order `p`.** In characteristic `p`, if `h ^ p = 1` for a map `h : Mˣ → Mˣ / U₁`, then `h = 1`. -/
theorem eq_one_of_pow_char_eq_one [CharP M p]
    (h : Mˣ → Mˣ ⧸ v.valuationSubring.principalUnitGroup) (hh : h ^ p = 1) : h = 1 := by
  funext z
  have hz := congrFun hh z
  rw [Pi.pow_apply, Pi.one_apply] at hz
  rw [Pi.one_apply]
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (h z)
  rw [← hy] at hz ⊢
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hz
  exact (QuotientGroup.eq_one_iff _).2 (mem_principalUnitGroup_of_pow_mem v p y hz)

/-- **An eigenvector for a root of unity moves.** In characteristic `p`, let `σ(z) = ω z` with `ω ∈ N` a primitive `ℓ`-th root of unity, `ℓ > 1` and `p ∤ ℓ`. Then `v(σ(z) - z) = v(z)`. -/
theorem valuation_sub_eq_of_eq_smul [CharP N p] {σ : M ≃ₐ[N] M} {z : M} {ω : N} {ℓ : ℕ}
    (hω : IsPrimitiveRoot ω ℓ) (hℓ : 1 < ℓ) (hpℓ : ¬ p ∣ ℓ) (hσz : σ z = ω • z) :
    v (σ z - z) = v z := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap N M).injective p
  have h1 : σ z - z = (algebraMap N M ω - 1) * z := by
    rw [hσz, Algebra.smul_def, sub_one_mul]
  rw [h1, v.map_mul, valuation_sub_one_eq_one_of_isPrimitiveRoot v p
    (hω.map_of_injective (algebraMap N M).injective) hℓ hpℓ, one_mul]

/-- **The kernel of the ramification character is a `p`-group (Lemma A6.1).** In characteristic `p`, let `M / N` be finite, let `σ` keep `v` for each `σ`, let each element of value `1` be congruent to an element of `N`, and let `N` contain a primitive `ℓ`-th root of unity for each prime `ℓ ≠ p`. Then the kernel of the ramification character is a `p`-group.

An element `σ` of the kernel with `σ(z) = ω z`, `z ≠ 0`, would have `v(σ(z) - z) = v(z)` by `Singularity.valuation_sub_eq_of_eq_smul`. So `Singularity.isPGroup_of_forall_ne_smul` applies. -/
theorem isPGroup_ker_ramificationCharacter [CharP N p] [FiniteDimensional N M]
    (hroots : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∃ ζ : N, IsPrimitiveRoot ζ ℓ) :
    IsPGroup p (ramificationCharacter v hinv hres).ker := by
  refine isPGroup_of_forall_ne_smul p _ hroots fun σ hσ z ω ℓ hℓ hne hω hz hσz => ?_
  have h1 := (mem_ker_ramificationCharacter_iff v hinv hres σ).1 hσ z hz
  have hpℓ : ¬ p ∣ ℓ := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).1 h).symm
  rw [valuation_sub_eq_of_eq_smul v p hω hℓ.one_lt hpℓ hσz] at h1
  exact lt_irrefl _ h1

/-- **The tame quotient has order prime to `p` (Lemma A6.1).** In characteristic `p`, let `M / N` be finite Galois. Then the fixed field of the kernel of the ramification character has degree prime to `p` over `N`.

The degree is the index of the kernel. If `p` divides it, the theorem of Cauchy gives `g` with `g ^ p` in the kernel and `g` not in the kernel. This is false by `Singularity.eq_one_of_pow_char_eq_one`. -/
theorem finrank_fixedField_ker_ramificationCharacter_coprime [CharP N p] [FiniteDimensional N M]
    [IsGalois N M] : (finrank N (fixedField (ramificationCharacter v hinv hres).ker)).Coprime p := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap N M).injective p
  rw [finrank_fixedField_eq_index]
  refine ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun hdvd => ?_).symm
  set χ := ramificationCharacter v hinv hres
  rw [Subgroup.index_eq_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : g ^ p ∈ χ.ker := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hx]
    exact pow_orderOf_eq_one _
  have h2 : g ∈ χ.ker := by
    rw [MonoidHom.mem_ker] at h1 ⊢
    exact eq_one_of_pow_char_eq_one v p _ ((map_pow χ g p).symm.trans h1)
  rw [(QuotientGroup.eq_one_iff g).2 h2, orderOf_one] at hx
  exact hp.out.one_lt.ne hx

end Character

section Kummer

variable {N M : Type*} [Field N] [Field M] [Algebra N M]

/-- **The resolvent is an eigenvector.** Let `ζ ^ q = 1` and `σ ^ q (z) = z`. Then the resolvent `r_i = ∑_{j < q} ζ ^ (i j) σ ^ j (z)` satisfies `ζ ^ i σ(r_i) = r_i`. -/
theorem smul_apply_resolvent (σ : M ≃ₐ[N] M) {q : ℕ} {ζ : N} (hζ : ζ ^ q = 1) {z : M}
    (hz : (σ ^ q) z = z) (i : ℕ) :
    ζ ^ i • σ (∑ j ∈ Finset.range q, ζ ^ (i * j) • (σ ^ j) z) =
      ∑ j ∈ Finset.range q, ζ ^ (i * j) • (σ ^ j) z := by
  have hg : ∀ j, ζ ^ i • σ (ζ ^ (i * j) • (σ ^ j) z) =
      ζ ^ (i * (j + 1)) • (σ ^ (j + 1)) z := by
    intro j
    have hσj : (σ ^ (j + 1)) z = σ ((σ ^ j) z) := by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [hσj, map_smul, smul_smul, ← pow_add, show i + i * j = i * (j + 1) by ring]
  have hper : ζ ^ (i * q) • (σ ^ q) z = ζ ^ (i * 0) • (σ ^ 0) z := by
    rw [hz, mul_comm i q, pow_mul, hζ]
    simp
  have h1 : ∑ j ∈ Finset.range (q + 1), ζ ^ (i * j) • (σ ^ j) z =
      (∑ j ∈ Finset.range q, ζ ^ (i * (j + 1)) • (σ ^ (j + 1)) z) +
        ζ ^ (i * 0) • (σ ^ 0) z :=
    Finset.sum_range_succ' _ _
  have h2 : ∑ j ∈ Finset.range (q + 1), ζ ^ (i * j) • (σ ^ j) z =
      (∑ j ∈ Finset.range q, ζ ^ (i * j) • (σ ^ j) z) + ζ ^ (i * q) • (σ ^ q) z :=
    Finset.sum_range_succ _ _
  rw [hper] at h2
  rw [map_sum, Finset.smul_sum, Finset.sum_congr rfl fun j _ => hg j]
  exact add_right_cancel (h1.symm.trans h2)

/-- **The sum of the resolvents.** For a primitive `q`-th root of unity `ζ`, `∑_{i < q} ∑_{j < q} ζ ^ (i j) σ ^ j (z) = q z`. -/
theorem sum_resolvent (σ : M ≃ₐ[N] M) {q : ℕ} {ζ : N} (hζ : IsPrimitiveRoot ζ q) (hq : 0 < q)
    (z : M) :
    ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, ζ ^ (i * j) • (σ ^ j) z = (q : N) • z := by
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [mul_zero, pow_zero, AlgEquiv.one_apply, one_smul, Finset.sum_const,
      Finset.card_range]
    exact (Nat.cast_smul_eq_nsmul N q z).symm
  · intro j hj hj0
    rw [← Finset.sum_smul]
    have hne : ζ ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hj0 (Finset.mem_range.1 hj)
    have hgeom : ∑ i ∈ Finset.range q, ζ ^ (i * j) = 0 := by
      simp_rw [mul_comm _ j, pow_mul]
      rw [geom_sum_eq hne, ← pow_mul, mul_comm j q, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
    rw [hgeom, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 hq) h

/-- **Common eigenvectors span the fixed field.** Let `P` be a subgroup of `Gal(M / N)` whose fixed field `E` is stable under `Gal(M / N)`, let the elements of `Gal(M / N)` commute on `E`, and let `σ ^ q ∈ P` for each `σ`. Let `ζ ∈ N` be a primitive `q`-th root of unity with `q ≠ 0` in `N`. Then for each finite set `s` of automorphisms, each `x ∈ E` is in the span of the elements `z ∈ E` that are eigenvectors of each element of `s`.

The proof is by induction on `s`. For `σ ∉ s` and a common eigenvector `z` of `s`, the resolvents of `z` for `σ` are common eigenvectors of `s` and of `σ`, and `z` is `q⁻¹` times their sum. -/
theorem mem_span_eigen_of_mem_fixedField (P : Subgroup (M ≃ₐ[N] M))
    (hstab : ∀ (σ : M ≃ₐ[N] M) (x : M), x ∈ fixedField P → σ x ∈ fixedField P)
    (hcomm : ∀ (σ τ : M ≃ₐ[N] M) (x : M), x ∈ fixedField P → σ (τ x) = τ (σ x))
    {q : ℕ} (hq : ∀ σ : M ≃ₐ[N] M, σ ^ q ∈ P) {ζ : N} (hζ : IsPrimitiveRoot ζ q)
    (hqN : (q : N) ≠ 0) (s : Finset (M ≃ₐ[N] M)) {x : M} (hx : x ∈ fixedField P) :
    x ∈ Submodule.span N {z : M | z ∈ fixedField P ∧ ∀ τ ∈ s, ∃ c : N, τ z = c • z} := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact Submodule.subset_span ⟨hx, by simp⟩
  | insert σ s _ ih =>
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => hqN (by rw [h, Nat.cast_zero])
    refine (Submodule.span_le.2 ?_) (ih hx)
    rintro z ⟨hzE, hzs⟩
    have hzq : (σ ^ q) z = z := (mem_fixedField_iff _ _).1 hzE _ (hq σ)
    obtain ⟨r, hr⟩ : ∃ r : ℕ → M,
        ∀ i, r i = ∑ j ∈ Finset.range q, ζ ^ (i * j) • (σ ^ j) z := ⟨_, fun _ => rfl⟩
    have hrE : ∀ i, r i ∈ fixedField P := fun i => by
      rw [hr]
      exact sum_mem fun j _ => IntermediateField.smul_mem _ (hstab _ _ hzE)
    have hrσ : ∀ i, σ (r i) = (ζ ^ i)⁻¹ • r i := by
      intro i
      have h := smul_apply_resolvent σ hζ.pow_eq_one hzq i
      rw [← hr] at h
      have hζ0 : ζ ^ i ≠ 0 := pow_ne_zero _ (hζ.ne_zero hq0.ne')
      conv_rhs => rw [← h]
      rw [smul_smul, inv_mul_cancel₀ hζ0, one_smul]
    have hrτ : ∀ τ ∈ s, ∀ i, ∃ c : N, τ (r i) = c • r i := by
      intro τ hτ i
      obtain ⟨c, hc⟩ := hzs τ hτ
      refine ⟨c, ?_⟩
      rw [hr, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hcomm τ (σ ^ j) z hzE, hc, map_smul, smul_comm]
    have hsum : z = (q : N)⁻¹ • ∑ i ∈ Finset.range q, r i := by
      rw [Finset.sum_congr rfl fun i _ => hr i, sum_resolvent σ hζ hq0 z, smul_smul,
        inv_mul_cancel₀ hqN, one_smul]
    rw [hsum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span ⟨hrE i, ?_⟩)
    intro τ hτ
    rcases Finset.mem_insert.1 hτ with rfl | hτ
    · exact ⟨_, hrσ i⟩
    · exact hrτ τ hτ i

/-- **The tame part is a Kummer extension (A6.1a and Corollary A6.3).** Let `M / N` be finite Galois, and let `P` be a subgroup of `Gal(M / N)` that contains each commutator `σ τ σ⁻¹ τ⁻¹` and each power `σ ^ q`. Let `ζ ∈ N` be a primitive `q`-th root of unity, with `q ≠ 0` in `N`. Let `S` be an `N`-subspace of `M` that contains each `z ∈ M ^ P` with `z ^ q ∈ N`. Then `M ^ P ⊆ S`.

The group `G / P` is abelian of exponent dividing `q`. By `Singularity.mem_span_eigen_of_mem_fixedField`, each element of `M ^ P` is a sum of common eigenvectors `z` of `G`. If `σ(z) = c_σ z`, then `z = σ ^ q (z) = c_σ ^ q z`, so `c_σ ^ q = 1` and `σ(z ^ q) = z ^ q`. So `z ^ q ∈ N`. -/
theorem fixedField_le_of_kummer [FiniteDimensional N M] [IsGalois N M]
    (P : Subgroup (M ≃ₐ[N] M)) (hcomm : ∀ σ τ : M ≃ₐ[N] M, σ * τ * σ⁻¹ * τ⁻¹ ∈ P) {q : ℕ}
    (hq : ∀ σ : M ≃ₐ[N] M, σ ^ q ∈ P) {ζ : N} (hζ : IsPrimitiveRoot ζ q) (hqN : (q : N) ≠ 0)
    (S : Submodule N M)
    (hS : ∀ z ∈ fixedField P, ∀ b : N, z ^ q = algebraMap N M b → z ∈ S) :
    ∀ x ∈ fixedField P, x ∈ S := by
  classical
  have hfix : ∀ π ∈ P, ∀ x ∈ fixedField P, π x = x := fun π hπ x hx =>
    (mem_fixedField_iff _ _).1 hx π hπ
  have hstab : ∀ (σ : M ≃ₐ[N] M) (x : M), x ∈ fixedField P → σ x ∈ fixedField P := by
    intro σ x hx
    rw [mem_fixedField_iff]
    intro π hπ
    have hmem : σ⁻¹ * π * σ ∈ P := by
      have h := P.mul_mem (hcomm σ⁻¹ π) hπ
      simpa [mul_assoc] using h
    have h := hfix _ hmem x hx
    calc π (σ x) = σ ((σ⁻¹ * π * σ) x) := by simp [AlgEquiv.mul_apply]
      _ = σ x := by rw [h]
  have hcomm' : ∀ (σ τ : M ≃ₐ[N] M) (x : M), x ∈ fixedField P → σ (τ x) = τ (σ x) := by
    intro σ τ x hx
    have hmem : σ⁻¹ * τ⁻¹ * σ * τ ∈ P := by simpa using hcomm σ⁻¹ τ⁻¹
    have h := hfix _ hmem x hx
    calc σ (τ x) = τ (σ ((σ⁻¹ * τ⁻¹ * σ * τ) x)) := by simp [AlgEquiv.mul_apply]
      _ = τ (σ x) := by rw [h]
  have : Fintype (M ≃ₐ[N] M) := Fintype.ofFinite _
  intro x hx
  have hspan := mem_span_eigen_of_mem_fixedField P hstab hcomm' hq hζ hqN Finset.univ hx
  refine (Submodule.span_le.2 ?_) hspan
  rintro z ⟨hzE, hz⟩
  have hfixq : ∀ σ : M ≃ₐ[N] M, σ (z ^ q) = z ^ q := by
    intro σ
    obtain ⟨c, hc⟩ := hz σ (Finset.mem_univ _)
    have hpowc : ∀ k : ℕ, (σ ^ k) z = c ^ k • z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, hc, smul_smul, pow_succ]
    have hcq : c ^ q • z = (1 : N) • z := by
      rw [← hpowc, one_smul]
      exact hfix _ (hq σ) z hzE
    rcases eq_or_ne z 0 with h0 | h0
    · rw [h0, map_pow, map_zero]
    · have hc1 : c ^ q = 1 := by
        have h2 : (c ^ q - 1) • z = 0 := by rw [sub_smul, hcq, sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h0)
      rw [map_pow, hc, smul_pow, hc1, one_smul]
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (z ^ q)).2 hfixq
  exact hS z hzE b hb.symm

end Kummer

section Henselian

variable (p : ℕ) [hp : Fact p.Prime] {N Ω : Type*} [Field N] [Field Ω] [Algebra N Ω]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **An element of value `1` is a unit of the valuation ring.** -/
theorem isUnit_of_valuation_eq_one {F : Type*} [Field F] (w : Valuation F Γ₀)
    (a : w.valuationSubring) (ha : w (a : F) = 1) : IsUnit a :=
  (ValuationSubring.valuation_eq_one_iff _ a).2
    ((Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 ha)

/-- **Tame radicals over a henselian field (Lemma A6.2).** In characteristic `p`, let `N'` be an intermediate field of `Ω / N` whose valuation ring for `w` is henselian with a separably closed residue field. Let `p ∤ q`, `b ∈ N'`, `z ∈ Ω` with `z ^ q = b`, and let `y ∈ N'` satisfy `w(y) ^ q = w(b)`. Then `z ∈ N'`.

The element `u = b / y ^ q` is a unit of the valuation ring `R` of `N'`. It has a `q`-th root `b₀ ∈ R`, and `R` has a primitive `q`-th root of unity `ζ` (`Singularity.exists_pow_eq_of_isUnit`, `Singularity.exists_isPrimitiveRoot_of_henselian`). Then `(z / (y b₀)) ^ q = 1`, so `z / (y b₀)` is a power of `ζ`. -/
theorem mem_of_pow_eq_of_henselian [CharP N p] (N' : IntermediateField N Ω)
    (w : Valuation Ω Γ₀) [HenselianLocalRing (w.comap (algebraMap N' Ω)).valuationSubring]
    [IsSepClosed (IsLocalRing.ResidueField (w.comap (algebraMap N' Ω)).valuationSubring)]
    {q : ℕ} (hqp : q.Coprime p) {b y z : Ω} (hb : b ∈ N') (hy : y ∈ N') (hz : z ^ q = b)
    (hyb : w y ^ q = w b) : z ∈ N' := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap N Ω).injective p
  set R := (w.comap (algebraMap N' Ω)).valuationSubring with hR
  have hpq : ¬ p ∣ q := (Nat.Prime.coprime_iff_not_dvd hp.out).1 hqp.symm
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hpq (dvd_zero p)
  rcases eq_or_ne b 0 with hb0 | hb0
  · rw [hb0] at hz
    rw [pow_eq_zero_iff hq0] at hz
    rw [hz]
    exact zero_mem N'
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hq0, eq_comm, map_eq_zero] at hyb
    exact hb0 hyb
  -- the unit `u = b / y ^ q` of `R`
  have huN : b / y ^ q ∈ N' := div_mem hb (pow_mem hy q)
  have hwu : w (b / y ^ q) = 1 := by
    rw [map_div₀, map_pow, hyb, div_self ((w.ne_zero_iff).2 hb0)]
  have huR : (⟨b / y ^ q, huN⟩ : N') ∈ R := by
    rw [hR, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
    exact le_of_eq hwu
  have huU : IsUnit (⟨⟨b / y ^ q, huN⟩, huR⟩ : R) :=
    isUnit_of_valuation_eq_one _ _ (by rw [Valuation.comap_apply]; exact hwu)
  -- `q` is a unit of `R`
  have hqw : w (q : Ω) = 1 := valuation_natCast_eq_one_of_not_dvd w p hpq
  have hqU : IsUnit ((q : R)) :=
    isUnit_of_valuation_eq_one _ _ (by
      rw [Valuation.comap_apply]
      simpa using hqw)
  obtain ⟨b₀, hb₀⟩ := exists_pow_eq_of_isUnit hqU huU
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_henselian (R := R) hqU
  -- the map `R → Ω`
  let f : R →+* Ω := (algebraMap N' Ω).comp R.subtype
  have hf : Function.Injective f :=
    (algebraMap N' Ω).injective.comp Subtype.val_injective
  have hfb₀ : f b₀ ^ q = b / y ^ q := by
    rw [← map_pow, hb₀]
    rfl
  have hfb₀0 : f b₀ ≠ 0 := by
    intro h
    rw [h, zero_pow hq0, eq_comm, div_eq_zero_iff] at hfb₀
    exact hfb₀.elim hb0 (pow_ne_zero q hy0)
  have h1 : (z / (y * f b₀)) ^ q = 1 := by
    rw [div_pow, mul_pow, hfb₀, hz, mul_div_cancel₀ _ (pow_ne_zero q hy0), div_self hb0]
  have : NeZero q := ⟨hq0⟩
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective hf).eq_pow_of_pow_eq_one h1
  have hfN : ∀ a : R, f a ∈ N' := fun a => (a : N').2
  have hz' : z = f ζ ^ i * (y * f b₀) := by
    rw [hi, div_mul_cancel₀ _ (mul_ne_zero hy0 hfb₀0)]
  rw [hz']
  exact mul_mem (pow_mem (hfN ζ) i) (mul_mem hy (hfN b₀))

omit hp in
/-- **The monomial root (A6.2).** Let `y_i ∈ N'` with `y_i ^ q = x_i`, and let `w(b) = ∏ w(x_i) ^ (e_i)` with `e_i ∈ ℤ`. Then `y = ∏ y_i ^ (e_i)` is in `N'` and `w(y) ^ q = w(b)`. In Target T1 the values of `N` are the group generated by the values of the monomial coordinates, so each `b ≠ 0` in `N` has such an exponent `e`. -/
theorem exists_valuation_pow_eq_of_monomial (N' : IntermediateField N Ω) (w : Valuation Ω Γ₀)
    {m q : ℕ} (x y : Fin m → Ω) (hy : ∀ i, y i ∈ N') (hxy : ∀ i, y i ^ q = x i) {b : Ω}
    (e : Fin m → ℤ) (hb : w b = ∏ i, w (x i) ^ e i) : ∃ y' ∈ N', w y' ^ q = w b := by
  refine ⟨∏ i, y i ^ e i, prod_mem fun i _ => zpow_mem (hy i) (e i), ?_⟩
  rw [map_prod, hb, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, hxy]

end Henselian

section Absorbed

variable (p : ℕ) [hp : Fact p.Prime] {N Ω : Type*} [Field N] [Field Ω] [Algebra N Ω]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The tame part is absorbed by the base change (Lemma A6.1 and Corollary A6.3).** In characteristic `p`, let `M / N` be finite Galois inside `Ω`, and let `v` be a valuation of `M` that every `σ ∈ Gal(M / N)` keeps, such that each element of value `1` is congruent to an element of `N`. Let `N` contain a primitive `n`-th root of unity for each `n` prime to `p`. Let `q` be prime to `p` and a multiple of the index of the kernel of the ramification character. If each `z ∈ M` with `z ^ q ∈ N` lies in `N'`, then `Singularity.TamePartAbsorbed p M N'` holds, with the kernel of the ramification character as the `p`-group. -/
theorem tamePartAbsorbed_of_ramificationCharacter [CharP N p] (M N' : IntermediateField N Ω)
    [FiniteDimensional N M] [IsGalois N M] (v : Valuation M Γ₀)
    (hinv : ∀ (σ : M ≃ₐ[N] M) (x : M), v (σ x) = v x)
    (hres : ∀ u : M, v u = 1 → ∃ c : N, v (u - algebraMap N M c) < 1)
    (hroots : ∀ n : ℕ, n.Coprime p → ∃ ζ : N, IsPrimitiveRoot ζ n) {q : ℕ}
    (hq : (ramificationCharacter v hinv hres).ker.index ∣ q) (hqp : q.Coprime p)
    (habs : ∀ (z : M) (b : N), z ^ q = algebraMap N M b → (z : Ω) ∈ N') :
    TamePartAbsorbed p M N' := by
  set P := (ramificationCharacter v hinv hres).ker
  refine ⟨P, isPGroup_ker_ramificationCharacter v hinv hres p fun ℓ hℓ hne =>
    hroots ℓ ((Nat.coprime_primes hℓ hp.out).2 hne), ?_⟩
  obtain ⟨ζ, hζ⟩ := hroots q hqp
  have hqN : (q : N) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff N p]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 hqp.symm
  have hpow : ∀ σ : M ≃ₐ[N] M, σ ^ q ∈ P := by
    intro σ
    obtain ⟨k, hk⟩ := hq
    rw [hk, pow_mul]
    exact P.pow_mem (Subgroup.pow_index_mem P σ) k
  let S : Submodule N M :=
    (Subalgebra.toSubmodule N'.toSubalgebra).comap (M.val.toLinearMap)
  intro x hx
  exact fixedField_le_of_kummer P (commutator_mem_ker_ramificationCharacter v hinv hres)
    hpow hζ hqN S (fun z _ b hb => habs z b hb) x hx

/-- **The tame part is absorbed by a henselian base change (Lemmas A6.1, A6.2 and A6.3).** In characteristic `p`, let `M / N` be finite Galois inside `Ω`, and let `w` be a valuation of `Ω` whose restriction to `M` is kept by `Gal(M / N)`, such that each element of `M` of value `1` is congruent to an element of `N`. Let `N` contain a primitive `n`-th root of unity for each `n` prime to `p`. Let `N'` be an intermediate field whose valuation ring is henselian with a separably closed residue field. Let `q` be prime to `p` and a multiple of the index of the kernel of the ramification character, and let each value `w(b)` with `b ∈ N`, `b ≠ 0`, be `w(y) ^ q` for some `y ∈ N'`. Then `Singularity.TamePartAbsorbed p M N'` holds.

In Target T1, `N' = N(y)` with `y_i ^ q = x_i`, and the divisibility of the values is `Singularity.exists_valuation_pow_eq_of_monomial`. -/
theorem tamePartAbsorbed_of_henselian [CharP N p] (M N' : IntermediateField N Ω)
    [FiniteDimensional N M] [IsGalois N M] (w : Valuation Ω Γ₀)
    (hinv : ∀ (σ : M ≃ₐ[N] M) (x : M),
      w.comap (algebraMap M Ω) (σ x) = w.comap (algebraMap M Ω) x)
    (hres : ∀ u : M, w.comap (algebraMap M Ω) u = 1 →
      ∃ c : N, w.comap (algebraMap M Ω) (u - algebraMap N M c) < 1)
    (hroots : ∀ n : ℕ, n.Coprime p → ∃ ζ : N, IsPrimitiveRoot ζ n)
    [HenselianLocalRing (w.comap (algebraMap N' Ω)).valuationSubring]
    [IsSepClosed (IsLocalRing.ResidueField (w.comap (algebraMap N' Ω)).valuationSubring)]
    {q : ℕ} (hq : (ramificationCharacter (w.comap (algebraMap M Ω)) hinv hres).ker.index ∣ q)
    (hqp : q.Coprime p)
    (hdiv : ∀ b : N, b ≠ 0 → ∃ y ∈ N', w y ^ q = w (algebraMap N Ω b)) :
    TamePartAbsorbed p M N' := by
  refine tamePartAbsorbed_of_ramificationCharacter p M N' _ hinv hres hroots hq hqp ?_
  intro z b hzb
  have hz : (z : Ω) ^ q = algebraMap N Ω b := by
    have h := congrArg (algebraMap M Ω) hzb
    rwa [map_pow, ← IsScalarTower.algebraMap_apply] at h
  rcases eq_or_ne b 0 with hb0 | hb0
  · have hq0 : q ≠ 0 := by
      rintro rfl
      exact hp.out.one_lt.ne' (Nat.coprime_zero_left p |>.1 hqp)
    rw [hb0, map_zero, pow_eq_zero_iff hq0] at hz
    rw [hz]
    exact zero_mem N'
  obtain ⟨y, hy, hyb⟩ := hdiv b hb0
  exact mem_of_pow_eq_of_henselian p N' w hqp (IntermediateField.algebraMap_mem N' b) hy hz hyb

/-- **The tame part is absorbed, with a henselian base (Lemmas A6.1, A6.2 and A6.3).** This is `Singularity.tamePartAbsorbed_of_henselian` with the invariance of the valuation from `Singularity.valuation_apply_eq_of_henselian` (#524). The valuation ring of `N` for the restriction of `w` must be henselian. In Target T1 the field `N` is henselian. -/
theorem tamePartAbsorbed_of_henselian_base [CharP N p] (M N' : IntermediateField N Ω)
    [FiniteDimensional N M] [IsGalois N M] (w : Valuation Ω Γ₀)
    [HenselianLocalRing ((w.comap (algebraMap M Ω)).valuationSubring.comap (algebraMap N M))]
    (hres : ∀ u : M, w.comap (algebraMap M Ω) u = 1 →
      ∃ c : N, w.comap (algebraMap M Ω) (u - algebraMap N M c) < 1)
    (hroots : ∀ n : ℕ, n.Coprime p → ∃ ζ : N, IsPrimitiveRoot ζ n)
    [HenselianLocalRing (w.comap (algebraMap N' Ω)).valuationSubring]
    [IsSepClosed (IsLocalRing.ResidueField (w.comap (algebraMap N' Ω)).valuationSubring)]
    {q : ℕ} (hq : (ramificationCharacter (w.comap (algebraMap M Ω))
      (valuation_apply_eq_of_henselian _) hres).ker.index ∣ q)
    (hqp : q.Coprime p)
    (hdiv : ∀ b : N, b ≠ 0 → ∃ y ∈ N', w y ^ q = w (algebraMap N Ω b)) :
    TamePartAbsorbed p M N' :=
  tamePartAbsorbed_of_henselian p M N' w _ hres hroots hq hqp hdiv

/-- **The roots of unity from an algebraically closed subfield.** In characteristic `p`, if `N` is an algebra over a separably closed field `k`, then `N` has a primitive `n`-th root of unity for each `n` prime to `p`. In Target T1, `k` is algebraically closed. -/
theorem exists_isPrimitiveRoot_of_isSepClosed (k : Type*) [Field k] [IsSepClosed k] [CharP k p]
    [Algebra k N] {n : ℕ} (hn : n.Coprime p) : ∃ ζ : N, IsPrimitiveRoot ζ n := by
  have : NeZero (n : k) :=
    ⟨by
      rw [Ne, CharP.cast_eq_zero_iff k p]
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  exact ⟨algebraMap k N ζ, hζ.map_of_injective (algebraMap k N).injective⟩

/-- **The reduction to a `p`-group from the ramification character (stage A6).** In characteristic `p`, let `M`, `L` and `N'` be finite intermediate fields of `Ω / N`, with `M / N` Galois and `M N' = Ω`. Let `[L : N] = p ^ a` and let `[N' : N]` be prime to `p`. Under the hypotheses of `Singularity.tamePartAbsorbed_of_henselian`, the extension `Ω / N'` is finite Galois with a `p`-group, `[L N' : N'] = p ^ a`, and `L N'` is the top of a tower of Artin-Schreier steps over `N'`. -/
theorem exists_artinSchreier_tower_of_henselian [CharP N p] (M L N' : IntermediateField N Ω)
    [FiniteDimensional N M] [IsGalois N M] [FiniteDimensional N L] [FiniteDimensional N N']
    (hsup : M ⊔ N' = ⊤) {a : ℕ} (hL : finrank N L = p ^ a) (hN' : (finrank N N').Coprime p)
    (w : Valuation Ω Γ₀)
    (hinv : ∀ (σ : M ≃ₐ[N] M) (x : M),
      w.comap (algebraMap M Ω) (σ x) = w.comap (algebraMap M Ω) x)
    (hres : ∀ u : M, w.comap (algebraMap M Ω) u = 1 →
      ∃ c : N, w.comap (algebraMap M Ω) (u - algebraMap N M c) < 1)
    (hroots : ∀ n : ℕ, n.Coprime p → ∃ ζ : N, IsPrimitiveRoot ζ n)
    [HenselianLocalRing (w.comap (algebraMap N' Ω)).valuationSubring]
    [IsSepClosed (IsLocalRing.ResidueField (w.comap (algebraMap N' Ω)).valuationSubring)]
    {q : ℕ} (hq : (ramificationCharacter (w.comap (algebraMap M Ω)) hinv hres).ker.index ∣ q)
    (hqp : q.Coprime p)
    (hdiv : ∀ b : N, b ≠ 0 → ∃ y ∈ N', w y ^ q = w (algebraMap N Ω b)) :
    IsGalois N' Ω ∧ FiniteDimensional N' Ω ∧ IsPGroup p (Ω ≃ₐ[N'] Ω) ∧
      N'.relfinrank (L ⊔ N') = p ^ a ∧
      ∃ (n : ℕ) (E : ℕ → IntermediateField N' Ω) (θ : ℕ → Ω), E 0 = ⊥ ∧
        E n = extendScalars (le_sup_right : N' ≤ L ⊔ N') ∧
        ∀ i < n, E (i + 1) = E i ⊔ N'⟮θ i⟯ ∧ θ i ∉ E i ∧ θ i ^ p - θ i ∈ E i ∧
          (E i).relfinrank (E (i + 1)) = p :=
  exists_artinSchreier_tower_of_tamePartAbsorbed p M L N' hsup hL hN'
    (tamePartAbsorbed_of_henselian p M N' w hinv hres hroots hq hqp hdiv)

end Absorbed

end Singularity
