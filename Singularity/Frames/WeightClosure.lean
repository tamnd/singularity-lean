/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Singularity.Frames.TorusExpansion

/-!
# The sum of the weight subgroups is integrally closed

Let `W` be an independent weight family of a field `L` whose sum `B` has `L` as its field of
fractions. This file proves that `B` is integrally closed in `L`
(`IsWeightFamily.mem_iSup_of_isIntegral`). It is step L6b of item P8 of Statement P on issue
#1432: the rings of sections of the charts of the normalization of a torus stable closed subset are
integral over graded rings and integrally closed, so they lie in `B`.

## Main results

* `Singularity.IsWeightFamily.sumSubring`: the sum `B` of the `W_ℓ` as a subring of `L`.
* `Singularity.IsWeightFamily.isIntegrallyClosed_sumSubring`: `B` is an integrally closed domain.
* `Singularity.IsWeightFamily.isFractionRing_sumSubring`: `L` is the field of fractions of `B`.
* `Singularity.IsWeightFamily.mem_iSup_of_isIntegral`: an element of `L` integral over `B` lies
  in `B`.

## The proof

Choose a basis `ℓ_1, ..., ℓ_m` of the lattice of weights `ℓ` with `W_ℓ ≠ 0`, nonzero
`t_i ∈ W_{ℓ_i}`, and put `v = t_1 ⋯ t_m`. Write `F = W_0`. The `t_i` are algebraically independent
over `F` (`IsWeightFamily.algebraicIndependent`), so evaluation at `t` is an injective map `ψ` from
the polynomial ring `P = F[X_1, ..., X_m]` into `B`. A nonzero `f ∈ W_ℓ` has `ℓ = Σ e_i ℓ_i` and is
`c t^e` with `c ∈ F`, so `f v^n` lies in `ψ(P)` once `n ≥ |e_i|` for all `i`. Hence every element
of `B` is `ψ(p) / v^n`, and `v` is a unit of `B` with inverse `∏ t_i⁻¹`. So `B` is the localization
of `P` at the powers of `X_1 ⋯ X_m`. The ring `P` is a unique factorization domain, hence
integrally closed, and so is its localization `B`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

universe u

namespace Singularity

namespace IsWeightFamily

variable {L : Type u} [Field L] {r : ℕ} {W : (Fin r → ℤ) → AddSubgroup L}

/-- The sum `B` of the `W_ℓ` as a subring of `L`. -/
def sumSubring (hW : IsWeightFamily W) : Subring L :=
  { (⨆ ℓ, W ℓ : AddSubgroup L) with
    mul_mem' := hW.mul_mem_iSup
    one_mem' := AddSubgroup.mem_iSup_of_mem 0 hW.one_mem }

theorem mem_sumSubring (hW : IsWeightFamily W) {x : L} : x ∈ hW.sumSubring ↔ x ∈ ⨆ ℓ, W ℓ :=
  Iff.rfl

/-- A basis `ℓ_1, ..., ℓ_m` of the lattice of the weights `ℓ` with `W_ℓ ≠ 0`, with nonzero
`t_i ∈ W_{ℓ_i}`. -/
theorem exists_basis (hW : IsWeightFamily W) :
    ∃ (m : ℕ) (ℓ : Fin m → Fin r → ℤ) (t : Fin m → L), LinearIndependent ℤ ℓ ∧
      (∀ ℓ', W ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range ℓ)) ∧ (∀ i, t i ∈ W (ℓ i)) ∧
        ∀ i, t i ≠ 0 := by
  set N := Submodule.span ℤ {ℓ : Fin r → ℤ | W ℓ ≠ ⊥}
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) N
  choose t ht ht0 using fun i => ne_bot_iff.1 (hW.mem_span_iff.1 (b i).2)
  refine ⟨m, fun i => (b i : Fin r → ℤ), t, b.linearIndependent.map' N.subtype
    (Submodule.ker_subtype N), fun ℓ' h => ?_, ht, ht0⟩
  rw [show (Set.range fun i => (b i : Fin r → ℤ)) = N.subtype '' Set.range b by
    rw [← Set.range_comp]; rfl, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  exact hW.mem_span_iff.2 h

section Localization

variable (hW : IsWeightFamily W) {m : ℕ} {ℓ : Fin m → Fin r → ℤ} {t : Fin m → L}
  (hspan : ∀ ℓ', W ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range ℓ)) (ht : ∀ i, t i ∈ W (ℓ i))
  (ht0 : ∀ i, t i ≠ 0)
include hW ht

/-- The value of a polynomial over `W_0` at the `t_i` lies in the sum of the `W_ℓ`. -/
theorem aeval_mem_iSup (p : MvPolynomial (Fin m) hW.invariantField) :
    MvPolynomial.aeval t p ∈ ⨆ ℓ, W ℓ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact AddSubgroup.mem_iSup_of_mem 0 c.2
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact hW.mul_mem_iSup hp (AddSubgroup.mem_iSup_of_mem _ (ht i))

include hspan ht0 in
/-- Every element `z` of the sum of the `W_ℓ` has `z (t_1 ⋯ t_m)^n = p(t)` for a polynomial `p`
over `W_0` and some `n`. For `z = c t^e ∈ W_ℓ` take `n = Σ |e_i|`. -/
theorem exists_mul_prod_pow_eq_aeval {z : L} (hz : z ∈ ⨆ ℓ, W ℓ) :
    ∃ (p : MvPolynomial (Fin m) hW.invariantField) (n : ℕ),
      z * (∏ i, t i) ^ n = MvPolynomial.aeval t p := by
  classical
  refine AddSubgroup.iSup_induction (C := fun z => ∃ (p : MvPolynomial (Fin m) hW.invariantField)
    (n : ℕ), z * (∏ i, t i) ^ n = MvPolynomial.aeval t p) _ hz (fun ℓ' f hf => ?_)
    ⟨0, 0, by simp⟩ ?_
  · by_cases hf0 : f = 0
    · exact ⟨0, 0, by simp [hf0]⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (hspan ℓ' (ne_bot_iff.2 ⟨f, hf, hf0⟩))
    have hte := hW.prod_zpow_mem ht e
    rw [he] at hte
    obtain ⟨c, hc, rfl⟩ := (hW.mem_iff_exists_mul (F := hW.invariantField) (fun _ => Iff.rfl)
      hte (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i))).1 hf
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, 0 ≤ e i + n := ⟨∑ j, (e j).natAbs, fun i => by
      have h1 : ((e i).natAbs : ℤ) ≤ ((∑ j, (e j).natAbs : ℕ) : ℤ) := by
        exact_mod_cast Finset.single_le_sum (f := fun j => (e j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := neg_abs_le (e i)
      rw [← Int.natCast_natAbs] at h2
      omega⟩
    refine ⟨MvPolynomial.C ⟨c, hc⟩ * ∏ i, MvPolynomial.X i ^ (e i + n).toNat, n, ?_⟩
    rw [map_mul, MvPolynomial.aeval_C, map_prod, mul_assoc, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    congr 2
    funext i
    rw [map_pow, MvPolynomial.aeval_X, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (ht0 i),
      Int.toNat_of_nonneg (hn i)]
  · rintro _ _ ⟨p, n, hp⟩ ⟨q, k, hq⟩
    refine ⟨p * (∏ i, MvPolynomial.X i) ^ k + q * (∏ i, MvPolynomial.X i) ^ n, n + k, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_prod, ← hp, ← hq]
    simp only [MvPolynomial.aeval_X]
    ring

end Localization

/-- **The sum of the `W_ℓ` is integrally closed.** It is the localization of a polynomial ring over
`W_0` at the product of the variables. -/
theorem isIntegrallyClosed_sumSubring (hW : IsWeightFamily W) (hind : iSupIndep W) :
    IsIntegrallyClosed hW.sumSubring := by
  classical
  obtain ⟨m, ℓ, t, hℓ, hspan, ht, ht0⟩ := hW.exists_basis
  set F := hW.invariantField
  have hψ : Function.Injective (MvPolynomial.aeval t : MvPolynomial (Fin m) F →ₐ[F] L) :=
    hW.algebraicIndependent hind (fun _ => Iff.rfl) hℓ ht ht0
  let ψ : MvPolynomial (Fin m) F →+* hW.sumSubring :=
    (MvPolynomial.aeval t : MvPolynomial (Fin m) F →ₐ[F] L).toRingHom.codRestrict _
      (hW.aeval_mem_iSup ht)
  let _ : Algebra (MvPolynomial (Fin m) F) hW.sumSubring := ψ.toAlgebra
  set U : MvPolynomial (Fin m) F := ∏ i, MvPolynomial.X i
  have hU : MvPolynomial.aeval t U = ∏ i, t i := by simp [U, map_prod]
  have hv0 : ∏ i, t i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ht0 i
  have hU0 : U ≠ 0 := fun h => hv0 (by rw [← hU, h, map_zero])
  have hunit : IsUnit (ψ U) := by
    refine IsUnit.of_mul_eq_one (a := ψ U) ⟨∏ i, (t i)⁻¹, Subring.prod_mem _ fun i _ =>
      AddSubgroup.mem_iSup_of_mem _ (hW.inv_mem (ht i))⟩ (Subtype.ext ?_)
    change MvPolynomial.aeval t U * ∏ i, (t i)⁻¹ = 1
    rw [hU, Finset.prod_inv_distrib, mul_inv_cancel₀ hv0]
  have : IsLocalization (Submonoid.powers U) hW.sumSubring := by
    rw [isLocalization_iff]
    refine ⟨?_, fun z => ?_, fun {p q} h => ⟨1, by rw [hψ (congrArg Subtype.val h)]⟩⟩
    · rintro ⟨_, n, rfl⟩
      change IsUnit (ψ (U ^ n))
      rw [map_pow]
      exact hunit.pow n
    · obtain ⟨p, n, hp⟩ := hW.exists_mul_prod_pow_eq_aeval hspan ht ht0 (hW.mem_sumSubring.1 z.2)
      refine ⟨(p, ⟨U ^ n, n, rfl⟩), Subtype.ext ?_⟩
      change (z : L) * MvPolynomial.aeval t (U ^ n) = MvPolynomial.aeval t p
      rw [map_pow, hU, hp]
  exact isIntegrallyClosed_of_isLocalization hW.sumSubring (Submonoid.powers U)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hU0)

/-- `L` is the field of fractions of the sum of the `W_ℓ` when every `y ∈ L` has `y s` in the sum
for a nonzero `s` in it. -/
theorem isFractionRing_sumSubring (hW : IsWeightFamily W) (hfrac : HasFractions W) :
    IsFractionRing hW.sumSubring L :=
  IsFractionRing.of_field hW.sumSubring L fun z => by
    obtain ⟨s, hs, hs0, hzs⟩ := hfrac z
    exact ⟨⟨z * s, hzs⟩, ⟨s, hs⟩, (mul_div_cancel_right₀ z hs0).symm⟩

/-- **An element integral over the sum of the `W_ℓ` lies in it.** Let `W` be an independent weight
family of `L` whose sum `B` has `L` as its field of fractions. Then `B` is integrally closed in `L`.
-/
theorem mem_iSup_of_isIntegral (hW : IsWeightFamily W) (hind : iSupIndep W)
    (hfrac : HasFractions W) {x : L} (hx : IsIntegral hW.sumSubring x) : x ∈ ⨆ ℓ, W ℓ := by
  have hcl := hW.isIntegrallyClosed_sumSubring hind
  have hfr := hW.isFractionRing_sumSubring hfrac
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff L).1 hcl hx
  exact y.2

end IsWeightFamily

end Singularity
