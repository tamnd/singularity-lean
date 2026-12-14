/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Valuation.Basic

/-!
# The character projections of the tame descent

This file is part of the Lean proof of Target T1 (milestone S10), Level 5 of the plan: the tower and the tame descent. Target T1 is a case of local uniformization in characteristic `p`: a function field of transcendence degree `m + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ m`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

In the tame descent (Volume 9, Lemma 4.6.1 and Proposition 4.6.2 of the handbook, and stage A7 of the proof of Target T1) the field `M = K'` is a Galois extension of `F = K` whose group `G` has order prime to `p`. Each element `u` of `M` is the sum of its components `u_χ = |G|⁻¹ ∑_σ χ(σ)⁻¹ σ(u)`, one for each character `χ` of `G`. The component `u_χ` moves by `χ`: `τ(u_χ) = χ(τ) u_χ`. If `z ≠ 0` moves by `χ` too, then `u_χ / z` lies in `F`. When `M = K(y)` is the Kummer extension of a monomial base, the components of `∑_a c_a y ^ a` are the terms `c_a y ^ a`. The valuation does not see the action of `G`, and the order of `G` is a unit for the valuation, so the averaging does not increase the value: `w(u_χ) ≤ w(u)`. This gives Steps 2 and 3 of Proposition 4.6.2: a component of an element at a distance less than `r` from `t` is at a distance less than `r` from the same component of `t`.

## Main definitions

* `Singularity.charProj χ u`: the component `|G|⁻¹ ∑_σ χ(σ)⁻¹ σ(u)` of `u` for a character `χ : Gal(M / F) →* Fˣ`.
* `Singularity.charProjLinearMap χ`: the same map as an `F`-linear map.

## Main results

* `Singularity.charProj_apply` (Volume 9, Lemma 4.6.1 of the handbook): `τ(u_χ) = χ(τ) u_χ`.
* `Singularity.charProj_div_mem_bot`: if `M / F` is Galois and `z` moves by `χ`, then `u_χ / z ∈ F`.
* `Singularity.charProj_eq_self_of_eigen` and `Singularity.charProj_eq_zero_of_eigen`: if `z` moves by `χ'`, then `z_χ = z` for `χ = χ'` and `z_χ = 0` for `χ ≠ χ'`.
* `Singularity.charProj_sum_smul_of_eigen` and `Singularity.sum_charProj_eq_self`: if the `z_a` move by different characters `χ_a`, then the `χ_a`-component of `∑_b c_b z_b` is `c_a z_a`, and the sum of the components of an element of the span of the `z_a` is the element.
* `Singularity.valuation_charProj_le` and `Singularity.valuation_charProj_sub_lt` (Volume 9, Proposition 4.6.2 of the handbook, Steps 2 and 3): if `w ∘ σ = w` for each `σ` and `w(|G|) = 1`, then `w(u_χ) ≤ w(u)`, and `w(u - t) < r` gives `w(u_χ - t_χ) < r`.
* `Singularity.exists_valuation_sub_lt_iff_mul` (Volume 9, Proposition 4.6.2 of the handbook, Step 5): for `z ≠ 0` in a subfield `S`, the element `z⁻¹ T` is at a distance less than `r` from `S` if and only if `T` is at a distance less than `r w(z)` from `S`.

## The proof

The formula `τ(u_χ) = χ(τ) u_χ` comes from the change of variable `σ ↦ τ σ` in the sum. If `z` moves by `χ'`, then `χ(σ)⁻¹ σ(z) = (χ⁻¹ χ')(σ) z`, and the sum over `G` of the values of the character `χ⁻¹ χ'` is `|G|` or `0` (`sum_hom_units`). Each value `χ(σ)` is a root of unity, so `w(χ(σ)) = 1`, and the value of the average is at most the largest value of a term.

## Inputs from other levels

* The hypothesis `w ∘ σ = w` holds because the valuation of a henselian field has one extension to `M`. This is the uniqueness for the henselization (Level 3 of the plan).
* The hypothesis `w(|G|) = 1` holds because `|G|` is prime to `p` and the residue field has characteristic `p`.
* The characters `χ_a` and the elements `z_a = y ^ a` with `τ(y ^ a) = χ_a(τ) y ^ a` come from Kummer theory for `K' = K(y)`, with the roots of unity of order `n` in `K`. This is part of the tame base change (Level 1 and Level 4 of the plan), and it is a hypothesis here.

## What is not proved

* Step 1 of Proposition 4.6.2 (the conjugates of a coordinate are coordinates of the conjugate fields) needs the uniqueness of the henselization (Level 3 of the plan). The polynomial form of Step 2, with the Hasse derivatives, is not in this file.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.6, Lemma 4.6.1 and Proposition 4.6.2.
-/

open scoped BigOperators

namespace Singularity

section Projection

variable {F M : Type*} [Field F] [Field M] [Algebra F M] [FiniteDimensional F M]

/-- The component `u_χ = |G|⁻¹ ∑_σ χ(σ)⁻¹ σ(u)` of `u` for a character `χ` of `G = Gal(M / F)` (Volume 9, Lemma 4.6.1 of the handbook). -/
noncomputable def charProj (χ : (M ≃ₐ[F] M) →* Fˣ) (u : M) : M :=
  (Fintype.card (M ≃ₐ[F] M) : M)⁻¹ *
    ∑ σ : M ≃ₐ[F] M, algebraMap F M (((χ σ)⁻¹ : Fˣ) : F) * σ u

theorem charProj_add (χ : (M ≃ₐ[F] M) →* Fˣ) (u v : M) :
    charProj χ (u + v) = charProj χ u + charProj χ v := by
  simp only [charProj, map_add, mul_add, Finset.sum_add_distrib]

theorem charProj_smul (χ : (M ≃ₐ[F] M) →* Fˣ) (c : F) (u : M) :
    charProj χ (c • u) = c • charProj χ u := by
  simp only [charProj, Algebra.smul_def, map_mul, AlgEquiv.commutes, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The component for `χ` as an `F`-linear map. -/
noncomputable def charProjLinearMap (χ : (M ≃ₐ[F] M) →* Fˣ) : M →ₗ[F] M where
  toFun := charProj χ
  map_add' := charProj_add χ
  map_smul' := charProj_smul χ

@[simp]
theorem charProjLinearMap_apply (χ : (M ≃ₐ[F] M) →* Fˣ) (u : M) :
    charProjLinearMap χ u = charProj χ u :=
  rfl

theorem charProj_sub (χ : (M ≃ₐ[F] M) →* Fˣ) (u v : M) :
    charProj χ (u - v) = charProj χ u - charProj χ v :=
  map_sub (charProjLinearMap χ) u v

/-- **The component moves by the character** (Volume 9, Lemma 4.6.1 of the handbook): `τ(u_χ) = χ(τ) u_χ` for each `τ ∈ G`. -/
theorem charProj_apply (χ : (M ≃ₐ[F] M) →* Fˣ) (u : M) (τ : M ≃ₐ[F] M) :
    τ (charProj χ u) = algebraMap F M (χ τ : F) * charProj χ u := by
  simp only [charProj, map_mul, map_inv₀, map_natCast, map_sum, AlgEquiv.commutes]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : algebraMap F M (χ τ : F) * algebraMap F M (((χ (τ * σ))⁻¹ : Fˣ) : F) =
      algebraMap F M (((χ σ)⁻¹ : Fˣ) : F) := by
    rw [← map_mul, ← Units.val_mul, map_mul, mul_inv, mul_inv_cancel_left]
  simp only [Equiv.coe_mulLeft, AlgEquiv.mul_apply]
  rw [← h]
  ring

/-- If `M / F` is Galois and `z` moves by `χ`, then `u_χ / z` lies in `F`. For `z = 0` the quotient is `0`. -/
theorem charProj_div_mem_bot [IsGalois F M] (χ : (M ≃ₐ[F] M) →* Fˣ) (u : M) {z : M}
    (hz : ∀ τ : M ≃ₐ[F] M, τ z = algebraMap F M (χ τ : F) * z) :
    charProj χ u / z ∈ (⊥ : IntermediateField F M) := by
  rw [IsGalois.mem_bot_iff_fixed]
  intro τ
  have ha : algebraMap F M (χ τ : F) ≠ 0 := by simp
  rw [map_div₀, charProj_apply, hz, mul_div_mul_left _ _ ha]

/-- If `z` moves by `χ` and `|G| ≠ 0` in `M`, then the `χ`-component of `z` is `z`. -/
theorem charProj_eq_self_of_eigen (χ : (M ≃ₐ[F] M) →* Fˣ) {z : M}
    (hz : ∀ τ : M ≃ₐ[F] M, τ z = algebraMap F M (χ τ : F) * z)
    (hcard : (Fintype.card (M ≃ₐ[F] M) : M) ≠ 0) : charProj χ z = z := by
  have h : ∀ σ : M ≃ₐ[F] M, algebraMap F M (((χ σ)⁻¹ : Fˣ) : F) * σ z = z := by
    intro σ
    rw [hz, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
      one_mul]
  rw [charProj, Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- If `z` moves by `χ'` and `χ ≠ χ'`, then the `χ`-component of `z` is `0`. -/
theorem charProj_eq_zero_of_eigen {χ χ' : (M ≃ₐ[F] M) →* Fˣ} (hne : χ ≠ χ') {z : M}
    (hz : ∀ τ : M ≃ₐ[F] M, τ z = algebraMap F M (χ' τ : F) * z) : charProj χ z = 0 := by
  set ψ : (M ≃ₐ[F] M) →* F := (Units.coeHom F).comp (χ⁻¹ * χ') with hψ
  have hψ1 : ψ ≠ 1 := by
    intro h
    apply hne
    ext σ
    have h1 : ψ σ = 1 := by rw [h, MonoidHom.one_apply]
    simp only [hψ, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
      MonoidHom.mul_apply, MonoidHom.inv_apply] at h1
    have h2 : (χ σ)⁻¹ * χ' σ = 1 := Units.ext h1
    rw [inv_mul_eq_one] at h2
    rw [h2]
  have h : ∀ σ : M ≃ₐ[F] M, algebraMap F M (((χ σ)⁻¹ : Fˣ) : F) * σ z =
      algebraMap F M (ψ σ) * z := by
    intro σ
    rw [hz, ← mul_assoc, ← map_mul, ← Units.val_mul]
    simp [hψ]
  rw [charProj, Finset.sum_congr rfl fun σ _ => h σ, ← Finset.sum_mul, ← map_sum,
    sum_hom_units_eq_zero ψ hψ1, map_zero, zero_mul, mul_zero]

/-- **The components of a combination of eigenvectors** (Volume 9, Lemma 4.6.1 of the handbook). Let the `z_a` move by different characters `χ_a`, and let `|G| ≠ 0` in `M`. Then the `χ_a`-component of `∑_b c_b z_b` is `c_a z_a`. For the Kummer extension `K' = K(y)` the `z_a` are the monomials `y ^ a`. -/
theorem charProj_sum_smul_of_eigen {A : Type*} [Fintype A] [DecidableEq A]
    (χ : A → ((M ≃ₐ[F] M) →* Fˣ)) (hχ : Function.Injective χ) (z : A → M)
    (hz : ∀ a (τ : M ≃ₐ[F] M), τ (z a) = algebraMap F M (χ a τ : F) * z a)
    (hcard : (Fintype.card (M ≃ₐ[F] M) : M) ≠ 0) (c : A → F) (a : A) :
    charProj (χ a) (∑ b, c b • z b) = c a • z a := by
  have h := map_sum (charProjLinearMap (χ a)) (fun b => c b • z b) Finset.univ
  simp only [charProjLinearMap_apply, charProj_smul] at h
  rw [h, Finset.sum_eq_single a]
  · rw [charProj_eq_self_of_eigen (χ a) (hz a) hcard]
  · intro b _ hb
    rw [charProj_eq_zero_of_eigen (fun h => hb (hχ h).symm) (hz b), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The sum of the components.** Under the hypotheses of `Singularity.charProj_sum_smul_of_eigen`, each element `u` of the `F`-span of the `z_a` is the sum of its components `u_{χ_a}`. -/
theorem sum_charProj_eq_self {A : Type*} [Fintype A] [DecidableEq A]
    (χ : A → ((M ≃ₐ[F] M) →* Fˣ)) (hχ : Function.Injective χ) (z : A → M)
    (hz : ∀ a (τ : M ≃ₐ[F] M), τ (z a) = algebraMap F M (χ a τ : F) * z a)
    (hcard : (Fintype.card (M ≃ₐ[F] M) : M) ≠ 0) {u : M}
    (hu : u ∈ Submodule.span F (Set.range z)) : ∑ a, charProj (χ a) u = u := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hu
  exact Finset.sum_congr rfl fun a _ => charProj_sum_smul_of_eigen χ hχ z hz hcard c a

end Projection

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- An element of a linearly ordered commutative group with zero with a power equal to `1` is `1`. -/
theorem eq_one_of_pow_eq_one {a : Γ₀} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rcases lt_trichotomy a 1 with ha | ha | ha
  · have h1 : a ^ k * a ≤ 1 * a := mul_le_mul_left (pow_le_one' ha.le k) a
    rw [← pow_succ, one_mul, h] at h1
    exact absurd (lt_of_le_of_lt h1 ha) (lt_irrefl 1)
  · exact ha
  · have h1 : 1 * a ≤ a ^ k * a := mul_le_mul_left (one_le_pow_of_one_le' ha.le k) a
    rw [← pow_succ, one_mul, h] at h1
    exact absurd (lt_of_lt_of_le ha h1) (lt_irrefl 1)

variable {F M : Type*} [Field F] [Field M] [Algebra F M] [FiniteDimensional F M]
  (w : Valuation M Γ₀)

/-- The values of a character are roots of unity, so their values are `1`. -/
theorem valuation_algebraMap_char_inv (χ : (M ≃ₐ[F] M) →* Fˣ) (σ : M ≃ₐ[F] M) :
    w (algebraMap F M (((χ σ)⁻¹ : Fˣ) : F)) = 1 := by
  have hn : Fintype.card (M ≃ₐ[F] M) ≠ 0 := Fintype.card_ne_zero
  refine eq_one_of_pow_eq_one hn ?_
  rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_inv, ← map_pow,
    pow_card_eq_one,
    map_one, Units.val_one, map_one, map_one]

/-- **The averaging does not increase the value** (Volume 9, Proposition 4.6.2 of the handbook, Step 2). If `w ∘ σ = w` for each `σ ∈ G` and `w(|G|) = 1`, then `w(u_χ) ≤ w(u)`. -/
theorem valuation_charProj_le (hw : ∀ (σ : M ≃ₐ[F] M) (x : M), w (σ x) = w x)
    (hcard : w (Fintype.card (M ≃ₐ[F] M) : M) = 1) (χ : (M ≃ₐ[F] M) →* Fˣ) (u : M) :
    w (charProj χ u) ≤ w u := by
  rw [charProj, map_mul, map_inv₀, hcard, inv_one, one_mul]
  refine Valuation.map_sum_le w fun σ _ => ?_
  rw [map_mul, valuation_algebraMap_char_inv, one_mul, hw]

/-- The strict form of `Singularity.valuation_charProj_le`: if `w(u) < r`, then `w(u_χ) < r`. -/
theorem valuation_charProj_lt (hw : ∀ (σ : M ≃ₐ[F] M) (x : M), w (σ x) = w x)
    (hcard : w (Fintype.card (M ≃ₐ[F] M) : M) = 1) (χ : (M ≃ₐ[F] M) →* Fˣ) {u : M}
    {r : Γ₀}
    (h : w u < r) : w (charProj χ u) < r :=
  lt_of_le_of_lt (valuation_charProj_le w hw hcard χ u) h

/-- **The components keep the distance** (Volume 9, Proposition 4.6.2 of the handbook, Step 3). If `w ∘ σ = w` for each `σ ∈ G`, `w(|G|) = 1` and `w(u - t) < r`, then `w(u_χ - t_χ) < r`. -/
theorem valuation_charProj_sub_lt (hw : ∀ (σ : M ≃ₐ[F] M) (x : M), w (σ x) = w x)
    (hcard : w (Fintype.card (M ≃ₐ[F] M) : M) = 1) (χ : (M ≃ₐ[F] M) →* Fˣ) {u t : M}
    {r : Γ₀} (h : w (u - t) < r) : w (charProj χ u - charProj χ t) < r := by
  rw [← charProj_sub]
  exact valuation_charProj_lt w hw hcard χ h

/-- **The graded components are bounded by the element.** Under the hypotheses of `Singularity.charProj_sum_smul_of_eigen` and `Singularity.valuation_charProj_le`, each term of `u = ∑_b c_b z_b` has a value at most `w(u)`. -/
theorem valuation_smul_le_of_eigen {A : Type*} [Fintype A] [DecidableEq A]
    (hw : ∀ (σ : M ≃ₐ[F] M) (x : M), w (σ x) = w x)
    (hcard : w (Fintype.card (M ≃ₐ[F] M) : M) = 1)
    (χ : A → ((M ≃ₐ[F] M) →* Fˣ)) (hχ : Function.Injective χ) (z : A → M)
    (hz : ∀ a (τ : M ≃ₐ[F] M), τ (z a) = algebraMap F M (χ a τ : F) * z a)
    (c : A → F) (a : A) : w (c a • z a) ≤ w (∑ b, c b • z b) := by
  have hcard0 : (Fintype.card (M ≃ₐ[F] M) : M) ≠ 0 := by
    intro h
    rw [h, map_zero] at hcard
    exact zero_ne_one hcard
  rw [← charProj_sum_smul_of_eigen χ hχ z hz hcard0 c a]
  exact valuation_charProj_le w hw hcard (χ a) _

end Valuation

section Shift

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation E Γ₀)

/-- **The shift of the distance** (Volume 9, Proposition 4.6.2 of the handbook, Step 5). Let `S` be a subfield of `E` and let `z ≠ 0` lie in `S`. Then `z⁻¹ T` is at a distance less than `r` from `S` if and only if `T` is at a distance less than `r w(z)` from `S`. In Step 5 the element `z` is the monomial `y ^ a`, and the distance of the coordinate moves by `ν(y ^ a)`. -/
theorem exists_valuation_sub_lt_iff_mul (S : Subfield E) {z : E} (hz : z ∈ S) (hz0 : z ≠ 0)
    (T : E) (r : Γ₀) :
    (∃ c ∈ S, w (z⁻¹ * T - c) < r) ↔ ∃ c ∈ S, w (T - c) < r * w z := by
  have hwz : w z ≠ 0 := (Valuation.ne_zero_iff w).2 hz0
  have key : ∀ c : E, w (z⁻¹ * T - c) = (w z)⁻¹ * w (T - z * c) := by
    intro c
    rw [← map_inv₀, ← map_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨z * c, S.mul_mem hz hc, ?_⟩
    rw [key] at h
    rwa [inv_mul_lt_iff₀ (zero_lt_iff.2 hwz), mul_comm (w z) r] at h
  · rintro ⟨c, hc, h⟩
    refine ⟨z⁻¹ * c, S.mul_mem (S.inv_mem hz) hc, ?_⟩
    rw [key, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, inv_mul_lt_iff₀ (zero_lt_iff.2 hwz),
      mul_comm (w z) r]
    exact h

end Shift

end Singularity
