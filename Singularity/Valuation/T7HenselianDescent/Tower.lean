/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7KummerChart.Plane
import Singularity.Valuation.T7AbhyankarSubfield.Steps
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Hensel-Kummer towers (Target T7)

This module is part of Target T7, box B7 of issue #685. It formalizes the algebraic core of the second half of Section 11.59 of Volume 9 of the handbook, "Descent inside the henselization and Hensel-Kummer towers": Theorem 11.59.8, part 1, the dictionary (11.59.1), Theorem 11.59.9, Corollary 11.59.10, Example 11.59.11 and Exercises 1 and 2. The companion module `Singularity.Valuation.T7HenselianDescent.Descent` treats the first half of the section.

## Main results

* `algEquiv_apply_eq_of_pow_eq_one`, `kummer_ratio_pow`, `kummerHom`, `kummerHom_injective`, `card_aut_dvd_prod`, `isSplittingField_kummer`, `isSeparable_kummer`, `isGalois_kummer`, `finrank_dvd_prod`: Theorem 11.59.8, part 1, the local degree. Let `F` contain a primitive `n_i`-th root of unity for each `i`, and let `L` be generated over `F` by elements `X_i` with `X_i ^ n_i = s_i ∈ F^×` and `p ∤ n_i`. Then `σ ↦ (σ(X_i) / X_i)_i` is an injective homomorphism of `Gal(L/F)` to `∏_i μ_(n_i)`, `L/F` is a Galois extension, and `[L : F]` divides `n_1 ⋯ n_r`.
* `not_pow_of_isSeparable`: Theorem 11.59.8, part 2, the step `f ∉ E^p`.
* `zmon_dictionary`: the dictionary (11.59.1), `z^n = X^(det(n, v)) y^(det(u, n))`.
* `det2_neg_right`, `exists_det2_eq_one_isCoprime`, `existsUnique_min_of_independent`: Theorem 11.59.9, the sign of `v` and part 3.
* `zmon_of_conditionD`, `pow_d_eq`, `eq_zero_of_conditionD_self`, `kappa_mul_eta_pow`, `kappa_self`, `sum_kappa_mul_eta_pow`, `hensel_polynomial_eval`, `residue_polynomial_simple_root`: Theorem 11.59.9, the Hensel root. Under condition (D), `X^d = η Φ / (a_(s*) y^(β*))`, `κ_s η^(k_s + 1) = a_s z^s / Φ`, `∑_s κ_s η^(k_s + 1) = 1`, `P(η) = 0`, and `1` is a simple root of `Y^N (Y - 1)`.
* `phi4_regimes`, `phi4_conditionD_part1`, `phi4_conditionD_part2`, `phi4_conditionD_part3`, `corollary_part1_eval`, `exercise1_root`, `exercise1_discrim`, `corollary_part2_eval`, `exercise2_x2`, `exercise2_root`: Corollary 11.59.10 and the identities of Exercises 1 and 2.
* `example_part1_not_conditionD`, `example_part1_regimes`, `dvd_det2_of_mem_pZ2`: Example 11.59.11, the failure of condition (D), and the remark on a dominant exponent in `p ℤ^2`.

## What is not proved

The valuations, the henselization, the good rings and the unobstructed steps are not in this module. They enter as explicit hypotheses, and the docstrings say so. This covers the lemma of Hensel and the uniqueness of its root in `𝒪_(E^h)` (so `E_2 ⊆ E_1^h`), the fact that `E_1^h` contains `k` and so the roots of unity, the equality `E^h = E_1^h(X_1, …, X_r)`, Lemma 11.2.2, Lemma 11.25.2, Lemma 11.53.1, Theorem 11.54.2, Lemma 11.56.1, Theorem 11.58.1, Theorem 11.35.3 and so [Tem13, Theorem 4.4.16], and [Kuh10c, Theorem 1.6, Part A]. The parts 2 and 3 of Theorem 11.59.8 and the parts 1 and 2 of Theorem 11.59.9 are not proved: only their algebraic steps are.

In Theorem 11.59.8, part 1, the module takes the field `E_1^h` of the handbook as a field `F` with the roots of unity, and the generation `E^h = E_1^h(X_1, …, X_r)` as the hypothesis `Algebra.adjoin F (Set.range ξ) = ⊤`. For algebraic generators this is the same as the generation as a field.

The irreducibility claims of Exercise 1 (the polynomial of degree `6` is irreducible, and the discriminant is not a square) and the degrees `[E' : E_1] = 6`, `[E' : E_1] = 3` are not proved. Only the identities are.

## References

* Volume 9 of the handbook, Section 11.59, "Descent inside the henselization and Hensel-Kummer towers".
* [Lan02] S. Lang, Algebra, Chapter VI, Section 8 (Kummer theory).
-/

open Polynomial

namespace Singularity

namespace T7HenselianDescent

open T7AbhyankarSubfield

/-! ### The local degree of a Hensel-Kummer tower (Theorem 11.59.8, part 1) -/

section Kummer

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
  {n : ι → ℕ} [∀ i, NeZero (n i)] {ζ : ι → F} {ξ : ι → L} {s : ι → F}

/-- **Theorem 11.59.8, part 1, the roots of unity are fixed.** If `F` contains a primitive `m`-th root of unity, then each automorphism of `L` over `F` fixes each `m`-th root of unity of `L`. -/
theorem algEquiv_apply_eq_of_pow_eq_one {m : ℕ} [NeZero m] {ω : F} (hω : IsPrimitiveRoot ω m)
    (σ : L ≃ₐ[F] L) {c : L} (hc : c ^ m = 1) : σ c = c := by
  have h := hω.map_of_injective (algebraMap F L).injective
  obtain ⟨j, -, rfl⟩ := h.eq_pow_of_pow_eq_one hc
  rw [map_pow, AlgEquiv.commutes]

omit [Fintype ι] [∀ i, NeZero (n i)] in
/-- **Theorem 11.59.8, part 1, the Kummer ratio.** If `X_i ^ n_i = s_i ∈ F`, then `σ(X_i) / X_i` is an `n_i`-th root of unity. -/
theorem kummer_ratio_pow (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i)) (hX0 : ∀ i, ξ i ≠ 0)
    (σ : L ≃ₐ[F] L) (i : ι) : (σ (ξ i) / ξ i) ^ n i = 1 := by
  rw [div_pow, ← map_pow, hX, AlgEquiv.commutes, ← hX, div_self (pow_ne_zero _ (hX0 i))]

/-- **Theorem 11.59.8, part 1, the Kummer map** (Volume 9 of the handbook). The homomorphism `σ ↦ (σ(X_i) / X_i)_i` of `Gal(L/F)` to `∏_i μ_(n_i)(L)`. It is a homomorphism because the roots of unity lie in `F`, so `σ` fixes them. -/
noncomputable def kummerHom (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i)) (hX0 : ∀ i, ξ i ≠ 0) :
    (L ≃ₐ[F] L) →* ((i : ι) → rootsOfUnity (n i) L) where
  toFun σ i := ⟨Units.mk0 (σ (ξ i) / ξ i) (div_ne_zero ((map_ne_zero σ).2 (hX0 i)) (hX0 i)), by
    rw [mem_rootsOfUnity]
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact kummer_ratio_pow hX hX0 σ i⟩
  map_one' := by
    funext i
    apply Subtype.ext
    apply Units.ext
    simp [div_self (hX0 i)]
  map_mul' σ τ := by
    funext i
    apply Subtype.ext
    apply Units.ext
    have h1 : σ (τ (ξ i) / ξ i) = τ (ξ i) / ξ i :=
      algEquiv_apply_eq_of_pow_eq_one (hζ i) σ (kummer_ratio_pow hX hX0 τ i)
    have h2 : σ (τ (ξ i)) = τ (ξ i) / ξ i * σ (ξ i) := by
      rw [← h1, ← map_mul, div_mul_cancel₀ _ (hX0 i)]
    simp only [AlgEquiv.mul_apply, Units.val_mk0, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul, h2]
    field_simp

omit [Fintype ι] in
/-- **Theorem 11.59.8, part 1, the Kummer map is injective** (Volume 9 of the handbook). If the `X_i` generate `L` over `F`, then an automorphism with `σ(X_i) = X_i` for each `i` is the identity. -/
theorem kummerHom_injective (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i)) (hX0 : ∀ i, ξ i ≠ 0)
    (hadj : Algebra.adjoin F (Set.range ξ) = ⊤) : Function.Injective (kummerHom hζ hX hX0) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hfix : ∀ i, σ (ξ i) = ξ i := by
    intro i
    have h := congrArg (fun f => ((f i : Lˣ) : L)) hσ
    simp only [kummerHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Pi.one_apply,
      OneMemClass.coe_one, Units.val_one] at h
    rwa [div_eq_one_iff_eq (hX0 i)] at h
  apply AlgEquiv.coe_toAlgHom_injective
  refine AlgHom.ext_of_adjoin_eq_top hadj ?_
  rintro _ ⟨i, rfl⟩
  simp [hfix i]

/-- **Theorem 11.59.8, part 1, the order of the group** (Volume 9 of the handbook). The order of `Gal(L/F)` divides `n_1 ⋯ n_r`. -/
theorem card_aut_dvd_prod (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i)) (hX0 : ∀ i, ξ i ≠ 0)
    (hadj : Algebra.adjoin F (Set.range ξ) = ⊤) : Nat.card (L ≃ₐ[F] L) ∣ ∏ i, n i := by
  have h := Subgroup.card_dvd_of_injective _ (kummerHom_injective hζ hX hX0 hadj)
  rwa [Nat.card_pi, Finset.prod_congr rfl fun i _ =>
    ((hζ i).map_of_injective (algebraMap F L).injective).card_rootsOfUnity] at h

/-- **Theorem 11.59.8, part 1, the splitting field** (Volume 9 of the handbook). `L` is the splitting field over `F` of `∏_i (Y^(n_i) - s_i)`. -/
theorem isSplittingField_kummer (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i)) (hadj : Algebra.adjoin F (Set.range ξ) = ⊤) :
    IsSplittingField F L (∏ i, (X ^ n i - C (s i))) where
  splits' := by
    rw [Polynomial.map_prod]
    refine Splits.prod fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      ((hζ i).map_of_injective (algebraMap F L).injective) (hX i)
  adjoin_rootSet' := by
    rw [eq_top_iff, ← hadj]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨i, rfl⟩
    rw [mem_rootSet]
    refine ⟨(monic_prod_of_monic _ _ fun j _ =>
      monic_X_pow_sub_C (s j) (NeZero.ne (n j))).ne_zero, ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hX i])

omit [Fintype ι] [∀ i, NeZero (n i)] in
/-- **Theorem 11.59.8, part 1, separability** (Volume 9 of the handbook). If `p ∤ n_i` and `s_i ≠ 0`, then `L/F` is separable. -/
theorem isSeparable_kummer {p : ℕ} [CharP F p] (hp : ∀ i, ¬ p ∣ n i) (hs : ∀ i, s i ≠ 0)
    (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i)) (hadj : Algebra.adjoin F (Set.range ξ) = ⊤) :
    Algebra.IsSeparable F L := by
  have h1 : Algebra.IsSeparable F (IntermediateField.adjoin F (Set.range ξ)) :=
    T7KummerChart.isSeparable_adjoin_of_pow_eq (Set.range ξ) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨n i, s i, hp i, hs i, hX i⟩)
  have htop : IntermediateField.adjoin F (Set.range ξ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin F (Set.range ξ) := hadj ▸ Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin F _ hx
  exact Algebra.IsSeparable.of_algHom (E' := IntermediateField.adjoin F (Set.range ξ)) F
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).symm.toAlgHom

omit [Fintype ι] in
/-- **Theorem 11.59.8, part 1, a helper.** A radical `ξ_i` with `ξ_i ^ n_i = s_i ≠ 0` is not zero. -/
theorem ne_zero_of_pow_eq (hs : ∀ i, s i ≠ 0) (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i))
    (i : ι) : ξ i ≠ 0 := by
  intro h
  have h1 := hX i
  rw [h, zero_pow (NeZero.ne _), eq_comm, map_eq_zero] at h1
  exact hs i h1

/-- **Theorem 11.59.8, part 1, the Galois extension.** -/
theorem isGalois_kummer {p : ℕ} [CharP F p] (hp : ∀ i, ¬ p ∣ n i) (hs : ∀ i, s i ≠ 0)
    (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i)) (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i))
    (hadj : Algebra.adjoin F (Set.range ξ) = ⊤) : IsGalois F L := by
  have := isSplittingField_kummer hζ hX hadj
  have := isSeparable_kummer hp hs hX hadj
  exact isGalois_iff.2 ⟨inferInstance, Normal.of_isSplittingField (∏ i, (X ^ n i - C (s i)))⟩

/-- **Theorem 11.59.8, part 1, the local degree** (Volume 9 of the handbook). Let `F` contain a primitive `n_i`-th root of unity for each `i`, let `p ∤ n_i`, and let `L` be generated over `F` by elements `X_i` with `X_i ^ n_i = s_i ∈ F^×`. Then `[L : F]` divides `n_1 ⋯ n_r`. In the handbook `F = E_1^h`, `L = E^h`, and the radicands `s_i` lie in `E_2 ⊆ E_1^h`. The inclusion `E_2 ⊆ E_1^h` by the lemma of Hensel, the roots of unity in `E_1^h` and the equality `E^h = E_1^h(X_1, …, X_r)` are the hypotheses here. This is Kummer theory [Lan02, Chapter VI, Section 8]. -/
theorem finrank_dvd_prod {p : ℕ} [CharP F p] (hp : ∀ i, ¬ p ∣ n i) (hs : ∀ i, s i ≠ 0)
    (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i)) (hX : ∀ i, ξ i ^ n i = algebraMap F L (s i))
    (hadj : Algebra.adjoin F (Set.range ξ) = ⊤) : Module.finrank F L ∣ ∏ i, n i := by
  have := isSplittingField_kummer hζ hX hadj
  have : FiniteDimensional F L := IsSplittingField.finiteDimensional L (∏ i, (X ^ n i - C (s i)))
  have := isGalois_kummer hp hs hζ hX hadj
  rw [← IsGalois.card_aut_eq_finrank]
  exact card_aut_dvd_prod hζ hX (ne_zero_of_pow_eq hs hX) hadj

end Kummer

/-! ### The step `f ∉ E^p` (Theorem 11.59.8, part 2) -/

section Separable

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Theorem 11.59.8, part 2, `f ∉ E^p`** (Volume 9 of the handbook). Let `E/E_1` be separable, and let `f ∈ E_1` not be a `p`-th power in `E_1`. Then `f` is not a `p`-th power in `E`: an element of `E` whose `p`-th power lies in `E_1` is separable and purely inseparable over `E_1`, so it lies in `E_1`. -/
theorem not_pow_of_isSeparable {p : ℕ} [ExpChar F p] [Algebra.IsSeparable F L] {f : F}
    (hf : ∀ g : F, g ^ p ≠ f) (h : L) : h ^ p ≠ algebraMap F L f := by
  intro hh
  obtain ⟨g, rfl⟩ := T7KummerChart.mem_range_of_pow_eq hh
  exact hf g ((algebraMap F L).injective (by rw [map_pow, hh]))

end Separable

/-! ### The dictionary (11.59.1) and Theorem 11.59.9 -/

section Dictionary

variable {E : Type*} [Field E] {z : Fin 2 → E}

/-- **The dictionary (11.59.1)** (Volume 9 of the handbook). If `det(u, v) = 1`, then `n = det(n, v) u + det(u, n) v`, so `z^n = X^(det(n, v)) y^(det(u, n))` with `X = z^u` and `y = z^v`. -/
theorem zmon_dictionary (hz : ∀ i, z i ≠ 0) {u v : Fin 2 → ℤ} (huv : det2 u v = 1)
    (n : Fin 2 → ℤ) : zmon z n = zmon z u ^ det2 n v * zmon z v ^ det2 u n := by
  have h := det2_identity u v n
  rw [huv, one_smul] at h
  conv_lhs => rw [h]
  rw [zmon_add hz, zmon_zsmul, zmon_zsmul]

/-- **Theorem 11.59.9, the sign of `v`.** Replacing `v` by `-v` replaces each `det(s, v)` by its negative, so condition (D) still holds. -/
theorem det2_neg_right (s v : Fin 2 → ℤ) : det2 s (-v) = -det2 s v := by
  simp only [det2, Pi.neg_apply]
  ring

/-- **Theorem 11.59.9, part 3, a primitive dominant exponent** (Volume 9 of the handbook). If `s*` is primitive, there is `v` with `det(s*, v) = 1`, and `v` is primitive. So condition (D) holds with `d = 1`. -/
theorem exists_det2_eq_one_isCoprime {s : Fin 2 → ℤ} (hs : Int.gcd (s 0) (s 1) = 1) :
    ∃ v, det2 s v = 1 ∧ IsCoprime (v 0) (v 1) := by
  obtain ⟨v, hv⟩ := exists_det2_eq_one hs
  refine ⟨v, hv, -s 1, s 0, ?_⟩
  simp only [det2] at hv
  linear_combination hv

/-- **Theorem 11.59.9, part 3, the unique dominant exponent** (Volume 9 of the handbook). If the coefficients lie in `k^×`, then `ν(a_s z^s) = s_1 γ_2 + s_2 γ_3`. If `γ_2, γ_3` are linearly independent over `ℚ`, these values are distinct, so the least value is taken at exactly one `s*`. -/
theorem existsUnique_min_of_independent {γ₂ γ₃ : ℝ}
    (hγ : ∀ m n : ℤ, (m : ℝ) * γ₂ + n * γ₃ = 0 → m = 0 ∧ n = 0) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) :
    ∃! s, s ∈ S ∧ ∀ s' ∈ S, s' ≠ s →
      (s 0 : ℝ) * γ₂ + s 1 * γ₃ < s' 0 * γ₂ + s' 1 * γ₃ := by
  refine T7MonomialVariables.existsUnique_min_of_injOn S hS _ ?_
  intro a _ b _ hab
  have h := hγ (a 0 - b 0) (a 1 - b 1) (by push_cast; linarith)
  funext i
  fin_cases i
  · simpa [sub_eq_zero] using h.1
  · simpa [sub_eq_zero] using h.2

variable (hz : ∀ i, z i ≠ 0) {u v : Fin 2 → ℤ} (huv : det2 u v = 1)
include hz huv

/-- **Theorem 11.59.9, the monomials** (Volume 9 of the handbook). Under condition (D), `det(s, v) = (k_s + 1) d`, so `z^s = X^((k_s + 1) d) y^(β_s)` with `β_s = det(u, s)`. -/
theorem zmon_of_conditionD {s : Fin 2 → ℤ} {k d : ℤ} (hk : det2 s v = (k + 1) * d) :
    zmon z s = (zmon z u ^ d) ^ (k + 1) * zmon z v ^ det2 u s := by
  rw [zmon_dictionary hz huv, hk, ← zpow_mul, mul_comm d (k + 1)]

/-- **Theorem 11.59.9, (11.59.2)** (Volume 9 of the handbook). With `η = a_(s*) z^(s*) / Φ` and `d = det(s*, v)`, we have `X^d = η Φ / (a_(s*) y^(β*))`. -/
theorem pow_d_eq {sStar : Fin 2 → ℤ} {aStar Φ : E} (ha : aStar ≠ 0) (hΦ : Φ ≠ 0) :
    zmon z u ^ det2 sStar v =
      (aStar * zmon z sStar / Φ) * Φ / (aStar * zmon z v ^ det2 u sStar) := by
  have hy : zmon z v ^ det2 u sStar ≠ 0 := zpow_ne_zero _ (by
    simp only [zmon]
    exact mul_ne_zero (zpow_ne_zero _ (hz 0)) (zpow_ne_zero _ (hz 1)))
  rw [zmon_dictionary hz huv sStar]
  field_simp

omit hz huv in
/-- **Theorem 11.59.9, `k_(s*) = 0`.** If `d = (k + 1) d` and `d ≠ 0`, then `k = 0`. -/
theorem eq_zero_of_conditionD_self {k d : ℤ} (hd : d ≠ 0) (h : d = (k + 1) * d) : k = 0 := by
  have h1 : k * d = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 hd

/-- **Theorem 11.59.9, `κ_s η^(k_s + 1) = a_s z^s / Φ`** (Volume 9 of the handbook). Let `η = a_(s*) z^(s*) / Φ`, `d = det(s*, v)`, `det(s, v) = (k_s + 1) d`, `β_s = det(u, s)`, `β* = β_(s*)`, and `κ_s = (a_s / a_(s*)) (Φ / a_(s*))^(k_s) y^(β_s - (k_s + 1) β*)`. Then `κ_s η^(k_s + 1) = a_s z^s / Φ`. -/
theorem kappa_mul_eta_pow {sStar s : Fin 2 → ℤ} {aStar a Φ : E} (ha : aStar ≠ 0) (hΦ : Φ ≠ 0)
    {k : ℤ} (hk : det2 s v = (k + 1) * det2 sStar v) :
    (a / aStar) * (Φ / aStar) ^ k * zmon z v ^ (det2 u s - (k + 1) * det2 u sStar) *
        (aStar * zmon z sStar / Φ) ^ (k + 1) = a * zmon z s / Φ := by
  have hX : zmon z u ≠ 0 := by
    simp only [zmon]
    exact mul_ne_zero (zpow_ne_zero _ (hz 0)) (zpow_ne_zero _ (hz 1))
  have hy : zmon z v ≠ 0 := by
    simp only [zmon]
    exact mul_ne_zero (zpow_ne_zero _ (hz 0)) (zpow_ne_zero _ (hz 1))
  rw [zmon_of_conditionD hz huv hk, zmon_dictionary hz huv sStar, zpow_sub₀ hy,
    mul_comm (k + 1) (det2 u sStar), zpow_mul, div_zpow, div_zpow, mul_zpow, mul_zpow,
    zpow_add_one₀ ha, zpow_add_one₀ hΦ]
  have h1 : zmon z v ^ det2 u sStar ≠ 0 := zpow_ne_zero _ hy
  have h2 : zmon z u ^ det2 sStar v ≠ 0 := zpow_ne_zero _ hX
  have h3 : (zmon z v ^ det2 u sStar) ^ (k + 1) ≠ 0 := zpow_ne_zero _ h1
  have h4 : aStar ^ k ≠ 0 := zpow_ne_zero _ ha
  have h5 : Φ ^ k ≠ 0 := zpow_ne_zero _ hΦ
  field_simp

omit hz huv in
/-- **Theorem 11.59.9, `κ_(s*) = 1`.** -/
theorem kappa_self {sStar : Fin 2 → ℤ} {aStar Φ : E} (ha : aStar ≠ 0) :
    (aStar / aStar) * (Φ / aStar) ^ (0 : ℤ) *
      zmon z v ^ (det2 u sStar - ((0 : ℤ) + 1) * det2 u sStar) = 1 := by
  simp [div_self ha]

/-- **Theorem 11.59.9, `∑_s κ_s η^(k_s + 1) = 1`** (Volume 9 of the handbook). If `Φ = ∑_(s ∈ S) a_s z^s` and each `s ∈ S` has `det(s, v) = (k_s + 1) d`, then the sum of the terms `κ_s η^(k_s + 1)` is `1`. -/
theorem sum_kappa_mul_eta_pow (S : Finset (Fin 2 → ℤ)) (a : (Fin 2 → ℤ) → E) (k : (Fin 2 → ℤ) → ℤ)
    {sStar : Fin 2 → ℤ} (ha : a sStar ≠ 0) (hΦ : ∑ s ∈ S, a s * zmon z s ≠ 0)
    (hk : ∀ s ∈ S, det2 s v = (k s + 1) * det2 sStar v) :
    ∑ s ∈ S, (a s / a sStar) * ((∑ s ∈ S, a s * zmon z s) / a sStar) ^ k s *
        zmon z v ^ (det2 u s - (k s + 1) * det2 u sStar) *
        (a sStar * zmon z sStar / ∑ s ∈ S, a s * zmon z s) ^ (k s + 1) = 1 := by
  rw [Finset.sum_congr rfl fun s hs => kappa_mul_eta_pow hz huv ha hΦ (hk s hs), ← Finset.sum_div,
    div_self hΦ]

omit hz huv in
/-- **Theorem 11.59.9, `P(η) = 0`** (Volume 9 of the handbook). If `η + ∑_(s ≠ s*) κ_s η^(k_s + 1) = 1`, then `P(η) = η^N (η + ∑_(s ≠ s*) κ_s η^(k_s + 1) - 1) = 0`. The first identity is `sum_kappa_mul_eta_pow` with the term `κ_(s*) η = η` split off. -/
theorem hensel_polynomial_eval (S : Finset (Fin 2 → ℤ)) {sStar : Fin 2 → ℤ} (hs : sStar ∈ S)
    (η : E) (c : (Fin 2 → ℤ) → E) (hc : c sStar = η) (hsum : ∑ s ∈ S, c s = 1) (N : ℕ) :
    η ^ N * (η + ∑ s ∈ S.erase sStar, c s - 1) = 0 := by
  rw [← hc, Finset.add_sum_erase S c hs, hsum, sub_self, mul_zero]

end Dictionary

/-- **Theorem 11.59.9, the residue polynomial** (Volume 9 of the handbook). `1` is a simple root of `Y^N (Y - 1)`: it is a root, and the derivative at `1` is `1`. -/
theorem residue_polynomial_simple_root {k : Type*} [Field k] (N : ℕ) :
    (X ^ N * (X - 1) : k[X]).eval 1 = 0 ∧ (derivative (X ^ N * (X - 1) : k[X])).eval 1 = 1 := by
  constructor
  · simp
  · simp [derivative_mul]

/-! ### The element `b_4` (Corollary 11.59.10) -/

section Phi4

/-- **Corollary 11.59.10, the three regimes** (Volume 9 of the handbook). The values of the terms of `Φ_4` are `3 γ_2`, `3 γ_3` and `γ_2 + γ_3`. The value `3 γ_2` is the least if `γ_3 > 2 γ_2`, `3 γ_3` is the least if `γ_2 > 2 γ_3`, and `γ_2 + γ_3` is the least in the middle regime. The values are positive, as in the handbook. -/
theorem phi4_regimes {γ₂ γ₃ : ℝ} (h₂ : 0 < γ₂) (h₃ : 0 < γ₃) :
    (2 * γ₂ < γ₃ → 3 * γ₂ < γ₂ + γ₃ ∧ 3 * γ₂ < 3 * γ₃) ∧
    (2 * γ₃ < γ₂ → 3 * γ₃ < γ₂ + γ₃ ∧ 3 * γ₃ < 3 * γ₂) ∧
    (γ₃ < 2 * γ₂ → γ₂ < 2 * γ₃ → γ₂ + γ₃ < 3 * γ₂ ∧ γ₂ + γ₃ < 3 * γ₃) := by
  refine ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩,
    fun h h' => ⟨by linarith, by linarith⟩⟩

/-- **Corollary 11.59.10, part 1, condition (D).** For `v = (-2, 1)`: `det((3, 0), v) = 3`, `det((0, 3), v) = 6`, `det((1, 1), v) = 3`. So `d = 3`. -/
theorem phi4_conditionD_part1 :
    det2 ![3, 0] ![-2, 1] = 3 ∧ det2 ![0, 3] ![-2, 1] = 6 ∧ det2 ![1, 1] ![-2, 1] = 3 := by
  simp [det2]

/-- **Corollary 11.59.10, part 2, condition (D).** `det((1, 1), (0, 1)) = 1`, so `d = 1`. -/
theorem phi4_conditionD_part2 : det2 ![1, 1] ![0, 1] = 1 := by
  simp [det2]

/-- **Corollary 11.59.10, part 3, condition (D).** For `v = (1, -2)`: `det((0, 3), v) = -3`, `det((3, 0), v) = -6`, `det((1, 1), v) = -3`. -/
theorem phi4_conditionD_part3 :
    det2 ![0, 3] ![1, -2] = -3 ∧ det2 ![3, 0] ![1, -2] = -6 ∧ det2 ![1, 1] ![1, -2] = -3 := by
  simp [det2]

variable {E : Type*} [Field E] {x₂ x₃ : E}

/-- **Corollary 11.59.10, part 1, `P(η) = 0`** (Volume 9 of the handbook). With `Φ_4 = x_2^3 + x_3^3 + x_2 x_3`, `y = x_3 / x_2^2` and `η = x_2^3 / Φ_4`, we have `Φ_4 y^3 η^2 + (1 + y) η - 1 = 0` and `x_2^3 = η Φ_4`. -/
theorem corollary_part1_eval (h2 : x₂ ≠ 0) (hΦ : x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃ ≠ 0) :
    (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) * (x₃ / x₂ ^ 2) ^ 3 * (x₂ ^ 3 / (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃)) ^ 2 +
        (1 + x₃ / x₂ ^ 2) * (x₂ ^ 3 / (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃)) - 1 = 0 ∧
      x₂ ^ 3 = (x₂ ^ 3 / (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃)) * (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) := by
  constructor
  · field_simp
    ring
  · field_simp

/-- **Exercise 1, the root** (Volume 9 of the handbook). `x_2` is a root of `y^3 X^6 + (1 + y) X^3 - Φ_4` with `y = x_3 / x_2^2`. -/
theorem exercise1_root (h2 : x₂ ≠ 0) :
    (x₃ / x₂ ^ 2) ^ 3 * x₂ ^ 6 + (1 + x₃ / x₂ ^ 2) * x₂ ^ 3 - (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) = 0 := by
  field_simp
  ring

/-- **Exercise 1, the discriminant.** The discriminant of `P = Φ_4 y^3 Y^2 + (1 + y) Y - 1` is `(1 + y)^2 + 4 y^3 Φ_4`. -/
theorem exercise1_discrim (Φ y : E) : discrim (Φ * y ^ 3) (1 + y) (-1) = (1 + y) ^ 2 + 4 * y ^ 3 * Φ := by
  simp only [discrim]
  ring

/-- **Corollary 11.59.10, part 2, `P(η) = 0`** (Volume 9 of the handbook). With `y = x_3` and `η = x_2 x_3 / Φ_4`, we have `Φ_4^2 y^(-3) η^3 + η + Φ_4^(-1) y^3 - 1 = 0`. This is also the first claim of Exercise 2. -/
theorem corollary_part2_eval (h3 : x₃ ≠ 0) (hΦ : x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃ ≠ 0) :
    (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) ^ 2 / x₃ ^ 3 * (x₂ * x₃ / (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃)) ^ 3 +
        x₂ * x₃ / (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) + x₃ ^ 3 / (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) - 1 = 0 := by
  field_simp
  ring

/-- **Exercise 2, `x_2 = η Φ_4 / y`.** -/
theorem exercise2_x2 (h3 : x₃ ≠ 0) (hΦ : x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃ ≠ 0) :
    x₂ = x₂ * x₃ / (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) * (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) / x₃ := by
  field_simp

/-- **Exercise 2, the root.** `x_2` is a root of `X^3 + x_3 X + x_3^3 - Φ_4`. -/
theorem exercise2_root : x₂ ^ 3 + x₃ * x₂ + x₃ ^ 3 - (x₂ ^ 3 + x₃ ^ 3 + x₂ * x₃) = 0 := by
  ring

end Phi4

/-! ### Where condition (D) fails (Example 11.59.11) -/

section Failure

/-- **Example 11.59.11, part 1** (Volume 9 of the handbook). For `s* = (3, 0)` and the support `{(3, 0), (0, 1), (1, 1)}`, if `d = det(s*, v)` divides `det((0, 1), v)` and `det((1, 1), v)`, then `d = 0`. So condition (D) fails for each `p`. -/
theorem example_part1_not_conditionD (v : Fin 2 → ℤ) (h1 : det2 ![3, 0] v ∣ det2 ![0, 1] v)
    (h2 : det2 ![3, 0] v ∣ det2 ![1, 1] v) : det2 ![3, 0] v = 0 := by
  have e0 : det2 ![3, 0] v = 3 * v 1 := by simp [det2]
  have e1 : det2 ![0, 1] v = -v 0 := by simp [det2]
  have e2 : det2 ![1, 1] v = v 1 - v 0 := by simp [det2]
  rw [e0, e1] at h1
  rw [e0, e2] at h2
  have h3 : 3 * v 1 ∣ v 1 := by
    have := dvd_sub h2 h1
    rwa [sub_neg_eq_add, sub_add_cancel] at this
  rw [e0]
  by_contra hne
  have hv : v 1 ≠ 0 := by
    intro h
    apply hne
    rw [h, mul_zero]
  obtain ⟨k, hk⟩ := h3
  have h4 : v 1 * (3 * k - 1) = 0 := by linear_combination -hk
  rcases mul_eq_zero.1 h4 with h | h
  · exact hv h
  · omega

/-- **Example 11.59.11, part 1, the regimes** (Volume 9 of the handbook). The values of the terms of `x_2^3 + x_3 + x_2 x_3` are `3 γ_2`, `γ_3` and `γ_2 + γ_3`. For `γ_2 > 0` the term `x_2 x_3` is never dominant. If `γ_3 < 3 γ_2`, then `x_3` is dominant, and if `γ_3 > 3 γ_2`, then `x_2^3` is dominant. -/
theorem example_part1_regimes {γ₂ γ₃ : ℝ} (h2 : 0 < γ₂) :
    γ₃ < γ₂ + γ₃ ∧ (γ₃ < 3 * γ₂ → γ₃ < γ₂ + γ₃ ∧ γ₃ < 3 * γ₂) ∧
      (3 * γ₂ < γ₃ → 3 * γ₂ < γ₃ ∧ 3 * γ₂ < γ₂ + γ₃) :=
  ⟨by linarith, fun h => ⟨by linarith, h⟩, fun h => ⟨h, by linarith⟩⟩

/-- **Example 11.59.11, part 2, and the limit of the method** (Volume 9 of the handbook). If the dominant exponent lies in `p ℤ^2`, then `p` divides `det(s*, v)` for each `v`, so condition (D) fails. For `s* = (0, p)` this is `det((0, p), v) = -p v_1`. -/
theorem dvd_det2_of_mem_pZ2 (p : ℤ) (s v : Fin 2 → ℤ) : p ∣ det2 (p • s) v := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  exact ⟨s 0 * v 1 - s 1 * v 0, by ring⟩

end Failure

end T7HenselianDescent

end Singularity
