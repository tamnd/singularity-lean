/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Singularity.Valuation.MonomialValuationConstruction
import Singularity.Valuation.T1TieObstruction

/-!
# The Hahn representative

This file is part of the Lean proof of Target T1 (milestone S10). It is Level 4 of the plan: the Hahn embedding of A9.5 with the local finiteness of A9.7 of the transcript. It constructs the hypothesis `Singularity.HahnRepresentative` of `Singularity/Valuation/T1TieObstruction.lean` from a Hahn embedding of the base field `K` and from a condition on the approximation type of `θ`.

The setting is as in `Singularity/Valuation/T1TieObstruction.lean`. The field `K` has a valuation `v`, monomials `x : AddChar Γ K` and coefficients `φ : k →+* K`. The Hahn field is `k((Γ'))`, the field `HahnSeries Γ' k` of Mathlib. An isomorphism `ε : Γ ≃+ Γ'` sends the exponents of the monomials to the exponents of the Hahn series. It reverses the order of the values (`Singularity.IsValueOrder`), because a Hahn series of larger order has a smaller value. In Target T1, `Γ = ℤ ^ m`, and `Γ'` is `ℤ ^ m` with the order of the weights of the monomial valuation.

## Main definitions

* `Singularity.hahnValuation`: the valuation of `k((Γ'))` with values in `Γ₀`, the value of the monomial of the order.
* `Singularity.HahnEmbedding v w φ x ε D`: a ring homomorphism from a `K`-subalgebra `D` of `L` to `k((Γ'))` that keeps the monomials and the values, with local finiteness on `K`.
* `Singularity.HahnLocallyFinite f`: for each `C ∈ Γ'`, the Hahn series `f` has only finitely many exponents at most `C`.
* `Singularity.rationalHahn e he`: the embedding of the rational function field `k(X_i : i ∈ σ)` into `k((Γ'))` with `X_i ↦ t ^ (e i)`.
* `Singularity.IsTranscendentalApproximationType v w θ`: for each polynomial `P` over `K`, the value `v(P(a))` is constant for the elements `a ∈ K` close enough to `θ`.
* `Singularity.HahnBaseEmbedding v φ x ε`: a Hahn embedding of the base field `K`.

## Main results

* `Singularity.HahnEmbedding.toHahnRepresentative`: a Hahn embedding of `D` gives a Hahn representative of `D`. The support of a `p`-th power is in `p Γ'` because the Frobenius of `k((Γ'))` multiplies the exponents by `p` (`Singularity.hahn_exists_nsmul_eq_of_coeff_pow_ne_zero`).
* `Singularity.addVal_rationalHahn`: the embedding `rationalHahn` keeps the monomial valuation of `Singularity/Valuation/MonomialValuationConstruction.lean`. This is the Hahn embedding of the rational function field with the monomial valuation in A9.5.
* `Singularity.hahnLocallyFinite_rationalHahn`: if `Γ'` is archimedean, the images of `rationalHahn` are locally finite. This is A9.7 for the rational function field. The proof shows that the locally finite Hahn series form a subfield of `k((Γ'))` (`Singularity.HahnLocallyFinite.inv`).
* `Singularity.HahnBaseEmbedding.extend`: let `L` be immediate over `K`, let `θ ∈ L` be outside `K`, and let the approximation type of `θ` be transcendental. Then a Hahn embedding of `K` extends to a Hahn embedding of `K[θ]`.
* `Singularity.exists_hahnRepresentative`: under the same hypotheses, some `K`-subalgebra `D` with `θ ∈ D` has a Hahn representative.
* `Singularity.tie_value_mem_pGroup_of_hahnBase`: the tie theorem `β_J ∈ p Γ` of `Singularity.tie_value_mem_pGroup_of_hahn`, with the Hahn embedding of `K` and the approximation type of `θ` in place of the Hahn representative.

## The extension to `K[θ]`

Let `d(a) = w(θ - a)` for `a ∈ K`. In an immediate extension, `θ` has no best approximation in `K` (`Singularity.ImmediateOver.exists_valuation_sub_lt_of_forall_ne`). Two elements `a, a' ∈ K` with `d(a), d(a') < r` have `v(a - a') < r`, so their images have the same coefficients at the exponents of value at least `r`. The limit of these coefficients is a Hahn series `ξ` (`Singularity.HahnBaseEmbedding.limitSeries`), and the value of `ξ - ψ(a)` is `d(a)` for each `a`. This is the pseudo-limit of the approximations of `θ` in the maximal field `k((Γ'))`.

The map `P ↦ P(ξ)` is the extension. For a polynomial `P` over `K`, the Taylor expansion of `P` at `a` gives `v(P(a)) = w(P(θ))` and `v(P(a)) = v(P(ξ))` for `a` close enough to `θ`, when `v(P(a))` is eventually constant (`Singularity.eventually_valuation_eval₂_eq`). This is the transfer of values of Kaplansky. The transcendental approximation type gives the constant value. So `w(P(θ)) = v(P(ξ))`, the kernel of `P ↦ P(θ)` is in the kernel of `P ↦ P(ξ)`, and the map factors through `K[θ]` and keeps the values.

## What is not proved

* The hypothesis `HahnBaseEmbedding` (H1) is not proved for the base field `K = B^h` of Target T1. It is a true theorem. The rational function field embeds into `k((Γ'))` with the monomial valuation and local finiteness (this file). The Hahn field is henselian, so the universal property of the henselization extends the embedding to `B^h`, with the values kept. The local finiteness of the algebraic elements is A9.7 in rank one. Mathlib does not have the henselization of a valued field, so this step is a hypothesis. `Singularity.HahnBaseEmbedding.ofLocallyFinite` reduces the local finiteness of H1 to the condition `Singularity.HahnLocallyFinite` on the images.
* The hypothesis `IsTranscendentalApproximationType` (H2) is not proved. It is a true theorem when `K` is algebraically maximal. The henselization of a function field with an Abhyankar valuation is defectless, so it is algebraically maximal. By the theorem of Kaplansky, an element of an immediate extension of an algebraically maximal field has a transcendental approximation type (Volume 9, Definition 3.58.2 and Lemma 3.58.5 of the handbook).
* The subalgebra is `D = K[θ]`, not the field `K(θ)`. This is sufficient for `Singularity.tie_value_mem_pGroup_of_hahn`, which uses only `θ ∈ D`. The extension to `K(θ)` would use that `P(ξ) ≠ 0` for each polynomial `P` with `P(θ) ≠ 0`, which follows from `Singularity.HahnBaseEmbedding.valuation_aeval_eq`.
* The order condition `IsValueOrder` and the condition that the values of the monomials go below each positive value are hypotheses. They hold for the monomial valuation of Target T1 with `Γ = ℤ ^ m` and rank one.
* The other hypotheses of `Singularity.tie_value_mem_pGroup_of_hahn` (the graded `p`-basis, the immediate extension, the approximants and the distance of `f(t)`) stay hypotheses.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 3, Definition 3.58.2 and Lemma 3.58.5, and Chapter 4, Section 4.4, Theorem 4.4.2.
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
-/

open Finset Polynomial

open scoped Pointwise

namespace Singularity

section Frobenius

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]

/-- If `s ⊆ t`, then `n • s ⊆ n • t`. -/
theorem nsmul_set_subset_nsmul {α : Type*} [AddMonoid α] {s t : Set α} (h : s ⊆ t) (n : ℕ) :
    n • s ⊆ n • t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Set.add_subset_add ih h

/-- The support of `f ^ n` is in `n • supp f`. -/
theorem hahn_support_pow_subset (f : HahnSeries Γ' k) (n : ℕ) :
    (f ^ n).support ⊆ n • f.support := by
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    by_contra h
    apply hg
    have hg0 : g ≠ 0 := fun h0 => h (by rw [h0]; exact Set.zero_mem_zero)
    simp [HahnSeries.coeff_one, hg0]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact HahnSeries.support_mul_subset.trans (Set.add_subset_add ih le_rfl)

/-- The set `n • supp f` is partially well-ordered. -/
theorem hahn_isPWO_nsmul_support (f : HahnSeries Γ' k) (n : ℕ) :
    (n • f.support).IsPWO := by
  induction n with
  | zero => exact Set.isPWO_singleton 0
  | succ n ih =>
    rw [succ_nsmul]
    exact ih.add f.isPWO_support

/-- **The support of a `p`-th power.** Let `k` have characteristic `p`. If the coefficient of `f ^ p` at `η` is not zero, then `η = p • γ` for some `γ` in the support of `f`. -/
theorem hahn_exists_nsmul_eq_of_coeff_pow_ne_zero {p : ℕ} [Fact p.Prime] [CharP k p]
    (f : HahnSeries Γ' k) {η : Γ'} (hη : (f ^ p).coeff η ≠ 0) :
    ∃ γ ∈ f.support, p • γ = η := by
  classical
  have : CharP (HahnSeries Γ' k) p := charP_of_injective_ringHom HahnSeries.C_injective p
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
  -- the exponents `a` of `f` with `a + b = η` for some `b ∈ (p - 1) • supp f`
  have hTfin : (Prod.fst '' Set.antidiagonal f.support ((p - 1) • f.support) η).Finite :=
    (Set.AddAntidiagonal.finite_of_isPWO f.isPWO_support (hahn_isPWO_nsmul_support f _) η).image _
  set T := hTfin.toFinset
  have hT : ∀ a, a ∈ T ↔ a ∈ f.support ∧ ∃ b ∈ (p - 1) • f.support, a + b = η := by
    intro a
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨a', b⟩, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨ha, b, hb, hab⟩
    · rintro ⟨ha, b, hb, hab⟩
      exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
  -- split `f` into its terms in `T` and the rest
  set fT : HahnSeries Γ' k := ∑ a ∈ T, HahnSeries.single a (f.coeff a)
  have hfT : ∀ g, fT.coeff g = if g ∈ T then f.coeff g else 0 := by
    intro g
    rw [HahnSeries.coeff_sum]
    simp_rw [HahnSeries.coeff_single]
    split_ifs with hgT
    · rw [Finset.sum_eq_single g (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd hgT h)]
      simp
    · refine Finset.sum_eq_zero fun b hb => ?_
      have hgb : g ≠ b := fun h => hgT (h ▸ hb)
      simp [hgb]
  have hg : ∀ g ∈ (f - fT).support, g ∈ f.support ∧ g ∉ T := by
    intro g hg
    have hg' : (f - fT).coeff g ≠ 0 := hg
    rw [HahnSeries.coeff_sub, hfT] at hg'
    by_cases hgT : g ∈ T
    · simp [hgT] at hg'
    · simp only [hgT, ite_false, sub_zero] at hg'
      exact ⟨hg', hgT⟩
  have hrest : ((f - fT) ^ p).coeff η = 0 := by
    by_contra hne
    have h1 := hahn_support_pow_subset (f - fT) p hne
    rw [hp1, succ_nsmul'] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    obtain ⟨haA, haT⟩ := hg a ha
    exact haT ((hT a).2 ⟨haA, b, nsmul_set_subset_nsmul (fun g hg' => (hg g hg').1) _ hb, hab⟩)
  have hsplit : f ^ p = fT ^ p + (f - fT) ^ p := by
    rw [← add_pow_char, add_sub_cancel]
  rw [hsplit, HahnSeries.coeff_add, hrest, add_zero, sum_pow_char] at hη
  simp_rw [HahnSeries.single_pow] at hη
  rw [HahnSeries.coeff_sum] at hη
  obtain ⟨a, haT, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hη
  refine ⟨a, ((hT a).1 haT).1, ?_⟩
  by_contra hpa
  exact ha (HahnSeries.coeff_single_of_ne (Ne.symm hpa))

omit [IsOrderedAddMonoid Γ'] in
/-- The coefficient of a nonzero Hahn series at its order is not `0`. -/
theorem hahn_coeff_order_ne_zero {f : HahnSeries Γ' k} (hf : f ≠ 0) : f.coeff f.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hf

end Frobenius

section Value

variable {K Γ Γ' Γ₀ k : Type*} [Field K] [AddCommGroup Γ] [AddCommGroup Γ'] [LinearOrder Γ']
  [IsOrderedAddMonoid Γ'] [LinearOrderedCommGroupWithZero Γ₀] [Field k]

/-- **The order of the exponents.** The isomorphism `ε : Γ ≃+ Γ'` reverses the order of the values of the monomials: `ε η ≤ ε η'` if and only if `v (x η') ≤ v (x η)`. So a larger exponent in `Γ'` is a monomial of smaller value, as for the additive valuation of a Hahn series. -/
def IsValueOrder (v : Valuation K Γ₀) (x : AddChar Γ K) (ε : Γ ≃+ Γ') : Prop :=
  ∀ η η' : Γ, ε η ≤ ε η' ↔ v (x η') ≤ v (x η)

open scoped Classical in
/-- **The value of a Hahn series.** The value of `0` is `0`, and the value of a nonzero Hahn series is the value of the monomial of its order. -/
noncomputable def hahnValue (v : Valuation K Γ₀) (x : AddChar Γ K) (ε : Γ ≃+ Γ')
    (f : HahnSeries Γ' k) : Γ₀ :=
  if f = 0 then 0 else v (x (ε.symm f.order))

variable {v : Valuation K Γ₀} {x : AddChar Γ K} {ε : Γ ≃+ Γ'}

omit [IsOrderedAddMonoid Γ'] in
/-- The value of `0` is `0`. -/
@[simp]
theorem hahnValue_zero : hahnValue v x ε (0 : HahnSeries Γ' k) = 0 := by
  simp [hahnValue]

omit [IsOrderedAddMonoid Γ'] in
/-- The value of a nonzero Hahn series is the value of the monomial of its order. -/
theorem hahnValue_of_ne {f : HahnSeries Γ' k} (hf : f ≠ 0) :
    hahnValue v x ε f = v (x (ε.symm f.order)) := by
  simp [hahnValue, hf]

omit [IsOrderedAddMonoid Γ'] in
/-- Only `0` has the value `0`. -/
theorem hahnValue_eq_zero_iff {f : HahnSeries Γ' k} : hahnValue v x ε f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, hahnValue_zero]⟩
  by_contra hf
  rw [hahnValue_of_ne hf, Valuation.zero_iff] at h
  exact addChar_ne_zero x _ h

omit [IsOrderedAddMonoid Γ'] in
/-- The value of the monomial `a t ^ (ε γ)` is the value of `x γ`. -/
theorem hahnValue_single (γ : Γ) {a : k} (ha : a ≠ 0) :
    hahnValue v x ε (HahnSeries.single (ε γ) a) = v (x γ) := by
  rw [hahnValue_of_ne (by simpa using ha), HahnSeries.order_single ha, AddEquiv.symm_apply_apply]

/-- The value of a product is the product of the values. -/
theorem hahnValue_mul (f g : HahnSeries Γ' k) :
    hahnValue v x ε (f * g) = hahnValue v x ε f * hahnValue v x ε g := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [hahnValue_of_ne (mul_ne_zero hf hg), hahnValue_of_ne hf, hahnValue_of_ne hg,
    HahnSeries.order_mul hf hg, map_add, AddChar.map_add_eq_mul, Valuation.map_mul]

omit [IsOrderedAddMonoid Γ'] in
/-- The value of a monomial decreases when its exponent in `Γ'` increases. -/
theorem IsValueOrder.antitone (hε : IsValueOrder v x ε) {g g' : Γ'} (h : g ≤ g') :
    v (x (ε.symm g')) ≤ v (x (ε.symm g)) :=
  (hε _ _).1 (by simpa using h)

omit [IsOrderedAddMonoid Γ'] in
/-- The ultrametric inequality for the value of Hahn series. -/
theorem IsValueOrder.hahnValue_add_le (hε : IsValueOrder v x ε) (f g : HahnSeries Γ' k) :
    hahnValue v x ε (f + g) ≤ max (hahnValue v x ε f) (hahnValue v x ε g) := by
  rcases eq_or_ne (f + g) 0 with hfg | hfg
  · rw [hfg, hahnValue_zero]
    exact zero_le
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [hahnValue_of_ne hfg, hahnValue_of_ne hf, hahnValue_of_ne hg]
  have hmin := HahnSeries.min_order_le_order_add hfg
  rcases le_total f.order g.order with h | h
  · rw [min_eq_left h] at hmin
    exact (hε.antitone hmin).trans (le_max_left _ _)
  · rw [min_eq_right h] at hmin
    exact (hε.antitone hmin).trans (le_max_right _ _)

/-- **The valuation of the Hahn field.** The value of a Hahn series is the value of the monomial of its order. -/
noncomputable def hahnValuation (hε : IsValueOrder v x ε) : Valuation (HahnSeries Γ' k) Γ₀ where
  toFun := hahnValue v x ε
  map_zero' := hahnValue_zero
  map_one' := by
    rw [hahnValue_of_ne one_ne_zero, HahnSeries.order_one, map_zero, AddChar.map_zero_eq_one,
      map_one]
  map_mul' := hahnValue_mul
  map_add_le_max' := hε.hahnValue_add_le

/-- The valuation of the Hahn field is the value `hahnValue`. -/
theorem hahnValuation_apply (hε : IsValueOrder v x ε) (f : HahnSeries Γ' k) :
    hahnValuation hε f = hahnValue v x ε f :=
  rfl

omit [IsOrderedAddMonoid Γ'] in
/-- **The terms of a Hahn series have value at most the value of the series.** If the value of `f` is less than the value of `x η`, then the coefficient of `f` at `ε η` is `0`. -/
theorem IsValueOrder.coeff_eq_zero_of_hahnValue_lt (hε : IsValueOrder v x ε)
    {f : HahnSeries Γ' k} {η : Γ} (h : hahnValue v x ε f < v (x η)) : f.coeff (ε η) = 0 := by
  by_contra hne
  have hf : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hne
  rw [hahnValue_of_ne hf] at h
  have hle := hε.antitone (HahnSeries.order_le_of_coeff_ne_zero hne)
  rw [AddEquiv.symm_apply_apply] at hle
  exact absurd hle (not_le.2 h)

omit [IsOrderedAddMonoid Γ'] in
/-- A nonzero Hahn series has the value of its leading term. -/
theorem coeff_order_ne_zero_and_hahnValue_eq {f : HahnSeries Γ' k} (hf : f ≠ 0) :
    f.coeff (ε (ε.symm f.order)) ≠ 0 ∧ hahnValue v x ε f = v (x (ε.symm f.order)) := by
  refine ⟨?_, hahnValue_of_ne hf⟩
  rw [AddEquiv.apply_symm_apply, ← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hf

end Value

section Embedding

variable {k K L Γ Γ' Γ₀ : Type*} [Field k] [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
  [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A Hahn embedding.** A ring homomorphism from the `K`-subalgebra `D` of `L` to the Hahn field `k((Γ'))` that sends the monomial `φ a * x γ` of `K` to `a t ^ (ε γ)` and that is compatible with the values: the value `w y` is the value of the leading term of the image of `y`. The elements of `K` are locally finite: for each `r > 0`, the image of `b ∈ K` has only finitely many terms of value at least `r`. This is the Hahn embedding of A9.5 with the local finiteness of A9.7. -/
structure HahnEmbedding (v : Valuation K Γ₀) (w : Valuation L Γ₀) (φ : k →+* K)
    (x : AddChar Γ K) (ε : Γ ≃+ Γ') (D : Subalgebra K L) where
  /-- The embedding of `D` into the Hahn field. -/
  toRingHom : D →+* HahnSeries Γ' k
  /-- A monomial of `K` goes to a monomial of the Hahn field. -/
  map_monomial : ∀ (a : k) (γ : Γ),
    toRingHom (algebraMap K D (φ a * x γ)) = HahnSeries.single (ε γ) a
  /-- The value of `y` is the value of the leading term of its image. -/
  valuation_eq : ∀ y : D, w y = hahnValue v x ε (toRingHom y)
  /-- Local finiteness of the elements of `K` (A9.7). -/
  finite_coeff : ∀ (b : K) (r : Γ₀), 0 < r →
    {η : Γ | (toRingHom (algebraMap K D b)).coeff (ε η) ≠ 0 ∧ r ≤ v (x η)}.Finite

namespace HahnEmbedding

variable {v : Valuation K Γ₀} {w : Valuation L Γ₀} {φ : k →+* K} {x : AddChar Γ K}
  {ε : Γ ≃+ Γ'} {D : Subalgebra K L} (E : HahnEmbedding v w φ x ε D)

open scoped Classical in
/-- The Hahn coefficients of an element of `L`: the coefficients of its image for the elements of `D`, and `0` outside `D`. -/
noncomputable def coeff (y : L) (η : Γ) : k :=
  if h : y ∈ D then (E.toRingHom ⟨y, h⟩).coeff (ε η) else 0

/-- The coefficients of an element of `D` are the coefficients of its image. -/
theorem coeff_of_eq {y : L} (z : D) (h : (z : L) = y) (η : Γ) :
    E.coeff y η = (E.toRingHom z).coeff (ε η) := by
  subst h
  simp [coeff]

/-- **A Hahn embedding gives a Hahn representative.** The coefficient of `x η` in `y` is the coefficient of the image of `y` at `ε η`. -/
noncomputable def toHahnRepresentative (p : ℕ) [Fact p.Prime] [CharP k p]
    (hε : IsValueOrder v x ε) : HahnRepresentative v w φ x p D where
  coeff := E.coeff
  coeff_one_zero := by
    rw [E.coeff_of_eq (y := 1) 1 rfl, map_one, map_zero, HahnSeries.coeff_one]
    simp
  coeff_one_of_ne η hη := by
    rw [E.coeff_of_eq (y := 1) 1 rfl, map_one, HahnSeries.coeff_one]
    simp [hη]
  coeff_add y hy z hz η := by
    rw [E.coeff_of_eq (y := y + z) (⟨y, hy⟩ + ⟨z, hz⟩) rfl, map_add, HahnSeries.coeff_add,
      E.coeff_of_eq (y := y) ⟨y, hy⟩ rfl, E.coeff_of_eq (y := z) ⟨z, hz⟩ rfl]
  coeff_monomial_mul a γ y hy η := by
    rw [E.coeff_of_eq (y := algebraMap K L (φ a * x γ) * y)
      (algebraMap K D (φ a * x γ) * ⟨y, hy⟩) rfl, map_mul, E.map_monomial,
      E.coeff_of_eq (y := y) ⟨y, hy⟩ rfl, show ε η = ε (η - γ) + ε γ by rw [← map_add, sub_add_cancel],
      HahnSeries.coeff_single_mul_add]
  coeff_pow y hy η hne := by
    rw [E.coeff_of_eq (y := y ^ p) (⟨y, hy⟩ ^ p) rfl, map_pow] at hne
    obtain ⟨γ, -, hγ⟩ := hahn_exists_nsmul_eq_of_coeff_pow_ne_zero _ hne
    exact ⟨ε.symm γ, by rw [← map_nsmul, hγ, AddEquiv.symm_apply_apply]⟩
  valuation_le y hy η hne := by
    rw [E.coeff_of_eq (y := y) ⟨y, hy⟩ rfl] at hne
    rw [show w y = _ from E.valuation_eq ⟨y, hy⟩]
    exact not_lt.1 fun h => hne (hε.coeff_eq_zero_of_hahnValue_lt h)
  exists_valuation_eq y hy hy0 := by
    have hw : w y = _ := E.valuation_eq ⟨y, hy⟩
    have hf : E.toRingHom ⟨y, hy⟩ ≠ 0 := by
      intro h
      rw [h, hahnValue_zero, Valuation.zero_iff] at hw
      exact hy0 hw
    obtain ⟨h1, h2⟩ := coeff_order_ne_zero_and_hahnValue_eq (v := v) (x := x) (ε := ε) hf
    refine ⟨ε.symm (E.toRingHom ⟨y, hy⟩).order, ?_, hw.trans h2⟩
    rw [E.coeff_of_eq (y := y) ⟨y, hy⟩ rfl]
    exact h1
  finite_coeff b r hr := by
    refine (E.finite_coeff b r hr).subset fun η hη => ⟨?_, hη.2⟩
    rw [← E.coeff_of_eq (y := algebraMap K L b) (algebraMap K D b) rfl]
    exact hη.1

/-- The coefficients of the Hahn representative are the coefficients of the image. -/
theorem toHahnRepresentative_coeff (p : ℕ) [Fact p.Prime] [CharP k p]
    (hε : IsValueOrder v x ε) {y : L} (hy : y ∈ D) (η : Γ) :
    (E.toHahnRepresentative p hε).coeff y η = (E.toRingHom ⟨y, hy⟩).coeff (ε η) :=
  E.coeff_of_eq (y := y) ⟨y, hy⟩ rfl η

end HahnEmbedding

end Embedding

section LocallyFinite

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]

/-- A set `s ⊆ Γ'` is locally finite if `s ∩ (-∞, C]` is finite for each `C`. -/
def SetLocallyFinite (s : Set Γ') : Prop :=
  ∀ C : Γ', (s ∩ Set.Iic C).Finite

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- A subset of a locally finite set is locally finite. -/
theorem SetLocallyFinite.mono {s t : Set Γ'} (ht : SetLocallyFinite t) (h : s ⊆ t) :
    SetLocallyFinite s :=
  fun C => (ht C).subset (Set.inter_subset_inter_left _ h)

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- The union of two locally finite sets is locally finite. -/
theorem SetLocallyFinite.union {s t : Set Γ'} (hs : SetLocallyFinite s)
    (ht : SetLocallyFinite t) : SetLocallyFinite (s ∪ t) := fun C => by
  rw [Set.union_inter_distrib_right]
  exact (hs C).union (ht C)

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- A finite set is locally finite. -/
theorem setLocallyFinite_of_finite {s : Set Γ'} (hs : s.Finite) : SetLocallyFinite s :=
  fun _ => hs.subset Set.inter_subset_left

/-- The sum of two locally finite sets with lower bounds is locally finite. -/
theorem SetLocallyFinite.add {s t : Set Γ'} (hs : SetLocallyFinite s) (ht : SetLocallyFinite t)
    {a b : Γ'} (ha : ∀ y ∈ s, a ≤ y) (hb : ∀ z ∈ t, b ≤ z) : SetLocallyFinite (s + t) := by
  intro C
  refine (Set.Finite.image2 (· + ·) (hs (C - b)) (ht (C - a))).subset ?_
  rintro _ ⟨⟨y, hy, z, hz, rfl⟩, hC⟩
  rw [Set.mem_Iic] at hC
  refine ⟨y, ⟨hy, ?_⟩, z, ⟨hz, ?_⟩, rfl⟩
  · rw [Set.mem_Iic, le_sub_iff_add_le]
    exact (add_le_add le_rfl (hb z hz)).trans hC
  · rw [Set.mem_Iic, le_sub_iff_add_le, add_comm]
    exact (add_le_add (ha y hy) le_rfl).trans hC

/-- **Sums of positive elements.** Let `Γ'` be archimedean, and let `s` be a locally finite set of positive elements. Then the set of the finite sums of elements of `s` is locally finite. -/
theorem SetLocallyFinite.iUnion_nsmul [Archimedean Γ'] {s : Set Γ'} (hs : SetLocallyFinite s)
    (hpos : ∀ a ∈ s, 0 < a) : SetLocallyFinite (⋃ n : ℕ, n • s) := by
  intro C
  have hnn : ∀ n : ℕ, ∀ y ∈ n • s, 0 ≤ y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_nsmul, Set.mem_zero] at hy
      exact hy.ge
    | succ n ih =>
      rintro _ hy
      rw [succ_nsmul] at hy
      obtain ⟨y, hy, z, hz, rfl⟩ := hy
      exact add_nonneg (ih y hy) (hpos z hz).le
  -- a sum at most `C` has its terms at most `C`
  have hsub : ∀ n : ℕ, n • s ∩ Set.Iic C ⊆ n • (s ∩ Set.Iic C) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_nsmul] at hy ⊢
      exact hy.1
    | succ n ih =>
      rintro _ ⟨hy, hC⟩
      rw [succ_nsmul] at hy ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := hy
      rw [Set.mem_Iic] at hC
      exact ⟨y, ih ⟨hy, (le_add_of_nonneg_right (hpos z hz).le).trans hC⟩, z,
        ⟨hz, (le_add_of_nonneg_left (hnn n y hy)).trans hC⟩, rfl⟩
  have hfin : ∀ n : ℕ, (n • (s ∩ Set.Iic C)).Finite := by
    intro n
    induction n with
    | zero =>
      rw [zero_nsmul]
      exact Set.finite_zero
    | succ n ih =>
      rw [succ_nsmul]
      exact ih.add (hs C)
  rcases (s ∩ Set.Iic C).eq_empty_or_nonempty with he | hne
  · refine (hfin 0).subset ?_
    rintro y ⟨hy, hC⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    have h1 := hsub n ⟨hn, hC⟩
    cases n with
    | zero => exact h1
    | succ n =>
      rw [he, succ_nsmul, Set.add_empty] at h1
      exact h1.elim
  -- a lower bound `m > 0` of the terms
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id (hs C) hne
  have hm0 : 0 < m := hpos m hm.1
  have hlow : ∀ n : ℕ, ∀ y ∈ n • (s ∩ Set.Iic C), n • m ≤ y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_nsmul, Set.mem_zero] at hy
      rw [hy, zero_nsmul]
    | succ n ih =>
      rintro _ hy
      rw [succ_nsmul] at hy
      obtain ⟨y, hy, z, hz, rfl⟩ := hy
      rw [succ_nsmul]
      exact add_le_add (ih y hy) (hmin z hz)
  obtain ⟨N, hN⟩ := Archimedean.arch C hm0
  refine ((Set.finite_le_nat N).biUnion fun n _ => hfin n).subset ?_
  rintro y ⟨hy, hC⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  have h1 := hsub n ⟨hn, hC⟩
  refine Set.mem_iUnion₂.2 ⟨n, ?_, h1⟩
  by_contra hnN
  have hNn : N + 1 ≤ n := Nat.lt_iff_add_one_le.1 (not_le.1 hnN)
  have h2 : C < (N + 1) • m := by
    rw [succ_nsmul]
    exact lt_of_le_of_lt hN (lt_add_of_pos_right _ hm0)
  exact absurd (h2.trans_le ((nsmul_le_nsmul_left hm0.le hNn).trans (hlow n y h1)))
    (not_lt.2 hC)

/-- **Local finiteness** (A9.7). A Hahn series is locally finite if for each `C` it has only finitely many exponents at most `C`. -/
def HahnLocallyFinite (f : HahnSeries Γ' k) : Prop :=
  SetLocallyFinite f.support

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- A Hahn series with finite support is locally finite. -/
theorem hahnLocallyFinite_of_finite {f : HahnSeries Γ' k} (hf : f.support.Finite) :
    HahnLocallyFinite f :=
  setLocallyFinite_of_finite hf

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- A monomial is locally finite. -/
theorem hahnLocallyFinite_single (a : Γ') (r : k) : HahnLocallyFinite (HahnSeries.single a r) :=
  hahnLocallyFinite_of_finite ((Set.finite_singleton a).subset HahnSeries.support_single_subset)

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- The sum of two locally finite Hahn series is locally finite. -/
theorem HahnLocallyFinite.add {f g : HahnSeries Γ' k} (hf : HahnLocallyFinite f)
    (hg : HahnLocallyFinite g) : HahnLocallyFinite (f + g) :=
  (SetLocallyFinite.union hf hg).mono (HahnSeries.support_add_subset f g)

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- The negative of a locally finite Hahn series is locally finite. -/
theorem HahnLocallyFinite.neg {f : HahnSeries Γ' k} (hf : HahnLocallyFinite f) :
    HahnLocallyFinite (-f) := by
  unfold HahnLocallyFinite
  rw [HahnSeries.support_neg]
  exact hf

omit [AddCommGroup Γ'] [IsOrderedAddMonoid Γ'] in
/-- The difference of two locally finite Hahn series is locally finite. -/
theorem HahnLocallyFinite.sub {f g : HahnSeries Γ' k} (hf : HahnLocallyFinite f)
    (hg : HahnLocallyFinite g) : HahnLocallyFinite (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- The product of two locally finite Hahn series is locally finite. -/
theorem HahnLocallyFinite.mul {f g : HahnSeries Γ' k} (hf : HahnLocallyFinite f)
    (hg : HahnLocallyFinite g) : HahnLocallyFinite (f * g) :=
  (SetLocallyFinite.add hf hg (a := f.order) (b := g.order)
    (fun _ hy => HahnSeries.order_le_of_coeff_ne_zero hy)
    (fun _ hz => HahnSeries.order_le_of_coeff_ne_zero hz)).mono HahnSeries.support_mul_subset

/-- **The inverse of a locally finite Hahn series.** Let `Γ'` be archimedean. Write `f = c t ^ o (1 - q)` with `q` of positive order. Then `f⁻¹ = c⁻¹ t ^ (-o) ∑ q ^ n`, and the exponents of `∑ q ^ n` are finite sums of exponents of `q`. -/
theorem HahnLocallyFinite.inv [Archimedean Γ'] {f : HahnSeries Γ' k} (hf : HahnLocallyFinite f) :
    HahnLocallyFinite f⁻¹ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [inv_zero]
    exact hahnLocallyFinite_of_finite (by simp)
  have hlc : f.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hf0
  obtain ⟨s, hs⟩ : ∃ s : HahnSeries Γ' k, s = HahnSeries.single (-f.order) f.leadingCoeff⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : HahnSeries Γ' k, q = 1 - s * f := ⟨_, rfl⟩
  -- the coefficients of `s * f`
  have hsf : ∀ g, (s * f).coeff g = f.leadingCoeff⁻¹ * f.coeff (g + f.order) := fun g => by
    have := HahnSeries.coeff_single_mul_add (r := f.leadingCoeff⁻¹) (x := f) (a := g + f.order)
      (b := -f.order)
    rwa [add_neg_cancel_right, ← hs] at this
  -- the exponents of `q` are positive
  have hqpos : ∀ g ∈ q.support, 0 < g := by
    intro g hg
    have hg' : q.coeff g ≠ 0 := hg
    by_contra hle
    rw [not_lt] at hle
    rcases hle.lt_or_eq with hlt | rfl
    · apply hg'
      rw [hq, HahnSeries.coeff_sub, HahnSeries.coeff_one, hsf,
        HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hlt)]
      simp [hlt.ne]
    · apply hg'
      rw [hq, HahnSeries.coeff_sub, HahnSeries.coeff_one, hsf, zero_add,
        ← HahnSeries.leadingCoeff_eq, inv_mul_cancel₀ hlc]
      simp
  have hqtop : 0 < q.orderTop := by
    rcases eq_or_ne q 0 with h | h
    · rw [h, HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top 0
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact hqpos _ (hahn_coeff_order_ne_zero h)
  have hinv : f⁻¹ = s * (HahnSeries.SummableFamily.powers q).hsum := by
    apply inv_eq_of_mul_eq_one_right
    have h1 := HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers hqtop
    rw [hq, sub_sub_cancel] at h1
    rw [← mul_assoc, mul_comm f s, hq]
    exact h1
  have hsl : HahnLocallyFinite s := by
    rw [hs]
    exact hahnLocallyFinite_single _ _
  have hql : HahnLocallyFinite q := by
    rw [hq, ← HahnSeries.single_zero_one]
    exact (hahnLocallyFinite_single _ _).sub (hsl.mul hf)
  rw [hinv]
  refine hsl.mul ((SetLocallyFinite.iUnion_nsmul hql hqpos).mono ?_)
  refine HahnSeries.SummableFamily.support_hsum_subset.trans fun g hg => ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hg
  rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hqtop] at hn
  exact Set.mem_iUnion.2 ⟨n, hahn_support_pow_subset q n hn⟩

omit [IsOrderedAddMonoid Γ'] in
/-- **Locally finite series and the finiteness of A9.7.** Let the values of the monomials be ordered as their exponents, and let `r > v (x η₀)` for some `η₀`. Then a locally finite Hahn series has only finitely many terms whose monomial has value at least `r`. -/
theorem HahnLocallyFinite.finite_coeff {K Γ Γ₀ : Type*} [Field K] [AddCommGroup Γ]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {x : AddChar Γ K} {ε : Γ ≃+ Γ'}
    (hε : IsValueOrder v x ε) {f : HahnSeries Γ' k} (hf : HahnLocallyFinite f) {r : Γ₀}
    (hr : ∃ η₀ : Γ, v (x η₀) < r) : {η : Γ | f.coeff (ε η) ≠ 0 ∧ r ≤ v (x η)}.Finite := by
  obtain ⟨η₀, h₀⟩ := hr
  exact ((hf (ε η₀)).preimage ε.injective.injOn).subset fun η hη =>
    ⟨hη.1, (hε η η₀).2 (h₀.le.trans hη.2)⟩

end LocallyFinite

section Rational

variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']

/-- A product of monomials with coefficient `1` is a monomial. -/
theorem prod_hahnSingle_one (s : Finset σ) (g : σ → Γ') :
    ∏ i ∈ s, HahnSeries.single (g i) (1 : k) = HahnSeries.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, HahnSeries.single_mul_single, mul_one]

/-- **The monomial map of polynomials.** The ring homomorphism `k[x] → k((Γ'))` with `x_i ↦ t ^ (e i)`. -/
noncomputable def monomialHahn (e : σ → Γ') : MvPolynomial σ k →+* HahnSeries Γ' k :=
  MvPolynomial.eval₂Hom HahnSeries.C fun i => HahnSeries.single (e i) 1

/-- The monomial `c x ^ d` goes to `c t ^ (d · e)`. -/
theorem monomialHahn_monomial (e : σ → Γ') (d : σ →₀ ℕ) (c : k) :
    monomialHahn e (MvPolynomial.monomial d c) = HahnSeries.single (Finsupp.weight e d) c := by
  rw [monomialHahn, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod]
  simp_rw [HahnSeries.single_pow, one_pow]
  rw [prod_hahnSingle_one, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
    Finsupp.weight_apply, Finsupp.sum]

/-- The image of a polynomial is the sum of the images of its terms. -/
theorem monomialHahn_eq_sum (e : σ → Γ') (f : MvPolynomial σ k) :
    monomialHahn e f =
      ∑ d ∈ f.support, HahnSeries.single (Finsupp.weight e d) (f.coeff d) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  simp_rw [monomialHahn_monomial]

/-- The exponents of the image of `f` are the weights of the monomials of `f`. -/
theorem support_monomialHahn_subset (e : σ → Γ') (f : MvPolynomial σ k) :
    (monomialHahn e f).support ⊆ Finsupp.weight e '' (f.support : Set (σ →₀ ℕ)) := by
  intro g hg
  have hg' : (monomialHahn e f).coeff g ≠ 0 := hg
  rw [monomialHahn_eq_sum, HahnSeries.coeff_sum] at hg'
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg'
  refine ⟨d, hd, ?_⟩
  by_contra h
  exact hne (HahnSeries.coeff_single_of_ne (Ne.symm h))

/-- If the weights of the monomials are distinct, then the coefficient of the image at the weight of `d` is the coefficient of `d`. -/
theorem coeff_monomialHahn (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) (d : σ →₀ ℕ) :
    (monomialHahn e f).coeff (Finsupp.weight e d) = f.coeff d := by
  classical
  rw [monomialHahn_eq_sum, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_single, he.eq_iff]
  rw [Finset.sum_eq_single d (fun b _ hb => by simp [Ne.symm hb]) (fun h => by
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h])]
  simp

/-- If the weights of the monomials are distinct, then the monomial map is injective. -/
theorem monomialHahn_injective (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) :
    Function.Injective (monomialHahn (k := k) e) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  ext d
  rw [← coeff_monomialHahn e he, hf, HahnSeries.coeff_zero]
  rfl

/-- The image of a polynomial has finite support. -/
theorem hahnLocallyFinite_monomialHahn (e : σ → Γ') (f : MvPolynomial σ k) :
    HahnLocallyFinite (monomialHahn e f) :=
  hahnLocallyFinite_of_finite ((f.support.finite_toSet.image _).subset
    (support_monomialHahn_subset e f))

/-- **The monomial valuation is the order.** The order of the image of `f` is the monomial weight of `f`. -/
theorem addVal_monomialHahn (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) :
    HahnSeries.addVal Γ' k (monomialHahn e f) = monomialWeight e f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, AddValuation.map_zero, monomialWeight_zero]
  have hf' : monomialHahn e f ≠ 0 := (map_ne_zero_iff _ (monomialHahn_injective e he)).2 hf
  rw [HahnSeries.addVal_apply_of_ne hf']
  obtain ⟨d₀, hd₀, hw⟩ := exists_monomialWeight_eq (γ := e) hf
  rw [hw, WithTop.coe_eq_coe]
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rwa [coeff_monomialHahn e he])
  · obtain ⟨d, hd, hdo⟩ := support_monomialHahn_subset e f (hahn_coeff_order_ne_zero hf')
    rw [← hdo]
    have := monomialWeight_le (γ := e) (MvPolynomial.mem_support_iff.1 hd)
    rw [hw] at this
    exact WithTop.coe_le_coe.1 this

/-- **The Hahn embedding of the rational function field.** The field homomorphism `k(x) → k((Γ'))` with `x_i ↦ t ^ (e i)`. The weights of the monomials must be distinct. -/
noncomputable def rationalHahn (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) :
    FractionRing (MvPolynomial σ k) →+* HahnSeries Γ' k :=
  IsFractionRing.lift (monomialHahn_injective e he)

/-- The embedding extends the monomial map. -/
theorem rationalHahn_algebraMap (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) :
    rationalHahn e he (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) f) = monomialHahn e f :=
  IsFractionRing.lift_algebraMap _ _

/-- The variable `x_i` goes to `t ^ (e i)`. -/
theorem rationalHahn_X (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) (i : σ) :
    rationalHahn e he (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i)) =
      HahnSeries.single (e i) 1 := by
  rw [rationalHahn_algebraMap, monomialHahn, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

/-- The constant `c` goes to the constant `c`. -/
theorem rationalHahn_C (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e)) (c : k) :
    rationalHahn e he (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.C c)) =
      HahnSeries.C c := by
  rw [rationalHahn_algebraMap, monomialHahn, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

/-- The image of a fraction `f / g` is the quotient of the images. -/
theorem rationalHahn_mk' (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (f : MvPolynomial σ k) (g : nonZeroDivisors (MvPolynomial σ k)) :
    rationalHahn e he (IsLocalization.mk' (FractionRing (MvPolynomial σ k)) f g) =
      monomialHahn e f / monomialHahn e g :=
  IsFractionRing.lift_mk' _ _ _

/-- **The embedding keeps the monomial valuation.** The order of the image of `y` is the monomial valuation of `y` (Volume 3, Lemma 1.6.1 of the handbook). -/
theorem addVal_rationalHahn (e : σ → Γ') (he : Function.Injective (Finsupp.weight (R := ℕ) e))
    (y : FractionRing (MvPolynomial σ k)) :
    HahnSeries.addVal Γ' k (rationalHahn e he y) = monomialAddValuationFrac e y := by
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ k)) y
  rw [rationalHahn_mk', monomialAddValuationFrac_mk', div_eq_mul_inv, AddValuation.map_mul,
    AddValuation.map_inv, addVal_monomialHahn e he, addVal_monomialHahn e he, sub_eq_add_neg]

/-- **Local finiteness of the rational functions** (A9.7). Let `Γ'` be archimedean. Then the image of each element of `k(x)` is locally finite. -/
theorem hahnLocallyFinite_rationalHahn [Archimedean Γ'] (e : σ → Γ')
    (he : Function.Injective (Finsupp.weight (R := ℕ) e)) (y : FractionRing (MvPolynomial σ k)) :
    HahnLocallyFinite (rationalHahn e he y) := by
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ k)) y
  rw [rationalHahn_mk', div_eq_mul_inv]
  exact (hahnLocallyFinite_monomialHahn e f).mul (hahnLocallyFinite_monomialHahn e _).inv

end Rational

section Approximation

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A transcendental approximation type.** For each polynomial `P` over `K` there is `a₀ ∈ K` such that `v(P(a))` is the same for all `a` in the ball `{a ∈ K : w(θ - a) ≤ w(θ - a₀)}`. So the approximation type of `θ` over `K` fixes the value of each polynomial. This is the opposite case of `Singularity.IsAlgebraicApproximationType` (Volume 9, Definition 3.58.2 of the handbook). -/
def IsTranscendentalApproximationType (v : Valuation K Γ₀) (w : Valuation L Γ₀) (θ : L) : Prop :=
  ∀ P : K[X], ∃ a₀ : K, ∀ a a' : K, w (θ - algebraMap K L a) ≤ w (θ - algebraMap K L a₀) →
    w (θ - algebraMap K L a') ≤ w (θ - algebraMap K L a₀) → v (P.eval a) = v (P.eval a')

/-- **No best approximation.** In an immediate extension, an element `θ` outside `K` has no best approximation in `K`: for each `a ∈ K` some `a' ∈ K` has `w(θ - a') < w(θ - a)`. -/
theorem ImmediateOver.exists_valuation_sub_lt_of_forall_ne {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hL : ImmediateOver v w) {θ : L} (hθ : ∀ a : K, θ ≠ algebraMap K L a) (a : K) :
    ∃ a' : K, w (θ - algebraMap K L a') < w (θ - algebraMap K L a) := by
  obtain ⟨c, hc0, hc⟩ := hL.exists_ne_zero (sub_ne_zero.2 (hθ a))
  have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hvc : v c ≠ 0 := (Valuation.ne_zero_iff v).2 hc0
  obtain ⟨c', hc''⟩ := hL.exists_valuation_sub_lt_one
    ((θ - algebraMap K L a) / algebraMap K L c)
    (by rw [map_div₀, hc, hL.valuation_algebraMap, div_self hvc])
  refine ⟨a + c * c', ?_⟩
  have h : θ - algebraMap K L (a + c * c') = algebraMap K L c *
      ((θ - algebraMap K L a) / algebraMap K L c - algebraMap K L c') := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hc', map_add, map_mul]
    ring
  rw [h, map_mul, hL.valuation_algebraMap, hc]
  calc v c * w _ < v c * 1 := mul_lt_mul_of_pos_left hc'' (zero_lt_iff.2 hvc)
    _ = v c := mul_one _

/-- **The filter of the approximations.** For a distance function `d` on `K`, a set is in this filter if it contains each `a` with `d a < d a₀`, for some `a₀ ∈ K`. -/
def approxFilter (d : K → Γ₀) : Filter K :=
  ⨅ a₀ : K, Filter.principal {a | d a < d a₀}

/-- The sets `{a | d a < d a₀}` are a basis of the filter of the approximations. -/
theorem approxFilter_hasBasis (d : K → Γ₀) :
    (approxFilter d).HasBasis (fun _ => True) fun a₀ => {a | d a < d a₀} := by
  refine Filter.hasBasis_iInf_principal fun a b => ?_
  rcases le_total (d a) (d b) with h | h
  · exact ⟨a, le_rfl, fun y (hy : d y < d a) => show d y < d b from hy.trans_le h⟩
  · exact ⟨b, fun y (hy : d y < d b) => show d y < d a from hy.trans_le h, le_rfl⟩

/-- A property holds eventually for the filter of the approximations if it holds for each `a` with `d a < d a₀`, for some `a₀`. -/
theorem eventually_approxFilter_iff {d : K → Γ₀} {Q : K → Prop} :
    (∀ᶠ a in approxFilter d, Q a) ↔ ∃ a₀, ∀ a, d a < d a₀ → Q a :=
  (approxFilter_hasBasis d).eventually_iff.trans
    ⟨fun ⟨a₀, _, h⟩ => ⟨a₀, fun _ ha => h ha⟩, fun ⟨a₀, h⟩ => ⟨a₀, trivial, fun a ha => h a ha⟩⟩

/-- If no element has a smallest distance, then the filter of the approximations is not trivial. -/
theorem approxFilter_neBot {d : K → Γ₀} (hnb : ∀ a, ∃ a', d a' < d a) :
    (approxFilter d).NeBot :=
  (approxFilter_hasBasis d).neBot_iff.2 fun {a} _ => hnb a

/-- A transcendental approximation type fixes the value of each polynomial eventually. -/
theorem IsTranscendentalApproximationType.eventually {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    {θ : L} (hT : IsTranscendentalApproximationType v w θ) (P : K[X]) :
    ∃ β : Γ₀, ∀ᶠ a in approxFilter (fun a => w (θ - algebraMap K L a)), v (P.eval a) = β := by
  obtain ⟨a₀, h⟩ := hT P
  exact ⟨v (P.eval a₀), eventually_approxFilter_iff.2 ⟨a₀, fun a ha => h a a₀ ha.le le_rfl⟩⟩

/-- Let `b ≠ 0` and `i < j`. Then eventually `b * d a ^ i ≠ c * d a ^ j`, because the equation fixes `d a`. -/
theorem eventually_mul_pow_ne {d : K → Γ₀} (hd : ∀ a, d a ≠ 0) {b c : Γ₀} (hb : b ≠ 0)
    {i j : ℕ} (hij : i < j) : ∀ᶠ a in approxFilter d, b * d a ^ i ≠ c * d a ^ j := by
  by_cases h : ∃ a₁, b * d a₁ ^ i = c * d a₁ ^ j
  · obtain ⟨a₁, h₁⟩ := h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have key : ∀ e : Γ₀, e ≠ 0 → b * e ^ i = c * e ^ (i + m + 1) → b = c * e ^ (m + 1) :=
      fun e he h => by
        apply mul_right_cancel₀ (pow_ne_zero i he)
        rw [h, mul_assoc, ← pow_add, show m + 1 + i = i + m + 1 by omega]
    refine eventually_approxFilter_iff.2 ⟨a₁, fun a ha h₂ => ?_⟩
    have e₁ := key _ (hd a₁) h₁
    have e₂ := key _ (hd a) h₂
    have hc : c ≠ 0 := fun hc => hb (by rw [e₁, hc, zero_mul])
    have := mul_left_cancel₀ hc (e₂.symm.trans e₁)
    exact (pow_lt_pow_left₀ ha zero_le (Nat.succ_ne_zero m)).ne this
  · push_neg at h
    exact Filter.Eventually.of_forall h

/-- The Hasse derivatives commute with a change of the coefficients. -/
theorem hasseDeriv_map_eq {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ)
    (P : R[X]) : hasseDeriv k (P.map f) = (hasseDeriv k P).map f := by
  ext n
  simp [hasseDeriv_coeff, coeff_map]

/-- **The value of a polynomial at a limit.** Let `ι : K → M` keep the values, and let `s ∈ M` have the distance `d a` from each `a ∈ K`. Assume that no `a` has a smallest distance, and that the value of each polynomial over `K` is eventually constant. Then the value of `P(s)` is eventually the value of `P(a)`. In particular, it does not depend on `M` or `s`. This is the argument of Kaplansky for a transcendental approximation type: for `a` near `s` the Taylor term of index `0` dominates. -/
theorem eventually_valuation_eval₂_eq {M : Type*} [Field M] {v : Valuation K Γ₀}
    (u : Valuation M Γ₀) (ι : K →+* M) (hι : ∀ a, u (ι a) = v a) {d : K → Γ₀} {s : M}
    (hs : ∀ a, u (s - ι a) = d a) (hnb : ∀ a, ∃ a', d a' < d a)
    (hT : ∀ P : K[X], ∃ β : Γ₀, ∀ᶠ a in approxFilter d, v (P.eval a) = β) (P : K[X]) :
    ∀ᶠ a in approxFilter d, u (P.eval₂ ι s) = v (P.eval a) := by
  have hd0 : ∀ a, d a ≠ 0 := fun a => by
    obtain ⟨a', h⟩ := hnb a
    exact (zero_le.trans_lt h).ne'
  -- the distance between two approximations
  have hdist : ∀ a a', d a' < d a → v (a' - a) = d a := fun a a' h => by
    rw [← hι, map_sub, show ι a' - ι a = (s - ι a) - (s - ι a') by ring,
      Valuation.map_sub_eq_of_lt_left _ (by rw [hs, hs]; exact h), hs]
  set n := P.natDegree
  choose β hβ using fun j => hT (hasseDeriv j P)
  have hev : ∀ᶠ a in approxFilter d,
      (∀ j ∈ range (n + 1), v ((hasseDeriv j P).eval a) = β j) ∧
      ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i < j → β i ≠ 0 → β i * d a ^ i ≠ β j * d a ^ j := by
    refine ((Filter.eventually_all_finset _).2 fun j _ => hβ j).and
      ((Filter.eventually_all_finset _).2 fun i _ =>
        (Filter.eventually_all_finset _).2 fun j _ => ?_)
    by_cases hij : i < j
    · by_cases hb : β i = 0
      · exact Filter.Eventually.of_forall fun _ _ h => absurd hb h
      · exact (eventually_mul_pow_ne hd0 hb hij).mono fun _ h _ _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hij
  obtain ⟨a₀, h₀⟩ := eventually_approxFilter_iff.1 hev
  obtain ⟨a₁, ha₁⟩ := hnb a₀
  have hβ0 : ∀ a, d a < d a₀ → v (P.eval a) = β 0 := fun a ha => by
    have := (h₀ a ha).1 0 (by simp)
    rwa [hasseDeriv_zero'] at this
  have hmem : ∀ j ∈ Icc 1 n, j ∈ range (n + 1) := fun j hj =>
    mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hj).2)
  -- at `a₁` each term of index `j ≥ 1` is at most `β 0`
  have hstep : ∀ j ∈ Icc 1 n, β j * d a₁ ^ j ≤ β 0 := by
    intro j hj
    obtain ⟨a', ha'⟩ := hnb a₁
    have hterm : ∀ k ∈ Icc 1 n,
        v ((hasseDeriv k P).eval a₁) * v (a' - a₁) ^ k = β k * d a₁ ^ k := fun k hk => by
      rw [hdist a₁ a' ha', (h₀ a₁ ha₁).1 k (hmem k hk)]
    obtain ⟨kstar, hks, hmax⟩ :=
      (Icc 1 n).exists_max_image (fun k => β k * d a₁ ^ k) ⟨j, hj⟩
    refine (hmax j hj).trans ?_
    rcases eq_or_ne (β kstar * d a₁ ^ kstar) 0 with h0 | h0
    · rw [h0]
      exact zero_le
    have hdom := valuation_eval_sub_eval_eq_of_dominant v P a₁ a' hks fun k hk hne => by
      rw [hterm k hk, hterm kstar hks]
      refine lt_of_le_of_ne (hmax k hk) fun heq => ?_
      have hbk : β k ≠ 0 := fun h => h0 (by rw [← heq, h, zero_mul])
      have hbks : β kstar ≠ 0 := fun h => h0 (by rw [h, zero_mul])
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (h₀ a₁ ha₁).2 k hk kstar hks hlt hbk heq
      · exact (h₀ a₁ ha₁).2 kstar hks k hk hlt hbks heq.symm
    rw [hterm kstar hks] at hdom
    rw [← hdom]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [hβ0 a' (ha'.trans ha₁)]
    · rw [hβ0 a₁ ha₁]
  -- the value at the limit `s`
  refine eventually_approxFilter_iff.2 ⟨a₁, fun a₂ ha₂ => ?_⟩
  have ha₂₀ : d a₂ < d a₀ := ha₂.trans ha₁
  have hdeg : (P.map ι).natDegree = n := natDegree_map ι
  have hval : ∀ j ∈ Icc 1 (P.map ι).natDegree,
      u ((hasseDeriv j (P.map ι)).eval (ι a₂)) * u (s - ι a₂) ^ j = β j * d a₂ ^ j := by
    intro j hj
    rw [hdeg] at hj
    rw [hasseDeriv_map_eq, eval_map, eval₂_at_apply, hι, hs, (h₀ a₂ ha₂₀).1 j (hmem j hj)]
  have hP : u ((P.map ι).eval (ι a₂)) = β 0 := by
    rw [eval_map, eval₂_at_apply, hι, hβ0 a₂ ha₂₀]
  rw [← eval_map, hβ0 a₂ ha₂₀, ← hP]
  rcases eq_or_ne (β 0) 0 with hb0 | hb0
  · -- all the terms are `0`
    have hle := valuation_eval_sub_eval_le u (P.map ι) (ι a₂) s (g := 0) fun j hj => by
      rw [hval j hj]
      rw [hdeg] at hj
      have hz : β j * d a₁ ^ j = 0 := le_antisymm ((hstep j hj).trans hb0.le) zero_le
      rw [(mul_eq_zero.1 hz).resolve_right (pow_ne_zero _ (hd0 a₁)), zero_mul]
    have h0 := (Valuation.zero_iff u).1 (le_antisymm hle zero_le)
    rw [sub_eq_zero.1 h0]
  · refine valuation_eval_eq_of_constant_dominant u (P.map ι) (ι a₂) s fun j hj => ?_
    rw [hval j hj, hP]
    rw [hdeg] at hj
    rcases eq_or_ne (β j) 0 with hbj | hbj
    · rw [hbj, zero_mul]
      exact zero_lt_iff.2 hb0
    · calc β j * d a₂ ^ j < β j * d a₁ ^ j :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha₂ zero_le
              (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hj).1)) (zero_lt_iff.2 hbj)
        _ ≤ β 0 := hstep j hj

end Approximation

section Extension

variable {k K L Γ Γ' Γ₀ : Type*} [Field k] [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
  [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A Hahn embedding of the base field.** A ring homomorphism from `K` to the Hahn field `k((Γ'))` that sends the monomial `φ a * x γ` to `a t ^ (ε γ)`, that is compatible with the values, and whose images are locally finite (A9.7). For `K = B^h` this is the embedding of the henselization in A9.5 and A9.7. -/
structure HahnBaseEmbedding (v : Valuation K Γ₀) (φ : k →+* K) (x : AddChar Γ K)
    (ε : Γ ≃+ Γ') where
  /-- The embedding of `K` into the Hahn field. -/
  toRingHom : K →+* HahnSeries Γ' k
  /-- A monomial goes to a monomial. -/
  map_monomial : ∀ (a : k) (γ : Γ), toRingHom (φ a * x γ) = HahnSeries.single (ε γ) a
  /-- The value of `b` is the value of the leading term of its image. -/
  valuation_eq : ∀ b : K, v b = hahnValue v x ε (toRingHom b)
  /-- Local finiteness (A9.7): for each `r > 0`, only finitely many terms have value at least `r`. -/
  finite_coeff : ∀ (b : K) (r : Γ₀), 0 < r →
    {η : Γ | (toRingHom b).coeff (ε η) ≠ 0 ∧ r ≤ v (x η)}.Finite

namespace HahnBaseEmbedding

variable {v : Valuation K Γ₀} {φ : k →+* K} {x : AddChar Γ K} {ε : Γ ≃+ Γ'}
  (B : HahnBaseEmbedding v φ x ε)

/-- **A Hahn embedding from locally finite images.** Let the values of the monomials go below each positive value. Then a ring homomorphism `K → k((Γ'))` that keeps the monomials and the values, and whose images are locally finite, is a Hahn embedding of `K`. -/
def ofLocallyFinite (hε : IsValueOrder v x ε) (hcoin : ∀ r : Γ₀, 0 < r → ∃ η₀ : Γ, v (x η₀) < r)
    (ψ : K →+* HahnSeries Γ' k)
    (hmon : ∀ (a : k) (γ : Γ), ψ (φ a * x γ) = HahnSeries.single (ε γ) a)
    (hval : ∀ b : K, v b = hahnValue v x ε (ψ b)) (hlf : ∀ b : K, HahnLocallyFinite (ψ b)) :
    HahnBaseEmbedding v φ x ε where
  toRingHom := ψ
  map_monomial := hmon
  valuation_eq := hval
  finite_coeff b _ hr := (hlf b).finite_coeff hε (hcoin _ hr)

/-- Two elements of `K` at a distance less than the value of `x η` have the same coefficient at `ε η`. -/
theorem coeff_eq_of_lt (hε : IsValueOrder v x ε) {a a' : K} {g : Γ'}
    (h : v (a - a') < v (x (ε.symm g))) : (B.toRingHom a).coeff g = (B.toRingHom a').coeff g := by
  have := hε.coeff_eq_zero_of_hahnValue_lt (f := B.toRingHom (a - a')) (η := ε.symm g)
    (by rw [← B.valuation_eq]; exact h)
  rwa [AddEquiv.apply_symm_apply, map_sub, HahnSeries.coeff_sub, sub_eq_zero] at this

open scoped Classical in
/-- The coefficients of the limit series: at `g`, the coefficient of the image of any `a ∈ K` with `d a < v (x (ε⁻¹ g))`, and `0` if there is no such `a`. -/
noncomputable def limitCoeff (d : K → Γ₀) (g : Γ') : k :=
  if h : ∃ a, d a < v (x (ε.symm g)) then (B.toRingHom h.choose).coeff g else 0

/-- The coefficient of the limit series at `g` is the coefficient of the image of each `a` with `d a < v (x (ε⁻¹ g))`. -/
theorem limitCoeff_eq (hε : IsValueOrder v x ε) {d : K → Γ₀}
    (hd : ∀ a a', v (a - a') ≤ max (d a) (d a')) {a : K} {g : Γ'}
    (h : d a < v (x (ε.symm g))) : B.limitCoeff d g = (B.toRingHom a).coeff g := by
  have he : ∃ a, d a < v (x (ε.symm g)) := ⟨a, h⟩
  rw [limitCoeff, dif_pos he]
  exact B.coeff_eq_of_lt hε ((hd _ _).trans_lt (max_lt he.choose_spec h))

/-- The support of the limit series is well-founded. -/
theorem isWF_support_limitCoeff (hε : IsValueOrder v x ε) {d : K → Γ₀}
    (hd : ∀ a a', v (a - a') ≤ max (d a) (d a')) :
    (Function.support (B.limitCoeff d)).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  obtain ⟨a, ha⟩ : ∃ a, d a < v (x (ε.symm (f 0))) := by
    by_contra h
    exact hmem 0 (by rw [limitCoeff, dif_neg h])
  have hwf := (B.toRingHom a).isWF_support
  rw [Set.isWF_iff_no_descending_seq] at hwf
  refine hwf f hf fun n => ?_
  have hle : f n ≤ f 0 := hf.antitone (Nat.zero_le n)
  have := B.limitCoeff_eq hε hd (ha.trans_le (hε.antitone hle))
  show (B.toRingHom a).coeff (f n) ≠ 0
  rw [← this]
  exact hmem n

/-- **The limit series.** The Hahn series whose coefficient at `g` is the coefficient of the image of any `a ∈ K` with `d a < v (x (ε⁻¹ g))`. This is the series `ξ` of A9.5, built from the stable coefficients of the approximations of `θ`. -/
noncomputable def limitSeries (hε : IsValueOrder v x ε) (d : K → Γ₀)
    (hd : ∀ a a', v (a - a') ≤ max (d a) (d a')) : HahnSeries Γ' k where
  coeff := B.limitCoeff d
  isPWO_support' := (B.isWF_support_limitCoeff hε hd).isPWO

/-- **The distance of the limit series.** If no `a` has a smallest distance, and the distance of two approximations is the larger distance, then the value of `ξ - a` is `d a`. -/
theorem hahnValue_limitSeries_sub (hε : IsValueOrder v x ε) {d : K → Γ₀}
    (hd : ∀ a a', v (a - a') ≤ max (d a) (d a')) (hnb : ∀ a, ∃ a', d a' < d a)
    (hdist : ∀ a a', d a' < d a → v (a' - a) = d a) (a : K) :
    hahnValue v x ε (B.limitSeries hε d hd - B.toRingHom a) = d a := by
  -- the value is at most `d a`
  have hle : ∀ a, hahnValue v x ε (B.limitSeries hε d hd - B.toRingHom a) ≤ d a := by
    intro a
    rcases eq_or_ne (B.limitSeries hε d hd - B.toRingHom a) 0 with h0 | h0
    · rw [h0, hahnValue_zero]
      exact zero_le
    rw [hahnValue_of_ne h0]
    by_contra hlt
    have hc := hahn_coeff_order_ne_zero h0
    rw [HahnSeries.coeff_sub] at hc
    exact hc (sub_eq_zero.2 (B.limitCoeff_eq hε hd (not_le.1 hlt)))
  obtain ⟨a', ha'⟩ := hnb a
  have hsplit : B.limitSeries hε d hd - B.toRingHom a =
      (B.limitSeries hε d hd - B.toRingHom a') + B.toRingHom (a' - a) := by
    rw [map_sub]
    ring
  have h1 : hahnValuation hε (B.toRingHom (a' - a)) = d a := by
    rw [hahnValuation_apply, ← B.valuation_eq, hdist a a' ha']
  have h2 : hahnValuation hε (B.limitSeries hε d hd - B.toRingHom a') <
      hahnValuation hε (B.toRingHom (a' - a)) := by
    rw [h1, hahnValuation_apply]
    exact (hle a').trans_lt ha'
  rw [hsplit, ← hahnValuation_apply hε, Valuation.map_add_eq_of_lt_right _ h2, h1]

variable {w : Valuation L Γ₀} {θ : L}

/-- The ultrametric inequality for the distances to `θ`. -/
theorem valuation_sub_le_max (hL : ImmediateOver v w) (a a' : K) :
    v (a - a') ≤ max (w (θ - algebraMap K L a)) (w (θ - algebraMap K L a')) := by
  rw [← hL.valuation_algebraMap, map_sub,
    show algebraMap K L a - algebraMap K L a' =
      (θ - algebraMap K L a') - (θ - algebraMap K L a) by ring, max_comm]
  exact Valuation.map_sub _ _ _

/-- The distance of two approximations of `θ` is the larger distance. -/
theorem valuation_sub_eq_of_lt (hL : ImmediateOver v w) {a a' : K}
    (h : w (θ - algebraMap K L a') < w (θ - algebraMap K L a)) :
    v (a' - a) = w (θ - algebraMap K L a) := by
  rw [← hL.valuation_algebraMap, map_sub,
    show algebraMap K L a' - algebraMap K L a =
      (θ - algebraMap K L a) - (θ - algebraMap K L a') by ring,
    Valuation.map_sub_eq_of_lt_left _ h]

/-- **The limit series has the same values as `θ`.** For each polynomial `P` over `K`, the value of `P(θ)` is the value of `P(ξ)`. -/
theorem valuation_aeval_eq (hε : IsValueOrder v x ε) (hL : ImmediateOver v w)
    (hθ : ∀ a : K, θ ≠ algebraMap K L a) (hT : IsTranscendentalApproximationType v w θ)
    (P : K[X]) :
    w (aeval θ P) = hahnValue v x ε (P.eval₂ B.toRingHom
      (B.limitSeries hε (fun a => w (θ - algebraMap K L a)) (valuation_sub_le_max hL))) := by
  set d : K → Γ₀ := fun a => w (θ - algebraMap K L a)
  have hnb : ∀ a, ∃ a', d a' < d a := hL.exists_valuation_sub_lt_of_forall_ne hθ
  have hT' := hT.eventually
  have hF := approxFilter_neBot hnb
  have h1 := eventually_valuation_eval₂_eq w (algebraMap K L) hL.valuation_algebraMap
    (s := θ) (d := d) (fun _ => rfl) hnb hT' P
  have h2 := eventually_valuation_eval₂_eq (hahnValuation hε) B.toRingHom
    (fun a => (B.valuation_eq a).symm) (d := d)
    (B.hahnValue_limitSeries_sub hε (valuation_sub_le_max hL) hnb
      (fun _ _ h => valuation_sub_eq_of_lt hL h)) hnb hT' P
  obtain ⟨a, ha1, ha2⟩ := (h1.and h2).exists
  rw [aeval_def, ha1, ← ha2, hahnValuation_apply]

/-- **The extension of a Hahn embedding to `K[θ]`.** Let `L` be immediate over `K`, let `θ ∈ L` be outside `K`, and let the approximation type of `θ` over `K` be transcendental. Then a Hahn embedding of `K` extends to the `K`-algebra `K[θ]`, with `θ ↦ ξ`, the limit series. -/
noncomputable def extend (hε : IsValueOrder v x ε) (hL : ImmediateOver v w)
    (hθ : ∀ a : K, θ ≠ algebraMap K L a) (hT : IsTranscendentalApproximationType v w θ) :
    HahnEmbedding v w φ x ε (aeval θ).range :=
  let ξ := B.limitSeries hε (fun a => w (θ - algebraMap K L a)) (valuation_sub_le_max hL)
  let f := (aeval (R := K) θ).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker (eval₂RingHom B.toRingHom ξ) := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : aeval θ P = 0 := congrArg Subtype.val hP
    have := B.valuation_aeval_eq hε hL hθ hT P
    rw [h0, map_zero, eq_comm, hahnValue_eq_zero_iff] at this
    exact this
  let g := RingHom.liftOfSurjective f.toRingHom hf ⟨eval₂RingHom B.toRingHom ξ, hker⟩
  have hg : ∀ P : K[X], g (f P) = P.eval₂ B.toRingHom ξ := fun P =>
    RingHom.liftOfSurjective_comp_apply f.toRingHom hf ⟨_, hker⟩ P
  have hgK : ∀ c : K, g (algebraMap K (aeval θ).range c) = B.toRingHom c := fun c => by
    rw [← f.commutes, hg, algebraMap_eq, eval₂_C]
  { toRingHom := g
    map_monomial := fun a γ => by rw [hgK, B.map_monomial]
    valuation_eq := fun y => by
      obtain ⟨P, rfl⟩ := hf y
      rw [hg, ← B.valuation_aeval_eq hε hL hθ hT P]
      rfl
    finite_coeff := fun b r hr => by
      simp only [hgK]
      exact B.finite_coeff b r hr }

/-- The extension sends `θ` to the limit series. -/
theorem extend_θ (hε : IsValueOrder v x ε) (hL : ImmediateOver v w)
    (hθ : ∀ a : K, θ ≠ algebraMap K L a) (hT : IsTranscendentalApproximationType v w θ) :
    (B.extend hε hL hθ hT).toRingHom ⟨θ, ⟨X, aeval_X θ⟩⟩ =
      B.limitSeries hε (fun a => w (θ - algebraMap K L a)) (valuation_sub_le_max hL) := by
  have : (⟨θ, ⟨X, aeval_X θ⟩⟩ : (aeval (R := K) θ).range) = (aeval θ).rangeRestrict X :=
    Subtype.ext (aeval_X θ).symm
  rw [this]
  exact (RingHom.liftOfSurjective_comp_apply _ _ _ X).trans (eval₂_X _ _)

/-- **The Hahn representative of `K[θ]`.** Under the hypotheses of `Singularity.HahnBaseEmbedding.extend`, the `K`-algebra `K[θ]` has a Hahn representative in the sense of `Singularity.HahnRepresentative`. -/
noncomputable def hahnRepresentative (p : ℕ) [Fact p.Prime] [CharP k p]
    (hε : IsValueOrder v x ε) (hL : ImmediateOver v w) (hθ : ∀ a : K, θ ≠ algebraMap K L a)
    (hT : IsTranscendentalApproximationType v w θ) :
    HahnRepresentative v w φ x p (aeval θ).range :=
  (B.extend hε hL hθ hT).toHahnRepresentative p hε

end HahnBaseEmbedding

/-- **The Hahn representative exists.** Let `K` have a Hahn embedding (H1), let `L` be immediate over `K`, let `θ ∈ L` be outside `K`, and let the approximation type of `θ` over `K` be transcendental (H2). Then `K[θ]` has a Hahn representative, and `θ ∈ K[θ]`. -/
theorem exists_hahnRepresentative {v : Valuation K Γ₀} {w : Valuation L Γ₀} {φ : k →+* K}
    {x : AddChar Γ K} {ε : Γ ≃+ Γ'} (B : HahnBaseEmbedding v φ x ε) (p : ℕ) [Fact p.Prime]
    [CharP k p] (hε : IsValueOrder v x ε) (hL : ImmediateOver v w) {θ : L}
    (hθ : ∀ a : K, θ ≠ algebraMap K L a) (hT : IsTranscendentalApproximationType v w θ) :
    ∃ D : Subalgebra K L, θ ∈ D ∧ Nonempty (HahnRepresentative v w φ x p D) :=
  ⟨(aeval θ).range, ⟨X, aeval_X θ⟩, ⟨B.hahnRepresentative p hε hL hθ hT⟩⟩

end Extension

section Tie

variable {k K N L Γ' Γ₀ ιB : Type*} [Field k] [Field K] [Field N] [Field L] [Algebra K N]
  [Algebra N L] [Algebra K L] [IsScalarTower K N L] [AddCommGroup Γ'] [LinearOrder Γ']
  [IsOrderedAddMonoid Γ'] [LinearOrderedCommGroupWithZero Γ₀] [Fintype ιB]
  {v : Valuation K Γ₀} {w : Valuation L Γ₀} {φ : k →+* K} {p : ℕ} [Fact p.Prime] [CharP k p]
  [PerfectRing k p] [CharP K p] [CharP L p]

/-- **The tie theorem from a Hahn embedding of the base.** This is `Singularity.tie_value_mem_pGroup_of_hahn` without the hypothesis `HahnRepresentative`. Replace it with a Hahn embedding of `K` (H1), the order condition on the monomials, and a transcendental approximation type of `θ` over `K` (H2). The subalgebra is `D = K[θ]`. The element `θ` is not in `K`, because the distance of `f(t)` from `K` is at least `v (x μ) ≥ 1`. -/
theorem tie_value_mem_pGroup_of_hahnBase {σ : Type*} [MulArchimedean Γ₀] [CharP N p]
    [IsAlgClosed k] {wN : Valuation N Γ₀} [HenselianLocalRing wN.valuationSubring]
    {xB : ιB → K} {x : AddChar (σ → ℤ) K} {ε : (σ → ℤ) ≃+ Γ'} (hB : GradedPBasis v p xB)
    (B : HahnBaseEmbedding v φ x ε) (hε : IsValueOrder v x ε) (hL : ImmediateOver v w)
    (hNL : ∀ y : N, w (algebraMap N L y) = wN y) (hφ : ∀ a : k, a ≠ 0 → v (φ a) = 1)
    (hgen : ∀ a : K, a ≠ 0 → ∃ γ : σ → ℤ, v a = v (x γ))
    (hinj : ∀ γ δ : σ → ℤ, v (x γ) = v (x δ) → γ = δ) (f : N[X]) {d : ℕ}
    (hd : f.natDegree ≤ d) {Λ t : N} (hΛ : Λ ≠ 0) {μ : σ → ℤ} (ι : k →+* N)
    (hι : ∀ a : k, ι a = algebraMap K N (φ a))
    (hres : ∀ y : N, wN y ≤ 1 → ∃ e : k, wN (y - ι e) < 1)
    (hdom : ∀ j ∈ Icc 1 d, wN (tieCoeff f Λ (algebraMap K N (x μ)) t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d, wN (tieCoeff f Λ (algebraMap K N (x μ)) t j) = 1 → ∃ i, j = p ^ i)
    (h1 : wN (tieCoeff f Λ (algebraMap K N (x μ)) t 1) = 1) {J : ℕ} (hJ1 : 1 < J)
    (hJd : J ≤ d) (hJ : wN (tieCoeff f Λ (algebraMap K N (x μ)) t J) = 1) {S : Set N}
    (happrox : ∀ η₀ : Γ₀, η₀ < 1 → ∃ a ∈ S, ∃ δ : Γ₀, (∀ j ∈ Icc 1 d,
      wN ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤
        δ * wN ((hasseDeriv j f).eval t)) ∧
      max δ η₀ * max 1 (wN ((t - a) * Λ⁻¹)) ^ d < 1)
    (hS : ∀ a ∈ S, ∃ A : K, f.eval a = algebraMap K N A) {θ : L}
    (hT : IsTranscendentalApproximationType v w θ)
    (hθ : θ ^ p - θ = algebraMap N L (f.eval t)) (hμ : 1 ≤ v (x μ))
    (hdist_le : ∀ c : K, v (x μ) ≤ w (algebraMap N L (f.eval t) - algebraMap K L c))
    (hdist_ge : ∀ r : Γ₀, v (x μ) < r →
      ∃ c : K, w (algebraMap N L (f.eval t) - algebraMap K L c) < r) :
    ∃ γ : σ → ℤ, wN ((hasseDeriv J f).eval t) = v (x (p • γ)) := by
  have hθK : ∀ a : K, θ ≠ algebraMap K L a := by
    intro a ha
    have h := hdist_le (a ^ p - a)
    rw [← hθ, ha, map_sub (algebraMap K L), map_pow (algebraMap K L), sub_self, map_zero] at h
    exact one_ne_zero (le_antisymm (hμ.trans h) zero_le)
  exact tie_value_mem_pGroup_of_hahn hB (B.hahnRepresentative p hε hL hθK hT) hL hNL hφ hgen
    hinj f hd hΛ ι hι hres hdom hpow h1 hJ1 hJd hJ happrox hS ⟨X, aeval_X θ⟩ hθ hμ hdist_le
    hdist_ge

end Tie

end Singularity
