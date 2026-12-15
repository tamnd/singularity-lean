/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.AdmissibleSubst

/-!
# Substitution as an algebra map of bounded series

For the proof of Statement F (issue #1434), composition with an admissible family `τ` of radius
`ρ < 1` over a complete ultrametric field is additive and multiplicative on bounded series
(`Singularity.Polydisc.comp_mul_valuation`). This file packages it as a `K`-algebra endomorphism
`Singularity.Polydisc.substAlgHom` of the bounded series, shows that it commutes with
`MvPolynomial.aeval`, that admissible families compose, and that composition is associative.

## Main results

* `Singularity.Polydisc.boundedSubalgebra`: the bounded series as a `K`-subalgebra.
* `Singularity.Polydisc.substAlgHom`: composition with `τ` as an algebra map.
* `Singularity.Polydisc.comp_aeval_valuation`: `(p(g)) ∘ τ = p(g ∘ τ)` for a polynomial `p` and
  bounded series `g_i`.
* `Singularity.Polydisc.isAdmissibleSubst_comp`: the family `τ' ∘ τ` is admissible.
* `Singularity.Polydisc.comp_comp_valuation`: `(f ∘ τ') ∘ τ = f ∘ (τ' ∘ τ)` for bounded `f`.

## Proof

Associativity holds for polynomials by `Singularity.Polydisc.comp_aeval_valuation`. For bounded `f`
and its truncation `P` below total degree `N`, the two sides differ by the same expression in
`f - P`, which has the coefficient bound of exponent `N`; as `N` is arbitrary the difference is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Polydisc

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

variable (K) in
/-- The bounded series over an ultrametric field as a `K`-subalgebra of the power series. -/
def boundedSubalgebra (σ : Type*) : Subalgebra K (MvPowerSeries σ K) :=
  { boundedSeries K σ with algebraMap_mem' := fun a => isBoundedSeries_C a }

variable {j : ℕ} {ρ : ℝ} {τ τ' : Fin j → MvPowerSeries (Fin j) K} {f : MvPowerSeries (Fin j) K}

/-- Admissible families compose: the family `m ↦ τ'_m ∘ τ` is admissible with the same radius. -/
theorem isAdmissibleSubst_comp (hτ : IsAdmissibleSubst ρ τ) (hτ' : IsAdmissibleSubst ρ τ')
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsAdmissibleSubst ρ fun m => comp NormedField.valuation τ (τ' m) :=
  (isAdmissibleSubst_iff hρ0 hρ1).2 fun m =>
    isCoeffBoundedPow_comp hτ hρ0 hρ1 zero_le_one ((isAdmissibleSubst_iff hρ0 hρ1).1 hτ' m)

omit [IsUltrametricDist K] in
/-- The members of an admissible family are bounded series. -/
theorem IsAdmissibleSubst.isBoundedSeries (hτ : IsAdmissibleSubst ρ τ) (m : Fin j) :
    IsBoundedSeries (τ m) :=
  isBoundedSeries_iff.2 ⟨1, (hτ m).1⟩

variable [CompleteSpace K]

/-- Over a complete field, composition with an admissible family of radius `ρ < 1` is a `K`-algebra
endomorphism of the bounded series. -/
def substAlgHom (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    boundedSubalgebra K (Fin j) →ₐ[K] boundedSubalgebra K (Fin j) where
  toFun f := ⟨comp NormedField.valuation τ f, isBoundedSeries_comp hτ hρ0 hρ1.le f.2⟩
  map_one' := Subtype.ext (comp_one τ)
  map_mul' f g := Subtype.ext (comp_mul_valuation hτ hρ0 hρ1 f.2 g.2)
  map_zero' := Subtype.ext (by simpa using comp_C_valuation τ (0 : K))
  map_add' f g := Subtype.ext (comp_add_valuation hτ hρ1 f.2 g.2)
  commutes' a := Subtype.ext (comp_C_valuation τ a)

/-- The underlying series of `substAlgHom` applied to `f` is `f ∘ τ`. -/
@[simp]
theorem coe_substAlgHom (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (f : boundedSubalgebra K (Fin j)) :
    (substAlgHom hτ hρ0 hρ1 f : MvPowerSeries (Fin j) K) = comp NormedField.valuation τ f :=
  rfl

/-- Composition with an admissible family commutes with evaluating a polynomial `p` at bounded
series `g_i`. -/
theorem comp_aeval_valuation (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ι : Type*}
    {g : ι → MvPowerSeries (Fin j) K} (hg : ∀ i, IsBoundedSeries (g i)) (p : MvPolynomial ι K) :
    comp NormedField.valuation τ (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun i => comp NormedField.valuation τ (g i)) p := by
  have hbdd : ∀ q : MvPolynomial ι K, IsBoundedSeries (MvPolynomial.aeval g q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      exact isBoundedSeries_C a
    | add q r hq hr => simpa using hq.add hr
    | mul_X q i hq => simpa using hq.mul (hg i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact comp_C_valuation τ a
  | add q r hq hr => rw [map_add, map_add, comp_add_valuation hτ hρ1 (hbdd q) (hbdd r), hq, hr]
  | mul_X q i hq =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      comp_mul_valuation hτ hρ0 hρ1 (hbdd q) (hg i), hq]

/-- Over a complete field composition with admissible families of radius `ρ < 1` is associative on
bounded series. -/
theorem comp_comp_valuation (hτ : IsAdmissibleSubst ρ τ) (hτ' : IsAdmissibleSubst ρ τ')
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hf : IsBoundedSeries f) :
    comp NormedField.valuation τ (comp NormedField.valuation τ' f) =
      comp NormedField.valuation (fun m => comp NormedField.valuation τ (τ' m)) f := by
  have hτ'' := isAdmissibleSubst_comp hτ hτ' hρ0 hρ1.le
  have hB := supNorm_nonneg f
  refine sub_eq_zero.1 (IsCoeffBoundedPow.eq_zero_of_forall hρ0 hρ1 (C := supNorm f) fun N => ?_)
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (Fin j) K, p = truncTotal N f := ⟨_, rfl⟩
  obtain ⟨P, hPp⟩ : ∃ P : MvPowerSeries (Fin j) K, P = p := ⟨_, rfl⟩
  have hP : IsBoundedSeries P := hPp ▸ isBoundedSeries_coe p
  have hf₁ : IsBoundedSeries (f - P) := hf.sub hP
  have bf₁ : IsCoeffBoundedPow ρ (supNorm f) N (f - P) := by
    rw [hPp, hp]
    exact isCoeffBoundedPow_sub_truncTotal hB hρ0 (norm_coeff_le_supNorm hf) N
  -- both sides split into a polynomial part and a part in `f - p` of exponent `N`
  have h1 : comp NormedField.valuation τ (comp NormedField.valuation τ' f) =
      comp NormedField.valuation τ (comp NormedField.valuation τ' P) +
        comp NormedField.valuation τ (comp NormedField.valuation τ' (f - P)) := by
    rw [← comp_add_valuation hτ hρ1 (isBoundedSeries_comp hτ' hρ0 hρ1.le hP)
      (isBoundedSeries_comp hτ' hρ0 hρ1.le hf₁), ← comp_add_valuation hτ' hρ1 hP hf₁,
      add_sub_cancel]
  have h2 : comp NormedField.valuation (fun m => comp NormedField.valuation τ (τ' m)) f =
      comp NormedField.valuation (fun m => comp NormedField.valuation τ (τ' m)) P +
        comp NormedField.valuation (fun m => comp NormedField.valuation τ (τ' m)) (f - P) := by
    rw [← comp_add_valuation hτ'' hρ1 hP hf₁, add_sub_cancel]
  have hpoly : comp NormedField.valuation τ (comp NormedField.valuation τ' P) =
      comp NormedField.valuation (fun m => comp NormedField.valuation τ (τ' m)) P := by
    rw [hPp, comp_coe_valuation, comp_coe_valuation,
      comp_aeval_valuation hτ hρ0 hρ1 hτ'.isBoundedSeries]
  have b' := isCoeffBoundedPow_comp hτ' hρ0 hρ1.le hB bf₁
  convert (isCoeffBoundedPow_comp hτ hρ0 hρ1.le hB b').sub
    (isCoeffBoundedPow_comp hτ'' hρ0 hρ1.le hB bf₁) using 1
  linear_combination h1 - h2 + hpoly

end Singularity.Polydisc
