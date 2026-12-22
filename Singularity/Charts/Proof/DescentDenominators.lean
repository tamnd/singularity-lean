/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DenominatorTransfer
import Singularity.Charts.Tower.TowerData

/-!
# Monomial denominators over the ring of `C₁` with a tuple adjoined

Let `C` be a chart whose ring contains the ring of `C₂` of a tower record, and whose monomials
include the coordinates of `C₂`. If `C` has monomial denominators over `A₂[T]`, for a subalgebra
`A₂` of the ring of `C₂` and a tuple `T`, then it has monomial denominators over the part of
`C₁.ring[T]` that lies in its ring. This is the form of the denominators that the ball criterion
reads at a descent chart, where `T` is the tuple `(u, b)`.

## Main statements

* `Descent.hasMonomialDenominators_C₁_adjoin`: monomial denominators over `A₂[T]` give monomial
  denominators over `C₁.ring[T] ∩ R`, where `R` is the ring of `C`.

## The proof

It is `HasMonomialDenominators.of_adjoin_le` with the generators `C₂.ring ∪ T`. Each entry of
`T` is cleared by `1`, as it lies in the ring of `C`. Each element of the ring of `C₂` is
cleared by a monomial of `C₂` from the ring of `C₁`, since `C₂` dominates `C₁`. That monomial
is a monomial of `C`: a unit of the ring of `C₂` is a unit of the ring of `C`, and the
coordinates of `C₂` are monomials of `C`.

This is part of step S11 of the corank step (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

/-- Monomial denominators over `A₂[T]`, with `A₂` in the ring of `C₂`, give monomial
denominators over the part of `C₁.ring[T]` in the ring of `C`, when the ring of `C₂` lies in
the ring of `C` and the coordinates of `C₂` are monomials of `C`. -/
theorem hasMonomialDenominators_C₁_adjoin {C : Chart k κ} (hz : ∀ i, C.z i ≠ 0) {m : ℕ}
    {T : Fin m → HahnSeries ℝ κ} {A₂ : Subalgebra k (HahnSeries ℝ κ)}
    (hA₂ : (A₂ : Set (HahnSeries ℝ κ)) ⊆ R.C₂.ring)
    (hden : HasMonomialDenominators C
      (A₂ ⊔ Algebra.adjoin k (Set.range T) : Subalgebra k (HahnSeries ℝ κ)))
    (hmono₂ : ∀ i, IsMonomial C (R.C₂.z i)) (hC₂ : R.C₂.ring ≤ C.ring) :
    HasMonomialDenominators C
      (((R.C₁.ring ⊔ Algebra.adjoin k (Set.range T)) ⊓ C.ring :
        Subalgebra k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ)) := by
  have hdom := (R.h₂ true).dom
  have hB : ∀ x ∈ R.C₁.ring, x ∈ (R.C₁.ring ⊔ Algebra.adjoin k (Set.range T)) ⊓ C.ring :=
    fun x hx => Algebra.mem_inf.2 ⟨le_sup_left (a := R.C₁.ring) hx,
      hC₂ (hdom.ring_le hx)⟩
  refine HasMonomialDenominators.of_adjoin_le (G := (R.C₂.ring : Set _) ∪ Set.range T) hz hden
    (sup_le (fun x hx => Algebra.subset_adjoin (Or.inl (hA₂ hx)))
      (Algebra.adjoin_mono Set.subset_union_right)) (fun x hx => (Algebra.mem_inf.1 hx).2) ?_
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨μ, hμ, hμm, hgμ⟩ := hdom.1.2 g hg
    refine ⟨μ, hB μ hμ, ?_, hB _ hgμ⟩
    obtain ⟨e, he, m, rfl⟩ := hμm
    exact isMonomial_mul hz (isMonomial_of_isUnitIn ⟨hC₂ he.1, he.2.1, hC₂ he.2.2⟩)
      (isMonomial_prod hz _ fun j _ => isMonomial_zpow hz (hmono₂ j) (m j))
  · have hT : T i ∈ A₂ ⊔ Algebra.adjoin k (Set.range T) :=
      le_sup_right (a := A₂) (Algebra.subset_adjoin ⟨i, rfl⟩)
    refine ⟨1, Subalgebra.one_mem _, isMonomial_one, ?_⟩
    rw [mul_one]
    exact Algebra.mem_inf.2 ⟨le_sup_right (a := R.C₁.ring) (Algebra.subset_adjoin ⟨i, rfl⟩),
      hden.1 hT⟩

end Descent

end Singularity.Charts
