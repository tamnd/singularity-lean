/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleAscent
import Singularity.Monomialization.Chart.HenselRootExists
import Singularity.Monomialization.Wild.ResidueSection

/-!
# The ascent of the outside case

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook. Let
`S = (R_S; x; y; W)` be a monomial chart of `l` with étale generator `θ` (the first claim,
`exists_residueSection`): `θ` is a root of `G` with coefficients in `k[x, y, W]`,
`|G'(θ)| = 1`, and `R_S` is the local ring at the centre of `k[x, y, W, θ]`. Let `θ_1` be the
residue section of `θ`, with `|θ - θ_1| < 1`. The new state lives over the exchanged field
`l' ∋ θ_1`, and a chart `D'` of `K' = l'(ζ)` does not see `θ`. This file adjoins it.

If `θ_1` and the coordinates `x, y, W` of `S` lie in `R_{D'}`, then `G(X + θ_1)` is a unit
Hensel datum over `R_{D'}` with root `θ - θ_1`: its coefficients lie in `R_{D'}`, and since `G`
and `G'` are `1`-Lipschitz on the closed unit disc, `|G(θ_1)| ≤ |θ - θ_1| < 1` and
`|G'(θ_1)| = |G'(θ)| = 1`. Proposition 13.3.4(a) (`isMonomialChart_rootChart`) gives the
monomial chart `D = rootChart D' (θ - θ_1)` of `K'(θ)`, with the coordinates of `D'`. Its ring
contains `θ`, so it contains `R_S`, and also the ring `k[x, y, W, θ, θ_1]_loc` of the expansion
along `x_1 ⋯ x_r = 0`. So every element of `l` needed later is reached through a ring, not
through the henselization.

## Main results

* `isUnitHenselDatumRoot_comp_X_add_C`: `G(X + θ_1)` is a unit Hensel datum with root
  `θ - θ_1`.
* `isMonomialChart_rootChart_of_residueSection`: the chart `D` of `K'(θ)` and what it inherits
  from `D'` and `S`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The coefficients of `G(X + c)` lie in a subalgebra `R` that contains `c` and the
coefficients of `G`. -/
theorem coeff_comp_X_add_C_mem {R : Subalgebra k (HahnSeries ℝ κ)} {G : (HahnSeries ℝ κ)[X]}
    (hG : ∀ n, G.coeff n ∈ R) {c : HahnSeries ℝ κ} (hc : c ∈ R) (n : ℕ) :
    (G.comp (X + C c)).coeff n ∈ R := by
  have hl : G ∈ lifts (algebraMap R (HahnSeries ℝ κ)) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨GR, rfl⟩ := (mem_lifts G).1 hl
  have h : (GR.map (algebraMap R (HahnSeries ℝ κ))).comp (X + C c) =
      (GR.comp (X + C ⟨c, hc⟩)).map (algebraMap R (HahnSeries ℝ κ)) := by
    rw [Polynomial.map_comp, Polynomial.map_add, map_X, map_C]
    rfl
  rw [h, coeff_map]
  exact ((GR.comp (X + C ⟨c, hc⟩)).coeff n).2

/-- The unit Hensel datum of the ascent: let `R` be a ring with `|a| ≤ 1` on `R`, `G` with
coefficients in `R`, `θ` a root of `G` with `|G'(θ)| = 1`, and `θ_1 ∈ R` with `|θ - θ_1| < 1`.
Then `G(X + θ_1)` is a unit Hensel datum over `R` with root `θ - θ_1`. -/
theorem isUnitHenselDatumRoot_comp_X_add_C {R : Subalgebra k (HahnSeries ℝ κ)}
    (hR : ∀ a ∈ R, absVal a ≤ 1) {G : (HahnSeries ℝ κ)[X]} (hG : ∀ n, G.coeff n ∈ R)
    {θ θ₁ : HahnSeries ℝ κ} (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hθ₁ : θ₁ ∈ R) (hθθ₁ : absVal (θ - θ₁) < 1) :
    IsUnitHenselDatumRoot R (G.comp (X + C θ₁)) (θ - θ₁) := by
  have hint : ∀ n, G.coeff n ∈ (absVal (κ := κ)).integer := fun n =>
    (Valuation.mem_integer_iff _ _).2 (hR _ (hG n))
  have hθ₁1 : absVal θ₁ ≤ 1 := hR _ hθ₁
  have hθ1 : absVal θ ≤ 1 := by
    rw [show θ = (θ - θ₁) + θ₁ by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hθθ₁.le hθ₁1)
  have hθ₁θ : absVal (θ₁ - θ) < 1 := by rwa [← Valuation.map_neg, neg_sub]
  refine ⟨⟨coeff_comp_X_add_C_mem hG hθ₁, ?_, ?_⟩, ?_, hθθ₁⟩
  · have h := absVal_eval_sub_eval_le G hint hθ₁1 hθ1
    rw [hGθ, sub_zero] at h
    simpa using h.trans_lt hθ₁θ
  · have h := absVal_eval_sub_eval_le _ (coeff_derivative_mem_integer hint) hθ₁1 hθ1
    have h' : absVal (G.derivative.eval θ₁ - G.derivative.eval θ) <
        absVal (G.derivative.eval θ) := by rw [hG']; exact h.trans_lt hθ₁θ
    simpa [derivative_comp, hG'] using Valuation.map_eq_of_sub_lt _ h'
  · simp [hGθ]

variable {S D' : Chart k κ} {K' : IntermediateField k (HahnSeries ℝ κ)}
  {θ θ₁ : HahnSeries ℝ κ} {G : (HahnSeries ℝ κ)[X]}

/-- **The ascent of the outside case** (part of the fourth claim after Statement 16.5.6). Let `S`
be a chart whose ring is the local ring of `k[x, y, W, θ]`, where `θ` is a root of `G` with
coefficients in `k[x, y, W]` and `|G'(θ)| = 1` (`exists_residueSection`), and let
`|θ - θ_1| < 1`. Let `D'` be a monomial chart of `K'` whose ring contains `θ_1` and the
coordinates of `S`. Then `D = rootChart D' (θ - θ_1)` is a monomial chart of `K'(θ)`, and:
* `R_{D'} ⊆ R_D`, `R_S ⊆ R_D`, and the ring `k[x, y, W, θ, θ_1]_loc` of the expansion lies in
  `R_D`;
* monomials of `D'` are monomials of `D`, and a monomial of `S` is one of `D` as soon as the
  monomial coordinates of `S` are monomials of `D'`;
* an element of `K'` is an adapted monomial of `D'` exactly when it is one of `D`;
* monomial denominators of `D'` over `A` give monomial denominators of `D` over `A[θ - θ_1]`. -/
theorem isMonomialChart_rootChart_of_residueSection (hD' : IsMonomialChart K' D')
    (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range S.coord)) (hGθ : G.eval θ = 0)
    (hG' : absVal (G.derivative.eval θ) = 1)
    (hring : S.ring = localRing (Algebra.adjoin k (insert θ (Set.range S.coord))))
    (hθθ₁ : absVal (θ - θ₁) < 1) (hcoord : ∀ m, S.coord m ∈ D'.ring) (hθ₁ : θ₁ ∈ D'.ring) :
    IsMonomialChart (adjoinOne K' θ) (rootChart D' (θ - θ₁)) ∧
      D'.ring ≤ (rootChart D' (θ - θ₁)).ring ∧ S.ring ≤ (rootChart D' (θ - θ₁)).ring ∧
      expansionRing S θ θ₁ ≤ (rootChart D' (θ - θ₁)).ring ∧
      (∀ f, IsMonomial D' f → IsMonomial (rootChart D' (θ - θ₁)) f) ∧
      ((∀ i, IsMonomial D' (S.z i)) →
        ∀ f, IsMonomial S f → IsMonomial (rootChart D' (θ - θ₁)) f) ∧
      (∀ g ∈ K', IsAdapted D' g ↔ IsAdapted (rootChart D' (θ - θ₁)) g) ∧
      ∀ A : Subalgebra k (HahnSeries ℝ κ), HasMonomialDenominators D' A →
        HasMonomialDenominators (rootChart D' (θ - θ₁))
          (Algebra.adjoin k (insert (θ - θ₁) (A : Set (HahnSeries ℝ κ)))) := by
  set D := rootChart D' (θ - θ₁)
  have hR1 : ∀ a ∈ D'.ring, absVal a ≤ 1 := fun _ ha =>
    absVal_le_one_of_mem_localRing hD'.model.2.2.2 ha
  have hG : ∀ n, G.coeff n ∈ D'.ring := fun n =>
    Algebra.adjoin_le (Set.range_subset_iff.2 hcoord) (hGS n)
  have hH := isUnitHenselDatumRoot_comp_X_add_C hR1 hG hGθ hG' hθ₁ hθθ₁
  obtain ⟨hD, hDring, -, -, -, -, hmon, hmd⟩ := isMonomialChart_rootChart hD' hH
  have hθ₁K : θ₁ ∈ K' := by
    obtain ⟨a, ha, s, hs, -, rfl⟩ := mem_localRing.1 hθ₁
    exact div_mem (hD'.model.2.1 ha) (hD'.model.2.1 hs)
  rw [adjoinOne_sub_eq hθ₁K] at hD
  have hle : D'.ring ≤ D.ring := by
    rw [hDring]
    exact le_localRing_adjoin_insert
  have hZ : θ - θ₁ ∈ D.ring := by
    rw [hDring]
    exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hθ : θ ∈ D.ring := by
    rw [show θ = (θ - θ₁) + θ₁ by ring]
    exact add_mem hZ (hle hθ₁)
  have hcoordD : Set.range S.coord ⊆ D.ring := Set.range_subset_iff.2 fun m => hle (hcoord m)
  have hSle : S.ring ≤ D.ring := by
    rw [hring]
    exact localRing_le_localRing (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθ, hcoordD⟩))
  have hmonD : ∀ f, IsMonomial D' f → IsMonomial D f := fun f ⟨e, he, m, hf⟩ =>
    ⟨e, ⟨hle he.1, he.2.1, hle he.2.2⟩, m, hf⟩
  refine ⟨hD, hle, hSle, localRing_le_localRing (Algebra.adjoin_le
    (Set.insert_subset_iff.2 ⟨hle hθ₁, Set.insert_subset_iff.2 ⟨hθ, hcoordD⟩⟩)), hmonD,
    fun hz f ⟨e, he, m, hf⟩ => ?_, fun g hg => (hmon g hg).2.1, fun A hA => hmd A hA⟩
  rw [hf]
  exact isMonomial_mul hD.z_ne_zero (isMonomial_of_isUnitIn ⟨hSle he.1, he.2.1, hSle he.2.2⟩)
    (isMonomial_prod hD.z_ne_zero _ fun i _ => isMonomial_zpow hD.z_ne_zero (hmonD _ (hz i)) _)

end Singularity.Monomialization
