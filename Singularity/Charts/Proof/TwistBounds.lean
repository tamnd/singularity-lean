/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Charts.Proof.HenselWindow

/-!
# Bounds for the twists of a formal action

In the proof of Statement C (Section 21.3 of Volume 10), an isometric flow `g` twists the Taylor
cover `Θ` of `L`: `gΘg⁻¹ = Θ ∘ φ` for a tuple `φ` of power series. This file proves bounds on the
coefficients `D_e(f)` of `Θ(f) = Σ_e D_e(f) Y^e` that the plan uses.

The first bound (item SC-sep, Lemma A) moves norm-nonincreasing behaviour of `Θ' = Θ ∘ φ` at radii
`ρ` to `Θ` at radii `R`, on the elements `f` for which `Θ(f)` is a polynomial. The hypothesis is
that the substitution of `φ` is faithful for the Gauss norms: every coefficient `p_d R^d` of a
polynomial `p` is bounded by some coefficient `q_e ρ^e` of `q = p ∘ φ`. In the plan this holds when
the top parts of `φ` are algebraically independent, with `R_j = ‖φ_j‖_ρ`, and the conclusion gives
condition (L). Deriving the faithfulness from the independence is not done here.

## Main results

* `Charts.FormalAction.isNormNonincreasingOn_of_subst`: Lemma A.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace FormalAction

variable {L : IntermediateField k (HahnSeries ℝ κ)} {m : ℕ}

/-- **Lemma A.** Let `Θ' = Θ ∘ φ` be norm-nonincreasing at the radii `ρ`. If the substitution of
`φ` is faithful for the Gauss norms at `R` and `ρ`, so that every term `p_d R^d` of a polynomial `p`
is at most some term `q_e ρ^e` of `q = p ∘ φ`, then `Θ` is norm-nonincreasing at `R` on the
elements `f` for which `Θ(f)` is a polynomial. -/
theorem isNormNonincreasingOn_of_subst (Θ Θ' : FormalAction L m)
    (φ : Fin m → MvPowerSeries (Fin m) L)
    (hΘ' : ∀ f : L, Θ'.toAlgHom f = MvPowerSeries.subst φ (Θ.toAlgHom f))
    {ρ R : Fin m → ℝ≥0} (hNNI : Θ'.IsNormNonincreasingOn Set.univ ρ)
    (hfaith : ∀ (p : MvPolynomial (Fin m) L) (d : Fin m →₀ ℕ), ∃ e : Fin m →₀ ℕ,
      absVal ((p.coeff d : L) : HahnSeries ℝ κ) * d.prod (fun i n => R i ^ n) ≤
        absVal ((MvPowerSeries.coeff e
          (MvPowerSeries.subst φ (p : MvPowerSeries (Fin m) L)) : L) : HahnSeries ℝ κ) *
          e.prod (fun i n => ρ i ^ n)) :
    Θ.IsNormNonincreasingOn {f | ∃ p : MvPolynomial (Fin m) L, Θ.toAlgHom f = p} R := by
  rintro f ⟨p, hp⟩ d
  obtain ⟨e, he⟩ := hfaith p d
  rw [hp, MvPolynomial.coeff_coe]
  refine he.trans ?_
  rw [← hp, ← hΘ']
  exact hNNI f (Set.mem_univ f) e

end FormalAction

end Singularity.Charts
