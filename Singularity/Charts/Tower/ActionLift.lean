/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Maps
import Singularity.Charts.Letter.PointAction
import Singularity.Charts.Proof.EtaleIdentity

/-!
# Lifts of point actions to charts

A Henselian point action `ℓ` of `K` moves points of `K`. The tower needs it on chart rings: a
map `T` that takes a point of the polynomial ring over the chart subring of a dominating chart
`C'` to a point of the chart subring of `C`, and that is `ℓ` at the points that come from points
of `K`, with the parameters scaled by a monomial `ν` of `C'`.

## Main definitions

* `Tower.IsActionLift K ℓ C C' ν T`: `T` lifts `ℓ` from `C` to `C'` along `ν`.

## The clauses

The Henselian clauses `hens` and `unit` ask for Henselian functions of `B2` for the ideal of
small constants of `chartSub K C'[X₁, …, X_e]`. The residue in `hens` is `f` itself. The clauses
`const` and `unit` are asked only at admissible points: an admissible point need not be
`k`-linear, so `T π` on the image of `k` is `π` on that image and not the identity of `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `T` lifts the point action `ℓ` from the chart `C` to the chart `C'` along the element `ν`
of `chartSub K C'`:
* `dom`: `C'` dominates `C`, and `mono`: `ν` is a monomial of `C'`;
* `hens`: for `f` in `chartSub K C`, the map `π ↦ T π f` is Henselian for the small constants of
  `chartSub K C'[X₁, …, X_e]`, with residue `f`;
* `const`: at an admissible point `π`, `T π` agrees with `π` on the image of `k`;
* `unit`: for a monomial `m` of `C`, `T π m = π m · y π` at admissible points, with `y`
  Henselian of residue `1`;
* `act`: at a point `P` of `K` over `k` and a tuple `s` of the closed unit polydisc, `T` at
  the point that is `P` on `chartSub K C'` and sends `X_i` to `P ν · s_i` is `ℓ.act P s`. -/
structure IsActionLift (K : IntermediateField k (HahnSeries ℝ κ)) {e : ℕ}
    (ℓ : Letter.HenselianPointAction K e) (C C' : Chart k κ) (ν : chartSub K C')
    (T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ) : Prop where
  dom : C'.Dominates C
  mono : IsMonomial C' ((ν : K) : HahnSeries ℝ κ)
  hens : ∀ f : chartSub K C,
    HenselFun.IsHenselFun (HenselFun.ballCIdeal (chartSub K C') e) (fun π => T π f)
      (MvPolynomial.C (chartSubIncl K dom.ring_le f))
  const : ∀ (c : k) (π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ),
    IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K C') e) π →
      T π (chartSubOfK K C c) = π (MvPolynomial.C (chartSubOfK K C' c))
  unit : ∀ m : chartSub K C, IsMonomial C ((m : K) : HahnSeries ℝ κ) →
    ∃ y : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → HahnSeries ℝ κ,
      HenselFun.IsHenselFun (HenselFun.ballCIdeal (chartSub K C') e) y 1 ∧
      ∀ π, IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K C') e) π →
        T π m = π (MvPolynomial.C (chartSubIncl K dom.ring_le m)) * y π
  act : ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ), Letter.IsPt P →
    (∀ i, absVal (s i) ≤ 1) → ∀ f : chartSub K C,
      T (extendPt (restrictPt P C') fun i => P (ν : K) * s i) f = ℓ.act P s (f : K)

namespace IsActionLift

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {ℓ : Letter.HenselianPointAction K e}
  {C C' : Chart k κ} {ν : chartSub K C'}
  {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
    chartSub K C →+* HahnSeries ℝ κ}

/-- The ring of `C` lies in the ring of `C'`. -/
theorem ring_le (h : IsActionLift K ℓ C C' ν T) : C.ring ≤ C'.ring :=
  h.dom.ring_le

/-- At a point of `K` over `k`, the lift is `k`-linear on the image of `k`: the point
`extendPt (restrictPt P C') _` is `P` on constants, and `P` fixes `k`. -/
theorem act_chartSubOfK (h : IsActionLift K ℓ C C' ν T) (P : K →ₐ[k] HahnSeries ℝ κ)
    (s : Fin e → HahnSeries ℝ κ) (hP : Letter.IsPt P) (hs : ∀ i, absVal (s i) ≤ 1) (c : k) :
    T (extendPt (restrictPt P C') fun i => P (ν : K) * s i) (chartSubOfK K C c) =
      algebraMap k (HahnSeries ℝ κ) c := by
  rw [h.act P s hP hs]
  exact (ℓ.act P s).commutes c

end IsActionLift

end Singularity.Charts.Tower
