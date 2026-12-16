/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LiftNearOne
import Singularity.Charts.Proof.HenselFunRing

/-!
# The lift of a point action from generator data

Let `ℓ` be a Henselian point action of `K`, `C` and `C'` charts with the ring of `C` inside the
ring of `C'`, and `ν` an element of `chartSub K C'`. Generator data `D` give a finite set `S` of
the ring of `C` that generates `chartSub K C` with denominators of absolute value `1`, and for
each `g ∈ S` a Henselian function `w g` with residue `1` such that `P g · w g` is `ℓ.act P s g`
at the points scaled by `P ν`. Put `y g π := π g · w g π`. The lift sends `f = p(S) / q(S)` to
`p(y π) / q(y π)` at an admissible point `π`.

## Main definitions

* `Tower.LiftData ℓ C C' ν h`: generator data for a lift of `ℓ` from `C` to `C'` along `ν`.
* `Tower.LiftData.lift`: the lift.

## Main results

* `Tower.LiftData.eval_eq_zero`: relations among the generators hold among the `y g π`, at every
  admissible point `π`.
* `Tower.LiftData.absVal_eval_eq_one`: denominators of absolute value `1` stay of absolute value
  `1`.
* `Tower.LiftData.lift_eq`: at an admissible point, the lift of `p(S) / q(S)` is
  `p(y π) / q(y π)`, for every such presentation.

## Proof outline

The map `π ↦ p(y π)` is Henselian, with the coefficients of `p` sent through `π`. When
`p(S) = 0` it vanishes at the scaled Gauss point, where `y g` is `ℓ.act` at `g` and `ℓ.act` is a
ring hom, and that point is injective. The identity principle then gives `p(y π) = 0` at every
admissible point. Its residue is `q(S)` when `p = q`, which gives the second result. Two
presentations of `f` differ by a relation, and sums and products of presentations are
presentations, so the lift is well defined and a ring hom.

## Design notes

These choices differ from the first plan of this item, and are recorded here so that readers
need not rederive them.

* The data hold `w g`, a Henselian function with residue `1`, and `y g π := π g · w g π` is a
  definition. So `π ↦ y g π` is Henselian with residue exactly `g`, and no separate residue
  `r g` near `g` is needed. When the data are built, `w g` is `π c + f'` with `|c - 1| < 1`,
  which has residue `1` because `c - 1` lies in the ideal of small constants.
* The data also hold a regular local chart `C'`, a Gauss tuple `s₀` of radius `1` over `K` and
  `ν ≠ 0`, so that the identity principle applies without further hypotheses.
* The coefficients of `p` go through `π` and not through a fixed map from `k`. Admissible
  points need not be `k`-linear, and constant functions are not Henselian, so this is what makes
  `π ↦ p(y π)` Henselian with residue `p(S)`.
* The lift takes neither the closure properties of Henselian functions nor overconvergent
  evaluation. These enter only when the data are built.

This is item B4.4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Tower

open HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- **Generator data** for a lift of `ℓ` from `C` to `C'` along `ν`: a finite set `S` of the ring
of `C` that generates `chartSub K C` with denominators of absolute value `1`, and for `g ∈ S` a
Henselian function `w g` with residue `1` such that `P g · w g` at the point scaled by `P ν` is
`ℓ.act P s g`. It also holds a regular local chart `C'`, a Gauss tuple `s₀` of radius `1` over
`K`, and `ν ≠ 0`, which are the hypotheses of the identity principle at the scaled Gauss point. -/
structure LiftData (ℓ : Letter.HenselianPointAction K e) (C C' : Chart k κ) (ν : chartSub K C')
    (h : C.ring ≤ C'.ring) where
  reg : IsRegularLocalChart K C'
  s₀ : Fin e → HahnSeries ℝ κ
  hs₀ : IsGaussTuple K s₀ 1
  hν : (ν : K) ≠ 0
  S : Finset K
  mem : ∀ g ∈ S, ((g : K) : HahnSeries ℝ κ) ∈ C.ring
  gen : ∀ f : chartSub K C, ∃ p q : MvPolynomial S k,
    absVal (((aeval (fun g : S => (g : K)) q : K) : HahnSeries ℝ κ)) = 1 ∧
      (f : K) * aeval (fun g : S => (g : K)) q = aeval (fun g : S => (g : K)) p
  w : S → (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → HahnSeries ℝ κ
  hw : ∀ g, IsHenselFun (ballCIdeal (chartSub K C') e) (w g) 1
  hact : ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ), Letter.IsPt P →
    (∀ i, absVal (s i) ≤ 1) → ∀ g : S,
      P g * w g (extendPt (restrictPt P C') fun i => P (ν : K) * s i) = ℓ.act P s g

namespace LiftData

variable {ℓ : Letter.HenselianPointAction K e} {C C' : Chart k κ} {ν : chartSub K C'}
  {h : C.ring ≤ C'.ring} (D : LiftData ℓ C C' ν h)

/-- The generator `g ∈ S` as an element of `chartSub K C'`. -/
noncomputable def incl (g : D.S) : chartSub K C' := chartSubIncl K h ⟨g, D.mem g g.2⟩

/-- The value at `π` that stands for the generator `g`: `π g · w g π`. -/
noncomputable def y (g : D.S) (π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) :
    HahnSeries ℝ κ :=
  π (MvPolynomial.C (D.incl g)) * D.w g π

/-- Evaluation of polynomials over `k` in `S` at `y π`, with the coefficients sent through `π`. -/
noncomputable def ev (π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) :
    MvPolynomial D.S k →+* HahnSeries ℝ κ :=
  eval₂Hom (π.comp (MvPolynomial.C.comp (chartSubOfK K C'))) fun g => D.y g π

/-- Evaluation at the generators in `chartSub K C'`, read in `K`, is evaluation at `S` in `K`. -/
theorem coe_eval₂_incl (p : MvPolynomial D.S k) :
    ((eval₂ (chartSubOfK K C') D.incl p : chartSub K C') : K) =
      aeval (fun g : D.S => (g : K)) p := by
  rw [aeval_def]
  exact eval₂_comp_left (chartSub K C').subtype _ _ p

/-- `π ↦ p(y π)` is Henselian, with residue `p(S)`. -/
theorem isHenselFun_ev (p : MvPolynomial D.S k) :
    IsHenselFun (ballCIdeal (chartSub K C') e) (fun π => D.ev π p)
      (MvPolynomial.C (eval₂ (chartSubOfK K C') D.incl p)) := by
  have hy : ∀ g, IsHenselFun (ballCIdeal (chartSub K C') e) (fun π => D.y g π)
      (MvPolynomial.C (D.incl g)) := fun g =>
    ((isHenselFun_apply _).mul (D.hw g)).of_sub_mem (by rw [mul_one, sub_self]; exact zero_mem _)
  refine IsHenselFun.eval₂ (fun π => π.comp (MvPolynomial.C.comp (chartSubOfK K C')))
    ((Ideal.Quotient.mk _).comp (MvPolynomial.C.comp (chartSubOfK K C')))
    (fun b a ha => (isHenselFun_apply _).of_sub_mem (Ideal.Quotient.eq.mp
      (show Ideal.Quotient.mk _ (MvPolynomial.C (chartSubOfK K C' b)) = _ from ha.symm)))
    (fun π g => D.y g π) (fun g => MvPolynomial.C (D.incl g)) hy p _ ?_
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C, RingHom.comp_apply]
  | add p q hp hq => simp only [eval₂_add, RingHom.map_add, hp, hq]
  | mul_X p g hp => simp only [eval₂_mul, eval₂_X, RingHom.map_mul, hp]

/-- **L5a. Relations among the generators hold at every admissible point.** -/
theorem eval_eq_zero {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) (p : MvPolynomial D.S k)
    (hp : aeval (fun g : D.S => (g : K)) p = 0) : D.ev π p = 0 := by
  have := isIntegrallyClosed_mvPolynomial_chartSub (e := e) D.reg
  have := isPrime_ballCIdeal_chartSub (e := e) D.reg
  have hR := absVal_le_one_of_mem_chartSub D.reg
  have hs : ∀ i, absVal (D.s₀ i) ≤ 1 := fun i => (D.hs₀.absVal_eq i).le
  have hνs : ∀ i, absVal (((ν : K) : HahnSeries ℝ κ) * D.s₀ i) ≤ 1 := fun i => by
    rw [map_mul]; exact mul_le_one' (hR ν) (hs i)
  set π₀ := evalPt ((algebraMap K (HahnSeries ℝ κ)).comp (chartSub K C').subtype)
    fun i => (ν : HahnSeries ℝ κ) * D.s₀ i
  refine (D.isHenselFun_ev p).eq_zero (isAdmissiblePoint_evalPt hR (fun _ => rfl) hνs)
    (injective_evalPt_scaled D.hs₀ D.hν) ?_ hπ
  have hP : Letter.IsPt K.val := fun _ => rfl
  have hy : ∀ g, D.y g π₀ = ℓ.act K.val D.s₀ g := fun g => by
    rw [← D.hact K.val D.s₀ hP hs g]
    simp only [y, π₀, evalPt_apply, eval₂_C]
    rfl
  have key : D.ev π₀ p = ℓ.act K.val D.s₀ (aeval (fun g : D.S => (g : K)) p) := by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_def]
    simp only [ev, coe_eval₂Hom, hy]
    congr 1
    ext c
    simp [π₀, evalPt_apply]
  rw [key, hp, map_zero]

/-- **L5b. Denominators of absolute value `1` stay of absolute value `1`.** -/
theorem absVal_eval_eq_one {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) (q : MvPolynomial D.S k)
    (hq : absVal (((aeval (fun g : D.S => (g : K)) q : K) : HahnSeries ℝ κ)) = 1) :
    absVal (D.ev π q) = 1 := by
  have h1 := absVal_apply_C_eq_one (b := eval₂ (chartSubOfK K C') D.incl q)
    (by rw [D.coe_eval₂_incl]; exact hq) hπ
  rw [← h1]
  exact Valuation.map_eq_of_sub_lt _
    (((D.isHenselFun_ev q).absVal_sub_lt_and_le_one hπ).1.trans_eq h1.symm)

/-- A denominator of absolute value `1` does not vanish at an admissible point. -/
theorem ev_ne_zero {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) {q : MvPolynomial D.S k}
    (hq : absVal (((aeval (fun g : D.S => (g : K)) q : K) : HahnSeries ℝ κ)) = 1) :
    D.ev π q ≠ 0 := fun h0 => by
  simpa [h0] using D.absVal_eval_eq_one hπ q hq

/-- Two presentations `p / q` of `f` give the same value at an admissible point. -/
theorem ev_div_eq {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) {f : K}
    {p q p' q' : MvPolynomial D.S k}
    (hq : absVal (((aeval (fun g : D.S => (g : K)) q : K) : HahnSeries ℝ κ)) = 1)
    (hpq : f * aeval (fun g : D.S => (g : K)) q = aeval (fun g : D.S => (g : K)) p)
    (hq' : absVal (((aeval (fun g : D.S => (g : K)) q' : K) : HahnSeries ℝ κ)) = 1)
    (hpq' : f * aeval (fun g : D.S => (g : K)) q' = aeval (fun g : D.S => (g : K)) p') :
    D.ev π p / D.ev π q = D.ev π p' / D.ev π q' := by
  rw [div_eq_div_iff (D.ev_ne_zero hπ hq) (D.ev_ne_zero hπ hq'), ← map_mul, ← map_mul,
    ← sub_eq_zero, ← map_sub]
  refine D.eval_eq_zero hπ _ ?_
  rw [map_sub, map_mul, map_mul, ← hpq, ← hpq']
  ring

/-- The presentation of `f` chosen once and for all. -/
noncomputable def num (f : chartSub K C) : MvPolynomial D.S k := (D.gen f).choose

/-- The denominator of the chosen presentation. -/
noncomputable def den (f : chartSub K C) : MvPolynomial D.S k := (D.gen f).choose_spec.choose

/-- The chosen denominator has absolute value `1`, and the chosen pair presents `f`. -/
theorem den_spec (f : chartSub K C) :
    absVal (((aeval (fun g : D.S => (g : K)) (D.den f) : K) : HahnSeries ℝ κ)) = 1 ∧
      (f : K) * aeval (fun g : D.S => (g : K)) (D.den f) =
        aeval (fun g : D.S => (g : K)) (D.num f) :=
  (D.gen f).choose_spec.choose_spec

/-- The lift at an admissible point. -/
noncomputable def liftAt {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) :
    chartSub K C →+* HahnSeries ℝ κ where
  toFun f := D.ev π (D.num f) / D.ev π (D.den f)
  map_one' := by
    rw [D.ev_div_eq hπ (D.den_spec 1).1 (D.den_spec 1).2 (q' := 1) (p' := 1) (by simp) (by simp)]
    simp
  map_mul' f g := by
    obtain ⟨hf1, hf2⟩ := D.den_spec f
    obtain ⟨hg1, hg2⟩ := D.den_spec g
    rw [D.ev_div_eq hπ (D.den_spec (f * g)).1 (D.den_spec (f * g)).2
      (p' := D.num f * D.num g) (q' := D.den f * D.den g)
      (by rw [map_mul, IntermediateField.coe_mul, map_mul, hf1, hg1, one_mul])
      (by rw [map_mul, map_mul, ← hf2, ← hg2, Subring.coe_mul]; ring),
      map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [D.ev_div_eq hπ (D.den_spec 0).1 (D.den_spec 0).2 (q' := 1) (p' := 0) (by simp) (by simp)]
    simp
  map_add' f g := by
    obtain ⟨hf1, hf2⟩ := D.den_spec f
    obtain ⟨hg1, hg2⟩ := D.den_spec g
    rw [D.ev_div_eq hπ (D.den_spec (f + g)).1 (D.den_spec (f + g)).2
      (p' := D.num f * D.den g + D.den f * D.num g) (q' := D.den f * D.den g)
      (by rw [map_mul, IntermediateField.coe_mul, map_mul, hf1, hg1, one_mul])
      (by rw [map_add, map_mul, map_mul, map_mul, ← hf2, ← hg2, Subring.coe_add]; ring),
      div_add_div _ _ (D.ev_ne_zero hπ hf1) (D.ev_ne_zero hπ hg1), map_add, map_mul, map_mul,
      map_mul]

open Classical in
/-- **L5c. The lift** of `ℓ` from `C` to `C'` along `ν`: `p(S) / q(S) ↦ p(y π) / q(y π)` at an
admissible point `π`, and the inclusion of `chartSub K C` into `Ω` elsewhere. -/
noncomputable def lift (π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) :
    chartSub K C →+* HahnSeries ℝ κ :=
  if hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π then D.liftAt hπ
  else (K.val : K →+* HahnSeries ℝ κ).comp (chartSub K C).subtype

/-- At an admissible point, the lift of `f = p(S) / q(S)` is `p(y π) / q(y π)`. -/
theorem lift_eq {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) (f : chartSub K C)
    {p q : MvPolynomial D.S k}
    (hq : absVal (((aeval (fun g : D.S => (g : K)) q : K) : HahnSeries ℝ κ)) = 1)
    (hpq : (f : K) * aeval (fun g : D.S => (g : K)) q = aeval (fun g : D.S => (g : K)) p) :
    D.lift π f = D.ev π p / D.ev π q := by
  rw [lift, dite_eq_left hπ]
  exact D.ev_div_eq hπ (D.den_spec f).1 (D.den_spec f).2 hq hpq

end LiftData

end Singularity.Charts.Tower
