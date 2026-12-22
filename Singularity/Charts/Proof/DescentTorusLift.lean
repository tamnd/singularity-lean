/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AuxGauss
import Singularity.Charts.Proof.DescentGaussInputs
import Singularity.Charts.Proof.DescentTorusDisc
import Singularity.Charts.ModelLarge

/-!
# The torus lift at the descent chart

A torus pattern `q` on the later variables `ub = (u, b)` multiplies `ub i` by `1 + a l` when
`q i = some l`, and fixes it when `q i = none` (`Charts.Descent.torusMult`). This file lifts each
pattern to an isometric automorphism of `Ω`, which fixes `K`, `a` and the parameter `s' / u` of
the push.

* `Charts.Descent.LaterGauss.IsTorusLift`: `g` lifts the pattern `q` in the direction `ε`.
* `Charts.Descent.LaterGauss.exists_isTorusLift`: every pattern has a lift in each direction,
  when the model is large and `K` has countable transcendence degree.

## The proof

Put `F = K(a)`. Over `F` the later variables `ub` are Gauss of radii `(r, rb)`, and `s' / u` is
Gauss of radius `r⁻¹` over `K(u, b)(a) = F(ub)`, so the joint tuple `(ub, s' / u)` is Gauss over
`F` by (G2). The multipliers lie in `F` and have absolute value `1`, since `|1 + a l| = 1`; by
(G1) the tuple `(ub · w, s' / u)` is Gauss over `F` of the same radii. The field `F` has
countable transcendence degree, so largeness gives an isometric automorphism that fixes `F` and
sends the first tuple to the second.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

/-- The multiplier of a torus pattern lies in `K(a)`. -/
theorem torusMult_mem_adjoinTuple {m : ℕ} (q : Fin m → Option (Fin N)) (ε : Bool)
    (i : Fin m) : torusMult a q ε i ∈ adjoinTuple K a := by
  cases hq : q i with
  | none =>
    simp only [torusMult, hq]
    exact one_mem _
  | some l =>
    simp only [torusMult, hq]
    split_ifs
    exacts [add_mem (one_mem _) (mem_adjoinTuple K a l),
      inv_mem (add_mem (one_mem _) (mem_adjoinTuple K a l))]

/-- The multiplier of a torus pattern has absolute value `1` when `a` is Gauss of radius `1`. -/
theorem absVal_torusMult (ha : IsGaussTuple K a fun _ => 1) {m : ℕ}
    (q : Fin m → Option (Fin N)) (ε : Bool) (i : Fin m) : absVal (torusMult a q ε i) = 1 := by
  cases hq : q i with
  | none =>
    simp only [torusMult, hq]
    exact map_one _
  | some l =>
    have h1 : absVal (1 + a l) = 1 := by
      have h := (ha.mul_add (ε := 1) (e := 1) (fun _ => by simp) fun _ => by simp).absVal_eq l
      simpa [add_comm] using h
    simp only [torusMult, hq]
    split_ifs
    exacts [h1, by rw [map_inv₀, h1, inv_one]]

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P)

/-- `g` lifts the torus pattern `q` in the direction `ε`: isometric, fixing `K`, `a` and
`s' / u`, and multiplying `ub i` by its multiplier. -/
def IsTorusLift (q : Fin (G.m + 1) → Option (Fin N)) (ε : Bool) (g : Ω ≃+* Ω) : Prop :=
  IsIsometric g ∧ (∀ f ∈ K, g f = f) ∧ (∀ i, g (a i) = a i) ∧
    (∀ i, g (P.pushParam i) = P.pushParam i) ∧ ∀ i, g (G.ub i) = G.ub i * torusMult a q ε i

variable {G}

/-- **The torus lift.** On a descent push with later Gauss variables `ub`, every torus pattern
has a lift in each direction, when the model is large and `trdeg_k K ≤ ℵ₀`. -/
theorem exists_isTorusLift (hk : IsLarge k κ) (hK : Algebra.trdeg k K ≤ ℵ₀)
    (hP : P.IsDescentPush) (ha : IsGaussTuple K a fun _ => 1) (hG : G.IsLater)
    (q : Fin (G.m + 1) → Option (Fin N)) (ε : Bool) : ∃ g, G.IsTorusLift q ε g := by
  have hτ := isGaussTuple_pushParam hP hG
  rw [Configuration.adjoinTuple_adjoinTuple_comm K G.ub a] at hτ
  have hx := (LaterGauss.isGaussTuple_ub hP.toIsPush hG).sumElim hτ
  have hc : ∀ i, 0 < Sum.elim (Fin.cons P.r G.rb : Fin (G.m + 1) → ℝ≥0)
      (fun _ : Fin R.e => P.r⁻¹) i := by
    rintro (i | i)
    · rw [Sum.elim_inl]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact hP.r_pos
      | succ j =>
        rw [Fin.cons_succ]
        exact (hG.rb_mem j).1
    · exact inv_pos.2 hP.r_pos
  have hx' := hx.mul_add (e := 0)
    (ε := Sum.elim (fun i => ⟨torusMult a q ε i, torusMult_mem_adjoinTuple q ε i⟩) fun _ => 1)
    (by
      rintro (i | i)
      · exact absVal_torusMult ha q ε i
      · simp)
    fun _ => by simp
  obtain ⟨j, hj, hjF, hjx⟩ := hk.exists_isIsometric_of_isGaussTuple
    (trdeg_adjoinTuple_le_aleph0 hK a) hx hc (σ := algebraMap (adjoinTuple K a) Ω)
    fun Q => by
      rw [← MvPolynomial.aeval_def]
      exact hx' Q
  refine ⟨j, hj, fun f hf => hjF ⟨f, le_adjoinTuple K a hf⟩,
    fun i => hjF ⟨a i, mem_adjoinTuple K a i⟩, fun i => ?_, fun i => ?_⟩
  · simpa using hjx (Sum.inr i)
  · simpa [mul_comm] using hjx (Sum.inl i)

end LaterGauss

end Descent

end

end Singularity.Charts
