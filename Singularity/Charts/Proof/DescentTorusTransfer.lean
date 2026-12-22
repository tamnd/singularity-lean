/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentTorusLift
import Singularity.Charts.Proof.MoveLetter
import Singularity.Charts.Proof.StableAgreement

/-!
# The torus transfer of the descent chart

A torus move of the descent chart multiplies each later Gauss variable `ub i` by `1` or by some
`1 + a l`. This file sets up the lifts of such moves that the stability of the descent chart
reads, and shows what a lift that transfers ball points gives.

* `Charts.Descent.torusMult_mul_torusMult_not`: the forward and backward multipliers of a torus
  pattern are inverse.
* `Charts.Descent.LaterGauss.IsTorusLift.symm`: the inverse of a forward lift is a backward lift.
* `Charts.Descent.LaterGauss.TransfersBalls`, `Charts.Descent.LaterGauss.HasTorusTransfer`: an
  isometry carries the ball points of `H(C, a)` to those of `Hens(C)` on the ring of `C₁` with
  `(u, b)` adjoined, and every pattern has such a lift whose inverse does the same.
* `Charts.Descent.LaterGauss.absVal_map_monomial_of_transfersBalls`: an isometry that transfers
  ball points keeps the absolute value of the monomials of `C` in that ring and bounds their
  multiples.
* `Charts.Descent.LaterGauss.isStableAt_of_isTorusMove_of_lifts`: if every pattern has a lift
  stable at `C`, every torus move is stable at `C`.

## The proofs

For the bounds, the transfer gives a ball point `π''` of `Hens(C)` with `π = g ∘ π''` on the
ring. A monomial `μ` of `C` keeps its absolute value under `π''`, and `g` is isometric. If
`m / μ` lies in the ring of `C`, then `|π''(m / μ)| ≤ 1`, so `|π(g m)| ≤ |μ|`.

A torus move and a lift of its pattern both fix `K` and agree on each `ub i`, so they agree on
`K(u, b)`, and both fix `a`, so they agree on `K(u, b)(a)`. Agreement there moves stability from
the lift to the move.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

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

/-! ### The multipliers of a torus pattern -/

section torusMult

variable {m : ℕ} {q : Fin m → Option (Fin N)} {i : Fin m}

theorem torusMult_of_eq_none (ε : Bool) (h : q i = none) : torusMult a q ε i = 1 := by
  simp [torusMult, h]

theorem torusMult_true_of_eq_some {l : Fin N} (h : q i = some l) :
    torusMult a q true i = 1 + a l := by
  simp [torusMult, h]

/-- An automorphism of `Ω` that fixes `a` fixes every multiplier. -/
theorem map_torusMult {g : Ω ≃+* Ω} (hg : ∀ l, g (a l) = a l) (ε : Bool) :
    g (torusMult a q ε i) = torusMult a q ε i := by
  cases h : q i with
  | none => simp [torusMult, h]
  | some l => cases ε <;> simp [torusMult, h, map_inv₀, hg]

/-- The forward and backward multipliers are inverse when each `1 + a l` is a unit. -/
theorem torusMult_mul_torusMult_not (ha : ∀ l, absVal (1 + a l) = 1)
    (q : Fin m → Option (Fin N)) (ε : Bool) (i : Fin m) :
    torusMult a q ε i * torusMult a q (!ε) i = 1 := by
  have hne : ∀ l, (1 + a l : Ω) ≠ 0 := fun l h => by simpa [h] using ha l
  cases h : q i with
  | none => simp [torusMult, h]
  | some l => cases ε <;> simp [torusMult, h, hne l]

end torusMult

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P)

/-! ### The transfer of ball points -/

/-- `g` transfers the ball points of `H(C, a)` to those of `Hens(C)` on the ring of `C₁` with
`(u, b)` adjoined: `π ∘ g = g ∘ π''` there. -/
def TransfersBalls (C : Chart k κ) (g : Ω ≃+* Ω) : Prop :=
  ∀ π : chartHenselSubring C a →+* Ω, IsBallPoint k _ C.z 0 π →
    ∃ π'' : hensClosure C.ring.toSubring →+* Ω,
      IsBallPoint k (hensClosure C.ring.toSubring) C.z 0 π'' ∧
      ∀ f ∈ R.C₁.ring ⊔ Algebra.adjoin k (Set.range G.ub),
        ∀ (x : chartHenselSubring C a) (y : hensClosure C.ring.toSubring),
          (x : Ω) = g f → (y : Ω) = f → π x = g (π'' y)

/-- **The torus transfer at `C`.** Every pattern has a forward lift that, together with its
inverse, transfers ball points. -/
def HasTorusTransfer (C : Chart k κ) : Prop :=
  ∀ q : Fin (G.m + 1) → Option (Fin N), ∃ g : Ω ≃+* Ω,
    G.IsTorusLift q true g ∧ G.TransfersBalls C g ∧ G.TransfersBalls C g.symm

variable {G}

/-- The inverse of a forward lift is a backward lift. -/
theorem IsTorusLift.symm (ha : ∀ l, absVal (1 + a l) = 1)
    {q : Fin (G.m + 1) → Option (Fin N)} {g : Ω ≃+* Ω} (hg : G.IsTorusLift q true g) :
    G.IsTorusLift q false g.symm := by
  obtain ⟨hiso, hK, ha', hs, hub⟩ := hg
  refine ⟨hiso.symm, fun f hf => (g.symm_apply_eq).2 (hK f hf).symm,
    fun i => (g.symm_apply_eq).2 (ha' i).symm, fun i => (g.symm_apply_eq).2 (hs i).symm,
    fun i => ?_⟩
  have h1 := torusMult_mul_torusMult_not ha q true i
  rw [Bool.not_true] at h1
  rw [g.symm_apply_eq, map_mul, hub i, map_torusMult ha' false, mul_assoc, h1, mul_one]

/-! ### The bounds of the ball criterion from a transfer -/

variable {C : Chart k κ}

/-- **Bounds from a transfer.** An isometry `g` that transfers ball points keeps, at every ball
point `π` of `H(C, a)`, the absolute value of each monomial `μ` of `C` in the ring of `C₁` with
`(u, b)` adjoined, met with the ring of `C`, and bounds by `|μ|` each `m` of that ring with
`m / μ` in the ring of `C`. -/
theorem absVal_map_monomial_of_transfersBalls {L : IntermediateField k Ω}
    (hL : IsRegularLocalChart L C) {g : Ω ≃+* Ω} (hg : IsIsometric g)
    (hgt : G.TransfersBalls C g) {π : chartHenselSubring C a →+* Ω}
    (hπ : IsBallPoint k _ C.z 0 π) :
    (∀ μ ∈ ((R.C₁.ring ⊔ Algebra.adjoin k (Set.range G.ub)) ⊓ C.ring : Subalgebra k Ω),
      IsMonomial C μ → ∀ x : chartHenselSubring C a, (x : Ω) = g μ →
        absVal (π x) = absVal μ) ∧
    ∀ μ ∈ ((R.C₁.ring ⊔ Algebra.adjoin k (Set.range G.ub)) ⊓ C.ring : Subalgebra k Ω),
      IsMonomial C μ →
      ∀ m ∈ ((R.C₁.ring ⊔ Algebra.adjoin k (Set.range G.ub)) ⊓ C.ring : Subalgebra k Ω),
        m / μ ∈ C.ring → ∀ x : chartHenselSubring C a, (x : Ω) = g m →
          absVal (π x) ≤ absVal μ := by
  obtain ⟨π'', hπ'', hcomm⟩ := hgt π hπ
  have hmono : ∀ μ (hμ : μ ∈ C.ring), IsMonomial C μ →
      absVal (π'' ⟨μ, le_hensClosure C.ring.toSubring hμ⟩) = absVal μ := fun μ hμ hμm =>
    IsBallPoint.absVal_map_of_isMonomial hL (le_hensClosure _) hπ''
      (μ := ⟨μ, le_hensClosure C.ring.toSubring hμ⟩) hμm
  refine ⟨fun μ hμ hμm x hx => ?_, fun μ hμ hμm m hm hq x hx => ?_⟩
  · obtain ⟨hμ₁, hμC⟩ := Algebra.mem_inf.1 hμ
    rw [hcomm μ hμ₁ x ⟨μ, le_hensClosure C.ring.toSubring hμC⟩ hx rfl]
    exact (hg _).trans (hmono μ hμC hμm)
  · have hμC := (Algebra.mem_inf.1 hμ).2
    have hμ0 : μ ≠ 0 := by
      obtain ⟨e, ⟨-, he0, -⟩, n, rfl⟩ := hμm
      exact mul_ne_zero he0
        (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hL.z_ne_zero i))
    let yμ : hensClosure C.ring.toSubring := ⟨μ, le_hensClosure C.ring.toSubring hμC⟩
    let yq : hensClosure C.ring.toSubring := ⟨m / μ, le_hensClosure C.ring.toSubring hq⟩
    have hy : ((yμ * yq : hensClosure C.ring.toSubring) : Ω) = m := by
      change μ * (m / μ) = m
      field_simp
    rw [hcomm m (Algebra.mem_inf.1 hm).1 x (yμ * yq) hx hy, hg, map_mul, map_mul]
    calc absVal (π'' yμ) * absVal (π'' yq) ≤ absVal μ * 1 :=
          mul_le_mul' (hmono μ hμC hμm).le
            (hπ''.absVal_map_le_one (hL.model.absVal_le_one hq))
      _ = absVal μ := mul_one _

/-! ### Torus moves through their lifts -/

variable (G) in
open scoped Classical in
/-- The pattern of a torus move: `none` where it fixes `ub i`, else an `l` with
`g (ub i) = ub i * (1 + a l)`. -/
def torusPattern {g : Ω ≃+* Ω} (hg : IsTorusMove K G.ub a g) :
    Fin (G.m + 1) → Option (Fin N) :=
  fun i => if h : g (G.ub i) = G.ub i then none
    else some (Classical.choose ((hg.2.2.2 i).resolve_left h))

/-- A torus move and a forward lift of its pattern agree on each `ub i`. -/
theorem map_ub_eq_of_isTorusLift {g g' : Ω ≃+* Ω} (hg : IsTorusMove K G.ub a g)
    (hg' : G.IsTorusLift (G.torusPattern hg) true g') (i : Fin (G.m + 1)) :
    g (G.ub i) = g' (G.ub i) := by
  rw [hg'.2.2.2.2 i]
  by_cases h : g (G.ub i) = G.ub i
  · rw [torusMult_of_eq_none true (by simp [torusPattern, h]), mul_one, h]
  · rw [torusMult_true_of_eq_some (l := Classical.choose ((hg.2.2.2 i).resolve_left h))
      (by simp [torusPattern, h])]
    exact Classical.choose_spec ((hg.2.2.2 i).resolve_left h)

/-- A torus move and a forward lift of its pattern agree on `K(u, b)(a)`. -/
theorem eqOn_adjoinTuple_of_isTorusLift {g g' : Ω ≃+* Ω} (hg : IsTorusMove K G.ub a g)
    (hg' : G.IsTorusLift (G.torusPattern hg) true g') :
    ∀ x ∈ adjoinTuple (adjoinTuple K G.ub) a, g x = g' x :=
  ringEquiv_eqOn_adjoinTuple
    (fun f => ringEquiv_eqOn_adjoinTuple
      (fun f => (hg.2.2.1 f f.2).trans (hg'.2.1 f f.2).symm)
      (map_ub_eq_of_isTorusLift hg hg') f f.2)
    fun i => (hg.2.1 i).trans (hg'.2.2.1 i).symm

/-- **Torus moves from their lifts.** If every pattern has a forward lift stable at the
monomial chart `C` of `K(u, b)`, every torus move along `(u, b)` is stable at `C`. -/
theorem isStableAt_of_isTorusMove_of_lifts (hC : IsMonomialChart (adjoinTuple K G.ub) C)
    (ha : ∀ i, absVal (a i) ≤ 1)
    (hlift : ∀ q, ∃ g', G.IsTorusLift q true g' ∧ IsStableAt C a g')
    {g : Ω ≃+* Ω} (hg : IsTorusMove K G.ub a g) : IsStableAt C a g := by
  obtain ⟨g', hg', hs⟩ := hlift (G.torusPattern hg)
  exact IsStableAt.congr_of_eqOn_adjoinTuple hC ha hg.1 hg'.1
    (eqOn_adjoinTuple_of_isTorusLift hg hg') hs

end LaterGauss

end Descent

end

end Singularity.Charts
