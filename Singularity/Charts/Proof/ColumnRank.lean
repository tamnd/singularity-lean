/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.HahnComplete
import Singularity.Charts.Proof.FarDistance
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Orbit invariant elements lie in the closure of the algebraic hull

The first step, P2a, of the rank bound in the proof of Statement C (Volume 10, Section 21.3, issue
#1435). Let `Ω` be large over `k` with `κ` algebraically closed, and `M` a subfield of `Ω` with
`trdeg_k M ≤ ℵ₀`. An element `s` of `Ω` fixed by every isometric automorphism of `Ω` that fixes
`M` has distance `0` from the algebraic hull `M^alg` of `M` in `Ω`.

## Main definitions

* `Charts.algHull E`: the elements of `Ω` algebraic over `E`, as a subfield over `k`.
* `Charts.sepRadius E z i`: the separation radius `dist(z_i, E(z_j : j ≠ i)^alg)` of the axis `i`.

## Main results

* `Charts.distance_algHull_eq_zero_of_forall_isIsometric`: P2a.

## The proof

Suppose that `δ = dist(s, M^alg) > 0` and take `η = t^r` with `0 < |η| < δ`. Then `s` is
transcendental over `M^alg`, since an algebraic `s` would lie in `M^alg`. Every root of a
non-zero polynomial `P` over `M^alg` lies in `M^alg`, hence at distance at least `δ` from `s`, so
`|P(s + η)| = |P(s)|`. Hence `M^alg(s) → Ω`, `s ↦ s + η`, fixing `M^alg`, is an isometric
embedding. Its domain has transcendence degree `trdeg_k M + 1 ≤ ℵ₀`, so largeness extends it to
an isometric automorphism of `Ω`. That automorphism fixes `M` and moves `s`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The algebraic hull `E^alg` of `E` in `Ω`: the elements of `Ω` algebraic over `E`, as a
subfield over `k`. -/
noncomputable def algHull (E : IntermediateField k (HahnSeries ℝ κ)) :
    IntermediateField k (HahnSeries ℝ κ) :=
  (algebraicClosure E (HahnSeries ℝ κ)).restrictScalars k

/-- The separation radius `ρ_i = dist(z_i, E(z_j : j ≠ i)^alg)` of the axis `i` over `E`. -/
noncomputable def sepRadius (E : IntermediateField k (HahnSeries ℝ κ)) {e : ℕ}
    (z : Fin e → HahnSeries ℝ κ) (i : Fin e) : ℝ≥0 :=
  distance (algHull (adjoinTuple E fun j : {j : Fin e // j ≠ i} => z j)) (z i)

variable {E : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}

/-- An element lies in `E^alg` exactly when it is algebraic over `E`. -/
theorem mem_algHull : x ∈ algHull E ↔ IsAlgebraic E x := by
  rw [algHull, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

/-- The field `E` lies in its algebraic hull. -/
theorem le_algHull (E : IntermediateField k (HahnSeries ℝ κ)) : E ≤ algHull E :=
  fun x hx => mem_algHull.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))

/-- An element algebraic over `E^alg` is algebraic over `E`. -/
theorem isAlgebraic_of_isAlgebraic_algHull (hx : IsAlgebraic (algHull E) x) : IsAlgebraic E x :=
  isAlgebraic_trans (le_algHull E) (fun _ hy => mem_algHull.1 hy) hx

/-- The algebraic hull is relatively algebraically closed in `Ω`. -/
theorem mem_algHull_of_isAlgebraic (hx : IsAlgebraic (algHull E) x) : x ∈ algHull E :=
  mem_algHull.2 (isAlgebraic_of_isAlgebraic_algHull hx)

/-- The algebraic hull of `E^alg` is `E^alg`. -/
theorem algHull_algHull (E : IntermediateField k (HahnSeries ℝ κ)) :
    algHull (algHull E) = algHull E :=
  le_antisymm (fun _ hx => mem_algHull_of_isAlgebraic (mem_algHull.1 hx)) (le_algHull _)

/-- The algebraic hull is monotone. -/
theorem algHull_mono {E F : IntermediateField k (HahnSeries ℝ κ)} (h : E ≤ F) :
    algHull E ≤ algHull F :=
  fun _ hx => mem_algHull.2 (isAlgebraic_of_le h (mem_algHull.1 hx))

/-- The distance from a subfield to one of its elements is `0`. -/
theorem distance_eq_zero_of_mem {L : IntermediateField k (HahnSeries ℝ κ)} (hx : x ∈ L) :
    distance L x = 0 :=
  le_antisymm (by simpa using distance_le (U := x) hx) zero_le

/-- A polynomial over `E^alg` keeps its absolute value when `ω` moves to `φ`, if `φ` is closer to
`ω` than the distance `dist(ω, E^alg)`. -/
theorem absVal_aeval_eq_of_lt_distance [IsAlgClosed κ] {ω φ : HahnSeries ℝ κ}
    (h : absVal (ω - φ) < distance (algHull E) ω) (p : Polynomial (algHull E)) :
    absVal (Polynomial.aeval φ p) = absVal (Polynomial.aeval ω p) := by
  by_cases hp : p = 0
  · simp [hp]
  have hlt := absVal_aeval_sub_lt_of_far (fun ψ hψ =>
    h.trans_le (distance_le (mem_algHull_of_isAlgebraic hψ))) hp
  rw [show Polynomial.aeval φ p = Polynomial.aeval ω p +
    (Polynomial.aeval φ p - Polynomial.aeval ω p) by ring]
  exact Valuation.map_add_eq_of_lt_left _ hlt

/-- **P2a.** Let `Ω` be large over `k` with `κ` algebraically closed, and `M` a subfield with
`trdeg_k M ≤ ℵ₀`. An element `s` fixed by every isometric automorphism of `Ω` that fixes `M`
pointwise has distance `0` from `M^alg`. -/
theorem distance_algHull_eq_zero_of_forall_isIsometric [IsAlgClosed κ] (hk : IsLarge k κ)
    {M : IntermediateField k (HahnSeries ℝ κ)} (hM : Algebra.trdeg k M ≤ Cardinal.aleph0)
    {s : HahnSeries ℝ κ}
    (hs : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ f ∈ M, σ f = f) →
      σ s = s) :
    distance (algHull M) s = 0 := by
  set A := algHull M
  by_contra hδ
  obtain ⟨r, hr⟩ := exists_absVal_single_lt (κ := κ) (pos_iff_ne_zero.2 hδ)
  set η : HahnSeries ℝ κ := HahnSeries.single r 1
  have hη0 : η ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hsη : absVal (s - (s + η)) < distance A s := by
    rwa [sub_add_cancel_left, Valuation.map_neg]
  have htr : Transcendental A s := fun h => hδ (distance_eq_zero_of_mem
    (mem_algHull_of_isAlgebraic h))
  have hind : AlgebraicIndependent A fun _ : Unit => s := algebraicIndependent_unique_type_iff.2 htr
  -- A polynomial in one variable over `A`, read as a polynomial over `A` in the variable `T`.
  have hval : ∀ (P : MvPolynomial Unit A) (a : HahnSeries ℝ κ),
      MvPolynomial.aeval (fun _ : Unit => a) P =
        Polynomial.aeval a (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial A)) P) := by
    intro P a
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  obtain ⟨τ, hτiso, hτA, hτs⟩ := exists_isIsometricEmbedding_adjoinTuple_of_algebraicIndependent
    (σ := algebraMap A (HahnSeries ℝ κ)) (a' := fun _ : Unit => s + η) hind fun P => by
      rw [← MvPolynomial.aeval_def, hval, hval]
      exact absVal_aeval_eq_of_lt_distance hsη _
  have htrdeg : Algebra.trdeg k (adjoinTuple A fun _ : Unit => s) ≤ Cardinal.aleph0 := by
    change Algebra.trdeg k (adjoinOne A s) ≤ _
    rw [trdeg_adjoinOne_of_transcendental htr,
      trdeg_eq_of_isAlgebraic (le_algHull M) fun _ hy => mem_algHull.1 hy]
    exact Cardinal.add_le_aleph0.2 ⟨hM, Cardinal.one_lt_aleph0.le⟩
  obtain ⟨g, hgiso, hg⟩ := (hk _ htrdeg).1 τ hτiso
  have hgM : ∀ f ∈ M, g f = f := fun f hf =>
    (hg ⟨f, IntermediateField.subset_adjoin k _ (Or.inl (le_algHull M hf))⟩).trans
      (hτA ⟨f, le_algHull M hf⟩)
  have hgs : g s = s + η :=
    (hg ⟨s, IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩)⟩).trans (hτs ())
  have h := hs g hgiso hgM
  rw [hgs, add_eq_left] at h
  exact hη0 h

end Singularity.Charts
