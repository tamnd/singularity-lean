/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicMatroid
import Singularity.Flows.Proof.Spectrum.Dense
import Singularity.Valuation.T1CompleteCase
import Singularity.Valuation.T3ClosureAction

/-!
# Algebraic and metric closures of subfields

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Connectedness of tensor spectra is carried over larger and larger subfields that
are algebraically closed and complete. This file gives the two closures used for that.

The first is algebraic. The elements of `M` algebraic over `K(A)` form the intermediate field
`Singularity.Dimension.closureField K A`. It is algebraically closed when `M` is: a root in `M`
of a polynomial over it is algebraic over it, hence algebraic over `K(A)`, since the closure
over the closure field of the empty set is the closure of `A`
(`Singularity.Dimension.closure_closureField`).

The second is metric. For a valuation `w` on `M` and an intermediate field `L`, the limits of
points of `L` form an intermediate field `limitField w L`, with the points of
`Singularity.T3ClosureAction.approxClosure`. It is sequentially complete when `M` is, and it
has connected tensor spectra when `L` has, as `L` is dense in it. It is algebraically closed
when `L` and `M` are. Let `α ∈ M` be a root of a monic polynomial over the limit field, and
move its coefficients to nearby points of `L`. The new polynomial has a root `β` near `α`
(`Singularity.T1CompleteCase.exists_root_valuation_sub_lt`), and `β ∈ L`, as `β` is algebraic
over `L`. So `α` is a limit of points of `L`.

## Main definitions

* `Singularity.Spectrum.limitField`: the limits of points of `L`, as an intermediate field.

## Main results

* `Singularity.Spectrum.isAlgClosed_closureField`: the relative algebraic closure is
  algebraically closed.
* `Singularity.Spectrum.IsConnectedSpectrum.of_le`: connected spectra pass to a smaller
  intermediate field.
* `Singularity.Spectrum.isConnectedSpectrum_limitField`: connected spectra pass to the limits.
* `Singularity.Spectrum.isSequentiallyComplete_limitField`: the limits form a complete field.
* `Singularity.Spectrum.isAlgClosed_limitField`: the limits of an algebraically closed field
  form an algebraically closed field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial Singularity.T3ClosureAction

universe u

namespace Singularity.Spectrum

section Algebraic

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The relative algebraic closure is algebraically closed.** If `M` is algebraically
closed, then so is the field of the elements of `M` algebraic over `K(A)`. -/
theorem isAlgClosed_closureField [IsAlgClosed M] (A : Set M) :
    IsAlgClosed (Dimension.closureField K A) := by
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  have hdeg : (p.map (algebraMap (Dimension.closureField K A) M)).degree ≠ 0 := by
    rw [degree_map]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  have halg : IsAlgebraic (Dimension.closureField K A) x :=
    ⟨p, hmon.ne_zero, by rw [aeval_def, eval₂_eq_eval_map]; exact hx.eq_zero⟩
  have hmem : x ∈ Dimension.closureField K A := by
    rw [← SetLike.mem_coe, Dimension.coe_closureField, ← Set.union_empty A,
      ← Dimension.closure_closureField, Dimension.mem_closure_algebraicMatroid_iff]
    exact halg.extendScalars (algebraMap (Dimension.closureField K A)
      (Algebra.adjoin (Dimension.closureField K A) (∅ : Set M))).injective
  refine ⟨⟨x, hmem⟩, (algebraMap (Dimension.closureField K A) M).injective ?_⟩
  rw [map_zero, ← eval₂_at_apply, ← eval_map]
  exact hx.eq_zero

end Algebraic

section Limit

variable {K M : Type u} [Field K] [Field M] [Algebra K M] (w : Valuation M ℝ≥0)

/-- **The limit field.** The elements of `M` that are limits for `w` of points of the
intermediate field `L`, as an intermediate field of `M / K`. Its points are those of
`Singularity.T3ClosureAction.approxClosure`. -/
def limitField (L : IntermediateField K M) : IntermediateField K M :=
  (approxClosure w L.toSubfield).toIntermediateField fun c =>
    le_approxClosure w _ (L.algebraMap_mem c)

variable {w}

/-- An element lies in the limit field of `L` when it is a limit of points of `L`. -/
theorem mem_limitField {L : IntermediateField K M} {y : M} :
    y ∈ limitField w L ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ L, w (y - c) < ε :=
  Iff.rfl

/-- Each point of `L` lies in the limit field of `L`. -/
theorem le_limitField (L : IntermediateField K M) : L ≤ limitField w L :=
  fun _ hy => le_approxClosure w L.toSubfield hy

/-- **Connected spectra pass to a smaller field.** Under amalgamation of valued fields, if `L'`
has connected tensor spectra, then so has each smaller intermediate field `L`. -/
theorem IsConnectedSpectrum.of_le (ham : ValuedAmalgamation.{u}) {L L' : IntermediateField K M}
    (hle : L ≤ L') (h : IsConnectedSpectrum K L' (w.comap (algebraMap L' M))) :
    IsConnectedSpectrum K L (w.comap (algebraMap L M)) :=
  IsConnectedSpectrum.of_isometry ham (IntermediateField.inclusion hle) (fun _ => rfl) h

/-- **Connected spectra pass to the limits.** Under amalgamation of valued fields, if `L` has
connected tensor spectra, then so has its limit field, in which `L` is dense. -/
theorem isConnectedSpectrum_limitField (ham : ValuedAmalgamation.{u})
    {L : IntermediateField K M} (h : IsConnectedSpectrum K L (w.comap (algebraMap L M))) :
    IsConnectedSpectrum K (limitField w L) (w.comap (algebraMap (limitField w L) M)) := by
  refine IsConnectedSpectrum.of_dense ham (IntermediateField.inclusion (le_limitField (w := w) L))
    (fun _ => rfl) (fun l ε hε => ?_) h
  obtain ⟨c, hc, hlt⟩ := mem_limitField.1 l.2 ε hε
  exact ⟨⟨c, hc⟩, hlt⟩

/-- **The limit field is complete.** If `M` is sequentially complete for `w`, then so is the
limit field of `L`. -/
theorem isSequentiallyComplete_limitField (hw : IsSequentiallyComplete w)
    (L : IntermediateField K M) :
    IsSequentiallyComplete (w.comap (algebraMap (limitField w L) M)) := by
  intro a ha
  obtain ⟨x, hx⟩ := isSequentiallyComplete_approxClosure w hw L.toSubfield
    (fun n => ⟨a n, (a n).2⟩) fun ε hε => by
      obtain ⟨N, hN⟩ := ha ε hε
      exact ⟨N, fun i j hi hj => by simpa using hN i j hi hj⟩
  refine ⟨⟨x, x.2⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun i hi => by simpa using hN i hi⟩

/-- **The limits of an algebraically closed field.** If `M` and `L` are algebraically closed,
then so is the limit field of `L`. A root `α` of a monic polynomial over it is near a root `β`
of a nearby polynomial over `L`, and `β ∈ L`. -/
theorem isAlgClosed_limitField [IsAlgClosed M] (L : IntermediateField K M) [IsAlgClosed L] :
    IsAlgClosed (limitField w L) := by
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  obtain ⟨P, hP⟩ : ∃ P : M[X], P = p.map (algebraMap (limitField w L) M) := ⟨_, rfl⟩
  have hPmon : P.Monic := by
    rw [hP]
    exact hmon.map _
  have hdeg : P.degree ≠ 0 := by
    rw [hP, degree_map]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨_, rfl⟩
  have hmem : α ∈ limitField w L := by
    refine mem_limitField.2 fun γ hγ => ?_
    have hB : 0 < max 1 (w α) ^ d := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) d
    have hε : 0 < γ ^ d / max 1 (w α) ^ d := div_pos (pow_pos hγ d) hB
    have happ : ∀ i, ∃ c ∈ L, w (P.coeff i - c) < γ ^ d / max 1 (w α) ^ d := fun i => by
      rw [hP, coeff_map]
      exact mem_limitField.1 (p.coeff i).2 _ hε
    choose b hbL hb using happ
    have hbα : ∀ i : Fin d, w ((b i - P.coeff i) * α ^ (i : ℕ)) < γ ^ d := fun i => by
      have hpow : w α ^ (i : ℕ) ≤ max 1 (w α) ^ d :=
        (pow_le_pow_left₀ zero_le (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) i.2.le)
      rw [map_mul, map_pow, Valuation.map_sub_swap]
      calc w (P.coeff i - b i) * w α ^ (i : ℕ) ≤ w (P.coeff i - b i) * max 1 (w α) ^ d :=
            mul_le_mul_of_nonneg_left hpow zero_le
        _ < γ ^ d / max 1 (w α) ^ d * max 1 (w α) ^ d := mul_lt_mul_of_pos_right (hb i) hB
        _ = γ ^ d := div_mul_cancel₀ _ hB.ne'
    obtain ⟨β, hβ, hαβ⟩ := T1CompleteCase.exists_root_valuation_sub_lt w hPmon hd hα.eq_zero
      hγ.ne' (fun i : Fin d => b i) hbα
    obtain ⟨q, hq⟩ : ∃ q : L[X], q = X ^ d + ∑ i : Fin d, C (⟨b i, hbL i⟩ : L) * X ^ (i : ℕ) :=
      ⟨_, rfl⟩
    have hq0 : q ≠ 0 := by
      rw [hq]
      exact (monic_X_pow_add (degree_sum_fin_lt _)).ne_zero
    have hmap : q.map (algebraMap L M) = X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ) := by
      rw [hq]
      simp [Polynomial.map_sum]
    have halg : IsAlgebraic L β := ⟨q, hq0, by rw [aeval_def, eval₂_eq_eval_map, hmap]; exact hβ⟩
    obtain ⟨y, hy⟩ := mem_range_of_isAlgebraic halg
    refine ⟨β, ?_, hαβ⟩
    rw [← hy]
    exact y.2
  refine ⟨⟨α, hmem⟩, (algebraMap (limitField w L) M).injective ?_⟩
  rw [map_zero, ← eval₂_at_apply, ← eval_map, ← hP]
  exact hα.eq_zero

end Limit

end Singularity.Spectrum
