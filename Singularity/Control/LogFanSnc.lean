/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogFanResolution
import Singularity.Scheme.SncLogRegularScheme

/-!
# Log fans at snc points

Pieces of the stable log resolution (item P6 step 1 of Statement P, the analogue of Lemma 11.3) about the toric step of Theorem 12.1.3 of Volume 10 at the points where the boundary is snc.

## Main results

* `Singularity.LogFanData.stalkMono_mem_nonZeroDivisors`: the monomials of a log fan are non-zero-divisors of the local rings.
* `Singularity.LogFanData.span_stalkMono_eq_span_singleton`: if one exponent `q_i` of a cell divides the others, `q_j - q_i ∈ M`, then the monomials of the exponents generate the principal ideal of `e^{q_i}`.
* `Singularity.isIso_morphismRestrict_of_not_nonempty`: every morphism is an isomorphism over the empty open set.
* `Singularity.isSncAt_stalkIdeal_vanishingIdeal_support_iff`: the support of `π` is snc at `x` exactly when `𝒪_x` is regular and the radical of the stalk of `π` is the ideal of an snc divisor.
* `Singularity.exists_logChart_free_iff_isSncAt_vanishingIdeal`: so exactly when the stalk of `π` at `x` has a log chart with a free monoid (Proposition 6.3.4, `Singularity.exists_logChart_free_iff`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section LogFan

variable {W : Scheme.{u}} {π : W.IdealSheafData} (D : LogFanData W π)

/-- The monomials `e_z^a` of a log fan are non-zero-divisors of `𝒪_{W,z}`. -/
theorem LogFanData.stalkMono_mem_nonZeroDivisors (z : W) (a : D.K.monoid (D.cell z)) :
    D.stalkMono z a ∈ nonZeroDivisors (W.presheaf.stalk z) :=
  (D.stalkChart z).mono_mem a

/-- If one exponent `q_i` of the cell of `z` divides the others, `q_j - q_i ∈ M_{t(z)}` for all `j`, then the monomials `e_z^{q_j}` generate the principal ideal of `e_z^{q_i}`: each `e_z^{q_j} = e_z^{q_i} e_z^{q_j - q_i}`. -/
theorem LogFanData.span_stalkMono_eq_span_singleton (z : W) {n : ℕ}
    (q : Fin n → D.K.monoid (D.cell z)) {i : Fin n}
    (hi : ∀ j, (q j : Fin (D.K.rank (D.cell z)) → ℤ) - q i ∈ D.K.monoid (D.cell z)) :
    Ideal.span (Set.range fun j => D.stalkMono z (q j)) = Ideal.span {D.stalkMono z (q i)} := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (Set.singleton_subset_iff.2 ⟨i, rfl⟩))
  rintro _ ⟨j, rfl⟩
  obtain ⟨d, e⟩ : ∃ d, q j = q i + d := ⟨⟨_, hi j⟩, Subtype.ext (by simp)⟩
  change D.stalkMono z (q j) ∈ Ideal.span {D.stalkMono z (q i)}
  rw [e]
  simp only [LogFanData.stalkMono, ofAdd_add, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end LogFan

/-- Every morphism is an isomorphism over an empty open set. -/
theorem isIso_morphismRestrict_of_not_nonempty {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : ¬ (U : Set Y).Nonempty) : IsIso (f ∣_ U) := by
  have : IsEmpty U.toScheme := ⟨fun x => hU ⟨x.1, x.2⟩⟩
  infer_instance

section Snc

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (π : X.IdealSheafData) (x : X)

/-- The support of `π` is snc at `x` exactly when `𝒪_{X,x}` is regular and the radical of the stalk of `π` is the ideal of an snc divisor: the vanishing ideal of the support of `π` is the radical of `π`, whose stalk is the radical of the stalk, and a local ring with a regular system of parameters is regular. -/
theorem isSncAt_stalkIdeal_vanishingIdeal_support_iff :
    IsSncAt (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal π.support) x) ↔
      IsRegularLocalRing (X.presheaf.stalk x) ∧ IsSncAt (stalkIdeal π x).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support, Fan.stalkIdeal_radical]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  obtain ⟨s, hs, -⟩ := h
  exact isRegularLocalRing_of_isRegularSystemOfParameters hs

/-- The stalk of `π` at `x` has a log chart with a free monoid exactly when the support of `π` is snc at `x` (Proposition 6.3.4, `exists_logChart_free_iff`). -/
theorem exists_logChart_free_iff_isSncAt_vanishingIdeal :
    (∃ C : LogChart (X.presheaf.stalk x) (stalkIdeal π x),
      Nonempty (C.monoid ≃+ (Fin C.rank → ℕ))) ↔
      IsSncAt (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal π.support) x) :=
  exists_logChart_free_iff.trans (isSncAt_stalkIdeal_vanishingIdeal_support_iff π x).symm

end Snc

end Singularity
