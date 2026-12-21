/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisEnrichAxisData
import Singularity.Charts.Proof.TightFlatPin

/-!
# The merge: a conclusion of the enriched configuration gives a conclusion of the configuration

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). Let `X` be a configuration, `E`
an enrichment of `X` by the new variables `b` (`Charts.Enrichment`) and `X⁺` the enriched
configuration (`Charts.Enrichment.toConfiguration`). A conclusion `S` of `X⁺`, with new variables
`u` over `K(b)`, gives a conclusion of `X` (`Charts.Enrichment.merge`) with new variables `(b, u)`.

## The proof

The field of `S` is `K(b)(u) = K(b, u)`, so the data of `S` can be read over `K` with the new
variables `(b, u)` (`Charts.Enrichment.field_conclusion`).

* The radii are the radii of the formal flows for `b` and those of `S` for `u`, and `α_l` is
  rescaled by the variable of `S`. The chart is that of `S`.
* The flows are the old block of the flows of `S`. They agree with `g_t` on `K`, since the old block
  of `X⁺` does, and they fix `b`, since the old block of `X⁺` does.
* The torus flow of `b_l` is the flow of `S` at the torus block of `l`, and the torus flows of `u`
  are those of `S`.
* The extensions of the formal flows are those of `S`, read on `K(b, u)`. On `K` they have the
  coefficients of the `α_l`, since the formal flows of `X⁺` do, and they fix `b` and `u`.
* The model of `X⁺` is `A[b]`, so `A⁺[u] = A[b, u]` and the denominators are those of `S`. Each
  `b_l` lies in the finite set of `X⁺`, so it is adapted to the chart.
* A formal flow of `X⁺` that is norm-nonincreasing at `s` restricts to `K`, so the radius clause
  of `S` gives that of `X`.

## Main definitions and results

* `Charts.Enrichment.merge`: the conclusion of `X` from a conclusion of `X⁺`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Enrichment

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {X : Configuration k κ} {n : ℕ}
  (E : Enrichment G X) (hind : AlgebraicIndependent X.field E.b)

/-- The new variables lie in the field of `X⁺`. -/
theorem b_mem_field_toConfiguration (l : Fin X.m) : E.b l ∈ (E.toConfiguration hind).field := by
  rw [field_toConfiguration]
  exact mem_adjoinTuple _ _ l

/-- The flows of the old block of `X⁺`. -/
theorem g_toConfiguration_old (t : Fin X.q) (x : Ω) :
    (E.toConfiguration hind).g (Fin.castAdd (X.m + X.m) t) x = E.gOld t x := by
  show Fin.append E.gOld (Fin.append E.gAx E.gTor) (Fin.castAdd (X.m + X.m) t) x = _
  rw [Fin.append_left]

/-- The flows of the torus block of `X⁺`. -/
theorem g_toConfiguration_tor (l : Fin X.m) (x : Ω) :
    (E.toConfiguration hind).g (Fin.natAdd X.q (Fin.natAdd X.m l)) x = E.gTor l x := by
  show Fin.append E.gOld (Fin.append E.gAx E.gTor) (Fin.natAdd X.q (Fin.natAdd X.m l)) x = _
  rw [Fin.append_right, Fin.append_right]

/-- The formal flows of `X⁺` have the caps of those of `X`. -/
theorem cap_toConfiguration (l : Fin X.m) :
    ((E.toConfiguration hind).α l).cap = (X.α l).cap :=
  (FormalFlow.cap_cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b)
    ((X.α l).extendTuple hind)).trans ((X.α l).extendsTo_extendTuple hind).cap_eq

/-- A formal flow of `X⁺` that is norm-nonincreasing at `s` gives one of `X`. -/
theorem isNormNonincreasingAt_of_toConfiguration (l : Fin X.m) {s : ℝ≥0}
    (h : IsNormNonincreasingAt (E.toConfiguration hind).field
      ((E.toConfiguration hind).α l).toAlgHom s) :
    IsNormNonincreasingAt X.field (X.α l).toAlgHom s := fun f e => by
  have hf : absVal (seriesCoeff (E.toConfiguration hind).field
      ((E.toConfiguration hind).α l).toAlgHom e (f : Ω)) * s ^ e ≤ absVal (f : Ω) :=
    h ⟨f, E.le_field_toConfiguration hind f.2⟩ e
  rwa [E.seriesCoeff_toConfiguration hind l f.2 e] at hf

/-- A ring map `L → L⟦X⟧`, read on `L'` through the isomorphism of the fields given by `L = L'`. -/
private def transportSeries {L L' : IntermediateField k Ω} (h : L = L') (β : L →+* PowerSeries L) :
    L' →+* PowerSeries L' :=
  (PowerSeries.map (IntermediateField.equivOfEq h).toRingEquiv.toRingHom).comp
    (β.comp (IntermediateField.equivOfEq h).symm.toRingEquiv.toRingHom)

private theorem seriesCoeff_transportSeries {L L' : IntermediateField k Ω} (h : L = L')
    (β : L →+* PowerSeries L) (e : ℕ) (f : Ω) :
    seriesCoeff L' (transportSeries h β) e f = seriesCoeff L β e f := by
  subst h
  rfl

/-- The field of a conclusion of `X⁺` with new variables `u` is `K(b, u)`. -/
theorem field_conclusion (S : (E.toConfiguration hind).Conclusion) :
    S.field = adjoinTuple X.field (Fin.append E.b S.u) := by
  rw [Configuration.Conclusion.field, field_toConfiguration, adjoinTuple_adjoinTuple_append]

/-- **The merge.** A conclusion `S` of `X⁺` with new variables `u` gives a candidate conclusion of
`X` with new variables `(b, u)`: the radii of the formal flows and those of `S`, the variables
of `S` for the formal flows, the chart of `S`, the old block of the flows of `S`, the flows of `S`
at the torus block for `b` and the torus flows of `S` for `u`, and the extensions of `S`. -/
def merge (S : (E.toConfiguration hind).Conclusion) : X.Conclusion where
  d := X.m + S.d
  u := Fin.append E.b S.u
  c := Fin.append (fun l => (X.α l).radius) S.c
  ℓ l := Fin.natAdd X.m (S.ℓ l)
  C := S.C
  g' t := S.g' (Fin.castAdd (X.m + X.m) t)
  θ := Fin.append (fun l => S.g' (Fin.natAdd X.q (Fin.natAdd X.m l))) S.θ
  α' l := transportSeries (E.field_conclusion hind S) (S.α' l)

/-- The new variables of the merge are `(b, u)`. -/
theorem merge_u (S : (E.toConfiguration hind).Conclusion) :
    (E.merge hind S).u = Fin.append E.b S.u :=
  rfl

end Enrichment

end

end Singularity.Charts
