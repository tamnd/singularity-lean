/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisEnrichAxisData
import Singularity.Charts.Proof.ConclusionAt
import Singularity.Charts.Proof.TightFlatPin

/-!
# The merge: a conclusion of the enriched configuration gives a conclusion of the configuration

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). Let `X` be a configuration, `E`
an enrichment of `X` by the new variables `b` (`Charts.Enrichment`) and `X⁺` the enriched
configuration (`Charts.Enrichment.toConfiguration`). A conclusion `S` of `X⁺`, with new variables
`u` over `K(b)`, gives a conclusion of `X` (`Charts.Enrichment.merge`) with new variables `(b, u)`.

The merge at a set `τ` of formal flows (`Charts.Enrichment.mergeAt`), such as the tight ones,
rescales `α_l` by `b_l` for `l` in `τ` (`Charts.Configuration.Conclusion.IsConclusionAt`).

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
* The clauses that do not involve a formal flow do not depend on the rescaling, so they hold for
  the merge at `τ` as for the merge. For `l` in `τ`, the variable of `α_l` is `b_l` and its radius
  is the radius of `α_l`, and the clauses for `α_l` are those of `S` at `b_l`.

## Main definitions and results

* `Charts.Enrichment.merge`: the conclusion of `X` from a conclusion of `X⁺`.
* `Charts.Enrichment.isConclusion_merge`: it is a conclusion.
* `Charts.Enrichment.mergeAt`, `Charts.Enrichment.isConclusionAt_mergeAt`: the merge with the
  formal flows of a set `τ` rescaled by their new variables, and it is a conclusion.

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

/-- **The merge at `τ`.** The merge, with the formal flow `α_l` rescaled by its new variable `b_l`
for `l` in `τ`, and by the variable of `S` for the other `l`. -/
def mergeAt (S : (E.toConfiguration hind).Conclusion) (τ : Fin X.m → Prop) [DecidablePred τ] :
    X.Conclusion :=
  { E.merge hind S with ℓ := fun l => if τ l then Fin.castAdd S.d l else Fin.natAdd X.m (S.ℓ l) }

/-- The merge at `τ` rescales `α_l` by `b_l` for `l` in `τ` and by the variable of `S` otherwise. -/
theorem mergeAt_u_ℓ (S : (E.toConfiguration hind).Conclusion) (τ : Fin X.m → Prop)
    [DecidablePred τ] (l : Fin X.m) :
    (E.mergeAt hind S τ).u ((E.mergeAt hind S τ).ℓ l) = if τ l then E.b l else S.u (S.ℓ l) := by
  show Fin.append E.b S.u (if τ l then Fin.castAdd S.d l else Fin.natAdd X.m (S.ℓ l)) = _
  by_cases h : τ l
  · rw [ite_eq_left h, ite_eq_left h, Fin.append_left]
  · rw [ite_eq_right h, ite_eq_right h, Fin.append_right]

/-- The radius of the variable of `α_l` in the merge at `τ`: the radius of `α_l` for `l` in `τ`,
and the radius of the variable of `S` otherwise. -/
theorem mergeAt_c_ℓ (S : (E.toConfiguration hind).Conclusion) (τ : Fin X.m → Prop)
    [DecidablePred τ] (l : Fin X.m) :
    (E.mergeAt hind S τ).c ((E.mergeAt hind S τ).ℓ l) =
      if τ l then (X.α l).radius else S.c (S.ℓ l) := by
  show Fin.append (fun l => (X.α l).radius) S.c
    (if τ l then Fin.castAdd S.d l else Fin.natAdd X.m (S.ℓ l)) = _
  by_cases h : τ l
  · rw [ite_eq_left h, ite_eq_left h, Fin.append_left]
  · rw [ite_eq_right h, ite_eq_right h, Fin.append_right]

section merge

variable {E hind} {S : (E.toConfiguration hind).Conclusion} {w : Fin X.m → HahnSeries ℝ κ}
  {r : Fin X.m → ℝ≥0}

private theorem merge_c : (E.merge hind S).c = Fin.append (fun l => (X.α l).radius) S.c :=
  rfl

private theorem merge_ℓ (l : Fin X.m) : (E.merge hind S).ℓ l = Fin.natAdd X.m (S.ℓ l) :=
  rfl

private theorem merge_C : (E.merge hind S).C = S.C :=
  rfl

private theorem merge_g' (t : Fin X.q) :
    (E.merge hind S).g' t = S.g' (Fin.castAdd (X.m + X.m) t) :=
  rfl

private theorem merge_θ :
    (E.merge hind S).θ = Fin.append (fun l => S.g' (Fin.natAdd X.q (Fin.natAdd X.m l))) S.θ :=
  rfl

private theorem merge_field : (E.merge hind S).field = adjoinTuple X.field (Fin.append E.b S.u) :=
  rfl

private theorem merge_seriesCoeff (l : Fin X.m) (e : ℕ) (f : Ω) :
    seriesCoeff (E.merge hind S).field ((E.merge hind S).α' l) e f =
      seriesCoeff S.field (S.α' l) e f :=
  seriesCoeff_transportSeries (E.field_conclusion hind S) (S.α' l) e f

private theorem merge_radius_pos_at (hX : X.IsConfiguration G n) (hS : S.IsConclusionAt G w r)
    (i : Fin (E.merge hind S).d) : 0 < (E.merge hind S).c i := by
  rw [merge_c]
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact hX.radius_pos l
  | right i => rw [Fin.append_right]; exact hS.radius_pos i

private theorem merge_radius_lt_one_at (hS : S.IsConclusionAt G w r) (i : Fin (E.merge hind S).d) :
    (E.merge hind S).c i < 1 := by
  rw [merge_c]
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact (X.α l).radius_lt_one
  | right i => rw [Fin.append_right]; exact hS.radius_lt_one i

private theorem merge_gauss_at (hS : S.IsConclusionAt G w r) :
    IsGaussTuple (adjoinTuple X.field X.a) (E.merge hind S).u (E.merge hind S).c := by
  have hc : adjoinTuple (adjoinTuple X.field X.a) E.b =
      adjoinTuple (adjoinTuple X.field E.b) X.a := by
    rw [adjoinTuple_adjoinTuple, adjoinTuple_adjoinTuple]
    exact adjoinTuple_congr_range (by rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm])
  have hgauss : IsGaussTuple (adjoinTuple (E.toConfiguration hind).field X.a) S.u S.c := hS.gauss
  rw [field_toConfiguration] at hgauss
  rw [merge_u, merge_c]
  exact E.gauss.finAppend (by rw [hc]; exact hgauss)

private theorem merge_chart_at (hS : S.IsConclusionAt G w r) :
    IsMonomialChart (E.merge hind S).field (E.merge hind S).C := by
  rw [merge_field, merge_C, ← E.field_conclusion hind S]
  exact hS.chart

private theorem merge_denominators_at (hS : S.IsConclusionAt G w r) :
    HasMonomialDenominators (E.merge hind S).C
      (Algebra.adjoin k ((X.A : Set Ω) ∪ Set.range (E.merge hind S).u)) := by
  rw [merge_C]
  have hA : Algebra.adjoin k ((X.A : Set Ω) ∪ Set.range (E.merge hind S).u) =
      Algebra.adjoin k (((E.toConfiguration hind).A : Set Ω) ∪ Set.range S.u) := by
    rw [merge_u]
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset ?_ ?_))
      (Algebra.adjoin_le (Set.union_subset ?_ ?_))
    · exact fun x hx => Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
    · rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left l =>
        rw [Fin.append_left]
        exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)))
      | right i => rw [Fin.append_right]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    · refine fun x hx => Algebra.adjoin_le (Set.union_subset ?_ ?_) hx
      · exact fun y hy => Algebra.subset_adjoin (Or.inl hy)
      · rintro _ ⟨l, rfl⟩
        exact Algebra.subset_adjoin (Or.inr ⟨Fin.castAdd S.d l, Fin.append_left _ _ l⟩)
    · rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨Fin.natAdd X.m i, Fin.append_right _ _ i⟩)
  rw [hA]
  exact hS.denominators

private theorem merge_adapted_Ψ_at (hS : S.IsConclusionAt G w r) (ψ : Ω) (hψ : ψ ∈ X.Ψ) :
    IsAdapted (E.merge hind S).C ψ := by
  classical
  rw [merge_C]
  exact hS.adapted_Ψ ψ (Finset.mem_union_left _ hψ)

private theorem merge_adapted_u_at (hS : S.IsConclusionAt G w r) (i : Fin (E.merge hind S).d) :
    IsAdapted (E.merge hind S).C ((E.merge hind S).u i) := by
  classical
  rw [merge_C, merge_u]
  induction i using Fin.addCases with
  | left l =>
    rw [Fin.append_left]
    exact hS.adapted_Ψ _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  | right i => rw [Fin.append_right]; exact hS.adapted_u i

private theorem merge_flow_at (hS : S.IsConclusionAt G w r) (t : Fin X.q) :
    IsGenericFlow G (E.merge hind S).field X.a ((E.merge hind S).g' t) := by
  rw [merge_field, merge_g', ← E.field_conclusion hind S]
  exact hS.flow _

private theorem merge_flow_eq_at (hS : S.IsConclusionAt G w r) (t : Fin X.q) (f : Ω)
    (hf : f ∈ X.field) :
    (E.merge hind S).g' t f = X.g t f := by
  rw [merge_g']
  have hE : f ∈ henselization (adjoinTuple X.field X.a) := by
    rw [← coe_henselizationField]
    exact le_henselizationField _ (le_adjoinTuple _ _ hf)
  exact (hS.flow_eq (Fin.castAdd (X.m + X.m) t) f (E.le_field_toConfiguration hind hf)).trans
    ((E.g_toConfiguration_old hind t f).trans (E.old_eq t f hE))

private theorem merge_flow_fix_at (hS : S.IsConclusionAt G w r) (t : Fin X.q)
    (i : Fin (E.merge hind S).d) :
    (E.merge hind S).g' t ((E.merge hind S).u i) = (E.merge hind S).u i := by
  rw [merge_g', merge_u]
  induction i using Fin.addCases with
  | left l =>
    rw [Fin.append_left, hS.flow_eq (Fin.castAdd (X.m + X.m) t) _
      (E.b_mem_field_toConfiguration hind l), E.g_toConfiguration_old hind t]
    exact E.old_fix t l
  | right i => rw [Fin.append_right]; exact hS.flow_fix _ i

private theorem merge_torus_at (hS : S.IsConclusionAt G w r) (i : Fin (E.merge hind S).d) :
    IsGenericFlow G (E.merge hind S).field X.a ((E.merge hind S).θ i) := by
  rw [merge_field, merge_θ, ← E.field_conclusion hind S]
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact hS.flow _
  | right i => rw [Fin.append_right]; exact hS.torus i

private theorem merge_torus_isTorusFlow_at (hS : S.IsConclusionAt G w r)
    (i : Fin (E.merge hind S).d) :
    IsTorusFlow X.field (E.merge hind S).u i X.a ((E.merge hind S).θ i) := by
  have hK := E.le_field_toConfiguration hind
  have hb := E.b_mem_field_toConfiguration hind
  rw [merge_u, merge_θ]
  induction i using Fin.addCases with
  | left l =>
    rw [Fin.append_left]
    obtain ⟨l', hl'⟩ := (E.tor_torus l).2.1
    refine ⟨fun f hf => ?_, ⟨l', ?_⟩, fun i' hi' => ?_⟩
    · rw [hS.flow_eq (Fin.natAdd X.q (Fin.natAdd X.m l)) f (hK hf),
        E.g_toConfiguration_tor hind]
      exact (E.tor_torus l).1 f hf
    · rw [Fin.append_left, hS.flow_eq (Fin.natAdd X.q (Fin.natAdd X.m l)) _ (hb l),
        E.g_toConfiguration_tor hind]
      exact hl'
    · induction i' using Fin.addCases with
      | left l'' =>
        rw [Fin.append_left, hS.flow_eq (Fin.natAdd X.q (Fin.natAdd X.m l)) _ (hb l''),
          E.g_toConfiguration_tor hind]
        exact (E.tor_torus l).2.2 l'' fun h => hi' (by rw [h])
      | right j => rw [Fin.append_right]; exact hS.flow_fix _ j
  | right i =>
    rw [Fin.append_right]
    obtain ⟨h1, ⟨i', h2⟩, h3⟩ := hS.torus_isTorusFlow i
    refine ⟨fun f hf => h1 f (hK hf), ⟨i', by rw [Fin.append_right]; exact h2⟩,
      fun i'' hi'' => ?_⟩
    induction i'' using Fin.addCases with
    | left l => rw [Fin.append_left]; exact h1 _ (hb l)
    | right j => rw [Fin.append_right]; exact h3 j fun h => hi'' (by rw [h])

private theorem merge_torus_stable_at (hS : S.IsConclusionAt G w r) (i : Fin (E.merge hind S).d) :
    IsStableAt (E.merge hind S).C X.a ((E.merge hind S).θ i) := by
  rw [merge_C, merge_θ]
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact hS.flow_stable _
  | right i => rw [Fin.append_right]; exact hS.torus_stable i

private theorem merge_extension_at (hS : S.IsConclusionAt G w r) (l : Fin X.m) (f : Ω)
    (hf : f ∈ X.field) (e : ℕ) : seriesCoeff (E.merge hind S).field ((E.merge hind S).α' l) e f =
      seriesCoeff X.field (X.α l).toAlgHom e f :=
  (merge_seriesCoeff l e f).trans
    ((hS.extension l f (E.le_field_toConfiguration hind hf) e).trans
      (E.seriesCoeff_toConfiguration hind l hf e))

/-- The formal flows of `X⁺` fix each `b_l'`, coefficient by coefficient. -/
private theorem seriesCoeff_toConfiguration_b (l l' : Fin X.m) (e : ℕ) :
    seriesCoeff (E.toConfiguration hind).field ((E.toConfiguration hind).α l).toAlgHom e
        (E.b l') = if e = 0 then E.b l' else 0 :=
  (FormalFlow.seriesCoeff_cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b)
    ((X.α l).extendTuple hind) e (E.b l')).trans
    (FormalFlow.seriesCoeff_extendTuple_self (X.α l) hind l' e)

private theorem merge_seriesCoeff_b (hS : S.IsConclusionAt G w r) (l l' : Fin X.m) (e : ℕ) :
    seriesCoeff S.field (S.α' l) e (E.b l') = if e = 0 then E.b l' else 0 :=
  (hS.extension l (E.b l') (E.b_mem_field_toConfiguration hind l') e).trans
    (seriesCoeff_toConfiguration_b l l' e)

private theorem merge_extension_fix_b (hS : S.IsConclusionAt G w r) (l l' : Fin X.m) :
    S.α' l (ofAmbient S.field (E.b l')) = PowerSeries.C (ofAmbient S.field (E.b l')) :=
  map_ofAmbient_eq_C_of_seriesCoeff
    (le_adjoinTuple _ _ (E.b_mem_field_toConfiguration hind l')) (merge_seriesCoeff_b hS l l')

private theorem merge_extension_fix_append (hS : S.IsConclusionAt G w r) (l : Fin X.m)
    (i : Fin (X.m + S.d)) :
    S.α' l (ofAmbient S.field (Fin.append E.b S.u i)) =
      PowerSeries.C (ofAmbient S.field (Fin.append E.b S.u i)) := by
  induction i using Fin.addCases with
  | left l' => rw [Fin.append_left]; exact merge_extension_fix_b hS l l'
  | right i => rw [Fin.append_right]; exact hS.extension_fix l i

private theorem merge_append_mem (i : Fin (X.m + S.d)) : Fin.append E.b S.u i ∈ S.field := by
  induction i using Fin.addCases with
  | left l' =>
    rw [Fin.append_left]
    exact le_adjoinTuple _ _ (E.b_mem_field_toConfiguration hind l')
  | right i => rw [Fin.append_right]; exact mem_adjoinTuple _ _ i

private theorem merge_extension_fix_at (hS : S.IsConclusionAt G w r) (l : Fin X.m)
    (i : Fin (E.merge hind S).d) :
    (E.merge hind S).α' l (ofAmbient (E.merge hind S).field ((E.merge hind S).u i)) =
      PowerSeries.C (ofAmbient (E.merge hind S).field ((E.merge hind S).u i)) :=
  map_ofAmbient_eq_C_of_seriesCoeff (L := (E.merge hind S).field) (β := (E.merge hind S).α' l)
    (mem_adjoinTuple X.field (E.merge hind S).u i) fun e =>
    (merge_seriesCoeff l e _).trans ((seriesCoeff_of_fixed
      (merge_append_mem i : (E.merge hind S).u i ∈ S.field) (merge_extension_fix_append hS l i)
      e).trans (by rw [ite_self, merge_u]))

private theorem merge_cap (hS : S.IsConclusion G) (l : Fin X.m) :
    (E.merge hind S).c ((E.merge hind S).ℓ l) ≤ (X.α l).cap := by
  rw [merge_c, merge_ℓ, Fin.append_right, ← E.cap_toConfiguration hind l]
  exact hS.cap l

private theorem merge_radius (hS : S.IsConclusion G) (l : Fin X.m) (s : ℝ≥0) (hs : 0 < s)
    (hn : ¬ IsNormNonincreasingAt X.field (X.α l).toAlgHom s) :
    (E.merge hind S).c ((E.merge hind S).ℓ l) < X.γ * s := by
  rw [merge_c, merge_ℓ, Fin.append_right]
  exact hS.radius l s hs fun h => hn (E.isNormNonincreasingAt_of_toConfiguration hind l h)

private theorem merge_integral (hS : S.IsConclusion G) (l : Fin X.m) (f : Ω)
    (hf : f ∈ (E.merge hind S).C.ring) (e : ℕ) :
    (E.merge hind S).u ((E.merge hind S).ℓ l) ^ e *
      seriesCoeff (E.merge hind S).field ((E.merge hind S).α' l) e f ∈
        (E.merge hind S).C.ring := by
  rw [merge_seriesCoeff, merge_u, merge_ℓ, Fin.append_right]
  exact hS.integral l f hf e

private theorem merge_integral_z (hS : S.IsConclusion G) (l : Fin X.m)
    (i : Fin (E.merge hind S).C.r) (e : ℕ) :
    (E.merge hind S).u ((E.merge hind S).ℓ l) ^ e *
      seriesCoeff (E.merge hind S).field ((E.merge hind S).α' l) e ((E.merge hind S).C.z i) /
        (E.merge hind S).C.z i ∈ (E.merge hind S).C.ring := by
  rw [merge_seriesCoeff, merge_u, merge_ℓ, Fin.append_right]
  exact hS.integral_z l i e

private theorem merge_visible (hS : S.IsConclusion G) (l : Fin X.m)
    (hlt : (E.merge hind S).c ((E.merge hind S).ℓ l) < (X.α l).cap) : ∃ e, 1 ≤ e ∧
      ((∃ f ∈ (E.merge hind S).C.ring, absVal ((E.merge hind S).u ((E.merge hind S).ℓ l) ^ e *
          seriesCoeff (E.merge hind S).field ((E.merge hind S).α' l) e f) = 1) ∨
        ∃ i, absVal ((E.merge hind S).u ((E.merge hind S).ℓ l) ^ e *
          seriesCoeff (E.merge hind S).field ((E.merge hind S).α' l) e
            ((E.merge hind S).C.z i) / (E.merge hind S).C.z i) = 1) := by
  rw [merge_c, merge_ℓ, Fin.append_right, ← E.cap_toConfiguration hind l] at hlt
  obtain ⟨e, he, h | h⟩ := hS.visible l hlt
  · obtain ⟨f, hf, h⟩ := h
    refine ⟨e, he, Or.inl ⟨f, hf, ?_⟩⟩
    rw [merge_seriesCoeff, merge_u, merge_ℓ, Fin.append_right]
    exact h
  · obtain ⟨i, h⟩ := h
    refine ⟨e, he, Or.inr ⟨i, ?_⟩⟩
    rw [merge_seriesCoeff, merge_u, merge_ℓ, Fin.append_right]
    exact h

private theorem merge_flow_stable_at (hS : S.IsConclusionAt G w r) (t : Fin X.q) :
    IsStableAt (E.merge hind S).C X.a ((E.merge hind S).g' t) := by
  rw [merge_C, merge_g']
  exact hS.flow_stable _

private theorem merge_radius_pos (hX : X.IsConfiguration G n) (hS : S.IsConclusion G) :
    ∀ i, 0 < (E.merge hind S).c i :=
  merge_radius_pos_at hX hS.isConclusionAt

private theorem merge_radius_lt_one (hS : S.IsConclusion G) : ∀ i, (E.merge hind S).c i < 1 :=
  merge_radius_lt_one_at hS.isConclusionAt

private theorem merge_gauss (hS : S.IsConclusion G) :
    IsGaussTuple (adjoinTuple X.field X.a) (E.merge hind S).u (E.merge hind S).c :=
  merge_gauss_at hS.isConclusionAt

private theorem merge_chart (hS : S.IsConclusion G) :
    IsMonomialChart (E.merge hind S).field (E.merge hind S).C :=
  merge_chart_at hS.isConclusionAt

private theorem merge_denominators (hS : S.IsConclusion G) :
    HasMonomialDenominators (E.merge hind S).C
      (Algebra.adjoin k ((X.A : Set Ω) ∪ Set.range (E.merge hind S).u)) :=
  merge_denominators_at hS.isConclusionAt

private theorem merge_adapted_Ψ (hS : S.IsConclusion G) :
    ∀ ψ ∈ X.Ψ, IsAdapted (E.merge hind S).C ψ :=
  merge_adapted_Ψ_at hS.isConclusionAt

private theorem merge_adapted_u (hS : S.IsConclusion G) :
    ∀ i, IsAdapted (E.merge hind S).C ((E.merge hind S).u i) :=
  merge_adapted_u_at hS.isConclusionAt

private theorem merge_flow (hS : S.IsConclusion G) :
    ∀ t, IsGenericFlow G (E.merge hind S).field X.a ((E.merge hind S).g' t) :=
  merge_flow_at hS.isConclusionAt

private theorem merge_flow_eq (hS : S.IsConclusion G) :
    ∀ t, ∀ f ∈ X.field, (E.merge hind S).g' t f = X.g t f :=
  merge_flow_eq_at hS.isConclusionAt

private theorem merge_flow_fix (hS : S.IsConclusion G) :
    ∀ t i, (E.merge hind S).g' t ((E.merge hind S).u i) = (E.merge hind S).u i :=
  merge_flow_fix_at hS.isConclusionAt

private theorem merge_flow_stable (hS : S.IsConclusion G) :
    ∀ t, IsStableAt (E.merge hind S).C X.a ((E.merge hind S).g' t) :=
  merge_flow_stable_at hS.isConclusionAt

private theorem merge_torus (hS : S.IsConclusion G) :
    ∀ i, IsGenericFlow G (E.merge hind S).field X.a ((E.merge hind S).θ i) :=
  merge_torus_at hS.isConclusionAt

private theorem merge_torus_isTorusFlow (hS : S.IsConclusion G) :
    ∀ i, IsTorusFlow X.field (E.merge hind S).u i X.a ((E.merge hind S).θ i) :=
  merge_torus_isTorusFlow_at hS.isConclusionAt

private theorem merge_torus_stable (hS : S.IsConclusion G) :
    ∀ i, IsStableAt (E.merge hind S).C X.a ((E.merge hind S).θ i) :=
  merge_torus_stable_at hS.isConclusionAt

private theorem merge_extension (hS : S.IsConclusion G) : ∀ l, ∀ f ∈ X.field, ∀ e,
    seriesCoeff (E.merge hind S).field ((E.merge hind S).α' l) e f =
      seriesCoeff X.field (X.α l).toAlgHom e f :=
  merge_extension_at hS.isConclusionAt

private theorem merge_extension_fix (hS : S.IsConclusion G) : ∀ l i,
    (E.merge hind S).α' l (ofAmbient (E.merge hind S).field ((E.merge hind S).u i)) =
      PowerSeries.C (ofAmbient (E.merge hind S).field ((E.merge hind S).u i)) :=
  merge_extension_fix_at hS.isConclusionAt

private theorem mergeAt_seriesCoeff (τ : Fin X.m → Prop) [DecidablePred τ] (l : Fin X.m) (e : ℕ)
    (f : Ω) : seriesCoeff (E.mergeAt hind S τ).field ((E.mergeAt hind S τ).α' l) e f =
      seriesCoeff S.field (S.α' l) e f :=
  seriesCoeff_transportSeries (E.field_conclusion hind S) (S.α' l) e f

end merge

/-- **The merge is a conclusion** of `X` when `S` is a conclusion of `X⁺`. -/
theorem isConclusion_merge (hX : X.IsConfiguration G n) {S : (E.toConfiguration hind).Conclusion}
    (hS : S.IsConclusion G) : (E.merge hind S).IsConclusion G where
  radius_pos := merge_radius_pos hX hS
  radius_lt_one := merge_radius_lt_one hS
  gauss := merge_gauss hS
  chart := merge_chart hS
  denominators := merge_denominators hS
  adapted_Ψ := merge_adapted_Ψ hS
  adapted_u := merge_adapted_u hS
  flow := merge_flow hS
  flow_eq := merge_flow_eq hS
  flow_fix := merge_flow_fix hS
  flow_stable := merge_flow_stable hS
  torus := merge_torus hS
  torus_isTorusFlow := merge_torus_isTorusFlow hS
  torus_stable := merge_torus_stable hS
  extension := merge_extension hS
  extension_fix := merge_extension_fix hS
  cap := merge_cap hS
  radius := merge_radius hS
  integral := merge_integral hS
  integral_z := merge_integral_z hS
  visible := merge_visible hS

/-- **The merge at `τ` is a conclusion** of `X` when `S` is a conclusion of `X⁺` with the formal
flow `α_l` rescaled by `b_l` of radius the radius of `α_l` for `l` in `τ`, and by the variable of
`S` for the other `l`. -/
theorem isConclusionAt_mergeAt (hX : X.IsConfiguration G n)
    {S : (E.toConfiguration hind).Conclusion} (τ : Fin X.m → Prop) [DecidablePred τ]
    (hS : S.IsConclusionAt G (fun l : Fin X.m => if τ l then E.b l else S.u (S.ℓ l))
      (fun l : Fin X.m => if τ l then (X.α l).radius else S.c (S.ℓ l))) :
    (E.mergeAt hind S τ).IsConclusion G where
  radius_pos := merge_radius_pos_at hX hS
  radius_lt_one := merge_radius_lt_one_at hS
  gauss := merge_gauss_at hS
  chart := merge_chart_at hS
  denominators := merge_denominators_at hS
  adapted_Ψ := merge_adapted_Ψ_at hS
  adapted_u := merge_adapted_u_at hS
  flow := merge_flow_at hS
  flow_eq := merge_flow_eq_at hS
  flow_fix := merge_flow_fix_at hS
  flow_stable := merge_flow_stable_at hS
  torus := merge_torus_at hS
  torus_isTorusFlow := merge_torus_isTorusFlow_at hS
  torus_stable := merge_torus_stable_at hS
  extension := merge_extension_at hS
  extension_fix := merge_extension_fix_at hS
  cap l := by
    rw [mergeAt_c_ℓ, ← E.cap_toConfiguration hind l]
    exact hS.cap l
  radius l s hs hn := by
    rw [mergeAt_c_ℓ]
    exact hS.radius l s hs fun h => hn (E.isNormNonincreasingAt_of_toConfiguration hind l h)
  integral l f hf e := by
    rw [mergeAt_seriesCoeff, mergeAt_u_ℓ]
    exact hS.integral l f hf e
  integral_z l i e := by
    rw [mergeAt_seriesCoeff, mergeAt_u_ℓ]
    exact hS.integral_z l i e
  visible l hlt := by
    rw [mergeAt_c_ℓ, ← E.cap_toConfiguration hind l] at hlt
    obtain ⟨e, he, h | h⟩ := hS.visible l hlt
    · obtain ⟨f, hf, h⟩ := h
      refine ⟨e, he, Or.inl ⟨f, hf, ?_⟩⟩
      rw [mergeAt_seriesCoeff, mergeAt_u_ℓ]
      exact h
    · obtain ⟨i, h⟩ := h
      refine ⟨e, he, Or.inr ⟨i, ?_⟩⟩
      rw [mergeAt_seriesCoeff, mergeAt_u_ℓ]
      exact h

end Enrichment

end

end Singularity.Charts
