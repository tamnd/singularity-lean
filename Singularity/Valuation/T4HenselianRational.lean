/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T4Assembly

/-!
# The henselian rationality of `F` for Target T4

This file is a step to Target T4 of the milestone S12 (issue #676), the complete case over the first level. It proves box A3 of the issue: the henselian rationality of `F` (Volume 9, Theorem 3.57.5 of the handbook, the first part, with Step 3 of the proof). The statement is `Singularity.T4Assembly.HenselianRationalCompleteFirstLevel p` of `Singularity/Valuation/T4Assembly.lean`. The proof uses the perturbation of Lemmas 3.57.3 and 3.57.4 (`Singularity.T4Assembly.PerturbationInClosure p`) as a hypothesis.

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a function field over `k`, and let `V` be a valuation of `F/k` of rank one in the setting of Target T4. Let `Ω` be an algebraically closed field that contains `F`, with a valuation `W` that extends `V`.

## The proof

1. **Krasner over a henselian field** (Volume 9, Section 3.45, fact (c) of the handbook). Let `N` be a henselian intermediate field of `Ω/E`, and let `α ∈ Ω` be separable over `E`. Let `α` be a limit of elements of `E`: for each `c ≠ 0` in `E` there is `e ∈ E` with `w(α - e) < w(c)`. Then `α ∈ N`. The conjugates `α' ≠ α` of `α` are algebraic over `E`, so each value `w(α - α')` is at least the value of a nonzero element of `E`. Thus there is `e ∈ E` with `w(α - e) < w(α - α')` for each conjugate `α' ≠ α`. Krasner's lemma (`Singularity.T1CompleteCase.mem_adjoin_of_valuation_sub_lt`) gives `α ∈ N(e) = N`. This is `Singularity.mem_of_isSeparable_of_forall_valuation_sub_lt`. For the henselization of `E` in `Ω` this is `Singularity.mem_henselization_of_isSeparable`.
2. **Step 3 of the proof of Theorem 3.57.5.** There is `z ∉ F^p(x)` such that `k(x, z)` is dense in `F` (`Singularity.T4PBasis.exists_dense_not_mem_adjoin`). This step uses `PerturbationInClosure`. The family `(x, z)` is a part of a `p`-basis `B` of `F` (`Singularity.T4HenselianRational.exists_isPBasis_insert`). The field `k(B)` contains `k(x, z)`, so it is dense in `F`, and `F` is separable over `k(B)`. So step 1 puts each element of `F` in the henselization of `k(B)` in `Ω`.

## Main results

* `Singularity.mem_of_isSeparable_of_forall_valuation_sub_lt`: a separable element in the closure of `E` lies in each henselian field over `E`.
* `Singularity.mem_henselization_of_isSeparable`: a separable element in the closure of `E` lies in the henselization of `E`.
* `Singularity.T4HenselianRational.exists_isPBasis_insert`: a `p`-basis of `F` through `(x, z)`.
* `Singularity.T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation`: `PerturbationInClosure p` gives `HenselianRationalCompleteFirstLevel p`.

## What is not proved

* The file does not prove `PerturbationInClosure p` (Lemmas 3.57.3 and 3.57.4). So it does not prove `HenselianRationalCompleteFirstLevel p` without a hypothesis. `Singularity.T4Perturbation.perturbationInClosure_holds` proves `PerturbationInClosure p`, and `Singularity.T4Final.henselianRationalCompleteFirstLevel_holds` proves `HenselianRationalCompleteFirstLevel p` with no hypothesis.

## References

* Volume 9, Section 3.57 of the handbook (Lemmas 3.57.2, 3.57.3 and 3.57.4, Theorem 3.57.5, Step 3 of the proof).
* Volume 9, Section 3.45, fact (c) of the handbook (Krasner's lemma over a henselian field).
-/

open Polynomial IntermediateField

universe u

namespace Singularity

/-! ### Krasner over a henselian field -/

section Krasner

variable {E Ω Γ₀ : Type*} [Field E] [Field Ω] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A nonzero algebraic element has a value above the value of an element of `E`.** Let `z ∈ Ω` be nonzero and algebraic over `E`. Then there is `c ∈ E` with `c ≠ 0` and `w(c) ≤ w(z)`, in multiplicative notation. This is `Singularity.T1CompleteCase.exists_valuation_algebraMap_le` for the algebraic closure of `E` in `Ω`. -/
theorem exists_valuation_algebraMap_le_of_isAlgebraic (w : Valuation Ω Γ₀) {z : Ω} (hz : z ≠ 0)
    (halg : IsAlgebraic E z) : ∃ c : E, c ≠ 0 ∧ w (algebraMap E Ω c) ≤ w z := by
  set A := algebraicClosure E Ω
  obtain ⟨c, hc, hle⟩ := T1CompleteCase.exists_valuation_algebraMap_le (K := E) (Ω := A)
    (w.comap (algebraMap A Ω)) (s := ⟨z, mem_algebraicClosure_iff.mpr halg⟩)
    (fun h => hz (congrArg Subtype.val h))
  refine ⟨c, hc, ?_⟩
  rw [Valuation.comap_apply, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply] at hle
  exact hle

/-- **A common lower bound for a finite set of values.** Let `s` be a finite set of nonzero elements of `Ω` that are algebraic over `E`. Then there is `c ∈ E` with `c ≠ 0` and `w(c) ≤ w(z)` for each `z ∈ s`. -/
theorem exists_valuation_algebraMap_le_of_finset (w : Valuation Ω Γ₀) (s : Finset Ω)
    (hs : ∀ z ∈ s, z ≠ 0 ∧ IsAlgebraic E z) :
    ∃ c : E, c ≠ 0 ∧ ∀ z ∈ s, w (algebraMap E Ω c) ≤ w z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  | @insert a s _ ih =>
    obtain ⟨c, hc, hcs⟩ := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
    have ha := hs a (Finset.mem_insert_self a s)
    obtain ⟨d, hd, hda⟩ := exists_valuation_algebraMap_le_of_isAlgebraic w ha.1 ha.2
    rcases le_total (w (algebraMap E Ω c)) (w (algebraMap E Ω d)) with h | h
    · refine ⟨c, hc, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact h.trans hda
      · exact hcs z hz
    · refine ⟨d, hd, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hda
      · exact h.trans (hcs z hz)

variable [IsAlgClosed Ω]

/-- **A separable limit lies in each henselian field** (Volume 9, Section 3.45, fact (c) of the handbook, the dense form). Let `Ω` be algebraically closed with a valuation `w`, and let `N` be an intermediate field of `Ω/E` whose valuation ring `w ∩ N` is henselian. Let `α ∈ Ω` be separable over `E`, and let `α` be a limit of elements of `E`: for each `c ≠ 0` in `E` there is `e ∈ E` with `w(α - e) < w(c)`. Then `α ∈ N`. The conjugates of `α` are algebraic over `E`, so there is `e ∈ E` closer to `α` than each conjugate `α' ≠ α`. Krasner's lemma (`Singularity.T1CompleteCase.mem_adjoin_of_valuation_sub_lt`) gives `α ∈ N(e) = N`. -/
theorem mem_of_isSeparable_of_forall_valuation_sub_lt (w : Valuation Ω Γ₀)
    (N : IntermediateField E Ω) [HenselianLocalRing (w.valuationSubring.comap (algebraMap N Ω))]
    {α : Ω} (hα : IsSeparable E α)
    (hdense : ∀ c : E, c ≠ 0 → ∃ e : E, w (α - algebraMap E Ω e) < w (algebraMap E Ω c)) :
    α ∈ N := by
  classical
  set s := ((minpoly E α).aroots Ω).toFinset.erase α with hs
  have hint : ∀ α' ∈ s, IsIntegral E α' := fun α' h => by
    have h' := (Finset.mem_erase.mp h).2
    rw [Multiset.mem_toFinset, mem_aroots'] at h'
    exact ⟨minpoly E α, minpoly.monic hα.isIntegral, by rw [← aeval_def]; exact h'.2⟩
  obtain ⟨c, hc, hcs⟩ := exists_valuation_algebraMap_le_of_finset w (s.image (α - ·))
    (fun z hz => by
      obtain ⟨α', h, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨sub_ne_zero.mpr (Finset.mem_erase.mp h).1.symm,
        (hα.isIntegral.sub (hint α' h)).isAlgebraic⟩)
  obtain ⟨e, he⟩ := hdense c hc
  have hβ : algebraMap E Ω e = algebraMap N Ω (algebraMap E N e) :=
    IsScalarTower.algebraMap_apply E N Ω e
  have hmem : α ∈ N⟮algebraMap E Ω e⟯ := by
    refine T1CompleteCase.mem_adjoin_of_valuation_sub_lt w (hα.tower_top N)
      (by rw [hβ]; exact isAlgebraic_algebraMap _) fun α' hconj hne => ?_
    have hα' : α' ∈ s := Finset.mem_erase.mpr ⟨Ne.symm hne, Multiset.mem_toFinset.mpr
      ((isConjRoot_iff_mem_minpoly_aroots hα.isIntegral).mp
        (IsConjRoot.of_isScalarTower (L := N) hα.isIntegral hconj))⟩
    exact he.trans_le (hcs _ (Finset.mem_image_of_mem _ hα'))
  have hbot : N⟮algebraMap E Ω e⟯ = ⊥ := by
    rw [adjoin_simple_eq_bot_iff, hβ]
    exact IntermediateField.algebraMap_mem _ _
  rw [hbot, IntermediateField.mem_bot] at hmem
  obtain ⟨n, rfl⟩ := hmem
  exact n.2

/-- **A separable limit lies in the henselization** (Volume 9, Section 3.45, fact (c) of the handbook). Let `Ω` be algebraically closed with a valuation subring `W`, and let `E` be an intermediate field of `Ω/K`. Let `α ∈ Ω` be separable over `E`, and for each nonzero `c ∈ E` let there be `e ∈ E` with `w(α - e) < w(c)`. Then `α` lies in the henselization `Singularity.henselization W.valuation E`. -/
theorem mem_henselization_of_isSeparable {K : Type*} [Field K] [Algebra K Ω]
    (W : ValuationSubring Ω) (E : IntermediateField K Ω) {α : Ω} (hα : IsSeparable E α)
    (hdense : ∀ c ∈ E, c ≠ 0 → ∃ e ∈ E, W.valuation (α - e) < W.valuation c) :
    α ∈ henselization W.valuation E := by
  have := henselianLocalRing_henselizationOver (F := E) W.valuation.valuationSubring
  rw [henselization, IntermediateField.mem_restrictScalars]
  refine mem_of_isSeparable_of_forall_valuation_sub_lt W.valuation _ hα fun c hc => ?_
  obtain ⟨e, he, h⟩ := hdense c c.2 fun h => hc (Subtype.ext h)
  exact ⟨⟨e, he⟩, h⟩

end Krasner

namespace T4HenselianRational

/-! ### The `p`-basis through `(x, z)` -/

section PBasis

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [IsAlgClosed k]
  [CharP k p] [CharP F p] [Algebra.EssFiniteType k F] [DecidableEq F] {V : ValuationSubring F}
  [Algebra k V] [IsScalarTower k V F] {m s : ℕ} {x : Fin m → F} {t₁ : F}

/-- **A `p`-basis through `(x, z)`** (Volume 9, Lemma 3.57.2 and Step 3 of the proof of Theorem 3.57.5 of the handbook). In the setting of Target T4, let `z ∉ F^p(x)`. Then there is a `p`-basis `B` of `F` that contains `z` and the family `x`. This is the first step of `Singularity.T4PBasis.exists_completion_data`. -/
theorem exists_isPBasis_insert (hT : IsCompleteOverFirstLevel k V x t₁)
    (htr : Algebra.trdeg k F = (m + s : ℕ)) {z : F}
    (hz : z ∉ IntermediateField.adjoin (Singularity.Algebra.pSubring (K := F) k p)
      ((Finset.univ.image x : Finset F) : Set F)) :
    ∃ B : Finset F, insert z (Set.range x) ⊆ (B : Set F) ∧ Singularity.Algebra.IsPBasis k p B := by
  classical
  set S := Finset.univ.image x
  have hS := T4PBasis.isPIndependent_image (p := p) hT
  have hzS : z ∉ S := fun h => hz (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
  have hS' : Singularity.Algebra.IsPIndependent k p (insert z S) := by
    rw [Singularity.Algebra.isPIndependent_iff_finrank] at hS ⊢
    rw [Singularity.Algebra.finrank_adjoin_insert hz, hS, Finset.card_insert_of_notMem hzS,
      pow_succ']
  obtain ⟨B, hsub, hB, -⟩ :=
    T1PBasisExists.exists_isPBasis_superset_of_perfectField (k := k) htr hS'
  have hcoe : ((insert z S : Finset F) : Set F) = insert z (Set.range x) := by
    simp [S]
  exact ⟨B, hcoe ▸ Finset.coe_subset.mpr hsub, hB⟩

end PBasis

/-! ### The henselian rationality -/

variable {p : ℕ}

/-- **The henselian rationality of `F` from the perturbation** (box A3 of issue #676, Volume 9, Theorem 3.57.5 of the handbook, the first part, with Step 3 of the proof). The perturbation of Lemmas 3.57.3 and 3.57.4 gives `HenselianRationalCompleteFirstLevel p`. There is `z ∉ F^p(x)` with `k(x, z)` dense in `F`, and a `p`-basis `B` of `F` through `(x, z)`. The field `k(B)` is dense in `F`, and `F` is separable over `k(B)`. So each `a ∈ F` is a separable limit of elements of `k(B)`, and it lies in the henselization of `k(B)` in `Ω` (`Singularity.mem_henselization_of_isSeparable`). -/
theorem henselianRationalCompleteFirstLevel_of_perturbation
    (h : T4Assembly.PerturbationInClosure.{u} p) :
    T4Assembly.HenselianRationalCompleteFirstLevel.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ hF V hkV hV W hW m s x t₁ hm hs htr hT
  let _ : Algebra k V := ((algebraMap k F).codRestrict V.toSubring hkV).toAlgebra
  have _ : IsScalarTower k V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := Fact.mk hp
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.mp hF
  classical
  obtain ⟨z, hzA, hdense⟩ := T4PBasis.exists_dense_not_mem_adjoin (p := p) hT hV hm hs htr
    (h hp k F hF V hkV hV m x t₁ hT)
  obtain ⟨B, hzB, hB⟩ := exists_isPBasis_insert hT htr hzA
  refine ⟨B, hB, fun a => ?_⟩
  have hE : IntermediateField.adjoin k (algebraMap F Ω '' (B : Set F)) =
      (IntermediateField.adjoin k (B : Set F)).map (IsScalarTower.toAlgHom k F Ω) := by
    rw [IntermediateField.adjoin_map, IsScalarTower.coe_toAlgHom']
  set K₀ := IntermediateField.adjoin k (B : Set F)
  have hK₀ : DenseSubfield V.valuation K₀.toSubfield :=
    hdense.of_le fun _ hc => IntermediateField.adjoin_le_iff.mpr
      (hzB.trans (IntermediateField.subset_adjoin _ _)) hc
  have hsep : Algebra.IsSeparable K₀ F := T1PBasisExists.isSeparable_adjoin_of_isPBasis hB
  set E := IntermediateField.adjoin k (algebraMap F Ω '' (B : Set F))
  have hmemE : ∀ b ∈ K₀, algebraMap F Ω b ∈ E := fun b hb => by
    rw [hE]
    exact ⟨b, hb, rfl⟩
  -- The element `a` is separable over `E`.
  let ψ : K₀ →+* E :=
    ((algebraMap F Ω).comp (algebraMap K₀ F)).codRestrict E fun b => hmemE b b.2
  have hroot : aeval (algebraMap F Ω a) ((minpoly K₀ a).map ψ) = 0 := by
    have hψ : (algebraMap E Ω).comp ψ = (algebraMap F Ω).comp (algebraMap K₀ F) :=
      RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, hψ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hsepa : IsSeparable E (algebraMap F Ω a) :=
    Polynomial.Separable.of_dvd (Polynomial.Separable.map (f := ψ)
      (Algebra.IsSeparable.isSeparable K₀ a)) (minpoly.dvd E _ hroot)
  -- The element `a` is a limit of elements of `E`.
  refine mem_henselization_of_isSeparable W E hsepa fun c hc hc0 => ?_
  rw [hE] at hc
  obtain ⟨b, -, rfl⟩ := hc
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hc0 (map_zero _)
  obtain ⟨e, he, hlt⟩ := hK₀ a b hb0
  refine ⟨algebraMap F Ω e, hmemE e he, ?_⟩
  rw [← map_sub]
  exact (T1DescentAssembly.valuation_lt_iff_of_comap_eq hW _ _).mp hlt

end T4HenselianRational

end Singularity
