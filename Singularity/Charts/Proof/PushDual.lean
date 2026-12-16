/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushCoord
import Singularity.Monomialization.Main.PartialDerivatives

/-!
# Dual derivations of a pushed chart

Let `C` be a regular local chart of a field `K ⊆ Ω = HahnSeries ℝ κ`, let `u ∈ Ω` be
transcendental over `K`, and let `Q : K(u) → Ω` be a `k`-embedding. This file builds the dual
derivations of the pushed chart on the image `Q(K(u))`: `k`-derivations `D_j` with
`D_j(ξ_i) = δ_ij n_i` for the pushed coordinates `ξ` and normalizers `n`. They map the image of
`k[R_C, u]` into itself, where `R_C` is the ring of `C`.

## Main results

* `Charts.pushDual_pushBase`, `Charts.pushDual_none_pushBase`: on `Q(K)` the dual derivation of a
  coordinate of `C` is the push of the log-dual derivation of `C`, and the dual derivation of `u`
  is zero.
* `Charts.exists_pushDual`: the dual derivations of a pushed chart, which preserve the image of
  `k[R_C, u]`.

## Proof outline

The pushed coordinates are a separating transcendence basis of `Q(K(u))`, so it has the partial
derivatives `∂/∂ξ_j`, and `D_j` is `n_j ∂/∂ξ_j`. Two derivations of `K` into `Q(K(u))` that agree
on the coordinates of `C` agree, which identifies `D_j ∘ Q` on `K` with `Q ∘ d_j` for the log-dual
derivations `d_j` of `C`; these map `R_C` into itself. The Leibniz rule then gives the invariance
of the image of `k[R_C, u]`.

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ}
  {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ} {C : Chart k κ} {hC : IsRegularLocalChart K C}

variable (Q hC) in
/-- The partial derivative `∂/∂ξ_j` of `Q(K(u))` along the pushed coordinates `ξ`. -/
noncomputable def pushPartial (hu : Transcendental K u) (j : Option C.Idx) :
    Derivation k Q.fieldRange Q.fieldRange :=
  have := isSeparable_pushCoord (Q := Q) (hC := hC)
  (exists_partialDerivative (algebraicIndependent_pushCoord (Q := Q) (hC := hC) hu) j).choose

variable (Q hC) in
/-- The dual derivation `D_j = n_j ∂/∂ξ_j` of the pushed chart. -/
noncomputable def pushDual (hu : Transcendental K u) (j : Option C.Idx) :
    Derivation k Q.fieldRange Q.fieldRange :=
  pushNorm Q hC j • pushPartial Q hC hu j

theorem pushDual_pushCoord (hu : Transcendental K u) (i j : Option C.Idx) :
    pushDual Q hC hu j (pushCoord Q hC i) = if i = j then pushNorm Q hC i else 0 := by
  have := isSeparable_pushCoord (Q := Q) (hC := hC)
  have h := (exists_partialDerivative
    (algebraicIndependent_pushCoord (Q := Q) (hC := hC) hu) j).choose_spec i
  have h' : pushPartial Q hC hu j (pushCoord Q hC i) = if i = j then 1 else 0 := h
  rw [pushDual, Derivation.smul_apply, smul_eq_mul, h']
  split_ifs with hij
  · rw [hij, mul_one]
  · rw [mul_zero]

/-- On `Q(K)`, the dual derivation of a coordinate of `C` is the push of the log-dual
derivation of `C`, and the dual derivation of `u` is zero. -/
theorem pushDual_pushBase_aux (hu : Transcendental K u) (j : Option C.Idx) (x : K) :
    pushDual Q hC hu j (pushBase Q x) = j.elim 0 fun l => pushBase Q (logDual hC l x) := by
  letI : Algebra K Q.fieldRange := (pushBase Q).toRingHom.toAlgebra
  haveI : IsScalarTower k K Q.fieldRange :=
    IsScalarTower.of_algebraMap_eq fun c => ((pushBase Q).commutes c).symm
  let δ : Derivation k K Q.fieldRange :=
    (pushDual Q hC hu j).compAlgebraMap K -
      (Algebra.linearMap K Q.fieldRange).compDer (j.elim 0 fun l => logDual hC l)
  have hδ : δ = 0 := derivation_eq_zero_of_map_coordIn hC δ fun i => by
    have h := pushDual_pushCoord (Q := Q) (hC := hC) hu (some i) j
    change pushDual Q hC hu j (pushBase Q (coordIn hC i)) -
      pushBase Q ((j.elim 0 fun l => logDual hC l) (coordIn hC i)) = 0
    rw [show pushBase Q (coordIn hC i) = pushCoord Q hC (some i) from rfl, h]
    cases j with
    | none => simp
    | some l =>
      simp only [Option.elim_some, Option.some.injEq, logDual_coord]
      split_ifs
      · exact sub_self _
      · simp
  have := congrArg (fun d : Derivation k K Q.fieldRange => d x) hδ
  change pushDual Q hC hu j (pushBase Q x) -
    pushBase Q ((j.elim 0 fun l => logDual hC l) x) = 0 at this
  rw [sub_eq_zero] at this
  rw [this]
  cases j <;> simp

theorem pushDual_pushBase (hu : Transcendental K u) (l : C.Idx) (x : K) :
    pushDual Q hC hu (some l) (pushBase Q x) = pushBase Q (logDual hC l x) :=
  pushDual_pushBase_aux hu (some l) x

theorem pushDual_none_pushBase (hu : Transcendental K u) (x : K) :
    pushDual Q hC hu none (pushBase Q x) = 0 :=
  pushDual_pushBase_aux hu none x

/-- The dual derivations of `Q(K(u))` map the image of `k[R_C, u]` into itself. -/
theorem pushDual_mem (hu : Transcendental K u) (j : Option C.Idx) (f : adjoinTuple K ![u])
    (hf : (f : HahnSeries ℝ κ) ∈ Algebra.adjoin k ((C.ring : Set (HahnSeries ℝ κ)) ∪ {u})) :
    (pushDual Q hC hu j (pushOnto Q f) : HahnSeries ℝ κ) ∈
      Q '' {g : adjoinTuple K ![u] |
        (g : HahnSeries ℝ κ) ∈ Algebra.adjoin k ((C.ring : Set (HahnSeries ℝ κ)) ∪ {u})} := by
  set A := Algebra.adjoin k ((C.ring : Set (HahnSeries ℝ κ)) ∪ {u})
  have hA : A ≤ (adjoinTuple K ![u]).toSubalgebra := Algebra.adjoin_le fun x hx => by
    rcases hx with hx | rfl
    · exact IntermediateField.subset_adjoin k _ (Or.inl (hC.model.localRing_subset hx))
    · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨0, rfl⟩)
  let B : Subalgebra k (HahnSeries ℝ κ) := (A.comap (adjoinTuple K ![u]).val).map Q
  have hB : ∀ (x : HahnSeries ℝ κ) (hx : x ∈ A), (pushOnto Q ⟨x, hA hx⟩ : HahnSeries ℝ κ) ∈ B :=
    fun x hx => ⟨⟨x, hA hx⟩, hx, rfl⟩
  suffices h : ∀ (x : HahnSeries ℝ κ) (hx : x ∈ A),
      (pushDual Q hC hu j (pushOnto Q ⟨x, hA hx⟩) : HahnSeries ℝ κ) ∈ B from h f hf
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · have hxK : x ∈ K := hC.model.localRing_subset hx
      rw [show (⟨x, hA (Algebra.subset_adjoin (Or.inl hx))⟩ : adjoinTuple K ![u]) =
        toAdjoinParam K u ⟨x, hxK⟩ from rfl, ← pushBase_apply, pushDual_pushBase_aux]
      cases j with
      | none => simp
      | some l =>
        exact hB _ (Algebra.subset_adjoin (Or.inl (logDual_mem hC l (f := ⟨x, hxK⟩) hx)))
    · have hxu : (⟨x, hA (Algebra.subset_adjoin (Or.inr hx))⟩ : adjoinTuple K ![u]) =
          adjoinParam K u := Subtype.ext hx
      rw [hxu]
      have h := pushDual_pushCoord (Q := Q) (hC := hC) hu none j
      change (pushDual Q hC hu j (pushCoord Q hC none) : HahnSeries ℝ κ) ∈ B
      rw [h]
      split_ifs
      · exact hB _ (Algebra.subset_adjoin (Or.inr rfl))
      · simp
  | algebraMap c =>
    rw [show (⟨algebraMap k _ c, hA (Subalgebra.algebraMap_mem A c)⟩ : adjoinTuple K ![u]) =
      algebraMap k _ c from rfl, AlgHom.commutes, Derivation.map_algebraMap]
    simp
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, hA (add_mem hx hy)⟩ : adjoinTuple K ![u]) =
      ⟨x, hA hx⟩ + ⟨y, hA hy⟩ from rfl, map_add, map_add]
    exact B.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, hA (mul_mem hx hy)⟩ : adjoinTuple K ![u]) =
      ⟨x, hA hx⟩ * ⟨y, hA hy⟩ from rfl, map_mul, Derivation.leibniz]
    exact B.add_mem (B.mul_mem (hB x hx) ihy) (B.mul_mem (hB y hy) ihx)

/-- **The dual derivations of a pushed chart.** Let `C` be a regular local chart of `K`, `u`
transcendental over `K` and `Q : K(u) → Ω` a `k`-embedding with `Q u = u`. Let `Cu` be a chart
whose coordinates and normalizers are those of `C` pushed by `Q`, together with `u`, indexed by
`Option C.Idx` through `eP`. There are `k`-derivations `D_j` of `Q(K(u))` with
`D_j(ξ_i) = δ_ij n_i` for the coordinates `ξ` and normalizers `n` of `Cu`, which map the image
under `Q` of `k[R_C, u]` into itself. -/
theorem exists_pushDual (hC : IsRegularLocalChart K C) (hu : Transcendental K u)
    (hQu : Q (adjoinParam K u) = u) (Cu : Chart k κ) (eP : Option C.Idx ≃ Cu.Idx)
    (hcoord : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C.coord l →
      Cu.coord (eP (some l)) = Q f)
    (hnorm : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C.normalizer l →
      Cu.normalizer (eP (some l)) = Q f)
    (hcu : Cu.coord (eP none) = u) (hnu : Cu.normalizer (eP none) = u) :
    ∃ D : Cu.Idx → Derivation k Q.fieldRange Q.fieldRange,
      (∀ i j, D j (ofAmbient Q.fieldRange (Cu.coord i)) =
        if i = j then ofAmbient Q.fieldRange (Cu.normalizer i) else 0) ∧
      ∀ j (x : Q.fieldRange), (x : HahnSeries ℝ κ) ∈ Q '' {g : adjoinTuple K ![u] |
          (g : HahnSeries ℝ κ) ∈ Algebra.adjoin k ((C.ring : Set (HahnSeries ℝ κ)) ∪ {u})} →
        (D j x : HahnSeries ℝ κ) ∈ Q '' {g : adjoinTuple K ![u] |
          (g : HahnSeries ℝ κ) ∈ Algebra.adjoin k ((C.ring : Set (HahnSeries ℝ κ)) ∪ {u})} := by
  have hc : ∀ o, ofAmbient Q.fieldRange (Cu.coord (eP o)) = pushCoord Q hC o := by
    rintro (_ | l)
    · rw [hcu]
      exact (ofAmbient_of_mem (AlgHom.mem_fieldRange.2 ⟨_, hQu⟩)).trans (Subtype.ext hQu.symm)
    · rw [hcoord l (toAdjoinParam K u (coordIn hC l)) rfl]
      exact ofAmbient_coe (pushOnto Q _)
  have hn : ∀ o, ofAmbient Q.fieldRange (Cu.normalizer (eP o)) = pushNorm Q hC o := by
    rintro (_ | l)
    · rw [hnu]
      exact (ofAmbient_of_mem (AlgHom.mem_fieldRange.2 ⟨_, hQu⟩)).trans (Subtype.ext hQu.symm)
    · rw [hnorm l (toAdjoinParam K u (normalizerIn hC l)) rfl]
      exact ofAmbient_coe (pushOnto Q _)
  refine ⟨fun j => pushDual Q hC hu (eP.symm j), fun i j => ?_, fun j x hx => ?_⟩
  · obtain ⟨o, rfl⟩ := eP.surjective i
    rw [hc, hn, pushDual_pushCoord]
    by_cases h : eP o = j
    · subst h
      simp
    · have h' : o ≠ eP.symm j := fun h'' => h (by rw [h'', Equiv.apply_symm_apply])
      simp [h, h']
  · obtain ⟨f, hf, hfx⟩ := hx
    have hx' : x = pushOnto Q f := Subtype.ext hfx.symm
    rw [hx']
    exact pushDual_mem hu _ f hf

end Singularity.Charts
