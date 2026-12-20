/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Spectrum.Immediate
import Singularity.Valuation.T3Main

/-!
# A dense transcendental element from the theorem of Temkin

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. It meets the setting of `Singularity.Spectrum.SimpleExtensionConnected` with the
theorem of Temkin on fields of type four (`Singularity.T3Main.temkinTypeFourSplit_holds`).

Let `C ⊆ S` be algebraically closed of characteristic `p`, with `C` complete for the valuation
`v` of `S` and not trivially valued. Let `T ∈ S` keep a positive distance from `C`, let `s` be a
finite set of roots of separable polynomials over `C(T)`, and let every nonzero element of
`C(T, s)` have a closer element of `C`. Pass to the completion `Ŝ` of `S`, which is again
algebraically closed. In `Ŝ` the image `k` of `C` is perfect, closed, not trivially valued and
has an algebraically closed residue field. Let `K` be the closure of `k(T, s)`. Then `K` is
closed, each of its nonzero elements has a closer element of `k`, and `K` is finite over the
closure `M` of `k(T)`: each element of `s` is a root of a nonzero polynomial over `M`, so
`M(s)` is finite over `M`, hence closed, and it holds `k(T, s)`. So `K` is one-dimensional of
type four over `k`, and the theorem of Temkin gives `B` and `T₁` in `K`, with `B` algebraic over
`k`, such that `k(B)(T₁)` is dense in `K`. As `k` is algebraically closed, `B ⊆ k`, so `C(T₁)`
is dense in `K`. If `T₁` were algebraic over `C`, it would lie in `k` and `k` would be dense in
`K`, which holds `T` at positive distance from `k`. So `T₁` is transcendental over `C`.

## Main results

* `Singularity.Spectrum.mem_range_of_isAlgebraic`: elements algebraic over an algebraically
  closed field lie in its image.
* `Singularity.Spectrum.exists_dense_transcendental`: an intermediate field holding `T` and `s`
  in which a transcendental `C(T₁)` is dense.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IntermediateField Polynomial

universe u

namespace Singularity.Spectrum

open T3QuotedInputs

/-- **Algebraic over an algebraically closed field.** If `F` is algebraically closed, each
element of an extension that is algebraic over `F` lies in the image of `F`: its minimal
polynomial is irreducible, hence linear. -/
theorem mem_range_of_isAlgebraic {F E : Type*} [Field F] [Field E] [Algebra F E] [IsAlgClosed F]
    {x : E} (hx : IsAlgebraic F x) : x ∈ Set.range (algebraMap F E) :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one F x
    (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hx.isIntegral)))

/-- **A dense transcendental element.** Let `C ⊆ S` be algebraically closed of characteristic
`p`, with `C` complete for `v` and not trivially valued, let `T ∈ S` keep a positive distance
from `C`, let each element of the finite set `s` be a root of a separable polynomial over `C(T)`,
and let every nonzero element of `C(T, s)` have a closer element of `C`. Then `S` embeds, keeping
the valuation, in a valued field with an intermediate field `H` over `C` that holds `T` and `s`,
and an element `a ∈ H` transcendental over `C` such that `C(a)` is dense in `H`. The field is the
completion of `S`, and `a` comes from the theorem of Temkin on fields of type four. -/
theorem exists_dense_transcendental {p : ℕ} [hp : Fact p.Prime] {C S : Type u} [Field C]
    [Field S] [Algebra C S] [IsAlgClosed C] [CharP C p] [IsAlgClosed S] (v : Valuation S ℝ≥0)
    (T : S) (s : Finset S) (hcpl : IsSequentiallyComplete (v.comap (algebraMap C S)))
    (hnt : ∃ c : C, v (algebraMap C S c) ≠ 0 ∧ v (algebraMap C S c) ≠ 1)
    (hδ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ c : C, δ ≤ v (T - algebraMap C S c))
    (hsep : ∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧ ∀ i, P.coeff i ∈ C⟮T⟯)
    (himm : ∀ y ∈ adjoin C (insert T (s : Set S)), y ≠ 0 →
      ∃ c : C, v (y - algebraMap C S c) < v y) :
    ∃ (S₂ : Type u) (_ : Field S₂) (_ : Algebra C S₂) (v₂ : Valuation S₂ ℝ≥0) (ι : S →ₐ[C] S₂),
      (∀ x, v₂ (ι x) = v x) ∧ ∃ H : IntermediateField C S₂, ι T ∈ H ∧ (∀ x ∈ s, ι x ∈ H) ∧
        ∃ a ∈ H, Transcendental C a ∧ ∀ y ∈ H, ∀ ε : ℝ≥0, 0 < ε → ∃ m ∈ C⟮a⟯, v₂ (y - m) < ε := by
  classical
  obtain ⟨c₀, hc₀⟩ := hnt
  obtain ⟨δ, hδ0, hδT⟩ := hδ
  have hvnt : v.IsNontrivial := ⟨⟨_, hc₀⟩⟩
  have hWac : IsAlgClosed (WithVal v) := IsAlgClosed.of_ringEquiv S _ (WithVal.equiv v).symm
  have hSac : IsAlgClosed v.Completion :=
    T3CompletionAlgClosed.completionIsAlgClosed_holds (WithVal v) inferInstance
  let _ : Algebra C v.Completion := ((Hensel.toCompletion v).comp (algebraMap C S)).toAlgebra
  let ι : S →ₐ[C] v.Completion := { Hensel.toCompletion v with commutes' := fun _ => rfl }
  have hι : ∀ x, Valued.v (ι x) = v x := fun x => Hensel.valuation_toCompletion v x
  have hιC : ∀ c : C, Valued.v (algebraMap C v.Completion c) = v (algebraMap C S c) :=
    fun c => hι _
  have hSnt : (Valued.v : Valuation v.Completion ℝ≥0).IsNontrivial :=
    ⟨⟨algebraMap C _ c₀, by rw [hιC]; exact hc₀⟩⟩
  have hchar : CharP v.Completion p :=
    charP_of_injective_algebraMap (algebraMap C v.Completion).injective p
  let W := (Valued.v : Valuation v.Completion ℝ≥0).valuationSubring
  have hlim : ∀ (A : Set v.Completion) y, IsLimit W A y ↔
      ∀ ε : ℝ≥0, 0 < ε → ∃ a ∈ A, Valued.v (y - a) < ε := fun A y =>
    T3BaseChangeHR.isLimit_iff_mem_closure.trans T3PDegreeAtMostM.mem_closure_iff_valuation
  -- The image `k` of `C`.
  let k := (algebraMap C v.Completion).fieldRange
  have hkac : IsAlgClosed k := IsAlgClosed.of_ringEquiv C k (RingEquiv.ofBijective _
    (RingHom.rangeRestrictField_bijective (algebraMap C v.Completion)))
  have hkalg : ∀ x : v.Completion, IsAlgebraic k x → x ∈ k := fun x hx => by
    obtain ⟨y, rfl⟩ := mem_range_of_isAlgebraic hx
    exact y.2
  have hz : ∀ m ∈ k, δ ≤ Valued.v (ι T - m) := fun m hm => by
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hm
    rw [← ι.commutes c, ← map_sub, hι]
    exact hδT c
  have hperf : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a := fun a ha => by
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 ha
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    exact ⟨_, RingHom.mem_fieldRange.2 ⟨b, rfl⟩, by rw [← map_pow, hb]⟩
  have hcpl₂ : IsSequentiallyComplete
      ((Valued.v : Valuation v.Completion ℝ≥0).comap (algebraMap C v.Completion)) := by
    have he : (Valued.v : Valuation v.Completion ℝ≥0).comap (algebraMap C v.Completion) =
        v.comap (algebraMap C S) := Valuation.ext hιC
    rw [he]
    exact hcpl
  have hkcl : IsClosedField W k := fun y hy => by
    by_contra hyk
    obtain ⟨d, hd0, hd⟩ := exists_pos_le_sub_of_notMem_range hcpl₂
      (fun h => hyk (RingHom.mem_fieldRange.2 h))
    obtain ⟨m, hm, hlt⟩ := (hlim _ y).1 hy d hd0
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hm
    exact not_lt.2 (hd c) hlt
  have hE := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation v.Completion ℝ≥0)
  have hknt : ∃ a ∈ k, a ≠ 0 ∧ W.valuation a ≠ 1 := by
    refine ⟨algebraMap C v.Completion c₀, RingHom.mem_fieldRange.2 ⟨c₀, rfl⟩,
      fun h => hc₀.1 ?_, fun h => hc₀.2 ?_⟩
    · rw [← hιC, h, map_zero]
    · rw [← hιC]
      exact hE.eq_one_iff_eq_one.2 h
  have hres : ResidueAlgClosed W k := fun x hx _ =>
    ⟨x, hkalg x hx, by rw [sub_self, map_zero]; exact zero_lt_one⟩
  -- The closure `K` of `k(T, s)` and the closure `M` of `k(T)`.
  let G : Finset v.Completion := s.image ι
  let E := adjoin C (insert (ι T) (G : Set v.Completion))
  let K := E.toSubfield.topologicalClosure
  let M := (Subfield.closure (insert (ι T) (k : Set v.Completion))).topologicalClosure
  have hkK : k ≤ K := fun m hm => by
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hm
    exact Subfield.le_topologicalClosure _ (E.algebraMap_mem c)
  have hzK : ι T ∈ K := Subfield.le_topologicalClosure _ (subset_adjoin C _ (Set.mem_insert _ _))
  have hGK : ∀ g ∈ (G : Set v.Completion), g ∈ K := fun g hg =>
    Subfield.le_topologicalClosure _ (subset_adjoin C _ (Set.mem_insert_of_mem _ hg))
  have hkM : (k : Set v.Completion) ⊆ M := fun m hm =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (Set.mem_insert_of_mem _ hm))
  have hzM : ι T ∈ M := Subfield.le_topologicalClosure _ (Subfield.subset_closure
    (Set.mem_insert _ _))
  have hMlim : ∀ m ∈ M, IsLimit W (Subfield.closure (insert (ι T) (k : Set v.Completion))) m :=
    fun m hm => T3BaseChangeHR.isLimit_iff_mem_closure.2 hm
  have hroot : ∀ g ∈ G, ∃ Q : v.Completion[X], Q ≠ 0 ∧
      (∀ i, Q.coeff i ∈ Subfield.closure (insert (ι T) (k : Set v.Completion))) ∧
        Q.eval g = 0 := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨P, hPs, hPx, hPc⟩ := hsep x hx
    refine ⟨P.map (ι : S →+* v.Completion), hPs.map.ne_zero, fun i => ?_, ?_⟩
    · have hmem : ι (P.coeff i) ∈ C⟮T⟯.map ι := (IntermediateField.mem_map _).2 ⟨_, hPc i, rfl⟩
      rw [adjoin_map, Set.image_singleton] at hmem
      have hmem' : ι (P.coeff i) ∈ (C⟮ι T⟯).toSubfield := hmem
      rw [adjoin_toSubfield] at hmem'
      have hsub : Set.range (algebraMap C v.Completion) ∪ {ι T} ⊆
          insert (ι T) (k : Set v.Completion) := by
        rintro _ (⟨c, rfl⟩ | rfl)
        · exact Or.inr (RingHom.mem_fieldRange.2 ⟨c, rfl⟩)
        · exact Or.inl rfl
      rw [coeff_map]
      exact Subfield.closure_mono hsub hmem'
    · rw [eval_map]
      exact (eval₂_at_apply (p := P) (ι : S →+* v.Completion) x).trans (by rw [hPx, map_zero])
  -- `M(s)` is finite over `M`, hence closed, and it holds `K`.
  have hint : ∀ g ∈ (G : Set v.Completion), IsIntegral M g := by
    intro g hg
    obtain ⟨Q, hQ0, hQc, hQg⟩ := hroot g hg
    obtain ⟨q, hq⟩ := (mem_lifts (f := algebraMap M v.Completion) Q).1
      ((lifts_iff_coeff_lifts Q).2 fun i =>
        ⟨⟨Q.coeff i, Subfield.le_topologicalClosure _ (hQc i)⟩, rfl⟩)
    refine IsAlgebraic.isIntegral ⟨q, fun h => hQ0 ?_, ?_⟩
    · rw [← hq, h, Polynomial.map_zero]
    · rw [aeval_def, ← eval_map, hq, hQg]
  let L := (adjoin M (G : Set v.Completion)).toSubfield
  have hML : M ≤ L := fun m hm => (adjoin M (G : Set v.Completion)).algebraMap_mem ⟨m, hm⟩
  have hfin : FiniteDimensional M (Subfield.extendScalars hML) := finiteDimensional_adjoin hint
  have hLcl : IsClosed (L : Set v.Completion) :=
    T3TameClosureDescent.isClosed_of_finiteDimensional hML (Subfield.isClosed_topologicalClosure _)
      ⟨algebraMap C _ c₀, hkM (RingHom.mem_fieldRange.2 ⟨c₀, rfl⟩), by rw [hιC]; exact hc₀⟩
  have hEL : E.toSubfield ≤ L := by
    show (adjoin C _).toSubfield ≤ L
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | rfl | hg)
    · exact hML (hkM (RingHom.mem_fieldRange.2 ⟨c, rfl⟩))
    · exact hML hzM
    · exact subset_adjoin M _ hg
  have hKL : K ≤ L := Subfield.topologicalClosure_minimal _ hEL hLcl
  -- Each nonzero element of `K` has a closer element of `k`.
  have hEmap : E = (adjoin C (insert T (s : Set S))).map ι := by
    show adjoin C (insert (ι T) ((s.image ι : Finset v.Completion) : Set v.Completion)) = _
    rw [adjoin_map, Set.image_insert_eq, Finset.coe_image]
  have happrox : IsAlgApprox W k K := by
    refine T3TameClosedField.isAlgApprox_iff.2 fun x hx hx0 => ?_
    have hvx : 0 < Valued.v x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx0)
    have hx' : x ∈ closure (E.toSubfield : Set v.Completion) := hx
    obtain ⟨y, hyE, hxy⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.1 hx' _ hvx
    have hyx : Valued.v y = Valued.v x :=
      Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have hyE' : y ∈ (adjoin C (insert T (s : Set S))).map ι := by
      rw [← hEmap]
      exact hyE
    obtain ⟨y', hy', rfl⟩ := (IntermediateField.mem_map _).1 hyE'
    have hy0 : y' ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hyx
      exact hvx.ne hyx
    obtain ⟨c, hc⟩ := himm y' hy' hy0
    refine ⟨algebraMap C v.Completion c,
      isAlgebraic_algebraMap (⟨_, RingHom.mem_fieldRange.2 ⟨c, rfl⟩⟩ : k), ?_⟩
    have h1 : Valued.v (ι y' - algebraMap C v.Completion c) < Valued.v x := by
      rw [← ι.commutes c, ← map_sub, hι, ← hyx, hι]
      exact hc
    rw [← sub_add_sub_cancel x (ι y')]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hxy h1)
  -- The theorem of Temkin.
  have hcoord : ∃ z ∈ K, ¬ IsLimit W {x | IsAlgebraic k x} z ∧ ∃ G' : Finset v.Completion,
      (∀ g ∈ G', g ∈ K ∧ ∃ f : Polynomial v.Completion, f ≠ 0 ∧
        (∀ i, IsLimit W (Subfield.closure (insert z (k : Set v.Completion))) (f.coeff i)) ∧
          f.eval g = 0) ∧
      ∀ y ∈ K, y ∈ Subfield.closure ((G' : Set v.Completion) ∪
        {x | IsLimit W (Subfield.closure (insert z (k : Set _))) x}) := by
    refine ⟨ι T, hzK, fun h => ?_, G, fun g hg => ?_, fun y hy => ?_⟩
    · obtain ⟨m, hm, hlt⟩ := (hlim _ _).1 h δ hδ0
      exact not_lt.2 (hz m (hkalg m hm)) hlt
    · obtain ⟨Q, hQ0, hQc, hQg⟩ := hroot g hg
      exact ⟨hGK g hg, Q, hQ0, fun i => isLimit_of_mem W (hQc i), hQg⟩
    · have hyL : y ∈ (adjoin M (G : Set v.Completion)).toSubfield := hKL hy
      rw [adjoin_toSubfield] at hyL
      refine Subfield.closure_mono ?_ hyL
      rintro _ (⟨m, rfl⟩ | hg)
      · exact Or.inr (hMlim _ m.2)
      · exact Or.inl hg
  obtain ⟨B, T₁, hB, hT₁, hlimK⟩ := T3Main.temkinTypeFourSplit_holds p hp.out v.Completion W
    (T3RankOneDim.ringKrullDim_valuationSubring_eq_one _) T3BaseChangeHR.isSeqComplete k K hperf
    hkcl hknt hres (T3BaseChangeHR.isClosedField_iff.2 (Subfield.isClosed_topologicalClosure _))
    ⟨hkK, hcoord, happrox⟩
  have hBk : ∀ b ∈ B, b ∈ k := fun b hb => hkalg b (hB b hb).2
  -- `T₁` is transcendental over `C`, and `C(T₁)` is dense in `K`.
  have htr : Transcendental C T₁ := fun halg => by
    obtain ⟨c, hc⟩ := mem_range_of_isAlgebraic halg
    have hle : Subfield.closure (insert T₁ ((k : Set v.Completion) ∪ B)) ≤ k := by
      rw [Subfield.closure_le]
      rintro _ (rfl | hm | hb)
      · exact RingHom.mem_fieldRange.2 ⟨c, hc⟩
      · exact hm
      · exact hBk _ hb
    obtain ⟨m, hm, hlt⟩ := (hlim _ _).1 (hlimK _ hzK) δ hδ0
    exact not_lt.2 (hz m (hle hm)) hlt
  let H : IntermediateField C v.Completion :=
    K.toIntermediateField fun c => hkK (RingHom.mem_fieldRange.2 ⟨c, rfl⟩)
  refine ⟨v.Completion, inferInstance, inferInstance, Valued.v, ι, hι, H, hzK,
    fun x hx => hGK _ (Finset.mem_coe.2 (Finset.mem_image_of_mem ι hx)), T₁, hT₁, htr,
    fun y hy ε hε => ?_⟩
  obtain ⟨m, hm, hlt⟩ := (hlim _ y).1 (hlimK y hy) ε hε
  have hle : Subfield.closure (insert T₁ ((k : Set v.Completion) ∪ B)) ≤ C⟮T₁⟯.toSubfield := by
    rw [Subfield.closure_le]
    rintro _ (rfl | hm | hb)
    · exact mem_adjoin_simple_self C _
    · obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hm
      exact C⟮T₁⟯.algebraMap_mem c
    · obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 (hBk _ hb)
      exact C⟮T₁⟯.algebraMap_mem c
  exact ⟨m, hle hm, hlt⟩

end Singularity.Spectrum
