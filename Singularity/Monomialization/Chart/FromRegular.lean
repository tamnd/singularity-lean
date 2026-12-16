/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Regular
import Singularity.Monomialization.Chart.Trivial

/-!
# A monomial chart from a regular system of parameters

Steps 4 and 5 of the proof of Proposition 17.2.13 of Volume 10 of the handbook. Let `L` be a
subfield of `Ω` with `rr(L) = r` and `s(L) = s`, let `B` be an affine model of `L` whose local
ring `R = R_B` is local, and let `u` be a regular system of parameters of `R`. Assume that the
values of the members of `u` span a `ℚ`-space of dimension at least `r`, and that `R` contains `s`
elements with algebraically independent residues. Then `L` has a monomial chart with model `B`.

## Main results

* `exists_isMonomialChart_of_isRegularSystemOfParameters`: Steps 4 and 5 of the proof of
  Proposition 17.2.13.

## The proof

The values of the members of `u` lie in the `ℚ`-span of the values of `L`, which has dimension
`r`, so they span a space of dimension exactly `r`, and `r` members `z` of `u` have
`ℚ`-independent values. The other members of `u` are the coordinates `y`. As in the proof of
Lemma 13.1.8(a), the residue map embeds the residue field `κ(R)` into `κ`. Over the perfect
field `k` the residue field `κ(R)` has a separating transcendence basis, and its lifts to `R`
are the coordinates `w`. Their residues lie in the residue field of `L`, so their number `t` is
at most `s`; and the `s` given elements of `R` with independent residues give `s ≤ t`. The
formula D1 (Lemma 3.43.2) gives `dim R + t = trdeg_k L`, and `dim R` is the number of members of
`u`. So (C4) holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Steps 4 and 5 of the proof of Proposition 17.2.13.** Let `k` be perfect, let `L` be a
subfield of `Ω` with `rr(L) = r` and `s(L) = s`, and let `B` be an affine model of `L` whose ring
`R = R_B` is local. Let `u` be a regular system of parameters of `R` whose values span a
`ℚ`-space of dimension at least `r`, and let `w₀` be `s` elements of `R` with algebraically
independent residues. Then `L` has a monomial chart with model `B`: its coordinates `z, y` are the
members of `u`, with `z` of `ℚ`-independent values. -/
theorem exists_isMonomialChart_of_isRegularSystemOfParameters [PerfectField k]
    {L : IntermediateField k (HahnSeries ℝ κ)} {B : Subalgebra k (HahnSeries ℝ κ)}
    (hB : IsAffineModelIn L B) [IsLocalRing (localRing B)] {u : Finset (localRing B)}
    (hu : IsRegularSystemOfParameters u) {r s : ℕ} (hr : ratRank L = r)
    (hs : residueTrdeg L = s)
    (hS : r ≤ Module.finrank ℚ (Submodule.span ℚ
      (Set.range fun x : u => ((x : localRing B) : HahnSeries ℝ κ).order)))
    (w₀ : Fin s → HahnSeries ℝ κ) (hw₀ : ∀ l, w₀ l ∈ localRing B)
    (hw₀i : AlgebraicIndependent k fun l => residue (w₀ l)) :
    ∃ C : Chart k κ, C.model = B ∧ IsMonomialChart L C := by
  classical
  have hA := hB.2.2.2
  have : Algebra.EssFiniteType k (localRing B) := essFiniteType_localRing hA hB.1
  have : IsNoetherianRing (localRing B) := Algebra.EssFiniteType.isNoetherianRing k (localRing B)
  have hsub : ∀ f : localRing B, (f : HahnSeries ℝ κ) ∈ L := fun f => hB.localRing_subset f.2
  -- The formula D1: `dim R + trdeg_k κ(R) = trdeg_k L`.
  obtain ⟨d, t, hd, ht, hL⟩ : ∃ d t : ℕ, ringKrullDim (localRing B) = d ∧
      Algebra.trdeg k (IsLocalRing.ResidueField (localRing B)) = t ∧
        Algebra.trdeg k L = (d + t : ℕ) := by
    let i : localRing B →+* L :=
      { toFun := fun f => ⟨f, hsub f⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let : Algebra (localRing B) L := i.toAlgebra
    have : IsScalarTower k (localRing B) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FaithfulSMul (localRing B) L := (faithfulSMul_iff_algebraMap_injective _ _).2
      fun a b h => Subtype.ext (congrArg (fun z : L => (z : HahnSeries ℝ κ)) h)
    have : IsFractionRing (localRing B) L := IsFractionRing.of_field _ _ fun z => by
      obtain ⟨a, ha, b, hb, -, hz⟩ := hB.2.2.1 z z.2
      exact ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩,
        Subtype.ext (by rw [hz]; rfl)⟩
    exact Singularity.Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add k (R := localRing B) L
  -- The residue map embeds `κ(R)` into `κ`.
  let φ : localRing B →ₐ[k] κ := residueHom hA
  have hker : ∀ f ∈ IsLocalRing.maximalIdeal (localRing B), φ f = 0 := fun f hf =>
    (residueHom_eq_zero_iff hA).2 ((mem_maximalIdeal_localRing hA).1 hf)
  let ψ : IsLocalRing.ResidueField (localRing B) →ₐ[k] κ := Ideal.Quotient.liftₐ _ φ hker
  have hψ : Function.Injective ψ := ψ.toRingHom.injective
  have hψr (f : localRing B) :
      ψ (IsLocalRing.residue (localRing B) f) = residue (f : HahnSeries ℝ κ) := rfl
  -- `s ≤ t`: the residues of `w₀` are independent in `κ(R)`.
  have hst : s ≤ t := by
    have h : AlgebraicIndependent k fun l =>
        IsLocalRing.residue (localRing B) ⟨w₀ l, hw₀ l⟩ :=
      AlgebraicIndependent.of_comp ψ hw₀i
    have := h.lift_cardinalMk_le_trdeg
    rw [ht, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast] at this
    exact_mod_cast this
  -- A separating transcendence basis of `κ(R)` and its lifts `w`.
  have : Algebra.EssFiniteType k (IsLocalRing.ResidueField (localRing B)) :=
    inferInstanceAs
      (Algebra.EssFiniteType k (localRing B ⧸ IsLocalRing.maximalIdeal (localRing B)))
  obtain ⟨T, hTb, hTsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField k
      (IsLocalRing.ResidueField (localRing B))
  have hTcard : Fintype.card T = t := by
    have h := hTb.cardinalMk_eq_trdeg
    rw [ht, Cardinal.mk_fintype] at h
    exact_mod_cast h
  let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq hTcard).symm
  let lift := Function.surjInv (IsLocalRing.residue_surjective (R := localRing B))
  let w : Fin t → HahnSeries ℝ κ := fun l =>
    ((lift (eT l : IsLocalRing.ResidueField (localRing B)) : localRing B) : HahnSeries ℝ κ)
  have hw (l : Fin t) : residue (w l) = ψ (eT l) := by
    rw [← Function.surjInv_eq (IsLocalRing.residue_surjective (R := localRing B))
      (eT l : IsLocalRing.ResidueField (localRing B))]
    rfl
  have hwrange : (Set.range fun l => residue (w l)) = ψ '' (T : Set _) := by
    rw [show (fun l => residue (w l)) = ψ ∘ ((↑) : T → _) ∘ eT from funext hw, Set.range_comp,
      eT.surjective.range_comp]
    congr 1
    ext x
    simp
  -- `t ≤ s`: the residues of `w` lie in the residue field of `L`.
  have hts : t ≤ s := by
    let A := IntermediateField.adjoin k (residueSet L)
    have hmem (l : Fin t) : residue (w l) ∈ A := IntermediateField.subset_adjoin k _
      ⟨w l, ⟨hsub _, absVal_le_one_of_mem_localRing hA (lift _).2⟩, rfl⟩
    have h : AlgebraicIndependent k fun l => (⟨residue (w l), hmem l⟩ : A) := by
      refine AlgebraicIndependent.of_comp A.val ?_
      show AlgebraicIndependent k fun l => residue (w l)
      rw [show (fun l => residue (w l)) = ψ ∘ ((↑) : T → _) ∘ eT from funext hw]
      exact (hTb.1.comp eT eT.injective).map' hψ
    have hA' : Algebra.trdeg k A = s := hs
    have := h.lift_cardinalMk_le_trdeg
    rw [Cardinal.mk_fin, hA', Cardinal.lift_natCast, Cardinal.lift_natCast] at this
    exact_mod_cast this
  have hts' : t = s := le_antisymm hts hst
  -- The values of `u` span a `ℚ`-space of dimension `r`.
  let v : u → ℝ := fun x => ((x : localRing B) : HahnSeries ℝ κ).order
  set V := Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}
  have hVr : Module.rank ℚ V = r := hr
  have : Module.Finite ℚ V := Module.finite_of_rank_eq_nat hVr
  have hSV : Submodule.span ℚ (Set.range v) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    by_cases h0 : ((x : localRing B) : HahnSeries ℝ κ) = 0
    · simp [v, h0]
    · exact Submodule.subset_span ⟨_, hsub _, h0, rfl⟩
  have hSr : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = r :=
    le_antisymm ((Submodule.finrank_mono hSV).trans (Module.finrank_eq_of_rank_eq hVr).le) hS
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ v
  have : Finite ι := Finite.of_injective a ha
  let : Fintype ι := Fintype.ofFinite ι
  have hιr : Fintype.card ι = r := by
    rw [← hSr, ← hspan, finrank_span_eq_card hli]
  -- The coordinates `z` and `y`.
  let c := Fintype.card {x : u // x ∉ Set.range a}
  let E : Fin r ⊕ Fin c ≃ u :=
    (Equiv.sumCongr ((Fintype.equivFinOfCardEq hιr).symm.trans (Equiv.ofInjective a ha))
      (Fintype.equivFin _).symm).trans (Equiv.sumCompl (· ∈ Set.range a))
  have hcard : r + c = d := by
    have h1 := Fintype.card_congr E
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := hu.2
    rw [hd] at h2
    rw [h1]
    exact_mod_cast h2
  have hmax (x : u) : (x : localRing B) ∈ IsLocalRing.maximalIdeal (localRing B) := by
    rw [← hu.1]
    exact Ideal.subset_span x.2
  have hsum (F : u → HahnSeries ℝ κ) : ∑ x : u, F x =
      ∑ i, F (E (Sum.inl i)) + ∑ j, F (E (Sum.inr j)) := by
    rw [← Equiv.sum_comp E, Fintype.sum_sum_type]
  have hli' :
      LinearIndependent ℚ fun i => ((E (Sum.inl i) : localRing B) : HahnSeries ℝ κ).order :=
    hli.comp _ (Fintype.equivFinOfCardEq hιr).symm.injective
  refine ⟨{ model := B, r := r, c := c, s := t
            z := fun i => ((E (Sum.inl i) : localRing B) : HahnSeries ℝ κ)
            y := fun j => ((E (Sum.inr j) : localRing B) : HahnSeries ℝ κ)
            w := w }, rfl,
    { model := hB
      z_mem := fun i => (E (Sum.inl i) : localRing B).2
      y_mem := fun j => (E (Sum.inr j) : localRing B).2
      w_mem := fun l => (lift _).2
      z_ne_zero := fun i h0 => hli'.ne_zero i (by
        rw [show ((E (Sum.inl i) : localRing B) : HahnSeries ℝ κ) = 0 from h0,
          HahnSeries.order_zero])
      absVal_z_lt_one := fun i => (mem_maximalIdeal_localRing hA).1 (hmax _)
      absVal_y_lt_one := fun j => (mem_maximalIdeal_localRing hA).1 (hmax _)
      maximalIdeal := fun f hf => ?_
      residue_algebraicIndependent := ?_
      residue_isSeparable := fun f hf => ?_
      card_eq_trdeg := ?_
      order_linearIndependent := hli'.restrict_scalars' ℤ
      r_eq := hr.symm
      s_eq := by rw [hs, ← hts'] }⟩
  · constructor
    · intro h1
      have hfm : (⟨f, hf⟩ : localRing B) ∈ IsLocalRing.maximalIdeal (localRing B) :=
        (mem_maximalIdeal_localRing hA).2 h1
      rw [← hu.1] at hfm
      obtain ⟨g, hg⟩ := Submodule.mem_span_finset'.1 hfm
      refine ⟨fun i => (g (E (Sum.inl i)) : HahnSeries ℝ κ),
        fun j => (g (E (Sum.inr j)) : HahnSeries ℝ κ), fun i => (g _).2, fun j => (g _).2, ?_⟩
      have h2 :
          ∑ x : u, (g x : HahnSeries ℝ κ) * ((x : localRing B) : HahnSeries ℝ κ) = f := by
        have h3 := congrArg (fun z : localRing B => (z : HahnSeries ℝ κ)) hg
        simpa only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul] using h3
      rw [← h2]
      exact hsum fun x => (g x : HahnSeries ℝ κ) * ((x : localRing B) : HahnSeries ℝ κ)
    · rintro ⟨g, h, hg, hh, rfl⟩
      let F : localRing B := ∑ i, ⟨g i, hg i⟩ * (E (Sum.inl i) : localRing B) +
        ∑ j, ⟨h j, hh j⟩ * (E (Sum.inr j) : localRing B)
      have hF : F ∈ IsLocalRing.maximalIdeal (localRing B) :=
        Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmax _))
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hmax _))
      have h2 := (mem_maximalIdeal_localRing hA).1 hF
      simpa only [F, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum,
        MulMemClass.coe_mul] using h2
  · have h := (hTb.1.comp eT eT.injective).map' hψ
    rw [show ψ ∘ ((↑) : T → _) ∘ eT = fun l => residue (w l) from (funext hw).symm] at h
    exact h
  · have h := isSeparable_map ψ (IntermediateField.adjoin k (T : Set _))
      (Algebra.IsSeparable.isSeparable _ (IsLocalRing.residue (localRing B) ⟨f, hf⟩))
    rwa [IntermediateField.adjoin_map, ← hwrange, hψr] at h
  · show ((r + c + t : ℕ) : Cardinal) = _
    rw [hL, hcard]

end Singularity.Monomialization
