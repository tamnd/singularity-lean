/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisSeparable
import Singularity.Flows.Bridge
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.Induction.Relative
import Singularity.Monomialization.Main.Density
import Singularity.Monomialization.Main.PositiveDistance
import Singularity.Monomialization.Main.SeparableDescent

/-!
# A zero distance gives a terminal pair

Proposition 17.2.2 and Theorem 17.2.3 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed: if the coordinate distance of `x` in a separating transcendence basis `s` of a function field `L` in `Ω` is `0`, then `(l, x)` is a terminal pair for `L` for some field `l` with `k(s ∖ {x}) ⊆ l ⊆ k(s ∖ {x})^s ∩ L^h`. With Theorem 17.1.6, a function field in `Ω` over a perfect field without bounded derivations has a terminal pair (Theorem 17.2.3), and with Lemma 14.2.2 a function field of corank `0` has bounded derivations (Corollary 17.2.4). By Proposition 17.1.7, bounded derivations is thickness for some finite `p`-basis, so a function field of corank `0` is thick.

## Main results

* `ratRank_le_of_forall_exists_absVal_sub_lt`, `residueTrdeg_le_of_forall_exists_absVal_sub_lt`: a field `G` whose elements are limits of elements of `F` has `rr(G) ≤ rr(F)` and `s(G) ≤ s(F)`.
* `mem_valuationClosure_iff`: the closure of a subfield `C` of `Ω` is the set of limits of elements of `C`.
* `transcendental_of_algebraicIndependent`: an element `x` of an algebraically independent finite set `s` is transcendental over `k(s ∖ {x})`.
* `exists_absVal_ne_one_of_distance_eq_zero`: Step 1 of the book's proof, the absolute value is nontrivial on `M`.
* `hasBoundedDerivations_iff_exists_isThickValuation`: Proposition 17.1.7.
* `exists_isTerminalPair_of_coordinateDistance_eq_zero`: Proposition 17.2.2.
* `exists_isTerminalPair_of_not_hasBoundedDerivations`: Theorem 17.2.3.
* `hasBoundedDerivations_of_corank_eq_zero`, `exists_isThickValuation_of_corank_eq_zero`: Corollary 17.2.4.

## The proof

Put `M = k(s ∖ {x})`, let `C` be the algebraic closure of `M` in `Ω` and `M^s` the separable closure. Step 1 is the book's: if the absolute value were trivial on `M`, it would be trivial on `C`, and elements `c, c' ∈ C` with `|x - c'| < |x - c| < 1` would give `0 < |c - c'| < 1`. By (H7) every element of `C` is a limit of elements of `M^s`.

Step 2 uses the closure `G` of `C` in place of the completion. It contains `M` and `x`, so `L`, which is algebraic over `M(x) = k(s)`, is algebraic over `G`, and A.5.3 for single elements (`exists_absVal_sub_lt_of_isAlgebraic`) makes every element of `L` a limit of elements of `C`, hence of `M^s`. It is separable over `M^s(x)`, so it lies in `(M^s(x))^h` by (H1). Step 3 is Lemma 17.2.1.

Step 4 differs from the book in its route. Every element of `L` is a limit of elements of `C`, so its value and, when it has absolute value at most `1`, its residue are those of an element of `C`. Hence `rr(L) ≤ rr(C) = rr(M)` and `s(L) ≤ s(C) = s(M)`, and `l` is algebraic over `M`, so `rr(l) = rr(M) = rr(L)` and `s(l) = s(M) = s(L)`. The book compares `l(x)` with `l` instead.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Let `F` and `G` be subfields of `Ω` such that every element of `G` is a limit of elements of `F`. Then `rr(G) ≤ rr(F)`: a nonzero `z ∈ G` has the value of an element `c ∈ F` with `|z - c| < |z|`. -/
theorem ratRank_le_of_forall_exists_absVal_sub_lt {F G : IntermediateField k (HahnSeries ℝ κ)}
    (h : ∀ z ∈ G, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, absVal (z - c) < ε) : ratRank G ≤ ratRank F :=
  Submodule.rank_mono (Submodule.span_mono fun _ ⟨f, hf, h0, hx⟩ => by
    obtain ⟨c, hc, hlt⟩ := h f hf (absVal f) ((Valuation.pos_iff _).2 h0)
    have hcf : absVal c = absVal f := by
      have := Valuation.map_sub_eq_of_lt_left absVal hlt
      rwa [sub_sub_cancel] at this
    have hc0 : c ≠ 0 := (Valuation.ne_zero_iff _).1 (hcf ▸ (Valuation.ne_zero_iff _).2 h0)
    exact ⟨c, hc, hc0, (order_eq_of_absVal_eq hc0 h0 hcf).trans hx⟩)

/-- Let `F` and `G` be subfields of `Ω` such that every element of `G` is a limit of elements of `F`. Then `s(G) ≤ s(F)`: a `z ∈ G` with `|z| ≤ 1` has the residue of an element `c ∈ F` with `|z - c| < 1`. -/
theorem residueTrdeg_le_of_forall_exists_absVal_sub_lt {F G : IntermediateField k (HahnSeries ℝ κ)}
    (h : ∀ z ∈ G, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, absVal (z - c) < ε) :
    residueTrdeg G ≤ residueTrdeg F := by
  refine trdeg_le_of_le (IntermediateField.adjoin.mono k _ _ ?_)
  rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
  obtain ⟨c, hc, hlt⟩ := h f hf 1 one_pos
  refine ⟨c, ⟨hc, ?_⟩, (residue_eq_of_absVal_sub_lt_one hlt).symm⟩
  calc absVal c = absVal (f - (f - c)) := by rw [sub_sub_cancel]
    _ ≤ max (absVal f) (absVal (f - c)) := Valuation.map_sub _ _ _
    _ ≤ 1 := max_le hf1 hlt.le

/-- The closure in `Ω` of a subfield `C` (`Singularity.valuationClosure`, for the valuation ring of the absolute value of `Ω`) is the set of limits of elements of `C`. -/
theorem mem_valuationClosure_iff {C : IntermediateField k (HahnSeries ℝ κ)} {z : HahnSeries ℝ κ} :
    z ∈ valuationClosure C (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring ↔
      ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ C, absVal (z - c) < ε := by
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0)
  refine ⟨fun hz ε hε => ?_, fun hz y hy => ?_⟩
  · obtain ⟨y, hy0, hy⟩ : ∃ y : HahnSeries ℝ κ, y ≠ 0 ∧ absVal y ≤ ε := by
      set t : HahnSeries ℝ κ := HahnSeries.single (1 : ℝ) (1 : κ)
      have ht : absVal t < 1 := absVal_lt_one_of_order_pos
        (by rw [HahnSeries.order_single one_ne_zero]; exact one_pos)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht
      exact ⟨t ^ n, pow_ne_zero n (HahnSeries.single_ne_zero one_ne_zero),
        ((map_pow _ _ _).trans_lt hn).le⟩
    obtain ⟨c, hc⟩ := hz y hy0
    exact ⟨c, c.2, (hW.lt_iff_lt.2 hc).trans_le hy⟩
  · obtain ⟨c, hc, hzc⟩ := hz (absVal y) ((Valuation.pos_iff _).2 hy)
    exact ⟨⟨c, hc⟩, hW.lt_iff_lt.1 hzc⟩

/-- Let `s` be a finite subset of a subfield `L` of `Ω`, algebraically independent over `k`, and `x ∈ s`. Then `x` is transcendental over `k(s ∖ {x})`. -/
theorem transcendental_of_algebraicIndependent {L : IntermediateField k (HahnSeries ℝ κ)}
    {s : Finset L} (hs : AlgebraicIndependent k ((↑) : s → L)) {x : L} (hx : x ∈ s) :
    Transcendental (IntermediateField.adjoin k
      (((↑) : L → HahnSeries ℝ κ) '' ((s : Set L) \ {x}))) (x : HahnSeries ℝ κ) := by
  set φ : s → HahnSeries ℝ κ := fun i => ((i : L) : HahnSeries ℝ κ)
  have hφ : AlgebraicIndependent k φ := hs.map' (f := L.val) Subtype.val_injective
  have himg : φ '' {i | i ≠ ⟨x, hx⟩} = ((↑) : L → HahnSeries ℝ κ) '' ((s : Set L) \ {x}) := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, ⟨i.2, fun h => hi (Subtype.ext h)⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
      exact ⟨⟨y, hy⟩, fun h => hyx (congrArg Subtype.val h), rfl⟩
  rw [← himg, IntermediateField.transcendental_adjoin_iff]
  exact hφ.transcendental_adjoin (s := {i | i ≠ ⟨x, hx⟩}) (i := ⟨x, hx⟩) fun h => h rfl

/-- **Step 1 of the proof of Proposition 17.2.2**: let `M` be a subfield of `Ω` and `x ∈ Ω` transcendental over `M` at distance `0` from the algebraic closure `C` of `M` in `Ω`. Then the absolute value is nontrivial on `M`. Otherwise it is trivial on `C`, and `c, c' ∈ C` with `|x - c'| < |x - c| < 1` give `0 < |c - c'| < 1`. -/
theorem exists_absVal_ne_one_of_distance_eq_zero {M : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (hx : Transcendental M x)
    (h0 : distance ((algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k) x = 0) :
    ∃ c ∈ M, absVal c ≠ 0 ∧ absVal c ≠ 1 := by
  set C := (algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k
  by_contra hM
  push Not at hM
  -- The absolute value is trivial on `C`.
  have hC : ∀ c ∈ C, c ≠ 0 → absVal c = 1 := by
    intro c hc hc0
    obtain ⟨p, hp, hpc⟩ := mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars k).1 hc)
    obtain ⟨m, hm, -, hmem⟩ := exists_nsmul_order_mem_valueGroup hc0 hp hpc
    obtain ⟨f, hf, hf0, hfo⟩ := mem_valueGroup.1 hmem
    have hf1 : absVal f = 1 := hM f hf ((Valuation.ne_zero_iff _).2 hf0)
    have hford : f.order = 0 := (order_eq_of_absVal_eq hf0 one_ne_zero
      (hf1.trans (map_one absVal).symm)).trans HahnSeries.order_one
    have hcord : c.order = 0 := by
      rw [hford, nsmul_eq_mul] at hfo
      exact (mul_eq_zero.1 hfo.symm).resolve_left (Nat.cast_ne_zero.2 hm.ne')
    rw [absVal_of_ne_zero hc0, hcord, neg_zero, Real.exp_zero, Real.toNNReal_one]
  have hxC : ∀ c ∈ C, 0 < absVal (x - c) := fun c hc => (Valuation.pos_iff _).2
    (sub_ne_zero.2 fun h => hx (by
      rw [h]
      exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars k).1 hc)))
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_distance_lt (F := C) (by rw [h0]; exact one_pos)
  obtain ⟨c', hc', hlt'⟩ := exists_lt_of_distance_lt (F := C) (by rw [h0]; exact hxC c hc)
  have hne : c' - c ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hlt'
    exact lt_irrefl _ hlt'
  have h1 : absVal (c' - c) < 1 :=
    calc absVal (c' - c) = absVal ((x - c) - (x - c')) := by rw [sub_sub_sub_cancel_left]
      _ ≤ max (absVal (x - c)) (absVal (x - c')) := Valuation.map_sub _ _ _
      _ < 1 := max_lt hlt (hlt'.trans hlt)
  exact h1.ne (hC _ (sub_mem hc' hc) hne)

/-- **Proposition 17.1.7**, bounded derivations and thickness, over a perfect field `k` of characteristic `p`: a function field `L` in `Ω` has bounded derivations if and only if its valuation is thick for some finite `p`-basis of `L` (Definition 16.4.1). The book's proof is Theorem 16.4.2, (i) is equivalent to (vi), which is `isThick_iff_isThickValuation` for one `p`-basis, and `L` has a finite `p`-basis, a separating transcendence basis (Volume 1, Proposition 6.2.5). By `isThick_iff_isThickValuation` the valuation is then thick for every finite `p`-basis. -/
theorem hasBoundedDerivations_iff_exists_isThickValuation {p : ℕ} [Fact p.Prime] [CharP k p]
    [PerfectField k] {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L) :
    HasBoundedDerivations L ↔ ∃ B : Finset L, IsThickValuation L p B := by
  refine ⟨fun h => ?_, fun ⟨B, hB⟩ => (isThick_iff_isThickValuation hB.1).2 hB⟩
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨s, hs, hsep⟩ := exists_isSeparatingBasisIn hL
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → L))) L := by
    rw [Subtype.range_coe_subtype]
    exact hsep
  have hB := Singularity.Algebra.isPBasis_of_algebraicIndependent (p := p) hs.1
  exact ⟨_, (isThick_iff_isThickValuation hB).1 h⟩

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Proposition 17.2.2**, a zero distance gives a terminal pair, in the big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed: if a function field `L` in `Ω` has a separating transcendence basis `s` and the coordinate distance of `x ∈ s` is `0`, then `(l, x)` is a terminal pair for `L` for some subfield `l` of `Ω` with `M ⊆ l ⊆ M^s ∩ L^h`, where `M = k(s ∖ {x})`. The field `l` is finitely generated over `k`, by Lemma 17.2.1. -/
theorem exists_isTerminalPair_of_coordinateDistance_eq_zero
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L) {s : Finset L}
    (hs : IsSeparatingBasisIn L s) {x : L} (hx : x ∈ s) (h0 : coordinateDistance s x = 0) :
    ∃ l : IntermediateField k (HahnSeries ℝ κ),
      IntermediateField.adjoin k (((↑) : L → HahnSeries ℝ κ) '' ((s : Set L) \ {x})) ≤ l ∧
      l ≤ (separableClosure (IntermediateField.adjoin k
          (((↑) : L → HahnSeries ℝ κ) '' ((s : Set L) \ {x}))) (HahnSeries ℝ κ)).restrictScalars k ⊓
        henselizationIn L ∧
      IsTerminalPair L l x := by
  classical
  set T : HahnSeries ℝ κ := (x : HahnSeries ℝ κ)
  set S : Set L := (s : Set L) \ {x}
  set M : IntermediateField k (HahnSeries ℝ κ) :=
    IntermediateField.adjoin k (((↑) : L → HahnSeries ℝ κ) '' S)
  set C := (algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k
  set Ms := (separableClosure M (HahnSeries ℝ κ)).restrictScalars k
  have hd0 : distance C T = 0 := h0
  have hML : M ≤ L := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have hFL : adjoinOne M T ≤ L := adjoinOne_le hML x.2
  have hsF : ∀ y ∈ (s : Set L), (y : HahnSeries ℝ κ) ∈ adjoinOne M T := fun y hy => by
    by_cases hyx : y = x
    · rw [hyx]
      exact mem_adjoinOne_self
    · exact le_adjoinOne M T (IntermediateField.subset_adjoin k _ ⟨y, ⟨hy, hyx⟩, rfl⟩)
  have hMC : M ≤ C := fun c hc =>
    IntermediateField.algebraMap_mem (algebraicClosure M (HahnSeries ℝ κ)) (⟨c, hc⟩ : M)
  have hCalg : ∀ y ∈ C, IsAlgebraic M y := fun _ hy => mem_algebraicClosure_iff.1 hy
  have hCcl : ∀ a, IsAlgebraic C a → a ∈ C := fun _ ha =>
    mem_algebraicClosure_iff.2 (isAlgebraic_trans hMC hCalg ha)
  have hxM : Transcendental M T := transcendental_of_algebraicIndependent hs.1.1 hx
  -- Step 1: the absolute value is nontrivial on `M`, and `M^s` is dense in `C` by (H7).
  have hMnt := exists_absVal_ne_one_of_distance_eq_zero hxM h0
  have hCMs : ∀ c ∈ C, ∀ ε : ℝ≥0, 0 < ε → ∃ a ∈ Ms, absVal (c - a) < ε := fun c hc ε hε => by
    obtain ⟨a, ha, hlt⟩ := exists_isSeparable_absVal_sub_lt hMnt (hCalg c hc) hε
    exact ⟨a, mem_separableClosure_iff.2 ha, (Valuation.map_sub_swap _ _ _).trans_lt hlt⟩
  -- Step 2: every element of `L` is a limit of elements of `C`, through the closure `G` of `C`.
  set G := (valuationClosure C
    (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring).restrictScalars k
  have hFG : adjoinOne M T ≤ G := adjoinOne_le
    (fun c hc => mem_valuationClosure_iff.2 fun ε hε =>
      ⟨c, hMC hc, by rw [sub_self, map_zero]; exact hε⟩)
    (mem_valuationClosure_iff.2 fun ε hε => exists_lt_of_distance_lt (by rw [hd0]; exact hε))
  have : Algebra.IsSeparable (IntermediateField.adjoin k (s : Set L)) L := hs.2
  have hLalg : ∀ z ∈ L, IsAlgebraic (adjoinOne M T) z := fun z hz =>
    (isSeparable_of_subset hsF z hz).isIntegral.isAlgebraic
  have hLC : ∀ z ∈ L, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ C, absVal (z - c) < ε := fun z hz _ hε =>
    exists_absVal_sub_lt_of_isAlgebraic hCcl (fun _ hy => mem_valuationClosure_iff.1 hy)
      (isAlgebraic_of_le hFG (hLalg z hz)) hε
  have hMMs : M ≤ Ms := le_separableClosure_restrictScalars M
  have hKs : L ≤ henselizationIn (adjoinOne Ms T) := fun z hz =>
    mem_henselizationIn_of_forall_absVal_sub_lt
      (isSeparable_of_subset (fun y hy => adjoinOne_le_adjoinOne_of_le hMMs T (hsF y hy)) z hz)
      fun ε hε => by
        obtain ⟨c, hc, h1⟩ := hLC z hz ε hε
        obtain ⟨a, ha, h2⟩ := hCMs c hc ε hε
        exact ⟨a, le_adjoinOne Ms T ha, absVal_sub_lt_of_lt h1 h2⟩
  -- Step 3: Lemma 17.2.1.
  have hfin : (((↑) : L → HahnSeries ℝ κ) '' S).Finite :=
    (s.finite_toSet.subset Set.sdiff_subset).image _
  have hMfg : M.FG := ⟨hfin.toFinset, by rw [hfin.coe_toFinset]⟩
  obtain ⟨l, hlfg, hMl, hlE, hlh⟩ := exists_separableDescent hL.1 hMfg
    (hML.trans (le_henselizationIn L)) (le_henselizationIn L x.2) hKs
  have hlalg : ∀ y ∈ l, IsAlgebraic M y := fun _ hy =>
    (mem_separableClosure_iff.1 ((hlE hy).1)).isIntegral.isAlgebraic
  -- Step 4: the invariants.
  refine ⟨l, hMl, hlE, ⟨hlfg, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, h1, h2⟩ := hMnt
    exact ⟨c, hMl hc, h1, h2⟩
  · rw [trdeg_eq_of_isAlgebraic hMl hlalg, ← trdeg_adjoinOne_of_transcendental hxM]
    exact (trdeg_eq_of_isAlgebraic hFL hLalg).symm
  · rw [henselization_eq_henselizationIn, henselization_eq_henselizationIn, hlh]
  · rw [ratRank_eq_of_isAlgebraic hMl hlalg]
    exact le_antisymm (ratRank_mono hML)
      ((ratRank_le_of_forall_exists_absVal_sub_lt hLC).trans (ratRank_le_of_isAlgebraic hCalg))
  · rw [residueTrdeg_eq_of_isAlgebraic hMl hlalg]
    exact le_antisymm (residueTrdeg_mono hML)
      ((residueTrdeg_le_of_forall_exists_absVal_sub_lt hLC).trans
        (residueTrdeg_le_of_isAlgebraic hCalg))

/-- **Theorem 17.2.3**, unbounded derivations give a terminal pair, in the big field `Ω = κ((t^ℝ))` over a perfect field `k`, with `Ω` algebraically closed: a function field in `Ω` that does not have bounded derivations has a terminal pair. It follows from Theorem 17.1.6 and Proposition 17.2.2. -/
theorem exists_isTerminalPair_of_not_hasBoundedDerivations [PerfectField k]
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L)
    (hb : ¬ HasBoundedDerivations L) :
    ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T := by
  obtain ⟨s, hs⟩ := exists_isSeparatingBasisIn hL
  by_cases h : ∀ x ∈ s, 0 < coordinateDistance s x
  · exact absurd (hasBoundedDerivations_of_coordinateDistance_pos hL hs h) hb
  · push Not at h
    obtain ⟨x, hx, h0⟩ := h
    obtain ⟨l, -, -, hl⟩ := exists_isTerminalPair_of_coordinateDistance_eq_zero hL hs hx
      (nonpos_iff_eq_zero.1 h0)
    exact ⟨l, x, hl⟩

/-- **Corollary 17.2.4**, corank `0` gives bounded derivations, in the big field `Ω = κ((t^ℝ))` over a perfect field `k`, with `Ω` algebraically closed: a function field in `Ω` of corank `0` has bounded derivations. Otherwise Theorem 17.2.3 gives a terminal pair, and Lemma 14.2.2 gives positive corank. -/
theorem hasBoundedDerivations_of_corank_eq_zero [PerfectField k]
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L) (h0 : corank L = 0) :
    HasBoundedDerivations L := by
  by_contra hb
  obtain ⟨l, T, hlT⟩ := exists_isTerminalPair_of_not_hasBoundedDerivations hL hb
  exact hlT.corank_pos.ne' h0

/-- **Corollary 17.2.4**, corank `0` gives thickness, in the big field `Ω = κ((t^ℝ))` over a perfect field `k` of characteristic `p`, with `Ω` algebraically closed: the valuation of a function field in `Ω` of corank `0` is thick for some finite `p`-basis (Definition 16.4.1). This is `hasBoundedDerivations_of_corank_eq_zero` with Proposition 17.1.7. -/
theorem exists_isThickValuation_of_corank_eq_zero {p : ℕ} [Fact p.Prime] [CharP k p]
    [PerfectField k] {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L)
    (h0 : corank L = 0) : ∃ B : Finset L, IsThickValuation L p B :=
  (hasBoundedDerivations_iff_exists_isThickValuation hL).1
    (hasBoundedDerivations_of_corank_eq_zero hL h0)

end Singularity.Monomialization
