/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicDisjoint
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.HahnResidue
import Singularity.Charts.IsometricEmbedding
import Singularity.Charts.Proof.MoveFlat
import Singularity.Flows.Proof.Large.Close

/-!
# Moves fixing a flat

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-0: Fact 3 of the move system,
`Singularity.Charts.GradedMoveFixingFlat κ₀`, for every intermediate field `κ₀` of `κ / k`, when
`κ` is algebraically closed of characteristic `p` and of uncountable transcendence degree over `k`.

Let `A` be a flat of the algebraic matroid of `κ` over `κ₀`. Then `A` is an algebraically closed
subfield of `κ`, so the series with coefficients in `A` form an algebraically closed subfield `F` of
`Ω = κ((t^ℝ))`. A series `b` with `b_γ ∉ A` is at distance at least `|t^γ|` from every element of
`F`, while a series `b'` that agrees with `b` up to `γ` is at distance less than `|t^γ|` from `b`.
Factoring a nonzero polynomial `g` over `F` into linear factors then shows that `g(b) ≠ 0` and that
`g(b')` is close to `g(b)`. So the inclusion of `F` extends to a close embedding of `F(b)` sending
`b` to `b'`, which extends to a graded-trivial automorphism of `Ω`.

## Main results

* `Singularity.Charts.Letter.valuation_prod_sub_prod_lt`: products of close elements are close.
* `Singularity.Charts.Letter.valuation_aeval_sub_aeval_lt`: over an algebraically closed field `F`,
  if `x'` is closer to `x` than `x` is to every element of `F`, then every nonzero polynomial over
  `F` is nonzero at `x` and its value at `x'` is close to its value at `x`.
* `Singularity.Charts.Letter.seriesSubfield`: the series with coefficients in an intermediate field
  `K` of `κ`, a subfield of `Ω`, algebraically closed when `K` is (`isAlgClosed_seriesSubfield`).
* `Singularity.Charts.Letter.gradedMoveFixingFlat_of_aleph0_lt`: Fact 3 over every `κ₀`.
* `Singularity.Charts.Letter.gradedMoveFixingFlat`: the same under the standing hypotheses with the
  cardinality bound.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Polynomial HahnSeries Singularity.Dimension

universe u

namespace Singularity.Charts.Letter

open Singularity.Charts

noncomputable section

section Close

variable {P : Type*} [Field P] {v : Valuation P ℝ≥0}

/-- **Products of close elements are close.** If `v (f' i - f i) < v (f i)` for every `i` in a
multiset `s`, then the product of the `f' i` is close to the product of the `f i`. -/
theorem valuation_prod_sub_prod_lt {ι : Type*} (s : Multiset ι) (f f' : ι → P)
    (h : ∀ i ∈ s, v (f' i - f i) < v (f i)) :
    v ((s.map f').prod - (s.map f).prod) < v (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
    have hpa : 0 < v (f a) := lt_of_le_of_lt zero_le ha
    have hps : 0 < v (s.map f).prod := lt_of_le_of_lt zero_le hs
    have hva : v (f' a) = v (f a) := v.map_eq_of_sub_lt ha
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      show f' a * (s.map f').prod - f a * (s.map f).prod =
        f' a * ((s.map f').prod - (s.map f).prod) + (f' a - f a) * (s.map f).prod by ring,
      map_mul]
    refine v.map_add_lt ?_ ?_
    · rw [map_mul, hva]
      exact mul_lt_mul_of_pos_left hs hpa
    · rw [map_mul]
      exact mul_lt_mul_of_pos_right ha hps

/-- **Polynomials at close points.** Let `F` be an algebraically closed field with `P` an
`F`-algebra, and `x, x' ∈ P` with `v (x' - x) < v (x - c)` for every `c ∈ F`. Then every nonzero
polynomial `g` over `F` has `g(x) ≠ 0` and `v (g(x') - g(x)) < v (g(x))`: factor `g` into linear
factors over `F`. -/
theorem valuation_aeval_sub_aeval_lt {F : Type*} [Field F] [IsAlgClosed F] [Algebra F P]
    {x x' : P} (hx : ∀ c : F, v (x' - x) < v (x - algebraMap F P c)) {g : F[X]} (hg : g ≠ 0) :
    aeval x g ≠ 0 ∧ v (aeval x' g - aeval x g) < v (aeval x g) := by
  have hroots : Multiset.card g.roots = g.natDegree :=
    (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
  have e : ∀ y : P, aeval y g =
      algebraMap F P g.leadingCoeff * (g.roots.map fun r => y - algebraMap F P r).prod := by
    intro y
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hroots]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have hprod := valuation_prod_sub_prod_lt (v := v) g.roots (fun r => x - algebraMap F P r)
    (fun r => x' - algebraMap F P r) fun r _ => by
      rw [show x' - algebraMap F P r - (x - algebraMap F P r) = x' - x by ring]
      exact hx r
  have hlc : 0 < v (algebraMap F P g.leadingCoeff) :=
    (Valuation.pos_iff v).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hg))
  have hpos : 0 < v (g.roots.map fun r => x - algebraMap F P r).prod :=
    lt_of_le_of_lt zero_le hprod
  refine ⟨?_, ?_⟩
  · rw [e x]
    exact (Valuation.pos_iff v).1 (by rw [map_mul]; exact mul_pos hlc hpos)
  · rw [e x', e x, ← mul_sub, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hprod hlc

end Close

variable {κ : Type u} [Field κ]

section SeriesSubfield

variable {κ₀ : Type*} [Field κ₀] [Algebra κ₀ κ]

/-- The series with coefficients in an intermediate field `K` of `κ`: the image of `K((t^ℝ))` in
`Ω = κ((t^ℝ))`. -/
def seriesSubfield (K : IntermediateField κ₀ κ) : Subfield (HahnSeries ℝ κ) :=
  (mapCoeff (algebraMap K κ)).fieldRange

/-- A series lies in `seriesSubfield K` exactly when all its coefficients lie in `K`. -/
theorem mem_seriesSubfield {K : IntermediateField κ₀ κ} {c : HahnSeries ℝ κ} :
    c ∈ seriesSubfield K ↔ ∀ δ, c.coeff δ ∈ K := by
  rw [seriesSubfield, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨y, rfl⟩ δ
    rw [coeff_mapCoeff]
    exact (y.coeff δ).2
  · intro h
    refine ⟨⟨fun δ => ⟨c.coeff δ, h δ⟩, c.isPWO_support.mono fun δ hδ h0 => hδ ?_⟩, ?_⟩
    · exact Subtype.ext h0
    · ext δ
      rfl

/-- The series with coefficients in an algebraically closed `K` form an algebraically closed
field, since `K((t^ℝ))` is algebraically closed. -/
instance isAlgClosed_seriesSubfield (K : IntermediateField κ₀ κ) [IsAlgClosed K] :
    IsAlgClosed (seriesSubfield K) := by
  let _ : DivisibleBy ℝ ℕ :=
    { div := fun x n => x / n
      div_zero := fun x => by simp
      div_cancel := fun {n} x hn => by
        rw [nsmul_eq_mul]
        field_simp }
  have : IsAlgClosed (HahnSeries ℝ K) := HahnField.isAlgClosed
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective
    (mapCoeff (algebraMap K κ)).rangeRestrictField
    ⟨fun _ _ hxy => (mapCoeff (algebraMap K κ)).injective (congrArg Subtype.val hxy),
      fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩)

end SeriesSubfield

/-- A series `b` with `b_γ ∉ K` is at distance at least `|t^γ|` from every series with coefficients
in `K`. -/
theorem absVal_single_le_absVal_sub {κ₀ : Type*} [Field κ₀] [Algebra κ₀ κ]
    {K : IntermediateField κ₀ κ} {b : HahnSeries ℝ κ} {γ : ℝ} (hγ : b.coeff γ ∉ K)
    (c : seriesSubfield K) : absVal (single γ (1 : κ)) ≤ absVal (b - (c : HahnSeries ℝ κ)) := by
  refine absVal_le_iff.2 ?_
  rw [orderTop_single one_ne_zero]
  refine orderTop_le_of_coeff_ne_zero ?_
  rw [HahnSeries.coeff_sub, sub_ne_zero]
  exact fun h => hγ (h ▸ mem_seriesSubfield.1 c.2 γ)

/-- A series `b'` with the coefficients of `b` up to `γ` is at distance less than `|t^γ|` from
`b`. -/
theorem absVal_sub_lt_absVal_single {b b' : HahnSeries ℝ κ} {γ : ℝ}
    (h : ∀ δ ≤ γ, b'.coeff δ = b.coeff δ) : absVal (b' - b) < absVal (single γ (1 : κ)) := by
  by_cases hne : b' - b = 0
  · rw [hne, map_zero]
    exact absVal_single_pos γ
  refine lt_of_not_ge fun hle => hne (coeff_order_eq_zero.1 ?_)
  have ho := absVal_le_iff.1 hle
  rw [orderTop_single one_ne_zero, ← order_eq_orderTop_of_ne_zero hne, WithTop.coe_le_coe] at ho
  rw [HahnSeries.coeff_sub, h _ ho, sub_self]

/-- **Fact 3 of the move system.** Let `κ` be algebraically closed of characteristic `p` with
`trdeg_k κ > ℵ₀`. For every intermediate field `κ₀` of `κ / k`, a flat `A` of the algebraic matroid
of `κ` over `κ₀`, and series `b, b'` agreeing up to an index `γ` with `b_γ ∉ A`, some graded-trivial
automorphism of `Ω` sends `b` to `b'` and fixes every series with coefficients in `A`. -/
theorem gradedMoveFixingFlat_of_aleph0_lt {k : Type u} [Field k] [Algebra k κ] {p : ℕ}
    [Fact p.Prime] [CharP κ p] [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ)
    (κ₀ : IntermediateField k κ) : GradedMoveFixingFlat κ₀ := by
  intro A hA b b' γ hγ _ hb'
  set K := closureField κ₀ A
  have hK : ∀ z : κ, z ∈ K ↔ z ∈ A := fun z => by
    rw [← SetLike.mem_coe, coe_closureField, hA.closure]
  set F := seriesSubfield K
  have hγK : b.coeff γ ∉ K := fun h => hγ ((hK _).1 h)
  have hpoly : ∀ g : F[X], g ≠ 0 → aeval b g ≠ 0 ∧
      absVal (aeval b' g - aeval b g) < absVal (aeval b g) := fun g hg =>
    valuation_aeval_sub_aeval_lt (fun c => (absVal_sub_lt_absVal_single hb').trans_le
      (absVal_single_le_absVal_sub hγK c)) hg
  obtain ⟨τ, hτ, hτF, hτb⟩ := LargeField.exists_extend_simple (v := absVal (κ := κ))
    (algebraMap F (HahnSeries ℝ κ)) (x := b) (x' := b')
    (fun g hg => by
      by_cases hg0 : g = 0
      · rw [hg0, eval₂_zero]
      · exact absurd hg (hpoly g hg0).1)
    (fun g hg => by
      rw [← aeval_def]
      exact (hpoly g fun hg0 => hg (by rw [hg0, map_zero])).2)
  obtain ⟨ρ, hρ, hρτ⟩ := exists_gradedTrivial_extend h0
    (IntermediateField.adjoin F {b}).toSubfield τ hτ
  refine ⟨ρ, hρ, (hρτ ⟨b, IntermediateField.mem_adjoin_simple_self F b⟩).trans hτb, fun c hc => ?_⟩
  have hcF : c ∈ F := mem_seriesSubfield.2 fun δ => (hK _).2 (hc δ)
  have := hρτ (algebraMap F (IntermediateField.adjoin F {b}) ⟨c, hcF⟩)
  rw [hτF] at this
  exact this

/-- **Fact 3 of the move system under the standing hypotheses.** Over every intermediate field
`κ₀` of `κ / k`, graded-trivial automorphisms move series past a flat while fixing it. -/
theorem gradedMoveFixingFlat : Bridge.StandingHypotheses₁.{u} fun k κ _ =>
    ∀ κ₀ : IntermediateField k κ, GradedMoveFixingFlat κ₀ := by
  intro k κ p _ _ _ _ _ _ _ h0 _ κ₀
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  exact gradedMoveFixingFlat_of_aleph0_lt h0 κ₀

end

end Singularity.Charts.Letter
