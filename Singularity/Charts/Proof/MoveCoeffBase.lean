/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Combinatorics.Matroid.Rank.Cardinal
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.Topology.Order.Basic
import Singularity.Charts.IsometricEmbedding
import Singularity.Charts.Proof.MovePoint
import Singularity.Charts.Translation

/-!
# The coefficient base

A coefficient base for a point `P` of a finitely generated subfield `L ⊆ Ω = κ((t^ℝ))` and a tuple
`a` is an algebraically closed subfield `κ₀ ⊆ κ` that holds every coefficient of every value of
`P` and of every `a_i`, with `κ` of infinite transcendence degree over `κ₀`. It exists when
`trdeg_k κ` exceeds `ℵ₀` and `#k`.

The proof: a well-founded set of reals is countable, so a Hahn series over `ℝ` has countably many
coefficients. The series whose coefficients lie in a subfield `κ₀` form a subfield of `Ω`, the
range of the coefficient map. So the values of `P` have coefficients in `κ₀` as soon as those of
`P` on `k` and on finitely many generators of `L` do, which is at most `#k · ℵ₀` coefficients.
The algebraic closure in `κ` of `k` and these coefficients has transcendence degree at most
`max #k ℵ₀` over `k`, and then `κ` has infinite transcendence degree over it.

## Main results

* `Charts.countable_of_isWF`: a well-founded set of reals is countable.
* `Charts.mem_coeffSubfield`: the series with coefficients in `κ₀` form a subfield.
* `Charts.aleph0_le_trdeg_of_trdeg_le`: every intermediate field `F` with
  `trdeg_k F ≤ max #k ℵ₀` has infinite codimension in `κ`.
* `Charts.exists_coeffBase_of_point_of_countable`, `Charts.exists_coeffBase_of_point`: a
  coefficient base for a point, which may also contain a given countable set.
* `Charts.exists_isCoeffBase`: a coefficient base of `(L, a)` in the sense of
  `Charts.IsCoeffBase`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A well-founded set of reals is countable: the intervals from each element to the next are
disjoint. -/
theorem countable_of_isWF {s : Set ℝ} (hs : s.IsWF) : s.Countable := by
  classical
  have hs' : ∀ x : ℝ, ({z ∈ s | x < z} : Set ℝ).IsWF := fun x => hs.mono (Set.sep_subset _ _)
  let y : ℝ → ℝ := fun x => if h : ({z ∈ s | x < z} : Set ℝ).Nonempty then (hs' x).min h else x + 1
  have hy : ∀ x, x < y x := by
    intro x
    by_cases h : ({z ∈ s | x < z} : Set ℝ).Nonempty
    · simp only [y, h, ↓reduceDIte]
      exact ((hs' x).min_mem h).2
    · simp only [y, h, ↓reduceDIte]
      linarith
  have hle : ∀ x x', x' ∈ s → x < x' → y x ≤ x' := by
    intro x x' hx' hxx'
    have h : ({z ∈ s | x < z} : Set ℝ).Nonempty := ⟨x', hx', hxx'⟩
    simp only [y, h, ↓reduceDIte]
    exact not_lt.1 ((hs' x).not_lt_min h ⟨hx', hxx'⟩)
  refine Set.PairwiseDisjoint.countable_of_Ioo (y := y) ?_ fun x _ => hy x
  intro x hx x' hx' hne
  change Disjoint (Set.Ioo x (y x)) (Set.Ioo x' (y x'))
  rcases hne.lt_or_gt with h | h
  · exact Set.disjoint_left.2 fun u hu hu' => lt_asymm (hu.2.trans_le (hle x x' hx' h)) hu'.1
  · exact Set.disjoint_left.2 fun u hu hu' => lt_asymm (hu'.2.trans_le (hle x' x hx h)) hu.1

/-- A Hahn series over `ℝ` has countably many coefficients. -/
theorem countable_range_coeff (x : HahnSeries ℝ κ) : (Set.range x.coeff).Countable := by
  refine Set.Countable.mono ?_ (((countable_of_isWF x.isWF_support).image x.coeff).insert 0)
  rintro _ ⟨r, rfl⟩
  by_cases h : x.coeff r = 0
  · exact Or.inl h
  · exact Or.inr ⟨r, h, rfl⟩

/-- The series with all coefficients in a subfield `κ₀` of `κ`: the range of the coefficient
map, a subfield of `Ω`. -/
noncomputable def coeffSubfield (κ₀ : Subfield κ) : Subfield (HahnSeries ℝ κ) :=
  (mapCoeff κ₀.subtype).fieldRange

theorem mem_coeffSubfield {κ₀ : Subfield κ} {x : HahnSeries ℝ κ} :
    x ∈ coeffSubfield κ₀ ↔ ∀ r, x.coeff r ∈ κ₀ := by
  rw [coeffSubfield, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨y, rfl⟩ r
    exact (y.coeff r).2
  · intro hx
    refine ⟨⟨fun r => ⟨x.coeff r, hx r⟩, x.isPWO_support.mono fun r hr h => hr (Subtype.ext h)⟩,
      ?_⟩
    ext r
    rfl

/-- **Largeness for any small base.** An intermediate field `F` with `trdeg_k F ≤ max #k ℵ₀` has
infinite codimension in `κ` when `trdeg_k κ` exceeds `ℵ₀` and `#k`. -/
theorem aleph0_le_trdeg_of_trdeg_le (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (F : IntermediateField k κ)
    (hF : Algebra.trdeg k F ≤ max #k ℵ₀) :
    ℵ₀ ≤ Algebra.trdeg F κ ∧ ¬ (AlgebraicIndependent.matroid F κ).IsRkFinite Set.univ := by
  have hb : ℵ₀ ≤ Algebra.trdeg F κ := by
    by_contra! hb
    have hlt : Algebra.trdeg k F + Algebra.trdeg F κ < Algebra.trdeg k κ :=
      add_lt_of_lt h0.le (hF.trans_lt (max_lt h1 h0)) (hb.trans h0)
    exact hlt.ne (trdeg_add_eq (R := k) (S := F) (A := κ))
  refine ⟨hb, fun h => ?_⟩
  rw [← AlgebraicIndependent.matroid_e F κ, Matroid.isRkFinite_ground_iff_rankFinite,
    Matroid.rankFinite_iff_cRank_lt_aleph0, AlgebraicIndependent.matroid_cRank_eq] at h
  exact not_lt.2 hb h

/-- A set `T ⊆ κ` with `#T ≤ max #k ℵ₀` lies in an algebraically closed intermediate field of
transcendence degree at most `max #k ℵ₀` over `k`: the algebraic closure of `k(T)` in `κ`. -/
theorem exists_isAlgClosed_superset [IsAlgClosed κ] (T : Set κ) (hT : #T ≤ max #k ℵ₀) :
    ∃ κ₀ : IntermediateField k κ, IsAlgClosed κ₀ ∧ T ⊆ κ₀ ∧
      Algebra.trdeg k κ₀ ≤ max #k ℵ₀ := by
  let K := IntermediateField.adjoin k T
  let E := algebraicClosure K κ
  refine ⟨E.restrictScalars k, ?_, fun x hx => ?_, ?_⟩
  · have : IsAlgClosed E := IsAlgClosure.isAlgClosed (R := K)
    exact IsAlgClosed.of_ringEquiv E (E.restrictScalars k) (RingEquiv.refl E)
  · change x ∈ algebraicClosure K κ
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin k T hx⟩ : K)
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (E.restrictScalars k)
    rw [← hs.cardinalMk_eq_trdeg]
    have hE : #(E.restrictScalars k) ≤ max #K ℵ₀ := by
      refine (mk_le_of_injective (f := fun x : E.restrictScalars k =>
        (⟨x.1, mem_algebraicClosure_iff.1 x.2⟩ : {x : κ // IsAlgebraic K x})) ?_).trans
        (Algebraic.cardinalMk_le_max K κ)
      intro x y h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    have hK : #K ≤ max #(Set.range (algebraMap k κ) ∪ T : Set κ) ℵ₀ :=
      Subfield.cardinalMk_closure_le_max _
    have hU : #(Set.range (algebraMap k κ) ∪ T : Set κ) ≤ max #k ℵ₀ :=
      (mk_union_le _ _).trans (add_le_of_le (le_max_right _ _)
        (mk_range_le.trans (le_max_left _ _)) hT)
    calc #s ≤ #(E.restrictScalars k) := mk_set_le s
      _ ≤ max #K ℵ₀ := hE
      _ ≤ max #k ℵ₀ := max_le (hK.trans (max_le hU (le_max_right _ _))) (le_max_right _ _)

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **The coefficient base of a point, with extra constants.** For a point `P` of a finitely
generated `L`, a tuple `a` and a countable set `S ⊆ κ`, there is an algebraically closed
`κ₀ ⊇ S` holding every coefficient of every `P f` and of every `a_i`, over which `κ` has infinite
transcendence degree. -/
theorem exists_coeffBase_of_point_of_countable [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hL : L.FG) (P : IsoPoint L) {N : ℕ} (a : Fin N → Ω)
    (S : Set κ) (hS : S.Countable) :
    ∃ κ₀ : IntermediateField k κ, IsAlgClosed κ₀ ∧ S ⊆ κ₀ ∧
      (∀ f : L, ∀ r, (P.1 f).coeff r ∈ κ₀) ∧ (∀ i r, (a i).coeff r ∈ κ₀) ∧
      ℵ₀ ≤ Algebra.trdeg κ₀ κ ∧ ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite Set.univ := by
  obtain ⟨t, ht⟩ := hL
  let C : Set κ := (S ∪ ⋃ g : (t : Set Ω), Set.range (P.1 (ofAmbient L g)).coeff) ∪
    ⋃ i, Set.range (a i).coeff
  let X : Set κ := ⋃ x : k, Set.range (P.1 (algebraMap k L x)).coeff
  have hC : C.Countable := (hS.union (Set.countable_iUnion fun _ => countable_range_coeff _)).union
    (Set.countable_iUnion fun _ => countable_range_coeff _)
  have hX : #X ≤ max #k ℵ₀ := by
    refine (mk_iUnion_le _).trans ((mul_le_mul' le_rfl (ciSup_le' fun x =>
      (countable_range_coeff _).le_aleph0)).trans ?_)
    exact (mul_le_max _ _).trans (max_le le_rfl (le_max_right _ _))
  obtain ⟨κ₀, hκ₀, hT, htr⟩ := exists_isAlgClosed_superset (C ∪ X)
    ((mk_union_le _ _).trans (add_le_of_le (le_max_right _ _)
      (hC.le_aleph0.trans (le_max_right _ _)) hX))
  have hmem : ∀ z ∈ C ∪ X, z ∈ κ₀ := fun z hz => hT hz
  -- The elements of `L` whose value under `P` has coefficients in `κ₀`.
  let W : Subfield L := (coeffSubfield κ₀.toSubfield).comap P.1
  have hW : ∀ f : L, f ∈ W ↔ ∀ r, (P.1 f).coeff r ∈ κ₀ := fun _ =>
    Subfield.mem_comap.trans mem_coeffSubfield
  let M : IntermediateField k Ω := (W.map (L.val : L →+* Ω)).toIntermediateField fun x =>
    Subfield.mem_map.2 ⟨algebraMap k L x, (hW _).2 fun r =>
      hmem _ (Or.inr (Set.mem_iUnion.2 ⟨x, r, rfl⟩)), rfl⟩
  have hM : ∀ g, g ∈ M ↔ g ∈ W.map (L.val : L →+* Ω) := fun _ => Iff.rfl
  have hLM : L ≤ M := by
    rw [← ht, IntermediateField.adjoin_le_iff]
    intro g hg
    have hgL : g ∈ L := ht ▸ IntermediateField.subset_adjoin k _ hg
    refine (hM g).2 (Subfield.mem_map.2 ⟨⟨g, hgL⟩, (hW _).2 fun r => ?_, rfl⟩)
    refine hmem _ (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨g, hg⟩, r, ?_⟩))))
    change (P.1 (ofAmbient L g)).coeff r = (P.1 ⟨g, hgL⟩).coeff r
    rw [ofAmbient_of_mem hgL]
  have hP : ∀ f : L, ∀ r, (P.1 f).coeff r ∈ κ₀ := by
    intro f
    obtain ⟨f', hf', hff'⟩ := Subfield.mem_map.1 ((hM _).1 (hLM f.2))
    obtain rfl : f' = f := Subtype.ext hff'
    exact (hW f').1 hf'
  exact ⟨κ₀, hκ₀, fun z hz => hmem z (Or.inl (Or.inl (Or.inl hz))), hP,
    fun i r => hmem _ (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, r, rfl⟩))),
    aleph0_le_trdeg_of_trdeg_le h0 h1 κ₀ htr⟩

/-- **The coefficient base of a point.** -/
theorem exists_coeffBase_of_point [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hL : L.FG) (P : IsoPoint L) {N : ℕ} (a : Fin N → Ω) :
    ∃ κ₀ : IntermediateField k κ, IsAlgClosed κ₀ ∧ (∀ f : L, ∀ r, (P.1 f).coeff r ∈ κ₀) ∧
      (∀ i r, (a i).coeff r ∈ κ₀) ∧ ℵ₀ ≤ Algebra.trdeg κ₀ κ ∧
      ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite Set.univ := by
  obtain ⟨κ₀, h₁, -, h₂, h₃, h₄⟩ :=
    exists_coeffBase_of_point_of_countable h0 h1 hL P a ∅ Set.countable_empty
  exact ⟨κ₀, h₁, h₂, h₃, h₄⟩

/-- **A coefficient base of `(L, a)`** (`Charts.IsCoeffBase`): the case of the inclusion of `L`. -/
theorem exists_isCoeffBase [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hL : L.FG) {N : ℕ} (a : Fin N → Ω) :
    ∃ κ₀, IsCoeffBase L a κ₀ := by
  obtain ⟨κ₀, h₁, h₂, h₃, h₄, -⟩ := exists_coeffBase_of_point h0 h1 hL (IsoPoint.incl L) a
  exact ⟨κ₀, ⟨h₁, fun f hf r => h₂ ⟨f, hf⟩ r, h₃, h₄⟩⟩

end Singularity.Charts
