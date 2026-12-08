/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.PBasis
import Singularity.Monomialization.Chart.LogDual
import Singularity.Monomialization.PBasis.DegreeCount

/-!
# The coordinates of a regular local chart

Lemma 20.1.3(c) and Lemma 20.1.8(a) and (b) of Volume 10 of the handbook, over an F-finite field `k` of characteristic `p`. Let `C` be a regular local chart of `L`, with coordinates `ξ`, and let `B_k` be a `p`-basis of `k`.

* `B_k` together with `ξ` is a `p`-basis of `L`, and the two parts are disjoint.
* There are unique `k`-derivations `∂_1, ..., ∂_n` of `L` dual to `ξ`. This part holds over every `k`.
* Along each coordinate `ξ_l` there is exactly one coordinate translation: a `k`-algebra map `α : L → L[[X]]` with constant term the identity, `α(ξ_l) = ξ_l + n_l X` and `α(ξ_m) = ξ_m` for `m ≠ l`.

The proofs reuse what Chapter 13 proves for regular local charts. There `ξ` is a separating transcendence basis of `L / k` (Lemma 13.3.3(a), `Monomialization.IsRegularLocalChart.isTranscendenceBasis_coord` and `Monomialization.IsRegularLocalChart.isSeparable_adjoin_coord`), and the dual derivations are `Monomialization.IsRegularLocalChart.partialCoord` (Lemma 13.3.6). The book derives the separating transcendence basis from the `p`-basis instead; the two routes give the same statements. The `p`-basis is then Theorem 3.2.4(a), `Singularity.isPBasis_union_of_algebraicIndependent`. The coordinate translation is Theorem 18.2.4 for this `p`-basis, `Singularity.IsRingPBasis.existsUnique_ringHom_mvPowerSeries`, and it fixes `k` because it fixes `B_k`, by `Singularity.map_algebraMap_eq_C_of_isPBasis`.

## Main results

* `Charts.IsRegularLocalChart.isPBasis_union_coord`: `B_k ∪ ξ` is a `p`-basis of `L` (Lemma 20.1.3(c), Lemma 20.1.8(a)).
* `Singularity.derivation_algebraMap_eq_zero_of_isPBasis`: a derivation that vanishes on `B_k` vanishes on `k`.
* `Charts.IsRegularLocalChart.existsUnique_derivation_dual`: the `k`-derivations of `L` dual to `ξ` exist and are unique (Lemma 20.1.3(c)).
* `Charts.IsRegularLocalChart.existsUnique_isCoordinateTranslation`: the coordinate translation along `ξ_l` exists and is unique (Lemma 20.1.8(b)).

The group laws of Lemma 20.1.8(c) are not proved here.
-/

open Singularity.Algebra

universe u

namespace Singularity

/-- A derivation of `K` that vanishes on the image of a finite `p`-basis `B` of a subfield `k` vanishes on `k` (the first paragraph of the proof of Lemma 20.1.3(c)). Every `a ∈ k` is a sum `∑_c g_c^p b^c` of `p`-th powers times monomials in `B`, and a derivation kills `p`-th powers. -/
theorem derivation_algebraMap_eq_zero_of_isPBasis {p : ℕ} [Fact p.Prime] {K k : Type*} [Field K]
    [CharP K p] [Field k] [Algebra k K] {B : Finset k} (hB : IsPBasis (⊥ : Subfield k) p B)
    (D : Derivation ℤ K K) (h : ∀ b ∈ B, D (algebraMap k K b) = 0) (a : k) :
    D (algebraMap k K a) = 0 := by
  classical
  have : CharP k p := (RingHom.charP_iff (algebraMap k K) (algebraMap k K).injective p).mpr ‹_›
  let S : Subring K :=
    { carrier := {x | D x = 0}
      mul_mem' := fun {x y} (hx : D x = 0) (hy : D y = 0) => show D (x * y) = 0 by
        rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {x y} (hx : D x = 0) (hy : D y = 0) => show D (x + y) = 0 by
        rw [map_add, hx, hy, add_zero]
      zero_mem' := D.map_zero
      neg_mem' := fun {x} (hx : D x = 0) => show D (-x) = 0 by rw [map_neg, hx, neg_zero] }
  obtain ⟨g, rfl⟩ := mem_frobeniusAdjoin.mp ((IsPBasis.isRingPBasis hB).mem a)
  change algebraMap k K _ ∈ S
  rw [map_sum]
  refine S.sum_mem fun c _ => ?_
  rw [map_mul, map_pow, map_taylorMonomial]
  refine S.mul_mem (Derivation.map_pow_char D p _) ?_
  rw [taylorMonomial]
  exact S.prod_mem fun i _ => S.pow_mem (h _ i.2) _

end Singularity

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.3(c) and Lemma 20.1.8(a)**, the `p`-basis. Let `C` be a regular local chart of `L` and `B_k` a finite `p`-basis of `k`. Then `B_k` together with the coordinates `ξ` of `C` is a `p`-basis of `L`, and the two parts are disjoint. Since `ξ` is a separating transcendence basis of `L / k` (Lemma 13.3.3(a)), this is Theorem 3.2.4(a). -/
theorem IsRegularLocalChart.isPBasis_union_coord {p : ℕ} [Fact p.Prime] [CharP k p]
    [DecidableEq L] (hC : IsRegularLocalChart L C) {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B) :
    IsPBasis (⊥ : Subfield L) p (B.image (algebraMap k L) ∪ Finset.univ.image (coordIn hC)) ∧
      Disjoint (B.image (algebraMap k L)) (Finset.univ.image (coordIn hC)) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have := isSeparable_adjoin_coordIn hC
  exact isPBasis_union_of_algebraicIndependent (t := coordIn hC) (isTranscendenceBasis_coord hC).1 hB

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.3(c)**, the dual derivations. For a regular local chart `C` of `L` there is exactly one family of `k`-derivations `∂_l` of `L` with `∂_l(ξ_m) = 1` for `l = m` and `0` otherwise. These are the derivations in `Charts.IsFull`, so the `k`-derivations there are the book's `∂_l`. The derivations are the partial derivatives of Lemma 13.3.6, and no hypothesis on `k` is needed. -/
theorem IsRegularLocalChart.existsUnique_derivation_dual (hC : IsRegularLocalChart L C) :
    ∃! D : C.Idx → Derivation k L L,
      ∀ l m, D l (ofAmbient L (C.coord m)) = if l = m then 1 else 0 := by
  classical
  refine ⟨partialCoord hC, fun l m => ?_, fun D hD => funext fun l => ?_⟩
  · rw [ofAmbient_coord hC, partialCoord_coordIn hC m l]
    exact if_congr eq_comm rfl rfl
  · refine sub_eq_zero.1 (derivation_eq_zero_of_map_coordIn hC _ fun m => ?_)
    rw [Derivation.sub_apply, ← ofAmbient_coord hC, hD, ofAmbient_coord hC,
      partialCoord_coordIn hC m l, if_congr eq_comm rfl rfl, sub_self]

open Monomialization.IsRegularLocalChart in
/-- **Lemma 20.1.8(b)**. Let `k` be F-finite of characteristic `p` and `C` a regular local chart of `L`. Along each coordinate `ξ_l` there is exactly one coordinate translation: a `k`-algebra map `α : L → L[[X]]` with constant term the identity, `α(ξ_l) = ξ_l + n_l X` and `α(ξ_m) = ξ_m` for `m ≠ l`. The map is the one of Theorem 18.2.4 for the `p`-basis `B_k ∪ ξ` of `L` that fixes `B_k`. It fixes `k` because it fixes `B_k`, and conversely a `k`-algebra map fixes `B_k`, which gives uniqueness. -/
theorem IsRegularLocalChart.existsUnique_isCoordinateTranslation {p : ℕ} [Fact p.Prime]
    [CharP k p] (hk : IsFFiniteField k p) (hC : IsRegularLocalChart L C) (l : C.Idx) :
    ∃! α : L →ₐ[k] PowerSeries L, IsCoordinateTranslation L C l α := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hk
  obtain ⟨hU, hdisj⟩ := hC.isPBasis_union_coord hB
  set S := B.image (algebraMap k L) ∪ Finset.univ.image (coordIn hC)
  have hinj : Function.Injective (coordIn hC) := (isTranscendenceBasis_coord hC).1.injective
  have hne : ∀ c ∈ B, algebraMap k L c ≠ coordIn hC l := fun c hc h =>
    Finset.disjoint_left.1 hdisj (Finset.mem_image_of_mem _ hc)
      (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l))
  let P : S → PowerSeries L := fun b => if (b : L) = coordIn hC l then
    PowerSeries.C (coordIn hC l) + PowerSeries.C (normalizerIn hC l) * PowerSeries.X
    else PowerSeries.C (b : L)
  obtain ⟨θ, ⟨h0, h1⟩, hu⟩ := (IsPBasis.isRingPBasis hU).existsUnique_ringHom_mvPowerSeries
    (σ := Unit) P fun b => by
      change PowerSeries.constantCoeff (P b) = (b : L)
      by_cases h : (b : L) = coordIn hC l
      · simp [P, h]
      · simp [P, h]
  have hP : ∀ b : S, (b : L) ≠ coordIn hC l → θ b = PowerSeries.C (b : L) := fun b h => by
    rw [h1 b]; simp [P, h]
  have hk' : ∀ c, θ (algebraMap k L c) = MvPowerSeries.C (algebraMap k L c) :=
    map_algebraMap_eq_C_of_isPBasis hB θ h0 fun c hc =>
      hP ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)⟩ (hne c hc)
  let α : L →ₐ[k] PowerSeries L :=
    { θ with commutes' := fun c => (hk' c).trans (MvPowerSeries.algebraMap_apply).symm }
  have hmem : ∀ m, coordIn hC m ∈ S := fun m =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  have hα : IsCoordinateTranslation L C l α :=
    { constantCoeff_eq := h0
      map_self := by
        rw [ofAmbient_coord hC, ofAmbient_normalizer hC]
        exact (h1 ⟨_, hmem l⟩).trans (by simp [P])
      map_other := fun m hm => by
        rw [ofAmbient_coord hC]
        exact hP ⟨_, hmem m⟩ fun h => hm (hinj h) }
  refine ⟨α, hα, fun α' hα' => AlgHom.toRingHom_injective (hu _ ⟨hα'.constantCoeff_eq, ?_⟩)⟩
  rintro ⟨b, hb⟩
  rcases Finset.mem_union.1 hb with hb | hb
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    change α' (algebraMap k L c) = _
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    simp only [P, hne c hc, ite_false]
    rfl
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hb
    change α' (coordIn hC m) = _
    by_cases hm : m = l
    · subst hm
      have h := hα'.map_self
      rw [ofAmbient_coord hC, ofAmbient_normalizer hC] at h
      rw [h]
      simp [P]
    · have h := hα'.map_other m hm
      have hml : coordIn hC m ≠ coordIn hC l := fun h => hm (hinj h)
      rw [ofAmbient_coord hC] at h
      rw [h]
      simp [P, hml]

end Singularity.Charts
