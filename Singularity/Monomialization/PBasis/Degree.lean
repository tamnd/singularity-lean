/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.MacLane
import Singularity.Algebra.PBasisSeparable
import Mathlib.FieldTheory.Relrank
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# The `p`-degree under algebraic extensions

This file proves Theorem 3.2.4(b) and Lemma 3.2.6 of Volume 10 of the handbook.

Let `L / M` be finite. The two towers `M^p ⊆ M ⊆ L` and `M^p ⊆ L^p ⊆ L` give `[M : M^p] [L : M] = [L^p : M^p] [L : L^p]`, and the Frobenius gives `[L^p : M^p] = [L : M]`. Cancelling the finite degree `[L : M]` gives `[L : L^p] = [M : M^p]` as cardinals.

Let `L / M` be separable algebraic. A finite `p`-basis of `M` is a `p`-basis of `L`. This is `Singularity.Algebra.IsPBasis.image_of_isSeparable` over the prime field `ZMod p`. If `M` has no finite `p`-basis, then `M` has `p`-independent sets of every finite size, and by the criterion of Mac Lane they stay `p`-independent in `L`. So `L` has no finite `p`-basis either.

## Main results

* `Singularity.rank_frobenius_eq_of_finite`: Theorem 3.2.4(b), `[L : L^p] = [M : M^p]` for `L / M` finite.
* `Singularity.isFFiniteField_iff_of_finite`, `Singularity.pDegree_eq_of_finite`: Theorem 3.2.4(b), `L` is F-finite if and only if `M` is, and `pdeg L = pdeg M`.
* `Singularity.exists_isPIndependent_card`: a field that is not F-finite has `p`-independent sets of every finite size.
* `Singularity.IsPBasis.image_of_isSeparable_bot`: Lemma 3.2.6, a finite `p`-basis of `M` is a `p`-basis of `L` for `L / M` separable algebraic.
* `Singularity.pDegree_eq_of_isSeparable`: Lemma 3.2.6, `pdeg L = pdeg M` for `L / M` separable algebraic.

The equality `L = L^p(M)` of Lemma 3.2.6 is `Singularity.Algebra.pSubring_eq_top_of_isSeparable`, and the separability of `L / M` in the sense of Definition 3.2.2 holds by `Singularity.preservesPIndep_iff_isTranscendentalSeparable`.

## What is not here

Parts (a), (c), (d) and (e) of Theorem 3.2.4 are not in this file. Lemma 3.2.6 for any `p`-basis, finite or not, is `Singularity.IsPBasisSet.image_of_isSeparable` in `Singularity/Monomialization/PBasis/MacLaneInfinite.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Module Cardinal Singularity.Algebra Singularity.Algebra.MacLaneCriterion

universe u

namespace Singularity

section Rank

variable {K : Type*} [Field K] {p : ℕ}

/-- Two equal subrings give the same rank. -/
theorem rank_subring_congr {S T : Subring K} (h : S = T) : Module.rank S K = Module.rank T K := by
  subst h; rfl

/-- `[K : K^p]` is the same over the subring and over the subfield of `p`-th powers. -/
theorem rank_frobenius_range_eq [ExpChar K p] :
    Module.rank (frobenius K p).range K = Module.rank (frobenius K p).fieldRange K :=
  rank_subring_congr (S := (frobenius K p).range) (T := (frobenius K p).fieldRange.toSubring)
    (SetLike.coe_injective rfl)

/-- The field `K` is F-finite if and only if `[K : K^p]` is finite as a cardinal. -/
theorem isFFiniteField_iff_rank_lt [Fact p.Prime] [CharP K p] :
    IsFFiniteField K p ↔ Module.rank (frobenius K p).fieldRange K < ℵ₀ := by
  rw [Module.rank_lt_aleph0_iff, isFFiniteField_iff_finite]
  have h : (frobenius K p).range = (frobenius K p).fieldRange.toSubring := SetLike.coe_injective rfl
  rw [h]
  rfl

/-- `[K : K^p]` over the subring of `p`-th powers is the natural number of the cardinal over the subfield. -/
theorem finrank_frobenius_range_eq_toNat [ExpChar K p] :
    finrank (frobenius K p).range K = toNat (Module.rank (frobenius K p).fieldRange K) := by
  rw [finrank, rank_frobenius_range_eq]

end Rank

/-- Cancellation of a finite nonzero cardinal. -/
private theorem cardinal_eq_of_mul_eq {a b n : Cardinal} (hn0 : n ≠ 0) (hn : n < ℵ₀)
    (h : a * n = b * n) : a = b := by
  have hle : ∀ c : Cardinal, c ≤ c * n := fun c => le_mul_right hn0
  rcases lt_or_ge a ℵ₀ with ha | ha
  · have hb : b < ℵ₀ := lt_of_le_of_lt (hle b) (h ▸ mul_lt_aleph0 ha hn)
    obtain ⟨a', rfl⟩ := lt_aleph0.mp ha
    obtain ⟨b', rfl⟩ := lt_aleph0.mp hb
    obtain ⟨n', rfl⟩ := lt_aleph0.mp hn
    norm_cast at h hn0 ⊢
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn0) h
  · have hb : ℵ₀ ≤ b := by
      by_contra hb
      exact absurd (lt_of_le_of_lt (hle a) (h.symm ▸ mul_lt_aleph0 (not_le.mp hb) hn))
        (not_lt.mpr ha)
    rwa [mul_eq_left ha (hn.le.trans ha) hn0, mul_eq_left hb (hn.le.trans hb) hn0] at h

section Finite

variable {M L : Type u} [Field M] [Field L] [Algebra M L] {p : ℕ}

/-- Theorem 3.2.4(b): for a finite extension `L / M`, `[L : L^p] = [M : M^p]` as cardinals. -/
theorem rank_frobenius_eq_of_finite [ExpChar M p] [ExpChar L p] [FiniteDimensional M L] :
    Module.rank (frobenius L p).fieldRange L = Module.rank (frobenius M p).fieldRange M := by
  set f := algebraMap M L
  have hcomm : f.comp (frobenius M p) = (frobenius L p).comp f :=
    RingHom.ext fun x => by simp [frobenius_def, map_pow]
  set Mi : Subfield L := f.fieldRange
  set Mp : Subfield L := (frobenius M p).fieldRange.map f
  set Lp : Subfield L := (frobenius L p).fieldRange
  have hMp : Mp = Mi.map (frobenius L p) := by
    simp only [Mp, Mi]
    rw [RingHom.map_fieldRange, RingHom.map_fieldRange, hcomm]
  have hMi : Mi = (⊤ : Subfield M).map f := RingHom.fieldRange_eq_map f
  have hLp : Lp = (⊤ : Subfield L).map (frobenius L p) := RingHom.fieldRange_eq_map _
  have hMpMi : Mp ≤ Mi := by
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  have hMpLp : Mp ≤ Lp := by
    rw [hMp]
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  -- the degree `[L : M]`
  have hn : Subfield.relrank Mi ⊤ = Module.rank M L := by
    have h := IntermediateField.relrank_bot_left (⊤ : IntermediateField M L)
    rw [IntermediateField.relrank, IntermediateField.bot_toSubfield,
      IntermediateField.top_toSubfield, IntermediateField.rank_top'] at h
    exact h
  have e1 := Subfield.relrank_mul_relrank hMpMi (le_top : Mi ≤ ⊤)
  have e2 := Subfield.relrank_mul_relrank hMpLp (le_top : Lp ≤ ⊤)
  have h1 : Subfield.relrank Mp Mi = Module.rank (frobenius M p).fieldRange M := by
    rw [hMi, Subfield.relrank_map_map, Subfield.relrank_top_right]
  have h2 : Subfield.relrank Mp Lp = Subfield.relrank Mi ⊤ := by
    rw [hMp, hLp, Subfield.relrank_map_map]
  rw [h1, hn] at e1
  rw [h2, hn, Subfield.relrank_top_right] at e2
  refine (cardinal_eq_of_mul_eq (n := Module.rank M L) (rank_pos (R := M) (M := L)).ne'
    (Module.rank_lt_aleph0 M L) ?_)
  rw [mul_comm, e2, e1]

/-- Theorem 3.2.4(b): for a finite extension `L / M`, `L` is F-finite if and only if `M` is. -/
theorem isFFiniteField_iff_of_finite [Fact p.Prime] [CharP M p] [CharP L p] [FiniteDimensional M L] :
    IsFFiniteField L p ↔ IsFFiniteField M p := by
  rw [isFFiniteField_iff_rank_lt, isFFiniteField_iff_rank_lt, rank_frobenius_eq_of_finite (M := M)]

/-- Theorem 3.2.4(b): for a finite extension `L / M`, `pdeg L = pdeg M`. -/
theorem pDegree_eq_of_finite [hp : Fact p.Prime] [CharP M p] [CharP L p] [FiniteDimensional M L] :
    pDegree L p = pDegree M p := by
  by_cases hM : IsFFiniteField M p
  · obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hM
    obtain ⟨C, hC⟩ := isFFiniteField_iff_hasPBasis.mp ((isFFiniteField_iff_of_finite (M := M) (L := L)).mpr hM)
    rw [IsPBasis.pDegree_eq hB, IsPBasis.pDegree_eq hC]
    have h := finrank_frobenius_range_eq hC
    rw [finrank_frobenius_range_eq_toNat, rank_frobenius_eq_of_finite (M := M),
      ← finrank_frobenius_range_eq_toNat, finrank_frobenius_range_eq hB] at h
    rw [Nat.pow_right_injective hp.out.two_le h.symm]
  · have hL : ¬ IsFFiniteField L p := fun h => hM ((isFFiniteField_iff_of_finite (M := M) (L := L)).mp h)
    rw [← pDegree_lt_top_iff, not_lt_top_iff] at hM hL
    rw [hM, hL]

end Finite

section Independent

variable {K : Type*} [Field K] {p : ℕ}

/-- A field that is not F-finite has `p`-independent sets with any finite number of elements. -/
theorem exists_isPIndependent_card [hp : Fact p.Prime] [CharP K p] [DecidableEq K]
    (hK : ¬ IsFFiniteField K p) (n : ℕ) :
    ∃ S : Finset K, IsPIndependent (⊥ : Subfield K) p S ∧ S.card = n := by
  induction n with
  | zero =>
    refine ⟨∅, (isPIndependent_iff_finrank _).mpr ?_, rfl⟩
    simp
  | succ n ih =>
    obtain ⟨S, hS, hcard⟩ := ih
    have hS' := (isPIndependent_iff_finrank _).mp hS
    have hb : ∃ b, b ∉ IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) (S : Set K) := by
      by_contra! h
      apply hK
      rw [isFFiniteField_iff_finite, ← pSubring_bot p (K := K)]
      have htop : IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) (S : Set K) = ⊤ :=
        eq_top_iff.mpr fun x _ => h x
      rw [htop, IntermediateField.finrank_top'] at hS'
      exact Module.finite_of_finrank_pos (hS' ▸ pow_pos hp.out.pos _)
    obtain ⟨b, hb⟩ := hb
    have hbS : b ∉ S := fun h => hb (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
    refine ⟨insert b S, (isPIndependent_iff_finrank _).mpr ?_, ?_⟩
    · rw [finrank_adjoin_insert hb, hS', Finset.card_insert_of_notMem hbS, pow_succ']
    · rw [Finset.card_insert_of_notMem hbS, hcard]

/-- In an F-finite field, a finite `p`-independent set `S` has `p ^ |S| ≤ [K : K^p]`. -/
theorem IsPIndependent.pow_card_le [Fact p.Prime] [CharP K p] (hK : IsFFiniteField K p)
    {S : Finset K} (hS : IsPIndependent (⊥ : Subfield K) p S) :
    p ^ S.card ≤ finrank (frobenius K p).range K := by
  rw [isFFiniteField_iff_finite, ← pSubring_bot p (K := K)] at hK
  rw [← pSubring_bot p (K := K), ← (isPIndependent_iff_finrank _).mp hS]
  exact finrank_adjoin_le_finrank S

end Independent

section Separable

variable {M L : Type*} [Field M] [Field L] [Algebra M L] {p : ℕ}

/-- Two rings `k K^p` that agree give the same `p`-bases. -/
theorem isPBasis_congr {K k k' : Type*} [Field K] [Field k] [Field k'] [Algebra k K] [Algebra k' K]
    (h : pSubring (K := K) k p = pSubring (K := K) k' p) (B : Finset K) :
    IsPBasis k p B ↔ IsPBasis k' p B := by
  rw [IsPBasis, IsPBasis, linearIndependent_subring_congr h, span_subring_eq_top_congr h]

/-- An absolute `p`-basis is a `p`-basis over `ZMod p`. -/
private theorem isPBasis_zmod_iff {K : Type*} [Field K] [hp : Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (B : Finset K) :
    IsPBasis (ZMod p) p B ↔ IsPBasis (⊥ : Subfield K) p B :=
  isPBasis_congr ((pSubring_eq_frobenius_range (k := ZMod p)).trans (pSubring_bot p).symm) B

/-- Lemma 3.2.6: for `L / M` separable algebraic, a finite `p`-basis of `M` is a `p`-basis of `L`. -/
theorem IsPBasis.image_of_isSeparable_bot [hp : Fact p.Prime] [CharP L p] [Algebra.IsSeparable M L]
    [DecidableEq L] {B : Finset M} (hB : IsPBasis (⊥ : Subfield M) p B) :
    IsPBasis (⊥ : Subfield L) p (B.image (algebraMap M L)) := by
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  let : Algebra (ZMod p) M := ZMod.algebra M p
  let : Algebra (ZMod p) L := ZMod.algebra L p
  have : IsScalarTower (ZMod p) M L :=
    IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun
      (Subsingleton.elim (algebraMap (ZMod p) L) ((algebraMap M L).comp (algebraMap (ZMod p) M))) x
  rw [← isPBasis_zmod_iff] at hB ⊢
  exact hB.image_of_isSeparable

/-- Lemma 3.2.6: for `L / M` separable algebraic, `pdeg L = pdeg M`. -/
theorem pDegree_eq_of_isSeparable [hp : Fact p.Prime] [CharP L p] [Algebra.IsSeparable M L] :
    pDegree L p = pDegree M p := by
  classical
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  by_cases hM : IsFFiniteField M p
  · obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hM
    rw [IsPBasis.pDegree_eq hB, IsPBasis.pDegree_eq (IsPBasis.image_of_isSeparable_bot hB),
      Finset.card_image_of_injective _ (algebraMap M L).injective]
  · have hL : ¬ IsFFiniteField L p := by
      intro hL
      obtain ⟨S, hS, hcard⟩ := exists_isPIndependent_card hM (finrank (frobenius L p).range L)
      have hD : PreservesPIndep p M L := preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance
      have h := IsPIndependent.pow_card_le hL (IsPIndependent.image_of_preservesPIndep hD hS)
      rw [Finset.card_image_of_injective _ (algebraMap M L).injective, hcard] at h
      exact absurd h (not_le.mpr (Nat.lt_pow_self hp.out.one_lt))
    rw [← pDegree_lt_top_iff, not_lt_top_iff] at hM hL
    rw [hM, hL]

end Separable

end Singularity
