/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DefectlessDistance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# The inequality `e f ≤ n` for one extension of a valuation

This file proves Volume 3, Corollary 2.1.3 of the handbook, the claim `e f ≤ n`, for a finite field extension `L / K`. This is also Theorem 3.1.2 (the fundamental inequality) of the handbook for one extension `w` of `v`, that is, for `g = 1`.

Let `V` be a valuation ring of `L` with valuation `w`, and let `n = [L : K]`. Let `Γ` be the value group of `V`, and let `H` be a subgroup of the units of `Γ` that contains the values of the nonzero elements of `K`. Let `F` be a field with a map to the residue field `Lw` whose image contains the residues of the elements of `K ∩ V`. If `H` is the group of values of `K` and `F` is the residue field of `K`, then the index of `H` is the ramification index `e` and the dimension of `Lw` over `F` is the residue degree `f`.

The proof follows the handbook. Choose one element `x_q ∈ L` for each coset `q` of `H`, with value in `q`. Choose elements `y_j ∈ V` whose residues form a basis of `Lw` over `F`. By Lemma 2.1.2 the `e f` products `x_q y_j` are linearly independent over `K`. So `e f ≤ n`.

## Main results

* `Singularity.linearIndependent_mul_of_valuation`: the products `x_i y_j` of Lemma 2.1.2 are linearly independent over `K`.
* `Singularity.card_mul_card_le_finrank_of_valuation`: so there are at most `n` of them.
* `Singularity.valuation_mul_ne_of_injective_mk`: elements with values in distinct cosets of `H` satisfy the hypothesis of Lemma 2.1.2 on the `x_i`.
* `Singularity.valuation_lt_one_of_linearIndependent_residue`: elements of `V` with residues that are linearly independent over `F` satisfy the hypothesis of Lemma 2.1.2 on the `y_j`.
* `Singularity.finite_quotient_valueGroup_of_finiteDimensional`: the index `e` is finite.
* `Singularity.finiteDimensional_residueField_of_finiteDimensional`: the degree `f` is finite.
* `Singularity.card_quotient_mul_finrank_residueField_le_finrank`: `e f ≤ n`.

## What is not proved

The fundamental inequality for several extensions `w_1, ..., w_g` of `v` (Theorem 3.1.2 with `g ≥ 2`) is not proved here. It needs the approximation theorem for the incomparable valuation rings of the `w_i`.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI.
* [Kuh-book] F.-V. Kuhlmann, Valuation theory, book in preparation.
-/

open Finset IsLocalRing

namespace Singularity

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (V : ValuationSubring L)

/-- **The products of Lemma 2.1.2 are independent** (Volume 3, Lemma 2.1.2 of the handbook, the last claim). Let `x_i ∈ L^×` have values in distinct cosets of the values of `K`, and let `y_j ∈ V` have residues that are linearly independent over the residue field of `K`, in the elementary form of `Singularity.exists_valuation_sum_eq_max`. Then the products `x_i y_j` are linearly independent over `K`. -/
theorem linearIndependent_mul_of_valuation {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → L}
    {y : κ → L} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i i', i ≠ i' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
      V.valuation (algebraMap K L a * x i) ≠ V.valuation (algebraMap K L a' * x i'))
    (hy0 : ∀ j, V.valuation (y j) ≤ 1)
    (hy : ∀ d : κ → K, (∀ j, V.valuation (algebraMap K L (d j)) ≤ 1) →
      V.valuation (∑ j, algebraMap K L (d j) * y j) < 1 →
      ∀ j, V.valuation (algebraMap K L (d j)) < 1) :
    LinearIndependent K fun q : ι × κ => x q.1 * y q.2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact linearIndependent_empty_type
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  obtain ⟨p, hp, hpmax⟩ := exists_valuation_sum_eq_max V hx hy0 hy g
  have h0 : ∑ q, algebraMap K L (g q) * (x q.1 * y q.2) = 0 := by
    simpa [Algebra.smul_def] using hg
  rw [h0, map_zero] at hp
  have h1 := hpmax q
  rw [← hp, le_zero_iff, Valuation.zero_iff, mul_eq_zero] at h1
  rcases h1 with h | h
  · exact (map_eq_zero (algebraMap K L)).mp h
  · exact absurd h (hx0 _)

/-- **The number of products is at most the degree** (Volume 3, proof of Corollary 2.1.3 of the handbook). With the hypotheses of `Singularity.linearIndependent_mul_of_valuation`, the number of the `x_i` times the number of the `y_j` is at most `[L : K]`. -/
theorem card_mul_card_le_finrank_of_valuation [FiniteDimensional K L] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {x : ι → L} {y : κ → L} (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ i i', i ≠ i' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
      V.valuation (algebraMap K L a * x i) ≠ V.valuation (algebraMap K L a' * x i'))
    (hy0 : ∀ j, V.valuation (y j) ≤ 1)
    (hy : ∀ d : κ → K, (∀ j, V.valuation (algebraMap K L (d j)) ≤ 1) →
      V.valuation (∑ j, algebraMap K L (d j) * y j) < 1 →
      ∀ j, V.valuation (algebraMap K L (d j)) < 1) :
    Fintype.card ι * Fintype.card κ ≤ Module.finrank K L := by
  have h := (linearIndependent_mul_of_valuation V hx0 hx hy0 hy).fintype_card_le_finrank
  rwa [Fintype.card_prod] at h

/-- **Values in distinct cosets** (Volume 3, proof of Corollary 2.1.3 of the handbook). Let `H` be a subgroup of the units of the value group of `V` that contains the values of the nonzero elements of `K`. Let `x_i ∈ L` have values `γ_i` in distinct cosets of `H`. Then `w(a x_i) ≠ w(a' x_{i'})` for `i ≠ i'` and nonzero `a, a' ∈ K`. -/
theorem valuation_mul_ne_of_injective_mk {ι : Type*} (H : Subgroup V.ValueGroupˣ)
    (hH : ∀ (c : K) (u : V.ValueGroupˣ),
      (u : V.ValueGroup) = V.valuation (algebraMap K L c) → u ∈ H)
    {x : ι → L} {γ : ι → V.ValueGroupˣ} (hxγ : ∀ i, V.valuation (x i) = γ i)
    (hγ : Function.Injective fun i => (QuotientGroup.mk (γ i) : V.ValueGroupˣ ⧸ H)) :
    ∀ i i', i ≠ i' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
      V.valuation (algebraMap K L a * x i) ≠ V.valuation (algebraMap K L a' * x i') := by
  intro i i' hii' a a' ha ha' heq
  have hc : V.valuation (algebraMap K L a) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr ha)
  have hc' : V.valuation (algebraMap K L a') ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr ha')
  have huH : Units.mk0 _ hc ∈ H := hH a _ (Units.val_mk0 hc)
  have hu'H : Units.mk0 _ hc' ∈ H := hH a' _ (Units.val_mk0 hc')
  have hu : Units.mk0 _ hc * γ i = Units.mk0 _ hc' * γ i' := by
    ext
    simp only [Units.val_mul, Units.val_mk0, ← hxγ, ← map_mul]
    exact heq
  have hmem : (γ i)⁻¹ * γ i' ∈ H := by
    have key : γ i' = (Units.mk0 _ hc')⁻¹ * (Units.mk0 _ hc * γ i) := by
      rw [hu]
      group
    rw [key, mul_comm (Units.mk0 _ hc) (γ i), mul_left_comm, inv_mul_cancel_left]
    exact H.mul_mem (H.inv_mem hu'H) huH
  have hq : (QuotientGroup.mk (γ i) : V.ValueGroupˣ ⧸ H) = QuotientGroup.mk (γ i') :=
    QuotientGroup.eq.mpr hmem
  exact hii' (hγ hq)

/-- **Lifts of independent residues** (Volume 3, proof of Corollary 2.1.3 of the handbook). Let `F` be a field with a map to the residue field of `V` whose image contains the residues of the elements of `K ∩ V`. Let `y_j ∈ V` have residues that are linearly independent over `F`. Let `d_j ∈ K` with `w(d_j) ≤ 1` and `w(∑ d_j y_j) < 1`. Then `w(d_j) < 1` for each `j`. -/
theorem valuation_lt_one_of_linearIndependent_residue {F : Type*} [Field F]
    [Algebra F (ResidueField V)]
    (hF : ∀ (c : K) (hc : algebraMap K L c ∈ V),
      ∃ f : F, algebraMap F (ResidueField V) f = residue V ⟨algebraMap K L c, hc⟩)
    {κ : Type*} [Fintype κ] {y : κ → V} (hy : LinearIndependent F fun j => residue V (y j))
    (d : κ → K) (hd : ∀ j, V.valuation (algebraMap K L (d j)) ≤ 1)
    (hs : V.valuation (∑ j, algebraMap K L (d j) * (y j : L)) < 1) (j : κ) :
    V.valuation (algebraMap K L (d j)) < 1 := by
  classical
  have hdV : ∀ i, algebraMap K L (d i) ∈ V := fun i => (V.valuation_le_one_iff _).mp (hd i)
  choose f hf using fun i => hF (d i) (hdV i)
  have hcoe : ((∑ i, (⟨algebraMap K L (d i), hdV i⟩ : V) * y i : V) : L) =
      ∑ i, algebraMap K L (d i) * (y i : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    try rfl
  have hmax : (∑ i, (⟨algebraMap K L (d i), hdV i⟩ : V) * y i) ∈ maximalIdeal V := by
    rw [V.valuation_lt_one_iff, hcoe]
    exact hs
  have hres := (residue_eq_zero_iff _).mpr hmax
  rw [map_sum] at hres
  have hrel : ∑ i, f i • residue V (y i) = 0 := by
    rw [← hres]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hf, map_mul]
  have hfj := Fintype.linearIndependent_iff.mp hy f hrel j
  have h3 := hf j
  rw [hfj, map_zero] at h3
  have h4 : (⟨algebraMap K L (d j), hdV j⟩ : V) ∈ maximalIdeal V :=
    (residue_eq_zero_iff _).mp h3.symm
  rw [V.valuation_lt_one_iff] at h4
  exact h4

/-- **The ramification index is finite** (Volume 3, Corollary 2.1.3 of the handbook, the part on `e`). Let `L / K` be finite, and let `H` be a subgroup of the units of the value group of `V` that contains the values of the nonzero elements of `K`. Then the quotient by `H` is finite. -/
theorem finite_quotient_valueGroup_of_finiteDimensional [FiniteDimensional K L]
    (H : Subgroup V.ValueGroupˣ)
    (hH : ∀ (c : K) (u : V.ValueGroupˣ),
      (u : V.ValueGroup) = V.valuation (algebraMap K L c) → u ∈ H) :
    Finite (V.ValueGroupˣ ⧸ H) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let e : ℕ ↪ V.ValueGroupˣ ⧸ H := Infinite.natEmbedding _
  let γ : Fin (Module.finrank K L + 1) → V.ValueGroupˣ := fun i => (e i).out
  have hz : ∀ i, ∃ z : L, V.valuation z = (γ i : V.ValueGroup) := fun i =>
    V.valuation_surjective _
  choose z hzγ using hz
  have hz0 : ∀ i, z i ≠ 0 := fun i h0 => by
    have h := hzγ i
    rw [h0, map_zero] at h
    exact (γ i).ne_zero h.symm
  have hγe : ∀ i, (QuotientGroup.mk (γ i) : V.ValueGroupˣ ⧸ H) = e i := fun i =>
    QuotientGroup.out_eq' (e i)
  have hinj : Function.Injective fun i => (QuotientGroup.mk (γ i) : V.ValueGroupˣ ⧸ H) :=
    fun i i' h => Fin.ext (e.injective ((hγe i).symm.trans (h.trans (hγe i'))))
  have hy : ∀ d : Fin 1 → K, (∀ j, V.valuation (algebraMap K L (d j)) ≤ 1) →
      V.valuation (∑ j, algebraMap K L (d j) * (fun _ : Fin 1 => (1 : L)) j) < 1 →
      ∀ j, V.valuation (algebraMap K L (d j)) < 1 := by
    intro d _ hs j
    rw [Fin.sum_univ_one] at hs
    simp only [mul_one] at hs
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hs
  have hcard := card_mul_card_le_finrank_of_valuation V (y := fun _ : Fin 1 => (1 : L)) hz0
    (valuation_mul_ne_of_injective_mk V H hH hzγ hinj) (fun _ => (map_one V.valuation).le) hy
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- **The residue degree is finite** (Volume 3, Corollary 2.1.3 of the handbook, the part on `f`). Let `L / K` be finite, and let `F` be a field with a map to the residue field of `V` whose image contains the residues of the elements of `K ∩ V`. Then the residue field of `V` is finite over `F`. -/
theorem finiteDimensional_residueField_of_finiteDimensional [FiniteDimensional K L] {F : Type*}
    [Field F] [Algebra F (ResidueField V)]
    (hF : ∀ (c : K) (hc : algebraMap K L c ∈ V),
      ∃ f : F, algebraMap F (ResidueField V) f = residue V ⟨algebraMap K L c, hc⟩) :
    FiniteDimensional F (ResidueField V) := by
  have hrank : Module.rank F (ResidueField V) ≤ Module.finrank K L := by
    refine rank_le fun s hs => ?_
    choose z hz using fun w : s => residue_surjective (R := V) (w : ResidueField V)
    have hs' : LinearIndependent F fun w : s => residue V (z w) := by
      simpa only [hz] using hs
    have hx : ∀ i i' : Fin 1, i ≠ i' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
        V.valuation (algebraMap K L a * (fun _ : Fin 1 => (1 : L)) i) ≠
          V.valuation (algebraMap K L a' * (fun _ : Fin 1 => (1 : L)) i') :=
      fun i i' h => absurd (Subsingleton.elim i i') h
    have h := card_mul_card_le_finrank_of_valuation V (x := fun _ : Fin 1 => (1 : L))
      (y := fun w : s => (z w : L)) (fun _ => one_ne_zero) hx
      (fun w => V.valuation_le_one (z w))
      (fun d hd hsum w => valuation_lt_one_of_linearIndependent_residue V hF hs' d hd hsum w)
    simpa only [Fintype.card_fin, one_mul, Fintype.card_coe] using h
  exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))

/-- **The inequality `e f ≤ n`** (Volume 3, Corollary 2.1.3 of the handbook, and Theorem 3.1.2 for one extension). Let `L / K` be finite of degree `n`, and let `V` be a valuation ring of `L`. Let `H` be a subgroup of the units of the value group of `V` that contains the values of the nonzero elements of `K`, and let `F` be a field with a map to the residue field of `V` whose image contains the residues of the elements of `K ∩ V`. Then the index of `H` times the dimension of the residue field over `F` is at most `n`. For `H` the values of `K` and `F` the residue field of `K`, this is `e f ≤ n`. -/
theorem card_quotient_mul_finrank_residueField_le_finrank [FiniteDimensional K L]
    (H : Subgroup V.ValueGroupˣ)
    (hH : ∀ (c : K) (u : V.ValueGroupˣ),
      (u : V.ValueGroup) = V.valuation (algebraMap K L c) → u ∈ H)
    {F : Type*} [Field F] [Algebra F (ResidueField V)]
    (hF : ∀ (c : K) (hc : algebraMap K L c ∈ V),
      ∃ f : F, algebraMap F (ResidueField V) f = residue V ⟨algebraMap K L c, hc⟩) :
    Nat.card (V.ValueGroupˣ ⧸ H) * Module.finrank F (ResidueField V) ≤
      Module.finrank K L := by
  classical
  have hfin : Finite (V.ValueGroupˣ ⧸ H) := finite_quotient_valueGroup_of_finiteDimensional V H hH
  have hfd : FiniteDimensional F (ResidueField V) :=
    finiteDimensional_residueField_of_finiteDimensional V hF
  letI : Fintype (V.ValueGroupˣ ⧸ H) := Fintype.ofFinite _
  let b := Module.finBasis F (ResidueField V)
  choose y hyb using fun j => residue_surjective (R := V) (b j)
  have hxs : ∀ q : V.ValueGroupˣ ⧸ H, ∃ z : L, V.valuation z = (q.out : V.ValueGroup) :=
    fun q => V.valuation_surjective _
  choose x hxq using hxs
  have hx0 : ∀ q, x q ≠ 0 := fun q h0 => by
    have h := hxq q
    rw [h0, map_zero] at h
    exact q.out.ne_zero h.symm
  have hinj : Function.Injective fun q : V.ValueGroupˣ ⧸ H =>
      (QuotientGroup.mk q.out : V.ValueGroupˣ ⧸ H) := fun q q' h =>
    (QuotientGroup.out_eq' q).symm.trans (h.trans (QuotientGroup.out_eq' q'))
  have hli : LinearIndependent F fun j => residue V (y j) := by
    simpa only [hyb] using b.linearIndependent
  have hcard := card_mul_card_le_finrank_of_valuation V (y := fun j => (y j : L)) hx0
    (valuation_mul_ne_of_injective_mk V H hH (γ := fun q => q.out) hxq hinj)
    (fun j => V.valuation_le_one (y j))
    (fun d hd hs j => valuation_lt_one_of_linearIndependent_residue V hF hli d hd hs j)
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
  exact hcard

end Singularity
