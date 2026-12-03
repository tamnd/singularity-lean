/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.RamificationResidueBound
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Best approximations in an extension with `e f = n`

This file proves Volume 3, Proposition 3.2.3 of the handbook in the form with `e` and `f`. Let `L / K` be a finite extension of degree `n`, and let `V` be a valuation ring of `L` with valuation `w`. Let `e` be the index of the values of `K` in the value group of `V`, and let `f` be the degree of the residue field of `V` over the residue field of `K`. If `e f = n`, then for each `z ∈ L \ K` the set of the values `w(z - a)` with `a ∈ K` has a largest element in additive notation. In the multiplicative notation of Mathlib, this is a smallest element.

The file `Singularity.Valuation.DefectlessDistance` proves this claim when the families `x_i` and `y_j` of the proof are given as hypotheses. Here we choose them from `e` and `f`, as in the handbook. We take `x_1 = 1` for the coset of the values of `K`, and one element with a value in each other coset. We extend `1` to a basis of the residue field over the residue field of `K`, and we lift this basis to `V` with `y_1 = 1`.

As in `Singularity.Valuation.Extension.RamificationResidueBound`, the values of `K` are given by a subgroup `H` of the units of the value group that contains them, and the residue field of `K` is given by a field `F` with a map to the residue field of `V` whose image contains the residues of `K ∩ V`.

## Main results

* `Singularity.exists_forall_valuation_sub_le_of_card_mul_finrank_eq`: if `e f = n`, then each `z ∈ L \ K` has a best approximation in `K`.
* `Singularity.card_quotient_mul_finrank_residueField_lt_finrank_of_forall_exists`: if some `z ∈ L \ K` has no best approximation in `K`, then `e f < n`.

## References

* [Kuh-book] F.-V. Kuhlmann, Valuation theory, book in preparation.
-/

open IsLocalRing

namespace Singularity

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (V : ValuationSubring L)

/-- **Best approximations when `e f = n`** (Volume 3, Proposition 3.2.3 of the handbook). Let `L / K` be finite of degree `n`, and let `V` be a valuation ring of `L`. Let `H` be a subgroup of the units of the value group of `V` that contains the values of the nonzero elements of `K`, and let `F` be a field with a map to the residue field of `V` whose image contains the residues of the elements of `K ∩ V`. Assume that the index of `H` times the dimension of the residue field over `F` is `n`. Then for each `z ∈ L \ K` there is `a ∈ K` with `z ≠ a` such that `w(z - a) ≤ w(z - a')` for all `a' ∈ K`. -/
theorem exists_forall_valuation_sub_le_of_card_mul_finrank_eq [FiniteDimensional K L]
    (H : Subgroup V.ValueGroupˣ)
    (hH : ∀ (c : K) (u : V.ValueGroupˣ),
      (u : V.ValueGroup) = V.valuation (algebraMap K L c) → u ∈ H)
    {F : Type*} [Field F] [Algebra F (ResidueField V)]
    (hF : ∀ (c : K) (hc : algebraMap K L c ∈ V),
      ∃ f : F, algebraMap F (ResidueField V) f = residue V ⟨algebraMap K L c, hc⟩)
    (hn : Nat.card (V.ValueGroupˣ ⧸ H) * Module.finrank F (ResidueField V) =
      Module.finrank K L)
    (z : L) (hz : z ∉ Set.range (algebraMap K L)) :
    ∃ a : K, z - algebraMap K L a ≠ 0 ∧
      ∀ a' : K, V.valuation (z - algebraMap K L a) ≤ V.valuation (z - algebraMap K L a') := by
  classical
  have hfin : Finite (V.ValueGroupˣ ⧸ H) := finite_quotient_valueGroup_of_finiteDimensional V H hH
  have hfd : FiniteDimensional F (ResidueField V) :=
    finiteDimensional_residueField_of_finiteDimensional V hF
  letI : Fintype (V.ValueGroupˣ ⧸ H) := Fintype.ofFinite _
  -- A basis of the residue field over `F` that contains `1`.
  have hs : LinearIndepOn F id ({1} : Set (ResidueField V)) :=
    LinearIndepOn.singleton' fun r hr => by
      have h : algebraMap F (ResidueField V) r = 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact hr
      exact (map_eq_zero (algebraMap F (ResidueField V))).mp h
  obtain ⟨κ, b, j₀, hb1⟩ : ∃ (κ : Set (ResidueField V)) (b : Module.Basis κ F (ResidueField V))
      (j₀ : κ), b j₀ = 1 :=
    ⟨hs.extend (Set.subset_univ _), Module.Basis.extend hs,
      ⟨1, Module.Basis.subset_extend hs (Set.mem_singleton _)⟩,
      Module.Basis.extend_apply_self hs _⟩
  have hκfin : Finite κ := Module.Finite.finite_basis b
  letI : Fintype κ := Fintype.ofFinite κ
  -- Lifts `y_j ∈ V` of the basis, with `y_{j₀} = 1`.
  choose y₁ hy₁ using fun j => residue_surjective (R := V) (b j)
  let y : κ → V := fun j => if j = j₀ then 1 else y₁ j
  have hyres : ∀ j, residue V (y j) = b j := by
    intro j
    by_cases h : j = j₀
    · rw [h, hb1]
      show residue V (if j₀ = j₀ then 1 else y₁ j₀) = 1
      rw [if_pos rfl, map_one]
    · show residue V (if j = j₀ then 1 else y₁ j) = b j
      rw [if_neg h, hy₁]
  have hli : LinearIndependent F fun j => residue V (y j) := by
    have hfun : (fun j => residue V (y j)) = ⇑b := funext hyres
    rw [hfun]
    exact b.linearIndependent
  -- Elements `x_q ∈ L` with values in the cosets `q`, with `x_q = 1` for the coset of `1`.
  let q₁ : V.ValueGroupˣ ⧸ H := QuotientGroup.mk 1
  have hxs : ∀ q : V.ValueGroupˣ ⧸ H, ∃ t : L, V.valuation t = (q.out : V.ValueGroup) :=
    fun q => V.valuation_surjective _
  choose x₁ hx₁ using hxs
  let x : V.ValueGroupˣ ⧸ H → L := fun q => if q = q₁ then 1 else x₁ q
  let γ : V.ValueGroupˣ ⧸ H → V.ValueGroupˣ := fun q => if q = q₁ then 1 else q.out
  have hxγ : ∀ q, V.valuation (x q) = (γ q : V.ValueGroup) := by
    intro q
    show V.valuation (if q = q₁ then 1 else x₁ q) =
      ((if q = q₁ then 1 else q.out : V.ValueGroupˣ) : V.ValueGroup)
    by_cases h : q = q₁
    · rw [if_pos h, if_pos h, map_one, Units.val_one]
    · rw [if_neg h, if_neg h, hx₁]
  have hx0 : ∀ q, x q ≠ 0 := fun q h0 => by
    have h := hxγ q
    rw [h0, map_zero] at h
    exact (γ q).ne_zero h.symm
  have hγq : ∀ q, (QuotientGroup.mk (γ q) : V.ValueGroupˣ ⧸ H) = q := by
    intro q
    show (QuotientGroup.mk (if q = q₁ then 1 else q.out) : V.ValueGroupˣ ⧸ H) = q
    by_cases h : q = q₁
    · rw [if_pos h]
      exact h.symm
    · rw [if_neg h]
      exact QuotientGroup.out_eq' q
  have hinj : Function.Injective fun q => (QuotientGroup.mk (γ q) : V.ValueGroupˣ ⧸ H) :=
    fun q q' hqq' => (hγq q).symm.trans (hqq'.trans (hγq q'))
  have hcard : Fintype.card (V.ValueGroupˣ ⧸ H) * Fintype.card κ = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis b]
    exact hn
  have h1 : x q₁ * ((y j₀ : V) : L) = 1 := by
    show (if q₁ = q₁ then (1 : L) else x₁ q₁) * ((if j₀ = j₀ then 1 else y₁ j₀ : V) : L) = 1
    rw [if_pos rfl, if_pos rfl, one_mul]
    all_goals rfl
  exact exists_forall_valuation_sub_le V (y := fun j => ((y j : V) : L)) hx0
    (valuation_mul_ne_of_injective_mk V H hH hxγ hinj) (fun j => V.valuation_le_one (y j))
    (fun d hd hs j => valuation_lt_one_of_linearIndependent_residue V hF hli d hd hs j)
    hcard q₁ j₀ h1 z hz

/-- **No best approximation forces `e f < n`** (Volume 3, the remark after Proposition 3.2.3 of the handbook). With the notation of `Singularity.exists_forall_valuation_sub_le_of_card_mul_finrank_eq`, let `z ∈ L \ K` have no best approximation in `K`: for each `a ∈ K` with `z ≠ a` there is `a' ∈ K` with `w(z - a') < w(z - a)`. Then the index of `H` times the dimension of the residue field over `F` is less than `n`. -/
theorem card_quotient_mul_finrank_residueField_lt_finrank_of_forall_exists
    [FiniteDimensional K L] (H : Subgroup V.ValueGroupˣ)
    (hH : ∀ (c : K) (u : V.ValueGroupˣ),
      (u : V.ValueGroup) = V.valuation (algebraMap K L c) → u ∈ H)
    {F : Type*} [Field F] [Algebra F (ResidueField V)]
    (hF : ∀ (c : K) (hc : algebraMap K L c ∈ V),
      ∃ f : F, algebraMap F (ResidueField V) f = residue V ⟨algebraMap K L c, hc⟩)
    (z : L) (hz : z ∉ Set.range (algebraMap K L))
    (hno : ∀ a : K, z - algebraMap K L a ≠ 0 →
      ∃ a' : K, V.valuation (z - algebraMap K L a') < V.valuation (z - algebraMap K L a)) :
    Nat.card (V.ValueGroupˣ ⧸ H) * Module.finrank F (ResidueField V) <
      Module.finrank K L := by
  refine lt_of_le_of_ne (card_quotient_mul_finrank_residueField_le_finrank V H hH hF) ?_
  intro heq
  obtain ⟨a, ha0, ha⟩ := exists_forall_valuation_sub_le_of_card_mul_finrank_eq V H hH hF heq z hz
  obtain ⟨a', ha'⟩ := hno a ha0
  exact absurd (ha a') (not_le.mpr ha')

end Singularity
