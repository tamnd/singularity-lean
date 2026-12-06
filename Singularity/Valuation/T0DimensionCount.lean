/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.LocalUniformizationCells
import Mathlib.LinearAlgebra.FreeModule.ModN

/-!
# The types of a valuation in dimension five and the p-rank of a value group

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It has two parts.

The first part is the bookkeeping of Volume 9, Section 14.34 of the handbook: the count of the types `(ρ, r, d)` of Definition 14.34.1 and of the types of Theorem 14.34.5 that need open input. Here `ρ` is the rank, `r` is the rational rank and `d` is the transcendence degree of the residue field of a valuation of a function field of transcendence degree `n`. The proofs are by `decide` and by `omega`.

The second part is Volume 9, Lemma 14.33.1, part 1, of the handbook: for a torsion-free abelian group `Γ` and a prime `p`, the dimension `ρ` of `Γ/pΓ` over `𝔽_p` is at most the rational rank `r` of `Γ`. It holds with no hypothesis of finite generation.

## Main results

The types of a valuation (Section 14.34).

* `IsAllowed n t`: the triple `t = (ρ, r, d)` is allowed in dimension `n` (Definition 14.34.1). `allowedTypes n` is the finite set of these triples.
* `IsCoveredThreeClasses n t`: the three classes of Proposition 14.34.3, that is `r + d = n`, `d ≥ n - 3` or `ρ ≥ n - 2`. `IsCoveredRankTwo n t`: the class of Proposition 14.34.4, part 1, that is `n = 5`, `ρ = 2` and `d ≥ 1`. `IsCovered n t` is their union.
* `NeedsOpenInput n t`: `t` is allowed and not covered. `openTypes n` is the finite set of these triples.
* `card_allowedTypes_four`, `card_allowedTypes_five`: 21 allowed types for `n = 4` and 36 for `n = 5`. `card_allowedTypes_four_eq_sum` and `card_allowedTypes_five_eq_sum` give the formula `1 + ∑_{r=1}^{n} r (n + 1 - r)` of the handbook.
* `openTypes_four`, `card_openTypes_four`: the 3 types `(1, r, 0)` with `1 ≤ r ≤ 3` for `n = 4`.
* `openTypes_five`, `card_openTypes_five`: the 10 types of Theorem 14.34.5 for `n = 5`.
* `needsOpenInput_four_iff` and `needsOpenInput_five_iff`: the same lists as a condition on `(ρ, r, d)`, proved for each triple by `omega`.
* `card_not_isCoveredThreeClasses_five`: without Proposition 14.34.4 the count for `n = 5` is 12. `card_openTypes_five_arrows`: 6 of the 10 types are the types `(1, r, 1)` and `(2, r, 0)` (Remark 14.34.10, part 5).

The p-rank (Lemma 14.33.1).

* `linearIndependent_int_of_modN`: if the images of `γ₁, …, γₘ` in `Γ/pΓ` are linearly independent over `𝔽_p`, then `γ₁, …, γₘ` are linearly independent over `ℤ`.
* `rank_modN_le_rank_int` and `rank_modN_le_rank_rat`: `dim_{𝔽_p} Γ/pΓ ≤ rank_ℤ Γ = dim_ℚ (ℚ ⊗ Γ)`, as cardinals.
* `finrank_modN_le` and `finrank_modN_le_finrank_rat`: if `dim_ℚ (ℚ ⊗ Γ) = r` is finite, then `Γ/pΓ` has finite dimension at most `r` over `𝔽_p`.
* `rank_modN_eq_zero_iff`: `ρ = 0` if and only if `Γ` is `p`-divisible (Lemma 14.33.1, part 1, second claim).
* `rank_modN_valueGroup_le`: for a valuation ring `V`, `ρ` of the value group is at most `Singularity.rationalRank V`.

## What "covered" means

The predicates `IsCoveredThreeClasses`, `IsCoveredRankTwo` and `IsCovered` are conditions on three natural numbers. They do not say that a valuation has local uniformization. The mathematical content, that a valuation of a covered type has local uniformization with no open input, is in the handbook (Propositions 14.34.3 and 14.34.4 and Theorem 14.34.5) and not in Lean. It rests on cited theorems: Lipman, Cossart and Piltant in dimension at most 3, and [Cut20, Theorem 1.1]. This file checks only the count and the lists of Theorem 14.34.5. It does not prove local uniformization for any type, and it does not claim that each allowed triple is the type of a valuation.

## The proof of Lemma 14.33.1

Let `∑ aᵢ γᵢ = 0` with `aᵢ ∈ ℤ`. The images mod `p` are independent, so `p` divides each `aᵢ`. Write `aᵢ = p bᵢ`. Then `p (∑ bᵢ γᵢ) = 0`, and `Γ` is torsion-free, so `∑ bᵢ γᵢ = 0`. If some `aᵢ ≠ 0`, then `∑ |bᵢ| < ∑ |aᵢ|`. By induction on `∑ |aᵢ|`, all `bᵢ = 0`, so all `aᵢ = 0`. A basis of `Γ/pΓ` lifts to a family of `Γ` that is independent over `ℤ`, so `dim_{𝔽_p} Γ/pΓ ≤ rank_ℤ Γ`. The rank over `ℤ` is the dimension of `ℚ ⊗ Γ` over `ℚ` (base change).

## Differences from the handbook

* Definition 14.34.1 asks `1 ≤ ρ ≤ r` and `0 ≤ d ≤ n - r`. Here `d ≤ n - r` is written `r + d ≤ n`, so that no truncated subtraction occurs. In `IsCoveredThreeClasses` the conditions `d ≥ n - 3` and `ρ ≥ n - 2` use the truncated subtraction of `ℕ`. For `n ≥ 3` this is the subtraction of the handbook, and for `n < 3` each triple is covered, as in the handbook.
* Proposition 14.34.4 is stated in the handbook for `n = 5` only. So `IsCoveredRankTwo n t` asks `n = 5`. For `n = 4` the class `ρ = 2, d ≥ 1` is inside the class `d ≥ 1` of Proposition 14.34.3.
* The handbook proves Lemma 14.33.1, part 1, from Lemma 11.2.3, part 3, for a group of finite rational rank. Here the bound holds as an inequality of cardinals for each torsion-free abelian group. Torsion-free is the Mathlib class `HasUniqueDiv`, which an ordered group has. Parts 2 to 4 of Lemma 14.33.1 are not in Lean.

## References

* [Cut20] S. D. Cutkosky, *Local uniformization of Abhyankar valuations*, Michigan Math. J. 71 (2022), Theorem 1.1.
* Volume 9, Sections 14.33 and 14.34 of the handbook.
-/

namespace Singularity.T0DimensionCount

open Module TensorProduct

section Types

/-- **A type** `(ρ, r, d)` (Volume 9, Definition 14.34.1 of the handbook): the rank `ρ`, the rational rank `r` and the residue transcendence degree `d` of a valuation, as three natural numbers. The first component is `ρ`, the second is `r` and the third is `d`. -/
abbrev ValuationType := ℕ × ℕ × ℕ

/-- **The allowed types in dimension `n`** (Volume 9, Definition 14.34.1 of the handbook): the triple `(ρ, r, d)` is `(0, 0, n)`, or `1 ≤ ρ ≤ r` and `r + d ≤ n`. The handbook writes `0 ≤ d ≤ n - r`. By the Abhyankar inequality the type of each valuation of a function field of transcendence degree `n` is allowed. This is a condition on three numbers only. -/
def IsAllowed (n : ℕ) (t : ValuationType) : Prop :=
  t = (0, 0, n) ∨ (1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 + t.2.2 ≤ n)

instance (n : ℕ) : DecidablePred (IsAllowed n) := fun t =>
  inferInstanceAs (Decidable (t = (0, 0, n) ∨ (1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 + t.2.2 ≤ n)))

/-- The finite set of the allowed types in dimension `n` (`mem_allowedTypes`). -/
def allowedTypes (n : ℕ) : Finset ValuationType :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (IsAllowed n)

theorem mem_allowedTypes {n : ℕ} {t : ValuationType} : t ∈ allowedTypes n ↔ IsAllowed n t := by
  obtain ⟨ρ, r, d⟩ := t
  simp only [allowedTypes, IsAllowed, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    omega

/-- **The three classes of Proposition 14.34.3** (Volume 9 of the handbook), as a condition on the type `(ρ, r, d)` in dimension `n`: `r + d = n`, or `d ≥ n - 3`, or `ρ ≥ n - 2`. The subtraction is truncated. That a valuation in one of these classes has local uniformization with no open input is Proposition 14.34.3 of the handbook. It is not in Lean. -/
def IsCoveredThreeClasses (n : ℕ) (t : ValuationType) : Prop :=
  t.2.1 + t.2.2 = n ∨ n - 3 ≤ t.2.2 ∨ n - 2 ≤ t.1

instance (n : ℕ) : DecidablePred (IsCoveredThreeClasses n) := fun t =>
  inferInstanceAs (Decidable (t.2.1 + t.2.2 = n ∨ n - 3 ≤ t.2.2 ∨ n - 2 ≤ t.1))

/-- **The class of Proposition 14.34.4, part 1** (Volume 9 of the handbook), as a condition on the type `(ρ, r, d)` in dimension `n`: `n = 5`, `ρ = 2` and `d ≥ 1`. That a valuation of this class has local uniformization with no open input is Proposition 14.34.4, part 1, of the handbook. It is not in Lean. -/
def IsCoveredRankTwo (n : ℕ) (t : ValuationType) : Prop :=
  n = 5 ∧ t.1 = 2 ∧ 1 ≤ t.2.2

instance (n : ℕ) : DecidablePred (IsCoveredRankTwo n) := fun t =>
  inferInstanceAs (Decidable (n = 5 ∧ t.1 = 2 ∧ 1 ≤ t.2.2))

/-- **The covered types** (Volume 9, Theorem 14.34.5 of the handbook): the union of the three classes of Proposition 14.34.3 and the class of Proposition 14.34.4, part 1. This is a condition on three numbers. The claim that a valuation of a covered type has local uniformization with no open input is in the handbook and not in Lean. -/
def IsCovered (n : ℕ) (t : ValuationType) : Prop :=
  IsCoveredThreeClasses n t ∨ IsCoveredRankTwo n t

instance (n : ℕ) : DecidablePred (IsCovered n) := fun t =>
  inferInstanceAs (Decidable (IsCoveredThreeClasses n t ∨ IsCoveredRankTwo n t))

/-- **The types that need open input** (Volume 9, Theorem 14.34.5 of the handbook): the allowed types that are not covered. This is bookkeeping only. The handbook proves that a valuation of each other allowed type has local uniformization with no open input. That proof is not in Lean. -/
def NeedsOpenInput (n : ℕ) (t : ValuationType) : Prop :=
  IsAllowed n t ∧ ¬ IsCovered n t

/-- The finite set of the types that need open input in dimension `n` (`mem_openTypes`). -/
def openTypes (n : ℕ) : Finset ValuationType :=
  (allowedTypes n).filter fun t => ¬ IsCovered n t

theorem mem_openTypes {n : ℕ} {t : ValuationType} : t ∈ openTypes n ↔ NeedsOpenInput n t := by
  simp only [openTypes, Finset.mem_filter, mem_allowedTypes, NeedsOpenInput]

/-- **The allowed types in dimension 4** (Volume 9, Definition 14.34.1 of the handbook): there are 21. -/
theorem card_allowedTypes_four : (allowedTypes 4).card = 21 := by decide

/-- **The allowed types in dimension 5** (Volume 9, Definition 14.34.1 of the handbook): there are 36. -/
theorem card_allowedTypes_five : (allowedTypes 5).card = 36 := by decide

/-- The formula `1 + ∑_{r=1}^{n} r (n + 1 - r)` of Definition 14.34.1 of the handbook for `n = 4`. -/
theorem card_allowedTypes_four_eq_sum :
    (allowedTypes 4).card = 1 + ∑ r ∈ Finset.Icc 1 4, r * (4 + 1 - r) := by decide

/-- The formula `1 + ∑_{r=1}^{n} r (n + 1 - r)` of Definition 14.34.1 of the handbook for `n = 5`. -/
theorem card_allowedTypes_five_eq_sum :
    (allowedTypes 5).card = 1 + ∑ r ∈ Finset.Icc 1 5, r * (5 + 1 - r) := by decide

/-- **The open types in dimension 4** (Volume 9, Theorem 14.34.5 of the handbook, last claim): the types `(1, r, 0)` with `1 ≤ r ≤ 3`. -/
theorem openTypes_four : openTypes 4 = {(1, 1, 0), (1, 2, 0), (1, 3, 0)} := by decide

/-- **The open types in dimension 4**: 3 of the 21 allowed types. -/
theorem card_openTypes_four : (openTypes 4).card = 3 := by decide

/-- **The open types in dimension 5** (Volume 9, Theorem 14.34.5 of the handbook): the types `(1, r, 0)` with `1 ≤ r ≤ 4`, `(1, r, 1)` with `1 ≤ r ≤ 3` and `(2, r, 0)` with `2 ≤ r ≤ 4`. -/
theorem openTypes_five : openTypes 5 =
    {(1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 1, 1), (1, 2, 1), (1, 3, 1),
      (2, 2, 0), (2, 3, 0), (2, 4, 0)} := by decide

/-- **The open types in dimension 5**: 10 of the 36 allowed types. -/
theorem card_openTypes_five : (openTypes 5).card = 10 := by decide

/-- The list of Theorem 14.34.5 of the handbook for `n = 4`, for each triple: a triple needs open input if and only if it is `(1, r, 0)` with `1 ≤ r ≤ 3`. -/
theorem needsOpenInput_four_iff {t : ValuationType} :
    NeedsOpenInput 4 t ↔ t.1 = 1 ∧ t.2.2 = 0 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 3 := by
  obtain ⟨ρ, r, d⟩ := t
  simp only [NeedsOpenInput, IsAllowed, IsCovered, IsCoveredThreeClasses, IsCoveredRankTwo,
    Prod.mk.injEq]
  omega

/-- The list of Theorem 14.34.5 of the handbook for `n = 5`, for each triple: a triple needs open input if and only if it is `(1, r, 0)` with `1 ≤ r ≤ 4`, `(1, r, 1)` with `1 ≤ r ≤ 3`, or `(2, r, 0)` with `2 ≤ r ≤ 4`. -/
theorem needsOpenInput_five_iff {t : ValuationType} :
    NeedsOpenInput 5 t ↔
      (t.1 = 1 ∧ t.2.2 = 0 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 4) ∨
      (t.1 = 1 ∧ t.2.2 = 1 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 3) ∨
      (t.1 = 2 ∧ t.2.2 = 0 ∧ 2 ≤ t.2.1 ∧ t.2.1 ≤ 4) := by
  obtain ⟨ρ, r, d⟩ := t
  simp only [NeedsOpenInput, IsAllowed, IsCovered, IsCoveredThreeClasses, IsCoveredRankTwo,
    Prod.mk.injEq, true_and]
  omega

/-- In dimension 4 the class of Proposition 14.34.4 adds nothing: a type is covered if and only if it is in one of the three classes of Proposition 14.34.3. -/
theorem isCovered_four_iff {t : ValuationType} : IsCovered 4 t ↔ IsCoveredThreeClasses 4 t := by
  unfold IsCovered IsCoveredRankTwo
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · omega
  · exact Or.inl

/-- Without Proposition 14.34.4, the three classes of Proposition 14.34.3 leave 12 allowed types in dimension 5: the 10 types of Theorem 14.34.5 and the types `(2, 2, 1)` and `(2, 3, 1)`. -/
theorem card_not_isCoveredThreeClasses_five :
    ((allowedTypes 5).filter fun t => ¬ IsCoveredThreeClasses 5 t).card = 12 := by decide

/-- Remark 14.34.10, part 5, of the handbook: in dimension 5, 6 of the open types are the types `(1, r, 1)` and `(2, r, 0)`. These are the types that use local uniformization in transcendence degree 4 through the arrows. -/
theorem card_openTypes_five_arrows :
    ((openTypes 5).filter fun t => t.1 = 2 ∨ t.2.2 = 1).card = 6 := by decide

end Types

section PRank

variable {G : Type*} [AddCommGroup G] {p : ℕ}

/-- The reduction mod `p` maps `a • γ` to `(a mod p) • (γ mod p)`. -/
theorem mkQ_zsmul (a : ℤ) (x : G) :
    ModN.mkQ p (a • x) = ((a : ZMod p)) • ModN.mkQ p x := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-- **Independence mod `p` lifts** (Volume 9, Lemma 14.33.1, part 1, of the handbook, the main step): let `Γ` be a torsion-free abelian group and let `p` be a prime. If the images of a family `v` of `Γ` in `Γ/pΓ` are linearly independent over `𝔽_p`, then `v` is linearly independent over `ℤ`. -/
theorem linearIndependent_int_of_modN [HasUniqueDiv G] (hp : p.Prime) {ι : Type*} {v : ι → G}
    (hv : LinearIndependent (ZMod p) fun i => ModN.mkQ p (v i)) : LinearIndependent ℤ v := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s
  suffices H : ∀ N : ℕ, ∀ g : ι → ℤ, ∑ i ∈ s, (g i).natAbs ≤ N →
      ∑ i ∈ s, g i • v i = 0 → ∀ i ∈ s, g i = 0 from
    fun g hg => H _ g le_rfl hg
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN hg
  have hdvd : ∀ i ∈ s, (p : ℤ) ∣ g i := by
    have hmod : ∑ i ∈ s, ((g i : ℤ) : ZMod p) • ModN.mkQ p (v i) = 0 := by
      have := congrArg (ModN.mkQ p) hg
      rw [map_sum, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => (mkQ_zsmul (g i) (v i)).symm
    intro i hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hv s _ hmod i hi)
  choose! h hh using hdvd
  have hh' : ∑ i ∈ s, h i • v i = 0 := by
    have hpz : (p : ℤ) • ∑ i ∈ s, h i • v i = (p : ℤ) • 0 := by
      rw [Finset.smul_sum, smul_zero, ← hg]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hh i hi, mul_smul]
    exact zsmul_right_injective (by exact_mod_cast hp.ne_zero) hpz
  by_cases h0 : ∀ i ∈ s, g i = 0
  · exact h0
  simp only [not_forall, exists_prop] at h0
  obtain ⟨j, hj, hgj⟩ := h0
  have hp2 : 2 ≤ p := hp.two_le
  have hle : ∀ i ∈ s, (h i).natAbs ≤ (g i).natAbs := by
    intro i hi
    rw [hh i hi, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hp.pos
  have hlt : (h j).natAbs < (g j).natAbs := by
    rw [hh j hj, Int.natAbs_mul, Int.natAbs_natCast]
    have hhj : h j ≠ 0 := by
      rintro h'
      exact hgj (by rw [hh j hj, h', mul_zero])
    have : 0 < (h j).natAbs := Int.natAbs_pos.2 hhj
    nlinarith
  have hsum : ∑ i ∈ s, (h i).natAbs < N :=
    lt_of_lt_of_le (Finset.sum_lt_sum hle ⟨j, hj, hlt⟩) hN
  have hz := ih _ hsum h le_rfl hh'
  intro i hi
  rw [hh i hi, hz i hi, mul_zero]

/-- **The p-rank is at most the rank** (Volume 9, Lemma 14.33.1, part 1, of the handbook, first claim): for a torsion-free abelian group `Γ` and a prime `p`, `dim_{𝔽_p} Γ/pΓ ≤ rank_ℤ Γ`, as cardinals. No finiteness is assumed. -/
theorem rank_modN_le_rank_int [HasUniqueDiv G] (hp : p.Prime) :
    Module.rank (ZMod p) (ModN G p) ≤ Module.rank ℤ G := by
  have : Fact p.Prime := ⟨hp⟩
  let b := Basis.ofVectorSpace (ZMod p) (ModN G p)
  have hs : Function.Surjective (ModN.mkQ p : G →+ ModN G p) := Submodule.mkQ_surjective _
  have hv : LinearIndependent (ZMod p) fun i => ModN.mkQ p (Function.surjInv hs (b i)) := by
    simpa only [Function.surjInv_eq hs] using b.linearIndependent
  rw [← b.mk_eq_rank'']
  exact (linearIndependent_int_of_modN hp hv).cardinal_le_rank

/-- **The p-rank is at most the rational rank** (Volume 9, Lemma 14.33.1, part 1, of the handbook, first claim): for a torsion-free abelian group `Γ` and a prime `p`, `ρ = dim_{𝔽_p} Γ/pΓ ≤ dim_ℚ (ℚ ⊗ Γ) = r`, as cardinals. -/
theorem rank_modN_le_rank_rat [HasUniqueDiv G] (hp : p.Prime) :
    Module.rank (ZMod p) (ModN G p) ≤ Module.rank ℚ (ℚ ⊗[ℤ] G) := by
  rw [(TensorProduct.isBaseChange ℤ G ℚ).rank_eq]
  exact rank_modN_le_rank_int hp

/-- **The p-rank for a finite rational rank** (Volume 9, Lemma 14.33.1, part 1, of the handbook, first claim): if `Γ` is a torsion-free abelian group with `dim_ℚ (ℚ ⊗ Γ) = r` finite and `p` is a prime, then `Γ/pΓ` has finite dimension over `𝔽_p`, and this dimension is at most `r`. -/
theorem finrank_modN_le [HasUniqueDiv G] (hp : p.Prime) {r : ℕ}
    (hr : Module.rank ℚ (ℚ ⊗[ℤ] G) = r) :
    Module.Finite (ZMod p) (ModN G p) ∧ finrank (ZMod p) (ModN G p) ≤ r := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : Module.rank (ZMod p) (ModN G p) ≤ r := hr ▸ rank_modN_le_rank_rat hp
  refine ⟨?_, finrank_le_of_rank_le hle⟩
  exact Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hle (Cardinal.natCast_lt_aleph0))

/-- The form of `finrank_modN_le` with `finrank`: if `ℚ ⊗ Γ` has finite dimension over `ℚ`, then `dim_{𝔽_p} Γ/pΓ ≤ dim_ℚ (ℚ ⊗ Γ)`. -/
theorem finrank_modN_le_finrank_rat [HasUniqueDiv G] (hp : p.Prime)
    [Module.Finite ℚ (ℚ ⊗[ℤ] G)] :
    finrank (ZMod p) (ModN G p) ≤ finrank ℚ (ℚ ⊗[ℤ] G) :=
  (finrank_modN_le hp (Module.finrank_eq_rank ℚ (ℚ ⊗[ℤ] G)).symm).2

/-- **The p-rank is zero exactly for a p-divisible group** (Volume 9, Lemma 14.33.1, part 1, of the handbook, second claim): `dim_{𝔽_p} Γ/pΓ = 0` if and only if each `γ ∈ Γ` is `p δ` for some `δ ∈ Γ`. This needs no torsion-free hypothesis. -/
theorem rank_modN_eq_zero_iff (hp : p.Prime) :
    Module.rank (ZMod p) (ModN G p) = 0 ↔ ∀ x : G, ∃ y : G, p • y = x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [rank_zero_iff, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨y, hy⟩ := h x
    exact ⟨y, by simpa [natCast_zsmul] using hy⟩
  · obtain ⟨y, hy⟩ := h x
    exact ⟨y, by simpa [natCast_zsmul] using hy⟩

/-- **The p-rank of a value group** (Volume 9, Lemma 14.33.1, part 1, of the handbook, first claim): for a valuation ring `V` of a field `K` and a prime `p`, the dimension `ρ` of `Γ/pΓ` over `𝔽_p`, for the value group `Γ` of `V` in additive notation, is at most the rational rank `r` of `V`. The value group is ordered, so it is torsion-free. -/
theorem rank_modN_valueGroup_le {K : Type*} [Field K] (V : ValuationSubring K) (hp : p.Prime) :
    Module.rank (ZMod p) (ModN (Additive V.ValueGroupˣ) p) ≤ rationalRank V := by
  rw [rationalRank_eq_rank_int]
  exact rank_modN_le_rank_int hp

end PRank

end Singularity.T0DimensionCount
